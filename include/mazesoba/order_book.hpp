#pragma once

#include <mazesoba/detail/grouped_id_index.hpp>
#include <mazesoba/detail/id_index.hpp>
#include <mazesoba/detail/order_blocks.hpp>
#include <mazesoba/detail/price_index.hpp>
#include <mazesoba/detail/ready.hpp>
#include <mazesoba/detail/tracking.hpp>
#include <mazesoba/types.hpp>

#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <functional>
#include <optional>
#include <span>
#include <stdexcept>
#include <type_traits>
#include <utility>

namespace mazesoba {

struct memory_usage {
    std::size_t orders;
    std::size_t levels;
    std::size_t id_index;
    std::size_t dense_index;
    std::size_t sparse_index;

    [[nodiscard]] std::size_t total() const noexcept {
        return orders + levels + id_index + dense_index + sparse_index;
    }
};

// Single-owner, single-instrument continuous limit order book. Resource
// lifetime must cover the book. No allocation or suspension inside apply.
template <unsigned PricePrecision, unsigned QuantityPrecision,
          representation PriceRep = std::uint64_t, representation QuantityRep = std::uint64_t,
          bool UseHybrid = default_book_options.hybrid, tree_kind Tree = default_book_options.tree,
          id_index_kind IdIndex = default_book_options.ids,
          tree_options Options = default_book_options.nodes,
          maker_lookup Maker = default_book_options.maker,
          order_storage Storage = default_book_options.storage,
          window_mode Window = default_book_options.window,
          tracking_options Tracking = default_book_options.tracking>
    requires(PricePrecision <= std::numeric_limits<PriceRep>::digits10 &&
             QuantityPrecision <= std::numeric_limits<QuantityRep>::digits10 &&
             (Tree == tree_kind::bplus || Tree == tree_kind::btree) &&
             (Window == window_mode::fixed ||
              (UseHybrid && (Window == window_mode::manual ||
                             (Window == window_mode::adaptive && Tracking.sample_interval > 0 &&
                              Tracking.confirmations > 0)))) &&
             (IdIndex == id_index_kind::linear || IdIndex == id_index_kind::grouped) &&
             (Storage == order_storage::flat || Storage == order_storage::shared_blocks ||
              Storage == order_storage::exclusive_blocks) &&
             (Maker == maker_lookup::by_id ||
              (IdIndex == id_index_kind::grouped &&
               (Maker == maker_lookup::by_slot || Maker == maker_lookup::home_lane ||
                Maker == maker_lookup::bucket))))
class order_book : public book_types<PricePrecision, QuantityPrecision, PriceRep, QuantityRep> {
    using types = book_types<PricePrecision, QuantityPrecision, PriceRep, QuantityRep>;
    using index = detail::index;
    static constexpr index none = detail::none;

public:
    static constexpr bool use_hybrid = UseHybrid;
    static constexpr tree_kind sparse_tree = Tree;
    static constexpr id_index_kind id_policy = IdIndex;
    static constexpr tree_options node_policy = Options;
    static constexpr maker_lookup maker_policy = Maker;
    static constexpr order_storage storage_policy = Storage;
    static constexpr window_mode window_policy = Window;
    static constexpr tracking_options tracking_policy = Tracking;
    static constexpr std::size_t order_node_bytes = sizeof(QuantityRep) + 24;

    using typename types::apply_result;
    using typename types::command;
    using typename types::config;
    using typename types::limit_order;
    using typename types::price;
    using typename types::quantity;
    using typename types::snapshot;
    using typename types::trade;
    using typename types::window_step;

    explicit order_book(config options,
                        std::pmr::memory_resource* resource = std::pmr::get_default_resource())
        : order_book(validate(options, resource), resource, validated_tag{}) {}

    order_book(const order_book&) = delete;
    order_book& operator=(const order_book&) = delete;
    order_book(order_book&&) = delete;
    order_book& operator=(order_book&&) = delete;

    [[nodiscard]] index size() const noexcept { return orders_.size(); }
    // One level per possible live order, even with extra physical order slots.
    [[nodiscard]] index capacity() const noexcept { return levels_.capacity(); }
    // Usable physical slots, excluding padding in a short final block.
    [[nodiscard]] index order_slots() const noexcept {
        if constexpr (Storage == order_storage::exclusive_blocks) {
            return orders_.capacity() * order_pool::width;
        }
        return orders_.capacity();
    }
    [[nodiscard]] bool empty() const noexcept { return size() == 0; }

    [[nodiscard]] std::optional<price> best_bid() const noexcept { return bid_.value(); }
    [[nodiscard]] std::optional<price> best_ask() const noexcept { return ask_.value(); }

    [[nodiscard]] price window_start() const noexcept
        requires UseHybrid
    {
        return {prices_.start()};
    }
    [[nodiscard]] index window_width() const noexcept
        requires UseHybrid
    {
        return static_cast<index>(prices_.width());
    }

    [[nodiscard]] std::optional<price> window_target() const noexcept
        requires(Window == window_mode::adaptive)
    {
        if (const auto target = tracker_.target()) {
            return price{*target};
        }
        return std::nullopt;
    }

    // Manual maintenance is a single owner operation between commands.
    [[nodiscard]] window_step step_toward(price target) noexcept
        requires(Window == window_mode::manual)
    {
        return move_window(target.value);
    }

    // Hint for already available commands. The ID may change owners before
    // apply, so only the initial probe address is computed here.
    void prefetch(order_id id) const noexcept { ids_.prefetch(id); }
    void prefetch(const limit_order& order) const noexcept { prefetch(order.id); }
    void prefetch(cancel_order cancel) const noexcept { prefetch(cancel.id); }
    void prefetch(const command& cmd) const noexcept {
        std::visit([this](const auto& item) noexcept { this->prefetch(item.id); }, cmd);
    }

    [[nodiscard]] std::optional<limit_order> find(order_id id) const noexcept {
        const auto slot = ids_.lookup(id, orders_).slot;
        if (slot == none) {
            return std::nullopt;
        }
        const auto& order = orders_[slot];
        const auto& level = levels_[order.level];
        return limit_order{id, order.direction, level.limit.get(), order.remaining.get()};
    }

    [[nodiscard]] memory_usage memory() const noexcept {
        return {orders_.bytes(), levels_.bytes(), ids_.bytes(), prices_.dense_bytes(),
                prices_.tree_bytes()};
    }

    // Sink is synchronous and must not re-enter the book. A trade reference
    // is valid only during its invocation.
    template <class Sink = discard_trades>
        requires std::is_nothrow_invocable_v<Sink&, const trade&>
    [[nodiscard]] apply_result apply(const limit_order& order, Sink&& sink = {}) noexcept {
        return apply_limit(order, detail::mix_id(order.id), sink);
    }

    template <class Sink = discard_trades>
    [[nodiscard]] apply_result apply(cancel_order cancel, Sink&& = {}) noexcept {
        return apply_cancel(cancel, detail::mix_id(cancel.id));
    }

    template <class Sink = discard_trades>
        requires std::is_nothrow_invocable_v<Sink&, const trade&>
    [[nodiscard]] apply_result apply(const command& cmd, Sink&& sink = {}) noexcept {
        if (const auto* order = std::get_if<limit_order>(&cmd)) {
            return apply(*order, sink);
        }
        return apply(std::get<cancel_order>(cmd));
    }

    // Apply an immutable backlog in order. Only hashes cross a command
    // boundary. Each result follows all trades for that command, including
    // one result for a rejection. Neither callback may re-enter the book.
    template <hash_mode Mode = hash_mode::simd,
              prefetch_schedule Schedule = prefetch_schedule::staggered, class ResultSink,
              class Sink = discard_trades>
        requires(std::is_nothrow_invocable_v<ResultSink&, const apply_result&> &&
                 std::is_nothrow_invocable_v<Sink&, const trade&> &&
                 (Mode == hash_mode::scalar || Mode == hash_mode::simd) &&
                 (Schedule == prefetch_schedule::block ||
                  Schedule == prefetch_schedule::staggered ||
                  (IdIndex == id_index_kind::grouped && detail::is_staged(Schedule))))
    void apply_ready(std::span<const command> ready, ResultSink&& on_result,
                     Sink&& sink = {}) noexcept {
        constexpr auto width = detail::hash_block{}.size();
        if constexpr (detail::prefetch_supported && detail::is_staged(Schedule)) {
            // Short spans use the staggered path below. Never wait to fill a span.
            if (ready.size() >= 4 * width) {
                return apply_staged<Mode, Schedule>(ready, on_result, sink);
            }
        }
        if (ready.size() < width) {
            for (const auto& cmd : ready) {
                const auto result = apply(cmd, sink);
                std::invoke(on_result, result);
            }
            return;
        }

        alignas(64) detail::hash_block blocks[2];
        detail::prepare_hashes<Mode>(ready.first(width), blocks[0]);
        unsigned current = 0;
        while (!ready.empty()) {
            const auto count = std::min(width, ready.size());
            const auto ahead = std::min(width, ready.size() - count);
            auto& next = blocks[current ^ 1];
            if (ahead) {
                detail::prepare_hashes<Mode>(ready.subspan(count, ahead), next);
                if constexpr (Schedule == prefetch_schedule::block) {
                    for (std::size_t j = 0; j < ahead; ++j) {
                        ids_.prefetch_hash(next[j]);
                    }
                }
            }
            for (std::size_t i = 0; i < count; ++i) {
                if constexpr (Schedule != prefetch_schedule::block) {
                    if (i < ahead) {
                        ids_.prefetch_hash(next[i]);
                    }
                }
                const auto result = apply_hashed(ready[i], blocks[current][i], sink);
                std::invoke(on_result, result);
            }
            ready = ready.subspan(count);
            current ^= 1;
        }
    }

    // Canonical order: bids descending, asks ascending, FIFO within a level.
    template <class Visitor>
    void visit_orders(Visitor&& visitor) const {
        const auto visit_level = [&](index level_id) {
            const auto& level = levels_[level_id];
            for (auto id = level.head; id != none; id = orders_[id].next) {
                const auto& order = orders_[id];
                std::invoke(visitor, limit_order{order.id, order.direction, level.limit.get(),
                                                 order.remaining.get()});
            }
        };
        prices_.template visit<side::buy>(visit_level);
        prices_.template visit<side::sell>(visit_level);
    }

    [[nodiscard]] snapshot_header metadata() const noexcept {
        return {1,
                PricePrecision,
                QuantityPrecision,
                std::numeric_limits<PriceRep>::digits,
                std::numeric_limits<QuantityRep>::digits,
                capacity(),
                size()};
    }

    // Convenience owning snapshot. Use metadata + visit_orders to stream
    // directly into a caller-provided encoder or preallocated buffer.
    [[nodiscard]] snapshot capture() const {
        snapshot out{metadata(), {}};
        out.orders.reserve(size());
        visit_orders([&](const limit_order& order) { out.orders.push_back(order); });
        return out;
    }

    [[nodiscard]] snapshot_error restore(const snapshot& state) noexcept {
        return restore(state.header, state.orders);
    }

    [[nodiscard]] snapshot_error restore(snapshot_header header,
                                         std::span<const limit_order> entries) noexcept {
        if (!empty()) {
            return snapshot_error::not_empty;
        }
        auto expected = metadata();
        expected.order_count = header.order_count;
        if (header != expected) {
            return snapshot_error::incompatible;
        }
        if (entries.size() != header.order_count || entries.size() > capacity()) {
            return snapshot_error::invalid_count;
        }
        const limit_order* previous = nullptr;
        for (const auto& order : entries) {
            if (validate_order(order) != status::accepted) {
                return rollback(snapshot_error::invalid_order);
            }
            if (previous && !in_sequence(*previous, order)) {
                return rollback(snapshot_error::invalid_ordering);
            }
            if (order.direction == side::sell && bid_.level != none && order.limit <= bid_.limit) {
                return rollback(snapshot_error::crossed_book);
            }
            const auto where = ids_.lookup(order.id, orders_);
            if (where.slot != none) {
                return rollback(snapshot_error::duplicate_id);
            }
            if (order.direction == side::buy) {
                rest<side::buy>(order, order.amount, where);
            } else {
                rest<side::sell>(order, order.amount, where);
            }
            previous = &order;
        }
        if constexpr (Window == window_mode::adaptive) {
            tracker_ = {};
        }
        return snapshot_error::none;
    }

private:
    // Let 128-bit fields use 8-byte alignment inside pools, without packed
    // structs or unaligned typed accesses. The public value type is unchanged.
    template <class T>
    struct stored {
        std::array<std::uint64_t, sizeof(T) / 8> words{};
        stored() = default;
        stored(T value) noexcept : words(std::bit_cast<decltype(words)>(value)) {}
        [[nodiscard]] T get() const noexcept { return std::bit_cast<T>(words); }
    };

    struct order_node {
        stored<quantity> remaining;
        order_id id;
        index level, prev, next;
        side direction;
        [[no_unique_address]] detail::maker_hint<Maker> hint{};
    };
    static_assert(sizeof(order_node) == order_node_bytes);

    using order_pool = std::conditional_t<
        Storage == order_storage::flat, detail::pool<order_node, &order_node::next>,
        detail::order_blocks<order_node, Storage == order_storage::shared_blocks>>;

    struct price_level {
        stored<price> limit;
        index head, tail;
    };

    struct top {
        price limit{};
        index level{none};

        std::optional<price> value() const noexcept {
            if (level == none) {
                return std::nullopt;
            }
            return limit;
        }
    };

    struct checked_config {
        index max_orders;
        index order_slots;
        PriceRep start;
        index width;
    };

    [[gnu::cold]] static checked_config validate(config c, std::pmr::memory_resource* resource) {
        if (!resource || !c.max_orders || c.max_orders > none || c.dense_width > none) {
            throw std::invalid_argument("invalid order book capacity, width or memory resource");
        }
        const auto max_orders = static_cast<index>(c.max_orders);
        auto slots = max_orders;
        if constexpr (Storage == order_storage::shared_blocks) {
            if (c.order_slots && (c.order_slots < max_orders || c.order_slots > none)) {
                throw std::invalid_argument(
                    "order_slots must be between max_orders and UINT32_MAX");
            }
            slots = c.order_slots ? static_cast<index>(c.order_slots)
                                  : detail::default_shared_slots(max_orders);
        } else if (c.order_slots) {
            throw std::invalid_argument("order_slots requires shared blocks");
        }
        if constexpr (Storage == order_storage::exclusive_blocks) {
            if (c.max_orders > none / order_pool::width) {
                throw std::invalid_argument("exclusive blocks exceed the order slot range");
            }
        }
        if constexpr (!UseHybrid) {
            if (c.dense_start.value || c.dense_width) {
                throw std::invalid_argument("dense range requires UseHybrid = true");
            }
        }
        if (c.dense_width &&
            c.dense_width - 1 > std::numeric_limits<PriceRep>::max() - c.dense_start.value) {
            throw std::invalid_argument("dense price range overflows price representation");
        }
        return {max_orders, slots, c.dense_start.value, static_cast<index>(c.dense_width)};
    }

    struct validated_tag {};

    order_book(checked_config c, std::pmr::memory_resource* resource, validated_tag)
        : orders_(c.order_slots, resource), levels_(c.max_orders, resource),
          ids_(c.max_orders, resource), prices_(c.max_orders, c.start, c.width, resource) {}

    [[gnu::cold]] snapshot_error rollback(snapshot_error why) noexcept {
        orders_.clear();
        levels_.clear();
        ids_.clear();
        prices_.clear();
        bid_ = ask_ = {};
        return why;
    }

    static bool in_sequence(const limit_order& a, const limit_order& b) noexcept {
        if (a.direction != b.direction) {
            return a.direction == side::buy;
        }
        return a.direction == side::buy ? a.limit >= b.limit : a.limit <= b.limit;
    }

    static status validate_order(const limit_order& order) noexcept {
        if (order.direction != side::buy && order.direction != side::sell) {
            return status::invalid_side;
        }
        if (!order.limit.value) {
            return status::invalid_price;
        }
        if (!order.amount.value) {
            return status::invalid_quantity;
        }
        return status::accepted;
    }

    template <side Side>
    top& best() noexcept {
        if constexpr (Side == side::buy) {
            return bid_;
        } else {
            return ask_;
        }
    }

    template <side Side>
    static bool better(price a, price b) noexcept {
        if constexpr (Side == side::buy) {
            return a > b;
        } else {
            return a < b;
        }
    }

    template <class Sink>
    apply_result apply_hashed(const command& cmd, std::uint64_t hash, Sink& sink) noexcept {
        if (const auto* order = std::get_if<limit_order>(&cmd)) {
            return apply_limit(*order, hash, sink);
        }
        return apply_cancel(std::get<cancel_order>(cmd), hash);
    }

    void prefetch_links(cancel_order cancel, std::uint64_t hash) const noexcept
        requires(IdIndex == id_index_kind::grouped)
    {
        // Earlier commands can remove or reuse any slot. Resolve the candidate
        // again and check the full ID before following live FIFO links.
        const auto slot = ids_.home_candidate(hash);
        if (slot == none || orders_[slot].id != cancel.id) {
            return;
        }
        const auto& order = orders_[slot];
        if (order.prev != none) {
            detail::prefetch_read(&orders_[order.prev]);
        }
        if (order.next != none) {
            detail::prefetch_read(&orders_[order.next]);
        }
        // unlink_order only writes the level at the head or tail.
        if (order.prev == none || order.next == none) {
            detail::prefetch_read(&levels_[order.level]);
        }
    }

    template <hash_mode Mode, prefetch_schedule Schedule, class ResultSink, class Sink>
    void apply_staged(std::span<const command> ready, ResultSink& on_result, Sink& sink) noexcept {
        constexpr auto width = detail::hash_block{}.size();
        constexpr auto far = 2 * width;
        assert(ready.size() >= 4 * width);
        alignas(64) detail::hash_block blocks[3];
        detail::prepare_hashes<Mode>(ready.first(width), blocks[0]);
        detail::prepare_hashes<Mode>(ready.subspan(width, width), blocks[1]);
        // The second block has no earlier iteration to issue its group hints.
        for (auto hash : blocks[1]) {
            ids_.prefetch_hash(hash);
        }
        unsigned current = 0;
        while (!ready.empty()) {
            const auto n = ready.size();
            const auto count = std::min(width, n);
            const auto next = (current + 1) % 3;
            auto& ahead = blocks[(current + 2) % 3];
            if (n > far) {
                detail::prepare_hashes<Mode>(ready.subspan(far, std::min(width, n - far)), ahead);
            }
            for (std::size_t i = 0; i < count; ++i) {
                if (i + far < n) {
                    ids_.prefetch_hash(ahead[i]);
                }
                if (i + width < n && std::holds_alternative<cancel_order>(ready[i + width])) {
                    const auto slot = ids_.home_candidate(blocks[next][i]);
                    if (slot != none) {
                        detail::prefetch_read(&orders_[slot]);
                    }
                }
                if constexpr (Schedule == prefetch_schedule::three_stage) {
                    const auto j = i + width / 2;
                    if (j < n) {
                        if (const auto* cancel = std::get_if<cancel_order>(&ready[j])) {
                            const auto hash =
                                j < width ? blocks[current][j] : blocks[next][j - width];
                            prefetch_links(*cancel, hash);
                        }
                    }
                }
                const auto result = apply_hashed(ready[i], blocks[current][i], sink);
                std::invoke(on_result, result);
            }
            ready = ready.subspan(count);
            current = next;
        }
    }

    template <class Sink>
    apply_result apply_limit(const limit_order& order, std::uint64_t hash, Sink& sink) noexcept {
        if (const auto code = validate_order(order); code != status::accepted) {
            return {code};
        }
        const auto where = ids_.lookup_hashed(order.id, orders_, hash);
        if (where.slot != none) {
            return {status::duplicate_id};
        }
        if (order.direction == side::buy) {
            return complete(execute<side::buy>(order, where, sink));
        }
        return complete(execute<side::sell>(order, where, sink));
    }

    apply_result apply_cancel(cancel_order cancel, std::uint64_t hash) noexcept {
        const auto where = ids_.lookup_hashed(cancel.id, orders_, hash);
        const auto slot = where.slot;
        if (slot == none) {
            return {status::unknown_id};
        }
        const auto direction = orders_[slot].direction;
        // Only removing the last order needs a side-specific price index.
        if (const auto level = unlink_order<false>(slot, where.bucket); level != none) {
            if (direction == side::buy) {
                remove_level<side::buy>(level);
            } else {
                remove_level<side::sell>(level);
            }
        }
        return complete({status::cancelled});
    }

    // All execution paths, including prepared hashes, finish a successful
    // command here. A rejection must not advance the sample clock.
    apply_result complete(apply_result result) noexcept {
        if constexpr (Window == window_mode::adaptive) {
            if (result.code == status::accepted || result.code == status::cancelled) {
                if (tracker_.tick()) [[unlikely]] {
                    track_quotes();
                }
            }
        }
        return result;
    }

    // Keep the countdown inline even when the compiler would outline
    // complete() together with the much larger sampling and migration path.
    [[gnu::noinline]] void track_quotes() noexcept
        requires(Window == window_mode::adaptive)
    {
        if (tracker_.sample(prices_.start(), prices_.width(), bid_.limit.value, ask_.limit.value) &&
            move_window(*tracker_.target()).reached) {
            tracker_.stop();
        }
    }

    template <side Side>
    [[nodiscard]] bool cache_valid() const noexcept {
        const auto& current = Side == side::buy ? bid_ : ask_;
        return current.level == prices_.template best<Side>() &&
               (current.level == none ? !current.limit.value
                                      : current.limit == levels_[current.level].limit.get());
    }

    window_step move_window(PriceRep target) noexcept
        requires(Window != window_mode::fixed)
    {
        assert(cache_valid<side::buy>() && cache_valid<side::sell>());
        const auto moved = prices_.step_toward(
            target, [this](index level) noexcept { return levels_[level].limit.get().value; });
        assert(cache_valid<side::buy>() && cache_valid<side::sell>());
        return {{moved.start}, moved.reached, moved.entered, moved.left, moved.error};
    }

    // A buy crosses at or above the ask. A sell crosses at or below the bid.
    template <side Side, class Sink>
    apply_result execute(const limit_order& order, detail::id_location where, Sink& sink) noexcept {
        constexpr auto opposite = Side == side::buy ? side::sell : side::buy;
        const auto& contra = best<opposite>();
        auto remaining = order.amount;
        while (contra.level != none && !better<Side>(contra.limit, order.limit)) {
            const auto slot = levels_[contra.level].head;
            auto& maker = orders_[slot];
            const auto resting = maker.remaining.get();
            const auto amount = std::min(remaining, resting);
            const trade fill{maker.id, order.id, contra.limit, amount};
            std::invoke(sink, fill);
            remaining.value -= amount.value;
            if (resting == amount) {
                if constexpr (Maker == maker_lookup::by_id) {
                    remove_maker<opposite>(slot, ids_.lookup(maker.id, orders_).bucket);
                } else {
                    remove_maker<opposite>(slot, ids_.maker_bucket(slot, maker.id, maker.hint));
                }
            } else {
                maker.remaining = quantity{resting.value - amount.value};
            }
            if (!remaining.value) {
                return {status::accepted, order.amount, {}};
            }
        }

        // A residual following any fill implies at least one freed slot.
        if (remaining != order.amount) {
            // Grouped deletion preserves the original vacancy. Linear
            // probing may have shifted another entry into that bucket.
            if constexpr (IdIndex == id_index_kind::linear) {
                where = ids_.lookup(order.id, orders_);
            }
        } else if (size() == capacity()) {
            return {status::capacity_exceeded};
        }
        rest<Side>(order, remaining, where);
        return {status::accepted, {order.amount.value - remaining.value}, remaining};
    }

    index acquire_order(index tail) noexcept {
        if constexpr (Storage == order_storage::flat) {
            return orders_.acquire();
        } else {
            return orders_.acquire(tail);
        }
    }

    template <side Side>
    void rest(const limit_order& order, quantity remaining, detail::id_location where) noexcept {
        auto& current = best<Side>();
        const auto create = [&]() noexcept {
            const auto id = levels_.acquire();
            levels_[id] = {order.limit, none, none};
            if (current.level == none || better<Side>(order.limit, current.limit)) {
                current = {order.limit, id};
            }
            return id;
        };
        const auto level_id = current.level != none && current.limit == order.limit
                                  ? current.level
                                  : prices_.template get_or_insert<Side>(order.limit.value, create);
        auto& level = levels_[level_id];
        const auto tail = level.tail;
        const auto slot = acquire_order(tail);
        orders_[slot] = {remaining, order.id, level_id, tail, none, Side};
        if (tail != none) {
            orders_[tail].next = slot;
        } else {
            level.head = slot;
        }
        level.tail = slot;
        if constexpr (Maker == maker_lookup::home_lane || Maker == maker_lookup::bucket) {
            orders_[slot].hint = ids_.template hint<Maker>(where);
        }
        ids_.insert(where, slot);
    }

    template <side Side>
    void remove_maker(index slot, std::size_t bucket) noexcept {
        if (const auto level = unlink_order<true>(slot, bucket); level != none) {
            remove_level<Side>(level);
        }
    }

    // Return the level to retire, if any. An interior cancellation only
    // touches the two neighbours and never needs to load the price level.
    template <bool AtHead>
    [[nodiscard]] index unlink_order(index slot, std::size_t bucket) noexcept {
        const auto& order = orders_[slot];
        const auto level_id = order.level;
        assert(!AtHead || order.prev == none);
        const auto prev = AtHead ? none : order.prev;
        const auto next = order.next;
        if (prev == none) {
            levels_[level_id].head = next;
        } else {
            orders_[prev].next = next;
        }
        if (next == none) {
            levels_[level_id].tail = prev;
        } else {
            orders_[next].prev = prev;
        }
        ids_.erase(bucket, orders_);
        orders_.release(slot);
        return prev == none && next == none ? level_id : none;
    }

    template <side Side>
    void remove_level(index level_id) noexcept {
        auto& current = best<Side>();
        const auto key = levels_[level_id].limit.get().value;
        if (current.level == level_id) {
            assert(prices_.template best<Side>() == level_id);
            const auto next = prices_.template pop_best<Side>(key);
            current = next == none ? top{} : top{levels_[next].limit.get(), next};
        } else {
            prices_.template erase<Side>(key);
        }
        levels_.release(level_id);
    }

    top bid_, ask_;
    order_pool orders_;
    detail::pool<price_level, &price_level::head> levels_;
    std::conditional_t<IdIndex == id_index_kind::linear, detail::id_index,
                       detail::grouped_id_index<>>
        ids_;
    detail::price_index<PriceRep, UseHybrid, Tree, Options, Window != window_mode::fixed> prices_;
    struct no_tracker {};
    [[no_unique_address]] std::conditional_t<Window == window_mode::adaptive,
                                             detail::window_tracker<PriceRep, Tracking>, no_tracker>
        tracker_;
};

// Named policies resolve to the same constrained order_book specialization.
// For example, order_book_with<2, 3, {.window = window_mode::adaptive}>.
template <unsigned PricePrecision, unsigned QuantityPrecision,
          book_options Options = default_book_options, representation PriceRep = std::uint64_t,
          representation QuantityRep = std::uint64_t>
using order_book_with =
    order_book<PricePrecision, QuantityPrecision, PriceRep, QuantityRep, Options.hybrid,
               Options.tree, Options.ids, Options.nodes, Options.maker, Options.storage,
               Options.window, Options.tracking>;

} // namespace mazesoba
