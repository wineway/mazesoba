#pragma once

#include <mazesoba/detail/bitmap.hpp>
#include <mazesoba/detail/bplus_tree.hpp>
#include <mazesoba/detail/btree.hpp>

#include <type_traits>

namespace mazesoba::detail {

// Keep the same node byte budget for both trees at each key width.
template <representation Key>
inline constexpr std::size_t price_node_bytes = sizeof(Key) == 8 ? 512 : 768;

template <representation Key, tree_kind Kind, std::size_t Bytes = price_node_bytes<Key>,
          tree_options Options = tree_options{}>
using sparse_tree = std::conditional_t<Kind == tree_kind::bplus, bplus_tree<Key, Bytes, Options>,
                                       btree<Key, Bytes, Options>>;

template <representation Key, bool UseHybrid = true, tree_kind Kind = tree_kind::bplus,
          tree_options Options = tree_options{}, bool Circular = false>
    requires(UseHybrid || !Circular)
class price_index {
    using tree = sparse_tree<Key, Kind, price_node_bytes<Key>, Options>;

    struct ranges {
        tree low;
        tree high;
        bitmap dense;
    };

    struct ring {
        index head{};
        index width{};
    };
    struct fixed {};

public:
    price_index(index capacity, Key start, index width, std::pmr::memory_resource* resource)
        : start_(start), slots_(width, none, resource), bids_{{}, {}, bitmap(width, resource)},
          asks_{{}, {}, bitmap(width, resource)},
          nodes_(tree::node_capacity(capacity, 4), resource) {
        if constexpr (Circular) {
            ring_.width = width;
        }
    }

    [[nodiscard]] Key start() const noexcept { return start_; }
    [[nodiscard]] auto width() const noexcept {
        if constexpr (Circular) {
            return ring_.width;
        } else {
            return slots_.size();
        }
    }
    [[nodiscard]] index head() const noexcept
        requires Circular
    {
        return ring_.head;
    }

    // The caller has already matched at and through key. Therefore an
    // occupied dense slot at this price can only belong to the same side.
    template <side Side, class Create>
    index get_or_insert(Key key, Create&& create) noexcept {
        auto& r = select<Side>();
        if (key < start_) {
            return r.low.get_or_insert(nodes_, key, create);
        }
        const Key offset = key - start_;
        if (offset < width()) {
            const auto bit = position(static_cast<index>(offset));
            if (slots_[bit] == none) {
                slots_[bit] = create();
                r.dense.set(bit);
            }
            return slots_[bit];
        }
        return r.high.get_or_insert(nodes_, key, create);
    }

    template <side Side>
    void erase(Key key) noexcept {
        auto& r = select<Side>();
        if (key < start_) {
            r.low.erase(nodes_, key);
        } else if (const Key offset = key - start_; offset < width()) {
            const auto bit = position(static_cast<index>(offset));
            assert(slots_[bit] != none);
            slots_[bit] = none;
            r.dense.reset(bit);
        } else {
            r.high.erase(nodes_, key);
        }
    }

    // Requires the current best key. Return the new best level, or none.
    template <side Side>
    [[nodiscard]] index pop_best(Key key) noexcept {
        constexpr bool descending = Side == side::buy;
        auto& r = select<Side>();
        if (key >= start_ && key - start_ < width()) {
            const auto bit = position(static_cast<index>(key - start_));
            assert(slots_[bit] != none);
            slots_[bit] = none;
            const auto next = pop_dense<descending>(r.dense, bit);
            if (next != none) {
                return slots_[next];
            }
            // The more competitive sparse range was already empty.
            return (descending ? r.low : r.high).template best<descending>(nodes_);
        }
        auto& sparse = key < start_ ? r.low : r.high;
        sparse.template pop_best<descending>(nodes_);
        if (!sparse.empty()) {
            return sparse.template best<descending>(nodes_);
        }
        return best<Side>();
    }

    template <side Side>
    [[nodiscard]] index best() const noexcept {
        constexpr bool descending = Side == side::buy;
        const auto& r = select<Side>();
        const auto& first = descending ? r.high : r.low;
        if (!first.empty()) {
            return first.template best<descending>(nodes_);
        }
        const auto bit = dense_best<descending>(r.dense);
        if (bit != none) {
            return slots_[bit];
        }
        const auto& last = descending ? r.low : r.high;
        return last.template best<descending>(nodes_);
    }

    template <side Side, class Visitor>
    void visit(Visitor&& visitor) const {
        constexpr bool descending = Side == side::buy;
        const auto& r = select<Side>();
        const auto& first = descending ? r.high : r.low;
        const auto& last = descending ? r.low : r.high;
        first.template visit<descending>(nodes_, visitor);
        const auto emit = [&](index bit) {
            visitor(slots_[bit]);
        };
        if constexpr (!Circular) {
            r.dense.template visit<descending>(emit);
        } else if constexpr (descending) {
            r.dense.template visit<true>(0, head(), emit);
            r.dense.template visit<true>(head(), width(), emit);
        } else {
            r.dense.template visit<false>(head(), width(), emit);
            r.dense.template visit<false>(0, head(), emit);
        }
        last.template visit<descending>(nodes_, visitor);
    }

    // Only called between complete commands. PriceOf reads the level pool
    // and cannot invoke user code. No level, queue or order is reallocated.
    template <class PriceOf>
    [[nodiscard]] window_step_result<Key> step_toward(Key target, PriceOf&& price_of) noexcept
        requires Circular
    {
        if (target == start_ || !width()) {
            return {start_, target == start_};
        }
        if (target > std::numeric_limits<Key>::max() - (width() - 1)) {
            return {start_, false, 0, 0, window_error::invalid_target};
        }
        return target > start_ ? move<true>(target, price_of) : move<false>(target, price_of);
    }

    void clear() noexcept {
        std::fill(slots_.begin(), slots_.end(), none);
        bids_.dense.clear();
        asks_.dense.clear();
        bids_.low = bids_.high = asks_.low = asks_.high = tree{};
        nodes_.clear();
    }

    [[nodiscard]] std::size_t dense_bytes() const noexcept {
        return slots_.capacity() * sizeof(index) + bids_.dense.bytes() + asks_.dense.bytes();
    }
    [[nodiscard]] std::size_t tree_bytes() const noexcept { return nodes_.bytes(); }

private:
    struct candidate {
        ranges* owner{};
        Key key{};
        index level{none};
    };

    template <bool Right, class Endpoint, class PriceOf>
    [[nodiscard]] candidate nearest(Endpoint endpoint, PriceOf& price_of) noexcept {
        // Between commands every bid is below every ask. Thus the first
        // nonempty side in this order owns the global extremum of the band.
        auto* owner = Right ? &bids_ : &asks_;
        auto level = endpoint(*owner);
        if (level == none) {
            owner = Right ? &asks_ : &bids_;
            level = endpoint(*owner);
        }
        return level == none ? candidate{} : candidate{owner, price_of(level), level};
    }

    template <bool Right, class PriceOf>
    window_step_result<Key> move(Key target, PriceOf& price_of) noexcept
        requires Circular
    {
        const auto out = nearest<Right>(
            [&](ranges& r) {
                const auto bit = dense_best<!Right>(r.dense);
                return bit == none ? none : slots_[bit];
            },
            price_of);
        const auto in = nearest<Right>(
            [&](ranges& r) { return (Right ? r.high : r.low).template best<!Right>(nodes_); },
            price_of);
        const Key high = start_ + (width() - 1);
        Key distance = Right ? target - start_ : start_ - target;
        Key leave{}, enter{};
        // All event distances are positive. Zero means no event, leaving
        // the maximum representable price available as an ordinary key.
        if (out.owner) {
            leave = (Right ? out.key - start_ : high - out.key) + 1;
            distance = std::min(distance, leave);
        }
        if (in.owner) {
            enter = Right ? in.key - high : start_ - in.key;
            distance = std::min(distance, enter);
        }
        assert(distance > 0);
        // Delete first so a simultaneous move uses no transient tree entry.
        if (enter == distance) {
            (Right ? in.owner->high : in.owner->low).template pop_best<!Right>(nodes_);
        }
        if (leave == distance) {
            const auto bit = position(static_cast<index>(out.key - start_));
            assert(slots_[bit] == out.level);
            slots_[bit] = none;
            out.owner->dense.reset(bit);
            auto& dest = Right ? out.owner->low : out.owner->high;
            const auto id = dest.get_or_insert(nodes_, out.key, [&] { return out.level; });
            assert(id == out.level);
            (void)id;
        }
        start_ = Right ? start_ + distance : start_ - distance;
        if (distance > width()) {
            assert(!out.owner);
            ring_.head = 0;
        } else {
            const auto delta = static_cast<index>(distance);
            ring_.head = position(Right ? delta : width() - delta);
        }
        if (enter == distance) {
            const auto bit = Right ? position(width() - 1) : head();
            assert(in.key == start_ + (Right ? width() - 1 : 0) && slots_[bit] == none);
            slots_[bit] = in.level;
            in.owner->dense.set(bit);
        }
        return {start_, start_ == target, static_cast<std::uint8_t>(enter == distance),
                static_cast<std::uint8_t>(leave == distance)};
    }

    // Both operands are bounded by the width. A 32-bit sum could wrap
    // before the one subtraction, even though the resulting index fits.
    [[nodiscard]] index position(index offset) const noexcept {
        if constexpr (Circular) {
            const auto sum = std::uint64_t{head()} + offset;
            return static_cast<index>(sum < width() ? sum : sum - width());
        }
        return offset;
    }

    template <bool Descending>
    [[nodiscard]] index dense_best(const bitmap& bits) const noexcept {
        if constexpr (Circular) {
            if (head()) {
                const auto first =
                    Descending ? bits.best<true>(0, head()) : bits.best<false>(head(), width());
                if (first != none) {
                    return first;
                }
            }
        }
        return bits.best<Descending>();
    }

    template <bool Descending>
    [[nodiscard]] index pop_dense(bitmap& bits, index bit) noexcept {
        if constexpr (Circular) {
            if (head()) {
                return bits.pop_circular<Descending>(bit, width());
            }
        }
        return bits.pop_best<Descending>(bit);
    }

    template <side Side>
    auto& select(this auto& self) noexcept {
        if constexpr (Side == side::buy) {
            return self.bids_;
        } else {
            return self.asks_;
        }
    }

    Key start_;
    [[no_unique_address]] std::conditional_t<Circular, ring, fixed> ring_;
    // A valid price has at most one side, so both bitmaps share one array.
    std::pmr::vector<index> slots_;
    ranges bids_, asks_;
    typename tree::arena nodes_;
};

// Two trees share a single arena. No range tests or bitmap state in this specialization.
template <representation Key, tree_kind Kind, tree_options Options>
class price_index<Key, false, Kind, Options, false> {
    using tree = sparse_tree<Key, Kind, price_node_bytes<Key>, Options>;

public:
    price_index(index capacity, Key, index, std::pmr::memory_resource* resource)
        : nodes_(tree::node_capacity(capacity, 2), resource) {}

    template <side Side, class Create>
    index get_or_insert(Key key, Create&& create) noexcept {
        return trees_[Side == side::sell].get_or_insert(nodes_, key, create);
    }

    template <side Side>
    void erase(Key key) noexcept {
        trees_[Side == side::sell].erase(nodes_, key);
    }

    template <side Side>
    [[nodiscard]] index pop_best(Key) noexcept {
        trees_[Side == side::sell].template pop_best<Side == side::buy>(nodes_);
        return best<Side>();
    }

    template <side Side>
    [[nodiscard]] index best() const noexcept {
        return trees_[Side == side::sell].template best<Side == side::buy>(nodes_);
    }

    template <side Side, class Visitor>
    void visit(Visitor&& visitor) const {
        trees_[Side == side::sell].template visit<Side == side::buy>(nodes_, visitor);
    }

    void clear() noexcept {
        trees_[0] = trees_[1] = tree{};
        nodes_.clear();
    }

    [[nodiscard]] static constexpr std::size_t dense_bytes() noexcept { return 0; }
    [[nodiscard]] std::size_t tree_bytes() const noexcept { return nodes_.bytes(); }

private:
    tree trees_[2];
    typename tree::arena nodes_;
};

} // namespace mazesoba::detail
