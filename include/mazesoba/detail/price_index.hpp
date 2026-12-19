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
          tree_options Options = tree_options{}>
class price_index {
    using tree = sparse_tree<Key, Kind, price_node_bytes<Key>, Options>;

    struct ranges {
        tree low;
        tree high;
        bitmap dense;
    };

public:
    price_index(index capacity, Key start, index width, std::pmr::memory_resource* resource)
        : start_(start), slots_(width, none, resource), bids_{{}, {}, bitmap(width, resource)},
          asks_{{}, {}, bitmap(width, resource)},
          nodes_(tree::node_capacity(capacity, 4), resource) {}

    // The caller has already matched at and through key. Therefore an
    // occupied dense slot at this price can only belong to the same side.
    template <side Side, class Create>
    index get_or_insert(Key key, Create&& create) noexcept {
        auto& r = select<Side>();
        if (key < start_) {
            return r.low.get_or_insert(nodes_, key, create);
        }
        const Key offset = key - start_;
        if (offset < slots_.size()) {
            const auto bit = static_cast<index>(offset);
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
        } else if (const Key offset = key - start_; offset < slots_.size()) {
            const auto bit = static_cast<index>(offset);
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
        if (key >= start_ && key - start_ < slots_.size()) {
            const auto bit = static_cast<index>(key - start_);
            assert(slots_[bit] != none);
            slots_[bit] = none;
            const auto next = r.dense.template pop_best<descending>(bit);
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
        const auto bit = r.dense.template best<descending>();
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
        r.dense.template visit<descending>([&](index bit) { visitor(slots_[bit]); });
        last.template visit<descending>(nodes_, visitor);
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
    template <side Side>
    auto& select(this auto& self) noexcept {
        if constexpr (Side == side::buy) {
            return self.bids_;
        } else {
            return self.asks_;
        }
    }

    Key start_;
    // A valid price has at most one side, so both bitmaps share one array.
    std::pmr::vector<index> slots_;
    ranges bids_, asks_;
    typename tree::arena nodes_;
};

// Two trees share a single arena. No range tests or bitmap state in this specialization.
template <representation Key, tree_kind Kind, tree_options Options>
class price_index<Key, false, Kind, Options> {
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
