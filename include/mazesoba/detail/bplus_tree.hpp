#pragma once

#include <mazesoba/detail/node_search.hpp>
#include <mazesoba/detail/node_shift.hpp>
#include <mazesoba/detail/pool.hpp>
#include <mazesoba/types.hpp>

#include <algorithm>
#include <cassert>
#include <cstddef>

namespace mazesoba::detail {

// Internal entries store (maximum key of child, child slot). Leaf entries
// store (price, level slot). All sparse price ranges share one arena.
template <representation Key, std::size_t NodeBytes = 256, tree_options Options = tree_options{}>
class bplus_tree {
public:
    static constexpr std::size_t fanout =
        ((NodeBytes - 16) / (sizeof(Key) + sizeof(index))) & ~std::size_t{1};
    static constexpr std::size_t minimum = fanout / 2;
    static_assert(fanout % 2 == 0 && minimum >= 3 && fanout < 256);

private:
    struct alignas(64) node {
        index prev, next;
        std::uint8_t used;
        bool leaf;
        Key keys[fanout];
        index slots[fanout];

        [[nodiscard]] Key maximum() const noexcept {
            assert(used > 0);
            return keys[used - 1];
        }

        [[nodiscard]] unsigned lower_bound(Key key) const noexcept {
            return node_lower_bound<Options.simd_search>(keys, used, key);
        }

        void insert(unsigned pos, Key key, index slot) noexcept {
            assert(used < fanout && pos <= used);
            shift_entries<true, Options.masked_shifts>(keys, slots, pos, used);
            keys[pos] = key;
            slots[pos] = slot;
            ++used;
        }

        template <bool Endpoint = false>
        void erase(unsigned pos) noexcept {
            assert(pos < used);
            --used;
            shift_entries<false, Options.masked_shifts && !Endpoint>(keys, slots, pos, used);
        }
    };
    static_assert(sizeof(node) == NodeBytes);

public:
    using arena = pool<node, &node::next>;

    // With m = minimum, R trees, L leaves, I internal nodes and N entries,
    // L <= N/m + R and I <= L/(m-1) + R. Allow two transient allocations
    // during a root split. The bound also covers the pre-insertion state.
    static constexpr std::size_t node_capacity(std::size_t entries, std::size_t trees) noexcept {
        return entries / (minimum - 1) + 3 * trees + 2;
    }

    [[nodiscard]] bool empty() const noexcept { return root_ == none; }

    template <bool Descending>
    [[nodiscard]] index best(const arena& nodes) const noexcept {
        if (empty()) {
            return none;
        }
        if constexpr (Descending) {
            const auto& last = nodes[last_];
            return last.slots[last.used - 1];
        } else {
            return nodes[first_].slots[0];
        }
    }

    [[nodiscard]] index find(const arena& nodes, Key key) const noexcept {
        auto id = root_;
        while (id != none) {
            const auto& n = nodes[id];
            const auto pos = n.lower_bound(key);
            if (pos == n.used) {
                return none;
            }
            if (n.leaf) {
                return n.keys[pos] == key ? n.slots[pos] : none;
            }
            id = n.slots[pos];
        }
        return none;
    }

    // Top-down splits require no path stack. A hit can still split a
    // full node on descent, but only a missing price needs a new slot.
    template <class Create>
    index get_or_insert(arena& nodes, Key key, Create&& create) noexcept {
        if (empty()) {
            root_ = first_ = last_ = allocate(nodes, true);
        } else if (nodes[root_].used == fanout) {
            const auto old = root_;
            root_ = allocate(nodes, false);
            nodes[root_].insert(0, nodes[old].maximum(), old);
            split(nodes, nodes[root_], 0);
        }

        auto id = root_;
        while (!nodes[id].leaf) {
            auto& parent = nodes[id];
            auto pos = parent.lower_bound(key);
            if (pos == parent.used) {
                --pos;
            }
            if (nodes[parent.slots[pos]].used == fanout) {
                split(nodes, parent, pos);
                pos += key > parent.keys[pos];
            }
            if (key > parent.keys[pos]) {
                parent.keys[pos] = key;
            }
            id = parent.slots[pos];
        }
        auto& leaf = nodes[id];
        const auto pos = leaf.lower_bound(key);
        if (pos != leaf.used && leaf.keys[pos] == key) {
            return leaf.slots[pos];
        }
        const auto slot = create();
        leaf.insert(pos, key, slot);
        return slot;
    }

    // Requires a present key. Root contraction is the only height change.
    void erase(arena& nodes, Key key) noexcept {
        assert(find(nodes, key) != none);
        erase_from(nodes, root_, [key](const node& n) { return n.lower_bound(key); });
        shrink_root(nodes);
    }

    // The caller already knows the price at this end of the tree.
    template <bool Descending>
    void pop_best(arena& nodes) noexcept {
        assert(!empty());
        if constexpr (!Descending) {
            auto& first = nodes[first_];
            // This leaf keeps its maximum, so no ancestor needs updating.
            if (first.used > minimum) {
                first.template erase<true>(0);
                return;
            }
        }
        erase_from<true>(nodes, root_, [](const node& n) { return Descending ? n.used - 1U : 0U; });
        shrink_root(nodes);
    }

    template <bool Descending, class Visitor>
    void visit(const arena& nodes, Visitor&& visitor) const {
        auto id = Descending ? last_ : first_;
        while (id != none) {
            const auto& leaf = nodes[id];
            for (unsigned i = 0; i < leaf.used; ++i) {
                const auto pos = Descending ? leaf.used - 1U - i : i;
                visitor(leaf.slots[pos]);
            }
            id = Descending ? leaf.prev : leaf.next;
        }
    }

private:
    static index allocate(arena& nodes, bool leaf) noexcept {
        const auto id = nodes.acquire();
        auto& n = nodes[id];
        n.prev = n.next = none;
        n.used = 0;
        n.leaf = leaf;
        return id;
    }

    void split(arena& nodes, node& parent, unsigned pos) noexcept {
        const auto left_id = parent.slots[pos];
        auto& left = nodes[left_id];
        const auto right_id = allocate(nodes, left.leaf);
        auto& right = nodes[right_id];
        std::copy_n(left.keys + minimum, minimum, right.keys);
        std::copy_n(left.slots + minimum, minimum, right.slots);
        left.used = right.used = minimum;
        if (left.leaf) {
            right.prev = left_id;
            right.next = left.next;
            left.next = right_id;
            if (right.next == none) {
                last_ = right_id;
            } else {
                nodes[right.next].prev = right_id;
            }
        }
        parent.keys[pos] = left.maximum();
        parent.insert(pos + 1, right.maximum(), right_id);
    }

    void shrink_root(arena& nodes) noexcept {
        const auto& root = nodes[root_];
        if (root.used == 0) {
            nodes.release(root_);
            root_ = first_ = last_ = none;
        } else if (!root.leaf && root.used == 1) {
            const auto old = root_;
            root_ = root.slots[0];
            nodes.release(old);
        }
    }

    template <bool Endpoint = false>
    void erase_from(arena& nodes, index id, const auto& position) noexcept {
        auto& parent = nodes[id];
        const auto pos = position(parent);
        assert(pos < parent.used);
        if (parent.leaf) {
            parent.template erase<Endpoint>(pos);
            return;
        }
        auto& child = nodes[parent.slots[pos]];
        erase_from<Endpoint>(nodes, parent.slots[pos], position);
        parent.keys[pos] = child.maximum();
        if (child.used < minimum) {
            repair(nodes, parent, pos);
        }
    }

    // Always pair adjacent children. Merge if they fit, otherwise transfer
    // one boundary entry. Leaf links only change on merge.
    void repair(arena& nodes, node& parent, unsigned deficient) noexcept {
        assert(parent.used >= 2);
        const unsigned pos = deficient == 0 ? 0 : deficient - 1;
        const auto left_id = parent.slots[pos];
        const auto right_id = parent.slots[pos + 1];
        auto& left = nodes[left_id];
        auto& right = nodes[right_id];
        if (unsigned(left.used) + right.used <= fanout) {
            std::copy_n(right.keys, right.used, left.keys + left.used);
            std::copy_n(right.slots, right.used, left.slots + left.used);
            left.used += right.used;
            if (left.leaf) {
                left.next = right.next;
                if (right.next == none) {
                    last_ = left_id;
                } else {
                    nodes[right.next].prev = left_id;
                }
            }
            nodes.release(right_id);
            parent.erase(pos + 1);
        } else if (deficient == pos) {
            left.insert(left.used, right.keys[0], right.slots[0]);
            right.erase(0);
        } else {
            right.insert(0, left.maximum(), left.slots[left.used - 1]);
            --left.used;
        }
        parent.keys[pos] = left.maximum();
        // Borrowing never changes the right sibling's maximum.
    }

    index root_{none};
    index first_{none};
    index last_{none};
};

} // namespace mazesoba::detail
