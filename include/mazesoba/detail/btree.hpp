#pragma once

#include <mazesoba/detail/node_search.hpp>
#include <mazesoba/detail/node_shift.hpp>
#include <mazesoba/detail/pool.hpp>
#include <mazesoba/types.hpp>

#include <algorithm>
#include <cassert>
#include <cstddef>
#include <utility>

namespace mazesoba::detail {

// Each (price, level slot) occurs exactly once, including in internal
// nodes. A node with k keys has either zero or k+1 children.
template <representation Key, std::size_t NodeBytes = 256, tree_options Options = tree_options{}>
class btree {
    // The header occupies one aligned key. Reserve one extra child link
    // and round the maximum key count down to an odd number for splitting.
    static constexpr auto available =
        (NodeBytes - sizeof(Key) - sizeof(index)) / (sizeof(Key) + 2 * sizeof(index));
    static constexpr std::size_t minimum = (available - 1) / 2;
    static constexpr std::size_t max_keys = 2 * minimum + 1;
    static_assert(minimum >= 1 && max_keys < 256);

    struct alignas(64) node {
        index next; // Free list link, unused while live.
        std::uint8_t used;
        bool leaf;
        Key keys[max_keys];
        index slots[max_keys];
        index children[max_keys + 1];

        [[nodiscard]] unsigned lower_bound(Key key) const noexcept {
            return node_lower_bound<Options.simd_search>(keys, used, key);
        }

        // Insert or remove the key together with the child to its right.
        void insert(unsigned pos, Key key, index slot, index right = none) noexcept {
            assert(used < max_keys && pos <= used && leaf == (right == none));
            shift_entries<true, Options.masked_shifts>(keys, slots, pos, used);
            if (!leaf) {
                std::move_backward(children + pos + 1, children + used + 1, children + used + 2);
                children[pos + 1] = right;
            }
            keys[pos] = key;
            slots[pos] = slot;
            ++used;
        }

        template <bool Endpoint = false>
        void erase(unsigned pos) noexcept {
            assert(pos < used);
            --used;
            shift_entries<false, Options.masked_shifts && !Endpoint>(keys, slots, pos, used);
            if (!leaf) {
                std::move(children + pos + 2, children + used + 2, children + pos + 1);
            }
        }
    };
    static_assert(sizeof(node) == NodeBytes);

public:
    using arena = pool<node, &node::next>;

    // Each non-root holds at least minimum distinct entries. Reserve
    // one root per tree and two extra slots for a transient root split.
    static constexpr std::size_t node_capacity(std::size_t entries, std::size_t trees) noexcept {
        return entries / minimum + trees + 2;
    }

    [[nodiscard]] bool empty() const noexcept { return root_ == none; }

    template <bool Descending>
    [[nodiscard]] index best(const arena& nodes) const noexcept {
        if (empty()) {
            return none;
        }
        const auto& leaf = nodes[Descending ? last_ : first_];
        return leaf.slots[Descending ? leaf.used - 1 : 0];
    }

    [[nodiscard]] index find(const arena& nodes, Key key) const noexcept {
        auto id = root_;
        while (id != none) {
            const auto& n = nodes[id];
            const auto pos = n.lower_bound(key);
            if (pos < n.used && n.keys[pos] == key) {
                return n.slots[pos];
            }
            id = n.leaf ? none : n.children[pos];
        }
        return none;
    }

    template <class Create>
    index get_or_insert(arena& nodes, Key key, Create&& create) noexcept {
        if (empty()) {
            root_ = first_ = last_ = allocate(nodes, true);
        } else if (nodes[root_].used == max_keys) {
            const auto old = root_;
            root_ = allocate(nodes, false);
            nodes[root_].children[0] = old;
            split(nodes, nodes[root_], 0);
        }

        auto id = root_;
        for (;;) {
            auto& n = nodes[id];
            auto pos = n.lower_bound(key);
            if (pos < n.used && n.keys[pos] == key) {
                return n.slots[pos];
            }
            if (n.leaf) {
                const auto slot = create();
                n.insert(pos, key, slot);
                return slot;
            }
            if (nodes[n.children[pos]].used == max_keys) {
                split(nodes, n, pos);
                if (key == n.keys[pos]) {
                    return n.slots[pos];
                }
                pos += key > n.keys[pos];
            }
            id = n.children[pos];
        }
    }

    // Requires a present key. Merges retain the left node, so first_
    // stays valid until the entire tree is empty.
    void erase(arena& nodes, Key key) noexcept {
        assert(find(nodes, key) != none);
        erase_from(nodes, nodes[root_], key);
        shrink_root(nodes);
    }

    template <bool Descending>
    void pop_best(arena& nodes) noexcept {
        assert(!empty());
        auto& leaf = nodes[Descending ? last_ : first_];
        // Internal entries in a B-tree are distinct from the leaf keys.
        if (leaf.used > minimum) {
            leaf.template erase<true>(Descending ? leaf.used - 1U : 0U);
            return;
        }
        pop_extreme<Descending>(nodes, nodes[root_]);
        shrink_root(nodes);
    }

    template <bool Descending, class Visitor>
    void visit(const arena& nodes, Visitor&& visitor) const {
        if (!empty()) {
            visit_from<Descending>(nodes, root_, visitor);
        }
    }

private:
    static index allocate(arena& nodes, bool leaf) noexcept {
        const auto id = nodes.acquire();
        nodes[id].used = 0;
        nodes[id].leaf = leaf;
        return id;
    }

    void split(arena& nodes, node& parent, unsigned pos) noexcept {
        const auto left_id = parent.children[pos];
        auto& left = nodes[left_id];
        const auto right_id = allocate(nodes, left.leaf);
        auto& right = nodes[right_id];
        std::copy_n(left.keys + minimum + 1, minimum, right.keys);
        std::copy_n(left.slots + minimum + 1, minimum, right.slots);
        if (!left.leaf) {
            std::copy_n(left.children + minimum + 1, minimum + 1, right.children);
        } else if (last_ == left_id) {
            last_ = right_id;
        }
        parent.insert(pos, left.keys[minimum], left.slots[minimum], right_id);
        left.used = right.used = minimum;
    }

    void shrink_root(arena& nodes) noexcept {
        const auto& root = nodes[root_];
        if (root.used == 0) {
            const auto old = root_;
            if (root.leaf) {
                root_ = first_ = last_ = none;
            } else {
                root_ = root.children[0];
            }
            nodes.release(old);
        }
    }

    // Removing an internal entry also uses this path to extract its predecessor.
    template <bool Descending>
    std::pair<Key, index> pop_extreme(arena& nodes, node& n) noexcept {
        if (n.leaf) {
            const unsigned pos = Descending ? n.used - 1U : 0U;
            const std::pair entry{n.keys[pos], n.slots[pos]};
            n.template erase<true>(pos);
            return entry;
        }
        const unsigned pos = Descending ? n.used : 0U;
        auto& child = nodes[n.children[pos]];
        const auto entry = pop_extreme<Descending>(nodes, child);
        if (child.used < minimum) {
            repair(nodes, n, pos);
        }
        return entry;
    }

    void erase_from(arena& nodes, node& n, Key key) noexcept {
        const auto pos = n.lower_bound(key);
        if (n.leaf) {
            n.erase(pos);
            return;
        }
        auto& child = nodes[n.children[pos]];
        if (pos < n.used && n.keys[pos] == key) {
            const auto [price, slot] = pop_extreme<true>(nodes, child);
            n.keys[pos] = price;
            n.slots[pos] = slot;
        } else {
            erase_from(nodes, child, key);
        }
        if (child.used < minimum) {
            repair(nodes, n, pos);
        }
    }

    // A merge absorbs the parent's separator. Otherwise rotate one
    // sibling entry through the parent, moving the boundary child too.
    void repair(arena& nodes, node& parent, unsigned deficient) noexcept {
        assert(parent.used > 0 && deficient <= parent.used);
        const unsigned pos = deficient == 0 ? 0 : deficient - 1;
        const auto left_id = parent.children[pos];
        const auto right_id = parent.children[pos + 1];
        auto& left = nodes[left_id];
        auto& right = nodes[right_id];
        if (unsigned(left.used) + right.used + 1 <= max_keys) {
            left.keys[left.used] = parent.keys[pos];
            left.slots[left.used] = parent.slots[pos];
            ++left.used;
            std::copy_n(right.keys, right.used, left.keys + left.used);
            std::copy_n(right.slots, right.used, left.slots + left.used);
            if (!left.leaf) {
                std::copy_n(right.children, right.used + 1, left.children + left.used);
            } else if (last_ == right_id) {
                last_ = left_id;
            }
            left.used += right.used;
            parent.erase(pos);
            nodes.release(right_id);
        } else if (deficient == pos) {
            left.insert(left.used, parent.keys[pos], parent.slots[pos],
                        right.leaf ? none : right.children[0]);
            parent.keys[pos] = right.keys[0];
            parent.slots[pos] = right.slots[0];
            if (!right.leaf) {
                right.children[0] = right.children[1];
            }
            right.erase(0);
        } else {
            right.insert(0, parent.keys[pos], parent.slots[pos],
                         right.leaf ? none : right.children[0]);
            if (!right.leaf) {
                right.children[0] = left.children[left.used];
            }
            --left.used;
            parent.keys[pos] = left.keys[left.used];
            parent.slots[pos] = left.slots[left.used];
        }
    }

    template <bool Descending, class Visitor>
    static void visit_from(const arena& nodes, index id, Visitor& visitor) {
        const auto& n = nodes[id];
        if (!n.leaf) {
            visit_from<Descending>(nodes, n.children[Descending ? n.used : 0], visitor);
        }
        for (unsigned i = 0; i < n.used; ++i) {
            const auto pos = Descending ? n.used - 1U - i : i;
            visitor(n.slots[pos]);
            if (!n.leaf) {
                visit_from<Descending>(nodes, n.children[Descending ? pos : pos + 1], visitor);
            }
        }
    }

    index root_{none};
    index first_{none};
    index last_{none};
};

} // namespace mazesoba::detail
