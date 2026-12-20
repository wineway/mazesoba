#pragma once

#include <mazesoba/detail/pool.hpp>

#include <algorithm>
#include <array>
#include <bit>

namespace mazesoba::detail {

// Each set bit above layer 0 represents a nonempty word one layer below.
// All layers fit in six offsets for the supported 32-bit dense width.
class bitmap {
public:
    bitmap(index width, std::pmr::memory_resource* resource) : words_(resource) {
        std::size_t count = width;
        std::size_t total = 0;
        while (count) {
            offsets_[depth_++] = total;
            count = (count + 63) >> 6;
            total += count;
            if (count == 1) {
                break;
            }
        }
        words_.resize(total);
    }

    void set(index bit) noexcept { edit<true>(bit); }
    void reset(index bit) noexcept { edit<false>(bit); }

    // For a known extremum the first nonempty word on its path contains
    // the successor. A single occupied neighbor avoids the upper layers.
    template <bool Descending>
    [[nodiscard]] index pop_best(index bit) noexcept {
        assert(bit != none && bit == best<Descending>());
        for (unsigned layer = 0; layer < depth_; ++layer) {
            auto& word = words_[offsets_[layer] + (bit >> 6)];
            if (!update<false>(word, bit)) {
                return descend<Descending>(layer, bit >> 6, word);
            }
            bit >>= 6;
        }
        return none;
    }

    template <bool Descending>
    [[nodiscard]] index best() const noexcept {
        if (!depth_ || words_.back() == 0) {
            return none;
        }
        return descend<Descending>(depth_ - 1, 0, words_.back());
    }

    // The current best is known, so its successor is the first remaining
    // bit in the same direction, wrapping once at the physical boundary.
    template <bool Descending>
    [[nodiscard]] index pop_circular(index bit, index width) noexcept {
        assert(bit < width);
        auto& word = words_[bit >> 6];
        if (update<false>(word, bit)) {
            propagate<false>(bit);
        } else if (const auto rest = word & (Descending ? through(bit) : from(bit))) {
            return (bit & ~index{63}) | extreme<Descending>(rest);
        }
        const auto after = Descending ? best<true>(0, bit) : best<false>(bit + 1, width);
        return after == none ? best<Descending>() : after;
    }

    // Start at the near boundary of [first, last). When the rest of that
    // word is empty, its parent skips it. The far boundary can be checked
    // once after descending to the first candidate in price order.
    template <bool Descending>
    [[nodiscard]] index best(index first, index last) const noexcept {
        if (first >= last || !depth_ || !words_.back()) {
            return none;
        }
        auto near = Descending ? last - 1 : first;
        auto far = Descending ? first : last - 1;
        for (unsigned layer = 0; layer < depth_; ++layer) {
            const auto pos = near >> 6;
            const auto word =
                words_[offsets_[layer] + pos] & (Descending ? through(near) : from(near));
            if (word) {
                const auto bit = descend<Descending>(layer, pos, word);
                return first <= bit && bit < last ? bit : none;
            }
            far >>= 6;
            if (pos == far) {
                break;
            }
            near = Descending ? pos - 1 : pos + 1;
        }
        return none;
    }

    template <bool Descending, class Visitor>
    void visit(Visitor&& visitor) const {
        if (depth_) {
            visit_word<Descending>(depth_ - 1, 0, visitor);
        }
    }

    template <bool Descending, class Visitor>
    void visit(index first, index last, Visitor&& visitor) const {
        if (first < last && depth_) {
            visit_range<Descending>(depth_ - 1, 0, first, last - 1, visitor);
        }
    }

    void clear() noexcept { std::fill(words_.begin(), words_.end(), 0); }
    [[nodiscard]] std::size_t bytes() const noexcept {
        return words_.capacity() * sizeof(std::uint64_t);
    }

private:
    static constexpr std::uint64_t from(index i) noexcept { return ~std::uint64_t{} << (i & 63); }
    static constexpr std::uint64_t through(index i) noexcept {
        return ~std::uint64_t{} >> (63 - (i & 63));
    }

    // Return true when the parent may need updating.
    template <bool Set>
    static bool update(std::uint64_t& word, index bit) noexcept {
        const auto mask = std::uint64_t{1} << (bit & 63);
        if constexpr (Set) {
            const auto before = word;
            word |= mask;
            return !before;
        } else {
            word &= ~mask;
            return !word;
        }
    }

    template <bool Set>
    void edit(index bit) noexcept {
        // Layer zero starts at offset zero and usually ends the edit.
        if (!depth_ || !update<Set>(words_[bit >> 6], bit)) {
            return;
        }
        propagate<Set>(bit);
    }

    template <bool Set>
    void propagate(index bit) noexcept {
        for (unsigned layer = 1; layer < depth_; ++layer) {
            bit >>= 6;
            if (!update<Set>(words_[offsets_[layer] + (bit >> 6)], bit)) {
                break;
            }
        }
    }

    template <bool Descending>
    [[nodiscard]] index descend(unsigned layer, index pos, std::uint64_t word) const noexcept {
        pos = (pos << 6) | extreme<Descending>(word);
        while (layer) {
            word = words_[offsets_[--layer] + pos];
            pos = (pos << 6) | extreme<Descending>(word);
        }
        return pos;
    }

    template <bool Descending>
    static index extreme(std::uint64_t word) noexcept {
        assert(word != 0);
        if constexpr (Descending) {
            return static_cast<index>(63 - std::countl_zero(word));
        } else {
            return static_cast<index>(std::countr_zero(word));
        }
    }

    template <bool Descending, class Visitor>
    void visit_word(unsigned layer, index pos, Visitor& visitor) const {
        auto word = words_[offsets_[layer] + pos];
        while (word) {
            const auto bit = extreme<Descending>(word);
            const auto child = (pos << 6) | bit;
            if (layer == 0) {
                visitor(child);
            } else {
                visit_word<Descending>(layer - 1, child, visitor);
            }
            word &= ~(std::uint64_t{1} << bit);
        }
    }

    template <bool Descending, class Visitor>
    void visit_range(unsigned layer, index pos, index first, index end, Visitor& visitor) const {
        const auto low = first >> (layer * 6);
        const auto high = end >> (layer * 6);
        auto word = words_[offsets_[layer] + pos];
        if (pos == (low >> 6)) {
            word &= from(low);
        }
        if (pos == (high >> 6)) {
            word &= through(high);
        }
        while (word) {
            const auto bit = extreme<Descending>(word);
            const auto child = (pos << 6) | bit;
            if (layer == 0) {
                visitor(child);
            } else if (child == low || child == high) {
                visit_range<Descending>(layer - 1, child, first, end, visitor);
            } else {
                visit_word<Descending>(layer - 1, child, visitor);
            }
            word &= ~(std::uint64_t{1} << bit);
        }
    }

    std::pmr::vector<std::uint64_t> words_;
    std::array<std::size_t, 6> offsets_{};
    unsigned depth_{};
};

} // namespace mazesoba::detail
