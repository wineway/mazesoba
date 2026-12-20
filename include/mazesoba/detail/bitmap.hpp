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

    template <bool Descending, class Visitor>
    void visit(Visitor&& visitor) const {
        if (depth_) {
            visit_word<Descending>(depth_ - 1, 0, visitor);
        }
    }

    void clear() noexcept { std::fill(words_.begin(), words_.end(), 0); }
    [[nodiscard]] std::size_t bytes() const noexcept {
        return words_.capacity() * sizeof(std::uint64_t);
    }

private:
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

    std::pmr::vector<std::uint64_t> words_;
    std::array<std::size_t, 6> offsets_{};
    unsigned depth_{};
};

} // namespace mazesoba::detail
