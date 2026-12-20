#pragma once

#include <mazesoba/detail/pool.hpp>
#include <mazesoba/types.hpp>

#include <algorithm>
#include <optional>

namespace mazesoba::detail {

// The clock counts successful commands, including those without usable
// quotes. A pause clears confirmation and movement, not the sample phase.
template <representation Key, tracking_options Options>
class window_tracker {
public:
    [[nodiscard]] std::optional<Key> target() const noexcept {
        return pending() ? std::optional{target_} : std::nullopt;
    }

    void stop() noexcept { seen_ = 0; }

    // Most commands have no streak to invalidate and no pending move.
    // Defer even loading the quotes and bounds until they are needed.
    [[nodiscard]] bool tick() noexcept { return --remaining_ == 0 || seen_ != 0; }

    // Zero is an invalid order price and represents an empty side. The
    // target itself can be zero. A full confirmation count marks it live.
    [[nodiscard]] bool observe(Key start, index width, Key bid, Key ask) noexcept {
        return tick() && sample(start, width, bid, ask);
    }

    [[nodiscard]] bool sample(Key start, index width, Key bid, Key ask) noexcept {
        const bool due = remaining_ == 0;
        if (due) {
            remaining_ = Options.sample_interval;
        }
        const auto quarter = width / 4;
        if (!bid || !ask || !quarter || ask - bid > quarter) {
            stop();
            return false;
        }
        if (!due) {
            return pending();
        }

        const Key mid = bid + (ask - bid) / 2;
        const Key goal = std::min(mid < width / 2 ? Key{} : mid - width / 2,
                                  std::numeric_limits<Key>::max() - (width - 1));
        if (goal == start) {
            stop();
            return false;
        }
        const bool right = goal > start;
        if (pending()) {
            if (right == (target_ > start)) {
                if (std::max(goal, target_) - std::min(goal, target_) >= quarter) {
                    target_ = goal;
                }
                return true;
            }
            stop(); // This sample may be the first confirmation in the other direction.
        }

        if (mid >= start + quarter && mid <= start + (width - 1 - quarter)) {
            seen_ = 0;
            return false;
        }
        // The start stays fixed throughout a streak. The last sampled
        // goal therefore encodes its direction until confirmation.
        if (right != (target_ > start)) {
            seen_ = 0;
        }
        target_ = goal;
        ++seen_;
        return pending();
    }

private:
    [[nodiscard]] bool pending() const noexcept { return seen_ == Options.confirmations; }
    Key target_{};
    index remaining_{Options.sample_interval}, seen_{};
};

} // namespace mazesoba::detail
