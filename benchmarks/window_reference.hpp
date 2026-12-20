#pragma once

#include "digest.hpp"
#include "window_workload.hpp"

#include <list>
#include <map>
#include <unordered_map>

namespace bench::window {

struct movement {
    std::size_t command_no;
    u64 start, target;
    bool operator==(const movement&) const = default;
};

struct trajectory {
    u64 initial{};
    std::vector<movement> moves;
    u64 first{}, catchup_sum{}, catchup_max{}, retargets{}, stopped{};
    std::optional<u64> pending;

    // Count observed commands from a target's first appearance to arrival,
    // including skipped service slots. Retargeting starts a new interval.
    void observe(std::size_t i, u64 previous, u64 current, u64 goal) {
        if (current == previous && current == goal) {
            stopped += pending.has_value();
            pending.reset();
            return;
        }
        if (pending != goal) {
            retargets += pending.has_value();
            first = i;
            pending = goal;
        }
        if (current != previous) {
            moves.push_back({i, current, goal});
            if (goal == current) {
                const auto count = i - first + 1;
                catchup_sum += count;
                catchup_max = std::max(catchup_max, count);
                pending.reset();
            }
        }
    }
    bool operator==(const trajectory&) const = default;
};

using queue = std::list<order>;
using levels = std::map<u64, queue>;
enum class access { lookup, insert, erase };

// A get_or_insert counts once whether it creates a level or not. An erase
// includes pop_best. Resolving the new best is part of that same operation.
struct coverage {
    u64 start, width;
    const trajectory& path;
    u64 accesses{}, dense{}, inserts{}, deletes{}, entries{}, exits{}, reversals{};
    u64 both{}, jumps{}, lag{}, max_lag{}, longest{}, streak{}, arrivals{};
    int direction{};

    void record(u64 key, access what) {
        ++accesses;
        if (key >= start && key - start < width) {
            ++dense;
        } else {
            inserts += what == access::insert;
            deletes += what == access::erase;
        }
    }

    // Check the engine's actual movement against the ordered maps. Each
    // side independently limits the proposed move, with no bitmap probes.
    void advance(const movement& move, const levels& bids, const levels& asks) {
        const auto high = start + (width - 1);
        const bool right = move.target > start;
        auto distance = right ? move.target - start : start - move.target;
        u64 leave{}, enter{};
        const auto nearer = [](u64& value, u64 candidate) {
            if (!value || candidate < value) {
                value = candidate;
            }
        };
        for (const auto* book : {&bids, &asks}) {
            const auto low_edge = book->lower_bound(start);
            const auto high_edge = book->upper_bound(high);
            if (low_edge != high_edge) {
                nearer(leave, right ? low_edge->first - start + 1
                                    : high - std::prev(high_edge)->first + 1);
            }
            if (right && high_edge != book->end()) {
                nearer(enter, high_edge->first - high);
            }
            if (!right && low_edge != book->begin()) {
                nearer(enter, start - std::prev(low_edge)->first);
            }
        }
        if (leave) {
            distance = std::min(distance, leave);
        }
        if (enter) {
            distance = std::min(distance, enter);
        }
        if (!distance || move.start != (right ? start + distance : start - distance)) {
            throw std::runtime_error("window bypassed an occupied price");
        }
        entries += distance == enter;
        exits += distance == leave;
        both += distance == leave && distance == enter;
        jumps += distance > width;
        const auto dir = right ? 1 : -1;
        reversals += direction == -dir;
        direction = dir;
        start = move.start;
        const auto remaining = right ? move.target - start : start - move.target;
        lag += remaining;
        max_lag = std::max(max_lag, remaining);
        longest = std::max(longest, ++streak);
        if (remaining == 0) {
            ++arrivals;
            streak = 0;
        }
    }
};

// Independent uncrossed map/list oracle. The ID iterator makes million-order
// cancellations affordable. All of this work is outside both timed passes.
class reference {
public:
    digest replay(const input& trace, std::vector<coverage>& policies) {
        ids_.reserve(trace.capacity);
        std::vector<std::size_t> cursor(policies.size());
        for (std::size_t i = 0; i < trace.log.size(); ++i) {
            if (i == trace.warm) {
                measured_ = &policies;
                digest_.fills = 0;
            }
            std::visit([&](auto cmd) { apply(cmd); }, trace.log[i]);
            if (ids_.size() > trace.capacity) {
                throw std::runtime_error("capacity exceeded by workload");
            }
            if (measured_) {
                for (std::size_t p = 0; p < policies.size(); ++p) {
                    auto& stats = policies[p];
                    const auto& path = stats.path.moves;
                    auto& next = cursor[p];
                    if (next < path.size() && path[next].command_no == i - trace.warm) {
                        stats.advance(path[next++], bids_, asks_);
                    } else {
                        stats.streak = 0;
                    }
                }
            }
        }
        for (std::size_t p = 0; p < policies.size(); ++p) {
            if (cursor[p] != policies[p].path.moves.size()) {
                throw std::runtime_error("incomplete window trajectory");
            }
        }
        digest_.live = static_cast<unsigned>(ids_.size());
        const auto visit = [&](const auto& item) {
            for (const auto& maker : item.second) {
                digest_.record(maker.id.value, static_cast<u64>(maker.direction));
                digest_.record(maker.limit.value, maker.amount.value);
            }
        };
        std::for_each(bids_.rbegin(), bids_.rend(), visit);
        std::for_each(asks_.begin(), asks_.end(), visit);
        return digest_;
    }

    u64 cache_hits{}, kept_cancels{}, partial_fills{}, kept_fills{};

private:
    levels bids_, asks_;
    std::unordered_map<u64, queue::iterator> ids_;
    std::vector<coverage>* measured_{};
    digest digest_;

    void record(u64 key, access what) {
        if (measured_) {
            for (auto& stats : *measured_) {
                stats.record(key, what);
            }
        }
    }

    void apply(cancel_order c) {
        const auto id = ids_.find(c.id.value);
        if (id == ids_.end()) {
            throw std::runtime_error("unknown ID in window trace");
        }
        const auto it = id->second;
        auto& own = it->direction == buy ? bids_ : asks_;
        const auto level = own.find(it->limit.value);
        level->second.erase(it);
        ids_.erase(id);
        if (level->second.empty()) {
            record(level->first, access::erase);
            own.erase(level);
        } else if (measured_) {
            ++kept_cancels;
        }
        digest_.consume(types::apply_result{mazesoba::status::cancelled});
    }

    void apply(order in) {
        if (ids_.contains(in.id.value)) {
            throw std::runtime_error("duplicate ID in window trace");
        }
        const bool bid = in.direction == buy;
        auto& contra = bid ? asks_ : bids_;
        const auto original = in.amount.value;
        while (in.amount.value && !contra.empty()) {
            const auto best = bid ? contra.begin() : std::prev(contra.end());
            if (bid ? best->first > in.limit.value : best->first < in.limit.value) {
                break;
            }
            auto& maker = best->second.front();
            const auto size = std::min(in.amount.value, maker.amount.value);
            digest_(types::trade{maker.id, in.id, maker.limit, {size}});
            in.amount.value -= size;
            maker.amount.value -= size;
            if (maker.amount.value) {
                partial_fills += measured_ != nullptr;
            } else {
                ids_.erase(maker.id.value);
                best->second.pop_front();
                if (best->second.empty()) {
                    record(best->first, access::erase);
                    contra.erase(best);
                } else if (measured_) {
                    ++kept_fills;
                }
            }
        }
        if (in.amount.value) {
            auto& own = bid ? bids_ : asks_;
            const auto key = in.limit.value;
            const bool cached =
                !own.empty() && key == (bid ? own.rbegin()->first : own.begin()->first);
            const auto [where, created] = own.try_emplace(key);
            if (cached) {
                cache_hits += measured_ != nullptr;
            } else {
                record(key, created ? access::insert : access::lookup);
            }
            ids_.emplace(in.id.value, where->second.insert(where->second.end(), in));
        }
        digest_.consume(types::apply_result{
            mazesoba::status::accepted, {original - in.amount.value}, in.amount});
    }
};

} // namespace bench::window
