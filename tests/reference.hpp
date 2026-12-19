#pragma once

#include <mazesoba/types.hpp>

#include <algorithm>
#include <deque>
#include <functional>
#include <map>
#include <set>
#include <utility>
#include <vector>

namespace reference {

// Executable specification. The only shared pieces are public value types.
// Maps order prices economically, and deques preserve time priority.
template <class Types>
class model {
    using limit = typename Types::limit_order;
    using price = typename Types::price;
    using result = typename Types::apply_result;
    using queue = std::deque<limit>;
    using trade = typename Types::trade;
    using response = std::pair<result, std::vector<trade>>;

public:
    explicit model(std::size_t capacity) : capacity_(capacity) {}

    response apply(limit order) {
        using enum mazesoba::status;
        using enum mazesoba::side;
        if (order.direction != buy && order.direction != sell) {
            return {{invalid_side}, {}};
        }
        if (order.limit.value == 0) {
            return {{invalid_price}, {}};
        }
        if (order.amount.value == 0) {
            return {{invalid_quantity}, {}};
        }
        if (ids_.contains(order.id)) {
            return {{duplicate_id}, {}};
        }
        if (order.direction == buy) {
            return match(order, bids_, asks_, std::less_equal<>{});
        }
        return match(order, asks_, bids_, std::greater_equal<>{});
    }

    response apply(mazesoba::cancel_order cancel) {
        const bool found = erase(bids_, cancel.id) || erase(asks_, cancel.id);
        ids_.erase(cancel.id);
        return {{found ? mazesoba::status::cancelled : mazesoba::status::unknown_id}, {}};
    }

    std::vector<limit> orders() const {
        std::vector<limit> all;
        all.reserve(ids_.size());
        const auto append = [&](const auto& levels) {
            for (const auto& [key, fifo] : levels) {
                all.insert(all.end(), fifo.begin(), fifo.end());
            }
        };
        append(bids_);
        append(asks_);
        return all;
    }

private:
    static bool erase(auto& levels, mazesoba::order_id id) {
        for (auto level = levels.begin(); level != levels.end(); ++level) {
            auto& fifo = level->second;
            auto it = std::ranges::find(fifo, id, &limit::id);
            if (it != fifo.end()) {
                fifo.erase(it);
                if (fifo.empty()) {
                    levels.erase(level);
                }
                return true;
            }
        }
        return false;
    }

    response match(limit incoming, auto& own, auto& opposite, auto crosses) {
        std::vector<trade> trades;
        const auto original = incoming.amount.value;
        while (incoming.amount.value && !opposite.empty()) {
            auto level = opposite.begin();
            if (!crosses(level->first, incoming.limit)) {
                break;
            }
            auto& fifo = level->second;
            auto& maker = fifo.front();
            const auto fill = std::min(incoming.amount, maker.amount);
            trades.push_back({maker.id, incoming.id, level->first, fill});
            incoming.amount.value -= fill.value;
            maker.amount.value -= fill.value;
            if (!maker.amount.value) {
                ids_.erase(maker.id);
                fifo.pop_front();
                if (fifo.empty()) {
                    opposite.erase(level);
                }
            }
        }
        if (incoming.amount.value) {
            if (ids_.size() == capacity_) {
                return {{mazesoba::status::capacity_exceeded}, {}};
            }
            own[incoming.limit].push_back(incoming);
            ids_.insert(incoming.id);
        }
        return {{mazesoba::status::accepted, {original - incoming.amount.value}, incoming.amount},
                std::move(trades)};
    }

    std::size_t capacity_;
    std::set<mazesoba::order_id> ids_;
    std::map<price, queue, std::greater<>> bids_;
    std::map<price, queue, std::less<>> asks_;
};

} // namespace reference
