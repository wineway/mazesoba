#pragma once

#include "check.hpp"
#include <mazesoba/types.hpp>

#include <algorithm>
#include <fstream>
#include <iostream>
#include <optional>
#include <string_view>
#include <variant>

namespace test {

// Optional line protocol for the Lean oracle. The left side contains only
// inputs. The right side is the exact observation checked by the C++ tests.
class lean_trace {
public:
    lean_trace(int argc, char** argv) {
        if (argc != 1) {
            CHECK(argc == 3 && std::string_view(argv[1]) == "--lean-trace");
            file_.open(argv[2]);
            CHECK(stream_);
        }
    }

    explicit lean_trace(std::ostream& out) : stream_(out) {}

    explicit operator bool() const { return &stream_ != &file_ || file_.is_open(); }

    void start(const auto& book) {
        const auto h = book.metadata();
        stream_ << "V1";
        config(h);
        stream_ << '\n';
    }

    void restore(mazesoba::snapshot_header h, const auto& entries, mazesoba::snapshot_error result,
                 const auto& target) {
        stream_ << 'S';
        number(h.version);
        config(h);
        number(h.order_count);
        for (const auto& e : entries) {
            entry(e);
        }
        stream_ << "| E";
        number(static_cast<unsigned>(result));
        state(target);
        finish();
    }

    void command(const auto& cmd, const auto& result, const auto& trades, const auto& book) {
        const auto id = input(cmd);
        stream_ << '|';
        for (const auto& t : trades) {
            trade(t);
        }
        response(result);
        state(book);
        if (book.capacity() == 2) {
            for (unsigned i = 0; i < 3; ++i) {
                query(book, {i});
            }
        } else {
            query(book, id);
        }
        finish();
    }

    void ready(const auto& commands, const auto& events, const auto& book) {
        stream_ << 'A';
        for (const auto& cmd : commands) {
            stream_ << ' ';
            input(cmd);
        }
        stream_ << '|';
        for (const auto& event : events) {
            std::visit(
                [&](const auto& item) {
                    if constexpr (requires { item.maker; }) {
                        trade(item);
                    } else {
                        response(item);
                    }
                },
                event);
        }
        state(book);
        finish();
    }

    void close() {
        if (file_.is_open()) {
            file_.close();
            CHECK(file_);
        }
    }

    // On a C++ disagreement retain the last common state and both observations,
    // even for a policy that does not normally export its duplicate trace.
    [[noreturn]] static void mismatch(const auto& book, const auto& before, const auto& expected,
                                      auto write) {
        lean_trace dump(std::cerr);
        auto h = book.metadata();
        h.order_count = static_cast<std::uint32_t>(before.size());
        dump.stream_ << "\nBEGIN MAZESOBA MISMATCH\n";
        dump.start(book);
        dump.restore(h, before, mazesoba::snapshot_error::none, view{before, book.capacity()});
        write(dump, book, true);
        write(dump, view{expected, book.capacity()}, false);
        dump.stream_ << "END MAZESOBA MISMATCH\n" << std::flush;
        std::abort();
    }

private:
    std::ofstream file_;
    std::ostream& stream_ = file_;

    // Reconstruct reference queries directly from its ordered entries.
    template <class Orders>
    struct view {
        using order = typename Orders::value_type;
        const Orders& rows;
        std::size_t max_orders;

        auto capacity() const { return max_orders; }
        auto size() const { return rows.size(); }
        void visit_orders(auto visit) const { std::ranges::for_each(rows, visit); }

        std::optional<order> find(mazesoba::order_id id) const {
            const auto it = std::ranges::find(rows, id, &order::id);
            if (it == rows.end()) {
                return std::nullopt;
            }
            return *it;
        }

        std::optional<decltype(order::limit)> best(mazesoba::side direction) const {
            const auto it = std::ranges::find(rows, direction, &order::direction);
            if (it == rows.end()) {
                return std::nullopt;
            }
            return it->limit;
        }
        auto best_bid() const { return best(mazesoba::side::buy); }
        auto best_ask() const { return best(mazesoba::side::sell); }
    };

    void number(mazesoba::uint128_t x) {
        char digits[40];
        auto end = digits + sizeof(digits);
        auto p = end;
        do {
            *--p = static_cast<char>('0' + x % 10);
            x /= 10;
        } while (x);
        *--p = ' ';
        stream_.write(p, end - p);
    }

    void config(mazesoba::snapshot_header h) {
        number(h.price_precision);
        number(h.quantity_precision);
        number(h.price_bits);
        number(h.quantity_bits);
        number(h.max_orders);
    }

    void entry(const auto& o) {
        number(o.id.value);
        number(static_cast<unsigned>(o.direction));
        number(o.limit.value);
        number(o.amount.value);
    }

    mazesoba::order_id input(const auto& cmd) {
        if (const auto* c = std::get_if<mazesoba::cancel_order>(&cmd)) {
            stream_ << 'C';
            number(c->id.value);
            return c->id;
        }
        stream_ << 'L';
        const auto& o = std::get<0>(cmd);
        entry(o);
        return o.id;
    }

    void trade(const auto& t) {
        stream_ << " T";
        number(t.maker.value);
        number(t.taker.value);
        number(t.execution_price.value);
        number(t.amount.value);
    }

    void response(const auto& r) {
        stream_ << " R";
        number(static_cast<unsigned>(r.code));
        number(r.filled.value);
        number(r.remaining.value);
    }

    void state(const auto& book) {
        stream_ << " B";
        number(book.size());
        const auto bid = book.best_bid();
        const auto ask = book.best_ask();
        number(bid ? bid->value : 0);
        number(ask ? ask->value : 0);
        book.visit_orders([&](const auto& o) { entry(o); });
    }

    void query(const auto& book, mazesoba::order_id id) {
        stream_ << " F";
        number(id.value);
        if (const auto o = book.find(id)) {
            entry(*o);
        }
    }

    void finish() {
        stream_ << '\n';
        CHECK(stream_);
    }
};

} // namespace test
