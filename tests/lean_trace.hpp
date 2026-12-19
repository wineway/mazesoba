#pragma once

#include "check.hpp"
#include <mazesoba/types.hpp>

#include <fstream>

namespace test {

// Optional line protocol for the Lean oracle. The left side contains only
// inputs. The right side is the exact observation checked by the C++ tests.
class lean_trace {
public:
    lean_trace(int argc, char** argv) {
        CHECK(argc == 1 || argc == 2);
        if (argc == 2) {
            stream_.open(argv[1]);
            CHECK(stream_);
        }
    }

    explicit operator bool() const { return stream_.is_open(); }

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
        if (stream_.is_open()) {
            stream_.close();
            CHECK(stream_);
        }
    }

private:
    std::ofstream stream_;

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
