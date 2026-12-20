#include "check.hpp"
#include "lean_trace.hpp"
#include "policies.hpp"

#include <array>
#include <fstream>
#include <span>
#include <string_view>

namespace {
using namespace mazesoba;
using u32 = std::uint32_t;
using u64 = std::uint64_t;

void number(std::ostream& out, uint128_t value) {
    char digits[39];
    auto pos = std::end(digits);
    do {
        *--pos = static_cast<char>('0' + value % 10);
        value /= 10;
    } while (value);
    out << ' ';
    out.write(pos, std::end(digits) - pos);
}

template <class Key>
void manual(std::ostream& out, u32 width) {
    constexpr Key max = std::numeric_limits<Key>::max();
    constexpr Key mid = sizeof(Key) == 16 ? static_cast<Key>(uint128_t{1} << 64) : max / 2;
    const std::array<Key, 14> keys{1,   2,   64,  65,  100,     101,     102,
                                   106, 107, 108, 109, mid - 1, mid + 1, max};
    constexpr u32 bids = 7;
    detail::price_index<Key, true, tree_kind::bplus, tree_options{}, true> prices(
        keys.size(), 100, width, std::pmr::get_default_resource());
    out << "W " << sizeof(Key) * 8 << ' ' << width << " 100 " << bids;
    for (u32 i = 0; i < keys.size(); ++i) {
        number(out, keys[i]);
        auto make = [i] {
            return i;
        };
        CHECK((i < bids ? prices.template get_or_insert<side::buy>(keys[i], make)
                        : prices.template get_or_insert<side::sell>(keys[i], make)) == i);
    }
    out << '\n';
    const Key last = max - (width ? width - 1 : 0);
    const std::array<Key, 8> goals{102, 0, max, last, mid, 100, 101, last};
    for (unsigned i = 0; i < 128; ++i) {
        const auto target = goals[i / 16];
        const auto moved = prices.step_toward(target, [&](u32 slot) { return keys[slot]; });
        out << 'M';
        number(out, target);
        number(out, moved.start);
        out << ' ' << prices.head() << ' ' << moved.reached << ' ' << +moved.entered << ' '
            << +moved.left << ' ' << static_cast<unsigned>(moved.error) << ' '
            << prices.template best<side::buy>() << ' ' << prices.template best<side::sell>();
        const auto visit = [&](u32 id) {
            out << ' ' << id;
        };
        prices.template visit<side::buy>(visit);
        prices.template visit<side::sell>(visit);
        out << '\n';
    }
}

template <class Key, tracking_options Tracking>
void adaptive(std::ostream& out, u32 width) {
    using book = test::book<false, Key, u64, true, tree_kind::bplus, id_index_kind::linear, 2, 3,
                            default_order_storage, window_mode::adaptive, Tracking>;
    using order = typename book::limit_order;
    constexpr Key max = std::numeric_limits<Key>::max();
    constexpr Key middle = max / 2;
    book b({16, {100}, width});
    out << "A " << sizeof(Key) * 8 << ' ' << width << " 100 " << Tracking.sample_interval << ' '
        << Tracking.confirmations << '\n';
    test::lean_trace trace(out);
    const auto apply = [&](const typename book::command& cmd) {
        std::array<typename book::trade, 16> fills;
        std::size_t count = 0;
        const auto result = b.apply(cmd, [&](const auto& trade) noexcept {
            CHECK(count < fills.size());
            fills[count++] = trade;
        });
        out << 'C';
        number(out, b.window_start().value);
        if (const auto target = b.window_target()) {
            number(out, target->value);
        } else {
            out << " -";
        }
        out << ' ';
        trace.command(cmd, result, std::span(fills).first(count), b);
    };
    for (const Key p : std::array<Key, 6>{500, 1, middle, middle - 100, max - 1, 107}) {
        apply(order{{1}, side::buy, {p}, {1000}});
        apply(order{{2}, side::sell, {p + 1}, {1000}});
        for (unsigned i = 0; i < 256; ++i) {
            if (i % 11 == 0) {
                apply(cancel_order{{9}});
            } else {
                apply(order{{3}, side::buy, {p + 1}, {1}});
            }
        }
        apply(cancel_order{{1}});
        apply(cancel_order{{2}});
    }
    // Rotate two orders per level while a distant full book is tracking.
    // Both sweeps cross four price levels. The second consumes the residual.
    for (const Key p : std::array<Key, 2>{max - 5, 101}) {
        const auto post = [&](u64 i) {
            const auto price = i < 8 ? p - i / 2 : p + 1 + (i - 8) / 2;
            apply(order{{i}, i < 8 ? side::buy : side::sell, {price}, {3}});
        };
        for (u64 i = 0; i < 16; ++i) {
            post(i);
        }
        for (u64 i = 0; i < 108; ++i) {
            const auto id = (i * 7) % 16;
            apply(cancel_order{{id}});
            post(id);
        }
        apply(cancel_order{{1}});
        post(1);
        post(1);
        apply(order{{17}, side::buy, {p - 5}, {1}});
        apply(order{{18}, side::sell, {0}, {1}});
        apply(cancel_order{{19}});
        apply(order{{20}, side::buy, {p + 4}, {25}});
        apply(order{{21}, side::sell, {p - 3}, {25}});
        CHECK(b.empty());
    }
}
} // namespace

int main(int argc, char** argv) {
    CHECK(argc == 3 && std::string_view(argv[1]) == "--lean-trace");
    std::ofstream out(argv[2]);
    CHECK(out);
    for (const auto w : {0U, 1U, 2U, 8U, 63U, 64U, 65U, 201U, 4095U, 4096U, 4097U, 8192U}) {
        manual<u64>(out, w);
        manual<uint128_t>(out, w);
    }
    for (const auto width : {0U, 3U, 4U, 65U, 4097U}) {
        adaptive<u64, tracking_options{}>(out, width);
        adaptive<uint128_t, tracking_options{}>(out, width);
        adaptive<u64, tracking_options{2, 2}>(out, width);
        adaptive<uint128_t, tracking_options{1, 1}>(out, width);
    }
    out.close();
    CHECK(out);
}
