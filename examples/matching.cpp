#include <mazesoba/order_book.hpp>

#include <array>
#include <cstdio>

int main() {
    using namespace mazesoba;
    using book = order_book<2, 3>;
    book orders({.max_orders = 1024, .dense_start = {9900}, .dense_width = 201});
    const auto maker = orders.apply(book::limit_order{{1}, side::sell, {10000}, {125}});
    if (maker.code != status::accepted) {
        return 1;
    }
    auto report = [](const book::trade& fill) noexcept {
        std::printf("maker=%llu taker=%llu price=%llu quantity=%llu\n",
                    static_cast<unsigned long long>(fill.maker.value),
                    static_cast<unsigned long long>(fill.taker.value),
                    static_cast<unsigned long long>(fill.execution_price.value),
                    static_cast<unsigned long long>(fill.amount.value));
    };
    const auto taker = orders.apply(book::limit_order{{2}, side::buy, {10100}, {200}}, report);
    if (taker.remaining.value != 75) {
        return 1;
    }

    const auto checkpoint = orders.capture();
    using pure_book = order_book<2, 3, std::uint64_t, std::uint64_t, false>;
    pure_book restored({.max_orders = 1024});
    if (restored.restore(checkpoint) != snapshot_error::none) {
        return 1;
    }
    // Commands after the checkpoint are already available in log order.
    const std::array<pure_book::command, 3> suffix{
        cancel_order{{2}}, pure_book::limit_order{{2}, side::buy, {9900}, {50}}, cancel_order{{2}}};
    constexpr std::array expected{status::cancelled, status::accepted, status::cancelled};
    for (std::size_t i = 0; i < suffix.size(); ++i) {
        if (i + 1 < suffix.size()) {
            restored.prefetch(suffix[i + 1]);
        }
        if (restored.apply(suffix[i]).code != expected[i]) {
            return 1;
        }
    }
    return restored.empty() ? 0 : 1;
}
