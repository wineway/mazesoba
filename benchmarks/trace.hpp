#pragma once

#include <mazesoba/types.hpp>

#include <fstream>
#include <stdexcept>
#include <string>
#include <string_view>

namespace bench {

// Trace fields are already scaled. Check the range before narrowing,
// including when a price or quantity uses all 128 bits.
template <mazesoba::representation T>
T scaled_integer(std::string_view field) {
    if (field.empty()) {
        throw std::invalid_argument("missing integer");
    }
    T value = 0;
    for (const char c : field) {
        const auto digit = static_cast<unsigned>(c - '0');
        if (digit > 9 || value > (std::numeric_limits<T>::max() - digit) / 10) {
            throw std::invalid_argument("invalid or out-of-range unsigned integer");
        }
        value = value * 10 + digit;
    }
    return value;
}

template <class Order>
std::variant<Order, mazesoba::cancel_order> parse_command(std::string_view line) {
    const auto field = [&] {
        const auto comma = line.find(',');
        if (comma == line.npos) {
            throw std::invalid_argument("missing field");
        }
        const auto part = line.substr(0, comma);
        line.remove_prefix(comma + 1);
        return part;
    };
    const auto verb = field();
    if (verb == "C") {
        return mazesoba::cancel_order{{scaled_integer<std::uint64_t>(line)}};
    }
    if (verb != "B" && verb != "S") {
        throw std::invalid_argument("expected B, S or C");
    }
    const auto id = scaled_integer<std::uint64_t>(field());
    const auto price = scaled_integer<decltype(Order::limit.value)>(field());
    const auto quantity = scaled_integer<decltype(Order::amount.value)>(line);
    if (!price || !quantity) {
        throw std::invalid_argument("price and quantity must be positive");
    }
    return Order{
        {id}, verb == "B" ? mazesoba::side::buy : mazesoba::side::sell, {price}, {quantity}};
}

template <class Order>
std::size_t read_trace(std::string_view path, auto append) {
    std::ifstream input{std::string(path)};
    if (!input) {
        throw std::runtime_error("cannot open command trace");
    }
    std::string line;
    std::size_t count = 0;
    while (std::getline(input, line)) {
        ++count;
        if (line.ends_with('\r')) {
            line.pop_back();
        }
        try {
            append(parse_command<Order>(line));
        } catch (const std::invalid_argument& e) {
            throw std::invalid_argument("trace line " + std::to_string(count) + ": " + e.what());
        }
    }
    if (input.bad() || !input.eof() || !count) {
        throw std::runtime_error("empty or unreadable command trace");
    }
    return count;
}

} // namespace bench
