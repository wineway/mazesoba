#pragma once

#include <compare>
#include <concepts>
#include <cstddef>
#include <cstdint>
#include <limits>
#include <variant>
#include <vector>

namespace mazesoba {

using uint128_t = __uint128_t;

// In strict C++ mode the standard library need not classify __uint128_t
// as an integral type. Only the two exact storage types are supported.
template <class T>
concept representation = std::same_as<T, std::uint64_t> || std::same_as<T, uint128_t>;

namespace detail {
template <class Tag, representation Rep>
struct integer {
    using rep = Rep;
    Rep value{};
    constexpr auto operator<=>(const integer&) const = default;
};

struct id_tag;
template <unsigned Precision>
struct price_tag;
template <unsigned Precision>
struct quantity_tag;
} // namespace detail

using order_id = detail::integer<detail::id_tag, std::uint64_t>;

enum class side : std::uint8_t { buy, sell };

enum class tree_kind : std::uint8_t { bplus, btree };

enum class window_mode : std::uint8_t { fixed, manual, adaptive };

struct tracking_options {
    std::uint32_t sample_interval{64};
    std::uint32_t confirmations{3};
};

enum class window_error : std::uint8_t { none, invalid_target };

template <class Price>
struct window_step_result {
    Price start;
    bool reached;
    std::uint8_t entered{};
    std::uint8_t left{};
    window_error error{};
    bool operator==(const window_step_result&) const = default;
};

enum class id_index_kind : std::uint8_t { linear, grouped };

enum class maker_lookup : std::uint8_t { by_id, by_slot, home_lane, bucket };

enum class order_storage : std::uint8_t { flat, shared_blocks, exclusive_blocks };

inline constexpr auto default_order_storage = order_storage::flat;

enum class hash_mode : std::uint8_t { scalar, simd };

enum class prefetch_schedule : std::uint8_t { block, staggered, two_stage, three_stage };

// Compile-time choices for sparse nodes. Unsupported targets use ordinary
// comparisons and moves. These settings never enter a logical snapshot.
struct tree_options {
    bool simd_search{};
    bool masked_shifts{};
    bool split_prices{};
};

// Compile-time policies for order_book_with. Capacity and the initial
// price range belong to the book's runtime config.
struct book_options {
    bool hybrid{true};
    tree_kind tree{tree_kind::bplus};
    id_index_kind ids{id_index_kind::linear};
    tree_options nodes{};
    maker_lookup maker{maker_lookup::by_id};
    order_storage storage{default_order_storage};
    window_mode window{window_mode::fixed};
    tracking_options tracking{};
};

inline constexpr book_options default_book_options{};

struct cancel_order {
    order_id id;
    bool operator==(const cancel_order&) const = default;
};

enum class status : std::uint8_t {
    accepted,
    cancelled,
    invalid_side,
    invalid_price,
    invalid_quantity,
    duplicate_id,
    unknown_id,
    capacity_exceeded
};

struct discard_trades {
    constexpr void operator()(const auto&) const noexcept {}
};

struct snapshot_header {
    std::uint32_t version;
    std::uint8_t price_precision;
    std::uint8_t quantity_precision;
    std::uint8_t price_bits;
    std::uint8_t quantity_bits;
    std::uint32_t max_orders;
    std::uint32_t order_count;
    bool operator==(const snapshot_header&) const = default;
};

enum class snapshot_error : std::uint8_t {
    none,
    not_empty,
    incompatible,
    invalid_count,
    invalid_order,
    duplicate_id,
    invalid_ordering,
    crossed_book
};

template <unsigned PricePrecision, unsigned QuantityPrecision, representation PriceRep,
          representation QuantityRep>
    requires(PricePrecision <= std::numeric_limits<PriceRep>::digits10 &&
             QuantityPrecision <= std::numeric_limits<QuantityRep>::digits10)
struct book_types {
    static constexpr unsigned price_precision = PricePrecision;
    static constexpr unsigned quantity_precision = QuantityPrecision;
    using price_rep = PriceRep;
    using quantity_rep = QuantityRep;
    using price = detail::integer<detail::price_tag<PricePrecision>, PriceRep>;
    using quantity = detail::integer<detail::quantity_tag<QuantityPrecision>, QuantityRep>;
    using window_step = window_step_result<price>;

    struct config {
        std::size_t max_orders;
        price dense_start{};
        std::size_t dense_width{};
        // Shared blocks only. Zero reserves ceil(2.5 * max_orders), capped at UINT32_MAX.
        std::size_t order_slots{};
    };

    struct limit_order {
        order_id id;
        side direction;
        price limit;
        quantity amount;
        bool operator==(const limit_order&) const = default;
    };

    using command = std::variant<limit_order, cancel_order>;

    struct trade {
        order_id maker;
        order_id taker;
        price execution_price;
        quantity amount;
        bool operator==(const trade&) const = default;
    };

    struct apply_result {
        status code;
        quantity filled{};
        quantity remaining{};
        bool operator==(const apply_result&) const = default;
    };

    struct snapshot {
        snapshot_header header;
        std::vector<limit_order> orders;
        bool operator==(const snapshot&) const = default;
    };
};

} // namespace mazesoba
