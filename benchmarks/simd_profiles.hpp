#pragma once

#include <mazesoba/types.hpp>

#include <string_view>

namespace bench::profiles {

// A named profile fixes the policies for its benchmark translation unit.
struct profile {
    std::string_view name;
    mazesoba::tree_options nodes{};
    mazesoba::maker_lookup maker = mazesoba::maker_lookup::by_id;
    bool ready{};
    mazesoba::hash_mode hash = mazesoba::hash_mode::scalar;
    mazesoba::prefetch_schedule hints = mazesoba::prefetch_schedule::block;
    mazesoba::order_storage storage = mazesoba::default_order_storage;
};

using mazesoba::hash_mode;
using mazesoba::maker_lookup;
using mazesoba::prefetch_schedule;

inline constexpr profile control{"control"};
inline constexpr profile flat{.name = "flat", .storage = mazesoba::order_storage::flat};
inline constexpr profile shared_blocks{.name = "shared_blocks",
                                       .storage = mazesoba::order_storage::shared_blocks};
inline constexpr profile exclusive_blocks{.name = "exclusive_blocks",
                                          .storage = mazesoba::order_storage::exclusive_blocks};
inline constexpr profile search{"search", {.simd_search = true}};
inline constexpr profile moves{"moves", {.masked_shifts = true}};
inline constexpr profile both{"both", {.simd_search = true, .masked_shifts = true}};
inline constexpr profile slot{"slot", {}, maker_lookup::by_slot};
inline constexpr profile lane{"lane", {}, maker_lookup::home_lane};
inline constexpr profile bucket{"bucket", {}, maker_lookup::bucket};
inline constexpr profile scalar_block{"scalar_block", {}, maker_lookup::by_id, true};
inline constexpr profile scalar_staggered{"scalar_staggered",  {},
                                          maker_lookup::by_id, true,
                                          hash_mode::scalar,   prefetch_schedule::staggered};
inline constexpr profile simd_block{"simd_block", {}, maker_lookup::by_id, true, hash_mode::simd};
inline constexpr profile simd_staggered{
    "simd_staggered", {}, maker_lookup::by_id, true, hash_mode::simd, prefetch_schedule::staggered};
inline constexpr profile bucket_staggered{"bucket_staggered",   {},
                                          maker_lookup::bucket, true,
                                          hash_mode::simd,      prefetch_schedule::staggered};
inline constexpr profile bucket_two_stage{"bucket_two_stage",   {},
                                          maker_lookup::bucket, true,
                                          hash_mode::simd,      prefetch_schedule::two_stage};
inline constexpr profile bucket_three_stage{"bucket_three_stage", {},
                                            maker_lookup::bucket, true,
                                            hash_mode::simd,      prefetch_schedule::three_stage};
inline constexpr profile split_scalar{"split_scalar", {.split_prices = true}};
inline constexpr profile split{"split", {.simd_search = true, .split_prices = true}};
inline constexpr profile combined{"combined", both.nodes, maker_lookup::bucket};
inline constexpr profile combined_ready{"combined_ready", both.nodes, maker_lookup::bucket, true,
                                        hash_mode::simd};

#ifdef MAZESOBA_BENCH_PROFILE
inline constexpr auto selected = MAZESOBA_BENCH_PROFILE;
inline constexpr bool select_pool = false;
#else
inline constexpr auto selected = control;
inline constexpr bool select_pool = true;
#endif

} // namespace bench::profiles
