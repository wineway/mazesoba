#pragma once

#include <mazesoba/order_book.hpp>

namespace test {

// Use the same inputs and oracle for the default and opt-in configurations.
// Exercise both encodings of a grouped maker's location.
template <bool Tuned, class P, class Q, bool Hybrid, mazesoba::tree_kind Tree,
          mazesoba::id_index_kind Ids, unsigned PricePrecision = 2, unsigned QuantityPrecision = 3,
          mazesoba::order_storage Storage = mazesoba::default_order_storage,
          mazesoba::window_mode Window = mazesoba::window_mode::fixed,
          mazesoba::tracking_options Tracking = mazesoba::tracking_options{}>
using book = mazesoba::order_book_with<PricePrecision, QuantityPrecision,
                                       {.hybrid = Hybrid,
                                        .tree = Tree,
                                        .ids = Ids,
                                        .nodes = {.simd_search = Tuned,
                                                  .masked_shifts = Tuned && sizeof(P) == 8,
                                                  .split_prices = Tuned && sizeof(P) == 16},
                                        .maker = !Tuned || Ids == mazesoba::id_index_kind::linear
                                                     ? mazesoba::maker_lookup::by_id
                                                     : (Tree == mazesoba::tree_kind::bplus
                                                            ? mazesoba::maker_lookup::bucket
                                                            : mazesoba::maker_lookup::home_lane),
                                        .storage = Storage,
                                        .window = Window,
                                        .tracking = Tracking},
                                       P, Q>;

} // namespace test
