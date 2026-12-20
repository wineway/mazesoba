#include "lean_trace.hpp"

#include <array>
#include <memory_resource>
#include <random>

namespace {
// At most eight warmup hints and four per command (group, order and
// two neighbours or one neighbour and a level). Keep duplicates in order.
std::array<const void*, 12> pending;
std::size_t count;

void record(const void* address) noexcept {
    CHECK(count < pending.size());
    pending[count++] = address;
}
} // namespace

#define MAZESOBA_TEST_PREFETCH(address) record(address)
#include <mazesoba/order_book.hpp>
#undef MAZESOBA_TEST_PREFETCH

namespace {
using namespace mazesoba;
constexpr unsigned capacity = 48;
using types = book_types<2, 3, std::uint64_t, std::uint64_t>;
using command = types::command;
using order = types::limit_order;

// The three array allocations have distinct sizes for this capacity.
// Recover indices from actual pointers without consulting the ID table.
struct allocations final : std::pmr::memory_resource {
    struct region {
        std::uintptr_t base{};
        std::size_t size{};

        bool write(std::ostream& out, const void* address, char kind, std::size_t stride) const {
            const auto offset = reinterpret_cast<std::uintptr_t>(address) - base;
            if (offset >= size) {
                return false;
            }
            CHECK(offset % stride == 0);
            out << ' ' << kind << offset / stride;
            return true;
        }
    };
    region orders, levels, groups;

    void* do_allocate(std::size_t bytes, std::size_t alignment) override {
        auto* ptr = std::pmr::new_delete_resource()->allocate(bytes, alignment);
        const region area{reinterpret_cast<std::uintptr_t>(ptr), bytes};
        if (!orders.size) {
            orders = area;
        } else if (!levels.size && bytes == capacity * 16) {
            levels = area;
        } else if (!groups.size && bytes == 8 * 64 && alignment == 64) {
            groups = area;
        }
        return ptr;
    }

    void do_deallocate(void* ptr, std::size_t bytes, std::size_t alignment) override {
        std::pmr::new_delete_resource()->deallocate(ptr, bytes, alignment);
    }

    bool do_is_equal(const memory_resource& other) const noexcept override {
        return this == &other;
    }

    void finish(std::ostream& out) const {
        for (std::size_t i = 0; i < count; ++i) {
            CHECK(orders.write(out, pending[i], 'O', 32) ||
                  levels.write(out, pending[i], 'L', 16) || groups.write(out, pending[i], 'G', 64));
        }
        count = 0;
        out << " .";
    }
};

template <hash_mode Mode, prefetch_schedule Schedule, order_storage Storage>
void replay(std::ostream& out, std::span<const command> cmds) {
    using book = order_book_with<
        2, 3, {.ids = id_index_kind::grouped, .maker = maker_lookup::bucket, .storage = Storage}>;
    static_assert(book::order_node_bytes == 32);
    allocations memory;
    book b({capacity}, &memory);
    CHECK(memory.orders.size == b.order_slots() * 32 && memory.levels.size && memory.groups.size);
    std::vector<std::variant<types::trade, types::apply_result>> events;
    events.reserve(2 * cmds.size());
    out << "P " << unsigned(Mode) << ' ' << unsigned(Schedule) << ' '
        << (Storage == order_storage::shared_blocks) << ' ' << detail::prefetch_supported << ' '
        << sizeof(detail::hash_pack) / sizeof(std::uint64_t) << '|';
    b.template apply_ready<Mode, Schedule>(
        cmds,
        [&](const auto& result) noexcept {
            memory.finish(out);
            events.emplace_back(result);
        },
        [&](const auto& trade) noexcept { events.emplace_back(trade); });
    CHECK(count == 0);
    out << '|';
    test::lean_trace(out).ready(cmds, events, b);
}

template <hash_mode Mode, prefetch_schedule Schedule>
void spans(std::ostream& out, std::span<const command> cmds) {
    for (unsigned n : {0U,  1U,  7U,  8U,  9U,  15U, 16U, 17U, 31U, 32U,  33U,  34U, 35U,
                       36U, 37U, 38U, 39U, 40U, 41U, 63U, 64U, 65U, 511U, 512U, 513U}) {
        replay<Mode, Schedule, order_storage::flat>(out, cmds.first(n));
        replay<Mode, Schedule, order_storage::shared_blocks>(out, cmds.first(n));
    }
}

std::vector<command> commands() {
    using enum side;
    // The future cancellation at 12 initially names a live order. A
    // trade removes it. A new order has the same fingerprint and reuses its slot.
    constexpr order_id collision{0x65768ab95889ba95ULL};
    std::vector<command> cmds(32, cancel_order{{99}});
    cmds[0] = order{{0}, sell, {10}, {2}};
    cmds[1] = order{{1}, sell, {10}, {2}};
    cmds[2] = order{{2}, sell, {10}, {2}};
    cmds[3] = order{{3}, sell, {10}, {2}};
    cmds[5] = order{{4}, buy, {10}, {2}};
    cmds[6] = order{collision, sell, {11}, {1}};
    cmds[12] = cancel_order{{0}};
    cmds[13] = cancel_order{{2}};
    cmds[14] = cancel_order{{1}};
    cmds[18] = cancel_order{{3}};
    cmds[23] = cancel_order{collision};
    // Fill the last home group, wrap into group zero and leave holes.
    std::vector<order_id> ids;
    for (std::uint64_t i = 100; ids.size() < 24; ++i) {
        if ((detail::mix_id({i}) & 7) == 7) {
            ids.push_back({i});
            cmds.emplace_back(order{{i}, sell, {10 + i % 5}, {2}});
        }
    }
    for (std::size_t i = 0; i < ids.size(); i += 2) {
        cmds.emplace_back(cancel_order{ids[i]});
    }
    cmds.emplace_back(order{{9}, buy, {15}, {16}});
    std::mt19937_64 rng(4312);
    while (cmds.size() < 513) {
        const auto id = ids[rng() % ids.size()];
        if (rng() % 3 == 0) {
            cmds.emplace_back(cancel_order{id});
        } else {
            cmds.emplace_back(order{id, rng() & 1 ? buy : sell, {9 + rng() % 6}, {rng() % 8}});
        }
    }
    return cmds;
}
} // namespace

int main(int argc, char** argv) {
    using enum hash_mode;
    using enum prefetch_schedule;
    CHECK(argc == 3 && std::string_view(argv[1]) == "--lean-trace");
    std::ofstream out(argv[2]);
    CHECK(out);
    const auto cmds = commands();
    spans<scalar, block>(out, cmds);
    spans<simd, block>(out, cmds);
    spans<scalar, staggered>(out, cmds);
    spans<simd, staggered>(out, cmds);
    spans<scalar, two_stage>(out, cmds);
    spans<simd, two_stage>(out, cmds);
    spans<scalar, three_stage>(out, cmds);
    spans<simd, three_stage>(out, cmds);
    out.close();
    CHECK(out);
}
