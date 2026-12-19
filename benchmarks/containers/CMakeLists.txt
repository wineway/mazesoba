find_package(Boost 1.81 CONFIG REQUIRED)
mazesoba_executable(mazesoba_reserve_probe reserve.cpp)
target_link_libraries(mazesoba_reserve_probe PRIVATE Boost::headers)

mazesoba_executable(mazesoba_container_bench main.cpp ids.cpp prices.cpp storage.cpp)
target_compile_options(mazesoba_container_bench PRIVATE -g)
target_link_libraries(mazesoba_container_bench PRIVATE Boost::headers)

set(MAZESOBA_CONTAINER_SOURCES "" CACHE PATH "Directory with pinned absl and folly source trees")
if(MAZESOBA_CONTAINER_SOURCES)
    # Minimal Linux build for the versions in docs/containers.md. Compile F14 and its
    # callers with identical ISA flags. Only the container code is linked.
    find_path(FMT_INCLUDE_DIR fmt/format.h REQUIRED)
    set(absl ${MAZESOBA_CONTAINER_SOURCES}/absl/absl)
    set(folly ${MAZESOBA_CONTAINER_SOURCES}/folly/folly)
    add_library(mazesoba_container_deps STATIC
        ${absl}/base/internal/raw_logging.cc
        ${absl}/base/internal/throw_delegate.cc
        ${absl}/base/log_severity.cc
        ${absl}/container/internal/hashtablez_sampler.cc
        ${absl}/container/internal/hashtablez_sampler_force_weak_definition.cc
        ${absl}/container/internal/raw_hash_set.cc
        ${absl}/hash/internal/city.cc
        ${absl}/hash/internal/hash.cc
        ${folly}/container/detail/F14Table.cpp
        ${folly}/lang/Exception.cpp
        ${folly}/lang/SafeAssert.cpp
        ${folly}/lang/ToAscii.cpp
        ${folly}/ScopeGuard.cpp)
    # This release's exception support mentions std::unexpected_handler.
    set_source_files_properties(${folly}/lang/Exception.cpp PROPERTIES COMPILE_OPTIONS -std=c++20)
    target_compile_features(mazesoba_container_deps PUBLIC cxx_std_26)
    target_compile_definitions(mazesoba_container_deps PUBLIC FOLLY_NO_CONFIG)
    target_compile_options(mazesoba_container_deps PRIVATE -g -ffunction-sections -fdata-sections)
    target_include_directories(mazesoba_container_deps SYSTEM PUBLIC
        ${absl}/.. ${folly}/.. ${FMT_INCLUDE_DIR})
    target_link_libraries(mazesoba_container_deps PUBLIC Boost::headers)
    target_link_libraries(mazesoba_container_bench PRIVATE mazesoba_container_deps)
    target_link_options(mazesoba_container_bench PRIVATE -Wl,--gc-sections)
else()
    find_package(absl CONFIG REQUIRED)
    find_package(folly CONFIG REQUIRED)
    target_link_libraries(mazesoba_container_bench PRIVATE
        absl::btree absl::flat_hash_map Folly::folly)
endif()

if(MAZESOBA_BUILD_TESTS)
    add_test(NAME container_replay COMMAND mazesoba_container_bench --quick)
endif()
