cmake_minimum_required(VERSION 3.30)
project(mazesoba VERSION 0.1.0 LANGUAGES CXX)

set(CMAKE_CXX_EXTENSIONS OFF)
set(CMAKE_CXX_SCAN_FOR_MODULES OFF)

add_library(mazesoba INTERFACE)
add_library(mazesoba::mazesoba ALIAS mazesoba)
target_compile_features(mazesoba INTERFACE cxx_std_26)
target_include_directories(mazesoba INTERFACE "$<BUILD_INTERFACE:${CMAKE_CURRENT_SOURCE_DIR}/include>")

option(MAZESOBA_BUILD_EXAMPLES "Build the standalone example" ${PROJECT_IS_TOP_LEVEL})
option(MAZESOBA_BUILD_TESTS "Build unit and differential tests" ${PROJECT_IS_TOP_LEVEL})
option(MAZESOBA_BUILD_BENCHMARKS "Build order book benchmarks" OFF)
option(MAZESOBA_BUILD_CONTAINER_BENCHMARKS "Compare indexes with Boost, Abseil and Folly" OFF)

function(mazesoba_executable target)
    add_executable(${target} ${ARGN})
    target_link_libraries(${target} PRIVATE mazesoba::mazesoba)
    target_compile_options(${target} PRIVATE
        $<$<CXX_COMPILER_ID:GNU,Clang,AppleClang>:-Wall;-Wextra;-Wpedantic;-Wshadow;-Wconversion>)
endfunction()

if(MAZESOBA_BUILD_EXAMPLES)
    mazesoba_executable(mazesoba_example examples/matching.cpp)
endif()

if(MAZESOBA_BUILD_TESTS)
    enable_testing()
    add_subdirectory(tests)
endif()

if(MAZESOBA_BUILD_BENCHMARKS)
    mazesoba_executable(mazesoba_bench benchmarks/order_book.cpp)
    mazesoba_executable(mazesoba_tree_bench benchmarks/tree.cpp)
    mazesoba_executable(mazesoba_node_bench benchmarks/node_search.cpp)
    mazesoba_executable(mazesoba_window_bench benchmarks/window.cpp)
    mazesoba_executable(mazesoba_window_tuning EXCLUDE_FROM_ALL benchmarks/window.cpp)
    target_compile_definitions(mazesoba_window_tuning PRIVATE MAZESOBA_WINDOW_TUNING)
    foreach(target IN ITEMS mazesoba_bench mazesoba_tree_bench mazesoba_node_bench
                            mazesoba_window_bench mazesoba_window_tuning)
        target_compile_options(${target} PRIVATE $<$<CXX_COMPILER_ID:GNU,Clang,AppleClang>:-g>)
    endforeach()
endif()

if(MAZESOBA_BUILD_CONTAINER_BENCHMARKS)
    add_subdirectory(benchmarks/containers)
endif()
