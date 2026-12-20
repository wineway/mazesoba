function(mazesoba_test name)
    mazesoba_executable(mazesoba_${name} ${name}.cpp)
    add_test(NAME ${name} COMMAND mazesoba_${name})
endfunction()

mazesoba_test(tree)
mazesoba_test(node_search)
mazesoba_test(indices)
mazesoba_test(window)
mazesoba_test(order_book)
mazesoba_test(order_blocks)
mazesoba_test(ready)
mazesoba_test(differential)
mazesoba_test(allocation)
mazesoba_test(exhaustive)

# Requested explicitly by the standalone Lean verification job.
mazesoba_executable(mazesoba_lean_replay EXCLUDE_FROM_ALL lean_replay.cpp)
mazesoba_executable(mazesoba_lean_storage EXCLUDE_FROM_ALL lean_storage.cpp)
mazesoba_executable(mazesoba_lean_window EXCLUDE_FROM_ALL lean_window.cpp)
mazesoba_executable(mazesoba_lean_prefetch EXCLUDE_FROM_ALL lean_prefetch.cpp)

find_package(Python3 COMPONENTS Interpreter QUIET)
if(Python3_Interpreter_FOUND)
    add_custom_target(verify_lean
        COMMAND Python3::Interpreter "${CMAKE_CURRENT_SOURCE_DIR}/../lean/verify.py"
            --clean --bin-dir "$<TARGET_FILE_DIR:mazesoba_exhaustive>"
        DEPENDS mazesoba_exhaustive mazesoba_differential mazesoba_lean_replay
                mazesoba_lean_storage mazesoba_lean_window mazesoba_lean_prefetch
        USES_TERMINAL VERBATIM)
endif()

if(MAZESOBA_BUILD_BENCHMARKS)
    # The large replay check consumes logs from benchmarks/simd_matrix.py.
    mazesoba_executable(mazesoba_simd_replay EXCLUDE_FROM_ALL simd_replay.cpp)
    if(Python3_Interpreter_FOUND)
        add_test(NAME benchmark_replay COMMAND Python3::Interpreter
            "${CMAKE_CURRENT_SOURCE_DIR}/benchmark_replay.py" $<TARGET_FILE:mazesoba_bench>)
        add_test(NAME window_benchmark COMMAND Python3::Interpreter
            "${CMAKE_CURRENT_SOURCE_DIR}/window_benchmark.py" $<TARGET_FILE:mazesoba_window_bench>)
        add_test(NAME tail_study COMMAND Python3::Interpreter
            "${CMAKE_CURRENT_SOURCE_DIR}/tail_report.py")
    endif()
endif()
