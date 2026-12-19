function(mazesoba_test name)
    mazesoba_executable(mazesoba_${name} ${name}.cpp)
    add_test(NAME ${name} COMMAND mazesoba_${name})
endfunction()

mazesoba_test(tree)
mazesoba_test(indices)
mazesoba_test(order_book)
mazesoba_test(differential)
mazesoba_test(allocation)
mazesoba_test(exhaustive)

if(MAZESOBA_BUILD_BENCHMARKS)
    find_package(Python3 COMPONENTS Interpreter QUIET)
    if(Python3_Interpreter_FOUND)
        add_test(NAME benchmark_replay COMMAND Python3::Interpreter
            "${CMAKE_CURRENT_SOURCE_DIR}/benchmark_replay.py" $<TARGET_FILE:mazesoba_bench>)
    endif()
endif()
