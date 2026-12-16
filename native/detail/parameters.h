#pragma once
#include <stdint.h>

#if defined(__FAST_MATH__)
#error "K2 requires IEEE round-to-nearest arithmetic"
#endif

namespace rg {
constexpr uint64_t NATIVE_SAMPLER_K_MAX = 185362;
constexpr uint32_t MAX_ATTEMPTS = 64;
constexpr uint32_t NATIVE_UNIFORM_REFINE_BITS = 4;
constexpr uint32_t NATIVE_COMPARISON_MAX_BITS = 60;
constexpr uint32_t K2_TABLE_PREFIX_BITS = 8;
constexpr uint32_t NORMALIZED_GRID_BITS = 42;
constexpr uint32_t NORMALIZED_MAX_DEPTH =
    ((NORMALIZED_GRID_BITS + NATIVE_UNIFORM_REFINE_BITS - 1) /
     NATIVE_UNIFORM_REFINE_BITS) * NATIVE_UNIFORM_REFINE_BITS;
constexpr uint32_t NORMALIZED_FINALIZER_MAX_BITS =
    1 + NORMALIZED_MAX_DEPTH - K2_TABLE_PREFIX_BITS;
constexpr uint32_t TRACE_SHELL_BITS = 20;
constexpr uint32_t TRACE_COUNTER_HIGH_BITS = 4;
constexpr uint32_t TRACE_COUNT_BITS = 7;
constexpr uint64_t TRACE_COUNTER_LIMIT = 1ull << (32 + TRACE_COUNTER_HIGH_BITS);
constexpr uint64_t ENTROPY_COUNTER_LIMIT = 4ull * UINT32_MAX + 1;
constexpr uint32_t ENTROPY_UNIT_BITS = 128;
constexpr uint64_t K2_PROPOSAL_MAX_BITS =
    NATIVE_SAMPLER_K_MAX * NATIVE_SAMPLER_K_MAX + 1 +
    NATIVE_COMPARISON_MAX_BITS + 2 * NATIVE_SAMPLER_K_MAX + 64;

static_assert(NATIVE_SAMPLER_K_MAX > 0 &&
              NATIVE_SAMPLER_K_MAX < (1ull << TRACE_SHELL_BITS));
static_assert(NATIVE_SAMPLER_K_MAX < (1ull << (62 - NORMALIZED_GRID_BITS)));
static_assert(TRACE_SHELL_BITS + TRACE_COUNTER_HIGH_BITS + TRACE_COUNT_BITS <= 32);
static_assert(NORMALIZED_FINALIZER_MAX_BITS == 37);
// Reserve units for producer rounding, uncarried bits and finalization.
// Division avoids overflow even if the fixed constants are edited.
constexpr uint64_t FINALIZER_RESERVE_UNITS =
    2 + (NORMALIZED_FINALIZER_MAX_BITS + ENTROPY_UNIT_BITS - 1) / ENTROPY_UNIT_BITS;
static_assert(ENTROPY_COUNTER_LIMIT <= TRACE_COUNTER_LIMIT);
static_assert(MAX_ATTEMPTS <=
    ((ENTROPY_COUNTER_LIMIT - FINALIZER_RESERVE_UNITS) * ENTROPY_UNIT_BITS - 1) /
    K2_PROPOSAL_MAX_BITS);
}
