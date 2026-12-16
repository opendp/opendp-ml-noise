#pragma once
#include <stdint.h>
#include <string.h>
#include <math.h>

// portability macro for CUDA builds for host/device
#if defined(__CUDACC__)
#define RG_HD __host__ __device__ __forceinline__
#define RG_GRID_CONSTANT __grid_constant__
#else
#define RG_HD inline
#define RG_GRID_CONSTANT
#endif

namespace rg {

RG_HD uint32_t rg_min_u32(uint32_t a, uint32_t b) { return a < b ? a : b; }

RG_HD uint32_t f32_to_bits(float v) { uint32_t b; memcpy(&b, &v, 4); return b; }
RG_HD float f32_from_bits(uint32_t b) { float v; memcpy(&v, &b, 4); return v; }
RG_HD uint64_t f64_to_bits(double v) { uint64_t b; memcpy(&b, &v, 8); return b; }
RG_HD double f64_from_bits(uint64_t b) { double v; memcpy(&v, &b, 8); return v; }

// count leading zeros / bit length for host/device
RG_HD uint32_t clz64(uint64_t v) {
#if defined(__CUDA_ARCH__)
    return v == 0 ? 64u : (uint32_t)__clzll((long long)v);
#else
    return v == 0 ? 64u : (uint32_t)__builtin_clzll(v);
#endif
}
// count trailing zeros for host/device; 64 for zero, like clz64.
RG_HD uint32_t ctz64(uint64_t v) {
#if defined(__CUDA_ARCH__)
    return v == 0 ? 64u : (uint32_t)(__ffsll((long long)v) - 1);
#else
    return v == 0 ? 64u : (uint32_t)__builtin_ctzll(v);
#endif
}

} // namespace rg
