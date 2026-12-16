#pragma once
#include "detail/normalized_lattice.h"
#include "detail/grouped_entropy.h"
#include <cuda_runtime.h>

namespace gml {
constexpr unsigned block_size = 128;
__global__ void produce(const RG_GRID_CONSTANT rg::EntropySchedule schedule,
    uint32_t n, rg::AcceptedTrace* traces, uint8_t* ok,
    uint32_t* next, uint32_t pool_size);
__global__ void release(const RG_GRID_CONSTANT rg::EntropySchedule schedule,
    const RG_GRID_CONSTANT rg::NormalizedProfile profile, const void* centers,
    unsigned bits, uint32_t n, const rg::AcceptedTrace* traces,
    const uint8_t* ok, float* out, uint32_t* bad);
__global__ void release_zero(const void* centers, unsigned bits, uint32_t n,
    float* out, uint32_t* bad);
}
