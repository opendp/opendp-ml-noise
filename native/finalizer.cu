#include "kernels.cuh"

namespace gml {
__device__ __forceinline__ double load_center(const void* centers, unsigned bits,
                                             uint32_t i) {
    return bits == 32 ? double(static_cast<const float*>(centers)[i])
                      : static_cast<const double*>(centers)[i];
}

__global__ __launch_bounds__(block_size, 8) void release(
    const RG_GRID_CONSTANT rg::EntropySchedule schedule,
    const RG_GRID_CONSTANT rg::NormalizedProfile profile, const void* centers,
    unsigned bits, uint32_t n, const rg::AcceptedTrace* traces,
    const uint8_t* ok, float* out, uint32_t* bad) {
    const uint32_t i = blockIdx.x * blockDim.x + threadIdx.x;
    if (i >= n) return;
    if (!ok[i]) { atomicExch(bad, 1u); return; }
    const auto trace = traces[i];
    auto e = rg::entropy_resume_from_tail(schedule, i, rg::trace_tail(trace));
    float value;
    const auto result = rg::finalize_normalized(profile, rg::trace_k(trace),
        rg::trace_prefix(trace), load_center(centers, bits, i), e, &value);
    rg::entropy_clear(e);
    if (result != rg::CERT_OUTPUT) { atomicExch(bad, 1u); return; }
    out[i] = value;
}

__global__ void release_zero(const void* centers, unsigned bits, uint32_t n,
    float* out, uint32_t* bad) {
    const uint32_t i = blockIdx.x * blockDim.x + threadIdx.x;
    if (i >= n) return;
    if (!rg::f64_is_finite(load_center(centers, bits, i))) {
        atomicExch(bad, 1u);
        return;
    }
    out[i] = 0.0f;
}
}
