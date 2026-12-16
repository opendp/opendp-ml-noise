#include "runtime.h"
#include "kernels.cuh"
#include "detail/csprng_host.h"
#include <cfenv>
#include <cmath>
#include <limits>

namespace {
bool profile(double sigma, double clip, uint32_t p, rg::NormalizedProfile* out,
             float* a) {
    return std::fegetround() == FE_TONEAREST && sigma > 0 && std::isfinite(sigma) &&
           rg::binary_multiplier_from_requested_scale(sigma, a) &&
           rg::normalized_profile_new(*a, clip, p, out);
}

bool local_pointer(const void* p, int device) {
    cudaPointerAttributes a{};
    return p && cudaPointerGetAttributes(&a, p) == cudaSuccess &&
           a.type == cudaMemoryTypeDevice && a.device == device;
}
}

extern "C" double gml_profile(double sigma, double clip, uint32_t p) {
    rg::NormalizedProfile np{};
    float a;
    return profile(sigma, clip, p, &np, &a) ? double(a) : -1.0;
}

static int sample_cuda(const void* centers, unsigned bits, float* out,
    size_t count, double sigma, double clip, uint32_t p, cudaStream_t stream,
    const uint32_t* explicit_key) {
    rg::NormalizedProfile np{};
    float a;
    if (!profile(sigma, clip, p, &np, &a) || (bits != 32 && bits != 64) ||
        count > INT32_MAX) return 1;
    if (!count) return 0;
    int device;
    cudaStreamCaptureStatus capture;
    if (cudaGetDevice(&device) != cudaSuccess ||
        cudaStreamIsCapturing(stream, &capture) != cudaSuccess ||
        capture != cudaStreamCaptureStatusNone ||
        !local_pointer(centers, device) || !local_pointer(out, device)) return 2;

    const auto n = uint32_t(count);
    constexpr auto block = gml::block_size;
    const auto grid = (n + block - 1) / block;
    int sms = 0, per_sm = 0;
    if (np.clip_cells != 0 &&
        (cudaDeviceGetAttribute(&sms, cudaDevAttrMultiProcessorCount, device) != cudaSuccess ||
         cudaOccupancyMaxActiveBlocksPerMultiprocessor(&per_sm, gml::produce, block, 0) != cudaSuccess ||
         sms <= 0 || per_sm <= 0)) return 2;
    const uint32_t blocks = uint32_t(sms * per_sm);
    if (np.clip_cells != 0 &&
        uint64_t(n) + uint64_t(blocks) * (block / 32) * 128 >= UINT32_MAX) return 1;

    rg::EntropySchedule schedule{};
    if (np.clip_cells != 0) {
        if (explicit_key)
            schedule = rg::derive_sampler_schedule(explicit_key);
        else if (!rg::entropy_schedule_from_os(&schedule))
            return 3;
    }

    // One stream-ordered allocation, no process-global CUDA buffers.
    const size_t trace_bytes = np.clip_cells ? count * sizeof(rg::AcceptedTrace) : 0;
    const size_t ok_bytes = np.clip_cells ? count : 0;
    const size_t counter_offset = (trace_bytes + ok_bytes + 3) & ~size_t(3);
    void* storage = nullptr;
    int result = 2;
    uint32_t bad = 1;
    if (cudaMallocAsync(&storage, counter_offset + 2 * sizeof(uint32_t), stream) == cudaSuccess) {
        auto* bytes = static_cast<uint8_t*>(storage);
        auto* traces = reinterpret_cast<rg::AcceptedTrace*>(bytes);
        auto* ok = bytes + trace_bytes;
        auto* counters = reinterpret_cast<uint32_t*>(bytes + counter_offset);
        if (cudaMemsetAsync(ok, 0, counter_offset - trace_bytes + 2 * sizeof(uint32_t),
                            stream) == cudaSuccess) {
            if (np.clip_cells == 0) {
                gml::release_zero<<<grid, block, 0, stream>>>(centers, bits, n, out, counters + 1);
            } else {
                const uint32_t warps = blocks * block / 32;
                const uint32_t pool = uint64_t(n) >= uint64_t(warps) * 100 ? 128 : 32;
                gml::produce<<<blocks, block, 0, stream>>>(schedule, n, traces, ok, counters, pool);
                if (cudaPeekAtLastError() == cudaSuccess)
                    gml::release<<<grid, block, 0, stream>>>(schedule, np, centers, bits, n,
                                                            traces, ok, out, counters + 1);
            }
            if (cudaGetLastError() == cudaSuccess &&
                cudaMemcpyAsync(&bad, counters + 1, sizeof(bad),
                                cudaMemcpyDeviceToHost, stream) == cudaSuccess)
                result = 0;
        }
        if (cudaFreeAsync(storage, stream) != cudaSuccess) result = 2;
        if (cudaStreamSynchronize(stream) != cudaSuccess) result = 2;
    }
    rg::entropy_schedule_clear(schedule);
    if (result) return result;
    return bad ? 4 : 0;
}

extern "C" int gml_sample_cuda(const void* centers, unsigned bits, float* out,
    size_t count, double sigma, double clip, uint32_t p, cudaStream_t stream) {
    return sample_cuda(centers, bits, out, count, sigma, clip, p, stream, nullptr);
}

int gml_sample_cuda_keyed(const void* centers, unsigned bits, float* out,
    size_t count, double sigma, double clip, uint32_t p, cudaStream_t stream,
    const uint32_t key[8]) {
    if (!key) return 1;
    return sample_cuda(centers, bits, out, count, sigma, clip, p, stream, key);
}
