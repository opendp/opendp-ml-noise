// Test-only fixed key. Exercise the shipped persistent producer and
// normalized finalizer with varied centers and compare every slot against
// scalar host replay plus the independent eager output oracle.
#include "kernels.cuh"
#include "reference_normalized.h"
#include "test_sampler.h"
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>

#define CHECK(x) do { if (!(x)) { std::fprintf(stderr, "failed: %s at %d\n", #x, __LINE__); std::exit(1); } } while (0)
#define CUDA(x) CHECK((x) == cudaSuccess)

int main() {
    constexpr uint32_t n = 4099;
    const auto schedule = rg::test_schedule(42);
    rg::NormalizedProfile np;
    reference::Profile rp;
    CHECK(rg::normalized_profile_new(1.25f, 100.0, 23, &np));
    CHECK(reference::make_profile(1.25f, 100.0, 23, &rp));
    std::vector<double> centers(n);
    std::vector<float> outputs(n);
    std::vector<rg::AcceptedTrace> traces(n);
    std::vector<uint8_t> ok(n);
    for (uint32_t i = 0; i < n; ++i)
        centers[i] = (double(int(i % 2049) - 1024) / 8.0) + 0.125;
    double* d_centers;
    float* d_outputs;
    rg::AcceptedTrace* d_traces;
    uint8_t* d_ok;
    uint32_t* d_counters;
    CUDA(cudaMalloc(&d_centers, n * sizeof(double)));
    CUDA(cudaMalloc(&d_outputs, n * sizeof(float)));
    CUDA(cudaMalloc(&d_traces, n * sizeof(rg::AcceptedTrace)));
    CUDA(cudaMalloc(&d_ok, n));
    CUDA(cudaMalloc(&d_counters, 2 * sizeof(uint32_t)));
    CUDA(cudaMemcpy(d_centers, centers.data(), n * sizeof(double), cudaMemcpyHostToDevice));
    for (uint32_t pool : {32u, 128u}) {
        CUDA(cudaMemset(d_ok, 0, n));
        CUDA(cudaMemset(d_counters, 0, 2 * sizeof(uint32_t)));
        gml::produce<<<8, gml::block_size>>>(schedule, n, d_traces, d_ok, d_counters, pool);
        CUDA(cudaGetLastError());
        gml::release<<<(n + 127) / 128, 128>>>(schedule, np, d_centers, 64, n,
            d_traces, d_ok, d_outputs, d_counters + 1);
        CUDA(cudaGetLastError());
        uint32_t bad;
        CUDA(cudaMemcpy(&bad, d_counters + 1, sizeof(bad), cudaMemcpyDeviceToHost));
        CHECK(bad == 0);
        CUDA(cudaMemcpy(traces.data(), d_traces, n * sizeof(rg::AcceptedTrace), cudaMemcpyDeviceToHost));
        CUDA(cudaMemcpy(ok.data(), d_ok, n, cudaMemcpyDeviceToHost));
        CUDA(cudaMemcpy(outputs.data(), d_outputs, n * sizeof(float), cudaMemcpyDeviceToHost));
        for (uint32_t i = 0; i < n; ++i) {
            CHECK(ok[i] == 1);
            auto e = rg::make_entropy(schedule, i);
            rg::AcceptedTrace expected{};
            CHECK(replay_trace(e, &expected));
            CHECK(std::memcmp(&expected, &traces[i], sizeof(expected)) == 0);
            auto f = rg::entropy_resume_from_tail(schedule, i, rg::trace_tail(expected));
            const auto prefix = rg::trace_prefix(expected);
            float value;
            CHECK(reference::finalize(rp, rg::trace_k(expected), rg::packed_prefix(prefix),
                 rg::packed_depth(prefix), centers[i], f, &value));
            CHECK(std::memcmp(&value, &outputs[i], sizeof(value)) == 0);
        }
    }
    CUDA(cudaFree(d_centers)); CUDA(cudaFree(d_outputs)); CUDA(cudaFree(d_traces));
    CUDA(cudaFree(d_ok)); CUDA(cudaFree(d_counters));
    std::puts("persistent producer and finalizer agree with host replay");
}
