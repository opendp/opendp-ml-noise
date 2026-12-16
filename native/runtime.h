#pragma once
#include <cstddef>
#include <cstdint>
#include <cuda_runtime_api.h>

// Internal native ABI. Output is valid only on success. No public seed or
// deterministic fallback is exposed by the OS-keyed entry point. Parameters and shape are public.
extern "C" double gml_profile(double sigma, double clip, uint32_t precision);
extern "C" int gml_sample_cuda(const void* centers, unsigned input_bits,
    float* output, size_t count, double sigma, double clip,
    uint32_t precision, cudaStream_t stream);

// Internal typed JAX FFI entry: host-resident 256-bit leaf key.
// The caller must never reuse a leaf for two private releases.
int gml_sample_cuda_keyed(const void* centers, unsigned input_bits,
    float* output, size_t count, double sigma, double clip,
    uint32_t precision, cudaStream_t stream, const uint32_t key[8]);
