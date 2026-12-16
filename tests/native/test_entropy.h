#pragma once
#include "entropy.h"

// Deterministic test material; never compiled into the production library.
namespace rg {
inline uint64_t diag_mix64(uint64_t z) {
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ull;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebull;
    return z ^ (z >> 31);
}

// Reproducible non-secret test schedules only.
inline EntropySchedule test_schedule(uint64_t seed) {
    EntropySchedule schedule{};
    for (uint32_t i = 0; i < chacha20::KEY_WORDS; i += 2) {
        const uint64_t w = diag_mix64(seed + uint64_t(i / 2 + 1) * 0x9e3779b97f4a7c15ull);
        schedule.key[i] = uint32_t(w);
        schedule.key[i+1] = uint32_t(w >> 32);
    }
    schedule.valid = true;
    return schedule;
}

inline NativeEntropy make_entropy(const EntropySchedule& schedule, uint64_t sample) {
    NativeEntropy e;
    entropy_init(e, schedule, sample);
    return e;
}

} // namespace rg
