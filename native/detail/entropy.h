// Grouped ChaCha20 stream. Unit 0 is one quarter of a group block;
// later units belong exclusively to the logical sample.
#pragma once
#include "parameters.h"
#include "chacha20.h"

namespace rg {
struct EntropySchedule {
    uint32_t key[chacha20::KEY_WORDS];
    bool valid;
};

RG_HD void secure_zero(void* data, size_t size) {
    volatile uint8_t* bytes = (volatile uint8_t*)data;
    for (size_t i = 0; i < size; ++i) bytes[i] = 0;
}

// JAX's private draw key is domain-separated from split, fold_in and bits.
// PyTorch uses fresh OS randomness directly; it needs no derivation.
RG_HD EntropySchedule derive_sampler_schedule(const uint32_t leaf[chacha20::KEY_WORDS]) {
    constexpr uint32_t nonce[3] = {4, 0, 0};
    uint32_t words[chacha20::STATE_WORDS];
    chacha20::block(leaf, 0, nonce, words);
    EntropySchedule schedule{};
    for (uint32_t i = 0; i < chacha20::KEY_WORDS; ++i)
        schedule.key[i] = words[i];
    schedule.valid = true;
    secure_zero(words, sizeof(words));
    return schedule;
}

RG_HD void entropy_schedule_clear(EntropySchedule& schedule) {
    secure_zero(&schedule, sizeof(schedule));
}

struct NativeEntropy {
    uint64_t logical_sample;
    uint64_t counter;
    const uint32_t* key;
    uint64_t cache;
    bool has_cache;
    uint64_t bits;
    uint32_t available;
    bool failed;
};

RG_HD void entropy_init(NativeEntropy& e, const EntropySchedule& schedule,
                        uint64_t logical_sample) {
    e.logical_sample = logical_sample;
    e.counter = 0;
    e.key = schedule.key;
    e.cache = 0;
    e.has_cache = false;
    e.bits = 0;
    e.available = 0;
    e.failed = !schedule.valid;
}

#if defined(__CUDACC__)
#define RG_CHACHA_BLOCK_FN static __host__ __device__ __noinline__
#else
#define RG_CHACHA_BLOCK_FN RG_HD
#endif
struct EntropyBlock128 { uint64_t lo, hi; };
RG_CHACHA_BLOCK_FN EntropyBlock128 chacha_grouped_unit(const uint32_t* key,
                                                       uint64_t sample,
                                                       uint64_t counter) {
    uint32_t nonce[chacha20::NONCE_WORDS];
    uint32_t block_counter, q;
    if (counter == 0) {
        chacha20::address_nonce(chacha20::group_of_sample(sample),
                                chacha20::ADDRESS_GROUP, nonce);
        block_counter = 0;
        q = chacha20::lane_of_sample(sample);
    } else {
        chacha20::address_nonce(sample, chacha20::ADDRESS_CONTINUATION, nonce);
        block_counter = 1u + (uint32_t)((counter - 1u) >> 2);
        q = (uint32_t)((counter - 1u) & 3u);
    }
    uint32_t w[chacha20::STATE_WORDS];
    chacha20::block(key, block_counter, nonce, w);
    const uint32_t a0 = q == 0 ? w[0] : q == 1 ? w[4] : q == 2 ? w[8]  : w[12];
    const uint32_t a1 = q == 0 ? w[1] : q == 1 ? w[5] : q == 2 ? w[9]  : w[13];
    const uint32_t a2 = q == 0 ? w[2] : q == 1 ? w[6] : q == 2 ? w[10] : w[14];
    const uint32_t a3 = q == 0 ? w[3] : q == 1 ? w[7] : q == 2 ? w[11] : w[15];
    return EntropyBlock128{(uint64_t)a0 | ((uint64_t)a1 << 32),
                           (uint64_t)a2 | ((uint64_t)a3 << 32)};
}

RG_HD void entropy_block(const NativeEntropy& e, uint64_t out[2]) {
    const EntropyBlock128 b = chacha_grouped_unit(e.key, e.logical_sample, e.counter);
    out[0] = b.lo;
    out[1] = b.hi;
}
RG_HD void entropy_preload_first(NativeEntropy& e, uint64_t lo, uint64_t hi) {
    if (e.failed || e.counter != 0 || e.available != 0 || e.has_cache) return;
    e.bits = lo;
    e.available = 64;
    e.cache = hi;
    e.has_cache = true;
    e.counter = 1;
}

RG_HD bool entropy_ok(const NativeEntropy& e) { return !e.failed; }

// Retire logical state; secret schedules are wiped separately by the host.
RG_HD void entropy_clear(NativeEntropy& e) {
    e.logical_sample = 0;
    e.counter = 0;
    e.key = nullptr;
    e.cache = 0;
    e.has_cache = false;
    e.bits = 0;
    e.available = 0;
    e.failed = true;
}

RG_HD uint64_t draw_u64(NativeEntropy& e) {
    if (e.failed) return 0;
    if (e.has_cache) {
        e.has_cache = false;
        return e.cache;
    }
    // Never wrap the 32-bit ChaCha block counter; fail closed on exhaustion.
    if (e.counter >= ENTROPY_COUNTER_LIMIT) {
        e.failed = true;
        return 0;
    }
    uint64_t block[2];
    entropy_block(e, block);
    e.counter += 1;
    e.cache = block[1];
    e.has_cache = true;
    const uint64_t result = block[0];
    return result;
}

RG_HD uint64_t draw_bits(NativeEntropy& e, uint32_t count) {
    if (count == 0) return 0;
    if (count > 64) {
        e.failed = true;
        return 0;
    }
    // Fast path: the whole draw fits in the buffered word.
    if (count < 64u && e.available >= count) {
        const uint64_t chunk = e.bits & ((1ull << count) - 1ull);
        e.bits >>= count;
        e.available -= count;
        return chunk;
    }

    uint64_t out = 0; 
    uint32_t written = 0; 
    while (written < count) {
        if (e.available == 0) {
            e.bits = draw_u64(e); 
            e.available = 64; 
        }

        uint32_t take = rg_min_u32(e.available, count - written);
        uint64_t chunk = (take == 64) ? e.bits : (e.bits & ((1ull << take) - 1));
        out |= chunk << written; 

        if (take == 64) { 
            e.bits = 0; 
        } else { 
            e.bits >>= take; 
        }
        e.available -= take; 
        written += take; 
    }
    return out; 
}

RG_HD bool coin(NativeEntropy& e) { return draw_bits(e, 1) != 0; }

RG_HD uint64_t draw_ones_run(NativeEntropy& e, uint64_t limit, bool* terminated) {
    uint64_t n = 0;
    while (n < limit) {
        if (e.available == 0) {
            e.bits = draw_u64(e);
            e.available = 64;
        }
        const uint64_t room = limit - n;
        const uint32_t m = room < (uint64_t)e.available ? (uint32_t)room : e.available;
        const uint32_t z = rg_min_u32(ctz64(~e.bits), m); // ones among the next m bits
        const uint32_t take = (z < m) ? z + 1u : m;       // 1..64
        e.bits = (take >= 64u) ? 0ull : (e.bits >> take);
        e.available -= take;
        if (z < m) {
            *terminated = true;
            return n + z;
        }
        n += m;
    }
    *terminated = false;
    return n;
}

struct EntropyTail64 {
    uint64_t bits;         // next unread bits, in draw order, low-order first
    uint64_t next_counter; // first ChaCha unit counter this stream has not used
    uint8_t count;         // number of valid low bits of `bits`, 0..64
};

// Export without generating a block. `draw_bits` consumes `e.bits` low-order
// first and only then the cached second half of the last generated block, so
// that is the order the exported bits are packed in: `e.available` bits of
// `e.bits`, then the low bits of `e.cache`.
RG_HD EntropyTail64 entropy_export_tail64(const NativeEntropy& e) {
    EntropyTail64 tail;
    tail.next_counter = e.counter;
    tail.bits = 0;
    tail.count = 0;
    if (e.failed) return tail;

    const uint32_t buffered = e.available; // 0..64
    const uint32_t total = buffered + (e.has_cache ? 64u : 0u);
    const uint32_t count = rg_min_u32(total, 64u);
    uint64_t bits = 0;
    if (buffered != 0)
        bits = (buffered >= 64u) ? e.bits : (e.bits & ((1ull << buffered) - 1ull));
    if (count > buffered) {
        const uint32_t take = count - buffered; // 1..64
        const uint64_t chunk =
            (take >= 64u) ? e.cache : (e.cache & ((1ull << take) - 1ull));
        bits |= chunk << buffered;
    }
    tail.bits = bits;
    tail.count = (uint8_t)count;
    return tail;
}

// Resume a stream from an exported tail. `schedule` must be the schedule the
// tail was exported from -- resuming continues the *same* stream, so the
// counter is what keeps the two halves from colliding. The carried bits are
// served first and fresh blocks come from `next_counter` onward, so the
// resumed stream never reproduces a block the producer already consumed.
RG_HD NativeEntropy entropy_resume_from_tail(const EntropySchedule& schedule,
                                             uint64_t logical_sample,
                                             const EntropyTail64& tail) {
    NativeEntropy e;
    entropy_init(e, schedule, logical_sample);
    e.counter = tail.next_counter;
    e.available = tail.count;
    e.bits = (tail.count >= 64u) ? tail.bits
                                 : (tail.bits & ((1ull << tail.count) - 1ull));
    return e;
}

} // namespace rg
