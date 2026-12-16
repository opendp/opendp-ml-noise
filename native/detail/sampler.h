// The sole sampler: bounded leading-ones shell proposals and K2 acceptance.
#pragma once
#include "k2_acceptance.h"

namespace rg {

RG_HD bool f64_is_finite(double v) {
    return ((f64_to_bits(v) >> 52) & 0x7ffull) != 0x7ffull;
}

constexpr uint64_t NATIVE_SHELL_RUN_LIMIT = NATIVE_SAMPLER_K_MAX * NATIVE_SAMPLER_K_MAX + 1;
static_assert(NATIVE_SAMPLER_K_MAX < (1ull << 31), "K_MAX^2 + 1 must fit in 64 bits");

// Bit n of this mask is set iff n is a perfect square: 0, 1, 4.
constexpr uint32_t SHELL_SQUARE_MASK8 = (1u << 0) | (1u << 1) | (1u << 4);

RG_HD bool shell_from_run(uint64_t n, uint64_t* k_out) {
    // floor(sqrt(n)) by bitwise binary search: n < 2^40, so k < 2^20.
    uint64_t k = 0;
    const int top = n == 0 ? 0 : (int)((63u - clz64(n)) >> 1);
    for (int bit = top; bit >= 0; --bit) {
        const uint64_t candidate = k | (1ull << bit);
        if (candidate * candidate <= n) k = candidate;
    }
    if (k * k != n || k > NATIVE_SAMPLER_K_MAX) return false;
    *k_out = k;
    return true;
}

RG_HD bool sample_k_binary_run_once(NativeEntropy& e, uint64_t* k_out) {
    bool terminated;
    const uint64_t n = draw_ones_run(e, NATIVE_SHELL_RUN_LIMIT, &terminated);
    if (n < 8u) {
        if ((SHELL_SQUARE_MASK8 >> n) & 1u) {
            *k_out = (n == 4u) ? 2u : n;
            return true;
        }
        return false;
    }
    return terminated && shell_from_run(n, k_out);
}

RG_HD bool sample_k_binary_counted(NativeEntropy& e, uint64_t* k_out, uint32_t* failed) {
    while (*failed < MAX_ATTEMPTS) {
        if (sample_k_binary_run_once(e, k_out)) return true;
        *failed += 1;
    }
    return false;
}

struct AcceptedTrace {
    uint64_t prefix;    // PackedUniform60 raw
    uint64_t tail_bits; // carried producer keystream, draw order
    uint32_t producer_counter; // first ChaCha unit the producer did not use
    uint32_t k_and_count;      // k in bits 0..19, carried bit count in 24..30
                               // counter bits 32..35 in 20..23
};
static_assert(sizeof(AcceptedTrace) == 24,
             "AcceptedTrace unexpectedly expanded");

RG_HD uint64_t trace_k(const AcceptedTrace& t) {
    return (uint64_t)(t.k_and_count & ((1u << TRACE_SHELL_BITS) - 1));
}

RG_HD uint32_t trace_count(const AcceptedTrace& t) {
    return (t.k_and_count >> (TRACE_SHELL_BITS + TRACE_COUNTER_HIGH_BITS)) & ((1u << TRACE_COUNT_BITS) - 1);
}

RG_HD PackedUniform60 trace_prefix(const AcceptedTrace& t) {
    return PackedUniform60{t.prefix};
}

RG_HD EntropyTail64 trace_tail(const AcceptedTrace& t) {
    EntropyTail64 tail;
    tail.bits = t.tail_bits;
    tail.next_counter = (uint64_t)t.producer_counter;
    tail.next_counter |= (uint64_t)((t.k_and_count >> TRACE_SHELL_BITS) & ((1u << TRACE_COUNTER_HIGH_BITS) - 1)) << 32;
    tail.count = (uint8_t)trace_count(t);
    return tail;
}

// Packs an accepted transcript plus the producer's exported tail. Fails
// closed if either bound is violated rather than truncating a field: a
// silently truncated block counter would be counter *reuse*.
RG_HD bool trace_pack(uint64_t k, PackedUniform60 prefix,
                            const EntropyTail64& tail, AcceptedTrace* out) {
    if (k > NATIVE_SAMPLER_K_MAX) return false;
    if (tail.count > 64u) return false;
    if (tail.next_counter >= TRACE_COUNTER_LIMIT) return false;
    out->prefix = prefix.v;
    out->tail_bits = tail.bits;
    out->producer_counter = (uint32_t)tail.next_counter;
    out->k_and_count = (uint32_t)k | ((uint32_t)tail.count << (TRACE_SHELL_BITS + TRACE_COUNTER_HIGH_BITS));
    out->k_and_count |= (uint32_t)(tail.next_counter >> 32) << TRACE_SHELL_BITS;   // < 2^36 checked above
    return true;
}

enum class ProposalResult { accepted, retry, failed };

// One logical step shared by scalar replay and the persistent scheduler.
RG_HD ProposalResult proposal_step(NativeEntropy& e, uint32_t& failed,
                                   AcceptedTrace* out) {
    if (!entropy_ok(e)) return ProposalResult::failed;
    uint64_t k;
    if (!sample_k_binary_counted(e, &k, &failed))
        return ProposalResult::failed;
    PackedUniform60 prefix = packed_new();
    const bool accepted = accept_fraction_k2(e, k, prefix);
    if (!entropy_ok(e)) return ProposalResult::failed;
    if (!accepted) {
        ++failed;
        return ProposalResult::retry;
    }
    return trace_pack(k, prefix, entropy_export_tail64(e), out)
        ? ProposalResult::accepted : ProposalResult::failed;
}

} // namespace rg
