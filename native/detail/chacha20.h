// RFC 8439 ChaCha20 block and grouped sampler address mapping.
// Named state words keep the hot permutation in registers.
#pragma once
#include "portability.h"

namespace rg {
namespace chacha20 {

constexpr uint32_t ROUNDS = 20;      // ChaCha20 proper: 20 rounds = 10 double rounds
constexpr uint32_t STATE_WORDS = 16; // 512-bit block
constexpr uint32_t KEY_WORDS = 8;    // 256-bit key
constexpr uint32_t NONCE_WORDS = 3;  // 96-bit nonce (RFC 8439 layout)

// "expand 32-byte k", the RFC 8439 sigma constants, as little-endian words.
constexpr uint32_t SIGMA0 = 0x61707865u;
constexpr uint32_t SIGMA1 = 0x3320646eu;
constexpr uint32_t SIGMA2 = 0x79622d32u;
constexpr uint32_t SIGMA3 = 0x6b206574u;

RG_HD uint32_t rotate_left(uint32_t value, uint32_t bits) {
#if defined(__CUDA_ARCH__)
    return __funnelshift_l(value, value, bits);
#else
    return (value << bits) | (value >> (32u - bits));
#endif
}

// RFC 8439 section 2.1. Operates on references so the state stays in
// registers; there is no addressable array to index.
RG_HD void quarter_round(uint32_t& a, uint32_t& b, uint32_t& c, uint32_t& d) {
    a += b; d ^= a; d = rotate_left(d, 16);
    c += d; b ^= c; b = rotate_left(b, 12);
    a += b; d ^= a; d = rotate_left(d, 8);
    c += d; b ^= c; b = rotate_left(b, 7);
}

// One ChaCha20 block: 512 pseudorandom bits as 16 little-endian words.
//
// `key` is 8 words, `nonce` is 3 words, `counter` is the 32-bit block counter.
// The output is the 20-round permutation of the initial state added word-wise
// to that initial state (the feed-forward is what makes the block function
// non-invertible and is not optional).
RG_HD void block(const uint32_t key[KEY_WORDS], uint32_t counter,
                 const uint32_t nonce[NONCE_WORDS],
                 uint32_t out[STATE_WORDS]) {
    const uint32_t initial0 = SIGMA0, initial1 = SIGMA1;
    const uint32_t initial2 = SIGMA2, initial3 = SIGMA3;
    const uint32_t initial4 = key[0], initial5 = key[1];
    const uint32_t initial6 = key[2], initial7 = key[3];
    const uint32_t initial8 = key[4], initial9 = key[5];
    const uint32_t initial10 = key[6], initial11 = key[7];
    const uint32_t initial12 = counter;
    const uint32_t initial13 = nonce[0];
    const uint32_t initial14 = nonce[1];
    const uint32_t initial15 = nonce[2];

    uint32_t x0 = initial0, x1 = initial1, x2 = initial2, x3 = initial3;
    uint32_t x4 = initial4, x5 = initial5, x6 = initial6, x7 = initial7;
    uint32_t x8 = initial8, x9 = initial9, x10 = initial10, x11 = initial11;
    uint32_t x12 = initial12, x13 = initial13, x14 = initial14, x15 = initial15;

#pragma unroll
    for (uint32_t double_round = 0; double_round < ROUNDS / 2; ++double_round) {
        // Column round.
        quarter_round(x0, x4, x8, x12);
        quarter_round(x1, x5, x9, x13);
        quarter_round(x2, x6, x10, x14);
        quarter_round(x3, x7, x11, x15);
        // Diagonal round.
        quarter_round(x0, x5, x10, x15);
        quarter_round(x1, x6, x11, x12);
        quarter_round(x2, x7, x8, x13);
        quarter_round(x3, x4, x9, x14);
    }

    out[0] = x0 + initial0;    out[1] = x1 + initial1;
    out[2] = x2 + initial2;    out[3] = x3 + initial3;
    out[4] = x4 + initial4;    out[5] = x5 + initial5;
    out[6] = x6 + initial6;    out[7] = x7 + initial7;
    out[8] = x8 + initial8;    out[9] = x9 + initial9;
    out[10] = x10 + initial10; out[11] = x11 + initial11;
    out[12] = x12 + initial12; out[13] = x13 + initial13;
    out[14] = x14 + initial14; out[15] = x15 + initial15;
}

// For one secret invocation key, (id, tag, counter) is injectively
// encoded in the 96-bit nonce and 32-bit block counter. Group block 0
// belongs to four samples, each with a distinct quarter. Continuation
// blocks 1..UINT32_MAX belong exclusively to the individual sample.
// Distinct invocation keys are a cryptographic assumption, not an
// unconditional injection across independent random keys.
enum AddressTag : uint32_t {
    ADDRESS_GROUP = 0,
    ADDRESS_CONTINUATION = 1,
};
// Address tag 2 is reserved; do not reuse.

// Build the nonce for a logical address. Kept separate from `block` so the
// mapping can be tested for collisions on its own, which is one of the
// handoff's correctness gates.
RG_HD void address_nonce(uint64_t id, AddressTag tag, uint32_t nonce[NONCE_WORDS]) {
    nonce[0] = (uint32_t)id;
    nonce[1] = (uint32_t)(id >> 32);
    nonce[2] = (uint32_t)tag;
}

// The first reservoir of logical sample `s` under the grouped construction:
// block g = s >> 2, quarter lane = s & 3.
RG_HD uint64_t group_of_sample(uint64_t sample) { return sample >> 2; }
RG_HD uint32_t lane_of_sample(uint64_t sample) { return (uint32_t)(sample & 3ull); }

} // namespace chacha20
} // namespace rg
