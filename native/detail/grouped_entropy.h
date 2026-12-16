#pragma once
#include "entropy.h"

namespace rg {

// Block 0 of group identity `group`: the 16 words whose quarters are unit 0 of
// samples 4*group .. 4*group + 3. Host and device; the host tests use it as
// the reference the device fills are compared with.
RG_HD void chacha_group_block_words(const uint32_t* key, uint64_t group,
                                    uint32_t out[chacha20::STATE_WORDS]) {
    uint32_t nonce[chacha20::NONCE_WORDS];
    chacha20::address_nonce(group, chacha20::ADDRESS_GROUP, nonce);
    chacha20::block(key, 0u, nonce, out);
}

#if defined(__CUDACC__)
// One lane, one whole group block, written as four 16-byte stores.
static __device__ __noinline__ void chacha_group_block_to(const uint32_t* key,
                                                          uint64_t group,
                                                          uint32_t* dst16) {
    uint32_t w[chacha20::STATE_WORDS];
    chacha_group_block_words(key, group, w);
    uint4* d = reinterpret_cast<uint4*>(dst16);
    d[0] = make_uint4(w[0], w[1], w[2], w[3]);
    d[1] = make_uint4(w[4], w[5], w[6], w[7]);
    d[2] = make_uint4(w[8], w[9], w[10], w[11]);
    d[3] = make_uint4(w[12], w[13], w[14], w[15]);
}

// Four lanes (a quad: lanes 4m .. 4m+3), one group block. Lane j of the quad
// holds column j of the ChaCha state (words j, 4+j, 8+j, 12+j), so the column
// round is one local quarter-round per lane and the diagonal round is one
// local quarter-round after rotating rows b, c, d by 1, 2, 3 lanes within the
// quad -- six shuffles per double round. Lane j finally writes word 4q + j of
// row q, which lands the quarters in the shared layout without a transpose.
//
// Must be called by all 32 lanes of the warp at a convergent point.
static __device__ __noinline__ void chacha_group_block_coop(const uint32_t* key,
                                                            uint64_t group,
                                                            uint32_t* dst16) {
    const uint32_t lane = threadIdx.x & 31u;
    const uint32_t j = lane & 3u;
    const uint32_t quad = lane & ~3u;
    const uint32_t a0 = j == 0 ? chacha20::SIGMA0 : j == 1 ? chacha20::SIGMA1
                      : j == 2 ? chacha20::SIGMA2 : chacha20::SIGMA3;
    const uint32_t b0 = key[j];
    const uint32_t c0 = key[4u + j];
    // Row 3 is (counter = 0, nonce = id_lo, id_hi, ADDRESS_GROUP).
    const uint32_t d0 = j == 1 ? (uint32_t)group
                      : j == 2 ? (uint32_t)(group >> 32)
                      : j == 3 ? (uint32_t)chacha20::ADDRESS_GROUP : 0u;
    uint32_t a = a0, b = b0, c = c0, d = d0;
    const uint32_t l1 = quad | ((j + 1u) & 3u);
    const uint32_t l2 = quad | ((j + 2u) & 3u);
    const uint32_t l3 = quad | ((j + 3u) & 3u);
#pragma unroll
    for (uint32_t r = 0; r < chacha20::ROUNDS / 2; ++r) {
        chacha20::quarter_round(a, b, c, d);
        b = __shfl_sync(0xffffffffu, b, l1);
        c = __shfl_sync(0xffffffffu, c, l2);
        d = __shfl_sync(0xffffffffu, d, l3);
        chacha20::quarter_round(a, b, c, d);
        b = __shfl_sync(0xffffffffu, b, l3);
        c = __shfl_sync(0xffffffffu, c, l2);
        d = __shfl_sync(0xffffffffu, d, l1);
    }
    dst16[j] = a + a0;
    dst16[4u + j] = b + b0;
    dst16[8u + j] = c + c0;
    dst16[12u + j] = d + d0;
}

// Fill `groups` group blocks, starting at logical group `first_group`, into
// words[16 * g ...]. Called by all 32 lanes of a warp at a convergent point;
// the caller syncs the warp before and after.
// Public pool size: 8 or 32 groups.
__device__ __forceinline__ void grouped_fill(const uint32_t* key, uint64_t first_group,
                                             uint32_t groups, uint32_t* words) {
    const uint32_t lane = threadIdx.x & 31u;
    if (groups == 32u) {
        chacha_group_block_to(key, first_group + lane, words + 16u * lane);
    } else {  // 8 groups, one per quad
        const uint32_t g = lane >> 2;
        chacha_group_block_coop(key, first_group + g, words + 16u * g);
    }
}
#endif

} // namespace rg
