// RFC 8439 known answers and grouped stream addressing invariants.
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <set>
#include <utility>

#include "chacha20.h"
#include "entropy.h"

namespace {

int failures = 0;

void expect(bool condition, const char* message) {
    if (!condition) {
        std::fprintf(stderr, "FAIL: %s\n", message);
        ++failures;
    }
}

// RFC 8439 section 2.1.1.
void quarter_round_rfc8439_test() {
    uint32_t a = 0x11111111u, b = 0x01020304u, c = 0x9b8d6f43u, d = 0x01234567u;
    rg::chacha20::quarter_round(a, b, c, d);
    expect(a == 0xea2a92f4u && b == 0xcb1cf8ceu && c == 0x4581472eu && d == 0x5881c4bbu,
           "ChaCha20 quarter-round RFC 8439 2.1.1 vector");
}

// RFC 8439 section 2.3.2: key 00..1f, counter 1, nonce 00:00:00:09 00:00:00:4a
// 00:00:00:00. Expected keystream block read back as little-endian words.
void block_rfc8439_test() {
    uint8_t key_bytes[32];
    for (uint32_t i = 0; i < 32; ++i) key_bytes[i] = (uint8_t)i;
    uint32_t key[rg::chacha20::KEY_WORDS];
    for (uint32_t w = 0; w < rg::chacha20::KEY_WORDS; ++w) {
        key[w] = (uint32_t)key_bytes[4 * w + 0] |
                 ((uint32_t)key_bytes[4 * w + 1] << 8) |
                 ((uint32_t)key_bytes[4 * w + 2] << 16) |
                 ((uint32_t)key_bytes[4 * w + 3] << 24);
    }
    const uint32_t nonce[3] = {0x09000000u, 0x4a000000u, 0x00000000u};
    const uint32_t expected[16] = {
        0xe4e7f110u, 0x15593bd1u, 0x1fdd0f50u, 0xc47120a3u,
        0xc7f4d1c7u, 0x0368c033u, 0x9aaa2204u, 0x4e6cd4c3u,
        0x466482d2u, 0x09aa9f07u, 0x05d7c214u, 0xa2028bd9u,
        0xd19c12b5u, 0xb94e16deu, 0xe883d0cbu, 0x4e3c50a2u};
    uint32_t out[rg::chacha20::STATE_WORDS];
    rg::chacha20::block(key, 1, nonce, out);
    expect(std::memcmp(out, expected, sizeof(expected)) == 0,
           "ChaCha20 block RFC 8439 2.3.2 known-answer vector");

    // The counter must actually reach the state: the same key/nonce at a
    // different counter must give a different block. Without this, a
    // construction that silently ignored the counter would still pass the
    // vector above and would then reuse a block for every continuation.
    uint32_t other[rg::chacha20::STATE_WORDS];
    rg::chacha20::block(key, 2, nonce, other);
    expect(std::memcmp(out, other, sizeof(out)) != 0,
           "ChaCha20 counter is live in the block function");
}

// Exhaustive collision search over reduced-width domains. Every
// (id, tag, counter) in the reduced domain must map to a distinct
// (nonce, counter) pair -- which is the whole content of "no input reuse".
void address_mapping_collision_test() {
    std::set<std::pair<uint64_t, uint64_t>> seen;
    const rg::chacha20::AddressTag tags[2] = {rg::chacha20::ADDRESS_GROUP,
                                              rg::chacha20::ADDRESS_CONTINUATION};
    uint64_t tuples = 0;
    for (uint64_t id = 0; id < 256; ++id) {
        for (int tag_idx = 0; tag_idx < 2; ++tag_idx) {
            for (uint32_t counter = 0; counter < 16; ++counter) {
                uint32_t nonce[rg::chacha20::NONCE_WORDS];
                rg::chacha20::address_nonce(id, tags[tag_idx], nonce);
                // The full cipher input is (nonce, counter): 96 + 32 bits.
                const uint64_t low = (uint64_t)nonce[0] | ((uint64_t)nonce[1] << 32);
                const uint64_t high = (uint64_t)nonce[2] | ((uint64_t)counter << 32);
                if (!seen.insert(std::make_pair(low, high)).second) {
                    expect(false, "ChaCha20 address mapping collided on reduced domain");
                    return;
                }
                ++tuples;
            }
        }
    }
    expect(tuples == 256 * 2 * 16, "ChaCha20 address mapping enumerated the reduced domain");

    // Also sweep ids that straddle the 32-bit word boundary, where a naive
    // packing would truncate.
    seen.clear();
    for (uint32_t step = 0; step < 512; ++step) {
        const uint64_t id = 0xfffffffeull + step;
        uint32_t nonce[rg::chacha20::NONCE_WORDS];
        rg::chacha20::address_nonce(id, rg::chacha20::ADDRESS_GROUP, nonce);
        const uint64_t low = (uint64_t)nonce[0] | ((uint64_t)nonce[1] << 32);
        expect(low == id, "ChaCha20 nonce carries the full 64-bit id without truncation");
        if (!seen.insert(std::make_pair(low, (uint64_t)nonce[2])).second) {
            expect(false, "ChaCha20 address mapping collided across the word boundary");
            return;
        }
    }
}

// Full-width injectivity: the identifier fields are disjoint and
// recoverable, so the map is injective at full width and not merely on the
// sampled domain.
void address_mapping_full_width_structure_test() {
    const uint64_t ids[6] = {0ull, 1ull, 0xffffffffull, 0x100000000ull,
                             0xdeadbeefcafef00dull, 0xffffffffffffffffull};
    for (uint64_t id : ids) {
        for (uint32_t tag = 0; tag < 2; ++tag) {
            uint32_t nonce[rg::chacha20::NONCE_WORDS];
            rg::chacha20::address_nonce(id, (rg::chacha20::AddressTag)tag, nonce);
            const uint64_t recovered = (uint64_t)nonce[0] | ((uint64_t)nonce[1] << 32);
            expect(recovered == id, "ChaCha20 id field is recoverable at full width");
            expect(nonce[2] == tag, "ChaCha20 tag field is recoverable at full width");
        }
    }
}

// Grouped construction: quarter ownership is a fixed function of the
// logical sample, so no sample's behaviour can shift another's assignment.
void group_quarter_ownership_test() {
    for (uint64_t sample = 0; sample < 4096; ++sample) {
        const uint64_t group = rg::chacha20::group_of_sample(sample);
        const uint32_t lane = rg::chacha20::lane_of_sample(sample);
        expect(group * 4 + lane == sample, "group/lane decomposition is a bijection");
        expect(lane < 4u, "lane is within the block");
    }
    // Distinct samples sharing a block must own distinct quarters.
    for (uint64_t group = 0; group < 64; ++group) {
        std::set<uint32_t> lanes;
        for (uint32_t offset = 0; offset < 4; ++offset) {
            const uint64_t sample = group * 4 + offset;
            expect(rg::chacha20::group_of_sample(sample) == group,
                   "all four samples of a group map to that group");
            lanes.insert(rg::chacha20::lane_of_sample(sample));
        }
        expect(lanes.size() == 4, "the four samples of a group own four distinct quarters");
    }
}

// Continuations: a sample that exhausts its first reservoir draws in
// its own identity and can never land on a group block or on another sample's
// continuation.
void continuation_never_aliases_test() {
    std::set<std::pair<uint64_t, uint64_t>> group_blocks;
    for (uint64_t group = 0; group < 1024; ++group) {
        uint32_t nonce[rg::chacha20::NONCE_WORDS];
        rg::chacha20::address_nonce(group, rg::chacha20::ADDRESS_GROUP, nonce);
        group_blocks.insert(std::make_pair(
            (uint64_t)nonce[0] | ((uint64_t)nonce[1] << 32), (uint64_t)nonce[2] | (0ull << 32)));
    }
    for (uint64_t sample = 0; sample < 4096; ++sample) {
        for (uint32_t continuation = 1; continuation <= 4; ++continuation) {
            uint32_t nonce[rg::chacha20::NONCE_WORDS];
            rg::chacha20::address_nonce(sample, rg::chacha20::ADDRESS_CONTINUATION, nonce);
            const uint64_t low = (uint64_t)nonce[0] | ((uint64_t)nonce[1] << 32);
            const uint64_t high = (uint64_t)nonce[2] | ((uint64_t)continuation << 32);
            expect(group_blocks.find(std::make_pair(low, high)) == group_blocks.end(),
                   "a continuation block is never a group's first block");
        }
    }
}

// Independent Python cryptography ChaCha20 vector for the JAX leaf-to-sampler
// derivation (key bytes 0..31, counter 0, nonce words 4,0,0).
void sampler_key_test() {
    const uint32_t leaf[8] = {0x03020100u, 0x07060504u, 0x0b0a0908u, 0x0f0e0d0cu,
                              0x13121110u, 0x17161514u, 0x1b1a1918u, 0x1f1e1d1cu};
    const uint32_t expected[8] = {0x92f2f876u, 0x1ae3466bu, 0xd9f68996u, 0x03096e40u,
                                  0x236f5b7du, 0xc869e681u, 0x66eecd32u, 0x1b214709u};
    auto schedule = rg::derive_sampler_schedule(leaf);
    expect(schedule.valid && std::memcmp(schedule.key, expected, sizeof(expected)) == 0,
           "JAX sampler derivation uses all 256 bits of the specified ChaCha output");
    rg::entropy_schedule_clear(schedule);
}

} // namespace

int main() {
    quarter_round_rfc8439_test();
    block_rfc8439_test();
    address_mapping_collision_test();
    address_mapping_full_width_structure_test();
    group_quarter_ownership_test();
    continuation_never_aliases_test();
    sampler_key_test();

    if (failures == 0) {
        std::printf("PASS rg_chacha_check\n");
        return 0;
    }
    std::fprintf(stderr, "FAILURES: %d\n", failures);
    return 1;
}
