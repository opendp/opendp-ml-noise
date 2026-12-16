#include <cstdint>
#include <cstdio>
#include <cstring>

#include "csprng_host.h"
#include "grouped_entropy.h"
#include "test_entropy.h"

namespace {

int failures = 0;

void expect(bool condition, const char* message) {
    if (!condition) {
        std::fprintf(stderr, "FAIL: %s\n", message);
        ++failures;
    }
}

bool all_zero(const void* data, size_t size) {
    const uint8_t* bytes = static_cast<const uint8_t*>(data);
    uint8_t combined = 0;
    for (size_t i = 0; i < size; ++i) combined |= bytes[i];
    return combined == 0;
}

// Independent known answers: Python cryptography ChaCha20, key bytes 0..31,
// RFC state counter||nonce encoded little endian. Each row crosses the
// first group quarter and two distinct continuation blocks.
struct GroupedStreamKat {
    uint64_t sample;
    uint64_t words[12];
};
// Assemble the expected little-endian quarter independently of the producer.
rg::EntropyBlock128 quarter_words(const uint32_t* w) {
    return {uint64_t(w[0]) | (uint64_t(w[1]) << 32),
            uint64_t(w[2]) | (uint64_t(w[3]) << 32)};
}

void grouped_stream_known_answer_test() {
    static const GroupedStreamKat cases[] = {
{0x0000000000000000ull, {0x6a19c5d97d2bfd39ull, 0x494adcb87703bd8dull, 0x6d47db0976017053ull, 0x93e3c5c5c7a0d186ull, 0x47ef9b8a1ac58546ull, 0x4351c20d645f7df3ull, 0xd41bfd449f6da6c7ull, 0x99d5202479c067fcull, 0x12e75f702d222780ull, 0x3f14cfbcca2da71full, 0xce4590764c36d86aull, 0xded1b5935856e65eull}},
{0x0000000000000001ull, {0xcc6adebc6fd8358aull, 0x9224ead84c7dccb2ull, 0xbcf19e4bf961be5bull, 0x55f8cbbe71f60c5full, 0x10bdce84fcc4741bull, 0x482f517cba37a4fcull, 0x2ecdd7d971f7df91ull, 0x5141fbdbcf54e114ull, 0xc3498be48485a08eull, 0x6e0d4a5d4aba5dc8ull, 0xa060cc61c450037dull, 0x20f72dcd172e530bull}},
{0x0000000000000002ull, {0xab2360a2e7cc232bull, 0x647fc83a69ef0e3full, 0xf276c1a27242e4d0ull, 0x945a29efa78a35caull, 0x0eadccbc61854181ull, 0x21bba42cc7d41fcdull, 0x437acea103511490ull, 0x9cf7304385f25496ull, 0x901475fdb3fe93b3ull, 0x7edf357f214ba616ull, 0xed88ad17c87903fcull, 0x12b8bb9d8605fc34ull}},
{0x0000000000000003ull, {0x2da3f7b1ea358225ull, 0x0c415b48a06227c2ull, 0x245096bdda475a08ull, 0xca92561aa71ec079ull, 0xe89a8d628f1022aeull, 0x566e2185219e2747ull, 0x8223473a15b900d9ull, 0xe51bb5aeee9e5f18ull, 0xfbf2b9cc22090f16ull, 0x60ddbd7a300e5bbfull, 0x4af930972b6ffe18ull, 0x9d50bfdf45b8b832ull}},
{0x0000000000000007ull, {0xe68e39140e3af209ull, 0xa20e61cdf2dc7c53ull, 0x8a5c7b60c2e34180ull, 0x7ae7411382189bd7ull, 0x58267e6bd51f0a3cull, 0xb22b35339a824275ull, 0xea7a3168cc1b9418ull, 0x6a483522bd19c8cfull, 0x69071405ea937d27ull, 0xa995b21f5a0dc105ull, 0x2040101630f15958ull, 0xcebd18f15091083bull}},
{0x0000000100000005ull, {0x22fb00565e1683aeull, 0x8ca9016590606b24ull, 0x675b7e14a28e1dc3ull, 0x7674f165424c4d44ull, 0x8220c208bbeaff33ull, 0x55a755e3200d6b33ull, 0x5827967fde96d37eull, 0x965a73b2720c95dcull, 0xffb141252d881476ull, 0x81732f5cab5fcb15ull, 0xc0bd4c6e91ae910dull, 0x63cd930914cda10eull}},
{0xffffffffffffffffull, {0xb72b1ec8ef3c6e2cull, 0x266e89c64e68aa4cull, 0xc47de1e2163cc972ull, 0x9c444477074756e2ull, 0x13b44a584618f0a9ull, 0xd2000cc26468a040ull, 0x0f885ed4425109d6ull, 0xda4e121386f0bd4aull, 0x7682cf079ca98cc2ull, 0xa145960f2efdd37eull, 0xe9ed8db8f42d9596ull, 0x2064032e9c8f3d50ull}},
    };
    for (const GroupedStreamKat& c : cases) {
        rg::EntropySchedule schedule{{0x03020100u, 0x07060504u, 0x0b0a0908u, 0x0f0e0d0cu,
                                      0x13121110u, 0x17161514u, 0x1b1a1918u, 0x1f1e1d1cu}, true};
        rg::NativeEntropy entropy;
        rg::entropy_init(entropy, schedule, c.sample);
        bool same = true;
        for (uint64_t w : c.words) same = same && (rg::draw_u64(entropy) == w);
        expect(same && rg::entropy_ok(entropy),
               "grouped ChaCha20 stream matches the independent Python vectors");
        rg::entropy_clear(entropy);
        rg::entropy_schedule_clear(schedule);
    }

    // The group block is the four samples' unit 0, quarter by quarter; the
    // amortized implementations (grouped_entropy.h) start from it.
    rg::EntropySchedule schedule = rg::test_schedule(39);
    const uint32_t* key = schedule.key;
    const uint64_t groups[] = {0ull, 1ull, 12345ull, (1ull << 32) + 1ull, (1ull << 62) - 1ull};
    for (uint64_t group : groups) {
        uint32_t w[rg::chacha20::STATE_WORDS];
        rg::chacha_group_block_words(key, group, w);
        for (uint32_t q = 0; q < 4; ++q) {
            const rg::EntropyBlock128 a = rg::chacha_grouped_unit(key, 4 * group + q, 0);
            const rg::EntropyBlock128 b = quarter_words(w + 4 * q);
            expect(a.lo == b.lo && a.hi == b.hi, "group block quarter q is unit 0 of sample 4g + q");
        }
    }

    // Preloading unit 0 is unobservable: a preloaded stream and a lazy one
    // agree on subsequent draws, run lengths and the exported tail.
    uint64_t rng = 0x0123456789abcdefull;
    auto next = [&rng]() { rng = rg::diag_mix64(rng + 0x9e3779b97f4a7c15ull); return rng; };
    uint32_t traces = 0;
    for (uint64_t sample = 0; sample < 4096; ++sample) {
        const uint64_t s = sample * 0x10001ull + (sample & 7u);
        rg::NativeEntropy lazy, pre;
        rg::entropy_init(lazy, schedule, s);
        rg::entropy_init(pre, schedule, s);
        uint32_t w[rg::chacha20::STATE_WORDS];
        rg::chacha_group_block_words(key, s >> 2, w);
        const rg::EntropyBlock128 u = quarter_words(w + 4 * (s & 3u));
        rg::entropy_preload_first(pre, u.lo, u.hi);
        bool same = true;
        const uint32_t steps = 1u + (uint32_t)(next() % 24u);
        for (uint32_t i = 0; i < steps && same; ++i) {
            uint64_t r = next();
            switch (r % 4u) {
            case 0: case 1: case 3: {
                const uint32_t width = 1u + (uint32_t)((r >> 8) % 64u);
                same = rg::draw_bits(lazy, width) == rg::draw_bits(pre, width);
                break;
            }
            case 2: {
                bool t1 = false, t2 = false;
                const uint64_t limit = 1u + (r >> 8) % 70u;
                same = rg::draw_ones_run(lazy, limit, &t1) == rg::draw_ones_run(pre, limit, &t2) &&
                       t1 == t2;
                break;
            }
            }
            const rg::EntropyTail64 a = rg::entropy_export_tail64(lazy);
            const rg::EntropyTail64 b = rg::entropy_export_tail64(pre);
            same = same && a.bits == b.bits && a.count == b.count &&
                   a.next_counter == b.next_counter && lazy.counter == pre.counter;
        }
        expect(same, "a preloaded stream is indistinguishable from a lazy one");
        ++traces;
    }
    // Preloading a stream that is not fresh, or has failed, changes nothing.
    rg::NativeEntropy used;
    rg::entropy_init(used, schedule, 9);
    (void)rg::draw_bits(used, 3);
    const rg::NativeEntropy before = used;
    rg::entropy_preload_first(used, 1, 2);
    expect(used.counter == before.counter && used.bits == before.bits &&
               used.available == before.available && used.cache == before.cache,
           "preload refuses a stream that already drew");
    rg::NativeEntropy dead;
    rg::entropy_init(dead, schedule, 9);
    dead.failed = true;
    rg::entropy_preload_first(dead, 1, 2);
    expect(dead.counter == 0 && dead.available == 0 && !dead.has_cache,
           "preload refuses a failed stream");

    // Exhaustion: unit 4 * (2^32 - 1) is continuation block 2^32 - 1, the last
    // the 32-bit counter can address; the next unit fails closed.
    rg::NativeEntropy e;
    rg::entropy_init(e, schedule, 5);
    e.counter = rg::ENTROPY_COUNTER_LIMIT - 1;
    expect(e.counter == 4ull * 0xFFFFFFFFull, "the last grouped unit is 4 * (2^32 - 1)");
    (void)rg::draw_u64(e);
    (void)rg::draw_u64(e);
    expect(rg::entropy_ok(e) && e.counter == rg::ENTROPY_COUNTER_LIMIT,
           "grouped stream serves its last continuation unit");
    expect(rg::draw_u64(e) == 0 && !rg::entropy_ok(e),
           "grouped stream fails closed past continuation block 2^32 - 1");
    rg::entropy_schedule_clear(schedule);
    std::printf("grouped ChaCha20 mapping: %zu independent vectors, group-block quarters, "
                "%u preload-equivalence traces, exhaustion bound\n",
                sizeof(cases) / sizeof(cases[0]), traces);
}

void bounds_tests() {
    auto schedule = rg::test_schedule(7);
    rg::NativeEntropy exhausted;
    rg::entropy_init(exhausted, schedule, 0);
    exhausted.counter = UINT64_MAX;
    expect(rg::draw_u64(exhausted) == 0 && !rg::entropy_ok(exhausted),
           "counter exhaustion fails closed without wrapping");
    rg::entropy_clear(exhausted);

    rg::NativeEntropy invalid_bits;
    rg::entropy_init(invalid_bits, schedule, 0);
    expect(rg::draw_bits(invalid_bits, 65) == 0 &&
               !rg::entropy_ok(invalid_bits),
           "draw_bits rejects widths above 64");
    rg::entropy_clear(invalid_bits);

    rg::entropy_schedule_clear(schedule);
}

void os_key_test() {
    rg::EntropySchedule schedule{};
    expect(rg::entropy_schedule_from_os(&schedule) && schedule.valid,
           "OS supplies a complete 256-bit invocation key");
    rg::entropy_schedule_clear(schedule);
    expect(all_zero(&schedule, sizeof(schedule)), "schedule teardown wipes keys");
    rg::NativeEntropy cleared;
    rg::entropy_init(cleared, schedule, 0);
    expect(rg::draw_u64(cleared) == 0 && !rg::entropy_ok(cleared),
           "a cleared schedule fails closed");
    rg::entropy_clear(cleared);
}

// ============================================================
// Producer-to-finalizer entropy carry
// ============================================================

// The bit sequence a stream produces, expanded independently of
// NativeEntropy: block c contributes out[0] then out[1], each low-order bit
// first. This is the "uninterrupted reference entropy" the export/resume pair
// has to agree with.
bool reference_stream_bit(const rg::EntropySchedule& schedule,
                          uint64_t logical_sample, uint64_t index) {
    const uint64_t counter = index / 128u;
    const uint64_t within = index % 128u;
    uint64_t block[2];
    // Through the retained grouped ChaCha20 block primitive.
    rg::NativeEntropy at;
    rg::entropy_init(at, schedule, logical_sample);
    at.counter = counter;
    rg::entropy_block(at, block);
    const uint64_t word = block[within / 64u];
    return ((word >> (within % 64u)) & 1ull) != 0;
}

void entropy_tail_carry_tests() {
    const auto schedule = rg::test_schedule(20260812);
    const uint64_t sample = 99;

    // Sweep every distinct buffer state a producer can stop in: how many bits
    // it consumed determines both `available` and whether a cached half
    // block is still unread.
    for (uint32_t consumed = 0; consumed <= 200u; ++consumed) {
        rg::NativeEntropy producer;
        rg::entropy_init(producer, schedule, sample);
        uint32_t drawn = 0;
        while (drawn < consumed) {
            const uint32_t take = rg::rg_min_u32(7u, consumed - drawn);
            rg::draw_bits(producer, take);
            drawn += take;
        }

        const uint64_t counter_before = producer.counter;
        const rg::EntropyTail64 tail = rg::entropy_export_tail64(producer);
        expect(producer.counter == counter_before,
               "entropy_export_tail64 generates no ChaCha unit");
        expect(tail.next_counter == counter_before,
               "the exported tail reports the stream's own next counter");
        expect(tail.count <= 64u, "the exported tail holds at most 64 bits");

        // Every carried bit must be the bit the uninterrupted stream would
        // have produced next, in order.
        for (uint32_t i = 0; i < tail.count; ++i) {
            const bool carried = ((tail.bits >> i) & 1ull) != 0;
            expect(carried == reference_stream_bit(schedule, sample, consumed + i),
                   "carried tail bits continue the producer's bit sequence");
        }

        // A resumed stream serves the carried bits and then jumps to the
        // first unit the producer never used -- deliberately discarding the
        // residue above 64 bits rather than reusing a counter.
        rg::NativeEntropy resumed =
            rg::entropy_resume_from_tail(schedule, sample, tail);
        for (uint32_t i = 0; i < tail.count; ++i) {
            const bool served = rg::draw_bits(resumed, 1) != 0;
            expect(served == reference_stream_bit(schedule, sample, consumed + i),
                   "resume replays the carried bits before generating anything");
        }
        expect(resumed.counter == tail.next_counter,
               "serving carried bits alone generates no ChaCha unit");
        for (uint32_t i = 0; i < 96u; ++i) {
            const bool served = rg::draw_bits(resumed, 1) != 0;
            expect(served == reference_stream_bit(schedule, sample,
                                                 tail.next_counter * 128u + i),
                   "resume continues at the first unused unit");
        }
        expect(resumed.counter > tail.next_counter,
               "resume advances the counter once the carried bits run out");
    }

    // A failed stream must not hand out bits at all.
    rg::NativeEntropy failed;
    rg::entropy_init(failed, schedule, sample);
    rg::draw_bits(failed, 40);
    rg::entropy_clear(failed);
    const rg::EntropyTail64 dead = rg::entropy_export_tail64(failed);
    expect(dead.count == 0, "a cleared stream carries no bits");
}

} // namespace

int main() {
    grouped_stream_known_answer_test();
    separation_and_bounds_tests();
    os_key_test();
    entropy_tail_carry_tests();
    if (failures != 0) return 1;
    std::printf("Grouped ChaCha20 KAT, exhaustion, "
                "OS-key, and entropy-tail carry tests passed\n");
    return 0;
}
