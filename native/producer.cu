#include "kernels.cuh"

namespace gml {
using namespace rg;

// Persistent producer. Each lane owns one logical slot until acceptance
// or failure. Grouped reservoirs belong to logical slots, not threads.
__global__ void produce(const RG_GRID_CONSTANT EntropySchedule schedule,
    uint32_t n, AcceptedTrace* traces, uint8_t* ok,
    uint32_t* next, uint32_t pool_size) {
    constexpr uint32_t pool = 128;
    __shared__ __align__(16) uint32_t stash_words[block_size / 32][4 * pool];
    uint32_t* const stash = stash_words[threadIdx.x >> 5];
    const uint32_t lane = threadIdx.x & 31u;
    uint32_t lane_mask;
    asm volatile("mov.u32 %0, %%lanemask_lt;" : "=r"(lane_mask));
    const uint32_t* const key = schedule.key;
    uint32_t pool_base = 0, pool_len = 0, used = 0;
    NativeEntropy e;
    uint32_t slot = 0, failed = 0;
    bool live = false, exhausted = false;
    for (;;) {
        while (!exhausted) {
            const uint32_t free = __ballot_sync(0xffffffffu, !live);
            if (!free) break;
            if (used == pool_len) {
                uint32_t base = 0;
                if (lane == 0) base = atomicAdd(next, pool_size);
                base = __shfl_sync(0xffffffffu, base, 0);
                if (base >= n) { exhausted = true; break; }
                __syncwarp();
                grouped_fill(key, base >> 2, pool_size >> 2, stash);
                __syncwarp();
                pool_base = base;
                pool_len = pool_size;
                used = 0;
            }
            const uint32_t take = rg_min_u32(__popc(free), pool_len - used);
            const uint32_t rank = __popc(free & lane_mask);
            if (!live && rank < take) {
                const uint32_t pos = used + rank;
                const uint32_t s = pool_base + pos;
                if (s < n) {
                    slot = s;
                    failed = 0;
                    entropy_init(e, schedule, s);
                    const uint4 r = *reinterpret_cast<const uint4*>(stash + 4 * pos);
                    entropy_preload_first(e, uint64_t(r.x) | (uint64_t(r.y) << 32),
                                             uint64_t(r.z) | (uint64_t(r.w) << 32));
                    live = true;
                }
            }
            used += take;
            if (uint64_t(pool_base) + used >= n) exhausted = true;
        }
        if (live) {
            AcceptedTrace trace;
            const auto result = proposal_step(e, failed, &trace);
            if (result == ProposalResult::accepted) {
                traces[slot] = trace;
                ok[slot] = 1;
            }
            if (result != ProposalResult::retry) {
                entropy_clear(e);
                live = false;
            }
        }
        if (__ballot_sync(0xffffffffu, live) == 0 && exhausted) break;
    }
}
}
