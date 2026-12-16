#pragma once
#include "sampler.h"
#include "test_entropy.h"

// Scalar replay of the production proposal step. Smaller caps are tested
// by starting with the corresponding number of proposals already spent.
inline bool replay_trace(rg::NativeEntropy& e, rg::AcceptedTrace* out,
                         uint32_t limit = rg::MAX_ATTEMPTS) {
    if (limit > rg::MAX_ATTEMPTS) return false;
    uint32_t failed = rg::MAX_ATTEMPTS - limit;
    for (;;) {
        switch (rg::proposal_step(e, failed, out)) {
        case rg::ProposalResult::accepted: return true;
        case rg::ProposalResult::failed: return false;
        case rg::ProposalResult::retry: break;
        }
    }
}
