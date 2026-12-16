// Linux host acquisition of a fresh 256-bit invocation key.
#pragma once

#include <errno.h>
#include <stddef.h>
#include <sys/random.h>
#include <sys/types.h>
#include "entropy.h"

namespace rg {

// No deterministic fallback, extra master key, or invocation counter.
// Uniform bytes directly fill the ChaCha key words.
[[nodiscard]] inline bool entropy_schedule_from_os(EntropySchedule* out) {
    entropy_schedule_clear(*out);
    auto* bytes = reinterpret_cast<uint8_t*>(out->key);
    size_t offset = 0;
    while (offset < sizeof(out->key)) {
        const ssize_t received = getrandom(bytes + offset, sizeof(out->key) - offset, 0);
        if (received < 0 && errno == EINTR) continue;
        if (received <= 0) {
            entropy_schedule_clear(*out);
            return false;
        }
        offset += size_t(received);
    }
    out->valid = true;
    return true;
}

} // namespace rg
