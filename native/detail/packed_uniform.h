// The high 60 bits are the accepted prefix; low nibble is depth/4.
#pragma once
#include "entropy.h"

namespace rg {

static_assert(NATIVE_COMPARISON_MAX_BITS == 15u * NATIVE_UNIFORM_REFINE_BITS,
             "PackedUniform60's 4-bit level nibble assumes exactly 15 "
             "refinement steps span NATIVE_COMPARISON_MAX_BITS");

struct PackedUniform60 {
    uint64_t v;
};

RG_HD PackedUniform60 packed_new() { return PackedUniform60{0}; }

RG_HD uint32_t packed_depth(const PackedUniform60& x) {
    return uint32_t(x.v & 0xFu) * NATIVE_UNIFORM_REFINE_BITS;
}

RG_HD uint64_t packed_prefix(const PackedUniform60& x) { return x.v >> 4; }

// Precondition: prefix < 2^(4*level), level <= 15.
RG_HD PackedUniform60 packed_from_raw(uint64_t prefix, uint32_t level) {
    return PackedUniform60{(prefix << 4) | (uint64_t)level};
}

} // namespace rg
