# OpenDPKernels

A Lean formalization of the sampler in [`../native`](../native), built on
[OpenDP Lean](https://github.com/opendp/opendp-lean). It follows the
specification in [docs/PRIVACY.md](../docs/PRIVACY.md) and
[docs/K2-LAW.md](../docs/K2-LAW.md); section numbers below refer to
those documents.

## Status

> [!WARNING]
> **Research in progress. The proofs cover only the scope stated below.**

## What is proved

`makeGaussian_public`: for inputs at L2 distance `D`, the binary32 vectors
released by `makeGaussian domain dim σ clip p` satisfy zero-concentrated
differential privacy with

```text
ρ ≤ (1+2^-20)((1+2^-41)(1+2^-31) D²/(2σ²) + d/2^83) + (1+2^20) d/2^129
```

when the random bits are independent and uniform. Every theorem uses only the
axioms `propext`, `Classical.choice` and `Quot.sound`.

The proof has three parts:

1. The specified law satisfies zCDP (`vector_zCDP`, Theorem 2.1).
2. The native sampler has that law. Each level refines the one above it:

   | level | Lean | law |
   | --- | --- | --- |
   | eager reference | `releaseSampler` | `releaseSampler_law` |
   | native order | `nativeRelease` | `nativeRelease_law` |
   | every native read, in order and width | `releaseProg` | `releaseProg_law` |
   | uniform tape | `releaseTape` | `releaseTape_law` |
   | the `entropy.h` stream | `releaseStream` | `releaseStream_eq` |

   The fixed-width C arithmetic equals the exact arithmetic it implements
   (`k2Threshold_eq`, `normalizedResolve_eq`, `normalizedIndexToF32_eq`).
3. The OpenDP constructors `makeIndices`, `makeAlignment`, `makeFloatIndices`,
   `makeF32` and `makeGaussian` have sound privacy maps.

The constructors reject public parameters outside the supported profile, and
nonfinite inputs are outside the privacy domain. `makeAlignment` checks its
floating-point bounds exactly in rationals, so soundness does not depend on
how they were computed.

## Layout

Modules build with `warningAsError`. A transcription of a C function takes its
name in camel case (`k2_exponent` becomes `k2Exponent`).

| module | contents | main results |
| --- | --- | --- |
| **`Spec/`** | | |
| `Tables` | native constants, generated from `native/detail/k2_tables.h` | |
| `Law` | the acceptance law of `M = 64` proposals | `attemptsLaw_none`, `attemptsLaw_some` |
| `Certificate` | the integer table certificate, checked by the kernel | `factors_ok`, `rows_ok`, `resource_ok` |
| `Bounds` | what the certificate means | `accReal_bounds`, `success_ge`, `attemptsLaw_none_le` |
| `Release` | `release`, `vectorRelease` and the binary32 encoding | `release_probability` |
| **`Privacy/`** | | |
| `ReweightedGaussian` | Theorem 4.1 | `renyi_moment` |
| `Coupling` | the coupling with a Gaussian (Lemma 6.1) | `weight_bounds`, `release_some` |
| `FullSupport` | the full-support density (4.1) | `fullLaw_moment` |
| `Coordinate` | Theorem 2.1 for one coordinate | `support_bridge`, `release_moment` |
| `Vector` | Theorem 2.1 for vectors | `vector_moment`, `vector_zCDP` |
| **`Implementation/`** | | |
| `SamplerLaw` | laws of `Sampler` programs | |
| `Reference` | the eager reference sampler | `releaseSampler_law` |
| `Accept` | `k2_accept_core` | `nativeDecision_eq` |
| `Resolve` | `normalized_resolve` and the finalizer (Lemma 6.2) | `resolveIndex_spec`, `lazyIndex_spec` |
| `Native` | the native-order sampler | `nativeRelease_law` |
| `BitTape` | bit programs on finite uniform tapes | `tapeLaw_run_cont`, `tapeLaw_gap` |
| `Programs` | the native kernels as bit programs | `acceptProg_law`, `attemptsProg_law` |
| `ReleaseProgram` | one coordinate as a bit program (Lemma 5.6) | `releaseProg_law`, `releaseTape_law` |
| `Entropy` | the `entropy.h` stream | `runStream_spec`, `releaseStream_eq` |
| `FixedWidth` | `uint64_t` and `int64_t` arithmetic | `k2Threshold_eq`, `normalizedResolve_eq`, `normalizedIndexToF32_eq` |
| `ChaCha` | ChaCha20 and the PRF assumption | `kat_block`, `unitAddress_injective` |
| **`Mechanism/`** | | |
| `Measurement` | `makeIndices` | `indexSampler_zCDP` |
| `Alignment` | `makeAlignment`, `makeFloatIndices` (Lemmas 3.1-3.2) | `makeFloatIndices_public` |
| `Output` | `makeF32` | `makeF32_public` |
| `Gaussian` | `makeGaussian` | `makeGaussian_public` |

## Building and checking

From this directory:

```sh
lake exe cache get
lake build
lake env lean scripts/Audit.lean      # axioms of every declaration
lake env lean tests/Reference.lean
python3 -I scripts/generate_k2_tables.py ../native/detail/k2_tables.h --check
```

The differential tests run the native host kernels on 67,716 cases and
compare the results with the Lean definitions:

```sh
clang++ -std=c++17 -O2 -fno-fast-math -ffp-contract=off \
  -I ../native/detail tests/native/diff.cpp -o build/diff
./build/diff > build/diff.txt
lake env lean tests/Differential.lean
```

## Trust boundary

- The theorems are about Lean transcriptions of the C++ source. That the
  transcriptions match the source is checked by the differential tests, not
  proved.
- They assume uniform random bits. Using ChaCha20 output instead relies on
  `ChaCha.PRFAssumption`, which is unproved and not yet composed with the
  output.
- The fixed-width transcriptions assume `int64_t >>` is an arithmetic shift
  and that `uint64_t` to `float` conversion rounds to nearest, ties to even.
- Compiled `Float` multiplication is trusted to match FloatLib's IEEE model.
  The `Float` profile derivation in `makeGaussian` is not proved to match the
  native one; soundness rests on the exact checks after it.
- Nothing is proved about the CUDA build.
