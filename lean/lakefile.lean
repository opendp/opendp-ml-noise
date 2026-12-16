import Lake
open Lake DSL

/-! Lean formalization of the Gaussian sampler in `../native` (see README.md). -/

package opendpKernels where
  version := v!"0.1.0"

require opendp from git "https://github.com/opendp/opendp-lean.git" @ "7931273e62f57467beb6af9334c62ac72e0971c1"

@[default_target]
lean_lib OpenDPKernels where
  leanOptions := #[⟨`warningAsError, true⟩]
