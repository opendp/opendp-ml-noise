module

public import OpenDPKernels.Spec.Law

@[expose] public section

/-! Integer-only certificate for the fixed K2 tables (K2-LAW.md section 4,
PRIVACY.md 5.3-5.4). Every check is a natural-number computation evaluated
by the kernel (`decide +kernel`); no compiled code is trusted. The analytic
meaning of these checks is proved in `OpenDPKernels.Spec.Bounds`. -/

namespace OpenDPKernels

open OpenDP

/-- Fixed scale of the dyadic enclosures. -/
def rootScale : Nat := 2^200

/-- Integer square root by Newton's method from an upper start. Its result
    is never trusted: `rootsOk` rechecks the square inequalities. -/
def isqrtFrom : Nat → Nat → Nat → Nat
  | 0, _, x => x
  | fuel+1, n, x =>
    let y := (x + n / x) / 2
    if y < x then isqrtFrom fuel n y else x

def isqrt (n : Nat) : Nat := if n = 0 then 0 else isqrtFrom 512 n (2^(n.log2/2+1))

def rootsFrom : Nat → Nat × Nat → List (Nat × Nat)
  | 0, _ => []
  | fuel+1, (l,h) =>
    let l' := isqrt (rootScale*l)
    let h0 := isqrt (rootScale*h)
    let h' := if h0*h0 < rootScale*h then h0+1 else h0
    (l',h') :: rootsFrom fuel (l',h')

/-- Outward enclosures `(l_i,h_i)` of `rootScale 2^(-1/2^i)`, i = 0, ..., 48. -/
def roots : List (Nat × Nat) := (rootScale/2,rootScale/2) :: rootsFrom 48 (rootScale/2,rootScale/2)

def root (i : Nat) : Nat × Nat := roots.getD i (0,0)

/-- The enclosure inequalities `l_i^2 ≤ rootScale l_(i-1)` and `rootScale h_(i-1) ≤ h_i^2`. -/
def rootsOk : Bool :=
  (List.range' 1 48).all fun i =>
    (root i).1 * (root i).1 ≤ rootScale * (root (i-1)).1 &&
    rootScale * (root (i-1)).2 ≤ (root i).2 * (root i).2

/-- Enclosure of `rootScale 2^(-f/2^b)`, multiplying the roots of the set bits of
    `f mod 2^b` from the most significant (i = 1) to the least (i = b),
    flooring lower and ceiling upper products. -/
def fracBounds : Nat → Nat → Nat × Nat
  | 0, _ => (rootScale,rootScale)
  | b+1, f =>
    let acc := fracBounds b (f/2)
    if f % 2 = 1 then
      (acc.1 * (root (b+1)).1 / rootScale, (acc.2 * (root (b+1)).2 + rootScale - 1) / rootScale)
    else acc

/-- Outward enclosure of `rootScale 2^(-num/2^bits)`, shifting by the integer part. -/
def exp2Bounds (num bits : Nat) : Nat × Nat :=
  let lh := fracBounds bits (num % 2^bits)
  let i := num / 2^bits
  (lh.1 / 2^i, (lh.2 + 2^i - 1) / 2^i)

/-- Every nonidentity factor is `floor(2^64 2^(-d/16^t))` or one below. -/
def factorsOk : Bool :=
  (List.range' 1 12).all fun t => (List.range' 1 15).all fun d =>
    let b := exp2Bounds d (4*t)
    chunk t d * 2^136 ≤ b.1 && b.2 < (chunk t d + 2) * 2^136

def rowAccept (k j : Nat) : Nat := (filterTable.getD k []).getD j 0 % 2^16
def rowReject (k j : Nat) : Nat := (filterTable.getD k []).getD j 0 / 2^16 + 1

/-- Direct filter obligations for shell k < 4 and leading byte j:
    `A/2^16 ≤ (1-2^-45) f_k((j+1)/256)` and `R/2^16 ≥ f_k(j/256)`. -/
def rowOk (k j : Nat) : Bool :=
  rowAccept k j * rootScale^2 ≤ 2^16 * (exp2Bounds (2*k*(j+1)*256 + (j+1)^2) 16).1 * (rootScale - rootScale/2^45) &&
  2^16 * (exp2Bounds (2*k*j*256 + j^2) 16).2 ≤ rowReject k j * rootScale &&
  rowAccept k j ≤ rowReject k j && rowReject k j ≤ 2^16

def rowsOk : Bool := (List.range 4).all fun k => (List.range 256).all fun j => rowOk k j

def acceptTotal (k : Nat) : Nat := (List.range 256).foldl (fun s j => s + rowAccept k j) 0

/-- The shape of the extracted tables: a guard on `OpenDPKernels.Spec.Tables`, which is generated. -/
def shapeOk : Bool :=
  pow2Chunk.length == 12 && pow2Chunk.all (·.length == 16) &&
  pow2Chunk.all (·.all (· < 2^64)) &&
  filterTable.length == 4 && filterTable.all (·.length == 256)

theorem shape_ok : shapeOk = true := by decide +kernel
theorem roots_ok : rootsOk = true := by decide +kernel
theorem root_zero : root 0 = (rootScale/2,rootScale/2) := by decide +kernel
theorem factors_ok : factorsOk = true := by decide +kernel
theorem rows_ok : rowsOk = true := by decide +kernel

theorem accept_totals :
    acceptTotal 0 = 13573449 ∧ acceptTotal 1 = 7846954 ∧ acceptTotal 2 = 5145695 := by
  decide +kernel

/-- Numerator of the rational success bound `s ≥ 285096511/2^29`. -/
def successNumerator : Nat := 16 * acceptTotal 0 + 8 * acceptTotal 1 + acceptTotal 2

theorem successNumerator_eq : successNumerator = 285096511 := by decide +kernel

/-- The `s ≥ 531/1000` of PRIVACY.md 5.3 (documentary; the proofs use `success_ge`). -/
theorem success_rational : 531 * 2^29 ≤ 1000 * successNumerator := by decide +kernel

/-- `(1-s)^64 ≤ 10^-21` once `s ≥ successNumerator/2^29`. -/
theorem failure_rational :
    10^21 * (2^29 - successNumerator)^M ≤ (2^29)^M := by decide +kernel

/-- Units of the grouped stream: unit zero plus `4 (2^32-1)` continuations. -/
def entropyUnits : Nat := 4 * (2^32 - 1) + 1

/-- Bits of one complete proposal: `K^2+1` shell, 60 fraction, `n+63 ≤ 2K+64`
    comparison bits (PRIVACY.md 5.6). -/
def proposalBits : Nat := K^2 + 2*K + 125

/-- The fixed resource certificate `M (K^2+2K+125) < 128 (N-3)`. -/
theorem resource_ok : M * proposalBits < 128 * (entropyUnits - 3) := by decide +kernel

end OpenDPKernels
