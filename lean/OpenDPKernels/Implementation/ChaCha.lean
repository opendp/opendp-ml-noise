module

public import Mathlib.Basic.Real.Basic
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section

/-! ChaCha20 (RFC 8439) and the grouped stream addressing of the native
sampler (`native/detail/chacha20.h`, `entropy.h`).

This is an executable reference with RFC 8439 known answers, and a proof that
the addressing never reuses a keystream unit. It is not part of the privacy
theorem: the theorems are stated for ideal uniform bytes, and replacing them
by ChaCha20 output relies on the explicit assumption that ChaCha20 is a
pseudorandom function (not proved, and not provable here). -/

namespace OpenDPKernels.ChaCha

def rotl (x : UInt32) (n : UInt32) : UInt32 := (x <<< n) ||| (x >>> (32 - n))

/-- RFC 8439 section 2.1. -/
def quarterRound (a b c d : UInt32) : UInt32 × UInt32 × UInt32 × UInt32 :=
  let a := a + b; let d := rotl (d ^^^ a) 16
  let c := c + d; let b := rotl (b ^^^ c) 12
  let a := a + b; let d := rotl (d ^^^ a) 8
  let c := c + d; let b := rotl (b ^^^ c) 7
  (a, b, c, d)

/-- Apply a quarter round to state positions `i j k l`. -/
def quarterRoundAt (s : Array UInt32) (i j k l : Nat) : Array UInt32 :=
  let (a, b, c, d) := quarterRound s[i]! s[j]! s[k]! s[l]!
  ((s.set! i a).set! j b |>.set! k c).set! l d

def doubleRound (s : Array UInt32) : Array UInt32 :=
  let s := quarterRoundAt s 0 4 8 12
  let s := quarterRoundAt s 1 5 9 13
  let s := quarterRoundAt s 2 6 10 14
  let s := quarterRoundAt s 3 7 11 15
  let s := quarterRoundAt s 0 5 10 15
  let s := quarterRoundAt s 1 6 11 12
  let s := quarterRoundAt s 2 7 8 13
  quarterRoundAt s 3 4 9 14

/-- RFC 8439 section 2.3: the 20-round block with feed-forward, as 16 words. -/
def block (key : Array UInt32) (counter : UInt32) (nonce : Array UInt32) : Array UInt32 :=
  let init : Array UInt32 :=
    #[0x61707865, 0x3320646e, 0x79622d32, 0x6b206574] ++ key ++ #[counter] ++ nonce
  let s := (List.range 10).foldl (fun s _ => doubleRound s) init
  (List.range 16).toArray.map fun i => s[i]! + init[i]!

/-- Little-endian serialization of the block words. -/
def serialize (w : Array UInt32) : List UInt8 :=
  w.toList.flatMap fun (x : UInt32) => [x.toUInt8, (x >>> 8).toUInt8, (x >>> 16).toUInt8, (x >>> 24).toUInt8]

/-! ### RFC 8439 known answers (checked by the kernel) -/

/-- Section 2.1.1. -/
theorem kat_quarterRound :
    quarterRound 0x11111111 0x01020304 0x9b8d6f43 0x01234567 =
      (0xea2a92f4, 0xcb1cf8ce, 0x4581472e, 0x5881c4bb) := by decide +kernel

def rfcKey : Array UInt32 :=
  #[0x03020100, 0x07060504, 0x0b0a0908, 0x0f0e0d0c, 0x13121110, 0x17161514, 0x1b1a1918, 0x1f1e1d1c]

/-- Section 2.3.2: key `00..1f`, counter 1, nonce `00:00:00:09:00:00:00:4a:00:00:00:00`. -/
theorem kat_block :
    serialize (block rfcKey 1 #[0x09000000, 0x4a000000, 0]) =
      [0x10, 0xf1, 0xe7, 0xe4, 0xd1, 0x3b, 0x59, 0x15, 0x50, 0x0f, 0xdd, 0x1f, 0xa3, 0x20, 0x71, 0xc4,
       0xc7, 0xd1, 0xf4, 0xc7, 0x33, 0xc0, 0x68, 0x03, 0x04, 0x22, 0xaa, 0x9a, 0xc3, 0xd4, 0x6c, 0x4e,
       0xd2, 0x82, 0x64, 0x46, 0x07, 0x9f, 0xaa, 0x09, 0x14, 0xc2, 0xd7, 0x05, 0xd9, 0x8b, 0x02, 0xa2,
       0xb5, 0x12, 0x9c, 0xd1, 0xde, 0x16, 0x4e, 0xb9, 0xcb, 0xd0, 0x83, 0xe8, 0xa2, 0x50, 0x3c, 0x4e] := by
  decide +kernel

/-- Appendix A.1, test vector 1: zero key, zero nonce, counter 0. -/
theorem kat_block_zero :
    serialize (block #[0, 0, 0, 0, 0, 0, 0, 0] 0 #[0, 0, 0]) =
      [0x76, 0xb8, 0xe0, 0xad, 0xa0, 0xf1, 0x3d, 0x90, 0x40, 0x5d, 0x6a, 0xe5, 0x53, 0x86, 0xbd, 0x28,
       0xbd, 0xd2, 0x19, 0xb8, 0xa0, 0x8d, 0xed, 0x1a, 0xa8, 0x36, 0xef, 0xcc, 0x8b, 0x77, 0x0d, 0xc7,
       0xda, 0x41, 0x59, 0x7c, 0x51, 0x57, 0x48, 0x8d, 0x77, 0x24, 0xe0, 0x3f, 0xb8, 0xd8, 0x4a, 0x37,
       0x6a, 0x43, 0xb8, 0xf4, 0x15, 0x18, 0xa1, 0x1c, 0xc3, 0x87, 0xb6, 0x69, 0xb2, 0xee, 0x65, 0x86] := by
  decide +kernel

/-! ### Grouped addressing and nonreuse -/

/-- `address_nonce`: the 64-bit id in words 0 and 1, the tag in word 2. -/
def addressNonce (id tag : Nat) : Nat × Nat × Nat := (id % 2^32, id / 2^32 % 2^32, tag)

/-- The keystream unit of `chacha_grouped_unit(key, sample, counter)`: nonce,
    block counter and quarter. Unit 0 of samples `4g..4g+3` shares group block
    `g` (tag 0), one quarter each; later units use the sample's own nonce (tag 1). -/
def unitAddress (sample counter : Nat) : (Nat × Nat × Nat) × Nat × Nat :=
  if counter = 0 then (addressNonce (sample / 4) 0, 0, sample % 4)
  else (addressNonce sample 1, (1 + (counter - 1) / 4) % 2^32, (counter - 1) % 4)

/-- `ENTROPY_COUNTER_LIMIT = 4 (2^32 - 1) + 1`: the native stream fails closed
    rather than use a unit at or beyond it. -/
def counterLimit : Nat := 4 * (2^32 - 1) + 1

/-- **Nonreuse.** Under one key, distinct (sample, unit counter) pairs within the
    native limits address distinct 128-bit keystream units; the 32-bit block
    counter never wraps (`blockCounter_lt`). -/
theorem unitAddress_injective (s s' c c' : Nat) (hs : s < 2^64) (hs' : s' < 2^64)
    (hc : c < counterLimit) (hc' : c' < counterLimit)
    (h : unitAddress s c = unitAddress s' c') : s = s' ∧ c = c' := by
  unfold unitAddress addressNonce counterLimit at *
  split_ifs at h with h0 h0' h0' <;> simp only [Prod.mk.injEq] at h <;> omega

/-- The 32-bit block counter of every unit within `counterLimit` is in range. -/
theorem blockCounter_lt (c : Nat) (hc : c < counterLimit) :
    1 + (c - 1) / 4 < 2^32 := by
  unfold counterLimit at hc
  omega

/-- `derive_sampler_schedule`: the sampler key is the first 8 words of the block
    of the leaf key at nonce `(4, 0, 0)`, counter 0. -/
def deriveKey (leaf : Array UInt32) : Array UInt32 := (block leaf 0 #[4, 0, 0]).extract 0 8

/-- The 128-bit unit: words `4q .. 4q+3` of the addressed block. -/
def groupedUnit (key : Array UInt32) (sample counter : Nat) : Array UInt32 :=
  let ((n0, n1, n2), bc, q) := unitAddress sample counter
  (block key (UInt32.ofNat bc) #[UInt32.ofNat n0, UInt32.ofNat n1, UInt32.ofNat n2]).extract (4*q) (4*q+4)

/-! ### The PRF assumption (stated, not proved)

The privacy theorems are about ideal uniform bits. The computational claim for
the deployed sampler needs the following hypothesis, which is *not* proved here
(and is not provable in this setting). It is a definition, never an axiom: a
result may only use it as an explicit premise. It is stated for the sampler key
itself; that `deriveKey` of a uniform leaf key is close to uniform is a further
application of the same assumption to the leaf key. "Efficient" is not
formalized: the class `Adv` of admissible distinguishers is a parameter. -/

abbrev Key := Fin 8 → UInt32
abbrev Unit128 := Fin 4 → UInt32

/-- The 128-bit unit at address `(sample, counter)` under `key`. -/
def unitOf (key : Key) (a : Nat × Nat) : Unit128 :=
  fun i => (groupedUnit (Array.ofFn key) a.1 a.2).getD i 0

/-- Distinguishing advantage, on the units at the addresses `Q`, between a
    uniform key and independent uniform units. -/
noncomputable def advantage (Q : Finset (Nat × Nat)) (D : (Q → Unit128) → Bool) : ℝ :=
  |(Nat.card {k : Key // D (fun a => unitOf k a) = true} : ℝ) / 2^256
    - (Nat.card {f : Q → Unit128 // D f = true} : ℝ) / 2^(128 * Q.card)|

/-- **PRF assumption** (external, unproved): every admissible distinguisher
    querying addresses within the native limits has advantage at most `ε`.
    By `unitAddress_injective`, distinct such addresses are distinct keystream
    units, so the ideal side is the uniform bits of the ideal-randomness theorems. -/
def PRFAssumption (Adv : (Q : Finset (Nat × Nat)) → Set ((Q → Unit128) → Bool)) (ε : ℝ) : Prop :=
  ∀ Q : Finset (Nat × Nat), (∀ a ∈ Q, a.1 < 2^64 ∧ a.2 < counterLimit) →
    ∀ D ∈ Adv Q, advantage Q D ≤ ε

end OpenDPKernels.ChaCha
