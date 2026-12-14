module
public import FermatGridCardinality
@[expose] public section
namespace FermatRank
open Finset Real Filter
open scoped Classical Topology

/-- An elementary upper bound for the scan-width parameter. -/
theorem scan_width_le_square (ℓ : ℕ) : scanWidth ℓ+1 ≤ (ℓ+8)^2 := by
  have h := Nat.div_le_self (ℓ^2+63) 64
  have hs : ℓ^2+64 ≤ (ℓ+8)^2 := by
    calc
      ℓ^2+64 ≤ ℓ^2+16*ℓ+64 := by omega
      _ = (ℓ+8)^2 := by ring
  unfold scanWidth
  omega

/-- Every cutoff length is bounded by an explicit expression in the bit
index and the square root of the start. -/
theorem prefix_length_square_root_upper (ℓ p : ℕ) :
    prefixCutoff ℓ p - p ≤ 2*(ℓ+8)^2 + 3*(ℓ+8)*(Nat.sqrt p+1) := by
  let a := ℓ+8
  let b := Nat.sqrt p+1
  let u := scanWidth ℓ+1
  have hu : u ≤ a^2 := scan_width_le_square ℓ
  have hp : p ≤ b^2 := by
    have hh := Nat.sqrt_le_add p
    dsimp [b]
    nlinarith
  have huv : u*p ≤ a^2*b^2 := Nat.mul_le_mul hu hp
  have hval : 8*u*p ≤ 8*(a^2*b^2) := by nlinarith [huv]
  have hplus : 8*(a^2*b^2) < (3*a*b+1)^2 := by
    have hn : 0 ≤ a*b*a*b := Nat.zero_le _
    nlinarith
  have hsq : 8*u*p-1 < (3*a*b+1)^2 := (Nat.sub_le _ _).trans_lt (hval.trans_lt hplus)
  have hs : Nat.sqrt (8*u*p-1) ≤ 3*a*b := by
    have hh := (Nat.sqrt_lt').2 hsq
    omega
  have hlength : prefixCutoff ℓ p - p = 2*u+Nat.sqrt (8*u*p-1) := by
    dsimp [prefixCutoff, u]
    omega
  rw [hlength]
  have h2 := Nat.mul_le_mul_left 2 hu
  change 2*u+Nat.sqrt (8*u*p-1) ≤ 2*a^2+3*a*b
  omega

#print axioms scan_width_le_square
#print axioms prefix_length_square_root_upper
end FermatRank
