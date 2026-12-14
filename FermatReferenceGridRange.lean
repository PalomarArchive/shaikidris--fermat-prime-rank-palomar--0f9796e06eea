module
public import FermatGridEndpointBounds
@[expose] public section
namespace FermatRank
open Finset Real Filter
open scoped Classical Topology

/-- Cutoff lengths at positive starts are at least the integer square root. -/
theorem prefix_length_square_root_lower (ℓ p : ℕ) (hp : 1 ≤ p) :
    Nat.sqrt p ≤ prefixCutoff ℓ p-p := by
  let u := scanWidth ℓ+1
  have hu : 1 ≤ u := by dsimp [u]; omega
  have hmul : p ≤ u*p := by nlinarith
  have hlarge : p+1 ≤ 8*u*p := by nlinarith
  have hle : p ≤ 8*u*p-1 := by omega
  have hs := Nat.sqrt_le_sqrt hle
  have heq : prefixCutoff ℓ p-p = 2*u+Nat.sqrt (8*u*p-1) := by
    dsimp [prefixCutoff,u]
    omega
  rw [heq]
  omega

/-- The reference grid endpoints are ordered, and every grid length lies
between explicit integer square-root bounds. -/
theorem reference_grid_length_range (ℓ step t : ℕ)
    (ht : t ∈ shiftedLengthGrid
      (prefixCutoff ℓ ⌈((2:ℝ)^((ℓ:ℝ)/2))/Real.sqrt 2⌉₊ - ⌈((2:ℝ)^((ℓ:ℝ)/2))/Real.sqrt 2⌉₊)
      (prefixCutoff ℓ ⌈((2:ℝ)^((ℓ:ℝ)/2))⌉₊ - ⌈((2:ℝ)^((ℓ:ℝ)/2))⌉₊) step) :
    Nat.sqrt ⌈((2:ℝ)^((ℓ:ℝ)/2))/Real.sqrt 2⌉₊ ≤ t ∧
    t ≤ 2*(ℓ+8)^2+3*(ℓ+8)*(Nat.sqrt ⌈((2:ℝ)^((ℓ:ℝ)/2))⌉₊+1)+step := by
  let Y : ℝ := (2:ℝ)^((ℓ:ℝ)/2)
  let L : ℕ := ⌈Y/Real.sqrt 2⌉₊
  let U : ℕ := ⌈Y⌉₊
  let lo := prefixCutoff ℓ L-L
  let hi := prefixCutoff ℓ U-U
  have hY : 0 < Y := by dsimp [Y]; positivity
  have hsqrt : (1:ℝ) ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
  have hLU : L ≤ U := by
    dsimp [L,U]
    apply Nat.ceil_mono
    exact div_le_self hY.le hsqrt
  have hLoHi : lo ≤ hi := prefix_length_monotone ℓ hLU
  have hL : 1 ≤ L := by
    have hpos : 0 < Y/Real.sqrt 2 := by positivity
    exact Nat.ceil_pos.mpr hpos
  have ht' : t ∈ shiftedLengthGrid lo hi step := ht
  have hlow := shifted_grid_lower lo hi step t ht'
  have hupp := shifted_grid_upper lo hi step t hLoHi ht'
  have hpLow : Nat.sqrt L ≤ lo := prefix_length_square_root_lower ℓ L hL
  have hpUp : hi ≤ 2*(ℓ+8)^2+3*(ℓ+8)*(Nat.sqrt U+1) := prefix_length_square_root_upper ℓ U
  have hh : t ≤ 2*(ℓ+8)^2+3*(ℓ+8)*(Nat.sqrt U+1)+step := by omega
  constructor
  · simpa [L,Y] using hpLow.trans hlow
  · simpa [U,Y] using hh

#print axioms prefix_length_square_root_lower
#print axioms reference_grid_length_range
end FermatRank
