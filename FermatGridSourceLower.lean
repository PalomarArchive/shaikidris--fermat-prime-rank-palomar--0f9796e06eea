module
public import FermatGridPolynomial
@[expose] public section
namespace FermatRank
open Finset Real Filter
open scoped Classical Topology

/-- Every reference-grid length is eventually at least the one-quarter
power of the dyadic base Y/2, safely above the 2/15 source threshold. -/
theorem reference_grid_lower_quarter_power :
    ∀ᶠ ℓ : ℕ in atTop, ∀ step t : ℕ,
      let Y : ℝ := (2:ℝ)^((ℓ:ℝ)/2)
      let L := ⌈Y/Real.sqrt 2⌉₊
      let U := ⌈Y⌉₊
      t ∈ shiftedLengthGrid (prefixCutoff ℓ L-L) (prefixCutoff ℓ U-U) step →
      (Y/2)^((1:ℝ)/4) ≤ (t:ℝ) := by
  have hY : Tendsto (fun ℓ : ℕ => (2:ℝ)^((ℓ:ℝ)/2)) atTop atTop := by
    have h : Tendsto (fun x : ℝ => (2:ℝ)^(x/2)) atTop atTop :=
      (tendsto_rpow_atTop_of_base_gt_one (2:ℝ) (by norm_num)).comp
        (tendsto_id.atTop_div_const (by norm_num : (0:ℝ)<2))
    exact h.comp tendsto_natCast_atTop_atTop
  filter_upwards [hY.eventually_ge_atTop 32] with ℓ hY32
  dsimp only
  intro step t ht
  let Y : ℝ := (2:ℝ)^((ℓ:ℝ)/2)
  let X : ℝ := Y/2
  let L : ℕ := ⌈Y/Real.sqrt 2⌉₊
  have hX : 16 ≤ X := by dsimp [X,Y]; linarith
  have hX0 : 0 ≤ X := by linarith
  have hs2 : Real.sqrt (2:ℝ) ≤ 2 := (Real.sqrt_le_iff).2 ⟨by norm_num, by norm_num⟩
  have hXL : X ≤ (L:ℝ) := by
    have hd : Y/2 ≤ Y/Real.sqrt 2 :=
      div_le_div_of_nonneg_left (by dsimp [Y]; linarith) (by positivity) hs2
    exact hd.trans (Nat.le_ceil _)
  have hr : 4 ≤ Real.sqrt X := (Real.le_sqrt (by norm_num) hX0).2 (by nlinarith)
  have hrt : Real.sqrt X ≤ Real.sqrt (L:ℝ) := Real.sqrt_le_sqrt hXL
  have hn : Real.sqrt (L:ℝ) < (Nat.sqrt L:ℝ)+1 := Real.real_sqrt_lt_nat_sqrt_succ
  have hlow := (reference_grid_length_range ℓ step t ht).1
  have hcast : (Nat.sqrt L:ℝ) ≤ t := by exact_mod_cast hlow
  have hs : Real.sqrt (Real.sqrt X) ≤ Real.sqrt X-1 := by
    apply (Real.sqrt_le_iff).2
    refine ⟨by linarith,?_⟩
    nlinarith
  have heq : (Y/2)^((1:ℝ)/4) = Real.sqrt (Real.sqrt X) := by
    dsimp [X]
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (by linarith : (0:ℝ) ≤ Y/2)]
    norm_num
  rw [heq]
  linarith

#print axioms reference_grid_lower_quarter_power
end FermatRank
