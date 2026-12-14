module
public import FermatGridSourceLower
@[expose] public section
namespace FermatRank
open Finset Real Filter
open scoped Classical Topology

/-- Every reference-grid length is eventually at least the two-fifths
power of the dyadic base Y/2, safely above the 2/15 source threshold. -/
theorem reference_grid_lower_two_fifths_power :
    ∀ᶠ ℓ : ℕ in atTop, ∀ step t : ℕ,
      let Y : ℝ := (2:ℝ)^((ℓ:ℝ)/2)
      let L := ⌈Y/Real.sqrt 2⌉₊
      let U := ⌈Y⌉₊
      t ∈ shiftedLengthGrid (prefixCutoff ℓ L-L) (prefixCutoff ℓ U-U) step →
      (Y/2)^((2:ℝ)/5) ≤ (t:ℝ) := by
  have hY : Tendsto (fun ℓ : ℕ => (2:ℝ)^((ℓ:ℝ)/2)) atTop atTop := by
    have h : Tendsto (fun x : ℝ => (2:ℝ)^(x/2)) atTop atTop :=
      (tendsto_rpow_atTop_of_base_gt_one (2:ℝ) (by norm_num)).comp
        (tendsto_id.atTop_div_const (by norm_num : (0:ℝ)<2))
    exact h.comp tendsto_natCast_atTop_atTop
  have hX : Tendsto (fun ℓ : ℕ => (2:ℝ)^((ℓ:ℝ)/2)/2) atTop atTop :=
    hY.atTop_div_const (by norm_num)
  have hpowers : Tendsto (fun ℓ : ℕ => ((2:ℝ)^((ℓ:ℝ)/2)/2)^((1:ℝ)/10)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/10)).comp hX
  filter_upwards [hY.eventually_ge_atTop 32, hpowers.eventually_ge_atTop 2] with ℓ hY32 hpowers2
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
  have hXp : 0 < X := by linarith
  have hxsmall : 1 ≤ X^((2:ℝ)/5) := Real.one_le_rpow (by linarith) (by norm_num)
  have hpowers' : 2 ≤ X^((1:ℝ)/10) := hpowers2
  have heq : Real.sqrt X = X^((2:ℝ)/5) * X^((1:ℝ)/10) := by
    rw [← Real.rpow_add hXp, Real.sqrt_eq_rpow]
    norm_num
  have hs : X^((2:ℝ)/5) ≤ Real.sqrt X - 1 := by
    rw [heq]
    nlinarith [mul_nonneg (by linarith : 0 ≤ X^((2:ℝ)/5)) (by linarith : 0 ≤ X^((1:ℝ)/10) - 2)]
  change X^((2:ℝ)/5) ≤ (t:ℝ)
  linarith

#print axioms reference_grid_lower_two_fifths_power
end FermatRank
