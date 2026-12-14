module
public import FermatReferenceGridRange
@[expose] public section
namespace FermatRank
open Finset Real Filter
open scoped Classical Topology

/-- The upper cutoff endpoint in the paper's real-valued Y scale. -/
theorem reference_grid_upper_real (ℓ : ℕ) :
    let Y : ℝ := (2:ℝ)^((ℓ:ℝ)/2)
    let hi := prefixCutoff ℓ ⌈Y⌉₊ - ⌈Y⌉₊
    (hi:ℝ) ≤ 2*((ℓ:ℝ)+8)^2+3*((ℓ:ℝ)+8)*(Real.sqrt Y+2) := by
  let Y : ℝ := (2:ℝ)^((ℓ:ℝ)/2)
  let U : ℕ := ⌈Y⌉₊
  have hY : 0 ≤ Y := by dsimp [Y]; positivity
  have hceil : (U:ℝ) ≤ Y+1 := (Nat.ceil_lt_add_one hY).le
  have hsqrt : Real.sqrt (U:ℝ) ≤ Real.sqrt Y+1 := by
    apply (Real.sqrt_le_iff).2
    refine ⟨by positivity,?_⟩
    have hsq := Real.sq_sqrt hY
    have hnon := Real.sqrt_nonneg Y
    nlinarith
  have hnat : (Nat.sqrt U:ℝ) ≤ Real.sqrt Y+1 := Real.nat_sqrt_le_real_sqrt.trans hsqrt
  have hbound := prefix_length_square_root_upper ℓ U
  have hb : ((prefixCutoff ℓ U-U:ℕ):ℝ) ≤
      2*((ℓ:ℝ)+8)^2+3*((ℓ:ℝ)+8)*((Nat.sqrt U:ℝ)+1) := by
    exact_mod_cast hbound
  have hm := mul_le_mul_of_nonneg_left (show (Nat.sqrt U:ℝ)+1 ≤ Real.sqrt Y+2 by linarith)
    (show 0 ≤ 3*((ℓ:ℝ)+8) by positivity)
  exact hb.trans (by linarith)

/-- A factorized bound at the manuscript's square-root scale. -/
theorem reference_grid_upper_sqrt_scale (ℓ : ℕ) :
    let Y : ℝ := (2:ℝ)^((ℓ:ℝ)/2)
    let hi := prefixCutoff ℓ ⌈Y⌉₊ - ⌈Y⌉₊
    (hi:ℝ) ≤ 11*((ℓ:ℝ)+8)^2*Real.sqrt Y := by
  let Y : ℝ := (2:ℝ)^((ℓ:ℝ)/2)
  let a : ℝ := (ℓ:ℝ)+8
  let r : ℝ := Real.sqrt Y
  have ha : 1 ≤ a := by
    dsimp [a]
    have h : 0 ≤ (ℓ:ℝ) := by positivity
    linarith
  have hY : 1 ≤ Y := by dsimp [Y]; exact Real.one_le_rpow (by norm_num) (by positivity)
  have hr : 1 ≤ r := Real.one_le_sqrt.mpr hY
  have ha2 : a ≤ a^2 := by nlinarith
  have hm1 := mul_le_mul_of_nonneg_right ha2 (show 0 ≤ r by linarith)
  have hm2 := mul_le_mul_of_nonneg_left (show r+2 ≤ 3*r by linarith) (show 0 ≤ a by linarith)
  have hm3 := mul_le_mul_of_nonneg_right (show 0 ≤ a^2 by positivity) (show 0 ≤ r-1 by linarith)
  have hb := reference_grid_upper_real ℓ
  change ((prefixCutoff ℓ ⌈Y⌉₊-⌈Y⌉₊:ℕ):ℝ) ≤ 2*a^2+3*a*(r+2) at hb
  change ((prefixCutoff ℓ ⌈Y⌉₊-⌈Y⌉₊:ℕ):ℝ) ≤ 11*a^2*r
  nlinarith

#print axioms reference_grid_upper_sqrt_scale
#print axioms reference_grid_upper_real
end FermatRank
