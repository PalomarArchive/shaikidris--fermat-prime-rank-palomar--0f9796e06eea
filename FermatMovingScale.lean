module
public import FermatMovingCohort
public import FermatPhiExpansion
@[expose] public section
namespace FermatRank
open Filter Real
open scoped Topology

/-- The moving threshold is O(ℓ⁻³), and eventually at most 1/ℓ. -/
theorem moving_threshold_scale (ℓ : ℕ) (hℓ : 64 ≤ ℓ) :
    0 ≤ vEll ℓ (movingAlpha ℓ) ∧
    vEll ℓ (movingAlpha ℓ) ≤ 4096/(ℓ:ℝ)^3 ∧
    vEll ℓ (movingAlpha ℓ) ≤ 1/(ℓ:ℝ) := by
  have hℓpos : (0:ℝ) < ℓ := by exact_mod_cast (show 0 < ℓ by omega)
  have hℓ64 : (64:ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hd := dEll_bounds ℓ
  have hdsq : (dEll ℓ)^2 ≤ 4 := by nlinarith
  have hp2 : (4096:ℝ) ≤ (ℓ:ℝ)^2 := by nlinarith
  have hmain : 512*(dEll ℓ)^2/(ℓ:ℝ)^3 ≤ 2048/(ℓ:ℝ)^3 := by
    apply div_le_div_of_nonneg_right _ (pow_nonneg hℓpos.le _)
    nlinarith
  have herr : (524288:ℝ)/(ℓ:ℝ)^5 ≤ 2048/(ℓ:ℝ)^3 := by
    apply (div_le_div_iff₀ (pow_pos hℓpos 5) (pow_pos hℓpos 3)).2
    have hp := mul_nonneg (sub_nonneg.mpr hp2) (pow_nonneg hℓpos.le 3)
    nlinarith [hp]
  have hbound : vEll ℓ (movingAlpha ℓ) ≤ 4096/(ℓ:ℝ)^3 := by
    have he := moving_vEll_explicit_error ℓ (by omega)
    change |vEll ℓ (movingAlpha ℓ) - 512*(dEll ℓ)^2/(ℓ:ℝ)^3| ≤ _ at he
    have hle := (abs_le.mp he).2
    have hs : (2048:ℝ)/(ℓ:ℝ)^3 + 2048/(ℓ:ℝ)^3 = 4096/(ℓ:ℝ)^3 := by ring
    linarith
  have hsmall : (4096:ℝ)/(ℓ:ℝ)^3 ≤ 1/(ℓ:ℝ) := by
    apply (div_le_div_iff₀ (pow_pos hℓpos 3) hℓpos).2
    nlinarith
  exact ⟨le_max_left 0 _,hbound,hbound.trans hsmall⟩

#print axioms moving_threshold_scale
end FermatRank
