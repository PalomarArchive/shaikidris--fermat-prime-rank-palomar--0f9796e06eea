module
public import FermatGridSpacingChoice
@[expose] public section
namespace FermatRank
open Finset Real Filter Asymptotics
open scoped Classical Topology

/-- For fixed precision and positive threshold coefficient, the paper's
chosen integer spacing is eventually positive and its budget condition holds. -/
theorem reference_grid_spacing_growth (D : ℕ) (C : ℝ) (hC : 0 < C) :
    ∀ᶠ ℓ : ℕ in atTop,
      let Y : ℝ := (2:ℝ)^((ℓ:ℝ)/2)
      let T := C*Real.sqrt Y/(Real.log Y)^D
      let J := Real.log (Y/Real.sqrt 2)
      1 < ℓ ∧ 0 < T ∧ 2 ≤ T*J := by
  have hY : Tendsto (fun ℓ : ℕ => (2:ℝ)^((ℓ:ℝ)/2)) atTop atTop := by
    have h1 : Tendsto (fun x : ℝ => (2:ℝ)^(x/2)) atTop atTop :=
      (tendsto_rpow_atTop_of_base_gt_one (2:ℝ) (by norm_num)).comp
        (tendsto_id.atTop_div_const (by norm_num : (0:ℝ) < 2))
    exact h1.comp tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun x : ℝ => (Real.log x)^D / Real.sqrt x) atTop (𝓝 0) := by
    have hh := (isLittleO_log_rpow_rpow_atTop (D:ℝ) (by norm_num : (0:ℝ) < 1/2)).tendsto_div_nhds_zero
    refine hh.congr' ?_
    filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
    rw [Real.rpow_natCast, Real.sqrt_eq_rpow]
  have hsmall := (hlim.comp hY).eventually (Metric.ball_mem_nhds 0 (show 0 < C/2 by positivity))
  have hcast : Tendsto (fun ℓ : ℕ => (ℓ:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  filter_upwards [hsmall,hY.eventually_gt_atTop (1:ℝ),
    hcast.eventually_ge_atTop (1+2/Real.log 2),eventually_ge_atTop (2:ℕ)] with ℓ hs hy hc hℓ
  let Y : ℝ := (2:ℝ)^((ℓ:ℝ)/2)
  have hYpos : 0 < Y := by dsimp [Y]; positivity
  have hlogY : 0 < Real.log Y := Real.log_pos hy
  have hsqrt : 0 < Real.sqrt Y := Real.sqrt_pos.mpr hYpos
  have hpow : 0 < (Real.log Y)^D := pow_pos hlogY _
  have hs' : (Real.log Y)^D / Real.sqrt Y < C/2 := by
    simp only [Metric.mem_ball, Real.dist_eq, sub_zero, Function.comp_apply] at hs
    change |(Real.log Y)^D / Real.sqrt Y| < C/2 at hs
    rw [abs_of_nonneg (div_nonneg hpow.le hsqrt.le)] at hs
    exact hs
  have hT : 2 < C*Real.sqrt Y/(Real.log Y)^D := by
    apply (lt_div_iff₀ hpow).2
    have hh := (div_lt_iff₀ hsqrt).mp hs'
    nlinarith
  have hJ : 1 ≤ Real.log (Y/Real.sqrt 2) := by
    have hs2 : Real.sqrt (2:ℝ) ≠ 0 := ne_of_gt (by positivity)
    rw [Real.log_div (ne_of_gt hYpos) hs2, Real.log_sqrt (by norm_num)]
    dsimp [Y]
    rw [Real.log_rpow (by norm_num)]
    have hc' := (div_le_iff₀ hlog2).mp (show 2/Real.log 2 ≤ (ℓ:ℝ)-1 by linarith)
    nlinarith
  refine ⟨by omega, by positivity, ?_⟩
  have := mul_le_mul_of_nonneg_left hJ (le_of_lt (lt_trans (by norm_num : (0:ℝ) < 2) hT))
  nlinarith

/-- The selected integer spacing eventually meets both positivity and the
interpolation budget for every fixed precision and positive coefficient. -/
theorem reference_grid_chosen_spacing_eventually (D : ℕ) (C : ℝ) (hC : 0 < C) :
    ∀ᶠ ℓ : ℕ in atTop,
      let Y : ℝ := (2:ℝ)^((ℓ:ℝ)/2)
      let T := C*Real.sqrt Y/(Real.log Y)^D
      let J := Real.log (Y/Real.sqrt 2)
      let step : ℕ := ⌊T*J/2⌋₊
      0 < step ∧ T/2+(step:ℝ)/J ≤ T := by
  filter_upwards [reference_grid_spacing_growth D C hC] with ℓ hℓ
  exact choose_reference_grid_spacing _ _ hℓ.2.1 (reference_cohort_left_log_pos ℓ hℓ.1) hℓ.2.2

#print axioms reference_grid_chosen_spacing_eventually
#print axioms reference_grid_spacing_growth
end FermatRank
