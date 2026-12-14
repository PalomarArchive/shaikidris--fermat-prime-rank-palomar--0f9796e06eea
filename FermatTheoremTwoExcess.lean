module
public import FermatBitExcessTail
public import FermatTheoremTwoScaling
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

/-! # Expected post-window work on the actual bit cohort -/

namespace FermatRank

open Filter Finset
open scoped Topology

/-- The integral and closed-form constants in (1.15) agree exactly. -/
theorem intervalIntegral_phiCell_eq_closed (α : ℝ) :
    (∫ x in (0:ℝ)..α, phiCell x) =
      (α-2*(1-(2:ℝ)^(-α/2))/Real.log 2)/(1-(2:ℝ)^(-(1:ℝ)/2)) := by
  let b := -(Real.log 2/2)
  have hL := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  have hb : b ≠ 0 := ne_of_lt (neg_lt_zero.mpr (div_pos hL (by norm_num)))
  have hEq (x : ℝ) : (2:ℝ)^(-x/2) = Real.exp (b*x) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
    congr 1
    dsimp [b]
    ring
  unfold phiCell
  rw [intervalIntegral.integral_div]
  simp_rw [hEq]
  have hInt : IntervalIntegrable (fun x => Real.exp (b*x)) MeasureTheory.volume 0 α :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _) hInt,
    intervalIntegral.integral_comp_mul_left Real.exp hb, integral_exp,
    intervalIntegral.integral_const]
  simp only [mul_zero,Real.exp_zero,sub_zero,smul_eq_mul,mul_one]
  congr 1
  dsimp [b]
  field_simp [hL.ne']
  ring

/-- The literal mean excess in (1.15), with the exceptional tail derived
from the uniform short counts and the RH span bound. -/
theorem bitCellPostWindowExcess_asymptotic_rh (hRH : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ ℓ : ℕ in atTop, ∀ α : ℝ, 0 ≤ α → α ≤ 1 →
      let meanU : ℝ :=
        (∑ i ∈ bitCellCohort ℓ α,
          (postWindowExcess ℓ (nthPrime i) (nthPrime (i+rankRule ℓ α (nthPrime i))) : ℝ)) /
        ((bitCellCohort ℓ α).card : ℝ)
      let mainTerm : ℝ := ((ℓ : ℝ)/64) *
        ((α-2*(1-(2:ℝ)^(-α/2))/Real.log 2)/(1-(2:ℝ)^(-(1:ℝ)/2)))
      0 < (bitCellCohort ℓ α).card ∧ |meanU-mainTerm| ≤ C :=
  bitCellPostWindowExcess_asymptotic_proved (fermatBitShortIntervalPrimeGrid_rh hRH)
    (exceptionalExcessTail_of_restartShortCount_rh
      (fermatRestartShortCount_of_RH (ν := 1/4) (by norm_num) (by norm_num) hRH) hRH)

end FermatRank
