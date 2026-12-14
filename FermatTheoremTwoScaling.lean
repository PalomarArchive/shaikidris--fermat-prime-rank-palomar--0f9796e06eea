module
public import FermatBitShortGrid
public import FermatBitPhaseCorrection
public import FermatPsiShortCountRH

@[expose] public section

/-! # The actual bit-cell transition from the checked short counts -/

namespace FermatRank

open Filter
open scoped Topology

/-- The actual reference-prime grid follows under Mathlib's ordinary RH. -/
theorem fermatBitShortIntervalPrimeGrid_rh (hRH : RiemannHypothesis) :
    ShortIntervalPrimeGrid :=
  short_interval_grid_of_absolute_bounds
    (absoluteGridExceptionBounds_of_restartShortCount (fermatRestartShortCount_of_RH
      (ν := 1/4) (by norm_num) (by norm_num) hRH))

/-- Both uniform scaling laws (1.14) on the actual cohort chosen at
each coefficient. The requested first error exponent is real. -/
theorem bitCellMissProb_asymptotic_rh (hRH : RiemannHypothesis) (A : ℝ) :
    ∃ C_A C_1 : ℝ, 0 < C_A ∧ 0 < C_1 ∧ ∀ᶠ ℓ : ℕ in atTop,
      ∀ α : ℝ, 0 ≤ α → α ≤ 1 →
        let Y := fermatBitScale ℓ
        let prob : ℝ := (cohortMissCount ℓ α : ℝ) / ((bitCellCohort ℓ α).card : ℝ)
        let liRatio : ℝ :=
          (logIntegral Y - logIntegral (Y * (2 : ℝ) ^ (-vEll ℓ α / 2))) /
          (logIntegral Y - logIntegral (Y / Real.sqrt 2))
        0 < (bitCellCohort ℓ α).card ∧
        |prob - liRatio| ≤ C_A / (ℓ : ℝ) ^ A ∧
        |prob - phiCell α| ≤ C_1 / (ℓ : ℝ) := by
  let n := ⌈A⌉₊
  obtain ⟨C,C',hC,hC',h⟩ := bitCellMissProb_asymptotic_proved (fermatBitShortIntervalPrimeGrid_rh hRH) n
  refine ⟨C,C',hC,hC',?_⟩
  filter_upwards [h,eventually_ge_atTop 1] with ℓ hℓ hℓ₁ α hα hα'
  obtain ⟨hb,hr,hp⟩ := hℓ α hα hα'
  refine ⟨hb,hr.trans ?_,hp⟩
  have h₁ : (1 : ℝ) ≤ (ℓ:ℝ) := by exact_mod_cast hℓ₁
  rw [← Real.rpow_natCast]
  exact div_le_div_of_nonneg_left hC.le (Real.rpow_pos_of_pos (zero_lt_one.trans_le h₁) _)
    (Real.rpow_le_rpow_of_exponent_le h₁ (Nat.le_ceil A))

/-- The moving mod-64 coefficient has the stated cubic miss probability
on the actual cohort chosen at that moving coefficient. -/
theorem moving_bitCell_cohort_probability_rh (hRH : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ ℓ : ℕ in atTop,
      0 < (bitCellCohort ℓ (movingAlpha ℓ)).card ∧
      |(cohortMissCount ℓ (movingAlpha ℓ):ℝ) / ((bitCellCohort ℓ (movingAlpha ℓ)).card:ℝ) -
        (256*Real.log 2/(1-(2:ℝ)^(-(1:ℝ)/2))) * ((dEll ℓ)^2/(ℓ:ℝ)^3)| ≤ C/(ℓ:ℝ)^4 :=
  moving_cohort_probability_paper_form (fermatBitShortIntervalPrimeGrid_rh hRH)

/-- The exact square-root coefficient has arbitrary inverse-power
decay on its own actual product-bit cohort. -/
theorem exactCritical_bitCell_cohort_probability_rh (hRH : RiemannHypothesis) (A : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ ℓ : ℕ in atTop,
      let α := exactCriticalAlpha ℓ
      0 < (bitCellCohort ℓ α).card ∧
      (cohortMissCount ℓ α : ℝ) / ((bitCellCohort ℓ α).card : ℝ) ≤ C/((ℓ:ℝ)^A) :=
  exactCritical_cohort_probability_real (fermatBitShortIntervalPrimeGrid_rh hRH) A

end FermatRank
