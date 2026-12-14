module
public import FermatExactCritical
@[expose] public section
namespace FermatRank
open Filter Real
open scoped Topology

/-- The linear coefficient is exactly the coefficient printed in the corollary. -/
theorem movingProfileSlope_paper_coefficient (ℓ : ℕ) :
    movingProfileSlope * (512*(dEll ℓ)^2/(ℓ:ℝ)^3) =
      (256*Real.log 2/(1-(2:ℝ)^(-(1:ℝ)/2))) * ((dEll ℓ)^2/(ℓ:ℝ)^3) := by
  unfold movingProfileSlope
  ring

/-- Manuscript form of the moving-coefficient estimate, conditional on the grid. -/
theorem moving_cohort_probability_paper_form (hGrid : ShortIntervalPrimeGrid) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ ℓ : ℕ in atTop,
      0 < (bitCellCohort ℓ (movingAlpha ℓ)).card ∧
      |(cohortMissCount ℓ (movingAlpha ℓ):ℝ) / ((bitCellCohort ℓ (movingAlpha ℓ)).card:ℝ) -
        (256*Real.log 2/(1-(2:ℝ)^(-(1:ℝ)/2))) * ((dEll ℓ)^2/(ℓ:ℝ)^3)| ≤ C/(ℓ:ℝ)^4 := by
  obtain ⟨C,hC,h⟩ := moving_cohort_probability_law hGrid
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with ℓ h
  simpa only [movingProfileSlope_paper_coefficient] using h

/-- The arbitrary natural-power bound implies the paper's arbitrary real-power
bound at the exact square-root coefficient. -/
theorem exactCritical_cohort_probability_real (hGrid : ShortIntervalPrimeGrid) (A : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ ℓ : ℕ in atTop,
      let α := exactCriticalAlpha ℓ
      0 < (bitCellCohort ℓ α).card ∧
      (cohortMissCount ℓ α : ℝ) / ((bitCellCohort ℓ α).card : ℝ) ≤ C/((ℓ:ℝ)^A) := by
  obtain ⟨n,hn⟩ := exists_nat_gt A
  obtain ⟨C,hC,h⟩ := exactCritical_cohort_probability hGrid n
  refine ⟨C,hC,?_⟩
  filter_upwards [h,eventually_ge_atTop 1] with ℓ h hℓ
  obtain ⟨hc,hp⟩ := h
  refine ⟨hc,?_⟩
  have hℓ1 : (1:ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hpow : (ℓ:ℝ)^A ≤ (ℓ:ℝ)^n := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hℓ1 (le_of_lt hn)
  exact hp.trans (div_le_div_of_nonneg_left hC.le (Real.rpow_pos_of_pos (by linarith) _) hpow)

#print axioms moving_cohort_probability_paper_form
#print axioms exactCritical_cohort_probability_real
end FermatRank
