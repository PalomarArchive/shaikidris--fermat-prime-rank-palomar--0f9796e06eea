module
public import FermatGridNormalization
public import FermatMovingCorollary
@[expose] public section
namespace FermatRank
open Filter Real
open scoped Topology

/-- Concrete absolute grid-exception input used to recover the paper's
relative prime grid. -/
def AbsoluteGridExceptionBounds : Prop :=
  ∀ D : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ ℓ : ℕ in atTop,
    let Y : ℝ := (2:ℝ)^((ℓ:ℝ)/2)
    ((gridBadPrimes D C ℓ).card:ℝ) ≤ C*Y/(ℓ:ℝ)^(D+1)

/-- The moving-coefficient probability formula from the explicit absolute
exception-count input. The short-interval estimate remains a hypothesis. -/
theorem moving_cohort_probability_of_absolute_grid (habs : AbsoluteGridExceptionBounds) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ ℓ : ℕ in atTop,
      0 < (bitCellCohort ℓ (movingAlpha ℓ)).card ∧
      |(cohortMissCount ℓ (movingAlpha ℓ):ℝ) / ((bitCellCohort ℓ (movingAlpha ℓ)).card:ℝ) -
        (256*Real.log 2/(1-(2:ℝ)^(-(1:ℝ)/2))) * ((dEll ℓ)^2/(ℓ:ℝ)^3)| ≤ C/(ℓ:ℝ)^4 :=
  moving_cohort_probability_paper_form (short_interval_grid_of_absolute_bounds habs)

/-- The exact-critical coefficient has arbitrary inverse-polynomial miss
probability from the same explicit absolute exception-count input. -/
theorem exact_critical_probability_of_absolute_grid (habs : AbsoluteGridExceptionBounds) (A : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ ℓ : ℕ in atTop,
      let α := exactCriticalAlpha ℓ
      0 < (bitCellCohort ℓ α).card ∧
      (cohortMissCount ℓ α : ℝ) / ((bitCellCohort ℓ α).card : ℝ) ≤ C/((ℓ:ℝ)^A) :=
  exactCritical_cohort_probability_real (short_interval_grid_of_absolute_bounds habs) A

#print axioms moving_cohort_probability_of_absolute_grid
#print axioms exact_critical_probability_of_absolute_grid
end FermatRank
