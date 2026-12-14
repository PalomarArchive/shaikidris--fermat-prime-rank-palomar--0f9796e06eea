module
public import FermatMovingRatio
@[expose] public section
namespace FermatRank
open Filter Real
open scoped Topology

/-- Moving-coefficient miss probability, conditional on the short-interval prime grid. -/
theorem moving_cohort_probability_law (hGrid : ShortIntervalPrimeGrid) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ ℓ : ℕ in atTop,
      let prob : ℝ := (cohortMissCount ℓ (movingAlpha ℓ):ℝ) /
        ((bitCellCohort ℓ (movingAlpha ℓ)).card:ℝ)
      0 < (bitCellCohort ℓ (movingAlpha ℓ)).card ∧
      |prob - movingProfileSlope * (512*(dEll ℓ)^2/(ℓ:ℝ)^3)| ≤ C/(ℓ:ℝ)^4 := by
  obtain ⟨C,hC,happrox⟩ := moving_cohort_log_integral_approximation hGrid 4
  refine ⟨C+1000000,by linarith,?_⟩
  filter_upwards [happrox,eventually_ge_atTop 64] with ℓ happrox hℓ
  obtain ⟨hcard,hprob,_⟩ := happrox
  refine ⟨hcard,?_⟩
  have hr := moving_liRatio_expansion ℓ hℓ
  have htri := abs_sub_le
    ((cohortMissCount ℓ (movingAlpha ℓ):ℝ) / ((bitCellCohort ℓ (movingAlpha ℓ)).card:ℝ))
    ((logIntegral ((2:ℝ)^((ℓ:ℝ)/2)) - logIntegral (((2:ℝ)^((ℓ:ℝ)/2)) * (2:ℝ)^(-vEll ℓ (movingAlpha ℓ)/2))) /
      (logIntegral ((2:ℝ)^((ℓ:ℝ)/2)) - logIntegral (((2:ℝ)^((ℓ:ℝ)/2))/Real.sqrt 2)))
    (movingProfileSlope * (512*(dEll ℓ)^2/(ℓ:ℝ)^3))
  have heq : C/(ℓ:ℝ)^4 + 1000000/(ℓ:ℝ)^4 = (C+1000000)/(ℓ:ℝ)^4 := by ring
  linarith

#print axioms moving_cohort_probability_law
end FermatRank
