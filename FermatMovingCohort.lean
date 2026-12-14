module
public import FermatMovingClamped
public import FermatRank.MissLaw
@[expose] public section
namespace FermatRank
open Filter Real
open scoped Topology

/-- The moving parameter belongs to the interval where the uniform bit-cell
law is valid once ℓ≥64. -/
theorem movingAlpha_mem_unit_interval (ℓ : ℕ) (hℓ : 64 ≤ ℓ) :
    0 ≤ movingAlpha ℓ ∧ movingAlpha ℓ ≤ 1 := by
  have hℓpos : (0:ℝ) < ℓ := by exact_mod_cast (show 0 < ℓ by omega)
  have hℓ64 : (64:ℝ) ≤ ℓ := by exact_mod_cast hℓ
  obtain ⟨hd1,hd2⟩ := dEll_bounds ℓ
  unfold movingAlpha
  constructor
  · positivity
  · apply (div_le_one₀ hℓpos).2
    nlinarith

/-- The existing high-precision miss-law approximation applies to the
moving parameter on its own cohort. The log-integral ratio remains explicit. -/
theorem moving_cohort_log_integral_approximation
    (hGrid : ShortIntervalPrimeGrid) (A : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ ℓ : ℕ in atTop,
      let Y : ℝ := (2:ℝ)^((ℓ:ℝ)/2)
      let α : ℝ := movingAlpha ℓ
      let prob : ℝ := (cohortMissCount ℓ α:ℝ) / ((bitCellCohort ℓ α).card:ℝ)
      let liRatio : ℝ :=
        (logIntegral Y - logIntegral (Y * (2:ℝ)^(-vEll ℓ α/2))) /
          (logIntegral Y - logIntegral (Y/Real.sqrt 2))
      0 < (bitCellCohort ℓ α).card ∧
      |prob-liRatio| ≤ C/(ℓ:ℝ)^A ∧
      |vEll ℓ α - 512*(dEll ℓ)^2/(ℓ:ℝ)^3| ≤ 524288/(ℓ:ℝ)^5 := by
  obtain ⟨C,C₁,hC,hC₁,he⟩ := bitCellMissProb_asymptotic_proved hGrid A
  refine ⟨C,hC,?_⟩
  filter_upwards [he,eventually_ge_atTop 64] with ℓ he hℓ
  have ha := movingAlpha_mem_unit_interval ℓ hℓ
  obtain ⟨hcard,happrox,_⟩ := he (movingAlpha ℓ) ha.1 ha.2
  refine ⟨hcard,happrox,?_⟩
  exact moving_vEll_explicit_error ℓ (by omega)

#print axioms movingAlpha_mem_unit_interval
#print axioms moving_cohort_log_integral_approximation
end FermatRank
