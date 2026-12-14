module
public import FermatContinuousToGrid
public import FermatSquareScaleRoot
@[expose] public section
namespace FermatRank
open Finset Real Filter MeasureTheory intervalIntegral
open scoped Classical Topology Interval BigOperators

/-- Continuous mean-square input at the restricted square-scale lengths.
This is an analytic assumption, not a theorem proved here. -/
def DyadicContinuousMeanSourceEstimate (A : ℝ) : Prop :=
  ∀ᶠ ℓ : ℕ in atTop,
    let X : ℝ := (2:ℝ)^((ℓ:ℝ)/2)/2
    let E := Real.exp (-((Real.log X)^((1:ℝ)/4)))
    ∀ t : ℕ, X^((2:ℝ)/5) ≤ (t:ℝ) → (t:ℝ) ≤ X^((3:ℝ)/4) →
      (∫ x in (⌈X⌉₊:ℝ)..((⌊2*X⌋₊+1:ℕ):ℝ),
        |continuousPrimeWindow x t - (t:ℝ)/Real.log x|^2) ≤
        (1/4:ℝ)*X*E*(A*(t:ℝ)*E)^2

/-- The continuous mean-square input supplies the existing discrete source
interface, including grid rounding and the full discretization cost. -/
theorem square_source_of_continuous_mean (A : ℝ) (hA : 1 ≤ A)
    (hmean : DyadicContinuousMeanSourceEstimate A) : DyadicSquareScaleSourceEstimate A := by
  have hY : Tendsto (fun ℓ : ℕ => (2:ℝ)^((ℓ:ℝ)/2)) atTop atTop := by
    have h : Tendsto (fun x : ℝ => (2:ℝ)^(x/2)) atTop atTop :=
      (tendsto_rpow_atTop_of_base_gt_one (2:ℝ) (by norm_num)).comp
        (tendsto_id.atTop_div_const (by norm_num : (0:ℝ)<2))
    exact h.comp tendsto_natCast_atTop_atTop
  have hX : Tendsto (fun ℓ : ℕ => (2:ℝ)^((ℓ:ℝ)/2)/2) atTop atTop :=
    hY.atTop_div_const (by norm_num)
  filter_upwards [hmean,hX.eventually_ge_atTop (Real.exp 256)] with ℓ hm hx
  dsimp only at hm ⊢
  intro t hlo hhi
  have hy : (0:ℝ) ≤ (2:ℝ)^((ℓ:ℝ)/2) := by positivity
  have hxpos : 0 < (2:ℝ)^((ℓ:ℝ)/2)/2 := lt_of_lt_of_le (Real.exp_pos _) hx
  have htpos : 0 < t := by
    have hh : (0:ℝ) < t := lt_of_lt_of_le (Real.rpow_pos_of_pos hxpos _) hlo
    exact_mod_cast hh
  have hNM : ⌈((2:ℝ)^((ℓ:ℝ)/2))/2⌉₊ ≤ ⌊(2:ℝ)^((ℓ:ℝ)/2)⌋₊+1 := by
    have hhalf : (2:ℝ)^((ℓ:ℝ)/2)/2 ≤ (2:ℝ)^((ℓ:ℝ)/2) := by linarith
    exact (Nat.ceil_mono hhalf).trans (Nat.ceil_le_floor_add_one _)
  have hb := grid_bad_count_of_continuous_mean ℓ t A hA htpos hNM hx (hm t hlo hhi)
  have hxe : 0 ≤ ((2:ℝ)^((ℓ:ℝ)/2)/2)*Real.exp
      (-((Real.log ((2:ℝ)^((ℓ:ℝ)/2)/2))^((1:ℝ)/4))) := by positivity
  have htarget : ((2:ℝ)^((ℓ:ℝ)/2)/2)*Real.exp
      (-((Real.log ((2:ℝ)^((ℓ:ℝ)/2)/2))^((1:ℝ)/4))) ≤
      A*((2:ℝ)^((ℓ:ℝ)/2)/2)*Real.exp
      (-((Real.log ((2:ℝ)^((ℓ:ℝ)/2)/2))^((1:ℝ)/4))) := by nlinarith
  exact hb.trans htarget

theorem moving_cohort_probability_of_continuous_mean (A : ℝ) (hA : 1 ≤ A)
    (hmean : DyadicContinuousMeanSourceEstimate A) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ ℓ : ℕ in atTop,
      0 < (bitCellCohort ℓ (movingAlpha ℓ)).card ∧
      |(cohortMissCount ℓ (movingAlpha ℓ):ℝ) / ((bitCellCohort ℓ (movingAlpha ℓ)).card:ℝ) -
        (256*Real.log 2/(1-(2:ℝ)^(-(1:ℝ)/2))) * ((dEll ℓ)^2/(ℓ:ℝ)^3)| ≤ C/(ℓ:ℝ)^4 :=
  moving_cohort_probability_of_square_source A hA (square_source_of_continuous_mean A hA hmean)

theorem exact_critical_probability_of_continuous_mean (A : ℝ) (hA : 1 ≤ A)
    (hmean : DyadicContinuousMeanSourceEstimate A) (order : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ ℓ : ℕ in atTop,
      let α := exactCriticalAlpha ℓ
      0 < (bitCellCohort ℓ α).card ∧
      (cohortMissCount ℓ α : ℝ) / ((bitCellCohort ℓ α).card : ℝ) ≤ C/((ℓ:ℝ)^order) :=
  exact_critical_probability_of_square_source A hA (square_source_of_continuous_mean A hA hmean) order

#print axioms square_source_of_continuous_mean
#print axioms moving_cohort_probability_of_continuous_mean
#print axioms exact_critical_probability_of_continuous_mean
end FermatRank
