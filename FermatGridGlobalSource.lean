module
public import FermatGridSourceMonotone
@[expose] public section
namespace FermatRank
open Finset Real Filter
open scoped Classical Topology

/-- The fixed-length exceptional integer starts in a general dyadic interval,
with the source's pointwise logarithmic error threshold. -/
noncomputable def globalSourceBadStarts (X : ℝ) (t : ℕ) (A : ℝ) : Finset ℕ :=
  (Finset.Icc ⌈X⌉₊ ⌊2*X⌋₊).filter (fun p =>
    A*(t:ℝ)*Real.exp (-((Real.log p)^((1:ℝ)/4))) <
      |primeWindowCount p t-(t:ℝ)/Real.log p|)

/-- A source-form fixed-length estimate over all sufficiently large dyadic
bases. This is an explicit analytic hypothesis, not a Lean proof of it. -/
def GlobalFixedLengthSourceEstimate (A : ℝ) : Prop :=
  ∀ᶠ X : ℝ in atTop, ∀ t : ℕ,
    X^((2:ℝ)/15+1/15) ≤ (t:ℝ) → (t:ℝ) ≤ X^((99:ℝ)/100) →
      ((globalSourceBadStarts X t A).card:ℝ) ≤
        A*X*Real.exp (-((Real.log X)^((1:ℝ)/4)))

/-- Uniform dyadic thresholds have no more exceptional starts than the
source's pointwise-logarithm threshold. -/
theorem dyadic_bad_starts_subset_global (ℓ t : ℕ) (A : ℝ) (hA : 0 ≤ A)
    (hX : 2 ≤ (2:ℝ)^((ℓ:ℝ)/2)/2) :
    let X : ℝ := (2:ℝ)^((ℓ:ℝ)/2)/2
    sourceGridBadStarts ℓ t (A*(t:ℝ)*Real.exp (-((Real.log X)^((1:ℝ)/4)))) ⊆
      globalSourceBadStarts X t A := by
  intro X p hp
  obtain ⟨hpRange,hbad⟩ := Finset.mem_filter.mp hp
  have hprange : p ∈ Finset.Icc ⌈X⌉₊ ⌊2*X⌋₊ := by
    have heq : 2*X = (2:ℝ)^((ℓ:ℝ)/2) := by dsimp [X]; ring
    simpa only [sourceGridBadStarts,heq] using hpRange
  have hxp : X ≤ (p:ℝ) := (Nat.le_ceil X).trans (by exact_mod_cast (Finset.mem_Icc.mp hprange).1)
  have hXpos : 0 < X := by dsimp [X]; linarith
  have hlog0 : 0 ≤ Real.log X := Real.log_nonneg (by dsimp [X]; linarith)
  have hlog : Real.log X ≤ Real.log p := Real.log_le_log hXpos hxp
  have hpow := Real.rpow_le_rpow hlog0 hlog (show (0:ℝ) ≤ 1/4 by norm_num)
  have hexp : Real.exp (-((Real.log p)^((1:ℝ)/4))) ≤
      Real.exp (-((Real.log X)^((1:ℝ)/4))) := Real.exp_le_exp.mpr (by linarith)
  have hthreshold : A*(t:ℝ)*Real.exp (-((Real.log p)^((1:ℝ)/4))) ≤
      A*(t:ℝ)*Real.exp (-((Real.log X)^((1:ℝ)/4))) := by gcongr
  exact Finset.mem_filter.mpr ⟨hprange,lt_of_le_of_lt hthreshold hbad⟩

/-- The global source-form estimate implies the dyadic hypothesis consumed
by the checked grid and probability chain. -/
theorem dyadic_source_of_global (A : ℝ) (hA : 0 ≤ A)
    (hsource : GlobalFixedLengthSourceEstimate A) : DyadicFixedLengthSourceEstimate A := by
  have hY : Tendsto (fun ℓ : ℕ => (2:ℝ)^((ℓ:ℝ)/2)) atTop atTop := by
    have h : Tendsto (fun x : ℝ => (2:ℝ)^(x/2)) atTop atTop :=
      (tendsto_rpow_atTop_of_base_gt_one (2:ℝ) (by norm_num)).comp
        (tendsto_id.atTop_div_const (by norm_num : (0:ℝ)<2))
    exact h.comp tendsto_natCast_atTop_atTop
  have hX : Tendsto (fun ℓ : ℕ => (2:ℝ)^((ℓ:ℝ)/2)/2) atTop atTop := hY.atTop_div_const (by norm_num)
  filter_upwards [hX.eventually hsource,hX.eventually_ge_atTop 2] with ℓ hs hx
  dsimp only at hs ⊢
  intro t hlo hhi
  have hsub := dyadic_bad_starts_subset_global ℓ t A hA hx
  have hcard : ((sourceGridBadStarts ℓ t (A*(t:ℝ)*Real.exp
      (-((Real.log ((2:ℝ)^((ℓ:ℝ)/2)/2))^((1:ℝ)/4))))).card:ℝ) ≤
      ((globalSourceBadStarts ((2:ℝ)^((ℓ:ℝ)/2)/2) t A).card:ℝ) := by exact_mod_cast Finset.card_le_card hsub
  exact hcard.trans (hs t hlo hhi)

/-- The fixed-length source hypothesis implies the absolute grid condition. -/
theorem absolute_grid_of_global_source
    (hsource : ∃ A : ℝ, 0 < A ∧ GlobalFixedLengthSourceEstimate A) :
    AbsoluteGridExceptionBounds := by
  obtain ⟨A,hA,hs⟩ := hsource
  exact absolute_grid_of_exists_dyadic_source ⟨A,hA,dyadic_source_of_global A hA.le hs⟩

theorem moving_cohort_probability_of_global_source
    (hsource : ∃ A : ℝ, 0 < A ∧ GlobalFixedLengthSourceEstimate A) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ ℓ : ℕ in atTop,
      0 < (bitCellCohort ℓ (movingAlpha ℓ)).card ∧
      |(cohortMissCount ℓ (movingAlpha ℓ):ℝ) / ((bitCellCohort ℓ (movingAlpha ℓ)).card:ℝ) -
        (256*Real.log 2/(1-(2:ℝ)^(-(1:ℝ)/2))) * ((dEll ℓ)^2/(ℓ:ℝ)^3)| ≤ C/(ℓ:ℝ)^4 :=
  moving_cohort_probability_of_absolute_grid (absolute_grid_of_global_source hsource)

theorem exact_critical_probability_of_global_source
    (hsource : ∃ A : ℝ, 0 < A ∧ GlobalFixedLengthSourceEstimate A) (A : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ ℓ : ℕ in atTop,
      let α := exactCriticalAlpha ℓ
      0 < (bitCellCohort ℓ α).card ∧
      (cohortMissCount ℓ α : ℝ) / ((bitCellCohort ℓ α).card : ℝ) ≤ C/((ℓ:ℝ)^A) :=
  exact_critical_probability_of_absolute_grid (absolute_grid_of_global_source hsource) A

#print axioms moving_cohort_probability_of_global_source
#print axioms exact_critical_probability_of_global_source
#print axioms dyadic_bad_starts_subset_global
#print axioms dyadic_source_of_global
#print axioms absolute_grid_of_global_source
end FermatRank
