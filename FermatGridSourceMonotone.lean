module
public import FermatGridAbsoluteSource
@[expose] public section
namespace FermatRank
open Finset Real Filter
open scoped Classical Topology

/-- Increasing the single source constant weakens both the error threshold
and exception-count bound, so preserves the source hypothesis. -/
theorem dyadic_source_estimate_mono {A B : ℝ} (hA : 0 ≤ A) (hAB : A ≤ B)
    (hsource : DyadicFixedLengthSourceEstimate A) : DyadicFixedLengthSourceEstimate B := by
  filter_upwards [hsource] with ℓ hs
  dsimp only at hs ⊢
  intro t hlo hhi
  let X : ℝ := (2:ℝ)^((ℓ:ℝ)/2)/2
  let E := Real.exp (-((Real.log X)^((1:ℝ)/4)))
  have hX : 0 ≤ X := by dsimp [X]; positivity
  have hE : 0 ≤ E := (Real.exp_pos _).le
  have hthreshold : A*(t:ℝ)*E ≤ B*(t:ℝ)*E := by gcongr
  have hsubset := source_grid_bad_starts_antitone ℓ t (B*(t:ℝ)*E) (A*(t:ℝ)*E) hthreshold
  have hcard : ((sourceGridBadStarts ℓ t (B*(t:ℝ)*E)).card:ℝ) ≤
      ((sourceGridBadStarts ℓ t (A*(t:ℝ)*E)).card:ℝ) := by exact_mod_cast Finset.card_le_card hsubset
  have hcount : A*X*E ≤ B*X*E := by gcongr
  exact (hcard.trans (hs t hlo hhi)).trans hcount

/-- An existential source constant is enough; no size normalization is
required from the source theorem. -/
theorem absolute_grid_of_exists_dyadic_source
    (hsource : ∃ A : ℝ, 0 < A ∧ DyadicFixedLengthSourceEstimate A) :
    AbsoluteGridExceptionBounds := by
  obtain ⟨A,hA,hs⟩ := hsource
  let B := max A 1
  have hB : 1 ≤ B := le_max_right _ _
  have hm := dyadic_source_estimate_mono hA.le (le_max_left A (1:ℝ)) hs
  exact absolute_grid_of_dyadic_source B hB hm

#print axioms dyadic_source_estimate_mono
#print axioms absolute_grid_of_exists_dyadic_source
end FermatRank
