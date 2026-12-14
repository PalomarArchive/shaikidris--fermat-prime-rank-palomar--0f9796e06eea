module
public import PrimeOrdinaryZetaLocalCount
public import PrimeOrdinarySeparatedHeight

@[expose] public section

namespace PrimeShifts
open Finset
open scoped Classical

/-- The selector's absolute-height band has logarithmically many distinct
zeta ordinates. -/
theorem exists_ordinary_zero_ordinate_band_log_bound :
    ∃ B D : ℝ, 0 < B ∧ 0 < D ∧ ∀ H : ℝ, 1 ≤ H →
      (((((ordinaryCriticalZeroValues (H + 2)).filter
          (fun z : ℂ => H - 1 < |z.im|)).image
          (fun z : ℂ => |z.im|)).card : ℝ)) ≤
        32 * (B + D * Real.log (H + 3)) := by
  obtain ⟨B,D,hB,hD,hcount⟩ := exists_zeta_zero_local_finset_card_le_log
  refine ⟨B,D,hB,hD,?_⟩
  intro H hH
  let F := (ordinaryCriticalZeroValues (H + 2)).filter (fun z : ℂ => H - 1 < |z.im|)
  let A := F.filter (fun z => |H - z.im| < 1)
  let B₁ := F.filter (fun z => |(H+1) - z.im| < 1)
  let C := F.filter (fun z => |(-H) - z.im| < 1)
  let E := F.filter (fun z => |(-(H+1)) - z.im| < 1)
  have hfacts : ∀ ρ ∈ F, riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧
      H - 1 < |ρ.im| ∧ |ρ.im| < H + 2 := by
    intro ρ hρ
    have hp := Finset.mem_filter.mp hρ
    have hc := mem_ordinaryCriticalZeroValues_iff.mp hp.1
    exact ⟨hc.1,hc.2.1,hc.2.2.1,hp.2,hc.2.2.2⟩
  have hsub : F ⊆ ((A ∪ B₁) ∪ C) ∪ E := by
    intro ρ hρ
    have hp := hfacts ρ hρ
    have hlo := hp.2.2.2.1
    have hhi := hp.2.2.2.2
    simp only [Finset.mem_union]
    by_cases hs : 0 ≤ ρ.im
    · rw [abs_of_nonneg hs] at hlo hhi
      by_cases ht : ρ.im < H + 1
      · left; left; left
        exact Finset.mem_filter.mpr ⟨hρ,abs_lt.mpr ⟨by linarith,by linarith⟩⟩
      · left; left; right
        exact Finset.mem_filter.mpr ⟨hρ,abs_lt.mpr ⟨by linarith,by linarith⟩⟩
    · have hs' : ρ.im ≤ 0 := le_of_not_ge hs
      rw [abs_of_nonpos hs'] at hlo hhi
      by_cases ht : -ρ.im < H + 1
      · left; right
        exact Finset.mem_filter.mpr ⟨hρ,abs_lt.mpr ⟨by linarith,by linarith⟩⟩
      · right
        exact Finset.mem_filter.mpr ⟨hρ,abs_lt.mpr ⟨by linarith,by linarith⟩⟩
  have hlocal : ∀ (t : ℝ) (Q : Finset ℂ), Q ⊆ F → |t| ≤ H+1 →
      (∀ ρ ∈ Q, |t - ρ.im| < 1) →
      (Q.card : ℝ) ≤ 8 * (B + D * Real.log (H + 3)) := by
    intro t Q hQ ht hwindow
    have hQfacts : ∀ ρ ∈ Q, riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |t - ρ.im| < 1 := by
      intro ρ hρ
      have hρ' := hfacts ρ (hQ hρ)
      exact ⟨hρ'.1,hρ'.2.1,hρ'.2.2.1,hwindow ρ hρ⟩
    have hlog : Real.log (|t| + 2) ≤ Real.log (H + 3) := by
      apply Real.log_le_log (by positivity)
      linarith
    have hc := hcount t Q hQfacts
    nlinarith
  have hA := hlocal H A (Finset.filter_subset _ _) (by rw [abs_of_nonneg (by linarith : 0 ≤ H)]; linarith) (by intro ρ hρ; exact (Finset.mem_filter.mp hρ).2)
  have hB := hlocal (H+1) B₁ (Finset.filter_subset _ _) (by rw [abs_of_nonneg (by linarith : 0 ≤ H+1)]) (by intro ρ hρ; exact (Finset.mem_filter.mp hρ).2)
  have hC := hlocal (-H) C (Finset.filter_subset _ _) (by rw [abs_neg, abs_of_nonneg (by linarith : 0 ≤ H)]; linarith) (by intro ρ hρ; exact (Finset.mem_filter.mp hρ).2)
  have hE := hlocal (-(H+1)) E (Finset.filter_subset _ _) (by rw [abs_neg, abs_of_nonneg (by linarith : 0 ≤ H+1)]) (by intro ρ hρ; exact (Finset.mem_filter.mp hρ).2)
  have hcard : F.card ≤ A.card + B₁.card + C.card + E.card := by
    calc
      F.card ≤ (((A ∪ B₁) ∪ C) ∪ E).card := Finset.card_le_card hsub
      _ ≤ ((A ∪ B₁) ∪ C).card + E.card := Finset.card_union_le _ _
      _ ≤ ((A ∪ B₁).card + C.card) + E.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ ≤ (A.card + B₁.card + C.card) + E.card := by gcongr; exact Finset.card_union_le _ _
  have himage : (F.image (fun z : ℂ => |z.im|)).card ≤ F.card := Finset.card_image_le
  have himageR : ((F.image (fun z : ℂ => |z.im|)).card : ℝ) ≤ (F.card : ℝ) := Nat.cast_le.mpr himage
  have hcardR : (F.card : ℝ) ≤ (A.card : ℝ) + B₁.card + C.card + E.card := by exact_mod_cast hcard
  change ((F.image (fun z : ℂ => |z.im|)).card : ℝ) ≤ _
  linarith

#print axioms exists_ordinary_zero_ordinate_band_log_bound
end PrimeShifts
