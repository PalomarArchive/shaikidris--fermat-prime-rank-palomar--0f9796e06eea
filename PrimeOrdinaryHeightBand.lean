module
public import PrimeOrdinaryXiMultiplicity
public import PrimeOrdinaryExplicitBound

@[expose] public section

namespace PrimeShifts
open Finset Real Complex.Hadamard
open BombieriVinogradov.SiegelWalfisz
open scoped Classical

/-- The inclusive height convention used by the relative-window formula. -/
noncomputable def ordinaryClosedZeroIndices (H : ℝ) : Finset OrdinaryZeroIndex :=
  (ordinaryCriticalZeroIndices (H+1)).filter fun p =>
    |(divisorZeroIndex₀_val p).im| ≤ H

theorem mem_ordinaryClosedZeroIndices {p : OrdinaryZeroIndex} {H : ℝ} :
    p ∈ ordinaryClosedZeroIndices H ↔
      0 < (divisorZeroIndex₀_val p).re ∧ (divisorZeroIndex₀_val p).re < 1 ∧
      |(divisorZeroIndex₀_val p).im| ≤ H := by
  rw [ordinaryClosedZeroIndices, mem_filter, mem_ordinaryCriticalZeroIndices]
  exact ⟨fun h => ⟨h.1.1,h.1.2.1,h.2⟩,fun h => ⟨⟨h.1,h.2.1,by linarith [h.2.2]⟩,h.2.2⟩⟩

private theorem closed_subset {H T : ℝ} (ht : H+1 ≤ T) :
    ordinaryClosedZeroIndices H ⊆ ordinaryCriticalZeroIndices T := by
  intro p hp
  obtain ⟨h1,h2,h3⟩ := mem_ordinaryClosedZeroIndices.mp hp
  exact mem_ordinaryCriticalZeroIndices.mpr ⟨h1,h2,by linarith⟩

/-- The two tails have widths at most two. Unit-radius counts at the
two signed midpoints retain every occurrence of a multiple zero. -/
theorem ordinary_height_band_count :
    ∃ B D : ℝ, 0 < B ∧ 0 < D ∧ ∀ H T : ℝ, 2 ≤ H → T ≤ H+2 →
      ((ordinaryCriticalZeroIndices T \ ordinaryClosedZeroIndices H).card : ℝ) ≤
      16 * (B+D*log (H+3)) := by
  obtain ⟨B,D,hB,hD,hc⟩ := ordinary_local_count
  refine ⟨B,D,hB,hD,?_⟩
  intro H T hH hT
  let F := ordinaryCriticalZeroIndices T \ ordinaryClosedZeroIndices H
  let G (t : ℝ) := F.filter fun p => |t - (divisorZeroIndex₀_val p).im| < 1
  have hg (t : ℝ) (ht : |t| = H+1) :
      ((G t).card:ℝ) ≤ 8 * (B+D*log (H+3)) := by
    have hi := hc T t (G t) (fun _ hp => (mem_sdiff.mp (mem_filter.mp hp).1).1)
      (fun _ hp => (mem_filter.mp hp).2)
    rwa [ht, show H+1+2 = H+3 by ring] at hi
  have hsub : F ⊆ G (H+1) ∪ G (-(H+1)) := by
    intro p hp
    obtain ⟨ht,hh⟩ := mem_sdiff.mp hp
    obtain ⟨ha,hb,hi⟩ := mem_ordinaryCriticalZeroIndices.mp ht
    have hl : H < |(divisorZeroIndex₀_val p).im| :=
      lt_of_not_ge fun h => hh (mem_ordinaryClosedZeroIndices.mpr ⟨ha,hb,h⟩)
    by_cases hz : 0 ≤ (divisorZeroIndex₀_val p).im
    · rw [abs_of_nonneg hz] at hl hi
      exact mem_union_left _ (mem_filter.mpr ⟨hp,abs_lt.mpr (by constructor <;> linarith)⟩)
    · rw [abs_of_neg (lt_of_not_ge hz)] at hl hi
      exact mem_union_right _ (mem_filter.mpr ⟨hp,abs_lt.mpr (by constructor <;> linarith)⟩)
  have hsum : (F.card:ℝ) ≤ ((G (H+1)).card:ℝ) + ((G (-(H+1))).card:ℝ) := by
    exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
  have hu : |H+1| = H+1 := abs_of_pos (by linarith)
  exact hsum.trans ((add_le_add (hg _ hu) (hg (-(H+1)) (by rwa [abs_neg]))).trans
    (le_of_eq (by ring)))

noncomputable def ordinaryZeroTerm (x : ℕ) (p : OrdinaryZeroIndex) :=
  (x:ℂ)^(divisorZeroIndex₀_val p) / divisorZeroIndex₀_val p

theorem ordinary_height_band_bound :
    ∃ A : ℝ, 0 < A ∧ ∀ (x : ℕ), 2 < x → ∀ H T : ℝ,
      2 ≤ H → H ≤ x → H+1 ≤ T → T ≤ H+2 →
      ‖(∑ p ∈ ordinaryCriticalZeroIndices T, ordinaryZeroTerm x p) -
        (∑ p ∈ ordinaryClosedZeroIndices H, ordinaryZeroTerm x p)‖ ≤
        A * ((x:ℝ)/H * log x) := by
  obtain ⟨B,D,hB,hD,hc⟩ := ordinary_height_band_count
  refine ⟨16*(B+2*D),by positivity,?_⟩
  intro x hx H T hH hHx hlo hhi
  have hx' : (3:ℝ) ≤ x := by exact_mod_cast (show 3 ≤ x by omega)
  have h0 : 0 < H := by linarith
  have hl := one_le_log_natCast hx
  let F := ordinaryCriticalZeroIndices T \ ordinaryClosedZeroIndices H
  have hsum := sum_sdiff (closed_subset hlo) (f := ordinaryZeroTerm x)
  rw [← eq_sub_iff_add_eq.mpr hsum]
  refine (norm_sum_le _ _).trans ?_
  have hcard : (F.card:ℝ) ≤ 16 * ((B+2*D)*log x) := by
    refine (hc H T hH hhi).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    have hl' := (ordinary_log_scale hx (t := H+3) (by linarith) (by nlinarith)).2
    linarith only [le_mul_of_one_le_right hB.le hl, mul_le_mul_of_nonneg_left hl' hD.le]
  calc
    _ ≤ ∑ _p ∈ F, (x:ℝ)/H := by
      refine sum_le_sum fun p hp => ?_
      obtain ⟨ht,hh⟩ := mem_sdiff.mp hp
      obtain ⟨ha,hb,hi⟩ := mem_ordinaryCriticalZeroIndices.mp ht
      have hn : H ≤ ‖divisorZeroIndex₀_val p‖ := by
        have hlt : H < |(divisorZeroIndex₀_val p).im| :=
          lt_of_not_ge fun h => hh (mem_ordinaryClosedZeroIndices.mpr ⟨ha,hb,h⟩)
        exact hlt.le.trans (Complex.abs_im_le_norm _)
      rw [ordinaryZeroTerm,norm_div,Complex.norm_natCast_cpow_of_pos (by omega : 0 < x)]
      refine div_le_div₀ (Nat.cast_nonneg _) ?_ h0 hn
      exact (rpow_le_rpow_of_exponent_le (by linarith : (1:ℝ) ≤ x) hb.le).trans (rpow_one _).le
    _ = (F.card:ℝ) * ((x:ℝ)/H) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := (mul_le_mul_of_nonneg_right hcard (by positivity)).trans (le_of_eq (by ring))

/-- The same arbitrary cutoff H can be used at every integer endpoint
at least H+1. Include the zeros exactly at the positive and negative
boundary ordinates, with their full multiplicities. -/
theorem ordinary_explicit_formula_common_height :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : ℕ), 2 < x → ∀ H : ℝ, 2 ≤ H → H+1 ≤ x →
      ‖(Chebyshev.psi x : ℂ) - (x:ℂ) +
        ∑ p ∈ ordinaryClosedZeroIndices H, ordinaryZeroTerm x p‖ ≤
        C * ((x:ℝ)/H * log x ^ 2) := by
  obtain ⟨A,hA,ha⟩ := ordinary_height_band_bound
  obtain ⟨B,hB,hb⟩ := ordinary_mangoldt_explicit_formula
  refine ⟨B+A,by positivity,?_⟩
  intro x hx H hH hHx
  have h0 : 0 < H := by linarith
  have hl := one_le_log_natCast hx
  obtain ⟨T,ht,ht',hf⟩ := hb x hx (H+1) (by linarith) hHx
  have hg := ha x hx H T hH (by linarith) ht (by linarith)
  let E : ℂ := (Chebyshev.psi x : ℂ) - (x:ℂ)
  let Z := ∑ p ∈ ordinaryCriticalZeroIndices T, ordinaryZeroTerm x p
  let Y := ∑ p ∈ ordinaryClosedZeroIndices H, ordinaryZeroTerm x p
  have he : ‖E + Z‖ ≤ B * ((x:ℝ)/H * log x ^ 2) := by
    refine hf.trans ?_
    gcongr
    linarith
  have hd : ‖Z - Y‖ ≤ A * ((x:ℝ)/H * log x ^ 2) := by
    refine hg.trans ?_
    gcongr
    nlinarith
  have h := (norm_sub_le (E + Z) (Z-Y)).trans (add_le_add he hd)
  rw [show E+Z-(Z-Y) = E+Y by ring, ← add_mul] at h
  exact h

end PrimeShifts
