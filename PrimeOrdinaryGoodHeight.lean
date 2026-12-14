module
public import PrimeOrdinaryExplicitFormulaBridge
public import Mathlib.Order.Interval.Set.Infinite

@[expose] public section

namespace PrimeShifts
open Finset
open BombieriVinogradov.SiegelWalfisz
open scoped Classical

/-- Every positive height interval contains a contour height whose boundary
avoids all poles of the ordinary Perron integrand. This is not a quantitative
zero-separation bound. -/
theorem exists_ordinary_perron_pole_free_height
    (x : ℕ) (hx : 0 < x) (H : ℝ) (hH : 0 ≤ H) (c : ℝ) (hc : 1 < c) :
    ∃ T : ℝ, H < T ∧ T < H + 1 ∧
      Disjoint (RectangleBorder (explicitFormulaContourLowerLeft ((1 : ℝ) / 2) T)
        (explicitFormulaContourUpperRight c T))
        {ρ | meromorphicOrderAt
          (fun s : ℂ => logDeriv riemannZeta s * (-((x : ℂ)^s / s))) ρ < 0} := by
  let S : Finset ℝ := (ordinaryCriticalZeroValues (H + 2)).image (fun ρ : ℂ => |ρ.im|)
  have hInf : (Set.Ioo H (H + 1)).Infinite := Set.Ioo_infinite (by linarith)
  have hex : ∃ T : ℝ, T ∈ Set.Ioo H (H + 1) ∧ T ∉ S := by
    by_contra h
    push Not at h
    have hsub : Set.Ioo H (H + 1) ⊆ (S : Set ℝ) := by
      intro t ht
      exact h t ht
    exact hInf ((Finset.finite_toSet S).subset hsub)
  obtain ⟨T,⟨hTH,hTH1⟩,hnot⟩ := hex
  have hT : 0 < T := lt_of_le_of_lt hH hTH
  refine ⟨T,hTH,hTH1,?_⟩
  apply Set.disjoint_left.mpr
  intro ρ hb hpole
  let z := explicitFormulaContourLowerLeft ((1 : ℝ) / 2) T
  let w := explicitFormulaContourUpperRight c T
  have hre : z.re ≤ w.re := by
    change -(1 / 2 : ℝ) ≤ c
    linarith
  have him : z.im ≤ w.im := by change -T ≤ T; linarith
  have hrect := rectangleBorder_subset_rectangle z w hb
  have hr := (mem_Rect hre him ρ).mp hrect
  have hrlow : -(1 / 2 : ℝ) ≤ ρ.re := by simpa [z,explicitFormulaContourLowerLeft] using hr.1
  have hrhi : ρ.re ≤ c := by simpa [w,explicitFormulaContourUpperRight] using hr.2.1
  have hiLo : -T ≤ ρ.im := by simpa [z,explicitFormulaContourLowerLeft] using hr.2.2.1
  have hiHi : ρ.im ≤ T := by simpa [w,explicitFormulaContourUpperRight] using hr.2.2.2
  have hzero : (0 : ℂ) ∉ RectangleBorder z w := by
    have hd : Disjoint (RectangleBorder z w) ({0} : Set ℂ) := by
      apply rectangleBorder_disjoint_singleton
      simp [z,w,explicitFormulaContourLowerLeft,explicitFormulaContourUpperRight,
        ne_of_lt hc, ne_of_gt hT, Ne.symm (ne_of_gt hT)]
      all_goals norm_num <;> linarith
    intro h
    exact Set.disjoint_left.mp hd h (by simp)
  have hone : (1 : ℂ) ∉ RectangleBorder z w := by
    have hd : Disjoint (RectangleBorder z w) ({1} : Set ℂ) := by
      apply rectangleBorder_disjoint_singleton
      simp [z,w,explicitFormulaContourLowerLeft,explicitFormulaContourUpperRight,
        ne_of_lt hc, ne_of_gt hT, Ne.symm (ne_of_gt hT)]
      all_goals norm_num <;> linarith
    intro h
    exact Set.disjoint_left.mp hd h (by simp)
  have hρ0 : ρ ≠ 0 := by
    intro h
    exact hzero (h ▸ hb)
  rcases ordinary_perron_pole_classification x hx hρ0 (by linarith) hpole with h1 | ⟨hz,hpos,hlt⟩
  · exact hone (h1 ▸ hb)
  · have hv : ρ ∈ ordinaryCriticalZeroValues (H + 2) :=
      mem_ordinaryCriticalZeroValues_iff.mpr ⟨hz,hpos,hlt,abs_lt.mpr ⟨by linarith,by linarith⟩⟩
    have hheight : |ρ.im| = T := by
      simp only [RectangleBorder,explicitFormulaContourLowerLeft,
        explicitFormulaContourUpperRight, Set.mem_union, Complex.mem_reProdIm,
        Set.mem_singleton_iff] at hb
      rcases hb with (((⟨_,hb⟩ | ⟨hb,_⟩) | ⟨_,hb⟩) | ⟨hb,_⟩)
      · rw [hb, abs_neg, abs_of_pos hT]
      · linarith
      · rw [hb, abs_of_pos hT]
      · linarith
    apply hnot
    exact Finset.mem_image.mpr ⟨ρ,hv,hheight⟩


/-- The ordinary Perron estimate admits a pole-free contour at a height
between H and H+1. The broken-boundary integral remains explicit. -/
theorem ordinary_perron_contour_bound_at_selected_height :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℕ, 2 < x → ∀ H : ℝ, 0 ≤ H →
      ∃ T : ℝ, H < T ∧ T < H + 1 ∧
      ‖(-logDeriv riemannZeta 0 + (x : ℂ) -
        (∑ p ∈ ordinaryCriticalZeroIndices T,
          (x : ℂ)^(Complex.Hadamard.divisorZeroIndex₀_val p) /
            Complex.Hadamard.divisorZeroIndex₀_val p) +
        explicitFormulaBrokenBoundaryIntegral
          (fun s : ℂ => logDeriv riemannZeta s * (-((x : ℂ)^s / s)))
          (1 / 2) (optimizedPerronLine x) T) -
        ((ordinaryMangoldtSum x : ℂ) - (1 / 2 : ℂ) * (ArithmeticFunction.vonMangoldt x : ℂ))‖ ≤
      C * ((x : ℝ) * Real.log (2 * (x : ℝ)) ^ 2 / T) := by
  obtain ⟨C,hC,hbound⟩ := ordinary_mangoldt_perron_contour_bound
  refine ⟨C,hC,?_⟩
  intro x hx H hH
  have hline : 1 < optimizedPerronLine x := by
    have hxR : (1 : ℝ) < x := by exact_mod_cast (show 1 < x by omega)
    have hp : 0 < 1 / Real.log (x : ℝ) := one_div_pos.mpr (Real.log_pos hxR)
    unfold optimizedPerronLine
    linarith
  obtain ⟨T,hTH,hTH1,hb⟩ := exists_ordinary_perron_pole_free_height x (by omega) H hH _ hline
  refine ⟨T,hTH,hTH1,?_⟩
  exact hbound x hx (1/2) T (by norm_num) (by norm_num) (by linarith) hb

#print axioms ordinary_perron_contour_bound_at_selected_height

#print axioms exists_ordinary_perron_pole_free_height
end PrimeShifts
