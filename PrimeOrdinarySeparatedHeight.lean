module
public import PrimeOrdinaryGoodHeight
public import BombieriVinogradov.Helpers.RealAnalysis.FiniteSetIntervalAvoidance

@[expose] public section

namespace PrimeShifts
open Finset
open BombieriVinogradov.SiegelWalfisz
open scoped Classical

/-- A contour height selected away from the finite set of nearby critical-zero
ordinates. The explicit separation is controlled by the number of ordinates. -/
theorem exists_ordinary_perron_separated_height
    (x : ℕ) (hx : 0 < x) (H : ℝ) (hH : 0 < H) (c : ℝ) (hc : 1 < c) :
    ∃ T : ℝ, H ≤ T ∧ T ≤ H + 1 ∧
      (∀ ρ ∈ (ordinaryCriticalZeroValues (H + 2)).filter (fun z : ℂ => H - 1 < |z.im|),
        1 / (2 * ((((ordinaryCriticalZeroValues (H + 2)).filter
          (fun z : ℂ => H - 1 < |z.im|)).image
          (fun z : ℂ => |z.im|)).card + 2 : ℝ)) ≤ abs (T - abs ρ.im)) ∧
      Disjoint (RectangleBorder (explicitFormulaContourLowerLeft ((1 : ℝ) / 2) T)
        (explicitFormulaContourUpperRight c T))
        {ρ | meromorphicOrderAt
          (fun s : ℂ => logDeriv riemannZeta s * (-((x : ℂ)^s / s))) ρ < 0} := by
  let S : Finset ℝ := ((ordinaryCriticalZeroValues (H + 2)).filter
    (fun z : ℂ => H - 1 < |z.im|)).image (fun ρ : ℂ => |ρ.im|)
  obtain ⟨T,hTH,hTH1,hgap⟩ :=
    BombieriVinogradov.RealAnalysis.exists_unitInterval_away_from_finset S H
  have hT : 0 < T := lt_of_lt_of_le hH hTH
  refine ⟨T,hTH,hTH1,?_,?_⟩
  · intro ρ hρ
    exact hgap ⟨|ρ.im|, Finset.mem_image.mpr ⟨ρ,hρ,rfl⟩⟩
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
    have hnear : ρ ∈ (ordinaryCriticalZeroValues (H + 2)).filter
        (fun z : ℂ => H - 1 < |z.im|) := by
      apply Finset.mem_filter.mpr
      exact ⟨hv, by rw [hheight]; linarith⟩
    have hg := hgap ⟨|ρ.im|, Finset.mem_image.mpr ⟨ρ,hnear,rfl⟩⟩
    change 1 / (2 * ((S.card : ℝ) + 2)) ≤ abs (T - abs ρ.im) at hg
    rw [hheight, sub_self, abs_zero] at hg
    have hden : 0 < 2 * ((S.card : ℝ) + 2) := by positivity
    have hpos : 0 < 1 / (2 * ((S.card : ℝ) + 2)) := one_div_pos.mpr hden
    linarith


/-- The Perron estimate and local zero-ordinate separation hold at one
selected height. The boundary integral is not yet bounded here. -/
theorem ordinary_perron_bound_at_separated_height :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℕ, 2 < x → ∀ H : ℝ, 0 < H →
      ∃ T : ℝ, H ≤ T ∧ T ≤ H + 1 ∧
      (∀ ρ ∈ (ordinaryCriticalZeroValues (H + 2)).filter (fun z : ℂ => H - 1 < |z.im|),
        1 / (2 * ((((ordinaryCriticalZeroValues (H + 2)).filter
          (fun z : ℂ => H - 1 < |z.im|)).image
          (fun z : ℂ => |z.im|)).card + 2 : ℝ)) ≤ abs (T - abs ρ.im)) ∧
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
  obtain ⟨T,hTH,hTH1,hgap,hb⟩ :=
    exists_ordinary_perron_separated_height x (by omega) H hH _ hline
  exact ⟨T,hTH,hTH1,hgap,
    hbound x hx (1/2) T (by norm_num) (by norm_num) (by linarith) hb⟩

#print axioms ordinary_perron_bound_at_separated_height

#print axioms exists_ordinary_perron_separated_height
end PrimeShifts
