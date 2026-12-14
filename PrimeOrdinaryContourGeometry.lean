module
public import PrimeOrdinaryCandidates
public import BombieriVinogradov.Proof.SiegelWalfisz.ExplicitFormula.Contour.InteriorGeometry
public import PrimeNumberTheoremAnd.Rectangle

@[expose] public section

namespace PrimeShifts
open Finset
open BombieriVinogradov.SiegelWalfisz
open scoped Classical

/-- Every ordinary residue candidate is contained in the closed contour
when the contour contains the critical strip and has positive height. -/
theorem ordinary_candidates_in_contour
    (U c T : ℝ) (hU : 0 ≤ U) (hc : 1 ≤ c) (hT : 0 < T)
    {ρ : ℂ} (hρ : ρ ∈ ordinaryResidueCandidates T) :
    ρ ∈ Complex.Rectangle (explicitFormulaContourLowerLeft U T)
      (explicitFormulaContourUpperRight c T) := by
  have hRe : (explicitFormulaContourLowerLeft U T).re ≤
      (explicitFormulaContourUpperRight c T).re := by
    simpa [explicitFormulaContourLowerLeft, explicitFormulaContourUpperRight] using
      (show -U ≤ c by linarith)
  have hIm : (explicitFormulaContourLowerLeft U T).im ≤
      (explicitFormulaContourUpperRight c T).im := by
    change -T ≤ T
    linarith
  have hstrip : ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1 → |z.im| < T →
      z ∈ Complex.Rectangle (explicitFormulaContourLowerLeft U T)
        (explicitFormulaContourUpperRight c T) := by
    intro z hzlo hzhi hzh
    apply (mem_Rect hRe hIm z).mpr
    have hb := abs_lt.mp hzh
    exact ⟨by simpa [explicitFormulaContourLowerLeft] using (show -U ≤ z.re by linarith),
      by simpa [explicitFormulaContourUpperRight] using (show z.re ≤ c by linarith),
      by simpa [explicitFormulaContourLowerLeft] using hb.1.le,
      by simpa [explicitFormulaContourUpperRight] using hb.2.le⟩
  simp only [ordinaryResidueCandidates, Finset.mem_insert] at hρ
  rcases hρ with h0 | h1 | hz
  · subst ρ
    exact hstrip 0 (by norm_num) (by norm_num) (by simpa using hT)
  · subst ρ
    exact hstrip 1 (by norm_num) (by norm_num) (by simpa using hT)
  · obtain ⟨_,hlo,hhi,hh⟩ := mem_ordinaryCriticalZeroValues_iff.mp hz
    exact hstrip ρ hlo.le hhi.le hh

/-- Every interior pole of the admissible contour is in the finite ordinary
candidate set, provided poles do not meet the boundary. -/
theorem ordinary_pole_in_contour_mem_candidates
    (x : ℕ) (hx : 0 < x) (U c T : ℝ)
    (hU : U < 1) (hT : 0 < T) (hRe : -U ≤ c)
    {ρ : ℂ}
    (hrect : ρ ∈ Complex.Rectangle (explicitFormulaContourLowerLeft U T)
      (explicitFormulaContourUpperRight c T))
    (hborder : ρ ∉ RectangleBorder (explicitFormulaContourLowerLeft U T)
      (explicitFormulaContourUpperRight c T))
    (hpole : meromorphicOrderAt
      (fun s : ℂ => logDeriv riemannZeta s * (-((x : ℂ)^s / s))) ρ < 0) :
    ρ ∈ ordinaryResidueCandidates T := by
  obtain ⟨hlo,hheight⟩ := neg_one_lt_re_and_abs_im_lt_of_mem_explicitFormulaContour
    U c T hU hT hRe hrect hborder
  exact ordinary_perron_pole_mem_candidates x hx T hlo hheight hpole

/-- The ordinary zeta Perron integrand is meromorphic at every point,
including the origin and the zeta pole. -/
theorem ordinary_perron_meromorphic_at (x : ℕ) (hx : 0 < x) (ρ : ℂ) :
    MeromorphicAt (fun s : ℂ => logDeriv riemannZeta s * (-((x : ℂ)^s / s))) ρ := by
  have hzeta : MeromorphicAt riemannZeta ρ := by
    by_cases hρ : ρ = 1
    · subst ρ
      exact riemann_zeta_meromorphic_at_one
    · exact (analyticOn_riemannZeta ρ (by simpa using hρ)).meromorphicAt
  have hlog : MeromorphicAt (logDeriv riemannZeta) ρ := by
    unfold logDeriv
    exact hzeta.deriv.div hzeta
  have hxC : (x : ℂ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hx
  have hpow : AnalyticAt ℂ (fun s : ℂ => (x : ℂ)^s) ρ := by
    simp_rw [Complex.cpow_def_of_ne_zero hxC]
    fun_prop
  have hid : MeromorphicAt (fun s : ℂ => s) ρ := by fun_prop
  have hkernel : MeromorphicAt (fun s : ℂ => -((x : ℂ)^s / s)) ρ := by
    exact (hpow.meromorphicAt.div hid).neg
  exact hlog.mul hkernel

/-- Under pole-free boundary, the rectangle's pole-residue sum is the
explicit candidate sum. This does not assert the boundary condition. -/
theorem ordinary_contour_residue_sum
    (x : ℕ) (hx : 0 < x) (U c T : ℝ)
    (hU0 : 0 ≤ U) (hU1 : U < 1) (hc : 1 ≤ c) (hT : 0 < T)
    (hboundary : Disjoint
      (RectangleBorder (explicitFormulaContourLowerLeft U T)
        (explicitFormulaContourUpperRight c T))
      {ρ | meromorphicOrderAt
        (fun s : ℂ => logDeriv riemannZeta s * (-((x : ℂ)^s / s))) ρ < 0}) :
    sumResiduesIn (fun s : ℂ => logDeriv riemannZeta s * (-((x : ℂ)^s / s)))
      (Complex.Rectangle (explicitFormulaContourLowerLeft U T)
        (explicitFormulaContourUpperRight c T) ∩
      {ρ | meromorphicOrderAt
        (fun s : ℂ => logDeriv riemannZeta s * (-((x : ℂ)^s / s))) ρ < 0}) =
      -logDeriv riemannZeta 0 + (x : ℂ) -
        (∑ p ∈ ordinaryCriticalZeroIndices T,
          (x : ℂ)^(Complex.Hadamard.divisorZeroIndex₀_val p) /
            Complex.Hadamard.divisorZeroIndex₀_val p) := by
  let F : ℂ → ℂ := fun s => logDeriv riemannZeta s * (-((x : ℂ)^s / s))
  let R := Complex.Rectangle (explicitFormulaContourLowerLeft U T)
    (explicitFormulaContourUpperRight c T)
  let P : Set ℂ := {ρ | meromorphicOrderAt F ρ < 0}
  let S : Set ℂ := ordinaryResidueCandidates T
  have hRe : -U ≤ c := by linarith
  have hset : R ∩ P = S ∩ P := by
    ext ρ
    constructor
    · intro hρ
      have hnot : ρ ∉ RectangleBorder (explicitFormulaContourLowerLeft U T)
          (explicitFormulaContourUpperRight c T) := by
        intro hb
        exact Set.disjoint_left.mp hboundary hb hρ.2
      exact ⟨ordinary_pole_in_contour_mem_candidates x hx U c T hU1 hT hRe hρ.1 hnot hρ.2, hρ.2⟩
    · intro hρ
      exact ⟨ordinary_candidates_in_contour U c T hU0 hc hT hρ.1, hρ.2⟩
  have hsum : sumResiduesIn F (R ∩ P) = sumResiduesIn F S :=
    sumResiduesIn_inter_eq_of_set_eq hset (fun ρ _ hn =>
      residue_eq_zero_of_not_pole_of_meromorphicAt
        (ordinary_perron_meromorphic_at x hx ρ) (le_of_not_gt hn))
  have hfinite : S.Finite := Finset.finite_toSet (ordinaryResidueCandidates T)
  have hfinset : hfinite.toFinset = ordinaryResidueCandidates T := by ext ρ; simp [S]
  have hf := Kadiri.kadiri_sumResiduesIn_eq_finset_of_finite (F := F) hfinite
  rw [hfinset] at hf
  change sumResiduesIn F (R ∩ P) = _
  rw [hsum, hf]
  exact ordinary_residue_candidate_sum x hx T

#print axioms ordinary_perron_meromorphic_at
#print axioms ordinary_contour_residue_sum

#print axioms ordinary_candidates_in_contour
#print axioms ordinary_pole_in_contour_mem_candidates
end PrimeShifts
