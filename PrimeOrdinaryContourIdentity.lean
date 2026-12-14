module
public import PrimeOrdinaryContourGeometry
public import PrimeOrdinarySimplePoles

@[expose] public section

namespace PrimeShifts
open Finset
open BombieriVinogradov.SiegelWalfisz
open scoped Classical

/-- The rectangle contour integral equals the ordinary Perron residue sum,
provided the rectangle's boundary contains no pole. -/
theorem ordinary_contour_integral_identity
    (x : ℕ) (hx : 0 < x) (U c T : ℝ)
    (hU0 : 0 ≤ U) (hU1 : U < 1) (hc : 1 ≤ c) (hT : 0 < T)
    (hboundary : Disjoint
      (RectangleBorder (explicitFormulaContourLowerLeft U T)
        (explicitFormulaContourUpperRight c T))
      {ρ | meromorphicOrderAt
        (fun s : ℂ => logDeriv riemannZeta s * (-((x : ℂ)^s / s))) ρ < 0}) :
    RectangleIntegral' (fun s : ℂ => logDeriv riemannZeta s * (-((x : ℂ)^s / s)))
      (explicitFormulaContourLowerLeft U T) (explicitFormulaContourUpperRight c T) =
      -logDeriv riemannZeta 0 + (x : ℂ) -
        (∑ p ∈ ordinaryCriticalZeroIndices T,
          (x : ℂ)^(Complex.Hadamard.divisorZeroIndex₀_val p) /
            Complex.Hadamard.divisorZeroIndex₀_val p) := by
  let F : ℂ → ℂ := fun s => logDeriv riemannZeta s * (-((x : ℂ)^s / s))
  let z := explicitFormulaContourLowerLeft U T
  let w := explicitFormulaContourUpperRight c T
  have hRe : z.re ≤ w.re := by
    simpa [z, w, explicitFormulaContourLowerLeft, explicitFormulaContourUpperRight] using
      (show -U ≤ c by linarith)
  have hIm : z.im ≤ w.im := by
    change -T ≤ T
    linarith
  have hm : MeromorphicOn F (Complex.Rectangle z w) := by
    intro ρ _
    exact ordinary_perron_meromorphic_at x hx ρ
  have hfinite : (Complex.Rectangle z w ∩ {ρ | meromorphicOrderAt F ρ < 0}).Finite := by
    apply (Finset.finite_toSet (ordinaryResidueCandidates T)).subset
    intro ρ hρ
    have hn : ρ ∉ RectangleBorder z w := by
      intro hb
      exact Set.disjoint_left.mp hboundary hb hρ.2
    exact ordinary_pole_in_contour_mem_candidates x hx U c T hU1 hT (by linarith)
      hρ.1 hn hρ.2
  have hs : HasSimplePolesOn F (Complex.Rectangle z w) :=
    (ordinary_perron_simple_poles x hx).mono (Set.subset_univ _)
  have hi := RectangleIntegral'_eq_sumResiduesIn hRe hIm hm hboundary hfinite hs
  rw [ordinary_contour_residue_sum x hx U c T hU0 hU1 hc hT hboundary] at hi
  exact hi

#print axioms ordinary_contour_integral_identity
end PrimeShifts
