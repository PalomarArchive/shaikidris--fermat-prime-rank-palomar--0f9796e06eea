module
public import PrimeOrdinaryContourIdentity
public import PrimeOrdinaryPerron
public import BombieriVinogradov.Proof.SiegelWalfisz.ExplicitFormula.Contour.Rectangle

@[expose] public section

namespace PrimeShifts
open Finset
open BombieriVinogradov.SiegelWalfisz
open scoped Classical

/-- The Perron approximation combined with the residue theorem. The only
remaining contour contribution is the explicit broken boundary integral. -/
theorem ordinary_mangoldt_perron_contour_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℕ, 2 < x → ∀ U T : ℝ,
      0 ≤ U → U < 1 → 0 < T →
      Disjoint (RectangleBorder (explicitFormulaContourLowerLeft U T)
        (explicitFormulaContourUpperRight (optimizedPerronLine x) T))
        {ρ | meromorphicOrderAt
          (fun s : ℂ => logDeriv riemannZeta s * (-((x : ℂ)^s / s))) ρ < 0} →
      ‖(-logDeriv riemannZeta 0 + (x : ℂ) -
        (∑ p ∈ ordinaryCriticalZeroIndices T,
          (x : ℂ)^(Complex.Hadamard.divisorZeroIndex₀_val p) /
            Complex.Hadamard.divisorZeroIndex₀_val p) +
        explicitFormulaBrokenBoundaryIntegral
          (fun s : ℂ => logDeriv riemannZeta s * (-((x : ℂ)^s / s)))
          U (optimizedPerronLine x) T) -
        ((ordinaryMangoldtSum x : ℂ) - (1 / 2 : ℂ) * (ArithmeticFunction.vonMangoldt x : ℂ))‖ ≤
      C * ((x : ℝ) * Real.log (2 * (x : ℝ)) ^ 2 / T) := by
  obtain ⟨C,hC,h⟩ := ordinary_mangoldt_perron_approximation
  refine ⟨C,hC,?_⟩
  intro x hx U T hU0 hU1 hT hb
  have hx0 : 0 < x := by omega
  have hc : 1 ≤ optimizedPerronLine x := by
    have hxR : (1 : ℝ) < x := by exact_mod_cast (show 1 < x by omega)
    have hl : 0 < Real.log (x : ℝ) := Real.log_pos hxR
    unfold optimizedPerronLine
    have hpos : 0 < 1 / Real.log (x : ℝ) := one_div_pos.mpr hl
    linarith
  have hf : explicitFormulaIntegrand (1 : DirichletCharacter ℂ 1) x =
      (fun s : ℂ => logDeriv riemannZeta s * (-((x : ℂ)^s / s))) := by
    funext s
    exact ordinary_perron_integrand x s
  have hi := VIntegral'_eq_rectangle_add_brokenBoundary
    (explicitFormulaIntegrand (1 : DirichletCharacter ℂ 1) x) U (optimizedPerronLine x) T
  change explicitFormulaVerticalIntegral (1 : DirichletCharacter ℂ 1) x (optimizedPerronLine x) T = _ at hi
  rw [hf, ordinary_contour_integral_identity x hx0 U (optimizedPerronLine x) T hU0 hU1 hc hT hb] at hi
  have hbound := h x hx T hT
  rw [hi] at hbound
  exact hbound

#print axioms ordinary_mangoldt_perron_contour_bound
end PrimeShifts
