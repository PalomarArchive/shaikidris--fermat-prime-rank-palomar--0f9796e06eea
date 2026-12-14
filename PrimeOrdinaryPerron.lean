module
public import BombieriVinogradov.Proof.SiegelWalfisz.ExplicitFormula.PerronError.Optimize.Main
public import BombieriVinogradov.Proof.SiegelWalfisz.ExplicitFormula.PerronError.HalfSumBridge
public import BombieriVinogradov.Helpers.DirichletCharacter.PrincipalValues

@[expose] public section

namespace PrimeShifts
open Finset
open BombieriVinogradov.SiegelWalfisz
open scoped Classical

/-- The untwisted inclusive von Mangoldt sum through the integer endpoint. -/
noncomputable def ordinaryMangoldtSum (x : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 x, ArithmeticFunction.vonMangoldt n

/-- At modulus one the character sum is the ordinary Mangoldt sum. -/
theorem character_chebyshev_mod_one (x : ℕ) :
    characterChebyshevSum x (1 : DirichletCharacter ℂ 1) = (ordinaryMangoldtSum x : ℂ) := by
  simp [characterChebyshevSum, BombieriVinogradov.VaughanMeanValue.psiCharacterSum,
    ordinaryMangoldtSum, BombieriVinogradov.DirichletCharacter.principal_natCast_eq_indicator]

/-- The endpoint is correctly given half weight in the untwisted Perron sum. -/
theorem character_half_sum_mod_one (x : ℕ) (hx : 0 < x) :
    characterChebyshevHalfSum x (1 : DirichletCharacter ℂ 1) =
      (ordinaryMangoldtSum x : ℂ) - (1 / 2 : ℂ) * (ArithmeticFunction.vonMangoldt x : ℂ) := by
  rw [characterChebyshevHalfSum_eq_characterChebyshevSum_sub _ hx,
    character_chebyshev_mod_one]
  simp [twistedMangoldtSequence,
    BombieriVinogradov.DirichletCharacter.principal_natCast_eq_indicator]

/-- The modulus-one Perron integrand is literally the zeta integrand. -/
theorem ordinary_perron_integrand (x : ℕ) (s : ℂ) :
    explicitFormulaIntegrand (1 : DirichletCharacter ℂ 1) x s =
      logDeriv riemannZeta s * (-((x : ℂ)^s / s)) := by
  unfold explicitFormulaIntegrand
  rw [DirichletCharacter.LFunction_modOne_eq]

/-- The already formalized optimized Perron approximation applies to the
modulus-one principal character and the actual untwisted half-weighted sum.
The contour shift and the pole at one are not proved by this statement. -/
theorem ordinary_mangoldt_perron_approximation :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℕ, 2 < x → ∀ T : ℝ, 0 < T →
      ‖explicitFormulaVerticalIntegral (1 : DirichletCharacter ℂ 1) x
          (optimizedPerronLine x) T -
        ((ordinaryMangoldtSum x : ℂ) - (1 / 2 : ℂ) * (ArithmeticFunction.vonMangoldt x : ℂ))‖ ≤
      C * ((x : ℝ) * Real.log (2 * (x : ℝ)) ^ 2 / T) := by
  obtain ⟨C,hC,h⟩ := exists_norm_explicitFormulaVerticalIntegral_sub_halfSum_le_optimized
  refine ⟨C,hC,?_⟩
  intro x hx T hT
  have hbound := h 1 (1 : DirichletCharacter ℂ 1) x hx T hT
  rw [character_half_sum_mod_one x (by omega)] at hbound
  exact hbound

#print axioms character_chebyshev_mod_one
#print axioms character_half_sum_mod_one
#print axioms ordinary_perron_integrand
#print axioms ordinary_mangoldt_perron_approximation
end PrimeShifts
