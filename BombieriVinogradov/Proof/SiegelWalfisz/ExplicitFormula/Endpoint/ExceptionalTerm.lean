module
public import BombieriVinogradov.Helpers.ComplexAnalysis.CpowLinearBound
public import BombieriVinogradov.Proof.SiegelWalfisz.ExplicitFormula.Definitions
public import BombieriVinogradov.Proof.SiegelWalfisz.ExplicitFormula.Exceptional.ReciprocalBound
public import BombieriVinogradov.Proof.SiegelWalfisz.ExplicitFormula.Exceptional.ZeroFacts
public import BombieriVinogradov.Proof.SiegelWalfisz.ExplicitFormula.Exceptional.ZeroFreeData
public import Mathlib.Algebra.Order.GroupWithZero.Defs
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Data.Complex.Basic
public import Mathlib.Data.Real.Basic
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.Tactic.NormNum
@[expose] public section

/-!
# The optional exceptional contribution at x=2

Uniform zero-free data place the exceptional zero to the right of three
quarters. Its endpoint contribution is therefore bounded by eight thirds.
-/
set_option autoImplicit false

namespace BombieriVinogradov.SiegelWalfisz

theorem norm_exceptionalZeroContribution_two_le
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N} {c : Real}
    (hData : ExplicitFormulaZeroFreeData c chi) (exceptional : Option Complex)
    (hChoice : IsExceptionalZeroChoice c chi exceptional) :
    norm (exceptionalZeroContribution 2 exceptional) <= (8 / 3 : Real) := by
  cases exceptional
  case none =>
    simp only [exceptionalZeroContribution, norm_zero]
    norm_num
  case some beta =>
    have hExceptional : IsExceptionalZero c chi beta := hChoice
    have hFacts := hData.exceptional beta hExceptional
    have hPower : norm ((2 : Complex) ^ beta / beta) <=
        2 * norm ((1 : Complex) / beta) := by
      simpa using
        BombieriVinogradov.ComplexAnalysis.norm_real_cpow_div_le_mul_norm_one_div
          (y := 2) (by norm_num) hExceptional.2.2.2.1.le
    have hReciprocal : norm ((1 : Complex) / beta) <= (4 / 3 : Real) :=
      norm_one_div_le_four_thirds_of_three_quarters_le_re hFacts.re_lower
    have hFinal : norm ((2 : Complex) ^ beta / beta) <= (8 / 3 : Real) := by
      calc
        norm ((2 : Complex) ^ beta / beta) <=
            2 * norm ((1 : Complex) / beta) := hPower
        _ <= 2 * (4 / 3 : Real) :=
          mul_le_mul_of_nonneg_left hReciprocal (by norm_num)
        _ = (8 / 3 : Real) := by norm_num
    simpa [exceptionalZeroContribution] using hFinal

end BombieriVinogradov.SiegelWalfisz
