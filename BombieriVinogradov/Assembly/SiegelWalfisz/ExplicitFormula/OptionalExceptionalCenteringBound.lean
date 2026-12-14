module
public import BombieriVinogradov.Assembly.SiegelWalfisz.ExplicitFormula.ExceptionalCenteringCorrectionBound
public import BombieriVinogradov.Proof.SiegelWalfisz.ExplicitFormula.Centered.ExceptionalResidueSum
public import BombieriVinogradov.Proof.SiegelWalfisz.ExplicitFormula.Definitions
public import BombieriVinogradov.Proof.SiegelWalfisz.ExplicitFormula.Exceptional.ZeroFacts
public import BombieriVinogradov.Proof.SiegelWalfisz.ExplicitFormula.Exceptional.ZeroFreeData
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Complex.Basic
public import Mathlib.Data.Real.Basic
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.Tactic.Positivity
@[expose] public section

/-!
# Both cases of the exceptional centering correction

A faithful optional exceptional zero contributes either zero or the
previously bounded simple real pair, with one common error majorant.
-/
set_option autoImplicit false

namespace BombieriVinogradov.SiegelWalfisz

theorem norm_optionalExceptionalCenteringCorrection_le
    {N x : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hchi : Ne chi 1) (hPrimitive : DirichletCharacter.IsPrimitive chi)
    (hx : 2 < x) {c : Real} (hData : ExplicitFormulaZeroFreeData c chi)
    (exceptional : Option Complex)
    (hChoice : IsExceptionalZeroChoice c chi exceptional) :
    norm (centeredExceptionalResidueSum chi x exceptional +
        exceptionalZeroContribution x exceptional) <=
      (4 / 3 : Real) + (x : Real) ^ (1 / 4 : Real) * Real.log x := by
  cases exceptional
  case none =>
    simp only [centeredExceptionalResidueSum_none, exceptionalZeroContribution,
      add_zero, norm_zero]
    positivity
  case some beta =>
    have hExceptional : IsExceptionalZero c chi beta := hChoice
    have hFacts := hData.exceptional beta hExceptional
    exact norm_centeredExceptionalResidueSum_add_exceptionalZeroContribution_le
      hchi hPrimitive hFacts.quadratic hx hExceptional
      hFacts.simple hFacts.reflection_ne hFacts.re_lower

end BombieriVinogradov.SiegelWalfisz
