module
public import BombieriVinogradov.Assembly.SiegelWalfisz.ExplicitFormula.OptionalExceptionalCenteringBound
public import BombieriVinogradov.Helpers.ComplexAnalysis.FiveTermNorm
public import BombieriVinogradov.Helpers.RealAnalysis.UncenteringError
public import BombieriVinogradov.Proof.SiegelWalfisz.ExplicitFormula.Centered.ExceptionalResidueSum
public import BombieriVinogradov.Proof.SiegelWalfisz.ExplicitFormula.Centered.UncenteringIdentity
public import BombieriVinogradov.Proof.SiegelWalfisz.ExplicitFormula.Centered.ZeroSum
public import BombieriVinogradov.Proof.SiegelWalfisz.ExplicitFormula.Definitions
public import BombieriVinogradov.Proof.SiegelWalfisz.ExplicitFormula.Exceptional.ZeroFreeData
public import BombieriVinogradov.Proof.SiegelWalfisz.ExplicitFormula.PerronError.Definitions
public import BombieriVinogradov.Proof.SiegelWalfisz.ExplicitFormula.Residue.Origin.Definitions
public import BombieriVinogradov.Proof.SiegelWalfisz.ExplicitFormula.SourceScale.Endpoint
public import BombieriVinogradov.Proof.SiegelWalfisz.ExplicitFormula.SourceScale.Origin
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Complex.Basic
public import Mathlib.Data.Real.Basic
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.Tactic.Positivity
@[expose] public section

/-!
# The fixed-parameter primitive uncentering estimate

Five separately proved corrections are absorbed at the published scale.
Uniform choices of the centered and retained-sum constants are made by
the outward assembler, not by this fixed-parameter estimate.
-/
set_option autoImplicit false

namespace BombieriVinogradov.SiegelWalfisz

theorem primitiveExplicitFormula_le_of_centered_and_unit_bounds
    {N x : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hN : 3 <= N) (hchi : Ne chi 1)
    (hPrimitive : DirichletCharacter.IsPrimitive chi) (hx : 2 < x)
    {T c A B : Real} (hT : 2 <= T) (hTx : T <= x)
    (hA : 0 <= A) (hB : 0 <= B)
    (hData : ExplicitFormulaZeroFreeData c chi)
    (exceptional : Option Complex)
    (hChoice : IsExceptionalZeroChoice c chi exceptional)
    (hPrimary : 1 <= (x : Real) / T *
      (Real.log ((N * x : Nat) : Real)) ^ 2)
    (hCenteredBound : norm (characterChebyshevHalfSum x chi +
      (lFunctionOriginMultiplicity chi : Complex) * Complex.log (x : Complex) +
      centeredTruncatedCriticalZeroSum chi x T exceptional -
      centeredExceptionalResidueSum chi x exceptional) <=
        A * ((x : Real) / T * (Real.log ((N * x : Nat) : Real)) ^ 2))
    (hUnitBound : norm (truncatedCriticalZeroSum chi 1 T exceptional) <=
      B * ((x : Real) / T * (Real.log ((N * x : Nat) : Real)) ^ 2)) :
    norm (characterChebyshevSum x chi +
      truncatedCriticalZeroSum chi x T exceptional +
      exceptionalZeroContribution x exceptional) <=
      (A + B + 4) * explicitFormulaRemainderMajorant N x T := by
  rw [uncenteredExplicitFormulaResidual_eq_centered (x := x) chi (by omega) T
    exceptional ((lFunctionOriginMultiplicity chi : Complex) *
      Complex.log (x : Complex))]
  unfold explicitFormulaRemainderMajorant
  exact (BombieriVinogradov.ComplexAnalysis.norm_add_sub_add_add_le_of_le
    hCenteredBound
    (norm_half_mul_twistedMangoldtSequence_le_sourceScale chi hN hx hT hTx)
    (norm_originMultiplicity_mul_log_le_sourceScale hchi hPrimitive hN hx hT hTx)
    hUnitBound
    (norm_optionalExceptionalCenteringCorrection_le hchi hPrimitive hx
      hData exceptional hChoice)).trans
      (BombieriVinogradov.RealAnalysis.uncentering_error_le_uniform_scale
        hA hB hPrimary (by positivity))

end BombieriVinogradov.SiegelWalfisz
