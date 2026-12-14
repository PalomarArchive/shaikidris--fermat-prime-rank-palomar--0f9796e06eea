module
public import BombieriVinogradov.Proof.SiegelWalfisz.ExplicitFormula.Centered.ExceptionalResidueSum
public import BombieriVinogradov.Proof.SiegelWalfisz.ExplicitFormula.Centered.ZeroSum
public import BombieriVinogradov.Proof.SiegelWalfisz.ExplicitFormula.Definitions
public import BombieriVinogradov.Proof.SiegelWalfisz.ExplicitFormula.PerronError.Definitions
public import BombieriVinogradov.Proof.SiegelWalfisz.ExplicitFormula.PerronError.HalfSumBridge
public import BombieriVinogradov.Proof.SiegelWalfisz.ExplicitFormula.PerronSeries.Definitions
public import Mathlib.Data.Complex.Basic
public import Mathlib.Data.Real.Basic
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.Tactic.Ring
@[expose] public section

/-!
# Exact uncentering of the explicit-formula residual

The half-weight endpoint and the x=1 zero sum are restored algebraically.
The origin term is an explicit arbitrary input, so its analytic formula
and estimate remain separate from this identity.
-/
set_option autoImplicit false

namespace BombieriVinogradov.SiegelWalfisz

theorem uncenteredExplicitFormulaResidual_eq_centered
    {N x : Nat} [NeZero N] (chi : DirichletCharacter Complex N)
    (hx : 0 < x) (T : Real) (exceptional : Option Complex)
    (origin : Complex) :
    characterChebyshevSum x chi +
        truncatedCriticalZeroSum chi x T exceptional +
        exceptionalZeroContribution x exceptional =
      (characterChebyshevHalfSum x chi + origin +
          centeredTruncatedCriticalZeroSum chi x T exceptional -
          centeredExceptionalResidueSum chi x exceptional) +
        (1 / 2 : Complex) * twistedMangoldtSequence chi x - origin +
        truncatedCriticalZeroSum chi 1 T exceptional +
        (centeredExceptionalResidueSum chi x exceptional +
          exceptionalZeroContribution x exceptional) := by
  rw [characterChebyshevHalfSum_eq_characterChebyshevSum_sub chi hx]
  unfold centeredTruncatedCriticalZeroSum
  ring

end BombieriVinogradov.SiegelWalfisz
