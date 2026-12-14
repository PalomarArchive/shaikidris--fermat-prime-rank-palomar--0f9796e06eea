module
public import BombieriVinogradov.Assembly.SiegelWalfisz.ExplicitFormula.SelectedHeightContourData
public import BombieriVinogradov.Proof.SiegelWalfisz.ExplicitFormula.PerronError.Definitions
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Data.Complex.Basic
public import Mathlib.NumberTheory.DirichletCharacter.Basic
@[expose] public section

/-!
# Selected-height residual data
-/

set_option autoImplicit false

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

structure SelectedHeightResidualData
    {N : Nat} [NeZero N] (chi : DirichletCharacter Complex N)
    (x : Nat) (T CHeight CResidual : Real)
    (exceptional : Option Complex) where
  contour : SelectedHeightContourData chi x T CHeight exceptional
  residual_bound :
    norm
        (characterChebyshevHalfSum x chi +
          (lFunctionOriginMultiplicity chi : Complex) *
            Complex.log (x : Complex) +
          centeredTruncatedCriticalZeroSum chi x contour.height exceptional -
          centeredExceptionalResidueSum chi x exceptional) <=
      CResidual *
        ((x : Real) / T *
          (Real.log ((N * x : Nat) : Real)) ^ 2)

end BombieriVinogradov.SiegelWalfisz
