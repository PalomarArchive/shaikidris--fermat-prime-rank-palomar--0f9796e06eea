module
public import BombieriVinogradov.Proof.SiegelWalfisz.ExplicitFormula.Integrand
public import Mathlib.Data.Complex.Basic
public import Mathlib.Data.Real.Basic
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import PrimeNumberTheoremAnd.ResidueCalcOnRectangles
@[expose] public section

/-!
# Centered bottom contour integral

This module isolates the bottom horizontal segment of the centered contour.
-/
set_option autoImplicit false

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

/-- Difference of the bottom horizontal integrals at x and at one. -/
def centeredExplicitFormulaBottomBoundaryIntegral
    {N : Nat} [NeZero N] (chi : DirichletCharacter Complex N)
    (x : Nat) (U c T : Real) : Complex :=
  HIntegral' (explicitFormulaIntegrand chi x) c (-U) (-T) -
    HIntegral' (explicitFormulaIntegrand chi 1) c (-U) (-T)

/-- The centered bottom integral vanishes at one. -/
theorem centeredExplicitFormulaBottomBoundaryIntegral_one
    {N : Nat} [NeZero N] (chi : DirichletCharacter Complex N)
    (U c T : Real) :
    centeredExplicitFormulaBottomBoundaryIntegral chi 1 U c T = 0 := by
  simp [centeredExplicitFormulaBottomBoundaryIntegral]

end BombieriVinogradov.SiegelWalfisz
