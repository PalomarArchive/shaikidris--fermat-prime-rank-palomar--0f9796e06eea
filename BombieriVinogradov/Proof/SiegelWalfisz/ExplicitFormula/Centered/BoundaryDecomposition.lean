module
public import BombieriVinogradov.Proof.SiegelWalfisz.ExplicitFormula.Centered.BottomBoundaryIntegral
public import BombieriVinogradov.Proof.SiegelWalfisz.ExplicitFormula.Centered.BrokenBoundaryIntegral
public import BombieriVinogradov.Proof.SiegelWalfisz.ExplicitFormula.Centered.LeftBoundaryIntegral
public import BombieriVinogradov.Proof.SiegelWalfisz.ExplicitFormula.Centered.TopBoundaryIntegral
public import Mathlib.Data.Complex.Basic
public import Mathlib.Data.Real.Basic
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.Tactic.Ring
@[expose] public section

/-!
# Centered broken-boundary decomposition

This module reassembles the separately owned bottom, left, and top centered
contour segments.
-/
set_option autoImplicit false

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

/-- The centered broken boundary is the sum of its three centered segments. -/
theorem centeredBrokenBoundaryIntegral_eq_segments
    {N : Nat} [NeZero N] (chi : DirichletCharacter Complex N)
    (x : Nat) (U c T : Real) :
    centeredExplicitFormulaBrokenBoundaryIntegral chi x U c T =
      centeredExplicitFormulaBottomBoundaryIntegral chi x U c T +
        centeredExplicitFormulaLeftBoundaryIntegral chi x U T +
          centeredExplicitFormulaTopBoundaryIntegral chi x U c T := by
  unfold centeredExplicitFormulaBrokenBoundaryIntegral
  unfold explicitFormulaBrokenBoundaryIntegral
  unfold centeredExplicitFormulaBottomBoundaryIntegral
  unfold centeredExplicitFormulaLeftBoundaryIntegral
  unfold centeredExplicitFormulaTopBoundaryIntegral
  ring

end BombieriVinogradov.SiegelWalfisz
