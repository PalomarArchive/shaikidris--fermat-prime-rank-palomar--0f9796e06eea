module
public import BombieriVinogradov.Proof.SiegelWalfisz.ExplicitFormula.PerronError.Definitions
public import Mathlib.Data.Complex.Basic
public import Mathlib.Data.Finset.Interval
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import Mathlib.NumberTheory.DirichletCharacter.Basic
@[expose] public section

/-!
# Unit-point Chebyshev half-sum

This module evaluates the centering value of the half-weighted character
Chebyshev sum.
-/
set_option autoImplicit false

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

/-- The half-weighted character Chebyshev sum vanishes at one. -/
theorem characterChebyshevHalfSum_one
    {N : Nat} (chi : DirichletCharacter Complex N) :
    characterChebyshevHalfSum 1 chi = 0 := by
  simp [characterChebyshevHalfSum, twistedMangoldtSequence]

end BombieriVinogradov.SiegelWalfisz
