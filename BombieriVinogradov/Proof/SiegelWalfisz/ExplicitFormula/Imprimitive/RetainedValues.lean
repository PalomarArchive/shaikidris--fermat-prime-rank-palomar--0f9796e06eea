module
public import BombieriVinogradov.Proof.SiegelWalfisz.ExplicitFormula.Imprimitive.Multiplicity
public import BombieriVinogradov.Proof.SiegelWalfisz.ExplicitFormula.Imprimitive.ValueTransport
public import BombieriVinogradov.Proof.SiegelWalfisz.ExplicitFormula.RetainedZeroValues
public import Mathlib.Data.Complex.Basic
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Real.Basic
public import Mathlib.NumberTheory.DirichletCharacter.Basic
@[expose] public section

/-!
# Equality of the ambient and primitive retained zero-value sets

Positive-half-plane multiplicity equality transports precisely the
strict-strip cutoff and the same optional excluded pair.
-/
set_option autoImplicit false

namespace BombieriVinogradov.SiegelWalfisz

theorem retainedCriticalZeroValues_eq_primitive
    {N : Nat} [NeZero N] (chi : DirichletCharacter Complex N)
    [NeZero chi.conductor] (hchi : Ne chi 1)
    (T : Real) (exceptional : Option Complex) :
    retainedCriticalZeroValues chi T exceptional =
      retainedCriticalZeroValues chi.primitiveCharacter T exceptional := by
  exact retainedCriticalZeroValues_eq_of_completedMultiplicity_eq
    chi chi.primitiveCharacter
    (fun (s : Complex) hs => completedDivisorMultiplicity_eq_primitive chi hchi hs)
    T exceptional

end BombieriVinogradov.SiegelWalfisz
