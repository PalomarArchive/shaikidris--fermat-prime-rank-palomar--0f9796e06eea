module
public import BombieriVinogradov.Helpers.DirichletCharacter.ConductorFacts
public import BombieriVinogradov.Proof.SiegelWalfisz.ZeroFree.CompletedLFunctionOrder
public import BombieriVinogradov.Proof.SiegelWalfisz.ZeroFree.CompletedNormalization
public import BombieriVinogradov.Proof.SiegelWalfisz.ZeroFree.LevelCorrectionOrder
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Meromorphic.Divisor
public import Mathlib.Data.Complex.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import PrimeNumberTheoremAnd.Mathlib.Analysis.Complex.DivisorFiber
@[expose] public section

/-!
# Equality of primitive and ambient completed-zero multiplicities

Completion changes no analytic order in the positive half-plane, and
the finite Euler correction is nonvanishing there. Thus each positive
real-part divisor fiber has exactly the same finite multiplicity.
-/
set_option autoImplicit false

namespace BombieriVinogradov.SiegelWalfisz

theorem completedDivisorMultiplicity_eq_primitive
    {N : Nat} [NeZero N] (chi : DirichletCharacter Complex N)
    [NeZero chi.conductor] (hchi : Ne chi 1) {s : Complex} (hs : 0 < s.re) :
    Int.toNat (MeromorphicOn.divisor (symmetricCompletedLFunction chi)
      (Set.univ : Set Complex) s) =
    Int.toNat (MeromorphicOn.divisor
      (symmetricCompletedLFunction chi.primitiveCharacter)
      (Set.univ : Set Complex) s) := by
  have hPrimitiveNe : Ne chi.primitiveCharacter 1 :=
    BombieriVinogradov.DirichletCharacter.primitiveCharacter_ne_one_of_ne_one
      chi hchi
  have hOrder : analyticOrderNatAt (symmetricCompletedLFunction chi) s =
      analyticOrderNatAt (symmetricCompletedLFunction chi.primitiveCharacter) s :=
    (analyticOrderNatAt_symmetricCompletedLFunction_eq_LFunction hchi hs).trans
      ((analyticOrderNatAt_LFunction_eq_primitive chi hchi hs).trans
        (analyticOrderNatAt_symmetricCompletedLFunction_eq_LFunction
          hPrimitiveNe hs).symm)
  rw [Complex.Hadamard.divisor_univ_eq_analyticOrderNatAt_int
    (differentiable_symmetricCompletedLFunction hchi) s,
    Complex.Hadamard.divisor_univ_eq_analyticOrderNatAt_int
      (differentiable_symmetricCompletedLFunction hPrimitiveNe) s, hOrder]

end BombieriVinogradov.SiegelWalfisz
