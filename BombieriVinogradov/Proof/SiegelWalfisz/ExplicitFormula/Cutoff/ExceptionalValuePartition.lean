module
public import BombieriVinogradov.Proof.SiegelWalfisz.ExplicitFormula.Cutoff.ExceptionalValues
public import BombieriVinogradov.Proof.SiegelWalfisz.ExplicitFormula.Cutoff.ValuePartition
public import BombieriVinogradov.Proof.SiegelWalfisz.ExplicitFormula.Definitions
public import BombieriVinogradov.Proof.SiegelWalfisz.ExplicitFormula.Exceptional.ZeroFreeData
public import BombieriVinogradov.Proof.SiegelWalfisz.ExplicitFormula.ExceptionalZeroValues
public import BombieriVinogradov.Proof.SiegelWalfisz.ExplicitFormula.RetainedZeroValues
public import Mathlib.Data.Complex.Basic
public import Mathlib.Data.Finset.Insert
public import Mathlib.Data.Finset.Lattice.Basic
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.NumberTheory.DirichletCharacter.Basic
@[expose] public section

/-!
# The exceptional pair partitions the primitive zero values

The actual selected pair supplies the inclusion hypothesis of the finite
value partition.
-/
set_option autoImplicit false

namespace BombieriVinogradov.SiegelWalfisz

theorem unexcludedCriticalZeroValues_eq_exceptionalPartition
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hchi : Ne chi 1) (hPrimitive : DirichletCharacter.IsPrimitive chi)
    {c : Real} (hData : ExplicitFormulaZeroFreeData c chi)
    {beta : Complex} (hExceptional : IsExceptionalZero c chi beta)
    {T : Real} (hT : 0 < T) :
    retainedCriticalZeroValues chi T none =
      Union.union (retainedCriticalZeroValues chi T (some beta))
        (exceptionalZeroValues (some beta)) := by
  have hPair := exceptionalPair_mem_unexcludedCriticalZeroValues
    hchi hPrimitive hData hExceptional hT
  apply unexcludedCriticalZeroValues_eq_retained_union_exceptional chi T (some beta)
  intro rho hrho
  have hCases : Or (rho = beta) (rho = 1 - beta) := by
    exact Or.elim (Finset.mem_insert.mp hrho)
      Or.inl (fun hs => Or.inr (Finset.mem_singleton.mp hs))
  exact Or.elim hCases
    (fun hEq => by rw [hEq]; exact hPair.1)
    (fun hEq => by
      rw [hEq]
      exact hPair.2)

end BombieriVinogradov.SiegelWalfisz
