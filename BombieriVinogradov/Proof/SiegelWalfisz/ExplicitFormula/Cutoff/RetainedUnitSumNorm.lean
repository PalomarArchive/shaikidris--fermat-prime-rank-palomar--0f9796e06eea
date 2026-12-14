module
public import BombieriVinogradov.Proof.SiegelWalfisz.ExplicitFormula.Cutoff.ASCIIExpansion
public import BombieriVinogradov.Proof.SiegelWalfisz.ExplicitFormula.RetainedZeroValues
public import BombieriVinogradov.Proof.SiegelWalfisz.ZeroFree.CompletedZeroIndex
public import BombieriVinogradov.Proof.SiegelWalfisz.ZeroFree.CompletedZeroValue
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Data.Complex.Basic
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Real.Basic
public import Mathlib.NumberTheory.DirichletCharacter.Basic
@[expose] public section

/-!
# Norm bound for the retained zero sum at one
-/

set_option autoImplicit false

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

theorem norm_truncatedCriticalZeroSum_one_le_sum_norm_one_div
    {N : Nat} [NeZero N] (chi : DirichletCharacter Complex N)
    (T : Real) (exceptional : Option Complex) :
    norm (truncatedCriticalZeroSum chi 1 T exceptional) <=
      Finset.sum (retainedCriticalZeroIndices chi T exceptional)
        (fun p => norm (1 / symmetricCompletedZeroValue p)) := by
  rw [truncatedCriticalZeroSum_eq_sum_symmetricCompletedZeroValue]
  calc
    norm
        (Finset.sum (retainedCriticalZeroIndices chi T exceptional)
          (fun p =>
            ((1 : Nat) : Complex) ^ symmetricCompletedZeroValue p /
              symmetricCompletedZeroValue p)) <=
      Finset.sum (retainedCriticalZeroIndices chi T exceptional)
        (fun p => norm
          (((1 : Nat) : Complex) ^ symmetricCompletedZeroValue p /
            symmetricCompletedZeroValue p)) :=
      norm_sum_le _ _
    _ = Finset.sum (retainedCriticalZeroIndices chi T exceptional)
        (fun p => norm (1 / symmetricCompletedZeroValue p)) := by
      apply Finset.sum_congr rfl
      intro p hp
      simp

end BombieriVinogradov.SiegelWalfisz
