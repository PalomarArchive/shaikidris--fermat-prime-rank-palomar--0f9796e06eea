module
public import BombieriVinogradov.Proof.SiegelWalfisz.ExplicitFormula.RetainedZeroValues
public import BombieriVinogradov.Proof.SiegelWalfisz.ZeroFree.CompletedZeroIndex
public import BombieriVinogradov.Proof.SiegelWalfisz.ZeroFree.CompletedZeroValue
public import Mathlib.Data.Complex.Basic
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Finset.Filter
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.NumberTheory.DirichletCharacter.Basic
@[expose] public section

/-!
# Absolute-ordinate bands of retained zeros
-/

set_option autoImplicit false

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

def retainedCriticalZeroBand
    {N : Nat} [NeZero N] (chi : DirichletCharacter Complex N)
    (T : Real) (exceptional : Option Complex) (k : Nat) :
    Finset (SymmetricCompletedZeroIndex chi) := by
  classical
  exact (retainedCriticalZeroIndices chi T exceptional).filter fun p =>
    And ((k : Real) <= abs (symmetricCompletedZeroValue p).im)
      (abs (symmetricCompletedZeroValue p).im <
        ((k + 1 : Nat) : Real))

@[simp] theorem mem_retainedCriticalZeroBand_iff
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    {T : Real} {exceptional : Option Complex} {k : Nat}
    {p : SymmetricCompletedZeroIndex chi} :
    (retainedCriticalZeroBand chi T exceptional k :
      Set (SymmetricCompletedZeroIndex chi)) p <->
      And
        ((retainedCriticalZeroIndices chi T exceptional :
          Set (SymmetricCompletedZeroIndex chi)) p)
        (And ((k : Real) <= abs (symmetricCompletedZeroValue p).im)
          (abs (symmetricCompletedZeroValue p).im <
            ((k + 1 : Nat) : Real))) := by
  classical
  unfold retainedCriticalZeroBand
  have hForward :
      ((retainedCriticalZeroIndices chi T exceptional).filter
        (fun q => And ((k : Real) <=
          abs (symmetricCompletedZeroValue q).im)
          (abs (symmetricCompletedZeroValue q).im <
            ((k + 1 : Nat) : Real))) :
        Set (SymmetricCompletedZeroIndex chi)) p ->
      And
        ((retainedCriticalZeroIndices chi T exceptional :
          Set (SymmetricCompletedZeroIndex chi)) p)
        (And ((k : Real) <= abs (symmetricCompletedZeroValue p).im)
          (abs (symmetricCompletedZeroValue p).im <
            ((k + 1 : Nat) : Real))) :=
    fun hp => Finset.mem_filter.mp hp
  have hBackward :
      And
        ((retainedCriticalZeroIndices chi T exceptional :
          Set (SymmetricCompletedZeroIndex chi)) p)
        (And ((k : Real) <= abs (symmetricCompletedZeroValue p).im)
          (abs (symmetricCompletedZeroValue p).im <
            ((k + 1 : Nat) : Real))) ->
      ((retainedCriticalZeroIndices chi T exceptional).filter
        (fun q => And ((k : Real) <=
          abs (symmetricCompletedZeroValue q).im)
          (abs (symmetricCompletedZeroValue q).im <
            ((k + 1 : Nat) : Real))) :
        Set (SymmetricCompletedZeroIndex chi)) p :=
    fun hp => Finset.mem_filter.mpr hp
  exact Iff.intro hForward hBackward

end BombieriVinogradov.SiegelWalfisz
