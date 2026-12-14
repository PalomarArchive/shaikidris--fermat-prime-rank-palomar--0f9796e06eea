module
public import BombieriVinogradov.Definitions.VaughanMeanValue
public import BombieriVinogradov.Proof.SiegelWalfisz.ExplicitFormula.Definitions
public import BombieriVinogradov.Proof.SiegelWalfisz.ExplicitFormula.PerronError.Estimate.Coefficient
public import BombieriVinogradov.Proof.SiegelWalfisz.ExplicitFormula.PerronSeries.Definitions
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Complex.Basic
public import Mathlib.Data.Real.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.Tactic.NormNum
@[expose] public section

/-!
# The finite character Chebyshev sum at two

The summand at one vanishes; the remaining twisted Mangoldt coefficient
is bounded by log two uniformly in the character and its level.
-/
set_option autoImplicit false

namespace BombieriVinogradov.SiegelWalfisz

theorem norm_characterChebyshevSum_two_le_log_two
    {N : Nat} (chi : DirichletCharacter Complex N) :
    norm (characterChebyshevSum 2 chi) <= Real.log 2 := by
  have hValue : characterChebyshevSum 2 chi = twistedMangoldtSequence chi 2 := by
    norm_num [characterChebyshevSum,
      BombieriVinogradov.VaughanMeanValue.psiCharacterSum,
      twistedMangoldtSequence, Finset.sum_Icc_succ_top, mul_comm]
  rw [hValue]
  exact (norm_twistedMangoldtSequence_le_vonMangoldt chi 2).trans
    ArithmeticFunction.vonMangoldt_le_log

end BombieriVinogradov.SiegelWalfisz
