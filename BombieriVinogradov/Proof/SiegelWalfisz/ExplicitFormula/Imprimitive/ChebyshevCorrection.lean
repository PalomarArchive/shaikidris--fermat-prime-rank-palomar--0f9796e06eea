module
public import BombieriVinogradov.Definitions.VaughanMeanValue
public import BombieriVinogradov.Helpers.ArithmeticFunction.NonCoprimeMangoldtBound
public import BombieriVinogradov.Helpers.DirichletCharacter.PrimitiveSumDifference
public import BombieriVinogradov.Proof.SiegelWalfisz.ExplicitFormula.Definitions
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Complex.Basic
public import Mathlib.Data.Real.Basic
public import Mathlib.NumberTheory.DirichletCharacter.Basic
@[expose] public section

/-!
# Finite Euler correction of the character Chebyshev sum

Character agreement away from the ambient prime divisors and the complete
prime-power divisor bound give one absolute logarithmic correction.
-/
set_option autoImplicit false

namespace BombieriVinogradov.SiegelWalfisz

theorem norm_characterChebyshevSum_sub_primitive_le
    {N x : Nat} (hN : Ne N 0) (chi : _root_.DirichletCharacter Complex N)
    (hx : 0 < x) :
    norm (characterChebyshevSum x chi -
      characterChebyshevSum x chi.primitiveCharacter) <=
        Real.log N * Real.log x / Real.log (2 : Real) := by
  change norm (VaughanMeanValue.psiCharacterSum x N chi -
    VaughanMeanValue.psiCharacterSum x chi.conductor chi.primitiveCharacter) <= _
  exact (VaughanMeanValue.norm_psiCharacterSum_sub_primitive_le_mangoldt chi x).trans
    (nonCoprimeMangoldtSum_le_log_mul_log hN hx)

end BombieriVinogradov.SiegelWalfisz
