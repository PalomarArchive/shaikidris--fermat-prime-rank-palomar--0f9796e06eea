module
public import BombieriVinogradov.Proof.SiegelWalfisz.ExplicitFormula.Definitions
public import Mathlib.Data.Complex.Basic
public import Mathlib.Data.Real.Basic
public import Mathlib.NumberTheory.DirichletCharacter.Basic
@[expose] public section

/-!
# Faithful exceptional choices at a fixed constant

Existence of the optional record needs no change to the chosen zero-free
constant. Analytical uniqueness and simplicity remain separate facts.
-/
set_option autoImplicit false

namespace BombieriVinogradov.SiegelWalfisz

theorem exists_faithfulExceptionalChoice (c : Real) {N : Nat} [NeZero N]
    (chi : _root_.DirichletCharacter Complex N) :
    exists e : Option Complex, IsExceptionalZeroChoice c chi e := by
  classical
  by_cases h : exists rho : Complex, IsExceptionalZero c chi rho
  case pos => exact Exists.intro (some h.choose) h.choose_spec
  case neg => exact Exists.intro none h

end BombieriVinogradov.SiegelWalfisz
