module
public import CompleteShiftEndpoint
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
public import Mathlib.NumberTheory.DirichletCharacter.Bounds
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
@[expose] public section

/-!
# Primitive prime sums and complete coverage

Reduction to primitive characters is uniform in the growing modulus.
The primitivity correction is paid only on primes dividing the modulus.
The character average loses no factor of the totient.
-/

namespace PrimeShifts
open Finset
open scoped Classical

noncomputable def primeTwist {w : ℕ} (χ : DirichletCharacter ℂ w) (t : ℕ) : ℂ :=
  ∑ p ∈ (Iic t).filter Nat.Prime, χ p

noncomputable def primeTwistError {w : ℕ} (χ : DirichletCharacter ℂ w) (t : ℕ) (M : ℝ) : ℂ :=
  primeTwist χ t - if χ = 1 then (M : ℂ) else 0

theorem primeTwist_primitive_error {w : ℕ} [NeZero w] (χ : DirichletCharacter ℂ w)
    (t : ℕ) (M : ℝ) :
    ‖primeTwistError χ t M - primeTwistError χ.primitiveCharacter t M‖ ≤ 2 * (w:ℝ) := by
  have heq : χ.primitiveCharacter = 1 ↔ χ = 1 := by
    rw [← DirichletCharacter.changeLevel_eq_one_iff χ.conductor_dvd_level,
      χ.changeLevel_primitiveCharacter]
  unfold primeTwistError
  simp only [heq, sub_sub_sub_cancel_right]
  unfold primeTwist
  rw [← sum_sub_distrib]
  let P := (Iic t).filter Nat.Prime
  let bad := P.filter fun p => ¬ p.Coprime w
  have hb : bad ⊆ Icc 1 w := by
    intro p hp
    obtain ⟨hm,hp⟩ := mem_filter.mp hp
    have hq := (mem_filter.mp hm).2
    have hd : p ∣ w := by simpa [hq.coprime_iff_not_dvd] using hp
    exact mem_Icc.mpr ⟨hq.pos,Nat.le_of_dvd (NeZero.pos w) hd⟩
  have hz : ∀ p ∈ P, p ∉ bad → χ p - χ.primitiveCharacter p = 0 := by
    intro p hp hx
    have hc : p.Coprime w := by by_contra h; exact hx (mem_filter.mpr ⟨hp,h⟩)
    have he := χ.primitiveCharacter_apply_of_isCoprime hc.isCoprime
    exact sub_eq_zero.mpr (by simpa using he.symm)
  rw [← sum_subset (filter_subset _ _) hz]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _p ∈ bad, (2:ℝ) := by
      refine sum_le_sum fun p _ => (norm_sub_le _ _).trans ?_
      exact (add_le_add (χ.norm_le_one _) (χ.primitiveCharacter.norm_le_one _)).trans (by norm_num)
    _ ≤ 2 * (w:ℝ) := by
      have hcard : bad.card ≤ w := by simpa using card_le_card hb
      rw [sum_const,nsmul_eq_mul, mul_comm]
      gcongr

theorem primeTwist_class_identity {w : ℕ} [NeZero w] {n : ℕ} (hn : n.Coprime w)
    (t : ℕ) (M : ℝ) :
    (∑ χ : DirichletCharacter ℂ w, χ (n : ZMod w)⁻¹ * primeTwistError χ t M) =
      (w.totient : ℂ) * (primeClassPrefix w n t : ℂ) - M := by
  have hu := (ZMod.isUnit_iff_coprime n w).mpr hn
  have hu' : IsUnit (n : ZMod w)⁻¹ := by
    rw [← hu.unit_spec, ZMod.inv_coe_unit]
    exact Units.isUnit _
  unfold primeTwistError primeTwist
  simp_rw [mul_sub, mul_sum]
  rw [sum_sub_distrib, sum_comm]
  congr 1
  · simp_rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu, ZMod.natCast_eq_natCast_iff,
      Nat.modEq_iff_dvd]
    rw [← sum_filter, filter_filter, sum_const, nsmul_eq_mul, mul_comm]
    rfl
  · rw [sum_eq_single 1]
    · simp [MulChar.one_apply hu']
    · intro χ _ hχ
      simp [hχ]
    · simp

theorem primeClassPrefix_error_of_primitive {w : ℕ} [NeZero w] {n : ℕ} (hn : n.Coprime w)
    (t : ℕ) (M E : ℝ)
    (h : ∀ d : ℕ, d ∣ w → ∀ ψ : DirichletCharacter ℂ d, ψ.IsPrimitive →
      ‖primeTwistError ψ t M‖ ≤ E) :
    |(primeClassPrefix w n t : ℝ) - M / w.totient| ≤ E + 2*w := by
  have hp : (0 : ℝ) < w.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos w)
  have ht (χ : DirichletCharacter ℂ w) :
      ‖χ (n : ZMod w)⁻¹ * primeTwistError χ t M‖ ≤ E + 2*w := by
    rw [norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans ?_
    have he := h _ χ.conductor_dvd_level _ χ.primitiveCharacter_isPrimitive
    exact (norm_le_norm_sub_add _ _).trans
      ((add_le_add (primeTwist_primitive_error χ t M) he).trans (le_of_eq (add_comm _ _)))
  have hsum := (norm_sum_le (univ : Finset (DirichletCharacter ℂ w))
    (fun χ => χ (n : ZMod w)⁻¹ * primeTwistError χ t M)).trans (sum_le_sum fun χ _ => ht χ)
  rw [primeTwist_class_identity hn t M, sum_const, card_univ, ← Nat.card_eq_fintype_card,
    DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity, nsmul_eq_mul] at hsum
  have ht' : |(w.totient:ℝ) * primeClassPrefix w n t - M| ≤ (w.totient : ℝ) * (E + 2*w) := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real]
    push_cast
    exact hsum
  apply (mul_le_mul_iff_right₀ hp).mp
  rw [← abs_of_pos hp, ← abs_mul, abs_of_pos hp, mul_sub, mul_div_cancel₀ _ hp.ne']
  exact ht'

end PrimeShifts
