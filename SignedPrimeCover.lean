module
public import SignedWindowCover
public import PNTSharpPowerParameters
@[expose] public section

/-!
# A signed list on the real prime block

The pool is common to every prime in the block. In particular every
target counted in the conclusion is itself a prime of the same block.
-/

namespace PrimeShifts
open Finset Real

theorem signed_prime_window_cover (X Y D c a : ℝ) (d w k : ℕ)
    (hP : 0 < (primesInBlock X Y).card) (hY : 0 ≤ Y)
    (hd : 0 < d) (hw : 0 < w) (hD : (d : ℝ) ≤ D) (ha : 0 < a)
    (hlarge : ∀ p ∈ primesInBlock X Y, w < p)
    (hC : 0 < ((Ico (sharpBlockStart X) (sharpBlockEnd X Y + (d : ℤ))).card : ℝ) * w.totient)
    (hk : a * (((Ico (sharpBlockStart X) (sharpBlockEnd X Y + (d : ℤ))).card : ℝ) * w.totient)
          ≤ (k : ℝ) * (((primesInBlock X Y).card : ℝ) * w))
    (herr : exp (k * (w : ℝ) / d) * signedMiss a ≤ 1 - c) :
    ∃ H : Finset ℤ, AdmissibleShifts D H ∧
      c * ((primesInBlock X Y).card : ℝ) ≤ (coveredPrimesInBlock X Y H).card ∧ H.card ≤ k := by
  let P := primesInBlock X Y
  let A := P.image (fun p : ℕ => (p : ℤ))
  have hcard : A.card = P.card := card_image_of_injective _ (fun _ _ h => by exact_mod_cast h)
  have hb : ∀ p ∈ A, sharpBlockStart X ≤ p ∧ p < sharpBlockEnd X Y := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    exact sharp_block_primes_inside X Y hY q hq
  have hr : ∀ p ∈ A, w.Coprime ((p % (w : ℤ)).toNat) := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    exact block_primes_reduced_above_modulus X Y w hw hlarge q hq
  obtain ⟨H,hH,hsize,hmiss⟩ := signed_window_finite_cover A _ _ d w k a _
    (by rwa [hcard]) hd hw ha hC hb hr le_rfl (by rw [hcard]; exact hk)
  refine ⟨H,fun h hh => signed_window_shifts_admissible d w D hD h (hH hh),?_,hsize⟩
  have hle := card_le_card (uncovered_prime_image_subset P X Y H (by intro p hp; exact hp))
  rw [card_image_of_injective _ (fun _ _ h => by exact_mod_cast h)] at hle
  have hm := (Nat.cast_le (α := ℝ)).mpr hle |>.trans hmiss
  rw [hcard] at hm
  have ht := hm.trans (mul_le_mul_of_nonneg_right herr (Nat.cast_nonneg _))
  have hsum : (P \ coveredPrimesInBlock X Y H).card + (coveredPrimesInBlock X Y H).card =
      P.card := card_sdiff_add_card_eq_card (filter_subset _ _)
  have he := congrArg (Nat.cast : ℕ → ℝ) hsum
  rw [Nat.cast_add] at he
  change c * (P.card : ℝ) ≤ _
  linarith only [he,ht]

end PrimeShifts
