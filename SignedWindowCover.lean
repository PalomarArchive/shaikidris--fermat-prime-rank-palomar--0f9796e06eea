module
public import SignedWindowWeights
public import SignedWindowEnvelope
public import SignedListSampling
@[expose] public section

/-!
# Finite signed cover from the actual window masses

With C available position-residue cells and N sources, k ≥ a C / (Nw)
draws realize the two-branch miss bound times exp(k w / d). The latter
factor accounts for discarding the zero shift at every draw.
-/

namespace PrimeShifts
open Finset Real

/-- Turn a reciprocal bound and the total mass available at each source
into a single list. The self mass m is present in S but forbidden as a hit. -/
theorem signed_cover_from_reciprocals {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A : Finset α) (J : Finset β) (hit : β → Finset α)
    (mass : β → ℝ) (S : α → ℝ) (m Z τ a : ℝ) (k : ℕ)
    (hZ : 0 < Z) (hτ : 0 < τ) (ha : 0 < a) (hk : a*Z ≤ (k:ℝ)*τ)
    (hS : ∀ p ∈ A, 0 < S p)
    (hme : ∑ p ∈ A, τ / S p ≤ A.card)
    (hpos : ∀ j ∈ J, 0 ≤ mass j) (htot : ∑ j ∈ J, mass j ≤ Z)
    (hsrc : ∀ p ∈ A, S p = m + ∑ j ∈ J, if p ∈ hit j then mass j else 0) :
    ∃ H : Finset β, H ⊆ J ∧ H.card ≤ k ∧
      ((A \ H.biUnion hit).card : ℝ) ≤ exp (k*m/Z) * signedMiss a * A.card := by
  let u (p : α) := (S p - m) / Z
  have hu (p : α) (hp : p ∈ A) :
      u p ≤ ∑ j ∈ J, if p ∈ hit j then mass j / Z else 0 := by
    unfold u
    rw [hsrc p hp, add_sub_cancel_left, sum_div]
    apply le_of_eq
    refine sum_congr rfl fun j _ => ?_
    split <;> simp
  obtain ⟨H,hJ,hk',hle⟩ := exists_list_le_sum_exp A J hit (fun j => mass j / Z) u
    (fun j hj => div_nonneg (hpos j hj) hZ.le)
    (by rw [← sum_div]; exact (div_le_one hZ).mpr htot) hu k
  have hm := sum_signed_miss_le A (fun p => S p / τ) a ha
    (fun p hp => div_pos (hS p hp) hτ)
    (by simpa only [one_div, inv_div] using hme)
  refine ⟨H,hJ,hk',hle.trans ?_⟩
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hm (exp_pos _).le)
  rw [mul_sum]
  apply sum_le_sum
  intro p hp
  rw [← exp_add, exp_le_exp]
  unfold u
  have hx := mul_le_mul_of_nonneg_right hk (hS p hp).le
  field_simp
  nlinarith only [hx]

/-- Finite signed selection on the integer image of the prime block.
C may be any positive upper bound on the number of available cells. -/
theorem signed_window_finite_cover (A : Finset ℤ) (l b : ℤ) (d w k : ℕ) (a C : ℝ)
    (hN : 0 < A.card) (hd : 0 < d) (hw : 0 < w) (ha : 0 < a) (hC : 0 < C)
    (hb : ∀ p ∈ A, l ≤ p ∧ p < b)
    (hr : ∀ p ∈ A, w.Coprime ((p % (w : ℤ)).toNat))
    (hs : ((Ico l (b + (d : ℤ))).card : ℝ) * w.totient ≤ C)
    (hk : a * C ≤ k * ((A.card:ℝ) * w)) :
    ∃ H : Finset ℤ, H ⊆ signedWindowShifts d w ∧ H.card ≤ k ∧
      ((A \ H.biUnion (shiftSources A)).card : ℝ) ≤ exp (k * (w:ℝ) / d) * signedMiss a * A.card := by
  let S (p : ℤ) := ∑ q ∈ A, (residueWindowOverlap d w p q : ℝ)
  let τ := A.card * (d:ℝ)^2 / C
  let Z := (d:ℝ)^2 / w
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have hw' : 0 < (w:ℝ) := by exact_mod_cast hw
  have hZ : 0 < Z := by unfold Z; positivity
  have ht : 0 < τ := by unfold τ; positivity
  have hs' (p : ℤ) (hp : p ∈ A) : 0 < S p := by
    have h := single_le_sum (f := fun q => (residueWindowOverlap d w p q : ℝ))
      (fun q _ => by positivity) hp
    rw [residue_window_overlap_diag] at h
    exact hd'.trans_le h
  have hm : ∑ p ∈ A, τ / S p ≤ A.card := calc
    _ = ((A.card:ℝ)/C) * ∑ p ∈ A, (d:ℝ)^2 / S p := by
      rw [mul_sum]
      refine sum_congr rfl fun p _ => ?_
      dsimp [τ]
      ring
    _ ≤ ((A.card:ℝ)/C) * C := mul_le_mul_of_nonneg_left
        ((signed_window_reciprocal_bound A l b d w hw hb hr).trans hs) (by positivity)
    _ = _ := div_mul_cancel₀ _ hC.ne'
  have hbud : a*Z ≤ (k:ℝ)*τ := by
    dsimp [Z, τ]
    field_simp
    linarith only [hk]
  have hsrc (p : ℤ) (hp : p ∈ A) : S p = d +
      ∑ j ∈ signedWindowShifts d w, if p ∈ shiftSources A j then (triangleMass d j:ℝ) else 0 := by
    have h := congrArg (Nat.cast : ℕ → ℝ) (signed_triangle_per_source A d w p hp)
    push_cast at h
    simpa [S, shiftSources, hp] using h
  have hcorr : (k:ℝ) * d / Z = (k:ℝ) * w / d := by unfold Z; field_simp
  rw [← hcorr]
  exact signed_cover_from_reciprocals A _ _ _ S d Z τ a k hZ ht ha hbud hs' hm
    (fun _ _ => Nat.cast_nonneg _) (signed_triangle_total_le d w hw) hsrc

end PrimeShifts
