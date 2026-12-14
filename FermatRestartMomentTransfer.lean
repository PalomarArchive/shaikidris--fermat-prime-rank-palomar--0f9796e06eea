module
public import FermatRestartPrediction
public import FermatSpanMomentSums
@[expose] public section

/-! # Finite restart moments for the full coefficient band -/

namespace FermatRank

open Finset
open scoped Classical


private theorem restart_rpow_le_excess {S r : ℝ} {i K : ℕ} (hp : 2 < nthPrime i) (hr : 1 ≤ r)
    (hcap : ∀ c, fermatRestartAdmissible S i c → fermatPredictionRank i c ≤ K) :
    (fermatRestartMax S i : ℝ) ^ r ≤ (2 : ℝ) ^ r * (1 + (fermatRankExcess i K : ℝ) ^ r) := by
  have h := fermatRestartMax_le_steps hp hcap
  let E := fermatRankExcess i K
  have htwo : 1 ≤ (2 : ℝ) ^ r := Real.one_le_rpow (by norm_num) (by linarith)
  by_cases hE : E = 0
  · have hT : fermatStepsAtRank i K ≤ 1 := by
      change fermatStepsAtRank i K - 1 = 0 at hE
      omega
    have hM : (fermatRestartMax S i : ℝ) ≤ 1 := by exact_mod_cast h.trans hT
    calc
      _ ≤ (1 : ℝ) ^ r := Real.rpow_le_rpow (Nat.cast_nonneg _) hM (by linarith)
      _ ≤ _ := by simpa [E, hE, Real.zero_rpow (show r ≠ 0 by linarith)] using htwo
  · have hT : fermatStepsAtRank i K ≤ 2 * E := by
      change fermatStepsAtRank i K - 1 ≠ 0 at hE
      change fermatStepsAtRank i K ≤ 2 * (fermatStepsAtRank i K - 1)
      omega
    have hM : (fermatRestartMax S i : ℝ) ≤ 2 * (E : ℝ) := by exact_mod_cast h.trans hT
    calc
      _ ≤ (2 * (E : ℝ)) ^ r := Real.rpow_le_rpow (Nat.cast_nonneg _) hM (by linarith)
      _ = (2 : ℝ) ^ r * (E : ℝ) ^ r := Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)

/-- The full restart moment is bounded by work on the exceptional starts
and a dyadic span sum. The short term includes the first test of the restarted
scan, which can be charged even if the exact scan would have taken one step.
The long prime-deficit input has the endpoint decay power `2r - 1`. -/
theorem sum_fermatRestartMax_rpow_le_of_deficitCounts {X S U r : ℝ}
    (hX : 2 < X) (hU : 0 ≤ U) (hr : 1 ≤ r) (K H : ℕ) (hK : 1 ≤ K) (hH : 2 ≤ H)
    (hbudget : (K : ℝ) ≤ H / (128 * Real.log X))
    (hcap : ∀ i ∈ primeStartIndices X, ∀ c, fermatRestartAdmissible S i c → fermatPredictionRank i c ≤ K)
    (hspan : ∀ i ∈ primeStartIndices X, primeSpan i K ≤ X ^ (3 / 5 : ℝ))
    (hdef : ∀ Y : ℕ, H ≤ Y → (Y : ℝ) ≤ X ^ (3 / 5 : ℝ) →
      ((fermatDeficitStarts X Y).card : ℝ) ≤ U * (Real.sqrt X / Y) ^ (2 * r - 1))
    (bad : Finset ℕ) (hbad : bad ⊆ primeStartIndices X)
    (hgood : ∀ i ∈ sdiff (primeStartIndices X) bad, ∀ c,
      fermatRestartAdmissible S i c → fermatPredictionHit i c) :
    ∑ i ∈ primeStartIndices X, (fermatRestartMax S i : ℝ) ^ r ≤
      (2 : ℝ) ^ r * ((bad.card : ℝ) * (1 + (H / Real.sqrt X) ^ (2 * r)) +
        ((Nat.log 2 ⌊X ^ (3 / 5 : ℝ)⌋₊ + 1 : ℕ) : ℝ) * (3 * K * U / Real.sqrt X)) := by
  have hX0 : 0 ≤ X := by linarith
  have hs := sum_fermatRankExcess_rpow_on_le_of_deficitMoments hX hU hr K H hH hbudget
    (fun _ => K) (fun _ _ => ⟨hK, le_rfl⟩) hspan hdef bad hbad
  have hrestrict : (∑ i ∈ bad, (fermatRestartMax S i : ℝ) ^ r) =
      ∑ i ∈ primeStartIndices X, (fermatRestartMax S i : ℝ) ^ r := by
    apply sum_subset hbad
    intro i hi hnot
    rw [fermatRestartMax_eq_zero_of_forall_hit (hgood i (mem_sdiff.mpr ⟨hi, hnot⟩)),
      Nat.cast_zero, Real.zero_rpow (by linarith)]
  rw [← hrestrict]
  calc
    _ ≤ ∑ i ∈ bad, (2 : ℝ) ^ r * (1 + (fermatRankExcess i K : ℝ) ^ r) := by
      apply sum_le_sum
      intro i hi
      have hp := ((mem_primeStartIndices_iff hX0 i).1 (hbad hi)).1
      exact restart_rpow_le_excess (by exact_mod_cast hX.trans hp) hr (hcap i (hbad hi))
    _ = (2 : ℝ) ^ r * ((bad.card : ℝ) + ∑ i ∈ bad, (fermatRankExcess i K : ℝ) ^ r) := by
      rw [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hcard : ((bad.filter fun i => 1 < fermatStepsAtRank i K).card : ℝ) ≤ bad.card :=
        Nat.cast_le.mpr (card_filter_le _ _)
      have hweight : 0 ≤ ((H : ℝ) / Real.sqrt X) ^ (2 * r) := by positivity
      rw [mul_add, mul_one, add_assoc]
      exact add_le_add le_rfl (hs.trans (add_le_add (mul_le_mul_of_nonneg_right hcard hweight) le_rfl))

end FermatRank
