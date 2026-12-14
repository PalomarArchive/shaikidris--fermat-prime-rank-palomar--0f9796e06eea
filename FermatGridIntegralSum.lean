module
public import FermatGridIntegral
@[expose] public section
namespace FermatRank
open MeasureTheory Set intervalIntegral
open scoped Interval BigOperators

/-- Transfer a continuous short-window mean square to all integer starts in
`[N,M)`, charging the normalization error at each start. -/
theorem grid_mean_square_le_continuous (N M t : ℕ) (hNM : N ≤ M)
    (hN : Real.exp 1 ≤ (N:ℝ))
    (hi : ∀ p ∈ Finset.Ico N M, IntervalIntegrable (fun x : ℝ =>
      |continuousPrimeWindow x t - (t:ℝ)/Real.log x|^2)
        volume (p:ℝ) ((p:ℝ)+1)) :
    (∑ p ∈ Finset.Ico N M, |primeWindowCount p t - (t:ℝ)/Real.log p|^2) ≤
      2 * (∫ x in (N:ℝ)..(M:ℝ), |continuousPrimeWindow x t - (t:ℝ)/Real.log x|^2) +
      2 * (∑ p ∈ Finset.Ico N M, ((t:ℝ)/(p:ℝ))^2) := by
  have hi' : ∀ p ∈ Finset.Ico N M, IntervalIntegrable (fun x : ℝ =>
      |continuousPrimeWindow x t - (t:ℝ)/Real.log x|^2)
        volume (p:ℝ) ((p+1:ℕ):ℝ) := by
    intro p hp
    simpa only [Nat.cast_add, Nat.cast_one] using hi p hp
  have hsum := intervalIntegral.sum_integral_adjacent_intervals_Ico
    (a := fun p : ℕ => (p:ℝ)) (f := fun x : ℝ =>
      |continuousPrimeWindow x t - (t:ℝ)/Real.log x|^2) (μ := volume) hNM
      (fun k hk => hi' k (Finset.mem_Ico.mpr hk))
  have hsum' : (∑ p ∈ Finset.Ico N M, ∫ x in (p:ℝ)..((p:ℝ)+1),
      |continuousPrimeWindow x t - (t:ℝ)/Real.log x|^2) =
      ∫ x in (N:ℝ)..(M:ℝ), |continuousPrimeWindow x t - (t:ℝ)/Real.log x|^2 := by
    simpa only [Nat.cast_add, Nat.cast_one] using hsum
  calc
    _ ≤ ∑ p ∈ Finset.Ico N M, (2 * (∫ x in (p:ℝ)..((p:ℝ)+1),
      |continuousPrimeWindow x t - (t:ℝ)/Real.log x|^2) + 2*((t:ℝ)/(p:ℝ))^2) := by
        apply Finset.sum_le_sum
        intro p hp
        have hpN : N ≤ p := (Finset.mem_Ico.mp hp).1
        exact grid_error_sq_le_unit_integral p t (hN.trans (Nat.cast_le.mpr hpN)) (hi p hp)
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      rw [hsum']

#print axioms grid_mean_square_le_continuous
end FermatRank
