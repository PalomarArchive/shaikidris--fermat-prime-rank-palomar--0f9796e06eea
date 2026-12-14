module
public import FermatWeightedMeanCell
@[expose] public section
namespace FermatRank
open Finset Real ArithmeticFunction MeasureTheory Set intervalIntegral
open scoped ArithmeticFunction.vonMangoldt BigOperators Interval

/-- Continuous prime-count mean square is bounded by the von Mangoldt
mean square and the total uniform correction budget on all integer cells. -/
theorem continuous_prime_mean_of_mangoldt (N M t : ℕ) (L B : ℝ)
    (hNM : N ≤ M) (hN : Real.exp 1 ≤ (N:ℝ)) (hL : 0 < L) (hLN : L ≤ Real.log N)
    (hB : ∀ a ∈ Finset.Ico N M,
      nonprimeWindowWeight a t + (t:ℝ)^2/(a:ℝ) + ((t:ℝ)/(a:ℝ))*Real.log a ≤ B) :
    (∫ x in (N:ℝ)..(M:ℝ), |continuousPrimeWindow x t-(t:ℝ)/Real.log x|^2) ≤
      (2/L^2)*(∫ x in (N:ℝ)..(M:ℝ), |continuousMangoldtWindow x t-(t:ℝ)|^2) +
      ((M-N:ℕ):ℝ)*2*(B/L)^2 := by
  let f : ℝ → ℝ := fun x => |continuousPrimeWindow x t-(t:ℝ)/Real.log x|^2
  let g : ℝ → ℝ := fun x => |continuousMangoldtWindow x t-(t:ℝ)|^2
  have hN0 : (0:ℝ) < N := lt_of_lt_of_le (Real.exp_pos 1) hN
  have haexp : ∀ a ∈ Finset.Ico N M, Real.exp 1 ≤ (a:ℝ) := by
    intro a ha
    exact hN.trans (by exact_mod_cast (Finset.mem_Ico.mp ha).1)
  have hf : ∀ a ∈ Finset.Ico N M, IntervalIntegrable f volume (a:ℝ) ((a+1:ℕ):ℝ) := by
    intro a ha
    simpa only [Nat.cast_add, Nat.cast_one] using continuous_window_sq_integrable a t (haexp a ha)
  have hg : ∀ a ∈ Finset.Ico N M, IntervalIntegrable g volume (a:ℝ) ((a+1:ℕ):ℝ) := by
    intro a ha
    simpa only [Nat.cast_add, Nat.cast_one] using continuous_mangoldt_sq_integrable a t
  have hfSum := intervalIntegral.sum_integral_adjacent_intervals_Ico
    (a := fun a : ℕ => (a:ℝ)) (f := f) (μ := volume) hNM
    (fun a ha => hf a (Finset.mem_Ico.mpr ha))
  have hgSum := intervalIntegral.sum_integral_adjacent_intervals_Ico
    (a := fun a : ℕ => (a:ℝ)) (f := g) (μ := volume) hNM
    (fun a ha => hg a (Finset.mem_Ico.mpr ha))
  have hcell : ∀ a ∈ Finset.Ico N M,
      (∫ x in (a:ℝ)..((a+1:ℕ):ℝ), f x) ≤
        (2/L^2)*(∫ x in (a:ℝ)..((a+1:ℕ):ℝ), g x) + 2*(B/L)^2 := by
    intro a ha
    have haN : (N:ℝ) ≤ a := by exact_mod_cast (Finset.mem_Ico.mp ha).1
    have hlog : L ≤ Real.log a := hLN.trans (Real.log_le_log hN0 haN)
    simpa only [Nat.cast_add, Nat.cast_one] using continuous_prime_mean_cell a t L B (haexp a ha) hL hlog (hB a ha)
  have hsum := Finset.sum_le_sum hcell
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hgSum] at hsum
  rw [hfSum] at hsum
  simpa [f,g,nsmul_eq_mul,mul_assoc] using hsum

#print axioms continuous_prime_mean_of_mangoldt
end FermatRank
