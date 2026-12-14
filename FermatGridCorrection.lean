module
public import FermatGridIntegrable
@[expose] public section
namespace FermatRank
open MeasureTheory Set intervalIntegral
open scoped Interval BigOperators

/-- Bound the full normalization correction for any integer range. -/
theorem grid_normalization_sum_le (N M t : ℕ) (hN : 0 < N) :
    (∑ p ∈ Finset.Ico N M, ((t:ℝ)/(p:ℝ))^2) ≤
      ((M-N:ℕ):ℝ)*((t:ℝ)/(N:ℝ))^2 := by
  have hNpos : (0:ℝ) < N := by exact_mod_cast hN
  have hbound : ∀ p ∈ Finset.Ico N M,
      ((t:ℝ)/(p:ℝ))^2 ≤ ((t:ℝ)/(N:ℝ))^2 := by
    intro p hp
    have hpN : (N:ℝ) ≤ p := by exact_mod_cast (Finset.mem_Ico.mp hp).1
    have hpos : 0 ≤ (t:ℝ)/(p:ℝ) := div_nonneg (Nat.cast_nonneg t) (Nat.cast_nonneg p)
    have hq := div_le_div_of_nonneg_left (show (0:ℝ) ≤ t by exact_mod_cast (Nat.zero_le t)) hNpos hpN
    exact (sq_le_sq₀ hpos (div_nonneg (Nat.cast_nonneg t) hNpos.le)).2 hq
  have h := Finset.sum_le_card_nsmul (Finset.Ico N M)
    (fun p : ℕ => ((t:ℝ)/(p:ℝ))^2) (((t:ℝ)/(N:ℝ))^2) hbound
  simpa [nsmul_eq_mul] using h

#print axioms grid_normalization_sum_le
end FermatRank
