module
public import FermatSquareWeights
public import Mathlib.NumberTheory.Chebyshev
@[expose] public section
namespace FermatRank
open Finset Chebyshev
open scoped BigOperators

/-- The aggregate Chebyshev mass of all prime-power exponents at least
three is bounded by the cube-root scale times the exponent cutoff. -/
theorem higher_power_theta_tail (T : ℝ) (N : ℕ) (hT : 1 ≤ T) :
    (∑ k ∈ Finset.Icc 3 N, Chebyshev.theta (T^((1:ℝ)/k))) ≤
      (N:ℝ)*Real.log 4*T^((1:ℝ)/3) := by
  have hroot : 0 ≤ T^((1:ℝ)/3) := Real.rpow_nonneg (by linarith) _
  have hlog : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hpoint : ∀ k ∈ Finset.Icc 3 N,
      Chebyshev.theta (T^((1:ℝ)/k)) ≤ Real.log 4*T^((1:ℝ)/3) := by
    intro k hk
    have hk3 : (3:ℝ) ≤ k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    have hk0 : (0:ℝ) < k := by linarith
    have hexp : (1:ℝ)/k ≤ 1/3 := one_div_le_one_div_of_le (by norm_num) hk3
    have hr := Real.rpow_le_rpow_of_exponent_le hT hexp
    exact (Chebyshev.theta_le_log4_mul_x (Real.rpow_nonneg (by linarith) _)).trans
      (mul_le_mul_of_nonneg_left hr hlog)
  have hsum := Finset.sum_le_card_nsmul (Finset.Icc 3 N)
    (fun k : ℕ => Chebyshev.theta (T^((1:ℝ)/k))) (Real.log 4*T^((1:ℝ)/3)) hpoint
  have hcard : ((Finset.Icc 3 N).card:ℝ) ≤ (N:ℝ) := by
    have hn : (Finset.Icc 3 N).card ≤ N := by simp
    exact_mod_cast hn
  have hb := mul_le_mul_of_nonneg_right hcard (mul_nonneg hlog hroot)
  calc
    _ ≤ ((Finset.Icc 3 N).card:ℝ)*(Real.log 4*T^((1:ℝ)/3)) := by simpa [nsmul_eq_mul] using hsum
    _ ≤ (N:ℝ)*(Real.log 4*T^((1:ℝ)/3)) := hb
    _ = _ := by ring

#print axioms higher_power_theta_tail
end FermatRank
