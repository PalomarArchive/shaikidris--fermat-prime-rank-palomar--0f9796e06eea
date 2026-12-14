module
public import FermatHigherPowerTail
@[expose] public section
namespace FermatRank
open Finset Chebyshev
open scoped BigOperators

/-- After the prime and square-exponent terms are removed, the remaining
von Mangoldt mass up to `T` has cube-root size, up to the exponent cutoff. -/
theorem mangoldt_higher_exponent_global (T : ℝ) (hT : 4 ≤ T) :
    Chebyshev.psi T - Chebyshev.theta T - Chebyshev.theta (Real.sqrt T) ≤
      (⌊Real.log T / Real.log 2⌋₊:ℝ)*Real.log 4*T^((1:ℝ)/3) := by
  let N := ⌊Real.log T / Real.log 2⌋₊
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog4 : Real.log 4 = 2*Real.log 2 := by
    have hh : (4:ℝ)=2^2 := by norm_num
    rw [hh,Real.log_pow]
    norm_num
  have hlogT : Real.log 4 ≤ Real.log T := Real.log_le_log (by norm_num) hT
  have h2 : 2 ≤ N := by
    dsimp [N]
    apply Nat.le_floor
    apply (le_div_iff₀ hlog2).2
    push_cast
    linarith
  have hset : Finset.Ioc 2 N = Finset.Icc 3 N := by
    ext k
    simp only [Finset.mem_Ioc,Finset.mem_Icc]
    omega
  have hsplit : (∑ k ∈ Finset.Icc 2 N, Chebyshev.theta (T^((1:ℝ)/k))) =
      Chebyshev.theta (Real.sqrt T) +
      ∑ k ∈ Finset.Icc 3 N, Chebyshev.theta (T^((1:ℝ)/k)) := by
    have hh := (Finset.add_sum_Ioc_eq_sum_Icc
      (f := fun k : ℕ => Chebyshev.theta (T^((1:ℝ)/k))) h2).symm
    simpa [hset, Real.sqrt_eq_rpow] using hh
  have hpsi := Chebyshev.psi_eq_theta_add_sum_theta (x := T) (by linarith)
  change Chebyshev.psi T = Chebyshev.theta T +
    ∑ k ∈ Finset.Icc 2 N, Chebyshev.theta (T^((1:ℝ)/k)) at hpsi
  rw [hsplit] at hpsi
  have htail := higher_power_theta_tail T N (by linarith)
  change Chebyshev.psi T - Chebyshev.theta T - Chebyshev.theta (Real.sqrt T) ≤
    (N:ℝ)*Real.log 4*T^((1:ℝ)/3)
  linarith

#print axioms mangoldt_higher_exponent_global
end FermatRank
