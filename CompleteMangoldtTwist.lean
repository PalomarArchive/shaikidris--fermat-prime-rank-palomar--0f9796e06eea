module
public import CompletePrimitiveEstimate
public import Mathlib.NumberTheory.Chebyshev
@[expose] public section

/-!
# Removing prime powers in primitive sums

The bound is uniform in the character and costs only the contribution
of non-primes to the ordinary Chebyshev sum.
-/
namespace PrimeShifts
open Finset Real
open ArithmeticFunction hiding log
open scoped Classical

noncomputable def mangoldtTwist {d : ℕ} (χ : DirichletCharacter ℂ d) (n : ℕ) : ℂ :=
  ∑ k ∈ Ioc 0 n, (vonMangoldt k : ℂ) * χ k

noncomputable def thetaTwist {d : ℕ} (χ : DirichletCharacter ℂ d) (n : ℕ) : ℂ :=
  ∑ k ∈ Ioc 0 n with Nat.Prime k, (log (k:ℝ) : ℂ) * χ k

theorem mangoldtTwist_sub_theta_le {d : ℕ} (χ : DirichletCharacter ℂ d)
    {n : ℕ} (hn : 1 ≤ n) :
    ‖mangoldtTwist χ n - thetaTwist χ n‖ ≤ 2 * √(n:ℝ) * log n := by
  have he : mangoldtTwist χ n - thetaTwist χ n =
      ∑ k ∈ Ioc 0 n with ¬ Nat.Prime k, (vonMangoldt k : ℂ) * χ k := by
    unfold mangoldtTwist thetaTwist
    rw [sum_filter, sum_filter, ← sum_sub_distrib]
    refine sum_congr rfl fun k _ => ?_
    by_cases hk : Nat.Prime k
    · simp [hk, vonMangoldt_apply_prime hk]
    · simp [hk]
  rw [he]
  refine (norm_sum_le _ _).trans (le_trans ?_
    (Chebyshev.psi_sub_theta_le (show (1:ℝ) ≤ n by exact_mod_cast hn)))
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast]
  refine sum_le_sum fun k _ => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg vonMangoldt_nonneg]
  exact mul_le_of_le_one_right vonMangoldt_nonneg (χ.norm_le_one _)

theorem primeTwist_succ {d : ℕ} (χ : DirichletCharacter ℂ d) (n : ℕ) :
    primeTwist χ (n+1) = primeTwist χ n + if (n+1).Prime then χ (↑(n+1 : ℕ)) else 0 := by
  have he : ∀ b : ℕ, (Iic b).filter Nat.Prime = (Ioc 0 b).filter Nat.Prime := by
    intro b
    ext k
    simp only [mem_filter, mem_Iic, mem_Ioc]
    exact ⟨fun h => ⟨⟨h.2.pos,h.1⟩,h.2⟩,fun h => ⟨h.1.2,h.2⟩⟩
  unfold primeTwist
  rw [he, he, sum_filter, sum_filter, sum_Ioc_succ_top (Nat.zero_le _)]

theorem thetaTwist_succ {d : ℕ} (χ : DirichletCharacter ℂ d) (n : ℕ) :
    thetaTwist χ (n+1) = thetaTwist χ n +
      (log ((n:ℝ)+1) : ℂ) * (primeTwist χ (n+1) - primeTwist χ n) := by
  unfold thetaTwist
  rw [sum_filter, sum_filter, sum_Ioc_succ_top (Nat.zero_le _), primeTwist_succ]
  by_cases hk : (n+1).Prime <;> simp [hk]

theorem norm_primeTwist_le {d : ℕ} (χ : DirichletCharacter ℂ d) (n : ℕ) :
    ‖primeTwist χ n‖ ≤ (n:ℝ) := by
  induction n with
  | zero =>
    have he : Iic (0:ℕ) = {0} := by ext; simp
    simp [primeTwist, he, sum_filter, Nat.not_prime_zero]
  | succ n ih =>
    rw [primeTwist_succ, Nat.cast_succ (R := ℝ)]
    refine (norm_add_le _ _).trans (add_le_add ih ?_)
    split
    · exact χ.norm_le_one _
    · simp

end PrimeShifts
