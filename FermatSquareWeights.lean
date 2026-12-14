module
public import FermatSquareCount
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
@[expose] public section
namespace FermatRank
open Finset ArithmeticFunction
open scoped ArithmeticFunction.vonMangoldt

/-- Composite square contributions to the von Mangoldt window have a
short-interval bound, not the global square-root count. -/
theorem square_window_mangoldt_bound (a h : ℕ) (ha : 1 ≤ a) :
    (∑ n ∈ squareWindow a h, vonMangoldt n) * ((2*Nat.sqrt a:ℕ):ℝ) ≤
      ((h+2*Nat.sqrt a:ℕ):ℝ) * Real.log (a+h:ℕ) := by
  classical
  have hlog : 0 ≤ Real.log (a+h:ℕ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ a+h by omega))
  have hpoint : ∀ n ∈ squareWindow a h, vonMangoldt n ≤ Real.log (a+h:ℕ) := by
    intro n hn
    have hn0 : n ∈ Finset.Ioc a (a+h) := (Finset.mem_filter.mp (by simpa only [squareWindow] using hn)).1
    have hnrange := Finset.mem_Ioc.mp hn0
    have hnpos : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    exact vonMangoldt_le_log.trans (Real.log_le_log hnpos (by exact_mod_cast hnrange.2))
  have hsum := Finset.sum_le_card_nsmul (squareWindow a h) vonMangoldt (Real.log (a+h:ℕ)) hpoint
  have hcount : ((squareWindow a h).card:ℝ) * ((2*Nat.sqrt a:ℕ):ℝ) ≤ ((h+2*Nat.sqrt a:ℕ):ℝ) := by
    exact_mod_cast square_window_count_bound a h
  have hsum' : (∑ n ∈ squareWindow a h, vonMangoldt n) ≤
      ((squareWindow a h).card:ℝ) * Real.log (a+h:ℕ) := by simpa [nsmul_eq_mul] using hsum
  have h1 := mul_le_mul_of_nonneg_right hsum' (show (0:ℝ) ≤ ((2*Nat.sqrt a:ℕ):ℝ) by positivity)
  have h2 := mul_le_mul_of_nonneg_right hcount hlog
  nlinarith

#print axioms square_window_mangoldt_bound
end FermatRank
