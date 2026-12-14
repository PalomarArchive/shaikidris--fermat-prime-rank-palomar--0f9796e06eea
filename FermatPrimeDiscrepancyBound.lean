module
public import FermatWeightedPrimeBridge
@[expose] public section
namespace FermatRank
open Finset Real ArithmeticFunction
open scoped ArithmeticFunction.vonMangoldt BigOperators

/-- The actual prime-count discrepancy is controlled by the von Mangoldt
discrepancy and explicit square, higher-power, and log-variation costs. -/
theorem prime_discrepancy_explicit (a h : ℕ) (ha : 2 ≤ a) :
    |primeWindowCount a h-(h:ℝ)/Real.log a| * Real.log a * ((2*Nat.sqrt a:ℕ):ℝ) ≤
      |mangoldtWindow a h-(h:ℝ)| *((2*Nat.sqrt a:ℕ):ℝ) +
      ((h+2*Nat.sqrt a:ℕ):ℝ)*Real.log (a+h:ℕ) +
      (⌊Real.log (a+h:ℕ)/Real.log 2⌋₊:ℝ)*Real.log 4*((a+h:ℕ):ℝ)^((1:ℝ)/3)*((2*Nat.sqrt a:ℕ):ℝ) +
      ((h:ℝ)^2/(a:ℝ))*((2*Nat.sqrt a:ℕ):ℝ) := by
  let Q : ℝ := ((2*Nat.sqrt a:ℕ):ℝ)
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hp := mul_le_mul_of_nonneg_right (prime_discrepancy_le_mangoldt a h ha) hQ
  have hn := nonprime_window_weight_bound a h (by omega)
  change nonprimeWindowWeight a h * Q ≤
      ((h+2*Nat.sqrt a:ℕ):ℝ)*Real.log (a+h:ℕ) +
      (⌊Real.log (a+h:ℕ)/Real.log 2⌋₊:ℝ)*Real.log 4*((a+h:ℕ):ℝ)^((1:ℝ)/3)*Q at hn
  change |primeWindowCount a h-(h:ℝ)/Real.log a| * Real.log a * Q ≤
      |mangoldtWindow a h-(h:ℝ)| *Q +
      ((h+2*Nat.sqrt a:ℕ):ℝ)*Real.log (a+h:ℕ) +
      (⌊Real.log (a+h:ℕ)/Real.log 2⌋₊:ℝ)*Real.log 4*((a+h:ℕ):ℝ)^((1:ℝ)/3)*Q +
      ((h:ℝ)^2/(a:ℝ))*Q
  nlinarith

#print axioms prime_discrepancy_explicit
end FermatRank
