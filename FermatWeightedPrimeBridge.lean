module
public import FermatPrimeLogVariation
@[expose] public section
namespace FermatRank
open Finset Real ArithmeticFunction
open scoped ArithmeticFunction.vonMangoldt BigOperators

/-- Von Mangoldt weight in an integer window. -/
noncomputable def mangoldtWindow (a h : ℕ) : ℝ :=
  ∑ n ∈ Finset.Ioc a (a+h), vonMangoldt n

/-- Prime and non-prime terms partition the exact von Mangoldt window. -/
theorem mangoldt_window_split (a h : ℕ) :
    mangoldtWindow a h = logPrimeWindow a h + nonprimeWindowWeight a h := by
  classical
  unfold mangoldtWindow logPrimeWindow nonprimeWindowWeight
  have hh := Finset.sum_filter_add_sum_filter_not (Finset.Ioc a (a+h)) Nat.Prime vonMangoldt
  have heq : (∑ n ∈ (Finset.Ioc a (a+h)).filter Nat.Prime, vonMangoldt n) =
      ∑ n ∈ (Finset.Ioc a (a+h)).filter Nat.Prime, Real.log n := by
    apply Finset.sum_congr rfl
    intro n hn
    exact vonMangoldt_apply_prime (Finset.mem_filter.mp hn).2
  rw [heq] at hh
  exact hh.symm

/-- Direct weighted-to-unweighted discrepancy inequality on integer windows.
The nonprime contribution is bounded separately by `nonprime_window_weight_bound`. -/
theorem prime_discrepancy_le_mangoldt (a h : ℕ) (ha : 2 ≤ a) :
    |primeWindowCount a h - (h:ℝ)/Real.log a| * Real.log a ≤
      |mangoldtWindow a h-(h:ℝ)| + nonprimeWindowWeight a h + (h:ℝ)^2/(a:ℝ) := by
  have ha1 : 1 ≤ a := by omega
  have hlog : 0 < Real.log a := Real.log_pos (by exact_mod_cast ha)
  have hlogne : Real.log a ≠ 0 := ne_of_gt hlog
  have hv := weighted_prime_window_variation a h ha1
  have hvabs : |logPrimeWindow a h - primeWindowCount a h*Real.log a| ≤ (h:ℝ)^2/(a:ℝ) := by
    rw [abs_of_nonneg hv.1]
    exact hv.2
  have hn : 0 ≤ nonprimeWindowWeight a h := by
    unfold nonprimeWindowWeight
    exact Finset.sum_nonneg (fun _ _ => vonMangoldt_nonneg)
  have hs := mangoldt_window_split a h
  have hid : |primeWindowCount a h - (h:ℝ)/Real.log a| * Real.log a =
      |primeWindowCount a h*Real.log a-(h:ℝ)| := by
    calc
      _ = |(primeWindowCount a h - (h:ℝ)/Real.log a) * Real.log a| := by rw [abs_mul, abs_of_pos hlog]
      _ = _ := by congr 1; field_simp
  rw [hid]
  have heq : primeWindowCount a h*Real.log a-(h:ℝ) =
      (mangoldtWindow a h-(h:ℝ)) - nonprimeWindowWeight a h -
        (logPrimeWindow a h - primeWindowCount a h*Real.log a) := by linarith
  rw [heq]
  calc
    _ ≤ |(mangoldtWindow a h-(h:ℝ)) - nonprimeWindowWeight a h| +
        |logPrimeWindow a h-primeWindowCount a h*Real.log a| := abs_sub _ _
    _ ≤ (|mangoldtWindow a h-(h:ℝ)| + |nonprimeWindowWeight a h|) +
        |logPrimeWindow a h-primeWindowCount a h*Real.log a| := by gcongr; exact abs_sub _ _
    _ ≤ _ := by rw [abs_of_nonneg hn]; linarith

#print axioms mangoldt_window_split
#print axioms prime_discrepancy_le_mangoldt
end FermatRank
