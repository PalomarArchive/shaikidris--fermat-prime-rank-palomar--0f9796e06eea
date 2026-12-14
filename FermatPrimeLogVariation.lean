module
public import FermatPrimePowerWindow
@[expose] public section
namespace FermatRank
open Finset Real
open scoped BigOperators

/-- Logarithms vary by at most `h/a` across `(a,a+h]`. -/
theorem log_window_variation (a h n : ℕ) (ha : 1 ≤ a)
    (han : a < n) (hnh : n ≤ a+h) :
    0 ≤ Real.log n-Real.log a ∧ Real.log n-Real.log a ≤ (h:ℝ)/(a:ℝ) := by
  have ha0 : (0:ℝ) < a := by exact_mod_cast (show 0 < a by omega)
  have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hle : (a:ℝ) ≤ n := by exact_mod_cast (show a ≤ n by omega)
  have hu : (n:ℝ) ≤ (a:ℝ)+(h:ℝ) := by exact_mod_cast hnh
  have hlog : Real.log a ≤ Real.log n := Real.log_le_log ha0 hle
  have hd := Real.log_le_sub_one_of_pos (div_pos hn0 ha0)
  rw [Real.log_div (ne_of_gt hn0) (ne_of_gt ha0)] at hd
  have hdiv : (n:ℝ)/(a:ℝ) ≤ ((a:ℝ)+(h:ℝ))/(a:ℝ) := div_le_div_of_nonneg_right hu ha0.le
  have hid : ((a:ℝ)+(h:ℝ))/(a:ℝ) = 1+(h:ℝ)/(a:ℝ) := by field_simp
  rw [hid] at hdiv
  constructor <;> linarith

/-- Weighted prime count in an integer window. -/
noncomputable def logPrimeWindow (a h : ℕ) : ℝ :=
  ∑ n ∈ (Finset.Ioc a (a+h)).filter Nat.Prime, Real.log n

/-- Replacing each prime's logarithm by the left-endpoint logarithm costs at
most `h²/a`; this uses only the window length, with no prime distribution. -/
theorem weighted_prime_window_variation (a h : ℕ) (ha : 1 ≤ a) :
    0 ≤ logPrimeWindow a h - primeWindowCount a h * Real.log a ∧
    logPrimeWindow a h - primeWindowCount a h * Real.log a ≤ (h:ℝ)^2/(a:ℝ) := by
  classical
  let S := (Finset.Ioc a (a+h)).filter Nat.Prime
  have hc : (S.card:ℝ) ≤ (h:ℝ) := by
    have hh : S.card ≤ h := by
      have hk := Finset.card_le_card (Finset.filter_subset Nat.Prime (Finset.Ioc a (a+h)))
      simpa [S] using hk
    exact_mod_cast hh
  have ha0 : (0:ℝ) < a := by exact_mod_cast (show 0 < a by omega)
  have hq0 : 0 ≤ (h:ℝ)/(a:ℝ) := div_nonneg (Nat.cast_nonneg h) ha0.le
  have hlo : ∀ n ∈ S, Real.log a ≤ Real.log n := by
    intro n hn
    have hmem := Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1
    linarith [(log_window_variation a h n ha hmem.1 hmem.2).1]
  have hup : ∀ n ∈ S, Real.log n ≤ Real.log a+(h:ℝ)/(a:ℝ) := by
    intro n hn
    have hmem := Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1
    linarith [(log_window_variation a h n ha hmem.1 hmem.2).2]
  have hl := Finset.sum_le_sum hlo
  have hu := Finset.sum_le_sum hup
  have hl' : (S.card:ℝ)*Real.log a ≤ ∑ n ∈ S, Real.log n := by simpa [nsmul_eq_mul] using hl
  have hu' : (∑ n ∈ S, Real.log n) ≤ (S.card:ℝ)*(Real.log a+(h:ℝ)/(a:ℝ)) := by simpa [nsmul_eq_mul, mul_add] using hu
  have hm := mul_le_mul_of_nonneg_right hc hq0
  have hp : primeWindowCount a h = (S.card:ℝ) := by simpa [S] using prime_window_count_eq_primes_in_Ioc a h
  have hid : (h:ℝ)*((h:ℝ)/(a:ℝ)) = (h:ℝ)^2/(a:ℝ) := by ring
  dsimp [logPrimeWindow]
  change 0 ≤ (∑ n ∈ S, Real.log n) - primeWindowCount a h*Real.log a ∧ _
  rw [hp]
  constructor
  · linarith
  · rw [←hid]
    nlinarith

#print axioms log_window_variation
#print axioms weighted_prime_window_variation
end FermatRank
