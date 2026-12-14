module
public import FermatPrimeDiscrepancyBound
@[expose] public section
namespace FermatRank
open Finset Real ArithmeticFunction
open scoped ArithmeticFunction.vonMangoldt BigOperators

/-- The actual von Mangoldt sum on a real-start window of integer length. -/
noncomputable def continuousMangoldtWindow (x : ℝ) (t : ℕ) : ℝ :=
  ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x+(t:ℝ)⌋₊, vonMangoldt n

/-- The integer-length von Mangoldt sum is constant between integer starts. -/
theorem continuous_mangoldt_eq_integer (a t : ℕ) (x : ℝ)
    (hax : (a:ℝ) ≤ x) (hxa : x < (a:ℝ)+1) :
    continuousMangoldtWindow x t = mangoldtWindow a t := by
  have hx0 : 0 ≤ x := (Nat.cast_nonneg a).trans hax
  have hf : ⌊x⌋₊ = a := (Nat.floor_eq_iff hx0).2 ⟨hax,hxa⟩
  have hft : ⌊x+(t:ℝ)⌋₊ = a+t := by rw [Nat.floor_add_natCast hx0, hf]
  simp only [continuousMangoldtWindow, mangoldtWindow, hf, hft]

/-- Pointwise continuous-start transfer; all non-prime and logarithmic
variation costs are visible. -/
theorem continuous_prime_discrepancy_le_mangoldt (a t : ℕ) (x : ℝ)
    (ha : Real.exp 1 ≤ (a:ℝ)) (hax : (a:ℝ) ≤ x) (hxa : x < (a:ℝ)+1) :
    |continuousPrimeWindow x t - (t:ℝ)/Real.log x| * Real.log a ≤
      |continuousMangoldtWindow x t-(t:ℝ)| + nonprimeWindowWeight a t +
        (t:ℝ)^2/(a:ℝ) + ((t:ℝ)/(a:ℝ))*Real.log a := by
  have ha2 : 2 ≤ a := by
    have he := Real.add_one_le_exp 1
    have hr : (2:ℝ) ≤ a := by linarith
    exact_mod_cast hr
  have hlog : 0 ≤ Real.log a := (Real.log_pos (by exact_mod_cast ha2)).le
  have h := reciprocal_log_unit_interval (a:ℝ) x ha hax hxa.le
  have hmul : |(t:ℝ)*((Real.log a)⁻¹-(Real.log x)⁻¹)| ≤ (t:ℝ)/(a:ℝ) := by
    rw [abs_mul,abs_of_nonneg (show (0:ℝ) ≤ t from Nat.cast_nonneg t)]
    calc
      _ ≤ (t:ℝ)*(1/(a:ℝ)) := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg t)
      _ = _ := by ring
  have hpoint : |primeWindowCount a t-(t:ℝ)/Real.log x| ≤
      |primeWindowCount a t-(t:ℝ)/Real.log a|+(t:ℝ)/(a:ℝ) := by
    calc
      _ = |(primeWindowCount a t-(t:ℝ)/Real.log a) +
          (t:ℝ)*((Real.log a)⁻¹-(Real.log x)⁻¹)| := by congr 1 <;> simp only [div_eq_mul_inv] <;> ring
      _ ≤ |primeWindowCount a t-(t:ℝ)/Real.log a| +
          |(t:ℝ)*((Real.log a)⁻¹-(Real.log x)⁻¹)| := abs_add_le _ _
      _ ≤ _ := add_le_add (le_refl _) hmul
  have hpoint' := mul_le_mul_of_nonneg_right hpoint hlog
  have hint := prime_discrepancy_le_mangoldt a t ha2
  rw [continuous_window_eq_integer a t x hax hxa,
    continuous_mangoldt_eq_integer a t x hax hxa]
  nlinarith

#print axioms continuous_mangoldt_eq_integer
#print axioms continuous_prime_discrepancy_le_mangoldt
end FermatRank
