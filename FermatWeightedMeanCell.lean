module
public import FermatContinuousMangoldt
@[expose] public section
namespace FermatRank
open Finset Real ArithmeticFunction MeasureTheory Set intervalIntegral
open scoped ArithmeticFunction.vonMangoldt BigOperators Interval

/-- The continuous von Mangoldt discrepancy is constant in the open grid cell. -/
theorem continuous_mangoldt_sq_integrable (a t : ℕ) :
    IntervalIntegrable (fun x : ℝ => |continuousMangoldtWindow x t-(t:ℝ)|^2)
      volume (a:ℝ) ((a:ℝ)+1) := by
  have hab : (a:ℝ) ≤ (a:ℝ)+1 := by linarith
  apply (intervalIntegrable_const : IntervalIntegrable
    (fun _ : ℝ => |mangoldtWindow a t-(t:ℝ)|^2) volume (a:ℝ) ((a:ℝ)+1)).congr_uIoo
  intro x hx
  have hx' : x ∈ Ioo (a:ℝ) ((a:ℝ)+1) := by simpa [uIoo_of_le hab] using hx
  dsimp only
  rw [continuous_mangoldt_eq_integer a t x hx'.1.le hx'.2]

/-- Unit-cell mean-square transfer with an explicit uniform error budget `B`
and a positive lower bound `L` on the endpoint logarithm. -/
theorem continuous_prime_mean_cell (a t : ℕ) (L B : ℝ)
    (ha : Real.exp 1 ≤ (a:ℝ)) (hL : 0 < L) (hLa : L ≤ Real.log a)
    (hB : nonprimeWindowWeight a t + (t:ℝ)^2/(a:ℝ) + ((t:ℝ)/(a:ℝ))*Real.log a ≤ B) :
    (∫ x in (a:ℝ)..((a:ℝ)+1), |continuousPrimeWindow x t-(t:ℝ)/Real.log x|^2) ≤
      (2/L^2)*(∫ x in (a:ℝ)..((a:ℝ)+1), |continuousMangoldtWindow x t-(t:ℝ)|^2) +
      2*(B/L)^2 := by
  let f : ℝ → ℝ := fun x => |continuousPrimeWindow x t-(t:ℝ)/Real.log x|^2
  let g : ℝ → ℝ := fun x => |continuousMangoldtWindow x t-(t:ℝ)|^2
  have hf : IntervalIntegrable f volume (a:ℝ) ((a:ℝ)+1) := continuous_window_sq_integrable a t ha
  have hg : IntervalIntegrable g volume (a:ℝ) ((a:ℝ)+1) := continuous_mangoldt_sq_integrable a t
  have hB0 : 0 ≤ B := by
    have hn : 0 ≤ nonprimeWindowWeight a t := by
      unfold nonprimeWindowWeight
      exact Finset.sum_nonneg (fun _ _ => vonMangoldt_nonneg)
    have hlog : 0 ≤ Real.log a := le_trans hL.le hLa
    have htq : 0 ≤ (t:ℝ)/(a:ℝ) := div_nonneg (Nat.cast_nonneg t) (Nat.cast_nonneg a)
    have hsq : 0 ≤ (t:ℝ)^2/(a:ℝ) := div_nonneg (sq_nonneg _) (Nat.cast_nonneg a)
    have hm := mul_nonneg htq hlog
    linarith
  have hpoint : ∀ x ∈ Ioo (a:ℝ) ((a:ℝ)+1),
      f x ≤ (2/L^2)*g x+2*(B/L)^2 := by
    intro x hx
    let u : ℝ := |continuousPrimeWindow x t-(t:ℝ)/Real.log x|
    let v : ℝ := |continuousMangoldtWindow x t-(t:ℝ)|
    have hu : 0 ≤ u := abs_nonneg _
    have hv : 0 ≤ v := abs_nonneg _
    have hp := continuous_prime_discrepancy_le_mangoldt a t x ha hx.1.le hx.2
    have hl : u*L ≤ u*Real.log a := mul_le_mul_of_nonneg_left hLa hu
    have hs : u*L ≤ v+B := by dsimp [u,v] at *; nlinarith
    have hdiv : u ≤ v/L+B/L := by
      have : u ≤ (v+B)/L := (le_div_iff₀ hL).2 (by nlinarith)
      simpa [add_div] using this
    have hdiv0 : 0 ≤ v/L+B/L := add_nonneg (div_nonneg hv hL.le) (div_nonneg hB0 hL.le)
    have hsq := (sq_le_sq₀ hu hdiv0).2 hdiv
    have hxtra := sq_nonneg (v/L-B/L)
    dsimp [f,g,u,v] at *
    have hid : 2*(|continuousMangoldtWindow x t-(t:ℝ)|/L)^2 =
        (2/L^2)*|continuousMangoldtWindow x t-(t:ℝ)|^2 := by field_simp
    rw [←hid]
    nlinarith
  have hright : IntervalIntegrable (fun x => (2/L^2)*g x+2*(B/L)^2)
      volume (a:ℝ) ((a:ℝ)+1) := (hg.const_mul _).add intervalIntegrable_const
  have h := intervalIntegral.integral_mono_on_of_le_Ioo (show (a:ℝ) ≤ (a:ℝ)+1 by linarith)
    hf hright hpoint
  rw [intervalIntegral.integral_add (hg.const_mul _) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const] at h
  simpa [f,g] using h

#print axioms continuous_mangoldt_sq_integrable
#print axioms continuous_prime_mean_cell
end FermatRank
