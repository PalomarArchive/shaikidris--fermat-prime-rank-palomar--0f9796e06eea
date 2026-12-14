module
public import FermatContinuousGrid
@[expose] public section
namespace FermatRank
open MeasureTheory Set intervalIntegral
open scoped Interval

/-- Integrating the actual pointwise grid comparison over one unit interval. -/
theorem grid_error_sq_le_unit_integral (p t : ℕ)
    (hp : Real.exp 1 ≤ (p:ℝ))
    (hi : IntervalIntegrable (fun x : ℝ =>
      |continuousPrimeWindow x t - (t:ℝ)/Real.log x|^2)
        volume (p:ℝ) ((p:ℝ)+1)) :
    |primeWindowCount p t - (t:ℝ)/Real.log p|^2 ≤
      2 * (∫ x in (p:ℝ)..((p:ℝ)+1),
        |continuousPrimeWindow x t - (t:ℝ)/Real.log x|^2) + 2*((t:ℝ)/(p:ℝ))^2 := by
  let A : ℝ := |primeWindowCount p t - (t:ℝ)/Real.log p|^2
  let B : ℝ := 2*((t:ℝ)/(p:ℝ))^2
  let f : ℝ → ℝ := fun x => |continuousPrimeWindow x t - (t:ℝ)/Real.log x|^2
  have hf : IntervalIntegrable (fun x => 2*f x+B) volume (p:ℝ) ((p:ℝ)+1) :=
    (hi.const_mul 2).add intervalIntegrable_const
  have hle : ∀ x ∈ Ioo (p:ℝ) ((p:ℝ)+1), A ≤ 2*f x+B := by
    intro x hx
    have h := grid_error_le_continuous p t x hp hx.1.le hx.2
    have hp0 : 0 ≤ (t:ℝ)/(p:ℝ) := div_nonneg (Nat.cast_nonneg t) (Nat.cast_nonneg p)
    have hpos := abs_nonneg (continuousPrimeWindow x t - (t:ℝ)/Real.log x)
    have hsq := (sq_le_sq₀ (abs_nonneg (primeWindowCount p t - (t:ℝ)/Real.log p))
      (add_nonneg hpos hp0)).2 h
    dsimp [A, B, f]
    nlinarith [sq_nonneg (|continuousPrimeWindow x t - (t:ℝ)/Real.log x| - (t:ℝ)/(p:ℝ))]
  have h := intervalIntegral.integral_mono_on_of_le_Ioo (show (p:ℝ) ≤ (p:ℝ)+1 by linarith)
    intervalIntegrable_const hf hle
  rw [intervalIntegral.integral_add (hi.const_mul 2) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const] at h
  simpa [A, B, f] using h

#print axioms grid_error_sq_le_unit_integral
end FermatRank
