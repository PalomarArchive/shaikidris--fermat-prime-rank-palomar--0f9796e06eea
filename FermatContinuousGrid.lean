module
public import FermatGridPointwise
public import FermatPrimeWindowIdentity
@[expose] public section
namespace FermatRank

/-- The real-start half-open prime-window count, with integer length. -/
noncomputable def continuousPrimeWindow (x : ℝ) (t : ℕ) : ℝ :=
  (Nat.primeCounting ⌊x + (t:ℝ)⌋₊ : ℝ) - (Nat.primeCounting ⌊x⌋₊ : ℝ)

/-- No prime-count jumps occur between two successive integer starts when
both endpoints are shifted by the same integer length. -/
theorem continuous_window_eq_integer (p t : ℕ) (x : ℝ)
    (hpx : (p:ℝ) ≤ x) (hxp : x < (p:ℝ)+1) :
    continuousPrimeWindow x t = primeWindowCount p t := by
  have hx0 : 0 ≤ x := le_trans (Nat.cast_nonneg p) hpx
  have hf : ⌊x⌋₊ = p := (Nat.floor_eq_iff hx0).2 ⟨hpx,hxp⟩
  have hft : ⌊x + (t:ℝ)⌋₊ = p+t := by
    rw [Nat.floor_add_natCast hx0, hf]
  rw [continuousPrimeWindow, hf, hft, prime_window_count_eq_real_difference]

/-- Pointwise comparison of the actual integer grid discrepancy to the
continuous-start discrepancy. -/
theorem grid_error_le_continuous (p t : ℕ) (x : ℝ)
    (hp : Real.exp 1 ≤ (p:ℝ))
    (hpx : (p:ℝ) ≤ x) (hxp : x < (p:ℝ)+1) :
    |primeWindowCount p t - (t:ℝ)/Real.log p| ≤
      |continuousPrimeWindow x t - (t:ℝ)/Real.log x| + (t:ℝ)/(p:ℝ) := by
  have h := unit_interval_window_error (p:ℝ) x (primeWindowCount p t) (t:ℝ) hp hpx hxp.le
  rw [continuous_window_eq_integer p t x hpx hxp]
  simpa only [abs_of_nonneg (show (0:ℝ) ≤ (t:ℝ) from Nat.cast_nonneg t)] using h

#print axioms continuous_window_eq_integer
#print axioms grid_error_le_continuous
end FermatRank
