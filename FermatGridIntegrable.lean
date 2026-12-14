module
public import FermatGridIntegralBad
@[expose] public section
namespace FermatRank
open MeasureTheory Set intervalIntegral
open scoped Interval BigOperators

/-- The continuous-start squared discrepancy is integrable on each grid
cell away from zero. The prime-count jump at the right endpoint is null. -/
theorem continuous_window_sq_integrable (p t : ℕ)
    (hp : Real.exp 1 ≤ (p:ℝ)) :
    IntervalIntegrable (fun x : ℝ =>
      |continuousPrimeWindow x t - (t:ℝ)/Real.log x|^2)
        volume (p:ℝ) ((p:ℝ)+1) := by
  let g : ℝ → ℝ := fun x => |primeWindowCount p t - (t:ℝ)/Real.log x|^2
  have hab : (p:ℝ) ≤ (p:ℝ)+1 := by linarith
  have hcont : ContinuousOn g (Icc (p:ℝ) ((p:ℝ)+1)) := by
    intro x hx
    have hxexp : Real.exp 1 ≤ x := hp.trans hx.1
    have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hxexp
    have hlog : 1 ≤ Real.log x := by
      have h := Real.log_le_log (Real.exp_pos 1) hxexp
      simpa only [Real.log_exp] using h
    have hlogne : Real.log x ≠ 0 := by linarith
    have hc : ContinuousAt g x := by
      dsimp [g]
      exact ((continuousAt_const.sub (continuousAt_const.div
        (Real.continuousAt_log (ne_of_gt hxpos)) hlogne)).abs).pow 2
    exact hc.continuousWithinAt
  have hg : IntervalIntegrable g volume (p:ℝ) ((p:ℝ)+1) :=
    hcont.intervalIntegrable_of_Icc hab
  apply hg.congr_uIoo
  intro x hx
  have hx' : x ∈ Ioo (p:ℝ) ((p:ℝ)+1) := by simpa [uIoo_of_le hab] using hx
  dsimp [g]
  rw [continuous_window_eq_integer p t x hx'.1.le hx'.2]

/-- The grid exception transfer needs no separate local integrability input. -/
theorem grid_bad_sq_le_continuous_integrable (ℓ t : ℕ) (δ : ℝ) (hδ : 0 ≤ δ)
    (hNM : ⌈((2:ℝ)^((ℓ:ℝ)/2))/2⌉₊ ≤ ⌊(2:ℝ)^((ℓ:ℝ)/2)⌋₊+1)
    (hN : Real.exp 1 ≤ (⌈((2:ℝ)^((ℓ:ℝ)/2))/2⌉₊:ℝ)) :
    ((sourceGridBadStarts ℓ t δ).card:ℝ)*δ^2 ≤
      2 * (∫ x in (⌈((2:ℝ)^((ℓ:ℝ)/2))/2⌉₊:ℝ)..((⌊(2:ℝ)^((ℓ:ℝ)/2)⌋₊+1:ℕ):ℝ),
        |continuousPrimeWindow x t - (t:ℝ)/Real.log x|^2) +
      2 * (∑ p ∈ Finset.Ico ⌈((2:ℝ)^((ℓ:ℝ)/2))/2⌉₊ (⌊(2:ℝ)^((ℓ:ℝ)/2)⌋₊+1), ((t:ℝ)/(p:ℝ))^2) := by
  apply grid_bad_sq_le_continuous ℓ t δ hδ hNM hN
  intro p hp
  exact continuous_window_sq_integrable p t (hN.trans (Nat.cast_le.mpr (Finset.mem_Ico.mp hp).1))

#print axioms continuous_window_sq_integrable
#print axioms grid_bad_sq_le_continuous_integrable
end FermatRank
