module
public import CompleteShiftEndpoint
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
@[expose] public section

/-!
# Truncating progression windows at real endpoints

The normalization constant of the logarithmic integral is arbitrary.
Only its increments enter the coverage proof.
-/

namespace PrimeShifts
open Finset Real MeasureTheory

noncomputable def progressionMain (w : ℕ) (B x : ℝ) : ℝ :=
  (B + ∫ t in (2:ℝ)..x, 1 / log t) / w.totient

private theorem log_integrable_on {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun t => 1 / log t) volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le hab]
  apply continuousOn_const.div
  · exact continuousOn_id.log (fun x hx => ne_of_gt (by change 0 < x; linarith [hx.1]))
  · intro x hx
    exact (log_pos (by linarith [hx.1] : 1 < x)).ne'

/-- The exact lower slope used in (2.5), and a coarse upper slope for
moving the single real endpoint to its integer part. -/
theorem progressionMain_bounds (w : ℕ) (B X a b : ℝ)
    (ha : 2 ≤ a) (hab : a ≤ b) (hb : b ≤ 2*X) :
    (b-a) / log (2*X) / w.totient ≤ progressionMain w B b - progressionMain w B a ∧
    progressionMain w B b - progressionMain w B a ≤ (b-a) / log 2 / w.totient := by
  have h := log_integrable_on ha hab
  have he : progressionMain w B b - progressionMain w B a =
      (∫ t in a..b, 1 / log t) / w.totient := by
    unfold progressionMain
    rw [← sub_div, ← intervalIntegral.integral_add_adjacent_intervals
      (log_integrable_on le_rfl ha) h]
    ring
  rw [he]
  constructor
  · apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    have hl : (∫ _t in a..b, 1 / log (2*X)) ≤ ∫ t in a..b, 1 / log t := by
      apply intervalIntegral.integral_mono_on hab intervalIntegrable_const h
      intro t ht
      exact one_div_le_one_div_of_le (log_pos (by linarith [ht.1]))
        (log_le_log (by linarith [ht.1]) (ht.2.trans hb))
    simpa only [intervalIntegral.integral_const, smul_eq_mul,mul_one_div] using hl
  · apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    have hu : (∫ t in a..b, 1 / log t) ≤ ∫ _t in a..b, 1 / log 2 := by
      apply intervalIntegral.integral_mono_on hab h intervalIntegrable_const
      intro t ht
      exact one_div_le_one_div_of_le (log_pos (by norm_num))
        (log_le_log (by norm_num) (ha.trans ht.1))
    simpa only [intervalIntegral.integral_const, smul_eq_mul,mul_one_div] using hu

/-- A uniform bound for real endpoints on [X,2X] suffices also at floor X. -/
theorem progressionMain_floor_endpoint (X B E : ℝ) (w n x : ℕ)
    (hX : 2 ≤ X) (hx : ⌊X⌋₊ ≤ x) (hx' : (x:ℝ) ≤ 2*X)
    (herr : ∀ z : ℝ, X ≤ z → z ≤ 2*X →
      |(primeClassPrefix w n ⌊z⌋₊:ℝ) - progressionMain w B z| ≤ E) :
    |(primeClassPrefix w n x:ℝ) - progressionMain w B x| ≤
      E + 1 / log 2 / w.totient := by
  have hxl : 2 ≤ (x:ℝ) := by
    have ht : 2 ≤ ⌊X⌋₊ := Nat.le_floor (by simpa using hX)
    exact_mod_cast ht.trans hx
  have htop := max_le (show X ≤ 2*X by linarith) hx'
  have hfloor : ⌊max X (x:ℝ)⌋₊ = x := by
    rcases le_total X (x:ℝ) with h | h
    · rw [max_eq_right h, Nat.floor_natCast]
    · rw [max_eq_left h]
      exact le_antisymm hx (Nat.le_floor h)
  have hu := herr _ (le_max_left _ _) htop
  rw [hfloor] at hu
  have hd := progressionMain_bounds w B X x _ hxl (le_max_right _ _) htop
  have hg : 0 ≤ progressionMain w B (max X (x:ℝ)) - progressionMain w B x := by
    apply le_trans _ hd.1
    have h₂ : 0 < log (2*X) := log_pos (by linarith)
    exact div_nonneg (div_nonneg (sub_nonneg.mpr (le_max_right _ _)) h₂.le)
      (Nat.cast_nonneg _)
  have hgap : max X (x:ℝ) - x ≤ 1 := by
    have he := Nat.lt_floor_add_one X
    have hle := (Nat.cast_le (α := ℝ)).mpr hx
    exact sub_le_iff_le_add.mpr (max_le (by linarith) (by linarith))
  refine (abs_sub_le _ (progressionMain w B (max X (x:ℝ))) _).trans (add_le_add hu ?_)
  rw [abs_of_nonneg hg]
  exact hd.2.trans (div_le_div_of_nonneg_right
    (div_le_div_of_nonneg_right hgap (log_pos (by norm_num : (1:ℝ)<2)).le)
    (Nat.cast_nonneg _))

end PrimeShifts
