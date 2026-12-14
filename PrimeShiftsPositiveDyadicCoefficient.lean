module
public import PrimeShiftsPositiveFraction
public import PNTDyadic
@[expose] public section

/-!
# Unconditional positive shifts on a dyadic block

Compute the normalized supply at both endpoints. Using only a fixed
lower count loses the coefficient one in the positive-shift bound.
-/

namespace PrimeShifts
open Filter Asymptotics
open scoped Topology

/-- The number of primes in the real block (X,2X] is asymptotic to X/log X. -/
theorem dyadic_block_normalized_count :
    Tendsto (fun X : ℝ => ((primesInBlock X X).card : ℝ) * Real.log X / X) atTop (𝓝 1) := by
  have hpnt : Tendsto (fun X : ℝ =>
      (Nat.primeCounting ⌊X⌋₊ : ℝ) / (X / Real.log X)) atTop (𝓝 1) := by
    apply (isEquivalent_iff_tendsto_one ?_).mp pi_alt'
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with X hx
    exact div_ne_zero (ne_of_gt (by linarith)) (ne_of_gt (Real.log_pos hx))
  have hdouble : Tendsto (fun X : ℝ => X + X) atTop atTop :=
    tendsto_id.atTop_add_atTop tendsto_id
  have hsmall : Tendsto (fun X : ℝ => Real.log 2 / Real.log X) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  have hratio : Tendsto (fun X : ℝ => 2 / (1 + Real.log 2 / Real.log X)) atTop (𝓝 2) := by
    simpa only [add_zero, div_one, Pi.div_def, Pi.add_def] using
      (tendsto_const_nhds (x := (2 : ℝ))).div
      ((tendsto_const_nhds (x := (1 : ℝ))).add hsmall) (by norm_num)
  have ht := ((hpnt.comp hdouble).mul hratio).sub hpnt
  rw [show (1 : ℝ) * 2 - 1 = 1 by norm_num] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with X hx
  have hX : 0 < X := by linarith
  have hL := Real.log_pos hx
  have hsum : 0 < Real.log 2 + Real.log X := add_pos (Real.log_pos (by norm_num)) hL
  have hm := Nat.monotone_primeCounting (Nat.floor_mono (show X ≤ X + X by linarith))
  simp only [Function.comp_apply, card_primesInBlock X X hX.le, Nat.cast_sub hm]
  rw [← two_mul X, Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hX.ne']
  have hne : 1 + Real.log 2 / Real.log X ≠ 0 := by positivity
  field_simp
  ring

/-- The positive-shift upper coefficient of Theorem 1 at λ = 1, without a
prime-count hypothesis. The target of each successful shift is in (X,2X]. -/
theorem positive_dyadic_fraction_coefficient (c η : ℝ) (D : ℝ → ℝ)
    (hc0 : 0 ≤ c) (hc1 : c < 1) (hη : 0 < η)
    (hupper : ∀ᶠ X : ℝ in atTop, D X ≤ X)
    (hD : Tendsto (fun X : ℝ => D X / Real.log X) atTop atTop) :
    ∀ᶠ X : ℝ in atTop, ∃ H : Finset ℤ, (AdmissibleShifts (D X) H ∧ ∀ j ∈ H, 0 < j) ∧
      c * ((primesInBlock X X).card : ℝ) ≤ (coveredPrimesInBlock X X H).card ∧
      (H.card : ℝ) ≤
        (Real.exp (-Real.eulerMascheroniConstant) * c / (1 - c) + η) *
          Real.log X / Real.log (Real.log (D X / Real.log X)) := by
  have hquant : ∀ a : ℝ, 0 < a → a < 1 →
      ∀ᶠ X : ℝ in atTop, a * X ^ (1 : ℝ) ≤
        ((primesInBlock X (X ^ (1 : ℝ))).card : ℝ) * Real.log X := by
    intro a _ ha
    filter_upwards [dyadic_block_normalized_count.eventually (lt_mem_nhds ha),
      eventually_gt_atTop (0 : ℝ)] with X hb hX
    simp only [Real.rpow_one]
    exact ((lt_div_iff₀ hX).mp hb).le
  simpa only [Real.rpow_one, one_mul] using
    positive_inBlock_fraction_coefficient 1 c 1 η D (by norm_num) le_rfl hc0 hc1
      (by norm_num) hη hquant (by simpa only [Real.rpow_one] using hupper) hD

end PrimeShifts
