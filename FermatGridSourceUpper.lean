module
public import FermatGridSourceLower
@[expose] public section
namespace FermatRank
open Finset Real Filter
open scoped Classical Topology

/-- Every selected reference-grid length has an explicit square-root-scale
upper bound, including the rounded final grid step. -/
theorem chosen_reference_grid_upper_sqrt_scale (D : ℕ) (C : ℝ) (hC : 0 < C) :
    ∀ᶠ ℓ : ℕ in atTop, ∀ t : ℕ,
      let Y : ℝ := (2:ℝ)^((ℓ:ℝ)/2)
      let T := C*Real.sqrt Y/(Real.log Y)^D
      let J := Real.log (Y/Real.sqrt 2)
      let step := ⌊T*J/2⌋₊
      let L := ⌈Y/Real.sqrt 2⌉₊
      let U := ⌈Y⌉₊
      t ∈ shiftedLengthGrid (prefixCutoff ℓ L-L) (prefixCutoff ℓ U-U) step →
      (t:ℝ) ≤ (11*((ℓ:ℝ)+8)^2+C*((ℓ:ℝ)+8)/2)*Real.sqrt Y := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2le : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)
    linarith
  have hcast : Tendsto (fun ℓ : ℕ => (ℓ:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [reference_grid_spacing_growth D C hC,
    hcast.eventually_ge_atTop (1+2/Real.log 2),eventually_ge_atTop (2:ℕ)] with ℓ hg hc hℓ
  dsimp only
  intro t ht
  let Y : ℝ := (2:ℝ)^((ℓ:ℝ)/2)
  let r := Real.sqrt Y
  let z := Real.log Y
  let J := Real.log (Y/Real.sqrt 2)
  let T := C*r/z^D
  let step : ℕ := ⌊T*J/2⌋₊
  let L : ℕ := ⌈Y/Real.sqrt 2⌉₊
  let U : ℕ := ⌈Y⌉₊
  let lo := prefixCutoff ℓ L-L
  let hi := prefixCutoff ℓ U-U
  let a : ℝ := (ℓ:ℝ)+8
  have hY : 0 < Y := by dsimp [Y]; positivity
  have hr : 0 < r := Real.sqrt_pos.mpr hY
  have hlogY : z = ((ℓ:ℝ)/2)*Real.log 2 := by dsimp [z,Y]; rw [Real.log_rpow (by norm_num)]
  have hℓpos : (0:ℝ) < ℓ := by exact_mod_cast (show 0 < ℓ by omega)
  have hz1 : 1 ≤ z := by
    rw [hlogY]
    have hc' := (div_le_iff₀ hlog2).mp (show 2/Real.log 2 ≤ (ℓ:ℝ)-1 by linarith)
    nlinarith
  have hza : z ≤ a := by
    have hh := mul_le_mul_of_nonneg_left hlog2le hℓpos.le
    dsimp [a]
    rw [hlogY]
    nlinarith
  have hJ : 0 ≤ J := (reference_cohort_left_log_pos ℓ (by omega)).le
  have hJz : J ≤ z := by
    dsimp [J,z]
    rw [Real.log_div (ne_of_gt hY) (ne_of_gt (show (0:ℝ)<Real.sqrt 2 by positivity))]
    have hh : 0 ≤ Real.log (Real.sqrt 2) := Real.log_nonneg (Real.one_le_sqrt.mpr (by norm_num))
    linarith
  have hpow : 1 ≤ z^D := one_le_pow₀ hz1
  have hT : T ≤ C*r := div_le_self (mul_nonneg hC.le hr.le) hpow
  have hT0 : 0 ≤ T := by dsimp [T]; positivity
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hjbound : J ≤ a := hJz.trans hza
  have hstep : (step:ℝ) ≤ C*r*a/2 := by
    have hh : (step:ℝ) ≤ T*J/2 := Nat.floor_le (by positivity)
    have hm := mul_le_mul hT hjbound hJ (mul_nonneg hC.le hr.le)
    linarith
  have hLle : L ≤ U := by
    dsimp [L,U]
    apply Nat.ceil_mono
    exact div_le_self hY.le (Real.one_le_sqrt.mpr (by norm_num))
  have hlohi : lo ≤ hi := prefix_length_monotone ℓ hLle
  have ht' : t ∈ shiftedLengthGrid lo hi step := ht
  have htu := shifted_grid_upper lo hi step t hlohi ht'
  have htcast : (t:ℝ) ≤ (hi:ℝ)+(step:ℝ) := by exact_mod_cast htu
  have hhi : (hi:ℝ) ≤ 11*a^2*r := by simpa [hi,U,a,r,Y] using reference_grid_upper_sqrt_scale ℓ
  change (t:ℝ) ≤ (11*a^2+C*a/2)*r
  nlinarith

#print axioms chosen_reference_grid_upper_sqrt_scale
end FermatRank
