module
public import FermatGridSourceUpper
@[expose] public section
namespace FermatRank
open Finset Real Filter Asymptotics
open scoped Classical Topology

/-- The chosen grid lies below a three-quarter power of the dyadic base;
this has a fixed margin below the source theorem's upper exponent. -/
theorem chosen_reference_grid_upper_three_quarters (D : ℕ) (C : ℝ) (hC : 0 < C) :
    ∀ᶠ ℓ : ℕ in atTop, ∀ t : ℕ,
      let Y : ℝ := (2:ℝ)^((ℓ:ℝ)/2)
      let T := C*Real.sqrt Y/(Real.log Y)^D
      let J := Real.log (Y/Real.sqrt 2)
      let step := ⌊T*J/2⌋₊
      let L := ⌈Y/Real.sqrt 2⌉₊
      let U := ⌈Y⌉₊
      t ∈ shiftedLengthGrid (prefixCutoff ℓ L-L) (prefixCutoff ℓ U-U) step →
      (t:ℝ) ≤ (Y/2)^((3:ℝ)/4) := by
  let Q : ℝ := 12/Real.log 2
  let K : ℝ := 2*(11+C/2)*Q^2
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have hK : 0 < K := by dsimp [K]; positivity
  have hY : Tendsto (fun ℓ : ℕ => (2:ℝ)^((ℓ:ℝ)/2)) atTop atTop := by
    have h : Tendsto (fun x : ℝ => (2:ℝ)^(x/2)) atTop atTop :=
      (tendsto_rpow_atTop_of_base_gt_one (2:ℝ) (by norm_num)).comp
        (tendsto_id.atTop_div_const (by norm_num : (0:ℝ)<2))
    exact h.comp tendsto_natCast_atTop_atTop
  have hX : Tendsto (fun ℓ : ℕ => (2:ℝ)^((ℓ:ℝ)/2)/2) atTop atTop :=
    hY.atTop_div_const (by norm_num)
  have hlim : Tendsto (fun x : ℝ => (Real.log x)^2/x^((1:ℝ)/4)) atTop (𝓝 0) := by
    have hh := (isLittleO_log_rpow_rpow_atTop (2:ℝ) (by norm_num : (0:ℝ)<1/4)).tendsto_div_nhds_zero
    refine hh.congr' ?_
    filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
    change (Real.log x)^((2:ℕ):ℝ)/x^((1:ℝ)/4) = (Real.log x)^2/x^((1:ℝ)/4)
    rw [Real.rpow_natCast]
  have hsmall := (hlim.comp hX).eventually (Metric.ball_mem_nhds 0 (inv_pos.mpr hK))
  filter_upwards [chosen_reference_grid_upper_sqrt_scale D C hC,hsmall,
    hX.eventually_ge_atTop 16,eventually_ge_atTop (4:ℕ)] with ℓ hu hs hX16 hℓ
  dsimp only
  intro t ht
  let Y : ℝ := (2:ℝ)^((ℓ:ℝ)/2)
  let X : ℝ := Y/2
  let a : ℝ := (ℓ:ℝ)+8
  let v : ℝ := Real.sqrt X
  have hXbound : 16 ≤ X := hX16
  have hXpos : 0 < X := by linarith
  have hlogX : 0 < Real.log X := Real.log_pos (by linarith)
  have hℓ4 : (4:ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have ha1 : 1 ≤ a := by dsimp [a]; linarith
  have hlogform : Real.log X = (((ℓ:ℝ)/2)-1)*Real.log 2 := by
    dsimp [X,Y]
    rw [Real.log_div (ne_of_gt (by positivity)) (by norm_num), Real.log_rpow (by norm_num)]
    ring
  have halog : a ≤ Q*Real.log X := by
    dsimp [a,Q]
    rw [hlogform]
    have hn : Real.log 2 ≠ 0 := ne_of_gt hlog2
    field_simp
    nlinarith
  have ha2 : a^2 ≤ Q^2*(Real.log X)^2 := by
    have h := pow_le_pow_left₀ ha halog 2
    simpa only [mul_pow] using h
  have hq : 0 < X^((1:ℝ)/4) := Real.rpow_pos_of_pos hXpos _
  have hs' : (Real.log X)^2/X^((1:ℝ)/4) < 1/K := by
    simp only [Metric.mem_ball, Real.dist_eq, sub_zero, Function.comp_apply] at hs
    change |(Real.log X)^2/X^((1:ℝ)/4)| < K⁻¹ at hs
    rw [abs_of_nonneg (div_nonneg (sq_nonneg _) hq.le)] at hs
    simpa only [one_div] using hs
  have hdom : K*(Real.log X)^2 ≤ X^((1:ℝ)/4) := by
    have hh := (div_lt_iff₀ hq).mp hs'
    have hh' := mul_lt_mul_of_pos_left hh hK
    have he : K*(1/K*X^((1:ℝ)/4)) = X^((1:ℝ)/4) := by field_simp
    rw [he] at hh'
    exact hh'.le
  have hv : 0 < v := Real.sqrt_pos.mpr hXpos
  have hysqrt : Real.sqrt Y ≤ 2*v := by
    apply (Real.sqrt_le_iff).2
    refine ⟨by positivity,?_⟩
    have hv2 := Real.sq_sqrt hXpos.le
    dsimp [v,X] at *
    nlinarith
  have ha2ge : a ≤ a^2 := by nlinarith
  have hcoeff : 11*a^2+C*a/2 ≤ (11+C/2)*a^2 := by nlinarith
  have hfactor : 2*(11*a^2+C*a/2) ≤ K*(Real.log X)^2 := by
    have hm := mul_le_mul_of_nonneg_left ha2 (show 0 ≤ 2*(11+C/2) by positivity)
    dsimp [K] at *
    nlinarith
  have hpoly : 2*(11*a^2+C*a/2) ≤ X^((1:ℝ)/4) := hfactor.trans hdom
  have hpower : X^((3:ℝ)/4) = X^((1:ℝ)/4)*v := by
    dsimp [v]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hXpos]
    norm_num
  have ht' := hu t ht
  change (t:ℝ) ≤ (11*a^2+C*a/2)*Real.sqrt Y at ht'
  have hcoeff0 : 0 ≤ 11*a^2+C*a/2 := by positivity
  have h1 := mul_le_mul_of_nonneg_left hysqrt hcoeff0
  have h2 := mul_le_mul_of_nonneg_right hpoly hv.le
  rw [hpower]
  nlinarith

/-- The selected grid eventually lies in the length range of
Guth--Maynard Corollary 1.4 with epsilon 1/15 and base Y/2. -/
theorem chosen_reference_grid_source_length_range (D : ℕ) (C : ℝ) (hC : 0 < C) :
    ∀ᶠ ℓ : ℕ in atTop, ∀ t : ℕ,
      let Y : ℝ := (2:ℝ)^((ℓ:ℝ)/2)
      let T := C*Real.sqrt Y/(Real.log Y)^D
      let J := Real.log (Y/Real.sqrt 2)
      let step := ⌊T*J/2⌋₊
      let L := ⌈Y/Real.sqrt 2⌉₊
      let U := ⌈Y⌉₊
      t ∈ shiftedLengthGrid (prefixCutoff ℓ L-L) (prefixCutoff ℓ U-U) step →
      (Y/2)^((2:ℝ)/15+1/15) ≤ (t:ℝ) ∧ (t:ℝ) ≤ (Y/2)^((99:ℝ)/100) := by
  have hY : Tendsto (fun ℓ : ℕ => (2:ℝ)^((ℓ:ℝ)/2)) atTop atTop := by
    have h : Tendsto (fun x : ℝ => (2:ℝ)^(x/2)) atTop atTop :=
      (tendsto_rpow_atTop_of_base_gt_one (2:ℝ) (by norm_num)).comp
        (tendsto_id.atTop_div_const (by norm_num : (0:ℝ)<2))
    exact h.comp tendsto_natCast_atTop_atTop
  filter_upwards [reference_grid_lower_quarter_power,
    chosen_reference_grid_upper_three_quarters D C hC,hY.eventually_ge_atTop 2] with ℓ hl hu hy
  dsimp only
  intro t ht
  have hx : 1 ≤ ((2:ℝ)^((ℓ:ℝ)/2))/2 := by linarith
  have hleft := Real.rpow_le_rpow_of_exponent_le hx (show (2:ℝ)/15+1/15 ≤ 1/4 by norm_num)
  have hright := Real.rpow_le_rpow_of_exponent_le hx (show (3:ℝ)/4 ≤ 99/100 by norm_num)
  exact ⟨hleft.trans (hl _ t ht), (hu t ht).trans hright⟩

#print axioms chosen_reference_grid_source_length_range
#print axioms chosen_reference_grid_upper_three_quarters
end FermatRank
