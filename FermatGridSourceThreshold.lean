module
public import FermatGridExponentialDecay
@[expose] public section
namespace FermatRank
open Finset Real Filter
open scoped Classical Topology

/-- The source's fixed-length error is eventually below the half-threshold
used for every length in the selected reference grid. -/
theorem source_error_below_reference_grid_threshold
    (D : ℕ) (C A : ℝ) (hC : 0 < C) (hA : 0 ≤ A) :
    ∀ᶠ ℓ : ℕ in atTop, ∀ t : ℕ,
      let Y : ℝ := (2:ℝ)^((ℓ:ℝ)/2)
      let T := C*Real.sqrt Y/(Real.log Y)^D
      let J := Real.log (Y/Real.sqrt 2)
      let step := ⌊T*J/2⌋₊
      let L := ⌈Y/Real.sqrt 2⌉₊
      let U := ⌈Y⌉₊
      t ∈ shiftedLengthGrid (prefixCutoff ℓ L-L) (prefixCutoff ℓ U-U) step →
      A*(t:ℝ)*Real.exp (-((Real.log (Y/2))^((1:ℝ)/4))) ≤ T/2 := by
  let Q : ℝ := 12/Real.log 2
  let K : ℝ := 2*A*(11+C/2)*Q^2*(2:ℝ)^D
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hY : Tendsto (fun ℓ : ℕ => (2:ℝ)^((ℓ:ℝ)/2)) atTop atTop := by
    have h : Tendsto (fun x : ℝ => (2:ℝ)^(x/2)) atTop atTop :=
      (tendsto_rpow_atTop_of_base_gt_one (2:ℝ) (by norm_num)).comp
        (tendsto_id.atTop_div_const (by norm_num : (0:ℝ)<2))
    exact h.comp tendsto_natCast_atTop_atTop
  have hX : Tendsto (fun ℓ : ℕ => (2:ℝ)^((ℓ:ℝ)/2)/2) atTop atTop := hY.atTop_div_const (by norm_num)
  have hsmall := hX.eventually (source_decay_absorbs_log_powers (D+2) K C hK hC)
  filter_upwards [chosen_reference_grid_upper_sqrt_scale D C hC,hsmall,
    hX.eventually_ge_atTop 2,eventually_ge_atTop (4:ℕ)] with ℓ hu hs hX2 hℓ
  dsimp only
  intro t ht
  let Y : ℝ := (2:ℝ)^((ℓ:ℝ)/2)
  let X : ℝ := Y/2
  let r := Real.sqrt Y
  let a : ℝ := (ℓ:ℝ)+8
  let z := Real.log X
  let w := Real.log Y
  let P := 11*a^2+C*a/2
  let E := Real.exp (-(z^((1:ℝ)/4)))
  have hXb : 2 ≤ X := hX2
  have hXpos : 0 < X := by linarith
  have hYpos : 0 < Y := by dsimp [X] at hXpos; linarith
  have hr : 0 < r := Real.sqrt_pos.mpr hYpos
  have hz : 0 < z := Real.log_pos (by linarith)
  have hw : 0 < w := Real.log_pos (by linarith)
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have ha1 : 1 ≤ a := by
    dsimp [a]
    have hh : (0:ℝ) ≤ ℓ := by positivity
    linarith
  have hℓ4 : (4:ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hlogform : z = (((ℓ:ℝ)/2)-1)*Real.log 2 := by
    dsimp [z,X,Y]
    rw [Real.log_div (ne_of_gt (by positivity)) (by norm_num), Real.log_rpow (by norm_num)]
    ring
  have halog : a ≤ Q*z := by
    dsimp [a,Q]
    rw [hlogform]
    have hn : Real.log 2 ≠ 0 := ne_of_gt hlog2
    field_simp
    nlinarith
  have ha2 : a^2 ≤ Q^2*z^2 := by
    have hh := pow_le_pow_left₀ ha halog 2
    simpa only [mul_pow] using hh
  have hwz : w ≤ 2*z := by
    have hx2 : Real.log 2 ≤ z := Real.log_le_log (by norm_num) hXb
    have he : w = z+Real.log 2 := by
      dsimp [w,z,X]
      rw [Real.log_div (ne_of_gt hYpos) (by norm_num)]
      ring
    linarith
  have hpow : w^D ≤ (2:ℝ)^D*z^D := by
    have hh := pow_le_pow_left₀ hw.le hwz D
    simpa only [mul_pow] using hh
  have ha2ge : a ≤ a^2 := by nlinarith
  have hP0 : 0 ≤ P := by dsimp [P]; positivity
  have hP : P ≤ (11+C/2)*Q^2*z^2 := by
    have hh := mul_le_mul_of_nonneg_left ha2 (show 0 ≤ 11+C/2 by positivity)
    dsimp [P]
    nlinarith
  have hpoly : 2*A*P*w^D ≤ K*z^(D+2) := by
    calc
      _ ≤ 2*A*((11+C/2)*Q^2*z^2)*((2:ℝ)^D*z^D) := by gcongr
      _ = K*z^(D+2) := by dsimp [K]; rw [pow_add]; ring
  have hE : 0 < E := Real.exp_pos _
  have hs' : K*z^(D+2)*E ≤ C := by simpa [X,z,E] using hs
  have hkey : 2*A*P*w^D*E ≤ C :=
    (mul_le_mul_of_nonneg_right hpoly hE.le).trans hs'
  have ht' := hu t ht
  change (t:ℝ) ≤ P*r at ht'
  have hwD : 0 < w^D := pow_pos hw _
  change A*(t:ℝ)*E ≤ (C*r/w^D)/2
  calc
    _ ≤ A*(P*r)*E := by gcongr
    _ = (2*A*P*w^D*E)*r/(2*w^D) := by field_simp
    _ ≤ C*r/(2*w^D) := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hkey hr.le) (by positivity)
    _ = _ := by ring

#print axioms source_error_below_reference_grid_threshold
end FermatRank
