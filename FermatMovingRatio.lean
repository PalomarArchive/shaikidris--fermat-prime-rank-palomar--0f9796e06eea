module
public import FermatMovingScale
@[expose] public section
namespace FermatRank
open Filter Real
open scoped Topology

noncomputable def movingProfileSlope : ℝ :=
  (Real.log 2 / 2) / (1-(2:ℝ)^(-(1:ℝ)/2))

theorem movingProfileSlope_bounds : 0 ≤ movingProfileSlope ∧ movingProfileSlope ≤ 2 := by
  have hlog : 0 ≤ Real.log 2 ∧ Real.log 2 ≤ 1 := by
    constructor
    · exact (Real.log_pos (by norm_num)).le
    · have h := Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num); linarith
  have hsqrt : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hD : (1/4:ℝ) ≤ 1-(2:ℝ)^(-(1:ℝ)/2) := by
    rw [show (2:ℝ)^(-(1:ℝ)/2) = (Real.sqrt 2)⁻¹ by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]; ring_nf]
    have hsq : (1.4:ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hi : (Real.sqrt 2)⁻¹ ≤ 3/4 := by
      rw [inv_le_comm₀ hsqrt (by norm_num)]; linarith
    linarith
  unfold movingProfileSlope
  constructor
  · positivity
  · apply (div_le_iff₀ (by linarith : 0 < 1-(2:ℝ)^(-(1:ℝ)/2))).2
    linarith

/-- Quantitative moving-parameter logarithmic-integral ratio. -/
theorem moving_liRatio_expansion (ℓ : ℕ) (hℓ : 64 ≤ ℓ) :
    let Y : ℝ := (2:ℝ)^((ℓ:ℝ)/2)
    let r : ℝ := (logIntegral Y - logIntegral (Y * (2:ℝ)^(-vEll ℓ (movingAlpha ℓ)/2))) /
      (logIntegral Y - logIntegral (Y/Real.sqrt 2))
    |r - movingProfileSlope * (512*(dEll ℓ)^2/(ℓ:ℝ)^3)| ≤ 1000000/(ℓ:ℝ)^4 := by
  intro Y r
  let v := vEll ℓ (movingAlpha ℓ)
  let p := phiCell v
  let c := movingProfileSlope
  let a : ℝ := 512*(dEll ℓ)^2/(ℓ:ℝ)^3
  have hl : (0:ℝ) < ℓ := by exact_mod_cast (show 0 < ℓ by omega)
  have hl64 : (64:ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have ⟨hv0,hv3,hv1⟩ := moving_threshold_scale ℓ hℓ
  change 0 ≤ v at hv0
  change v ≤ 4096/(ℓ:ℝ)^3 at hv3
  change v ≤ 1/(ℓ:ℝ) at hv1
  have hc0 : 0 ≤ c := movingProfileSlope_bounds.1
  have hc2 : c ≤ 2 := movingProfileSlope_bounds.2
  have hp := phiCell_linear_quadratic v hv0
  change |p-c*v| ≤ v^2 at hp
  have hr := liRatio_relative_to_threshold (ℓ := ℓ) (α := movingAlpha ℓ) (by omega)
  change |r-p| ≤ p*(2/(ℓ:ℝ)) at hr
  have he := moving_vEll_explicit_error ℓ (by omega)
  change |v-a| ≤ 524288/(ℓ:ℝ)^5 at he
  have hvle1 : v ≤ 1 := by
    have : (1:ℝ)/(ℓ:ℝ) ≤ 1 := by rw [div_le_one hl]; linarith
    linarith
  have hv2 : v^2 ≤ 4096/(ℓ:ℝ)^4 := by
    have hh := mul_le_mul hv1 hv3 hv0 (by positivity : (0:ℝ) ≤ 1/(ℓ:ℝ))
    have heq : (1/(ℓ:ℝ))*(4096/(ℓ:ℝ)^3) = 4096/(ℓ:ℝ)^4 := by ring
    rw [heq] at hh
    nlinarith
  have hpupper : p ≤ 3*v := by
    have hh := (abs_le.mp hp).2
    nlinarith [mul_nonneg (sub_nonneg.mpr hvle1) hv0, mul_nonneg (sub_nonneg.mpr hc2) hv0]
  have hrbound : |r-p| ≤ 24576/(ℓ:ℝ)^4 := by
    have hh : p*(2/(ℓ:ℝ)) ≤ (3*v)*(2/(ℓ:ℝ)) :=
      mul_le_mul_of_nonneg_right hpupper (by positivity)
    have hh2 : (3*v)*(2/(ℓ:ℝ)) ≤ (3*(4096/(ℓ:ℝ)^3))*(2/(ℓ:ℝ)) := by
      gcongr
    have hh3 : (3*(4096/(ℓ:ℝ)^3))*(2/(ℓ:ℝ)) = 24576/(ℓ:ℝ)^4 := by ring
    linarith
  have hac : |c*v-c*a| ≤ 32768/(ℓ:ℝ)^4 := by
    have hmul := mul_le_mul_of_nonneg_left he hc0
    have h2 : c*(524288/(ℓ:ℝ)^5) ≤ 2*(524288/(ℓ:ℝ)^5) :=
      mul_le_mul_of_nonneg_right hc2 (by positivity)
    have h3 : 2*(524288/(ℓ:ℝ)^5) ≤ 32768/(ℓ:ℝ)^4 := by
      have ht : (1048576:ℝ)/(ℓ:ℝ)^5 ≤ 32768/(ℓ:ℝ)^4 := by
        apply (div_le_div_iff₀ (pow_pos hl 5) (pow_pos hl 4)).2
        have hx : 0 ≤ (ℓ:ℝ)^4 := pow_nonneg hl.le _
        have hmul2 := mul_nonneg (show 0 ≤ (ℓ:ℝ)-32 by linarith) hx
        nlinarith [hmul2]
      convert ht using 1 <;> ring
    have habs : |c*v-c*a| = c*|v-a| := by
      rw [show c*v-c*a = c*(v-a) by ring, abs_mul, abs_of_nonneg hc0]
    rw [habs]
    linarith
  have htriangle : |r-c*a| ≤ |r-p| + |p-c*v| + |c*v-c*a| := by
    have h := abs_add_le (r-p) (p-c*v)
    have h' := abs_add_le (r-c*v) (c*v-c*a)
    have hid : (r-p)+(p-c*v) = r-c*v := by ring
    rw [hid] at h
    have hid' : (r-c*v)+(c*v-c*a) = r-c*a := by ring
    rw [hid'] at h'
    linarith
  have hs : (24576:ℝ)/(ℓ:ℝ)^4 + 4096/(ℓ:ℝ)^4 + 32768/(ℓ:ℝ)^4 ≤ 1000000/(ℓ:ℝ)^4 := by
    have hh := div_le_div_of_nonneg_right (show (61440:ℝ) ≤ 1000000 by norm_num) (pow_nonneg hl.le 4)
    convert hh using 1 <;> ring
  change |r-c*a| ≤ _
  linarith

#print axioms movingProfileSlope_bounds
#print axioms moving_liRatio_expansion
end FermatRank
