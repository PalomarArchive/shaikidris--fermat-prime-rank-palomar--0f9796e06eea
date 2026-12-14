module
public import CompleteGRHReduction
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

/-! # Short-block prime counts from the ordinary Chebyshev estimate -/

namespace PrimeShifts

open Filter Finset Real Asymptotics
open scoped Topology

/-- Floor the real endpoint before applying the Chebyshev bound.
The adjustment from prime powers costs only a square root. -/
theorem theta_sqrt_estimate_of_ordinary (h : OrdinaryChebyshevSqrtEstimate) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ x : ℝ in atTop,
      |Chebyshev.theta x - x| ≤ A * √x * log x ^ 2 := by
  obtain ⟨C,hC,hc⟩ := h
  obtain ⟨D,hd⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  refine ⟨C+|D|+1,by positivity,?_⟩
  filter_upwards [tendsto_nat_floor_atTop.eventually hc, eventually_ge_atTop (2 : ℝ),
    tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ))] with x hψ hx hl
  have h0 : 0 < x := by linarith
  have hf := Nat.floor_le h0.le
  have ht := Nat.lt_floor_add_one x
  have hfn : (1:ℝ) ≤ ⌊x⌋₊ := by linarith
  have hlog := log_nonneg hfn
  have hroot : 1 ≤ √x := Real.le_sqrt_of_sq_le (by linarith)
  have hlog2 : 1 ≤ log x ^ 2 := one_le_pow₀ hl
  have hg : |Chebyshev.psi x - (⌊x⌋₊:ℝ)| ≤ C * √x * log x ^ 2 := by
    rw [Chebyshev.psi_eq_psi_coe_floor x]
    refine hψ.trans ?_
    gcongr
  have hd' := (hd x).trans (mul_le_mul_of_nonneg_right (le_abs_self D) (sqrt_nonneg _))
  have hD := hd'.trans (le_mul_of_one_le_right (by positivity) hlog2)
  have h₁ := one_le_mul_of_one_le_of_one_le hroot hlog2
  obtain ⟨hg₁,hg₂⟩ := abs_le.mp hg
  apply abs_le.mpr
  constructor
  · linarith only [hg₁,hD,h₁,ht]
  · linarith only [hg₂,Chebyshev.theta_le_psi x,hf,h₁,
      show 0 ≤ |D| * √x * log x^2 by positivity]

private theorem block_weight_identity {X Y : ℝ} (hy : 0 ≤ Y) :
    Chebyshev.theta (X+Y) - Chebyshev.theta X =
      ∑ p ∈ primesInBlock X Y, log p := by
  have hfl := Nat.floor_mono (show X ≤ X+Y by linarith)
  have hs : (Ioc 0 ⌊X⌋₊).filter Nat.Prime ⊆ (Ioc 0 ⌊X+Y⌋₊).filter Nat.Prime :=
    filter_subset_filter _ (Ioc_subset_Ioc (le_refl _) hfl)
  unfold Chebyshev.theta
  rw [← sum_sdiff_eq_sub hs]
  apply sum_congr _ (fun _ _ => rfl)
  ext p
  simp only [primesInBlock,mem_filter,mem_Ioc]
  by_cases hp : Nat.Prime p <;> simp [hp]
  omega

/-- The two log endpoints sandwich the actual weighted block. -/
private theorem block_weight_bounds {X Y : ℝ} (hx : 1 < X) (hy : 0 ≤ Y) (hy' : Y ≤ X) :
    ((primesInBlock X Y).card:ℝ) * log X ≤ Chebyshev.theta (X+Y) - Chebyshev.theta X ∧
    Chebyshev.theta (X+Y) - Chebyshev.theta X ≤
      ((primesInBlock X Y).card:ℝ) * (log 2 + log X) := by
  have hx0 : 0 < X := by linarith
  have hm (p : ℕ) (hp : p ∈ primesInBlock X Y) :
      log X ≤ log p ∧ log p ≤ log 2 + log X := by
    obtain ⟨ha,hb⟩ := mem_Ioc.mp (mem_filter.mp hp).1
    have hl := Nat.lt_of_floor_lt ha
    have hu := (Nat.le_floor_iff (by linarith : 0 ≤ X+Y)).mp hb
    rw [← Real.log_mul (by norm_num : (2:ℝ) ≠ 0) hx0.ne']
    exact ⟨log_le_log hx0 hl.le,log_le_log (hx0.trans hl) (by linarith)⟩
  rw [block_weight_identity hy]
  constructor
  · simpa only [sum_const,nsmul_eq_mul] using
      sum_le_sum (s := primesInBlock X Y) (fun p hp => (hm p hp).1)
  · simpa only [sum_const,nsmul_eq_mul] using
      sum_le_sum (s := primesInBlock X Y) (fun p hp => (hm p hp).2)

/-- The explicit relative weight error is uniform for every subinterval
starting at X with nonnegative length at most X. -/
theorem block_theta_error_of_ordinary (h : OrdinaryChebyshevSqrtEstimate) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ X : ℝ in atTop, ∀ Y : ℝ, 0 ≤ Y → Y ≤ X →
      |Chebyshev.theta (X+Y)-Chebyshev.theta X-Y| ≤ B * √X * log X ^ 2 := by
  obtain ⟨A,hA,ha⟩ := theta_sqrt_estimate_of_ordinary h
  obtain ⟨m,hm⟩ := eventually_atTop.1 ha
  refine ⟨9*A,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (2:ℝ),eventually_ge_atTop m] with X hx hx' Y hy hy'
  have h0 : 0 < X := by linarith
  have hl : 0 ≤ log (X+Y) := log_nonneg (by linarith)
  have hu : log (X+Y) ≤ 2 * log X := by
    have he := log_le_log (by linarith : 0 < X+Y) (show X+Y ≤ X^2 by nlinarith)
    rwa [log_pow, Nat.cast_ofNat] at he
  have hroot : √(X+Y) ≤ 2 * √X := by
    rw [← sqrt_sq (by positivity : 0 ≤ 2 * √X),mul_pow,sq_sqrt h0.le]
    exact Real.sqrt_le_sqrt (by linarith)
  have he := (hm (X+Y) (by linarith)).trans
    (show A * √(X+Y) * log (X+Y)^2 ≤ A*(2*√X)*(2*log X)^2 by gcongr)
  rw [show Chebyshev.theta (X+Y)-Chebyshev.theta X-Y =
    (Chebyshev.theta (X+Y)-(X+Y))-(Chebyshev.theta X-X) by ring]
  exact (abs_sub _ _).trans ((add_le_add he (hm X hx')).trans_eq (by ring))

/-- The weighted mass in a prescribed power-length interval has
relative error tending to zero, including nonintegral starts. -/
theorem block_theta_limit_of_ordinary (h : OrdinaryChebyshevSqrtEstimate) {θ : ℝ}
    (hθ : 1/2 < θ) (hθ' : θ ≤ 1) :
    Tendsto (fun x : ℝ => (Chebyshev.theta (x+x^θ)-Chebyshev.theta x)/x^θ)
      atTop (𝓝 1) := by
  obtain ⟨B,hB,hb⟩ := block_theta_error_of_ordinary h
  have hlim : Tendsto (fun x : ℝ => B * (log x ^ 2 / x^(θ-1/2))) atTop (𝓝 0) := by
    have ht := (isLittleO_log_rpow_rpow_atTop (2:ℝ) (sub_pos.mpr hθ)).tendsto_div_nhds_zero
    simpa only [Real.rpow_two, mul_zero] using ht.const_mul B
  rw [← tendsto_sub_nhds_zero_iff]
  apply squeeze_zero_norm' _ hlim
  filter_upwards [eventually_gt_atTop (1:ℝ),hb] with x hx he
  have hx0 := zero_lt_one.trans hx
  have hxθ : 0 < x^θ := by positivity
  have hxy : x^θ ≤ x := (rpow_le_rpow_of_exponent_le hx.le hθ').trans_eq (rpow_one _)
  simp only [Real.norm_eq_abs]
  rw [div_sub_one hxθ.ne',abs_div,abs_of_pos hxθ]
  refine (div_le_div_of_nonneg_right (he _ hxθ.le hxy) hxθ.le).trans_eq ?_
  rw [Real.rpow_sub hx0,← Real.sqrt_eq_rpow]
  field_simp

/-- The factor arising from replacing log p by log X lies between
1 and 1 + log 2 / log X. In particular the leading constant is one. -/
theorem power_block_normalized_count_of_ordinary (h : OrdinaryChebyshevSqrtEstimate)
    {θ : ℝ} (hθ : 1/2 < θ) (hθ' : θ ≤ 1) :
    Tendsto (fun X : ℝ => ((primesInBlock X (X^θ)).card:ℝ)*log X/X^θ)
      atTop (𝓝 1) := by
  have hmain := block_theta_limit_of_ordinary h hθ hθ'
  have hsmall : Tendsto (fun X : ℝ => log 2 / log X) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_log_atTop
  have hleft := hmain.div (hsmall.const_add 1) (by norm_num)
  rw [add_zero,div_one] at hleft
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hleft hmain ?_ ?_
  · filter_upwards [eventually_gt_atTop (1:ℝ)] with X hx
    have hx0 := zero_lt_one.trans hx
    have hL := log_pos hx
    have hY : 0 < X^θ := by positivity
    have hY' : X^θ ≤ X := (rpow_le_rpow_of_exponent_le hx.le hθ').trans_eq (rpow_one _)
    have hw := (block_weight_bounds hx hY.le hY').2
    have hδ : 0 < 1+log 2/log X := by positivity
    refine (div_le_iff₀ hδ).mpr ?_
    exact (div_le_div_of_nonneg_right hw hY.le).trans_eq (by field_simp; ring)
  · filter_upwards [eventually_gt_atTop (1:ℝ)] with X hx
    have hx0 := zero_lt_one.trans hx
    have hY : 0 < X^θ := by positivity
    have hY' : X^θ ≤ X := (rpow_le_rpow_of_exponent_le hx.le hθ').trans_eq (rpow_one _)
    exact div_le_div_of_nonneg_right (block_weight_bounds hx hY.le hY').1 hY.le

end PrimeShifts
