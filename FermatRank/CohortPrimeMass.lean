module
public import FermatRank.Definitions
public import PrimeNumberTheoremAnd.MediumPNT
public import Mathlib.Tactic
@[expose] public section

/-!
# Prime-Mass Estimate `π(x) - li(x) = O_B(x / (log x)^B)` from `MediumPNT` (P3-T5)

Connects `PrimeNumberTheoremAnd.MediumPNT` (`ψ(x) - x = O(x exp(-c (log x)^(1/10)))`)
with `Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log` and partial summation
(`Chebyshev.primeCounting_eq_theta_div_log_add_integral`) to obtain arbitrary
polylogarithmic error `|π(⌊x⌋₊) - li(x)| ≤ C_B x / (log x)^B` for every `B : ℕ`.
-/

namespace FermatRank

open Filter Asymptotics Real

/-- For any `c > 0` and `B : ℕ`, `exp(-c * (log x)^(1/10)) = O((log x)^(-B))` as `x → ∞`. -/
theorem exp_neg_rpow_log_isBigO_inv_log_pow {c : ℝ} (hc : 0 < c) (B : ℕ) :
    (fun x : ℝ => Real.exp (-c * (Real.log x) ^ ((1 : ℝ) / 10))) =O[atTop]
      (fun x : ℝ => ((Real.log x) ^ B)⁻¹) := by
  have h1 : Tendsto (fun u : ℝ => u ^ (10 * B) * Real.exp (-c * u)) atTop (nhds 0) := by
    have hmul : Tendsto (fun u : ℝ => (c * u) ^ (10 * B) * Real.exp (-(c * u))) atTop (nhds 0) :=
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (10 * B)).comp
        (tendsto_id.const_mul_atTop hc)
    have hrew : (fun u : ℝ => u ^ (10 * B) * Real.exp (-c * u)) =
        fun u => (c ^ (10 * B))⁻¹ * ((c * u) ^ (10 * B) * Real.exp (-(c * u))) := by
      ext u
      rw [mul_pow, neg_mul]
      field_simp [ne_of_gt (pow_pos hc (10 * B))]
    rw [hrew]
    simpa using hmul.const_mul (c ^ (10 * B))⁻¹
  have hcomp : Tendsto (fun x : ℝ => ((Real.log x) ^ ((1 : ℝ) / 10)) ^ (10 * B) *
      Real.exp (-c * (Real.log x) ^ ((1 : ℝ) / 10))) atTop (nhds 0) :=
    h1.comp ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10)).comp Real.tendsto_log_atTop)
  have hev : ∀ᶠ x : ℝ in atTop,
      |Real.exp (-c * (Real.log x) ^ ((1 : ℝ) / 10))| ≤ 1 * |((Real.log x) ^ B)⁻¹| := by
    filter_upwards [hcomp.eventually (Metric.ball_mem_nhds 0 zero_lt_one),
      Real.tendsto_log_atTop.eventually_gt_atTop 1] with x hx hlog
    rw [dist_zero_right] at hx
    have hpow : ((Real.log x) ^ ((1 : ℝ) / 10)) ^ (10 * B) = (Real.log x) ^ B := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      have h10 : ((1 : ℝ) / 10) * ((10 * B : ℕ) : ℝ) = (B : ℝ) := by push_cast; ring
      rw [h10, Real.rpow_natCast]
    rw [hpow] at hx
    have hpos_log : 0 < (Real.log x) ^ B := pow_pos (by linarith) B
    have hpos_exp : 0 < Real.exp (-c * (Real.log x) ^ ((1 : ℝ) / 10)) := Real.exp_pos _
    rw [Real.norm_eq_abs, abs_of_pos (mul_pos hpos_log hpos_exp)] at hx
    rw [one_mul, abs_of_pos hpos_exp, abs_of_pos (inv_pos.mpr hpos_log), ← one_div,
      le_div_iff₀ hpos_log]
    linarith
  exact Asymptotics.IsBigO.of_bound 1 (by simpa [Real.norm_eq_abs] using hev)

/-- `θ(x) - x = O_B(x / (log x)^B)` for every `B : ℕ`, from `MediumPNT` and
`Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log`. -/
theorem theta_sub_id_isBigO_div_log_pow (B : ℕ) :
    (fun x : ℝ => Chebyshev.theta x - x) =O[atTop]
      (fun x : ℝ => x / (Real.log x) ^ B) := by
  obtain ⟨c, hc, hMed⟩ := MediumPNT
  have h1 : (fun x : ℝ => Chebyshev.psi x - x) =O[atTop] (fun x : ℝ => x / (Real.log x) ^ B) := by
    have hmul : (fun x : ℝ => x * Real.exp (-c * (Real.log x) ^ ((1 : ℝ) / 10))) =O[atTop]
        (fun x : ℝ => x / (Real.log x) ^ B) := by
      have hm := (Asymptotics.isBigO_refl (fun x : ℝ => x) atTop).mul
        (exp_neg_rpow_log_isBigO_inv_log_pow hc B)
      simpa only [div_eq_mul_inv] using hm
    exact hMed.trans hmul
  have h2 : (fun x : ℝ => Chebyshev.psi x - Chebyshev.theta x) =O[atTop]
      (fun x : ℝ => x / (Real.log x) ^ B) := by
    have hsqrt : (fun x : ℝ => Real.sqrt x * Real.log x) =O[atTop]
        (fun x : ℝ => x / (Real.log x) ^ B) := by
      have hlogpow : Tendsto (fun x : ℝ => (Real.log x) ^ (B + 1) / Real.sqrt x) atTop (nhds 0) := by
        have h := isLittleO_log_rpow_rpow_atTop (B + 1 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)
        have ht := h.tendsto_div_nhds_zero
        refine ht.congr' ?_
        filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
        rw [Real.sqrt_eq_rpow, Real.rpow_add_one (ne_of_gt (Real.log_pos hx)),
          Real.rpow_natCast, pow_succ]
      refine Asymptotics.IsBigO.of_bound 1 ?_
      filter_upwards [hlogpow.eventually (Metric.ball_mem_nhds 0 zero_lt_one),
        eventually_gt_atTop (Real.exp 1)] with x hx hxe
      have hx1 : 1 < x := lt_trans (Real.one_lt_exp_iff.mpr zero_lt_one) hxe
      have hx0 : 0 < x := by linarith
      have hlog1 : 1 < Real.log x := by
        rw [← Real.log_exp 1]
        exact Real.log_lt_log (Real.exp_pos 1) hxe
      have hlog0 : 0 < Real.log x := by linarith
      have hsq0 : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
      rw [dist_zero_right, Real.norm_eq_abs,
        abs_of_pos (div_pos (pow_pos hlog0 (B + 1)) hsq0)] at hx
      rw [Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (mul_pos hsq0 hlog0), abs_of_pos (div_pos hx0 (pow_pos hlog0 B)), one_mul]
      rw [le_div_iff₀ (pow_pos hlog0 B)]
      have hsq_sq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt (le_of_lt hx0)
      have hlt : (Real.log x) ^ (B + 1) < Real.sqrt x := (div_lt_one hsq0).mp hx
      calc
        Real.sqrt x * Real.log x * (Real.log x) ^ B
          = Real.sqrt x * (Real.log x) ^ (B + 1) := by rw [pow_succ]; ring
        _ ≤ Real.sqrt x * Real.sqrt x := mul_le_mul_of_nonneg_left (le_of_lt hlt) (le_of_lt hsq0)
        _ = x := hsq_sq
    have hbound : (fun x : ℝ => Chebyshev.psi x - Chebyshev.theta x) =O[atTop]
        (fun x : ℝ => Real.sqrt x * Real.log x) := by
      refine Asymptotics.IsBigO.of_bound 2 ?_
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      rw [Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg x) (Real.log_nonneg hx)), ← mul_assoc]
      exact Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log hx
    exact hbound.trans hsqrt
  have hsub : (fun x : ℝ => Chebyshev.theta x - x) =
      fun x => (Chebyshev.psi x - x) - (Chebyshev.psi x - Chebyshev.theta x) := by
    ext x; ring
  rw [hsub]
  exact h1.sub h2

/-- Integration by parts for `logIntegral x = ∫_2^x dt / log t`:
`logIntegral x = x / log x - 2 / log 2 + ∫_2^x dt / (log t)^2` for `x ≥ 2`. -/
theorem logIntegral_eq_div_add_integral {x : ℝ} (hx : 2 ≤ x) :
    logIntegral x = x / Real.log x - 2 / Real.log 2 +
      ∫ t in (2 : ℝ)..x, 1 / (Real.log t) ^ 2 := by
  unfold logIntegral
  have hderiv : ∀ t ∈ Set.uIcc (2 : ℝ) x,
      HasDerivAt (fun u => u / Real.log u) (1 / Real.log t - 1 / (Real.log t) ^ 2) t := by
    intro t ht
    rw [Set.uIcc_of_le hx] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have hlog0 : Real.log t ≠ 0 := ne_of_gt (Real.log_pos (by linarith [ht.1]))
    have hd := (hasDerivAt_id t).div (Real.hasDerivAt_log ht0) hlog0
    have hfun : (id / Real.log : ℝ → ℝ) = fun u => u / Real.log u := rfl
    rw [hfun] at hd
    have hval : (1 * Real.log t - id t * t⁻¹) / Real.log t ^ 2 =
        1 / Real.log t - 1 / Real.log t ^ 2 := by
      simp only [id_eq]
      field_simp [ht0, hlog0]
    rwa [hval] at hd
  have hint1 : IntervalIntegrable (fun t => 1 / Real.log t) MeasureTheory.volume 2 x := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hx]
    intro t ht
    exact continuousAt_const.div (Real.continuousAt_log (by linarith [ht.1]))
      (ne_of_gt (Real.log_pos (by linarith [ht.1]))) |>.continuousWithinAt
  have hint2 : IntervalIntegrable (fun t => 1 / (Real.log t) ^ 2) MeasureTheory.volume 2 x := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hx]
    intro t ht
    exact continuousAt_const.div ((Real.continuousAt_log (by linarith [ht.1])).pow 2)
      (ne_of_gt (pow_pos (Real.log_pos (by linarith [ht.1])) 2)) |>.continuousWithinAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hint1.sub hint2)
  rw [intervalIntegral.integral_sub hint1 hint2] at hftc
  linarith

end FermatRank
