module
public import FermatRank.Definitions
public import FermatRank.CohortTransfer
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

/-- Monotonicity bounds for `logIntegral b - logIntegral a` on `2 ≤ a ≤ b`:
`(b - a) / log b ≤ logIntegral b - logIntegral a ≤ (b - a) / log a`. -/
theorem logIntegral_sub_bounds {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    (b - a) / Real.log b ≤ logIntegral b - logIntegral a ∧
    logIntegral b - logIntegral a ≤ (b - a) / Real.log a := by
  have hint : ∀ u v : ℝ, 2 ≤ u → u ≤ v →
      IntervalIntegrable (fun t => 1 / Real.log t) MeasureTheory.volume u v := by
    intro u v hu huv
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le huv]
    intro t ht
    exact (continuousAt_const.div (Real.continuousAt_log (by linarith [ht.1]))
      (ne_of_gt (Real.log_pos (by linarith [ht.1])))).continuousWithinAt
  have hsub : logIntegral b - logIntegral a = ∫ t in a..b, 1 / Real.log t := by
    unfold logIntegral
    have := intervalIntegral.integral_add_adjacent_intervals
      (hint 2 a (le_refl 2) ha) (hint a b ha hab)
    linarith
  rw [hsub]
  have hlog_a : 0 < Real.log a := Real.log_pos (by linarith)
  have hlog_b : 0 < Real.log b := Real.log_pos (by linarith)
  constructor
  · have hle : ∫ _t in a..b, (1 / Real.log b) ≤ ∫ t in a..b, 1 / Real.log t := by
      apply intervalIntegral.integral_mono_on hab intervalIntegrable_const (hint a b ha hab)
      intro t ht
      exact one_div_le_one_div_of_le (Real.log_pos (by linarith [ht.1]))
        (Real.log_le_log (by linarith [ht.1]) ht.2)
    simpa [intervalIntegral.integral_const, smul_eq_mul, div_eq_mul_inv] using hle
  · have hge : ∫ t in a..b, 1 / Real.log t ≤ ∫ _t in a..b, (1 / Real.log a) := by
      apply intervalIntegral.integral_mono_on hab (hint a b ha hab) intervalIntegrable_const
      intro t ht
      exact one_div_le_one_div_of_le hlog_a (Real.log_le_log (by linarith) ht.1)
    simpa [intervalIntegral.integral_const, smul_eq_mul, div_eq_mul_inv] using hge

/-- `θ(t) / (t * (log t)^2)` is interval-integrable on `[a, b]` for `2 ≤ a ≤ b`. -/
theorem theta_div_mul_log_sq_integrable {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun t => Chebyshev.theta t / (t * (Real.log t) ^ 2))
      MeasureTheory.volume a b := by
  have hmono : MonotoneOn Chebyshev.theta (Set.uIcc a b) :=
    Chebyshev.theta_mono.monotoneOn _
  have hcont : ContinuousOn (fun t : ℝ => (t * (Real.log t) ^ 2)⁻¹) (Set.Icc a b) := by
    intro t ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have hlog0 : Real.log t ≠ 0 := ne_of_gt (Real.log_pos (by linarith [ht.1]))
    exact (continuousAt_id.mul ((Real.continuousAt_log ht0).pow 2)).inv₀
      (mul_ne_zero ht0 (pow_ne_zero 2 hlog0)) |>.continuousWithinAt
  have hint_mono : IntervalIntegrable Chebyshev.theta MeasureTheory.volume a b :=
    hmono.intervalIntegrable
  have hprod : IntervalIntegrable (fun t => Chebyshev.theta t * (t * (Real.log t) ^ 2)⁻¹)
      MeasureTheory.volume a b :=
    hint_mono.mul_continuousOn (by rw [Set.uIcc_of_le hab]; exact hcont)
  simpa only [div_eq_mul_inv] using hprod

/-- **Core P3-T5 theorem:** `π(⌊x⌋₊) - li(x) = O_B(x / (log x)^B)` for every `B : ℕ`,
derived from `MediumPNT`, `Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log`, and partial summation. -/
theorem primeCounting_sub_logIntegral_isBigO_div_log_pow (B : ℕ) :
    (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ) - logIntegral x) =O[atTop]
      (fun x : ℝ => x / (Real.log x) ^ B) := by
  obtain ⟨C₀, hC₀_ev⟩ := (theta_sub_id_isBigO_div_log_pow B).bound
  rw [Filter.eventually_atTop] at hC₀_ev
  obtain ⟨X₀, hX₀⟩ := hC₀_ev
  set C := max C₀ 1
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hC_ge : C₀ ≤ C := le_max_left _ _
  set K : ℝ := C + 2 ^ (B + 2) * C + (Real.log 4 + 1) / (Real.log 2) ^ 2 + 2 / Real.log 2 + 1
  have hK_pos : 0 < K := by positivity
  -- Eventually √x * (log x)^B ≤ x and (log x)^B ≤ x
  have hsqrt_dom : ∀ᶠ x : ℝ in atTop, Real.sqrt x * (Real.log x) ^ B ≤ x := by
    have hlim : Tendsto (fun x : ℝ => (Real.log x) ^ B / Real.sqrt x) atTop (nhds 0) := by
      have h := isLittleO_log_rpow_rpow_atTop (B : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)
      refine h.tendsto_div_nhds_zero.congr' ?_
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
      rw [Real.sqrt_eq_rpow, Real.rpow_natCast]
    filter_upwards [hlim.eventually (Metric.ball_mem_nhds 0 zero_lt_one),
      eventually_gt_atTop (Real.exp 1)] with x hx hxe
    have hx1 : 1 < x := lt_trans (Real.one_lt_exp_iff.mpr zero_lt_one) hxe
    have hx0 : 0 < x := by linarith
    have hlog0 : 0 < Real.log x := Real.log_pos hx1
    have hsq0 : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
    rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos (div_pos (pow_pos hlog0 B) hsq0)] at hx
    have hlt : (Real.log x) ^ B < Real.sqrt x := (div_lt_one hsq0).mp hx
    calc
      Real.sqrt x * (Real.log x) ^ B ≤ Real.sqrt x * Real.sqrt x :=
        mul_le_mul_of_nonneg_left (le_of_lt hlt) (le_of_lt hsq0)
      _ = x := Real.mul_self_sqrt (le_of_lt hx0)
  refine Asymptotics.IsBigO.of_bound K ?_
  filter_upwards [hsqrt_dom, eventually_ge_atTop (max (max X₀ 4) (Real.exp 2) ^ 2)] with x hsq hx
  set M := max (max X₀ 4) (Real.exp 2)
  have hM4 : 4 ≤ M := le_trans (le_max_right X₀ 4) (le_max_left _ _)
  have hMe2 : Real.exp 2 ≤ M := le_max_right _ _
  have hMX₀ : X₀ ≤ M := le_trans (le_max_left X₀ 4) (le_max_left _ _)
  have hx_ge4 : 4 ≤ x := by nlinarith
  have hx_ge2 : 2 ≤ x := by linarith
  have hsq_geM : M ≤ Real.sqrt x := by
    have hM0 : 0 ≤ M := by linarith
    rw [← Real.sqrt_sq hM0]
    exact Real.sqrt_le_sqrt hx
  have hsq_ge2 : 2 ≤ Real.sqrt x := by linarith
  have hsq_le_x : Real.sqrt x ≤ x := by
    have h1 : (1 : ℝ) ≤ Real.sqrt x := by linarith
    have hsq_sq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt (by linarith)
    nlinarith
  have hlogx_ge2 : 2 ≤ Real.log x := by
    have : Real.exp 2 ≤ x := by
      have : (1 : ℝ) ≤ Real.exp 2 := by
        have := Real.add_one_le_exp (2 : ℝ); linarith
      nlinarith
    calc (2 : ℝ) = Real.log (Real.exp 2) := (Real.log_exp 2).symm
      _ ≤ Real.log x := Real.log_le_log (Real.exp_pos 2) this
  have hlogx_pos : 0 < Real.log x := by linarith
  have hlogx_ge1 : 1 ≤ Real.log x := by linarith
  have hpi := Chebyshev.primeCounting_eq_theta_div_log_add_integral hx_ge2
  have hli := logIntegral_eq_div_add_integral hx_ge2
  have hint_one : ∀ u v : ℝ, 2 ≤ u → u ≤ v →
      IntervalIntegrable (fun t => 1 / (Real.log t) ^ 2) MeasureTheory.volume u v := by
    intro u v hu huv
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le huv]
    intro t ht
    exact (continuousAt_const.div ((Real.continuousAt_log (by linarith [ht.1])).pow 2)
      (ne_of_gt (pow_pos (Real.log_pos (by linarith [ht.1])) 2))).continuousWithinAt
  have hdiff_eq : (Nat.primeCounting ⌊x⌋₊ : ℝ) - logIntegral x =
      (Chebyshev.theta x - x) / Real.log x + 2 / Real.log 2 +
      ∫ t in (2 : ℝ)..x, (Chebyshev.theta t - t) / (t * (Real.log t) ^ 2) := by
    have hsub_int : (∫ t in (2 : ℝ)..x, Chebyshev.theta t / (t * (Real.log t) ^ 2)) -
        (∫ t in (2 : ℝ)..x, 1 / (Real.log t) ^ 2) =
        ∫ t in (2 : ℝ)..x, (Chebyshev.theta t - t) / (t * (Real.log t) ^ 2) := by
      rw [← intervalIntegral.integral_sub (theta_div_mul_log_sq_integrable (le_refl 2) hx_ge2)
        (hint_one 2 x (le_refl 2) hx_ge2)]
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le hx_ge2] at ht
      have ht0 : t ≠ 0 := by linarith [ht.1]
      have hlog0 : Real.log t ≠ 0 := ne_of_gt (Real.log_pos (by linarith [ht.1]))
      field_simp [ht0, hlog0]
    rw [hpi, hli, sub_div]
    linarith [hsub_int]
  have hint_diff : ∀ u v : ℝ, 2 ≤ u → u ≤ v →
      IntervalIntegrable (fun t => (Chebyshev.theta t - t) / (t * (Real.log t) ^ 2))
        MeasureTheory.volume u v := by
    intro u v hu huv
    have hsub := (theta_div_mul_log_sq_integrable hu huv).sub (hint_one u v hu huv)
    refine hsub.congr ?_
    intro t ht
    rw [Set.uIoc_of_le huv] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have hlog0 : Real.log t ≠ 0 := ne_of_gt (Real.log_pos (by linarith [ht.1]))
    field_simp [ht0, hlog0]
  have hsplit : ∫ t in (2 : ℝ)..x, (Chebyshev.theta t - t) / (t * (Real.log t) ^ 2) =
      (∫ t in (2 : ℝ)..Real.sqrt x, (Chebyshev.theta t - t) / (t * (Real.log t) ^ 2)) +
      (∫ t in Real.sqrt x..x, (Chebyshev.theta t - t) / (t * (Real.log t) ^ 2)) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hint_diff 2 (Real.sqrt x) (le_refl 2) hsq_ge2)
      (hint_diff (Real.sqrt x) x hsq_ge2 hsq_le_x)).symm
  -- Bound 1: |(θ(x) - x) / log x| ≤ C * x / (log x)^B
  have hb1 : |(Chebyshev.theta x - x) / Real.log x| ≤ C * (x / (Real.log x) ^ B) := by
    have hxX₀ : X₀ ≤ x := le_trans hMX₀ (le_trans hsq_geM hsq_le_x)
    have h := hX₀ x hxX₀
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (div_pos (by linarith : 0 < x) (pow_pos hlogx_pos B))] at h
    rw [abs_div, abs_of_pos hlogx_pos]
    calc
      |Chebyshev.theta x - x| / Real.log x
        ≤ (C₀ * (x / (Real.log x) ^ B)) / Real.log x :=
          div_le_div_of_nonneg_right h (le_of_lt hlogx_pos)
      _ ≤ (C * (x / (Real.log x) ^ B)) / 1 := by
          have hnn : 0 ≤ C * (x / (Real.log x) ^ B) := by positivity
          have hle1 : C₀ * (x / (Real.log x) ^ B) ≤ C * (x / (Real.log x) ^ B) :=
            mul_le_mul_of_nonneg_right hC_ge (by positivity)
          exact le_trans (div_le_div_of_nonneg_right hle1 (le_of_lt hlogx_pos))
            (div_le_div_of_nonneg_left hnn zero_lt_one hlogx_ge1)
      _ = C * (x / (Real.log x) ^ B) := div_one _
  -- Bound 2: |∫_2^{√x}| ≤ ((log 4 + 1) / (log 2)^2) * (x / (log x)^B)
  have hb2 : |∫ t in (2 : ℝ)..Real.sqrt x, (Chebyshev.theta t - t) / (t * (Real.log t) ^ 2)| ≤
      ((Real.log 4 + 1) / (Real.log 2) ^ 2) * (x / (Real.log x) ^ B) := by
    have hbound : ∀ t ∈ Set.uIoc (2 : ℝ) (Real.sqrt x),
        ‖(Chebyshev.theta t - t) / (t * (Real.log t) ^ 2)‖ ≤ (Real.log 4 + 1) / (Real.log 2) ^ 2 := by
      intro t ht
      rw [Set.uIoc_of_le hsq_ge2] at ht
      have ht0 : 0 < t := by linarith [ht.1]
      have hlogt : Real.log 2 ≤ Real.log t := Real.log_le_log (by norm_num) (le_of_lt ht.1)
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hth_nn : 0 ≤ Chebyshev.theta t := Chebyshev.theta_nonneg t
      have hth_le : Chebyshev.theta t ≤ Real.log 4 * t := Chebyshev.theta_le_log4_mul_x (le_of_lt ht0)
      have habs : |Chebyshev.theta t - t| ≤ (Real.log 4 + 1) * t := by
        rw [abs_le]
        constructor <;> nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 4)]
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (mul_pos ht0 (pow_pos (lt_of_lt_of_le hlog2 hlogt) 2))]
      calc
        |Chebyshev.theta t - t| / (t * (Real.log t) ^ 2)
          ≤ ((Real.log 4 + 1) * t) / (t * (Real.log t) ^ 2) :=
            div_le_div_of_nonneg_right habs (by positivity)
        _ = (Real.log 4 + 1) / (Real.log t) ^ 2 := by
            field_simp [ne_of_gt ht0]
        _ ≤ (Real.log 4 + 1) / (Real.log 2) ^ 2 := by
            apply div_le_div_of_nonneg_left (by positivity) (pow_pos hlog2 2)
            exact pow_le_pow_left₀ (le_of_lt hlog2) hlogt 2
    have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const hbound
    rw [Real.norm_eq_abs] at hint_le
    have hsq_div : Real.sqrt x ≤ x / (Real.log x) ^ B :=
      (le_div_iff₀ (pow_pos hlogx_pos B)).mpr hsq
    calc
      |∫ t in (2 : ℝ)..Real.sqrt x, (Chebyshev.theta t - t) / (t * (Real.log t) ^ 2)|
        ≤ ((Real.log 4 + 1) / (Real.log 2) ^ 2) * |Real.sqrt x - 2| := hint_le
      _ ≤ ((Real.log 4 + 1) / (Real.log 2) ^ 2) * Real.sqrt x := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [abs_of_nonneg (by linarith)]
          linarith
      _ ≤ ((Real.log 4 + 1) / (Real.log 2) ^ 2) * (x / (Real.log x) ^ B) :=
          mul_le_mul_of_nonneg_left hsq_div (by positivity)
  -- Bound 3: |∫_{√x}^x| ≤ (2^(B+2) * C) * (x / (log x)^B)
  have hb3 : |∫ t in Real.sqrt x..x, (Chebyshev.theta t - t) / (t * (Real.log t) ^ 2)| ≤
      (2 ^ (B + 2) * C) * (x / (Real.log x) ^ B) := by
    have hlog_sq : Real.log (Real.sqrt x) = Real.log x / 2 := by
      rw [Real.log_sqrt (by linarith)]
    have hlog_sq_pos : 0 < Real.log (Real.sqrt x) := by linarith
    have hbound : ∀ t ∈ Set.uIoc (Real.sqrt x) x,
        ‖(Chebyshev.theta t - t) / (t * (Real.log t) ^ 2)‖ ≤
          (2 ^ (B + 2) * C) / (Real.log x) ^ (B + 2) := by
      intro t ht
      rw [Set.uIoc_of_le hsq_le_x] at ht
      have ht0 : 0 < t := by linarith [ht.1, hsq_ge2]
      have htX₀ : X₀ ≤ t := le_trans hMX₀ (le_trans hsq_geM (le_of_lt ht.1))
      have hlogt_ge : Real.log x / 2 ≤ Real.log t := by
        rw [← hlog_sq]
        exact Real.log_le_log (by linarith) (le_of_lt ht.1)
      have hlogt_pos : 0 < Real.log t := by linarith
      have h := hX₀ t htX₀
      rw [Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (div_pos ht0 (pow_pos hlogt_pos B))] at h
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (mul_pos ht0 (pow_pos hlogt_pos 2))]
      have hpow_ge : (Real.log x / 2) ^ (B + 2) ≤ (Real.log t) ^ (B + 2) :=
        pow_le_pow_left₀ (by linarith) hlogt_ge (B + 2)
      calc
        |Chebyshev.theta t - t| / (t * (Real.log t) ^ 2)
          ≤ (C * (t / (Real.log t) ^ B)) / (t * (Real.log t) ^ 2) := by
            apply div_le_div_of_nonneg_right _ (by positivity)
            exact le_trans h (mul_le_mul_of_nonneg_right hC_ge (by positivity))
        _ = C / (Real.log t) ^ (B + 2) := by
            rw [pow_add]; field_simp [ne_of_gt ht0, ne_of_gt hlogt_pos]
        _ ≤ C / (Real.log x / 2) ^ (B + 2) :=
            div_le_div_of_nonneg_left (le_of_lt hC_pos) (pow_pos (by linarith) (B + 2)) hpow_ge
        _ = (2 ^ (B + 2) * C) / (Real.log x) ^ (B + 2) := by
            rw [div_pow]; field_simp [ne_of_gt (pow_pos hlogx_pos (B + 2))]
    have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const hbound
    rw [Real.norm_eq_abs] at hint_le
    have hpow_le : (Real.log x) ^ B ≤ (Real.log x) ^ (B + 2) :=
      pow_le_pow_right₀ hlogx_ge1 (by omega)
    calc
      |∫ t in Real.sqrt x..x, (Chebyshev.theta t - t) / (t * (Real.log t) ^ 2)|
        ≤ ((2 ^ (B + 2) * C) / (Real.log x) ^ (B + 2)) * |x - Real.sqrt x| := hint_le
      _ ≤ ((2 ^ (B + 2) * C) / (Real.log x) ^ (B + 2)) * x := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [abs_of_nonneg (by linarith)]
          linarith
      _ = (2 ^ (B + 2) * C) * (x / (Real.log x) ^ (B + 2)) := by ring
      _ ≤ (2 ^ (B + 2) * C) * (x / (Real.log x) ^ B) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact div_le_div_of_nonneg_left (by linarith) (pow_pos hlogx_pos B) hpow_le
  -- Bound 4: 2 / log 2 ≤ (2 / log 2) * (x / (log x)^B) since 1 ≤ √x ≤ x / (log x)^B
  have h1_le : 1 ≤ x / (Real.log x) ^ B :=
    le_trans (by linarith : (1 : ℝ) ≤ Real.sqrt x) ((le_div_iff₀ (pow_pos hlogx_pos B)).mpr hsq)
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (div_pos (by linarith : 0 < x) (pow_pos hlogx_pos B)), hdiff_eq, hsplit]
  have htri : |(Chebyshev.theta x - x) / Real.log x + 2 / Real.log 2 +
      ((∫ t in (2 : ℝ)..Real.sqrt x, (Chebyshev.theta t - t) / (t * (Real.log t) ^ 2)) +
       (∫ t in Real.sqrt x..x, (Chebyshev.theta t - t) / (t * (Real.log t) ^ 2)))| ≤
      |(Chebyshev.theta x - x) / Real.log x| + |2 / Real.log 2| +
      |∫ t in (2 : ℝ)..Real.sqrt x, (Chebyshev.theta t - t) / (t * (Real.log t) ^ 2)| +
      |∫ t in Real.sqrt x..x, (Chebyshev.theta t - t) / (t * (Real.log t) ^ 2)| := by
    have t1 := abs_add_le ((Chebyshev.theta x - x) / Real.log x + 2 / Real.log 2)
      ((∫ t in (2 : ℝ)..Real.sqrt x, (Chebyshev.theta t - t) / (t * (Real.log t) ^ 2)) +
       (∫ t in Real.sqrt x..x, (Chebyshev.theta t - t) / (t * (Real.log t) ^ 2)))
    have t2 := abs_add_le ((Chebyshev.theta x - x) / Real.log x) (2 / Real.log 2)
    have t3 := abs_add_le
      (∫ t in (2 : ℝ)..Real.sqrt x, (Chebyshev.theta t - t) / (t * (Real.log t) ^ 2))
      (∫ t in Real.sqrt x..x, (Chebyshev.theta t - t) / (t * (Real.log t) ^ 2))
    linarith
  have hb4 : |2 / Real.log 2| ≤ (2 / Real.log 2) * (x / (Real.log x) ^ B) := by
    rw [abs_of_pos (div_pos (by norm_num) (Real.log_pos (by norm_num)))]
    nlinarith [div_pos (by norm_num : (0 : ℝ) < 2) (Real.log_pos (by norm_num : (1 : ℝ) < 2))]
  have hpos_div : 0 ≤ x / (Real.log x) ^ B := by positivity
  nlinarith

/-- For `a, b ≤ M`, the number of prime indices in `range M` with `a ≤ p_i < b`
equals `Nat.count Nat.Prime ⌈b⌉₊ - Nat.count Nat.Prime ⌈a⌉₊`. -/
theorem primeCount_Ico_eq_count_sub {M : ℕ} {a b : ℝ} (hbM : b ≤ (M : ℝ)) :
    ((Finset.range M).filter fun i => a ≤ (nthPrime i : ℝ) ∧ (nthPrime i : ℝ) < b).card =
      Nat.count Nat.Prime ⌈b⌉₊ - Nat.count Nat.Prime ⌈a⌉₊ := by
  have hinf := Nat.infinite_setOfPred_prime
  have hiff : ∀ m N : ℕ, nthPrime m < N ↔ m < Nat.count Nat.Prime N := by
    intro m N
    dsimp [nthPrime]
    constructor
    · intro hlt
      have hsucc : Nat.count Nat.Prime (Nat.nth Nat.Prime m + 1) ≤ Nat.count Nat.Prime N :=
        Nat.count_monotone Nat.Prime hlt
      rw [Nat.count_succ, Nat.count_nth_of_infinite hinf m] at hsucc
      simp only [Nat.nth_mem_of_infinite hinf m, ↓reduceIte] at hsucc
      omega
    · intro hlt
      by_contra hge
      push Not at hge
      have hle : Nat.count Nat.Prime N ≤ Nat.count Nat.Prime (Nat.nth Nat.Prime m) :=
        Nat.count_monotone Nat.Prime hge
      rw [Nat.count_nth_of_infinite hinf m] at hle
      omega
  have hset : ((Finset.range M).filter fun i => a ≤ (nthPrime i : ℝ) ∧ (nthPrime i : ℝ) < b) =
      Finset.Ico (Nat.count Nat.Prime ⌈a⌉₊) (Nat.count Nat.Prime ⌈b⌉₊) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    constructor
    · rintro ⟨_, ha_le, hlt_b⟩
      have h1 : ⌈a⌉₊ ≤ nthPrime i := Nat.ceil_le.mpr ha_le
      have h2 : nthPrime i < ⌈b⌉₊ := Nat.lt_ceil.mpr hlt_b
      refine ⟨?_, (hiff i ⌈b⌉₊).mp h2⟩
      by_contra hlt
      push Not at hlt
      have := (hiff i ⌈a⌉₊).mpr hlt
      omega
    · rintro ⟨hge, hlt⟩
      have h2 : nthPrime i < ⌈b⌉₊ := (hiff i ⌈b⌉₊).mpr hlt
      have h1 : ⌈a⌉₊ ≤ nthPrime i := by
        by_contra hlt_a
        push Not at hlt_a
        have := (hiff i ⌈a⌉₊).mp hlt_a
        omega
      have hceil_le : ⌈b⌉₊ ≤ M := Nat.ceil_le.mpr hbM
      have hi_le_p : i ≤ nthPrime i := (Nat.nth_strictMono hinf).id_le i
      refine ⟨by omega, ?_, Nat.lt_ceil.mp h2⟩
      exact le_trans (Nat.le_ceil a) (by exact_mod_cast h1)
  rw [hset, Nat.card_Ico]

/-- For any `x : ℝ`, `|Nat.count Nat.Prime ⌈x⌉₊ - Nat.primeCounting ⌊x⌋₊| ≤ 1`. -/
theorem abs_count_ceil_sub_primeCounting_floor_le_one (x : ℝ) :
    |(Nat.count Nat.Prime ⌈x⌉₊ : ℝ) - (Nat.primeCounting ⌊x⌋₊ : ℝ)| ≤ 1 := by
  have hle1 : ⌊x⌋₊ ≤ ⌈x⌉₊ := Nat.floor_le_ceil x
  have hle2 : ⌈x⌉₊ ≤ ⌊x⌋₊ + 1 := by
    rw [Nat.ceil_le]
    push_cast
    exact le_of_lt (Nat.lt_floor_add_one x)
  have hpc : Nat.primeCounting ⌊x⌋₊ = Nat.count Nat.Prime (⌊x⌋₊ + 1) := rfl
  have hc_le : Nat.count Nat.Prime ⌈x⌉₊ ≤ Nat.primeCounting ⌊x⌋₊ := by
    rw [hpc]
    exact Nat.count_monotone Nat.Prime hle2
  have hpc_le : Nat.primeCounting ⌊x⌋₊ ≤ Nat.count Nat.Prime ⌈x⌉₊ + 1 := by
    rw [hpc]
    have hstep : Nat.count Nat.Prime (⌊x⌋₊ + 1) ≤ Nat.count Nat.Prime ⌊x⌋₊ + 1 := by
      rw [Nat.count_succ]
      split_ifs <;> omega
    have hmono : Nat.count Nat.Prime ⌊x⌋₊ ≤ Nat.count Nat.Prime ⌈x⌉₊ :=
      Nat.count_monotone Nat.Prime hle1
    omega
  rw [abs_le]
  constructor
  · have : (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ (Nat.count Nat.Prime ⌈x⌉₊ : ℝ) + 1 := by exact_mod_cast hpc_le
    linarith
  · have : (Nat.count Nat.Prime ⌈x⌉₊ : ℝ) ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ) := by exact_mod_cast hc_le
    linarith

/-- Uniform interval prime-counting estimate on `[Y/2, Y]` where `Y = 2^(ℓ/2)`:
for every `B : ℕ`, there exists `C > 0` such that eventually in `ℓ`, for all
`Y/2 ≤ a ≤ b ≤ Y`,
`|#{i < 2^ℓ : a ≤ p_i < b} - (li(b) - li(a))| ≤ C * Y / ℓ^B`. -/
theorem primeCount_Ico_sub_logIntegral_le (B : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ ℓ : ℕ in atTop, ∀ a b : ℝ,
      (2 : ℝ) ^ ((ℓ : ℝ) / 2) / 2 ≤ a → a ≤ b → b ≤ (2 : ℝ) ^ ((ℓ : ℝ) / 2) →
      |(((Finset.range (2 ^ ℓ)).filter fun i =>
          a ≤ (nthPrime i : ℝ) ∧ (nthPrime i : ℝ) < b).card : ℝ) -
        (logIntegral b - logIntegral a)| ≤
        C * ((2 : ℝ) ^ ((ℓ : ℝ) / 2) / (ℓ : ℝ) ^ B) := by
  obtain ⟨C₀, hC₀_ev⟩ := (primeCounting_sub_logIntegral_isBigO_div_log_pow B).bound
  rw [Filter.eventually_atTop] at hC₀_ev
  obtain ⟨X₀, hX₀⟩ := hC₀_ev
  set C₁ := max C₀ 1
  have hC₁_pos : 0 < C₁ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hC₁_ge : C₀ ≤ C₁ := le_max_left _ _
  -- log(Y/2) ≥ (log 2 / 4) * ℓ for ℓ ≥ 4
  set cL : ℝ := Real.log 2 / 4
  have hcL_pos : 0 < cL := div_pos (Real.log_pos (by norm_num)) (by norm_num)
  set C : ℝ := 2 * C₁ / cL ^ B + 2
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, ?_⟩
  -- Need 2^(ℓ/2) / 2 ≥ max X₀ 4 and ℓ^B ≤ 2^(ℓ/2)
  have hY_tendsto : Tendsto (fun ℓ : ℕ => (2 : ℝ) ^ ((ℓ : ℝ) / 2)) atTop atTop := by
    have h1 : Tendsto (fun x : ℝ => (2 : ℝ) ^ (x / 2)) atTop atTop :=
      (tendsto_rpow_atTop_of_base_gt_one (2 : ℝ) (by norm_num)).comp
        (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2))
    exact h1.comp tendsto_natCast_atTop_atTop
  have hpow_dom : ∀ᶠ ℓ : ℕ in atTop, ((ℓ : ℝ) ^ B) ≤ (2 : ℝ) ^ ((ℓ : ℝ) / 2) := by
    have hlim : Tendsto (fun x : ℝ => x ^ B / Real.exp (Real.log 2 / 2 * x)) atTop (nhds 0) := by
      have h := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero B
      have hsc : Tendsto (fun x : ℝ => Real.log 2 / 2 * x) atTop atTop :=
        Tendsto.const_mul_atTop (div_pos (Real.log_pos (by norm_num)) (by norm_num)) tendsto_id
      have hcomp := h.comp hsc
      have hconst := hcomp.const_mul (((Real.log 2 / 2) ^ B)⁻¹)
      rw [mul_zero] at hconst
      refine hconst.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x _
      have hc : (Real.log 2 / 2 : ℝ) ≠ 0 := ne_of_gt (div_pos (Real.log_pos (by norm_num)) (by norm_num))
      rw [Function.comp_apply, mul_pow, Real.exp_neg, div_eq_mul_inv]
      field_simp [hc]
    have hnat := hlim.comp tendsto_natCast_atTop_atTop
    filter_upwards [hnat.eventually (Metric.ball_mem_nhds 0 zero_lt_one),
      eventually_ge_atTop 1] with ℓ hℓ hℓ1
    have h2eq : (2 : ℝ) ^ ((ℓ : ℝ) / 2) = Real.exp (Real.log 2 / 2 * (ℓ : ℝ)) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      ring_nf
    rw [Function.comp_apply, ← h2eq, dist_zero_right, Real.norm_eq_abs,
      abs_of_pos (div_pos (pow_pos (by exact_mod_cast hℓ1 : (0 : ℝ) < ℓ) B)
        (Real.rpow_pos_of_pos (by norm_num) _))] at hℓ
    exact le_of_lt ((div_lt_one (Real.rpow_pos_of_pos (by norm_num) _)).mp hℓ)
  filter_upwards [hY_tendsto.eventually (eventually_ge_atTop (2 * max X₀ 4)),
    hpow_dom, eventually_ge_atTop 4] with ℓ hY hdom hℓ4
  intro a b ha hab hb
  set Y : ℝ := (2 : ℝ) ^ ((ℓ : ℝ) / 2)
  have hY_pos : 0 < Y := Real.rpow_pos_of_pos (by norm_num) _
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (by omega : 0 < ℓ)
  have ha_ge : max X₀ 4 ≤ a := by linarith
  have ha_X₀ : X₀ ≤ a := le_trans (le_max_left _ _) ha_ge
  have hb_X₀ : X₀ ≤ b := le_trans ha_X₀ hab
  have ha_ge4 : 4 ≤ a := le_trans (le_max_right _ _) ha_ge
  have hb_ge4 : 4 ≤ b := le_trans ha_ge4 hab
  have hY_le_pow : Y ≤ ((2 ^ ℓ : ℕ) : ℝ) := by
    have h2 : ((2 ^ ℓ : ℕ) : ℝ) = (2 : ℝ) ^ (ℓ : ℝ) := by norm_cast
    rw [h2]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hcard := primeCount_Ico_eq_count_sub (a := a) (le_trans hb hY_le_pow)
  have hmono_cnt : Nat.count Nat.Prime ⌈a⌉₊ ≤ Nat.count Nat.Prime ⌈b⌉₊ :=
    Nat.count_monotone Nat.Prime (Nat.ceil_mono hab)
  have hcard_cast : (((Finset.range (2 ^ ℓ)).filter fun i =>
      a ≤ (nthPrime i : ℝ) ∧ (nthPrime i : ℝ) < b).card : ℝ) =
      (Nat.count Nat.Prime ⌈b⌉₊ : ℝ) - (Nat.count Nat.Prime ⌈a⌉₊ : ℝ) := by
    rw [hcard, Nat.cast_sub hmono_cnt]
  have hlog_lb : ∀ x : ℝ, Y / 2 ≤ x → cL * (ℓ : ℝ) ≤ Real.log x := by
    intro x hx
    have hlogY : Real.log (Y / 2) = ((ℓ : ℝ) / 2 - 1) * Real.log 2 := by
      rw [Real.log_div (ne_of_gt hY_pos) (by norm_num),
        Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
      ring
    have hℓ_ge4 : (4 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ4
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    calc
      cL * (ℓ : ℝ) = (Real.log 2 / 4) * (ℓ : ℝ) := rfl
      _ ≤ ((ℓ : ℝ) / 2 - 1) * Real.log 2 := by nlinarith
      _ = Real.log (Y / 2) := hlogY.symm
      _ ≤ Real.log x := Real.log_le_log (by positivity) hx
  have herr : ∀ x : ℝ, Y / 2 ≤ x → x ≤ Y → X₀ ≤ x →
      |(Nat.primeCounting ⌊x⌋₊ : ℝ) - logIntegral x| ≤ (C₁ / cL ^ B) * (Y / (ℓ : ℝ) ^ B) := by
    intro x hx1 hx2 hxX₀
    have hx_pos : 0 < x := by linarith [hY_pos]
    have hlogx_ge : cL * (ℓ : ℝ) ≤ Real.log x := hlog_lb x hx1
    have hlogx_pos : 0 < Real.log x := lt_of_lt_of_le (mul_pos hcL_pos hℓ_pos) hlogx_ge
    have h := hX₀ x hxX₀
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (div_pos hx_pos (pow_pos hlogx_pos B))] at h
    calc
      |(Nat.primeCounting ⌊x⌋₊ : ℝ) - logIntegral x|
        ≤ C₁ * (x / (Real.log x) ^ B) :=
          le_trans h (mul_le_mul_of_nonneg_right hC₁_ge (by positivity))
      _ ≤ C₁ * (Y / (cL * (ℓ : ℝ)) ^ B) := by
          apply mul_le_mul_of_nonneg_left _ (le_of_lt hC₁_pos)
          have hpow : (cL * (ℓ : ℝ)) ^ B ≤ (Real.log x) ^ B :=
            pow_le_pow_left₀ (le_of_lt (mul_pos hcL_pos hℓ_pos)) hlogx_ge B
          exact le_trans (div_le_div_of_nonneg_right hx2 (by positivity))
            (div_le_div_of_nonneg_left (le_of_lt hY_pos) (pow_pos (mul_pos hcL_pos hℓ_pos) B) hpow)
      _ = (C₁ / cL ^ B) * (Y / (ℓ : ℝ) ^ B) := by
          rw [mul_pow]; ring
  have ha_err := herr a ha (le_trans hab hb) ha_X₀
  have hb_err := herr b (le_trans ha hab) hb hb_X₀
  have ha_ceil := abs_count_ceil_sub_primeCounting_floor_le_one a
  have hb_ceil := abs_count_ceil_sub_primeCounting_floor_le_one b
  have h1_le : 1 ≤ Y / (ℓ : ℝ) ^ B := (le_div_iff₀ (pow_pos hℓ_pos B)).mpr (by linarith)
  rw [hcard_cast]
  have hdecomp : ((Nat.count Nat.Prime ⌈b⌉₊ : ℝ) - (Nat.count Nat.Prime ⌈a⌉₊ : ℝ)) -
      (logIntegral b - logIntegral a) =
      ((Nat.count Nat.Prime ⌈b⌉₊ : ℝ) - (Nat.primeCounting ⌊b⌋₊ : ℝ)) +
      ((Nat.primeCounting ⌊b⌋₊ : ℝ) - logIntegral b) -
      ((Nat.count Nat.Prime ⌈a⌉₊ : ℝ) - (Nat.primeCounting ⌊a⌋₊ : ℝ)) -
      ((Nat.primeCounting ⌊a⌋₊ : ℝ) - logIntegral a) := by ring
  rw [hdecomp]
  have htri : ∀ p q r s : ℝ, |p + q - r - s| ≤ |p| + |q| + |r| + |s| := by
    intro p q r s
    have t1 := abs_sub (p + q - r) s
    have t2 := abs_sub (p + q) r
    have t3 := abs_add_le p q
    linarith
  have hle := htri
    ((Nat.count Nat.Prime ⌈b⌉₊ : ℝ) - (Nat.primeCounting ⌊b⌋₊ : ℝ))
    ((Nat.primeCounting ⌊b⌋₊ : ℝ) - logIntegral b)
    ((Nat.count Nat.Prime ⌈a⌉₊ : ℝ) - (Nat.primeCounting ⌊a⌋₊ : ℝ))
    ((Nat.primeCounting ⌊a⌋₊ : ℝ) - logIntegral a)
  have hC_eq : C * (Y / (ℓ : ℝ) ^ B) =
      2 * ((C₁ / cL ^ B) * (Y / (ℓ : ℝ) ^ B)) + 2 * (Y / (ℓ : ℝ) ^ B) := by
    dsimp [C]; ring
  linarith

/-- Symmetric difference between `refPrimeIndices ℓ` and `bitCellCohort ℓ α` is at most
`2 * ⌊2 * cStar * √(2^(ℓ/2))⌋₊` for all `ℓ ≥ 6` and `α ∈ [0, 1]`. -/
theorem bitCellCohort_symmDiff_ref_le {ℓ : ℕ} {α : ℝ}
    (hℓ : 6 ≤ ℓ) (_hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    let Y : ℝ := (2 : ℝ) ^ ((ℓ : ℝ) / 2)
    let K : ℕ := ⌊2 * cStar * Real.sqrt Y⌋₊
    (refPrimeIndices ℓ \ bitCellCohort ℓ α).card +
      (bitCellCohort ℓ α \ refPrimeIndices ℓ).card ≤ 2 * K := by
  intro Y K
  have hY_pos : 0 < Y := Real.rpow_pos_of_pos (by norm_num) _
  have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  set a : ℝ := Y / Real.sqrt 2
  have ha_pos : 0 < a := div_pos hY_pos hsq2_pos
  have ha_le_Y : a ≤ Y := by
    have h1 : (1 : ℝ) ≤ Real.sqrt 2 := by
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt 2 := Real.sqrt_le_sqrt (by norm_num)
    exact div_le_self (le_of_lt hY_pos) h1
  set S : Finset ℕ := (Finset.range (2 ^ ℓ)).filter fun i => (nthPrime i : ℝ) < Y
  have hY_sq : Y ^ 2 = ((2 ^ ℓ : ℕ) : ℝ) := by
    dsimp [Y]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have hmul : (ℓ : ℝ) / 2 * (2 : ℕ) = (ℓ : ℝ) := by push_cast; ring
    rw [hmul, Real.rpow_natCast]
    norm_cast
  have ha_sq : a ^ 2 = ((2 ^ (ℓ - 1) : ℕ) : ℝ) := by
    dsimp [a]
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), hY_sq]
    have hpow : (2 ^ ℓ : ℕ) = 2 ^ (ℓ - 1) * 2 := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ ℓ), pow_succ]
    rw [hpow]
    push_cast
    ring
  have ha_gt2 : (2 : ℝ) < a := by
    have h8 : (8 : ℝ) ≤ Y := by
      have h3 : (3 : ℝ) ≤ (ℓ : ℝ) / 2 := by
        have : (6 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
        linarith
      calc (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) := by norm_num
        _ ≤ (2 : ℝ) ^ ((ℓ : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le (by norm_num) h3
    have hsq2_lt2 : Real.sqrt 2 < 2 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    rw [lt_div_iff₀ hsq2_pos]
    linarith
  have hk_bound : ∀ i ∈ S, rankRule ℓ α (nthPrime i) ≤ K := by
    intro i hi
    simp only [S, Finset.mem_filter] at hi
    dsimp [rankRule, K]
    apply Nat.floor_mono
    have hc_pos : 0 < cStar := by
      dsimp [cStar]
      exact div_pos zero_lt_one (mul_pos hsq2_pos (Real.log_pos (by norm_num)))
    have hfac : 1 + α / (ℓ : ℝ) ≤ 2 := by
      have hℓ1 : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast (by omega : 1 ≤ ℓ)
      have : α / (ℓ : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      linarith
    have hsq_le : Real.sqrt (nthPrime i : ℝ) ≤ Real.sqrt Y := Real.sqrt_le_sqrt (le_of_lt hi.2)
    have h1 : cStar * (1 + α / (ℓ : ℝ)) ≤ 2 * cStar := by nlinarith
    exact mul_le_mul h1 hsq_le (Real.sqrt_nonneg _) (by positivity)
  have hsymm := cohort_symmDiff_card_le S (fun i => rankRule ℓ α (nthPrime i)) K ha_pos ha_le_Y hk_bound
  set A := S.filter fun i => a ≤ (nthPrime i : ℝ) ∧ (nthPrime i : ℝ) < Y
  set B := S.filter fun i =>
    a ^ 2 ≤ (nthPrime i : ℝ) * (nthPrime (i + rankRule ℓ α (nthPrime i)) : ℝ) ∧
    (nthPrime i : ℝ) * (nthPrime (i + rankRule ℓ α (nthPrime i)) : ℝ) < Y ^ 2
  have hA_eq : refPrimeIndices ℓ = A := by
    ext i
    simp only [refPrimeIndices, A, S, Finset.mem_filter, Y, a]
    tauto
  have hB_sub : bitCellCohort ℓ α ⊆ B := by
    intro i hi
    simp only [bitCellCohort, B, S, Finset.mem_filter] at hi ⊢
    rcases hi with ⟨hir, _, hlo, hhi⟩
    have hlo_r : a ^ 2 ≤ (nthPrime i : ℝ) * (nthPrime (i + rankRule ℓ α (nthPrime i)) : ℝ) := by
      rw [ha_sq]; exact_mod_cast hlo
    have hhi_r : (nthPrime i : ℝ) * (nthPrime (i + rankRule ℓ α (nthPrime i)) : ℝ) < Y ^ 2 := by
      rw [hY_sq]; exact_mod_cast hhi
    have hle_pq : (nthPrime i : ℝ) ≤ (nthPrime (i + rankRule ℓ α (nthPrime i)) : ℝ) := by
      exact_mod_cast (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone
        (Nat.le_add_right i _)
    have hp_lt_Y : (nthPrime i : ℝ) < Y := by
      by_contra hge
      push Not at hge
      nlinarith
    exact ⟨⟨hir, hp_lt_Y⟩, hlo_r, hhi_r⟩
  have hAB_sub : A ∩ B ⊆ bitCellCohort ℓ α := by
    intro i hi
    simp only [A, B, S, bitCellCohort, Finset.mem_inter, Finset.mem_filter] at hi ⊢
    rcases hi with ⟨⟨⟨hir, _⟩, ha_le, _⟩, ⟨_, hlo_r, hhi_r⟩⟩
    have hp_gt2 : 2 < nthPrime i := by
      have : (2 : ℝ) < (nthPrime i : ℝ) := lt_of_lt_of_le ha_gt2 ha_le
      exact_mod_cast this
    have hlo : 2 ^ (ℓ - 1) ≤ nthPrime i * nthPrime (i + rankRule ℓ α (nthPrime i)) := by
      rw [ha_sq] at hlo_r; exact_mod_cast hlo_r
    have hhi : nthPrime i * nthPrime (i + rankRule ℓ α (nthPrime i)) < 2 ^ ℓ := by
      rw [hY_sq] at hhi_r; exact_mod_cast hhi_r
    exact ⟨hir, hp_gt2, hlo, hhi⟩
  have h1 : refPrimeIndices ℓ \ bitCellCohort ℓ α ⊆ A \ B := by
    intro i hi
    rw [Finset.mem_sdiff, hA_eq] at hi
    rw [Finset.mem_sdiff]
    refine ⟨hi.1, fun hiB => hi.2 (hAB_sub (Finset.mem_inter.mpr ⟨hi.1, hiB⟩))⟩
  have h2 : bitCellCohort ℓ α \ refPrimeIndices ℓ ⊆ B \ A := by
    intro i hi
    rw [Finset.mem_sdiff, hA_eq] at hi
    rw [Finset.mem_sdiff]
    exact ⟨hB_sub hi.1, hi.2⟩
  have hc1 := Finset.card_le_card h1
  have hc2 := Finset.card_le_card h2
  omega

/-- Eventually in `ℓ`, `refPrimeIndices ℓ` and `bitCellCohort ℓ α` (uniformly for `α ∈ [0, 1]`)
have cardinality bounded below by `(1/8) * Y / ℓ` (in particular, `0 < (bitCellCohort ℓ α).card`). -/
theorem cohort_cards_lower_and_upper :
    ∀ᶠ ℓ : ℕ in atTop,
      let Y : ℝ := (2 : ℝ) ^ ((ℓ : ℝ) / 2)
      (1 / 4 : ℝ) * (Y / (ℓ : ℝ)) ≤ ((refPrimeIndices ℓ).card : ℝ) ∧
      ((refPrimeIndices ℓ).card : ℝ) ≤ 4 * (Y / (ℓ : ℝ)) ∧
      ∀ α : ℝ, 0 ≤ α → α ≤ 1 →
        (1 / 8 : ℝ) * (Y / (ℓ : ℝ)) ≤ ((bitCellCohort ℓ α).card : ℝ) ∧
        0 < (bitCellCohort ℓ α).card := by
  obtain ⟨C, hC_pos, hcnt⟩ := primeCount_Ico_sub_logIntegral_le 2
  -- Need C / ℓ ≤ 1/8 and 4 * cStar * ℓ / √Y ≤ 1/8
  have hsq_dom : ∀ᶠ ℓ : ℕ in atTop,
      4 * cStar * (ℓ : ℝ) ≤ (1 / 8 : ℝ) * Real.sqrt ((2 : ℝ) ^ ((ℓ : ℝ) / 2)) := by
    have hlim : Tendsto (fun x : ℝ => x / Real.exp (Real.log 2 / 4 * x)) atTop (nhds 0) := by
      have h := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
      have hsc : Tendsto (fun x : ℝ => Real.log 2 / 4 * x) atTop atTop :=
        Tendsto.const_mul_atTop (div_pos (Real.log_pos (by norm_num)) (by norm_num)) tendsto_id
      have hcomp := (h.comp hsc).const_mul ((Real.log 2 / 4)⁻¹)
      rw [mul_zero] at hcomp
      refine hcomp.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x _
      have hc : (Real.log 2 / 4 : ℝ) ≠ 0 := ne_of_gt (div_pos (Real.log_pos (by norm_num)) (by norm_num))
      rw [Function.comp_apply, pow_one, Real.exp_neg, div_eq_mul_inv]
      field_simp [hc]
    have hc_pos : 0 < cStar := by
      dsimp [cStar]
      exact div_pos zero_lt_one (mul_pos (Real.sqrt_pos.mpr (by norm_num)) (Real.log_pos (by norm_num)))
    have heps : (0 : ℝ) < (1 / 8) / (4 * cStar) := by positivity
    have hnat := hlim.comp tendsto_natCast_atTop_atTop
    filter_upwards [hnat.eventually (Metric.ball_mem_nhds 0 heps),
      eventually_ge_atTop 1] with ℓ hℓ hℓ1
    have hsq_eq : Real.sqrt ((2 : ℝ) ^ ((ℓ : ℝ) / 2)) = Real.exp (Real.log 2 / 4 * (ℓ : ℝ)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      ring_nf
    have hsq_pos : 0 < Real.sqrt ((2 : ℝ) ^ ((ℓ : ℝ) / 2)) :=
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos (by norm_num) _)
    rw [Function.comp_apply, ← hsq_eq, dist_zero_right, Real.norm_eq_abs,
      abs_of_pos (div_pos (by exact_mod_cast hℓ1 : (0 : ℝ) < ℓ) hsq_pos)] at hℓ
    have h1 := (div_lt_iff₀ hsq_pos).mp hℓ
    have h2 : 4 * cStar * (ℓ : ℝ) < 4 * cStar * (((1 / 8) / (4 * cStar)) * Real.sqrt ((2 : ℝ) ^ ((ℓ : ℝ) / 2))) :=
      mul_lt_mul_of_pos_left h1 (by positivity)
    have h3 : 4 * cStar * (((1 / 8) / (4 * cStar)) * Real.sqrt ((2 : ℝ) ^ ((ℓ : ℝ) / 2))) =
        (1 / 8 : ℝ) * Real.sqrt ((2 : ℝ) ^ ((ℓ : ℝ) / 2)) := by
      field_simp [ne_of_gt hc_pos]
    linarith
  filter_upwards [hcnt, hsq_dom, eventually_ge_atTop (max 16 (Nat.ceil (16 * C) + 1))] with ℓ hℓ_cnt hℓ_sq hℓ_ge
  set Y : ℝ := (2 : ℝ) ^ ((ℓ : ℝ) / 2)
  have hY_pos : 0 < Y := Real.rpow_pos_of_pos (by norm_num) _
  have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hℓ16 : 16 ≤ ℓ := le_trans (le_max_left _ _) hℓ_ge
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (by omega : 0 < ℓ)
  have ha_ge : Y / 2 ≤ Y / Real.sqrt 2 := by
    apply div_le_div_of_nonneg_left (le_of_lt hY_pos) hsq2_pos
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have ha_le : Y / Real.sqrt 2 ≤ Y := by
    have h1 : (1 : ℝ) ≤ Real.sqrt 2 := by
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt 2 := Real.sqrt_le_sqrt (by norm_num)
    exact div_le_self (le_of_lt hY_pos) h1
  have hY_ge8 : 8 ≤ Y := by
    have h3 : (3 : ℝ) ≤ (ℓ : ℝ) / 2 := by
      have : (16 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ16
      linarith
    calc (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) := by norm_num
      _ ≤ (2 : ℝ) ^ ((ℓ : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le (by norm_num) h3
  have ha_ge2 : 2 ≤ Y / Real.sqrt 2 := by
    have hsq2_lt2 : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    rw [le_div_iff₀ hsq2_pos]; linarith
  have hli_bds := logIntegral_sub_bounds ha_ge2 ha_le
  have hlogY : Real.log Y = ((ℓ : ℝ) / 2) * Real.log 2 := by
    dsimp [Y]
    rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
  have hlog2_le1 : Real.log 2 < 1 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
  have hlog2_ge : (1 / 2 : ℝ) < Real.log 2 := by
    have h := Real.log_two_gt_d9
    linarith
  have hsq2_gt : (1.4 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsq2_lt : Real.sqrt 2 < 1.5 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  -- Lower bound on li(Y) - li(Y/√2): ≥ (Y - Y/√2) / log Y ≥ (1/4 * Y) / (ℓ/2) = (1/2) * Y / ℓ
  have hli_lb : (1 / 2 : ℝ) * (Y / (ℓ : ℝ)) ≤ logIntegral Y - logIntegral (Y / Real.sqrt 2) := by
    have hnum : (1 / 4 : ℝ) * Y ≤ Y - Y / Real.sqrt 2 := by
      have : Y / Real.sqrt 2 ≤ (3 / 4 : ℝ) * Y := by
        rw [div_le_iff₀ hsq2_pos]; nlinarith
      linarith
    have hden : Real.log Y ≤ (ℓ : ℝ) / 2 := by
      rw [hlogY]; nlinarith
    have hlogY_pos : 0 < Real.log Y := by rw [hlogY]; positivity
    calc
      (1 / 2 : ℝ) * (Y / (ℓ : ℝ)) = ((1 / 4 : ℝ) * Y) / ((ℓ : ℝ) / 2) := by ring
      _ ≤ (Y - Y / Real.sqrt 2) / Real.log Y := by
          exact le_trans (div_le_div_of_nonneg_right hnum (by positivity))
            (div_le_div_of_nonneg_left (by positivity) hlogY_pos hden)
      _ ≤ logIntegral Y - logIntegral (Y / Real.sqrt 2) := hli_bds.1
  -- Upper bound on li(Y) - li(Y/√2): ≤ Y / log(Y/√2) ≤ 3 * Y / ℓ
  have hli_ub : logIntegral Y - logIntegral (Y / Real.sqrt 2) ≤ 3 * (Y / (ℓ : ℝ)) := by
    have hlog_a : (ℓ : ℝ) / 6 ≤ Real.log (Y / Real.sqrt 2) := by
      rw [Real.log_div (ne_of_gt hY_pos) (ne_of_gt hsq2_pos), hlogY,
        Real.log_sqrt (by norm_num)]
      have hℓ16_r : (16 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ16
      nlinarith
    have hlog_a_pos : 0 < Real.log (Y / Real.sqrt 2) := by linarith
    have hnum : Y - Y / Real.sqrt 2 ≤ (1 / 2 : ℝ) * Y := by
      have : (1 / 2 : ℝ) * Y ≤ Y / Real.sqrt 2 := by
        rw [le_div_iff₀ hsq2_pos]; nlinarith
      linarith
    calc
      logIntegral Y - logIntegral (Y / Real.sqrt 2)
        ≤ (Y - Y / Real.sqrt 2) / Real.log (Y / Real.sqrt 2) := hli_bds.2
      _ ≤ ((1 / 2 : ℝ) * Y) / ((ℓ : ℝ) / 6) := by
          exact le_trans (div_le_div_of_nonneg_right hnum (le_of_lt hlog_a_pos))
            (div_le_div_of_nonneg_left (by positivity) (by positivity) hlog_a)
      _ = 3 * (Y / (ℓ : ℝ)) := by ring
  have herr := hℓ_cnt (Y / Real.sqrt 2) Y ha_ge ha_le (le_refl Y)
  have herr_small : C * (Y / (ℓ : ℝ) ^ 2) ≤ (1 / 8 : ℝ) * (Y / (ℓ : ℝ)) := by
    have hCℓ : 16 * C ≤ (ℓ : ℝ) := by
      have h1 : Nat.ceil (16 * C) ≤ ℓ := by
        have := le_trans (le_max_right 16 _) hℓ_ge; omega
      exact le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
    have h1 : C / (ℓ : ℝ) ≤ 1 / 8 := by
      rw [div_le_iff₀ hℓ_pos]; linarith
    have h2 : C * (Y / (ℓ : ℝ) ^ 2) = (C / (ℓ : ℝ)) * (Y / (ℓ : ℝ)) := by ring
    rw [h2]
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  have href_eq : ((Finset.range (2 ^ ℓ)).filter fun i =>
      Y / Real.sqrt 2 ≤ (nthPrime i : ℝ) ∧ (nthPrime i : ℝ) < Y) = refPrimeIndices ℓ := rfl
  rw [href_eq, abs_le] at herr
  have href_lb : (1 / 4 : ℝ) * (Y / (ℓ : ℝ)) ≤ ((refPrimeIndices ℓ).card : ℝ) := by linarith
  have href_ub : ((refPrimeIndices ℓ).card : ℝ) ≤ 4 * (Y / (ℓ : ℝ)) := by linarith
  refine ⟨href_lb, href_ub, ?_⟩
  intro α hα0 hα1
  have hsymm := bitCellCohort_symmDiff_ref_le (by omega : 6 ≤ ℓ) hα0 hα1
  set K : ℕ := ⌊2 * cStar * Real.sqrt Y⌋₊
  have hK_le : (2 * K : ℝ) ≤ 4 * cStar * Real.sqrt Y := by
    have : (K : ℝ) ≤ 2 * cStar * Real.sqrt Y := Nat.floor_le (by
      have hc_pos : 0 < cStar := by
        dsimp [cStar]
        exact div_pos zero_lt_one (mul_pos hsq2_pos (Real.log_pos (by norm_num)))
      positivity)
    linarith
  have h2K_small : (2 * K : ℝ) ≤ (1 / 8 : ℝ) * (Y / (ℓ : ℝ)) := by
    have hsq_sq : Real.sqrt Y * Real.sqrt Y = Y := Real.mul_self_sqrt (le_of_lt hY_pos)
    have h1 : 4 * cStar * Real.sqrt Y * (ℓ : ℝ) ≤ (1 / 8 : ℝ) * Y := by
      have := mul_le_mul_of_nonneg_right hℓ_sq (Real.sqrt_nonneg Y)
      nlinarith
    have h2 : 4 * cStar * Real.sqrt Y ≤ (1 / 8 : ℝ) * (Y / (ℓ : ℝ)) := by
      rw [show (1 / 8 : ℝ) * (Y / (ℓ : ℝ)) = ((1 / 8 : ℝ) * Y) / (ℓ : ℝ) by ring,
        le_div_iff₀ hℓ_pos]
      exact h1
    linarith
  have hcard_diff : (refPrimeIndices ℓ).card ≤ (bitCellCohort ℓ α).card + 2 * K := by
    have hsub : refPrimeIndices ℓ ⊆ bitCellCohort ℓ α ∪ (refPrimeIndices ℓ \ bitCellCohort ℓ α) := by
      intro i hi
      by_cases h : i ∈ bitCellCohort ℓ α
      · exact Finset.mem_union_left _ h
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hi, h⟩)
    have h1 := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
    have hsymm' : (refPrimeIndices ℓ \ bitCellCohort ℓ α).card +
        (bitCellCohort ℓ α \ refPrimeIndices ℓ).card ≤ 2 * K := hsymm
    omega
  have hcard_diff_r : ((refPrimeIndices ℓ).card : ℝ) ≤ ((bitCellCohort ℓ α).card : ℝ) + (2 * K : ℝ) := by
    exact_mod_cast hcard_diff
  have hcoh_lb : (1 / 8 : ℝ) * (Y / (ℓ : ℝ)) ≤ ((bitCellCohort ℓ α).card : ℝ) := by linarith
  have hcoh_pos : 0 < (bitCellCohort ℓ α).card := by
    have hpos_r : (0 : ℝ) < ((bitCellCohort ℓ α).card : ℝ) := lt_of_lt_of_le (by positivity) hcoh_lb
    exact_mod_cast hpos_r
  exact ⟨hcoh_lb, hcoh_pos⟩

end FermatRank
