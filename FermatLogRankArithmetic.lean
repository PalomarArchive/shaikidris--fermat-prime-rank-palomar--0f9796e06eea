module
public import FermatStepModelError
public import FermatStepLadderArithmetic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
@[expose] public section

/-!
# The logarithmic-rank quadratic model

The exact step, evaluated at a logarithmically growing reference span, differs
from its quadratic weight by a bounded amount at typical starts.
-/

namespace FermatRank

open Filter Asymptotics

private theorem abs_step_sub_model_of_dual_span {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp2 : 2 < p) (hpq : p < q) {c A u v : ℝ} (hc : 0 ≤ c) (hA : 0 ≤ A)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hvu : v ≤ u) (hprod : u * v = p)
    (hcube : u ^ 3 ≤ (p : ℝ) ^ 2) (hspan : |(q : ℝ) - p - c * u| ≤ A * v) :
    |(fermatStepCount p q : ℝ) - (c * u) ^ 2 / (16 * p)| ≤
      1 + (c + A) ^ 3 / 32 + A * (2 * c + A) / 16 := by
  let d : ℝ := (q : ℝ) - p
  have hpR : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have hd : 0 ≤ d := sub_nonneg.mpr (by exact_mod_cast hpq.le)
  change |d - c * u| ≤ A * v at hspan
  have hcap : d ≤ (c + A) * u := by
    nlinarith only [(abs_le.mp hspan).2, mul_le_mul_of_nonneg_left hvu hA]
  have hcube' : d ^ 3 / (32 * (p : ℝ) ^ 2) ≤ (c + A) ^ 3 / 32 := calc
    _ ≤ ((c + A) * u) ^ 3 / (32 * (p : ℝ) ^ 2) :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ hd hcap 3) (by positivity)
    _ = (c + A) ^ 3 / 32 * (u ^ 3 / (p : ℝ) ^ 2) := by ring
    _ ≤ (c + A) ^ 3 / 32 * 1 := mul_le_mul_of_nonneg_left
      ((div_le_iff₀ (by positivity : 0 < (p : ℝ) ^ 2)).2 (by simpa using hcube)) (by positivity)
    _ = _ := mul_one _
  have hdiff : |d - c * u| * (d + c * u) / (16 * p) ≤ A * (2 * c + A) / 16 := calc
    _ ≤ (A * v) * ((2 * c + A) * u) / (16 * p) := div_le_div_of_nonneg_right
      (mul_le_mul hspan (by nlinarith only [hcap]) (by positivity) (by positivity)) (by positivity)
    _ = (A * (2 * c + A) / 16) * (u * v / p) := by ring
    _ = _ := by rw [hprod, div_self hpR.ne', mul_one]
  exact (abs_fermatStepCount_sub_quadratic_of_span hp hq hp2 hpq _ (by positivity)).trans
    (add_le_add (add_le_add le_rfl hcube') hdiff)

/-- For an absolute span error at most `A √p/(log p)^a`, the actual
Fermat step differs from `c²(log p)^(2a)/16` by a bounded amount. -/
theorem eventually_logRank_step_approximation (c a A : ℝ) (hc : 0 ≤ c) (ha : 0 < a) (hA : 0 ≤ A) :
    ∀ᶠ x : ℝ in atTop, ∀ p q : ℕ, x ≤ (p : ℝ) → p.Prime → q.Prime → 2 < p → p < q →
      |(q : ℝ) - p - c * (Real.sqrt (p : ℝ) * Real.log (p : ℝ) ^ a)| ≤
        A * (Real.sqrt (p : ℝ) * Real.log (p : ℝ) ^ (-a)) →
      |(fermatStepCount p q : ℝ) - c ^ 2 / 16 * Real.log (p : ℝ) ^ (2 * a)| ≤
        1 + (c + A) ^ 3 / 32 + A * (2 * c + A) / 16 := by
  have hsmall := (isLittleO_iff.mp (isLittleO_log_rpow_rpow_atTop (a * 3)
    (show (0 : ℝ) < 1 / 2 by norm_num))) (show (0 : ℝ) < 1 by norm_num)
  have hlog := Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ))
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hsmall.and hlog)
  filter_upwards [eventually_ge_atTop M] with x hx p q hpx hp hq hp2 hpq hspan
  let l := Real.log (p : ℝ)
  let P := Real.sqrt (p : ℝ)
  let u := P * l ^ a
  let v := P * l ^ (-a)
  have hpR : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  obtain ⟨hsmallp, hl⟩ := hM (p : ℝ) (hx.trans hpx)
  have hl' : 0 < l := by change 1 ≤ l at hl; linarith
  have hu : 0 ≤ u := by dsimp [u, P]; positivity
  have hv : 0 ≤ v := by dsimp [v, P]; positivity
  have hvu : v ≤ u := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hl (by linarith)) (Real.sqrt_nonneg _)
  have hP : P ^ 2 = (p : ℝ) := Real.sq_sqrt hpR.le
  have huv : u * v = (p : ℝ) := by
    dsimp only [u, v]
    calc
      _ = P ^ 2 * (l ^ a * l ^ (-a)) := by ring
      _ = _ := by rw [← Real.rpow_add hl', add_neg_cancel, Real.rpow_zero, mul_one, hP]
  have hpow : l ^ (a * 3) ≤ P := by
    change Real.log (p : ℝ) ^ (a * 3) ≤ Real.sqrt (p : ℝ)
    simpa only [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg (show 0 ≤ Real.log (p : ℝ) from hl'.le) (a * 3)),
      ← Real.sqrt_eq_rpow, Real.norm_of_nonneg (Real.sqrt_nonneg (p : ℝ))] using hsmallp
  have hcube : u ^ 3 ≤ (p : ℝ) ^ 2 := calc
    _ = P ^ 3 * (l ^ a) ^ (3 : ℕ) := by dsimp [u]; ring
    _ = P ^ 3 * l ^ (a * 3) := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_mul hl'.le, Real.rpow_natCast]
    _ ≤ P ^ 3 * P := mul_le_mul_of_nonneg_left hpow (by dsimp [P]; positivity)
    _ = _ := by rw [← hP]; ring
  have hquad : (c * u) ^ 2 / (16 * p) = c ^ 2 / 16 * l ^ (2 * a) := by
    dsimp only [u]
    rw [mul_pow, mul_pow, ← Real.rpow_two (l ^ a), ← Real.rpow_mul hl'.le, mul_comm a 2, hP]
    field_simp
  rw [← hquad]
  exact abs_step_sub_model_of_dual_span hp hq hp2 hpq hc hA hu hv hvu huv hcube hspan

private theorem rpow_sub_le_on_unit_interval {b t : ℝ} (hb : 0 ≤ b) (ht1 : 1 ≤ t) (ht2 : t ≤ 2) :
    |t ^ b - 1| ≤ (b * (1 + (2 : ℝ) ^ (b - 1))) * |t - 1| := by
  have hd (u : ℝ) (hu : u ∈ Set.Icc (1 : ℝ) 2) :
      HasDerivWithinAt (fun v : ℝ => v ^ b) (b * u ^ (b - 1)) (Set.Icc 1 2) u :=
    (Real.hasDerivAt_rpow_const (Or.inl (show (0 : ℝ) < u by linarith [hu.1]).ne')).hasDerivWithinAt
  have hbound (u : ℝ) (hu : u ∈ Set.Icc (1 : ℝ) 2) :
      ‖b * u ^ (b - 1)‖ ≤ b * (1 + (2 : ℝ) ^ (b - 1)) := by
    have hu0 : 0 < u := by linarith [hu.1]
    have hpow : u ^ (b - 1) ≤ 1 + (2 : ℝ) ^ (b - 1) := by
      by_cases hs : 0 ≤ b - 1
      · exact (Real.rpow_le_rpow hu0.le hu.2 hs).trans (le_add_of_nonneg_left zero_le_one)
      · have h := Real.rpow_le_rpow_of_nonpos zero_lt_one hu.1 (le_of_not_ge hs)
        rw [Real.one_rpow] at h
        exact h.trans (le_add_of_nonneg_right (by positivity))
    rw [Real.norm_of_nonneg (mul_nonneg hb (Real.rpow_nonneg hu0.le _))]
    exact mul_le_mul_of_nonneg_left hpow hb
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hbound (convex_Icc 1 2)
    (show (1 : ℝ) ∈ Set.Icc 1 2 by norm_num) (show t ∈ Set.Icc 1 2 from ⟨ht1, ht2⟩)
  simpa only [Real.norm_eq_abs, Real.one_rpow] using h

/-- Varying the starting prime within the dyadic block changes the power
of its logarithm by `O_b((log X)^(b-1))` with an explicit constant. -/
theorem abs_dyadic_log_rpow_sub_le {b X p : ℝ} (hb : 0 ≤ b) (hX : 2 ≤ X)
    (hp : X ≤ p) (hp2 : p ≤ 2 * X) :
    |Real.log p ^ b - Real.log X ^ b| ≤
      (b * (1 + (2 : ℝ) ^ (b - 1)) * Real.log 2) * Real.log X ^ (b - 1) := by
  let L := Real.log X
  let l := Real.log p
  have hX0 : 0 < X := by linarith
  have hL : 0 < L := Real.log_pos (by linarith)
  have hlL : L ≤ l := Real.log_le_log hX0 hp
  have hl : 0 < l := hL.trans_le hlL
  have h2L : Real.log 2 ≤ L := Real.log_le_log (by norm_num) hX
  have hdiff : l - L ≤ Real.log 2 := by
    have h := Real.log_le_log (hX0.trans_le hp) hp2
    rw [Real.log_mul (by norm_num) hX0.ne'] at h
    change l ≤ Real.log 2 + L at h
    linarith
  have hu1 : 1 ≤ l / L := (one_le_div hL).2 hlL
  have hu2 : l / L ≤ 2 := (div_le_iff₀ hL).2 (by linarith)
  have hcoef : 0 ≤ b * (1 + (2 : ℝ) ^ (b - 1)) := by positivity
  have hlpos : 0 ≤ l / L - 1 := sub_nonneg.mpr hu1
  have hLrp : 0 ≤ L ^ b := Real.rpow_nonneg hL.le b
  change |l ^ b - L ^ b| ≤ _
  rw [show l ^ b - L ^ b = L ^ b * ((l / L) ^ b - 1) by
    rw [Real.div_rpow hl.le hL.le]; field_simp,
    abs_mul, abs_of_nonneg hLrp]
  calc
    _ ≤ L ^ b * (b * (1 + (2 : ℝ) ^ (b - 1)) * |l / L - 1|) :=
      mul_le_mul_of_nonneg_left (rpow_sub_le_on_unit_interval hb hu1 hu2) hLrp
    _ ≤ L ^ b * (b * (1 + (2 : ℝ) ^ (b - 1)) * (Real.log 2 / L)) := by
      rw [abs_of_nonneg hlpos, div_sub_one hL.ne']
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right hdiff hL.le) hcoef) hLrp
    _ = _ := by
      change _ = _ * L ^ (b - 1)
      rw [Real.rpow_sub hL, Real.rpow_one]
      ring

end FermatRank
