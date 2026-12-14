module
public import FermatRank.ExactStep
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
@[expose] public section

/-!
# Quadratic approximation to the exact Fermat step count

There are two errors: rounding the parity-compatible search step and replacing
the square-root denominator by its value at the first prime.
-/

namespace FermatRank

open Filter
open scoped Topology

/-- The true step count is bounded above by the quadratic model plus one
and below by the same model minus the cubic span correction. -/
theorem fermatStepCount_quadratic_bounds {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp2 : 2 < p) (hpq : p < q) :
    let d : ℝ := (q : ℝ) - p
    d ^ 2 / (16 * p) - d ^ 3 / (32 * (p : ℝ) ^ 2) ≤ (fermatStepCount p q : ℝ) ∧
      (fermatStepCount p q : ℝ) ≤ 1 + d ^ 2 / (16 * p) := by
  dsimp only
  let d : ℝ := (q : ℝ) - p
  let a := Real.sqrt (q : ℝ) - Real.sqrt (p : ℝ)
  let b := Real.sqrt (q : ℝ) + Real.sqrt (p : ℝ)
  let s := b ^ 2
  have hpR : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have hpqR : (p : ℝ) ≤ q := by exact_mod_cast hpq.le
  have hd : 0 ≤ d := sub_nonneg.mpr hpqR
  have hsqrt := Real.sqrt_le_sqrt hpqR
  have hpsq := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) p)
  have hqsq := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) q)
  have hsleft : 4 * (p : ℝ) ≤ s := by
    have hb : 2 * Real.sqrt (p : ℝ) ≤ b := by dsimp [b]; linarith
    have hb2 := pow_le_pow_left₀ (by positivity : 0 ≤ 2 * Real.sqrt (p : ℝ)) hb 2
    change (2 * Real.sqrt (p : ℝ)) ^ 2 ≤ s at hb2
    nlinarith only [hb2, hpsq]
  have hsright : s ≤ 4 * (p : ℝ) + 2 * d := by
    dsimp [s, b, d]
    nlinarith only [hpsq, hqsq, sq_nonneg (Real.sqrt (q : ℝ) - Real.sqrt (p : ℝ))]
  have hs : 0 < s := (mul_pos (by norm_num) hpR).trans_le hsleft
  have hfactor : d = a * b := by dsimp [d, a, b]; nlinarith only [hpsq, hqsq]
  have hquadratic : a ^ 2 / 4 = d ^ 2 / (4 * s) := by
    rw [hfactor, mul_pow]
    have hb : b ≠ 0 := fun hb => hs.ne' (by simp [s, hb])
    change a ^ 2 / 4 = a ^ 2 * b ^ 2 / (4 * b ^ 2)
    field_simp [hb]
  have hround : a ^ 2 / 4 ≤ (fermatStepCount p q : ℝ) ∧
      (fermatStepCount p q : ℝ) ≤ 1 + a ^ 2 / 4 := by
    rw [fermatStepCount_eq hp hq hp2 hpq, Nat.cast_add, Nat.cast_one]
    refine ⟨?_, ?_⟩
    · linarith only [Nat.lt_floor_add_one (a ^ 2 / 4)]
    · exact add_le_add_right (Nat.floor_le (by positivity : 0 ≤ a ^ 2 / 4)) 1
  rw [hquadratic] at hround
  have hupper : d ^ 2 / (4 * s) ≤ d ^ 2 / (16 * p) :=
    div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
  have hdiff : d ^ 2 / (16 * p) - d ^ 2 / (4 * s) =
      d ^ 2 * (s - 4 * p) / (16 * p * s) := by
    field_simp
    ring
  have herror : d ^ 2 / (16 * p) - d ^ 2 / (4 * s) ≤ d ^ 3 / (32 * (p : ℝ) ^ 2) := by
    rw [hdiff]
    calc
      _ ≤ d ^ 2 * (2 * d) / (16 * p * s) := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)) (by positivity)
      _ ≤ d ^ 2 * (2 * d) / (16 * p * (4 * p)) := div_le_div_of_nonneg_left
        (by positivity) (by positivity) (mul_le_mul_of_nonneg_left hsleft (by positivity))
      _ = _ := by ring
  exact ⟨(sub_le_comm.mp herror).trans hround.1, hround.2.trans (add_le_add_right hupper 1)⟩

/-- The step count follows a given span asymptotic at any scale `s` that
is small relative to the starting prime and large relative to its square
root. All ratios use the actual integer step count and prime endpoints. -/
theorem tendsto_fermatStepCount_div_scale_sq_of_span
    {ι : Type*} {l : Filter ι} (p q : ι → ℕ) (s : ι → ℝ) (c : ℝ)
    (hprimes : ∀ᶠ i in l, (p i).Prime ∧ (q i).Prime ∧ 2 < p i ∧ p i < q i)
    (hs : ∀ᶠ i in l, 0 < s i)
    (hspan : Tendsto (fun i => ((q i : ℝ) - p i) / s i) l (𝓝 c))
    (hlocal : Tendsto (fun i => s i / (p i : ℝ)) l (𝓝 0))
    (hround : Tendsto (fun i => (p i : ℝ) / s i ^ 2) l (𝓝 0)) :
    Tendsto (fun i => (fermatStepCount (p i) (q i) : ℝ) / (s i ^ 2 / (p i : ℝ))) l (𝓝 (c ^ 2 / 16)) := by
  let d (i : ι) : ℝ := (q i : ℝ) - p i
  let m (i : ι) : ℝ := (d i / s i) ^ 2 / 16
  let e (i : ι) : ℝ := (d i / s i) ^ 3 * (s i / (p i : ℝ)) / 32
  let a (i : ι) : ℝ := (p i : ℝ) / s i ^ 2
  have hm : Tendsto m l (𝓝 (c ^ 2 / 16)) := (hspan.pow 2).div_const 16
  have he : Tendsto e l (𝓝 0) := by simpa using ((hspan.pow 3).mul hlocal).div_const 32
  have hlow : Tendsto (fun i => m i - e i) l (𝓝 (c ^ 2 / 16)) := by simpa using hm.sub he
  have hhigh : Tendsto (fun i => m i + a i) l (𝓝 (c ^ 2 / 16)) := by simpa using hm.add hround
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh
  · filter_upwards [hprimes, hs] with i hi hsi
    obtain ⟨hp, hq, hp2, hpq⟩ := hi
    have hpi : 0 < (p i : ℝ) := by exact_mod_cast hp.pos
    have h := (fermatStepCount_quadratic_bounds hp hq hp2 hpq).1
    change m i - e i ≤ _
    have heq : m i - e i = (d i ^ 2 / (16 * p i) - d i ^ 3 / (32 * (p i : ℝ) ^ 2)) /
        (s i ^ 2 / (p i : ℝ)) := by
      dsimp [m, e]
      field_simp
    rw [heq]
    exact div_le_div_of_nonneg_right h (by positivity)
  · filter_upwards [hprimes, hs] with i hi hsi
    obtain ⟨hp, hq, hp2, hpq⟩ := hi
    have hpi : 0 < (p i : ℝ) := by exact_mod_cast hp.pos
    have h := (fermatStepCount_quadratic_bounds hp hq hp2 hpq).2
    change _ ≤ m i + a i
    have heq : m i + a i = (1 + d i ^ 2 / (16 * p i)) / (s i ^ 2 / (p i : ℝ)) := by
      dsimp [m, a]
      field_simp
      ring
    rw [heq]
    exact div_le_div_of_nonneg_right h (by positivity)

private theorem tendsto_power_log_scale_div (β : ℝ) (hβ : β < 1) :
    Tendsto (fun x : ℝ => x ^ β * Real.log x / x) atTop (𝓝 0) := by
  refine ((isLittleO_log_rpow_atTop (sub_pos.mpr hβ)).tendsto_div_nhds_zero).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [Real.rpow_sub hx, Real.rpow_one]
  field_simp [ne_of_gt (Real.rpow_pos_of_pos hx β)]

private theorem tendsto_div_power_log_scale_sq (β : ℝ) (hβ : 1 / 2 ≤ β) :
    Tendsto (fun x : ℝ => x / (x ^ β * Real.log x) ^ 2) atTop (𝓝 0) := by
  have hlogSq : Tendsto (fun x : ℝ => Real.log x ^ (2 : ℕ)) atTop atTop := by
    simpa only [Function.comp_def, Real.rpow_two] using (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2)).comp
      Real.tendsto_log_atTop
  apply squeeze_zero' (g := fun x : ℝ => (Real.log x ^ (2 : ℕ))⁻¹) ?_ ?_ hlogSq.inv_tendsto_atTop
  · filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
    positivity
  · filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
    have hx1 : 1 ≤ x := by linarith
    have hx0 : 0 < x := by linarith
    have hl : 0 < Real.log x := Real.log_pos (by linarith)
    have hp : x ≤ (x ^ β) ^ (2 : ℕ) := calc
      _ = x ^ (1 : ℝ) := (Real.rpow_one x).symm
      _ ≤ x ^ (β * 2) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
      _ = _ := by rw [Real.rpow_mul hx0.le, Real.rpow_two]
    rw [mul_pow, ← one_div]
    calc
      _ ≤ (x ^ β) ^ (2 : ℕ) / ((x ^ β) ^ (2 : ℕ) * Real.log x ^ 2) :=
        div_le_div_of_nonneg_right hp (by positivity)
      _ = _ := by field_simp

/-- At a power-rank span scale, convergence of the normalized prime span
implies convergence of the actual normalized Fermat step count. -/
theorem tendsto_fermatStepCount_power_rank_of_span
    {ι : Type*} {l : Filter ι} (p q : ι → ℕ) (c β : ℝ) (hβ : 1 / 2 ≤ β) (hβ' : β < 1)
    (hpInf : Tendsto (fun i => (p i : ℝ)) l atTop)
    (hprimes : ∀ᶠ i in l, (p i).Prime ∧ (q i).Prime ∧ 2 < p i ∧ p i < q i)
    (hspan : Tendsto (fun i => ((q i : ℝ) - p i) / ((p i : ℝ) ^ β * Real.log (p i))) l (𝓝 c)) :
    Tendsto (fun i => (fermatStepCount (p i) (q i) : ℝ) /
      ((p i : ℝ) ^ (2 * β - 1) * Real.log (p i) ^ 2)) l (𝓝 (c ^ 2 / 16)) := by
  let s (i : ι) : ℝ := (p i : ℝ) ^ β * Real.log (p i)
  have hs : ∀ᶠ i in l, 0 < s i := by
    filter_upwards [hpInf.eventually_gt_atTop (1 : ℝ)] with i hi
    exact mul_pos (Real.rpow_pos_of_pos (by linarith) β) (Real.log_pos hi)
  refine (tendsto_fermatStepCount_div_scale_sq_of_span p q s c hprimes hs hspan
    ((tendsto_power_log_scale_div β hβ').comp hpInf)
    ((tendsto_div_power_log_scale_sq β hβ).comp hpInf)).congr' ?_
  filter_upwards [hpInf.eventually_gt_atTop (1 : ℝ)] with i hi
  have hp0 : 0 < (p i : ℝ) := by linarith
  have heq : s i ^ (2 : ℕ) / (p i : ℝ) = (p i : ℝ) ^ (2 * β - 1) * Real.log (p i) ^ 2 := by
    dsimp [s]
    rw [mul_pow, ← Real.rpow_two ((p i : ℝ) ^ β), ← Real.rpow_mul hp0.le,
      Real.rpow_sub hp0, Real.rpow_one, mul_comm β 2]
    ring
  rw [heq]

end FermatRank
