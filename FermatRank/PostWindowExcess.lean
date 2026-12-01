module
public import FermatRank.Definitions
public import FermatRank.PrefixCutoff
public import FermatRank.MissLaw
public import Mathlib.Tactic
@[expose] public section

/-!
# Theorem 2(3): Post-Window Excess Expectation (P3-T8, Release-1 Root 3)

Proves `bitCellPostWindowExcess_asymptotic_proved`, closing the third and final Release-1 root
`FermatRank.bitCellPostWindowExcess_asymptotic` from `ExceptionalExcessTail`,
`FermatRank.PrefixCutoff`, `FermatRank.CohortPrimeMass`, and `FermatRank.MissLaw`.
-/

namespace FermatRank

open Filter Real BigOperators

/-- Summation by parts on `Finset.range n`:
`∑ j ∈ range n, ((n : ℝ) - j) * (f j - f (j + 1)) = n * f 0 - ∑ j ∈ range n, f (j + 1)`. -/
theorem sum_range_sbp (f : ℕ → ℝ) : ∀ n : ℕ,
    ∑ j ∈ Finset.range n, ((n : ℝ) - (j : ℝ)) * (f j - f (j + 1)) =
      (n : ℝ) * f 0 - ∑ j ∈ Finset.range n, f (j + 1) := by
  intro n
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hsplit : ∑ j ∈ Finset.range m, (((m + 1 : ℕ) : ℝ) - (j : ℝ)) * (f j - f (j + 1)) =
        (∑ j ∈ Finset.range m, ((m : ℝ) - (j : ℝ)) * (f j - f (j + 1))) +
        (∑ j ∈ Finset.range m, (f j - f (j + 1))) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      push_cast; ring
    have htel : ∑ j ∈ Finset.range m, (f j - f (j + 1)) = f 0 - f m := by
      have h := Finset.sum_range_sub' f m
      simpa using h
    rw [hsplit, ih, htel]
    push_cast
    ring

/-- Elementary Riemann-sum evaluation via summation by parts and geometric series:
for `16 ≤ ℓ` and `0 ≤ α ≤ 1`,
`|∑_{j=0}^{ℓ-1} (α - j α / ℓ) (2^{-(j α / ℓ)/2} - 2^{-((j+1) α / ℓ)/2}) - (α - 2 (1 - 2^{-α/2}) / log 2)| ≤ 4 / ℓ`. -/
theorem geom_sum_sbp_approx {ℓ : ℕ} {α : ℝ} (hℓ : 16 ≤ ℓ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    |∑ j ∈ Finset.range ℓ,
        (α - (j : ℝ) * α / (ℓ : ℝ)) *
          ((2 : ℝ) ^ (-((j : ℝ) * α / (ℓ : ℝ)) / 2) -
           (2 : ℝ) ^ (-(((j : ℝ) + 1) * α / (ℓ : ℝ)) / 2)) -
      (α - 2 * (1 - (2 : ℝ) ^ (-α / 2)) / Real.log 2)| ≤ 4 / (ℓ : ℝ) := by
  have hℓpos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (by omega : 0 < ℓ)
  have hℓ16 : (16 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  by_cases hα : α = 0
  · subst hα
    simp
    positivity
  have hα_pos : 0 < α := lt_of_le_of_ne hα0 (Ne.symm hα)
  set u : ℝ := α * Real.log 2 / (2 * (ℓ : ℝ))
  have hu_pos : 0 < u := by positivity
  have hlog2_lt1 : Real.log 2 < 1 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
  have hu_le : u ≤ 1 / 2 := by
    dsimp [u]
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  set r : ℝ := Real.exp (-u)
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_lt1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hf_eq : ∀ j : ℕ, (2 : ℝ) ^ (-((j : ℝ) * α / (ℓ : ℝ)) / 2) = r ^ j := by
    intro j
    dsimp [r, u]
    rw [← Real.exp_nat_mul, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    congr 1; ring
  have hsum_eq : ∑ j ∈ Finset.range ℓ,
      (α - (j : ℝ) * α / (ℓ : ℝ)) *
        ((2 : ℝ) ^ (-((j : ℝ) * α / (ℓ : ℝ)) / 2) -
         (2 : ℝ) ^ (-(((j : ℝ) + 1) * α / (ℓ : ℝ)) / 2)) =
      α - (α / (ℓ : ℝ)) * ∑ j ∈ Finset.range ℓ, r ^ (j + 1) := by
    have hfactor : ∑ j ∈ Finset.range ℓ,
        (α - (j : ℝ) * α / (ℓ : ℝ)) *
          ((2 : ℝ) ^ (-((j : ℝ) * α / (ℓ : ℝ)) / 2) -
           (2 : ℝ) ^ (-(((j : ℝ) + 1) * α / (ℓ : ℝ)) / 2)) =
        (α / (ℓ : ℝ)) * ∑ j ∈ Finset.range ℓ,
          ((ℓ : ℝ) - (j : ℝ)) * (r ^ j - r ^ (j + 1)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [← hf_eq j, ← hf_eq (j + 1)]
      push_cast
      field_simp [ne_of_gt hℓpos]
    rw [hfactor, sum_range_sbp (fun j => r ^ j) ℓ, pow_zero, mul_sub]
    field_simp [ne_of_gt hℓpos]
  -- Evaluate geometric series: ∑_{j=0}^{ℓ-1} r^(j+1) = r * (1 - r^ℓ) / (1 - r) = (1 - 2^(-α/2)) / (exp u - 1)
  have hr_pow_ℓ : r ^ ℓ = (2 : ℝ) ^ (-α / 2) := by
    rw [← hf_eq ℓ]
    congr 1
    field_simp [ne_of_gt hℓpos]
  have hgeom : ∑ j ∈ Finset.range ℓ, r ^ (j + 1) = (1 - (2 : ℝ) ^ (-α / 2)) / (Real.exp u - 1) := by
    have h1 : ∑ j ∈ Finset.range ℓ, r ^ (j + 1) = r * ∑ j ∈ Finset.range ℓ, r ^ j := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _; ring
    rw [h1, geom_sum_eq (ne_of_lt hr_lt1), hr_pow_ℓ]
    have hexp_gt1 : 1 < Real.exp u := Real.one_lt_exp_iff.mpr hu_pos
    have h1mr : 1 - r ≠ 0 := by linarith
    have hexp_ne : Real.exp u - 1 ≠ 0 := by linarith
    have hrmul : r * Real.exp u = 1 := by
      dsimp [r]; rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hrexp : r * (Real.exp u - 1) = 1 - r := by linarith
    field_simp [h1mr, hexp_ne, show r - 1 ≠ 0 by linarith]
    linear_combination -(1 - (2 : ℝ) ^ (-(α / 2))) * hrexp
  rw [hsum_eq, hgeom]
  have hα_ℓ : α / (ℓ : ℝ) = (2 / Real.log 2) * u := by
    dsimp [u]; field_simp [ne_of_gt hℓpos, ne_of_gt hlog2]
  have hexp_gt1 : 1 < Real.exp u := Real.one_lt_exp_iff.mpr hu_pos
  have hexp_ne : Real.exp u - 1 ≠ 0 := by linarith
  -- Bound |u / (exp u - 1) - 1| ≤ 2 * u
  have hu_ratio : |u / (Real.exp u - 1) - 1| ≤ 2 * u := by
    have hlo : u ≤ Real.exp u - 1 := by linarith [Real.add_one_le_exp u]
    have hhi : Real.exp u - 1 ≤ u * (1 + 2 * u) := by
      have h1 : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
      have hmul : (1 - u) * Real.exp u ≤ 1 := by
        calc (1 - u) * Real.exp u ≤ Real.exp (-u) * Real.exp u :=
              mul_le_mul_of_nonneg_right h1 (le_of_lt (Real.exp_pos u))
          _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      nlinarith
    have hub : u / (Real.exp u - 1) ≤ 1 := (div_le_one (by linarith)).mpr hlo
    have hlb : 1 - 2 * u ≤ u / (Real.exp u - 1) := by
      rw [le_div_iff₀ (by linarith)]
      have : (1 - 2 * u) * (u * (1 + 2 * u)) ≤ u := by
        have hid : (1 - 2 * u) * (u * (1 + 2 * u)) = u - 4 * u ^ 3 := by ring
        rw [hid]; have : 0 ≤ 4 * u ^ 3 := by positivity
        linarith
      have hnonneg : 0 ≤ 1 - 2 * u := by linarith
      exact le_trans (mul_le_mul_of_nonneg_left hhi hnonneg) this
    rw [abs_le]; constructor <;> linarith
  have hdiff_id : (α - (α / (ℓ : ℝ)) * ((1 - (2 : ℝ) ^ (-α / 2)) / (Real.exp u - 1))) -
      (α - 2 * (1 - (2 : ℝ) ^ (-α / 2)) / Real.log 2) =
      -((2 / Real.log 2) * (1 - (2 : ℝ) ^ (-α / 2)) * (u / (Real.exp u - 1) - 1)) := by
    rw [hα_ℓ]; ring
  rw [hdiff_id, abs_neg, abs_mul, abs_mul]
  have h1m_nn : 0 ≤ 1 - (2 : ℝ) ^ (-α / 2) := by
    have : (2 : ℝ) ^ (-α / 2) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
    linarith
  have h1m_le1 : 1 - (2 : ℝ) ^ (-α / 2) ≤ 1 := by
    have : 0 ≤ (2 : ℝ) ^ (-α / 2) := by positivity
    linarith
  have h2log_pos : 0 < 2 / Real.log 2 := by positivity
  rw [abs_of_pos h2log_pos, abs_of_nonneg h1m_nn]
  have hlog2_lb : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h2log_le4 : 2 / Real.log 2 ≤ 4 := by rw [div_le_iff₀ hlog2]; linarith
  calc
    (2 / Real.log 2) * (1 - (2 : ℝ) ^ (-α / 2)) * |u / (Real.exp u - 1) - 1|
      ≤ (2 / Real.log 2) * 1 * (2 * u) := by
          have hm1 : (2 / Real.log 2) * (1 - (2 : ℝ) ^ (-α / 2)) ≤ (2 / Real.log 2) * 1 :=
            mul_le_mul_of_nonneg_left h1m_le1 (le_of_lt h2log_pos)
          exact mul_le_mul hm1 hu_ratio (abs_nonneg _) (by positivity)
    _ = 2 * (α / (ℓ : ℝ)) := by rw [hα_ℓ]; ring
    _ ≤ 4 / (ℓ : ℝ) := by
        rw [show 2 * (α / (ℓ : ℝ)) = (2 * α) / (ℓ : ℝ) by ring]
        exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hℓpos)

set_option maxHeartbeats 600000 in
/-- Pointwise asymptotic formula for `postWindowExcess ℓ p q` on a good start in `refPrimeIndices ℓ`:
`|(postWindowExcess ℓ p q : ℝ) - (ℓ / 64) * max 0 (α - tauCoord ℓ p)| ≤ 20`. -/
theorem postWindowExcess_good_approx {ℓ p q : ℕ} {α : ℝ}
    (hℓ : 200 ≤ ℓ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hp : p.Prime) (hq : q.Prime) (hp2 : 2 < p) (hpq : p < q)
    (hlo_pq : 2 ^ (ℓ - 1) ≤ p * q) (hhi_pq : p * q < 2 ^ ℓ)
    (hlo_p : (2 : ℝ) ^ ((ℓ : ℝ) / 2) / Real.sqrt 2 ≤ (p : ℝ))
    (hhi_p : (p : ℝ) < (2 : ℝ) ^ ((ℓ : ℝ) / 2))
    (hgood : |(q : ℝ) - (p : ℝ) - (rankRule ℓ α p : ℝ) * Real.log (p : ℝ)| ≤
      Real.sqrt ((2 : ℝ) ^ ((ℓ : ℝ) / 2)) / (ℓ : ℝ) ^ 3)
    (hdom : 4 * (ℓ : ℝ) ^ 4 ≤ Real.sqrt ((2 : ℝ) ^ ((ℓ : ℝ) / 2))) :
    |(postWindowExcess ℓ p q : ℝ) - ((ℓ : ℝ) / 64) * max 0 (α - tauCoord ℓ p)| ≤ 20 := by
  set Y : ℝ := (2 : ℝ) ^ ((ℓ : ℝ) / 2)
  set τ : ℝ := tauCoord ℓ p
  set W : ℕ := scanWidth ℓ
  have hℓ200 : (200 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  have hℓpos : (0 : ℝ) < (ℓ : ℝ) := by linarith
  have hY_pos : 0 < Y := Real.rpow_pos_of_pos (by norm_num) _
  have hsqY_pos : 0 < Real.sqrt Y := Real.sqrt_pos.mpr hY_pos
  have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hp_pos : (0 : ℝ) < (p : ℝ) := lt_of_lt_of_le (by positivity) hlo_p
  have hq_pos : (0 : ℝ) < (q : ℝ) := by
    have : (p : ℝ) < (q : ℝ) := by exact_mod_cast hpq
    linarith
  have hsqp_pos : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr hp_pos
  have hsqq_pos : 0 < Real.sqrt (q : ℝ) := Real.sqrt_pos.mpr hq_pos
  obtain ⟨hτ0, hτ1, hlogp_eq⟩ := tauCoord_bounds hlo_p hhi_p
  have hℓτ_nn : 0 ≤ (ℓ : ℝ) - τ := by linarith
  have hsqp_lo : Real.sqrt Y / 2 ≤ Real.sqrt (p : ℝ) := by
    have hsq2_lt2 : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have h1 : Y / 4 ≤ (p : ℝ) := le_trans (div_le_div_of_nonneg_left (le_of_lt hY_pos) hsq2_pos (by linarith)) hlo_p
    calc Real.sqrt Y / 2 = Real.sqrt (Y / 4) := by
          rw [Real.sqrt_div (le_of_lt hY_pos), show Real.sqrt 4 = 2 by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      _ ≤ Real.sqrt (p : ℝ) := Real.sqrt_le_sqrt h1
  have hsqp_hi : Real.sqrt (p : ℝ) ≤ Real.sqrt Y := Real.sqrt_le_sqrt (le_of_lt hhi_p)
  -- Step 1: q - p = ((ℓ - τ) / (2 * √2)) * (1 + α / ℓ) * √p + err₁ with |err₁| ≤ 2 * ℓ
  set target_qp : ℝ := (((ℓ : ℝ) - τ) / (2 * Real.sqrt 2)) * (1 + α / (ℓ : ℝ)) * Real.sqrt (p : ℝ)
  have htarget_eq : target_qp = cStar * (1 + α / (ℓ : ℝ)) * Real.sqrt (p : ℝ) * Real.log (p : ℝ) := by
    dsimp [target_qp]; rw [hlogp_eq]; unfold cStar
    field_simp [ne_of_gt hsq2_pos, ne_of_gt hlog2]
    ring
  have hlogp_le : Real.log (p : ℝ) ≤ (ℓ : ℝ) := by
    rw [hlogp_eq]
    have hlog2_lt1 : Real.log 2 < 1 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]
      linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
    nlinarith
  have hqp_err : |(q : ℝ) - (p : ℝ) - target_qp| ≤ Real.sqrt Y / (ℓ : ℝ) ^ 3 + (ℓ : ℝ) := by
    have hfl : |(rankRule ℓ α p : ℝ) - cStar * (1 + α / (ℓ : ℝ)) * Real.sqrt (p : ℝ)| ≤ 1 := by
      dsimp [rankRule]
      have hnn : 0 ≤ cStar * (1 + α / (ℓ : ℝ)) * Real.sqrt (p : ℝ) := by have := cStar_pos; positivity
      rw [abs_le]
      constructor
      · linarith [Nat.lt_floor_add_one (cStar * (1 + α / (ℓ : ℝ)) * Real.sqrt (p : ℝ))]
      · linarith [Nat.floor_le hnn]
    have hlogp_nn : 0 ≤ Real.log (p : ℝ) := by rw [hlogp_eq]; exact mul_nonneg (div_nonneg hℓτ_nn (by norm_num)) (le_of_lt hlog2)
    have h2 : |((rankRule ℓ α p : ℝ) * Real.log (p : ℝ)) - target_qp| ≤ (ℓ : ℝ) := by
      rw [htarget_eq, ← sub_mul, abs_mul, abs_of_nonneg hlogp_nn]
      calc |(rankRule ℓ α p : ℝ) - cStar * (1 + α / (ℓ : ℝ)) * Real.sqrt (p : ℝ)| * Real.log (p : ℝ)
          ≤ 1 * (ℓ : ℝ) := mul_le_mul hfl hlogp_le hlogp_nn (by norm_num)
        _ = (ℓ : ℝ) := one_mul _
    have htri := abs_sub_le ((q : ℝ) - (p : ℝ)) ((rankRule ℓ α p : ℝ) * Real.log (p : ℝ)) target_qp
    linarith
  -- Step 2: Bound |q - p| ≤ ℓ * √p
  have htarget_le : target_qp ≤ (1 / 2 : ℝ) * (ℓ : ℝ) * Real.sqrt (p : ℝ) := by
    dsimp [target_qp]
    have h1 : ((ℓ : ℝ) - τ) * (1 + α / (ℓ : ℝ)) ≤ (ℓ : ℝ) + 1 := by
      have hid : ((ℓ : ℝ) - τ) * (1 + α / (ℓ : ℝ)) = (ℓ : ℝ) + α - τ - τ * α / (ℓ : ℝ) := by
        field_simp [ne_of_gt hℓpos]; ring
      rw [hid]
      have : 0 ≤ τ * α / (ℓ : ℝ) := by positivity
      linarith
    have hsq2_gt : (1.4 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    have h2 : ((ℓ : ℝ) - τ) / (2 * Real.sqrt 2) * (1 + α / (ℓ : ℝ)) ≤ (1 / 2 : ℝ) * (ℓ : ℝ) := by
      rw [show ((ℓ : ℝ) - τ) / (2 * Real.sqrt 2) * (1 + α / (ℓ : ℝ)) =
        (((ℓ : ℝ) - τ) * (1 + α / (ℓ : ℝ))) / (2 * Real.sqrt 2) by ring,
        div_le_iff₀ (by positivity)]
      nlinarith
    exact mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _)
  have htarget_nn : 0 ≤ target_qp := by
    dsimp [target_qp]
    exact mul_nonneg (mul_nonneg (div_nonneg hℓτ_nn (by positivity)) (by positivity)) (Real.sqrt_nonneg _)
  have hqp_le : (q : ℝ) - (p : ℝ) ≤ (ℓ : ℝ) * Real.sqrt (p : ℝ) := by
    rw [abs_le] at hqp_err
    have h1 : Real.sqrt Y / (ℓ : ℝ) ^ 3 ≤ (1 / 4 : ℝ) * (ℓ : ℝ) * Real.sqrt (p : ℝ) := by
      have h8_le : (8 : ℝ) ≤ (ℓ : ℝ) ^ 3 := by
        calc (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
          _ ≤ (ℓ : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
      have h2 : Real.sqrt Y / (ℓ : ℝ) ^ 3 ≤ Real.sqrt Y / 8 :=
        div_le_div_of_nonneg_left (le_of_lt hsqY_pos) (by norm_num) h8_le
      have h3 : Real.sqrt Y / 8 ≤ (1 / 4 : ℝ) * Real.sqrt (p : ℝ) := by linarith [hsqp_lo]
      have h4 : (1 / 4 : ℝ) * Real.sqrt (p : ℝ) ≤ (1 / 4 : ℝ) * (ℓ : ℝ) * Real.sqrt (p : ℝ) := by
        have := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ (ℓ : ℝ) by linarith) (Real.sqrt_nonneg (p : ℝ))
        linarith
      linarith
    have h3 : (ℓ : ℝ) ≤ (1 / 4 : ℝ) * (ℓ : ℝ) * Real.sqrt (p : ℝ) := by
      have hℓ4 : (8 : ℝ) ≤ 4 * (ℓ : ℝ) ^ 4 := by
        have h2 : (16 : ℝ) ≤ (ℓ : ℝ) ^ 4 := by
          calc (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
            _ ≤ (ℓ : ℝ) ^ 4 := pow_le_pow_left₀ (by norm_num) (by linarith) 4
        linarith
      have hsqp_ge4 : 4 ≤ Real.sqrt (p : ℝ) := by linarith only [hdom, hsqp_lo, hℓ4]
      have := mul_le_mul_of_nonneg_left hsqp_ge4 (show (0 : ℝ) ≤ (1 / 4 : ℝ) * (ℓ : ℝ) by positivity)
      linarith
    linarith
  -- Step 3: Compare (√q - √p)^2 / 2 with (q - p)^2 / (8 * p)
  -- Exact: (√q - √p)^2 / 2 = (q - p)^2 / (2 * (√q + √p)^2)
  have hsq_diff_id : (Real.sqrt (q : ℝ) - Real.sqrt (p : ℝ)) ^ 2 / 2 =
      ((q : ℝ) - (p : ℝ)) ^ 2 / (2 * (Real.sqrt (q : ℝ) + Real.sqrt (p : ℝ)) ^ 2) := by
    have hmul : (Real.sqrt (q : ℝ) - Real.sqrt (p : ℝ)) * (Real.sqrt (q : ℝ) + Real.sqrt (p : ℝ)) =
        (q : ℝ) - (p : ℝ) := by
      rw [mul_comm, ← sq_sub_sq, Real.sq_sqrt (le_of_lt hq_pos), Real.sq_sqrt (le_of_lt hp_pos)]
    have hsum_pos : 0 < Real.sqrt (q : ℝ) + Real.sqrt (p : ℝ) := by linarith
    rw [← hmul, mul_pow]
    field_simp [ne_of_gt hsum_pos]
  have hsq_sum_lo : 2 * Real.sqrt (p : ℝ) ≤ Real.sqrt (q : ℝ) + Real.sqrt (p : ℝ) := by
    have : Real.sqrt (p : ℝ) ≤ Real.sqrt (q : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast le_of_lt hpq)
    linarith
  have hsq_sum_hi : Real.sqrt (q : ℝ) + Real.sqrt (p : ℝ) ≤ 2 * Real.sqrt (p : ℝ) + (ℓ : ℝ) / 2 := by
    have hdiff : Real.sqrt (q : ℝ) - Real.sqrt (p : ℝ) = ((q : ℝ) - (p : ℝ)) / (Real.sqrt (q : ℝ) + Real.sqrt (p : ℝ)) := by
      rw [eq_div_iff (by linarith), mul_comm, ← sq_sub_sq, Real.sq_sqrt (le_of_lt hq_pos), Real.sq_sqrt (le_of_lt hp_pos)]
    have hle : Real.sqrt (q : ℝ) - Real.sqrt (p : ℝ) ≤ (ℓ : ℝ) / 2 := by
      rw [hdiff, div_le_iff₀ (by linarith)]
      have h1 : (q : ℝ) - (p : ℝ) ≤ ((ℓ : ℝ) / 2) * (2 * Real.sqrt (p : ℝ)) := by linarith
      exact le_trans h1 (mul_le_mul_of_nonneg_left hsq_sum_lo (by positivity))
    linarith
  -- |(√q - √p)^2 / 2 - (q - p)^2 / (8 * p)| ≤ 1
  have hsq_approx : |(Real.sqrt (q : ℝ) - Real.sqrt (p : ℝ)) ^ 2 / 2 -
      ((q : ℝ) - (p : ℝ)) ^ 2 / (8 * (p : ℝ))| ≤ 1 := by
    rw [hsq_diff_id]
    have hden_ge : 8 * (p : ℝ) ≤ 2 * (Real.sqrt (q : ℝ) + Real.sqrt (p : ℝ)) ^ 2 := by
      have hsq : (2 * Real.sqrt (p : ℝ)) ^ 2 = 4 * (p : ℝ) := by
        rw [mul_pow, Real.sq_sqrt (le_of_lt hp_pos)]; ring
      have h1 : (2 * Real.sqrt (p : ℝ)) ^ 2 ≤ (Real.sqrt (q : ℝ) + Real.sqrt (p : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hsq_sum_lo 2
      linarith
    have hden_le : 2 * (Real.sqrt (q : ℝ) + Real.sqrt (p : ℝ)) ^ 2 ≤
        8 * (p : ℝ) + 4 * (ℓ : ℝ) * Real.sqrt (p : ℝ) + (ℓ : ℝ) ^ 2 := by
      have h1 : (Real.sqrt (q : ℝ) + Real.sqrt (p : ℝ)) ^ 2 ≤ (2 * Real.sqrt (p : ℝ) + (ℓ : ℝ) / 2) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hsq_sum_hi 2
      have h2 : 2 * (2 * Real.sqrt (p : ℝ) + (ℓ : ℝ) / 2) ^ 2 =
          8 * (p : ℝ) + 4 * (ℓ : ℝ) * Real.sqrt (p : ℝ) + (ℓ : ℝ) ^ 2 / 2 := by
        have := Real.sq_sqrt (le_of_lt hp_pos); nlinarith
      nlinarith
    have hsub_le : ((q : ℝ) - (p : ℝ)) ^ 2 / (2 * (Real.sqrt (q : ℝ) + Real.sqrt (p : ℝ)) ^ 2) ≤
        ((q : ℝ) - (p : ℝ)) ^ 2 / (8 * (p : ℝ)) :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hden_ge
    have hdiff_ub : ((q : ℝ) - (p : ℝ)) ^ 2 / (8 * (p : ℝ)) -
        ((q : ℝ) - (p : ℝ)) ^ 2 / (2 * (Real.sqrt (q : ℝ) + Real.sqrt (p : ℝ)) ^ 2) ≤ 1 := by
      have hden_pos : 0 < 2 * (Real.sqrt (q : ℝ) + Real.sqrt (p : ℝ)) ^ 2 := by positivity
      have hid : ((q : ℝ) - (p : ℝ)) ^ 2 / (8 * (p : ℝ)) -
          ((q : ℝ) - (p : ℝ)) ^ 2 / (2 * (Real.sqrt (q : ℝ) + Real.sqrt (p : ℝ)) ^ 2) =
          ((q : ℝ) - (p : ℝ)) ^ 2 * (2 * (Real.sqrt (q : ℝ) + Real.sqrt (p : ℝ)) ^ 2 - 8 * (p : ℝ)) /
            ((8 * (p : ℝ)) * (2 * (Real.sqrt (q : ℝ) + Real.sqrt (p : ℝ)) ^ 2)) := by
        field_simp [ne_of_gt hp_pos, ne_of_gt hden_pos]
      rw [hid, div_le_one (by positivity)]
      have hqp_sq : ((q : ℝ) - (p : ℝ)) ^ 2 ≤ (ℓ : ℝ) ^ 2 * (p : ℝ) := by
        have hqp_nn : 0 ≤ (q : ℝ) - (p : ℝ) := by
          have : (p : ℝ) < (q : ℝ) := by exact_mod_cast hpq
          linarith
        calc ((q : ℝ) - (p : ℝ)) ^ 2 ≤ ((ℓ : ℝ) * Real.sqrt (p : ℝ)) ^ 2 := pow_le_pow_left₀ hqp_nn hqp_le 2
          _ = (ℓ : ℝ) ^ 2 * (p : ℝ) := by rw [mul_pow, Real.sq_sqrt (le_of_lt hp_pos)]
      have hgap_le : 2 * (Real.sqrt (q : ℝ) + Real.sqrt (p : ℝ)) ^ 2 - 8 * (p : ℝ) ≤
          5 * (ℓ : ℝ) * Real.sqrt (p : ℝ) := by
        have hℓ_le_sqp : (ℓ : ℝ) ≤ Real.sqrt (p : ℝ) := by
          have h1 : (ℓ : ℝ) ≤ (ℓ : ℝ) ^ 4 := by
            simpa [pow_one] using pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ (ℓ : ℝ)) (by norm_num : 1 ≤ 4)
          linarith only [hdom, hsqp_lo, h1]
        have hsq_le : (ℓ : ℝ) ^ 2 ≤ (ℓ : ℝ) * Real.sqrt (p : ℝ) := by
          rw [sq]; exact mul_le_mul_of_nonneg_left hℓ_le_sqp (le_of_lt hℓpos)
        linarith only [hden_le, hsq_le]
      have hnum : ((q : ℝ) - (p : ℝ)) ^ 2 * (2 * (Real.sqrt (q : ℝ) + Real.sqrt (p : ℝ)) ^ 2 - 8 * (p : ℝ)) ≤
          5 * (ℓ : ℝ) ^ 3 * (p : ℝ) * Real.sqrt (p : ℝ) := by
        calc _ ≤ ((ℓ : ℝ) ^ 2 * (p : ℝ)) * (5 * (ℓ : ℝ) * Real.sqrt (p : ℝ)) :=
              mul_le_mul hqp_sq hgap_le (by linarith) (by positivity)
          _ = 5 * (ℓ : ℝ) ^ 3 * (p : ℝ) * Real.sqrt (p : ℝ) := by ring
      have hden_lb : 64 * (p : ℝ) ^ 2 ≤ (8 * (p : ℝ)) * (2 * (Real.sqrt (q : ℝ) + Real.sqrt (p : ℝ)) ^ 2) := by
        have := mul_le_mul_of_nonneg_left hden_ge (show (0 : ℝ) ≤ 8 * (p : ℝ) by positivity)
        linarith
      have hdom_p : 5 * (ℓ : ℝ) ^ 3 ≤ 64 * Real.sqrt (p : ℝ) := by
        have h1 : 4 * (ℓ : ℝ) ^ 3 ≤ Real.sqrt Y := by
          have : (ℓ : ℝ) ^ 3 ≤ (ℓ : ℝ) ^ 4 :=
            pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ (ℓ : ℝ)) (by norm_num)
          linarith only [hdom, this]
        linarith only [h1, hsqp_lo, show (0 : ℝ) ≤ (ℓ : ℝ) ^ 3 by positivity]
      have h5 : 5 * (ℓ : ℝ) ^ 3 * (p : ℝ) * Real.sqrt (p : ℝ) ≤ 64 * (p : ℝ) ^ 2 := by
        have hsq_eq : Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ) = (p : ℝ) := Real.mul_self_sqrt (le_of_lt hp_pos)
        calc 5 * (ℓ : ℝ) ^ 3 * (p : ℝ) * Real.sqrt (p : ℝ)
            ≤ (64 * Real.sqrt (p : ℝ)) * (p : ℝ) * Real.sqrt (p : ℝ) := by
              have := mul_le_mul_of_nonneg_right hdom_p (show (0 : ℝ) ≤ (p : ℝ) * Real.sqrt (p : ℝ) by positivity)
              linarith
          _ = 64 * (p : ℝ) * (Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ)) := by ring
          _ = 64 * (p : ℝ) ^ 2 := by rw [hsq_eq]; ring
      linarith
    rw [abs_le]; constructor <;> linarith
  -- Step 4: Compare (q - p)^2 / (8 * p) with target_qp^2 / (8 * p)
  have hqp_sq_approx : |((q : ℝ) - (p : ℝ)) ^ 2 / (8 * (p : ℝ)) - target_qp ^ 2 / (8 * (p : ℝ))| ≤ 1 := by
    rw [← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 8 * (p : ℝ)),
      show ((q : ℝ) - (p : ℝ)) ^ 2 - target_qp ^ 2 =
        ((q : ℝ) - (p : ℝ) - target_qp) * ((q : ℝ) - (p : ℝ) + target_qp) by ring,
      abs_mul, div_le_one (by positivity)]
    have hsum_le : |(q : ℝ) - (p : ℝ) + target_qp| ≤ 2 * (ℓ : ℝ) * Real.sqrt (p : ℝ) := by
      have hqp_nn : 0 ≤ (q : ℝ) - (p : ℝ) := by
        have : (p : ℝ) < (q : ℝ) := by exact_mod_cast hpq
        linarith
      rw [abs_of_nonneg (by linarith only [hqp_nn, htarget_nn])]
      have hℓsq_nn : 0 ≤ (ℓ : ℝ) * Real.sqrt (p : ℝ) := by positivity
      linarith only [hqp_le, htarget_le, hℓsq_nn]
    have herr_le : |(q : ℝ) - (p : ℝ) - target_qp| ≤ 2 * Real.sqrt (p : ℝ) / (ℓ : ℝ) ^ 2 := by
      have h1 : Real.sqrt Y / (ℓ : ℝ) ^ 3 ≤ 2 * Real.sqrt (p : ℝ) / (ℓ : ℝ) ^ 3 :=
        div_le_div_of_nonneg_right (by linarith only [hsqp_lo]) (pow_nonneg (le_of_lt hℓpos) 3)
      have h2 : 2 * Real.sqrt (p : ℝ) / (ℓ : ℝ) ^ 3 ≤ Real.sqrt (p : ℝ) / (ℓ : ℝ) ^ 2 := by
        rw [div_le_div_iff₀ (pow_pos hℓpos 3) (pow_pos hℓpos 2)]
        have h2ℓ : 2 * (ℓ : ℝ) ^ 2 ≤ (ℓ : ℝ) ^ 3 := by
          have h2le : (2 : ℝ) ≤ (ℓ : ℝ) := by linarith only [hℓ200]
          calc 2 * (ℓ : ℝ) ^ 2 ≤ (ℓ : ℝ) * (ℓ : ℝ) ^ 2 := mul_le_mul_of_nonneg_right h2le (sq_nonneg _)
            _ = (ℓ : ℝ) ^ 3 := by ring
        have hmul := mul_le_mul_of_nonneg_left h2ℓ (Real.sqrt_nonneg (p : ℝ))
        linarith only [hmul]
      have h3 : (ℓ : ℝ) ≤ Real.sqrt (p : ℝ) / (ℓ : ℝ) ^ 2 := by
        rw [le_div_iff₀ (pow_pos hℓpos 2)]
        have hℓ3_le : (ℓ : ℝ) ^ 3 ≤ (ℓ : ℝ) ^ 4 :=
          pow_le_pow_right₀ (by linarith only [hℓ200] : (1 : ℝ) ≤ (ℓ : ℝ)) (by norm_num)
        have hℓ3_nn : 0 ≤ (ℓ : ℝ) ^ 3 := pow_nonneg (le_of_lt hℓpos) 3
        have hℓmul : (ℓ : ℝ) * (ℓ : ℝ) ^ 2 = (ℓ : ℝ) ^ 3 := by ring
        linarith only [hdom, hsqp_lo, hℓ3_le, hℓ3_nn, hℓmul]
      have hsum2 : Real.sqrt (p : ℝ) / (ℓ : ℝ) ^ 2 + Real.sqrt (p : ℝ) / (ℓ : ℝ) ^ 2 =
          2 * Real.sqrt (p : ℝ) / (ℓ : ℝ) ^ 2 := by ring
      linarith only [hqp_err, h1, h2, h3, hsum2]
    calc |(q : ℝ) - (p : ℝ) - target_qp| * |(q : ℝ) - (p : ℝ) + target_qp|
        ≤ (2 * Real.sqrt (p : ℝ) / (ℓ : ℝ) ^ 2) * (2 * (ℓ : ℝ) * Real.sqrt (p : ℝ)) :=
          mul_le_mul herr_le hsum_le (abs_nonneg _) (by positivity)
      _ = 4 * (p : ℝ) / (ℓ : ℝ) := by
          have hsq : Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ) = (p : ℝ) := Real.mul_self_sqrt (le_of_lt hp_pos)
          calc (2 * Real.sqrt (p : ℝ) / (ℓ : ℝ) ^ 2) * (2 * (ℓ : ℝ) * Real.sqrt (p : ℝ))
              = 4 * (Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ)) * (ℓ : ℝ) / (ℓ : ℝ) ^ 2 := by ring
            _ = 4 * (p : ℝ) * (ℓ : ℝ) / ((ℓ : ℝ) * (ℓ : ℝ)) := by rw [hsq, sq]
            _ = 4 * (p : ℝ) / (ℓ : ℝ) := by field_simp [ne_of_gt hℓpos]
      _ ≤ 8 * (p : ℝ) := by
          have : 4 * (p : ℝ) / (ℓ : ℝ) ≤ 4 * (p : ℝ) / 1 :=
            div_le_div_of_nonneg_left (by positivity) zero_lt_one (by linarith)
          linarith
  -- Step 5: Exact algebra for target_qp^2 / (8 * p) - W = (ℓ / 32) * (α - τ) + O(1)
  have hmain_alg : |target_qp ^ 2 / (8 * (p : ℝ)) - (W : ℝ) - ((ℓ : ℝ) / 32) * (α - τ)| ≤ 3 := by
    have htarget_sq : target_qp ^ 2 / (8 * (p : ℝ)) =
        ((ℓ : ℝ) - τ) ^ 2 * (1 + α / (ℓ : ℝ)) ^ 2 / 64 := by
      dsimp [target_qp]
      rw [mul_pow, mul_pow, div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
        Real.sq_sqrt (le_of_lt hp_pos)]
      field_simp [ne_of_gt hp_pos]
      ring
    have hW_eq : (W : ℝ) = (ℓ : ℝ) ^ 2 / 64 + dEll ℓ - 1 := by
      have h := scanWidth_add_one_eq ℓ
      dsimp [W]
      push_cast at h
      linarith
    obtain ⟨hd1, hd2⟩ := dEll_bounds ℓ
    have hdiff : target_qp ^ 2 / (8 * (p : ℝ)) - (W : ℝ) - ((ℓ : ℝ) / 32) * (α - τ) =
        ((α - τ) ^ 2 - 2 * α * τ +
          (α ^ 2 * τ ^ 2 - 2 * (ℓ : ℝ) * α ^ 2 * τ + 2 * (ℓ : ℝ) * α * τ ^ 2) / (ℓ : ℝ) ^ 2) / 64 -
          (dEll ℓ - 1) := by
      rw [htarget_sq, hW_eq]
      field_simp [ne_of_gt hℓpos]
      ring
    rw [hdiff]
    have hα_sq : α ^ 2 ≤ 1 := by nlinarith only [hα0, hα1]
    have hτ_sq : τ ^ 2 ≤ 1 := by nlinarith only [hτ0, hτ1]
    have hατ_nn : 0 ≤ α * τ := mul_nonneg hα0 (le_of_lt hτ0)
    have hατ_le : α * τ ≤ 1 := by nlinarith only [hα0, hα1, hτ0, hτ1]
    have h1 : |(α - τ) ^ 2 - 2 * α * τ| ≤ 3 := by
      rw [abs_le]; constructor <;> nlinarith only [hα0, hα1, hτ0, hτ1, hα_sq, hτ_sq, hατ_nn, hατ_le]
    have h2 : |(α ^ 2 * τ ^ 2 - 2 * (ℓ : ℝ) * α ^ 2 * τ + 2 * (ℓ : ℝ) * α * τ ^ 2) / (ℓ : ℝ) ^ 2| ≤ 1 := by
      rw [abs_div, abs_of_pos (sq_pos_of_pos hℓpos), div_le_one (sq_pos_of_pos hℓpos), abs_le]
      have ha2t2_nn : 0 ≤ α ^ 2 * τ ^ 2 := by positivity
      have ha2t2_le : α ^ 2 * τ ^ 2 ≤ 1 := by
        calc α ^ 2 * τ ^ 2 ≤ 1 * 1 := mul_le_mul hα_sq hτ_sq (sq_nonneg _) (by norm_num)
          _ = 1 := one_mul _
      have ha2t_nn : 0 ≤ α ^ 2 * τ := mul_nonneg (sq_nonneg _) (le_of_lt hτ0)
      have ha2t_le : α ^ 2 * τ ≤ 1 := by
        calc α ^ 2 * τ ≤ 1 * 1 := mul_le_mul hα_sq hτ1 (le_of_lt hτ0) (by norm_num)
          _ = 1 := one_mul _
      have hat2_nn : 0 ≤ α * τ ^ 2 := mul_nonneg hα0 (sq_nonneg _)
      have hat2_le : α * τ ^ 2 ≤ 1 := by
        calc α * τ ^ 2 ≤ 1 * 1 := mul_le_mul hα1 hτ_sq (sq_nonneg _) (by norm_num)
          _ = 1 := one_mul _
      have hℓ_sq_ge : 4 * (ℓ : ℝ) + 1 ≤ (ℓ : ℝ) ^ 2 := by nlinarith only [hℓ200]
      have hm1 : 2 * (ℓ : ℝ) * α ^ 2 * τ ≤ 2 * (ℓ : ℝ) := by
        calc 2 * (ℓ : ℝ) * α ^ 2 * τ = (2 * (ℓ : ℝ)) * (α ^ 2 * τ) := by ring
          _ ≤ (2 * (ℓ : ℝ)) * 1 := mul_le_mul_of_nonneg_left ha2t_le (by linarith only [hℓpos])
          _ = 2 * (ℓ : ℝ) := mul_one _
      have hm2 : 2 * (ℓ : ℝ) * α * τ ^ 2 ≤ 2 * (ℓ : ℝ) := by
        calc 2 * (ℓ : ℝ) * α * τ ^ 2 = (2 * (ℓ : ℝ)) * (α * τ ^ 2) := by ring
          _ ≤ (2 * (ℓ : ℝ)) * 1 := mul_le_mul_of_nonneg_left hat2_le (by linarith only [hℓpos])
          _ = 2 * (ℓ : ℝ) := mul_one _
      have hm1_nn : 0 ≤ 2 * (ℓ : ℝ) * α ^ 2 * τ := by
        calc (0 : ℝ) ≤ (2 * (ℓ : ℝ)) * (α ^ 2 * τ) := mul_nonneg (by linarith only [hℓpos]) ha2t_nn
          _ = 2 * (ℓ : ℝ) * α ^ 2 * τ := by ring
      have hm2_nn : 0 ≤ 2 * (ℓ : ℝ) * α * τ ^ 2 := by
        calc (0 : ℝ) ≤ (2 * (ℓ : ℝ)) * (α * τ ^ 2) := mul_nonneg (by linarith only [hℓpos]) hat2_nn
          _ = 2 * (ℓ : ℝ) * α * τ ^ 2 := by ring
      constructor <;> linarith only [ha2t2_nn, ha2t2_le, hm1, hm2, hm1_nn, hm2_nn, hℓ_sq_ge]
    have h3 : |dEll ℓ - 1| ≤ 1 := by rw [abs_le]; constructor <;> linarith only [hd1, hd2]
    have ht1 := abs_sub
      (((α - τ) ^ 2 - 2 * α * τ +
        (α ^ 2 * τ ^ 2 - 2 * (ℓ : ℝ) * α ^ 2 * τ + 2 * (ℓ : ℝ) * α * τ ^ 2) / (ℓ : ℝ) ^ 2) / 64)
      (dEll ℓ - 1)
    have ht2 : |((α - τ) ^ 2 - 2 * α * τ +
        (α ^ 2 * τ ^ 2 - 2 * (ℓ : ℝ) * α ^ 2 * τ + 2 * (ℓ : ℝ) * α * τ ^ 2) / (ℓ : ℝ) ^ 2) / 64| ≤ 1 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 64)]
      have := abs_add_le ((α - τ) ^ 2 - 2 * α * τ)
        ((α ^ 2 * τ ^ 2 - 2 * (ℓ : ℝ) * α ^ 2 * τ + 2 * (ℓ : ℝ) * α * τ ^ 2) / (ℓ : ℝ) ^ 2)
      linarith only [h1, h2, this]
    linarith only [ht1, ht2, h3]
  -- Step 6: Connect postWindowExcess ℓ p q with max 0 (((√q - √p)^2 / 2 - W) / 2)
  have hmid_eq : ((p + q : ℕ) : ℝ) / 2 - Real.sqrt ((p * q : ℕ) : ℝ) =
      (Real.sqrt (q : ℝ) - Real.sqrt (p : ℝ)) ^ 2 / 2 := by
    push_cast
    rw [Real.sqrt_mul (le_of_lt hp_pos)]
    have h1 := Real.sq_sqrt (le_of_lt hp_pos)
    have h2 := Real.sq_sqrt (le_of_lt hq_pos)
    calc ((p : ℝ) + (q : ℝ)) / 2 - Real.sqrt (p : ℝ) * Real.sqrt (q : ℝ)
        = (Real.sqrt (p : ℝ) ^ 2 + Real.sqrt (q : ℝ) ^ 2) / 2 - Real.sqrt (p : ℝ) * Real.sqrt (q : ℝ) := by
            rw [h1, h2]
      _ = (Real.sqrt (q : ℝ) - Real.sqrt (p : ℝ)) ^ 2 / 2 := by ring
  have hparity : (p + q) % 2 = 0 := by
    have hp_odd : p % 2 = 1 := by
      rcases hp.eq_two_or_odd with rfl | hodd
      · omega
      · exact hodd
    have hq_odd : q % 2 = 1 := by
      rcases hq.eq_two_or_odd with rfl | hodd
      · omega
      · exact hodd
    omega
  have hmid_cast : (((p + q) / 2 : ℕ) : ℝ) = ((p + q : ℕ) : ℝ) / 2 := by
    have : 2 * ((p + q) / 2) = p + q := by omega
    have hR : (2 : ℝ) * (((p + q) / 2 : ℕ) : ℝ) = ((p + q : ℕ) : ℝ) := by exact_mod_cast this
    linarith
  have hceil_ge : Real.sqrt ((p * q : ℕ) : ℝ) ≤ (Nat.ceil (Real.sqrt ((p * q : ℕ) : ℝ)) : ℝ) :=
    Nat.le_ceil _
  have hceil_le : (Nat.ceil (Real.sqrt ((p * q : ℕ) : ℝ)) : ℝ) ≤ Real.sqrt ((p * q : ℕ) : ℝ) + 1 :=
    le_of_lt (Nat.ceil_lt_add_one (Real.sqrt_nonneg _))
  -- Combined estimate: |(((p + q)/2 : ℝ) - (⌈√(pq)⌉ + W)) - (ℓ / 32) * (α - τ)| ≤ 6
  have hlin_err : |(((p + q) / 2 : ℕ) : ℝ) - ((Nat.ceil (Real.sqrt ((p * q : ℕ) : ℝ)) + W : ℕ) : ℝ) -
      ((ℓ : ℝ) / 32) * (α - τ)| ≤ 6 := by
    have hdecomp : (((p + q) / 2 : ℕ) : ℝ) - ((Nat.ceil (Real.sqrt ((p * q : ℕ) : ℝ)) + W : ℕ) : ℝ) -
        ((ℓ : ℝ) / 32) * (α - τ) =
        (Real.sqrt ((p * q : ℕ) : ℝ) - (Nat.ceil (Real.sqrt ((p * q : ℕ) : ℝ)) : ℝ)) +
        ((Real.sqrt (q : ℝ) - Real.sqrt (p : ℝ)) ^ 2 / 2 - ((q : ℝ) - (p : ℝ)) ^ 2 / (8 * (p : ℝ))) +
        (((q : ℝ) - (p : ℝ)) ^ 2 / (8 * (p : ℝ)) - target_qp ^ 2 / (8 * (p : ℝ))) +
        (target_qp ^ 2 / (8 * (p : ℝ)) - (W : ℝ) - ((ℓ : ℝ) / 32) * (α - τ)) := by
      rw [hmid_cast, ← hmid_eq]
      push_cast
      ring
    rw [hdecomp]
    have hceil_abs : |Real.sqrt ((p * q : ℕ) : ℝ) - (Nat.ceil (Real.sqrt ((p * q : ℕ) : ℝ)) : ℝ)| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith
    have t1 := abs_add_le
      ((Real.sqrt ((p * q : ℕ) : ℝ) - (Nat.ceil (Real.sqrt ((p * q : ℕ) : ℝ)) : ℝ)) +
       ((Real.sqrt (q : ℝ) - Real.sqrt (p : ℝ)) ^ 2 / 2 - ((q : ℝ) - (p : ℝ)) ^ 2 / (8 * (p : ℝ))) +
       (((q : ℝ) - (p : ℝ)) ^ 2 / (8 * (p : ℝ)) - target_qp ^ 2 / (8 * (p : ℝ))))
      (target_qp ^ 2 / (8 * (p : ℝ)) - (W : ℝ) - ((ℓ : ℝ) / 32) * (α - τ))
    have t2 := abs_add_le
      ((Real.sqrt ((p * q : ℕ) : ℝ) - (Nat.ceil (Real.sqrt ((p * q : ℕ) : ℝ)) : ℝ)) +
       ((Real.sqrt (q : ℝ) - Real.sqrt (p : ℝ)) ^ 2 / 2 - ((q : ℝ) - (p : ℝ)) ^ 2 / (8 * (p : ℝ))))
      (((q : ℝ) - (p : ℝ)) ^ 2 / (8 * (p : ℝ)) - target_qp ^ 2 / (8 * (p : ℝ)))
    have t3 := abs_add_le
      (Real.sqrt ((p * q : ℕ) : ℝ) - (Nat.ceil (Real.sqrt ((p * q : ℕ) : ℝ)) : ℝ))
      ((Real.sqrt (q : ℝ) - Real.sqrt (p : ℝ)) ^ 2 / 2 - ((q : ℝ) - (p : ℝ)) ^ 2 / (8 * (p : ℝ)))
    linarith
  have hcut_iff := prefix_contains_midpoint_iff (ℓ := ℓ) (p := p) (q := q) hp hq hp2 hpq
  have hceil_le_mid := ceil_sqrt_le_midpoint hp hq hp2 hpq
  unfold postWindowExcess
  by_cases hle : q ≤ prefixCutoff ℓ p
  · simp only [hle, ↓reduceIte, Nat.cast_zero, zero_sub, abs_neg]
    have hmid_le : (p + q) / 2 ≤ Nat.ceil (Real.sqrt ((p * q : ℕ) : ℝ)) + W :=
      (hcut_iff.mpr hle).2
    have hmid_le_r : (((p + q) / 2 : ℕ) : ℝ) ≤ ((Nat.ceil (Real.sqrt ((p * q : ℕ) : ℝ)) + W : ℕ) : ℝ) := by
      exact_mod_cast hmid_le
    rw [abs_le] at hlin_err
    have hατ_le : ((ℓ : ℝ) / 32) * (α - τ) ≤ 6 := by linarith
    have hnn : 0 ≤ ((ℓ : ℝ) / 64) * max 0 (α - τ) := by positivity
    rw [abs_of_nonneg hnn]
    rcases max_choice (0 : ℝ) (α - τ) with hm | hm
    · rw [hm, mul_zero]; norm_num
    · rw [hm]; linarith
  · simp only [hle, ↓reduceIte]
    have hmid_gt : Nat.ceil (Real.sqrt ((p * q : ℕ) : ℝ)) + W < (p + q) / 2 := by
      by_contra hnot
      push Not at hnot
      exact hle (hcut_iff.mp ⟨hceil_le_mid, hnot⟩)
    set m : ℕ := (p + q) / 2 - (Nat.ceil (Real.sqrt ((p * q : ℕ) : ℝ)) + W)
    have hm_cast : (m : ℝ) =
        (((p + q) / 2 : ℕ) : ℝ) - ((Nat.ceil (Real.sqrt ((p * q : ℕ) : ℝ)) + W : ℕ) : ℝ) := by
      dsimp [m]; rw [Nat.cast_sub (le_of_lt hmid_gt)]
    have hdiv_bds : |(↑((m + 1) / 2) : ℝ) - (m : ℝ) / 2| ≤ 1 := by
      have h1 : 2 * ((m + 1) / 2) ≤ m + 1 := Nat.mul_div_le (m + 1) 2
      have h2 : m ≤ 2 * ((m + 1) / 2) := by omega
      have h1r : (2 : ℝ) * (((m + 1) / 2 : ℕ) : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast h1
      have h2r : (m : ℝ) ≤ (2 : ℝ) * (((m + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast h2
      rw [abs_le]; constructor <;> linarith
    rw [abs_le] at hlin_err hdiv_bds
    have hmax_close : |(m : ℝ) / 2 - ((ℓ : ℝ) / 64) * max 0 (α - τ)| ≤ 6 := by
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      rcases max_choice (0 : ℝ) (α - τ) with hm | hm
      · rw [hm, mul_zero, sub_zero, abs_of_nonneg (by positivity)]
        have hατ_le0 : α - τ ≤ 0 := by
          rcases le_total (0 : ℝ) (α - τ) with h | h
          · rw [max_eq_right h] at hm; linarith
          · exact h
        have : ((ℓ : ℝ) / 32) * (α - τ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hατ_le0
        linarith
      · rw [hm, abs_le]
        constructor <;> linarith
    rw [abs_le] at hmax_close ⊢
    constructor <;> linarith

set_option maxHeartbeats 400000 in
/-- Coarse bound on `postWindowExcess ℓ p q` for ANY good start `i ∈ bitCellCohort ℓ α`
(even in the `2K` boundary `bitCellCohort ℓ α \ refPrimeIndices ℓ`):
`(postWindowExcess ℓ p q : ℝ) ≤ 4 * (ℓ : ℝ) ^ 2`. -/
theorem postWindowExcess_good_cohort_bound {ℓ i : ℕ} {α : ℝ}
    (hℓ : 200 ≤ ℓ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hi : i ∈ bitCellCohort ℓ α)
    (hgood : |(nthPrime (i + rankRule ℓ α (nthPrime i)) : ℝ) - (nthPrime i : ℝ) -
        (rankRule ℓ α (nthPrime i) : ℝ) * Real.log (nthPrime i : ℝ)| ≤
      Real.sqrt ((2 : ℝ) ^ ((ℓ : ℝ) / 2)) / (ℓ : ℝ) ^ 3)
    (hdom : 16 * (ℓ : ℝ) ^ 2 ≤ Real.sqrt ((2 : ℝ) ^ ((ℓ : ℝ) / 2))) :
    (postWindowExcess ℓ (nthPrime i) (nthPrime (i + rankRule ℓ α (nthPrime i))) : ℝ) ≤ 4 * (ℓ : ℝ) ^ 2 := by
  set Y : ℝ := (2 : ℝ) ^ ((ℓ : ℝ) / 2)
  set p := nthPrime i
  set k := rankRule ℓ α p
  set q := nthPrime (i + k)
  have hℓ200 : (200 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  have hℓpos : (0 : ℝ) < (ℓ : ℝ) := by linarith
  have hY_pos : 0 < Y := Real.rpow_pos_of_pos (by norm_num) _
  have hsqY_pos : 0 < Real.sqrt Y := Real.sqrt_pos.mpr hY_pos
  have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  simp only [bitCellCohort, Finset.mem_filter] at hi
  rcases hi with ⟨_, hp2, hlo_pq, hhi_pq⟩
  have hY_sq : Y ^ 2 = ((2 ^ ℓ : ℕ) : ℝ) := by
    dsimp [Y]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have hmul : (ℓ : ℝ) / 2 * (2 : ℕ) = (ℓ : ℝ) := by push_cast; ring
    rw [hmul, Real.rpow_natCast]; norm_cast
  have hY_half_sq : Y ^ 2 / 2 = ((2 ^ (ℓ - 1) : ℕ) : ℝ) := by
    rw [hY_sq]
    have hpow : (2 ^ ℓ : ℕ) = 2 ^ (ℓ - 1) * 2 := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ ℓ), pow_succ]
    rw [hpow]; push_cast; ring
  have hp_le_q : (p : ℝ) ≤ (q : ℝ) := by
    exact_mod_cast (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (Nat.le_add_right i k)
  have hp_lt_Y : (p : ℝ) < Y := by
    have hhi_r : (p : ℝ) * (q : ℝ) < Y ^ 2 := by rw [hY_sq]; exact_mod_cast hhi_pq
    by_contra hge; push Not at hge; nlinarith
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  -- Bound q - p ≤ 2 * ℓ * √Y
  have hk_le : (k : ℝ) ≤ 2 * cStar * Real.sqrt Y := by
    dsimp [k, rankRule]
    have hnn : 0 ≤ cStar * (1 + α / (ℓ : ℝ)) * Real.sqrt (p : ℝ) := by have := cStar_pos; positivity
    calc (⌊cStar * (1 + α / (ℓ : ℝ)) * Real.sqrt (p : ℝ)⌋₊ : ℝ)
        ≤ cStar * (1 + α / (ℓ : ℝ)) * Real.sqrt (p : ℝ) := Nat.floor_le hnn
      _ ≤ (2 * cStar) * Real.sqrt Y := by
          have h1 : cStar * (1 + α / (ℓ : ℝ)) ≤ 2 * cStar := by
            have : α / (ℓ : ℝ) ≤ 1 := (div_le_one hℓpos).mpr (by linarith)
            have := cStar_pos; nlinarith
          exact mul_le_mul h1 (Real.sqrt_le_sqrt (le_of_lt hp_lt_Y)) (Real.sqrt_nonneg _) (by have := cStar_pos; positivity)
  have hc_lt2 : cStar < 2 := by
    unfold cStar
    have hsq2_gt1 : (1 : ℝ) < Real.sqrt 2 := by
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ < Real.sqrt 2 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    rw [div_lt_iff₀ (mul_pos hsq2_pos hlog2)]
    nlinarith
  have hlogp_le : Real.log (p : ℝ) ≤ (ℓ : ℝ) / 2 := by
    have hlog2_lt1 : Real.log 2 < 1 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]
      linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
    calc Real.log (p : ℝ) ≤ Real.log Y := Real.log_le_log hp_pos (le_of_lt hp_lt_Y)
      _ = ((ℓ : ℝ) / 2) * Real.log 2 := Real.log_rpow (by norm_num) _
      _ ≤ (ℓ : ℝ) / 2 := by nlinarith
  have hqp_le : (q : ℝ) - (p : ℝ) ≤ 3 * (ℓ : ℝ) * Real.sqrt Y := by
    rw [abs_le] at hgood
    have h1 : (k : ℝ) * Real.log (p : ℝ) ≤ 2 * (ℓ : ℝ) * Real.sqrt Y := by
      have hlogp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))
      have hk_4 : (k : ℝ) ≤ 4 * Real.sqrt Y := by
        calc (k : ℝ) ≤ 2 * cStar * Real.sqrt Y := hk_le
          _ ≤ 2 * 2 * Real.sqrt Y := mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg Y)
          _ = 4 * Real.sqrt Y := by ring
      calc (k : ℝ) * Real.log (p : ℝ) ≤ (4 * Real.sqrt Y) * ((ℓ : ℝ) / 2) :=
            mul_le_mul hk_4 hlogp_le hlogp_nn (by positivity)
        _ = 2 * (ℓ : ℝ) * Real.sqrt Y := by ring
    have h2 : Real.sqrt Y / (ℓ : ℝ) ^ 3 ≤ (ℓ : ℝ) * Real.sqrt Y := by
      have h3 : Real.sqrt Y / (ℓ : ℝ) ^ 3 ≤ Real.sqrt Y / 1 :=
        div_le_div_of_nonneg_left (le_of_lt hsqY_pos) zero_lt_one (by nlinarith)
      nlinarith
    linarith
  -- Deduce p ≥ Y / 2
  have hp_ge : Y / 2 ≤ (p : ℝ) := by
    have hlo_r : Y ^ 2 / 2 ≤ (p : ℝ) * (q : ℝ) := by rw [hY_half_sq]; exact_mod_cast hlo_pq
    have h3ℓ_le : 3 * (ℓ : ℝ) * Real.sqrt Y ≤ Y / 4 := by
      have hsq_sq : Real.sqrt Y * Real.sqrt Y = Y := Real.mul_self_sqrt (le_of_lt hY_pos)
      have h1 : 12 * (ℓ : ℝ) ≤ Real.sqrt Y := by nlinarith
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg Y)
      nlinarith
    by_contra hlt
    push Not at hlt
    have hq_lt : (q : ℝ) < (3 / 4 : ℝ) * Y := by linarith
    have hpq_lt : (p : ℝ) * (q : ℝ) < (3 / 8 : ℝ) * Y ^ 2 := by nlinarith
    nlinarith
  -- Bound postWindowExcess ≤ (p + q)/2 - √(pq) ≤ (q - p)^2 / (8 * p) ≤ ℓ^2
  unfold postWindowExcess
  split_ifs with hle
  · simp only [Nat.cast_zero]; positivity
  · have hstep_le : (((p + q) / 2 - (Nat.ceil (Real.sqrt ((p * q : ℕ) : ℝ)) + scanWidth ℓ) + 1) / 2 : ℕ) ≤
        ((p + q) / 2 - Nat.ceil (Real.sqrt ((p * q : ℕ) : ℝ)) + 1) := by omega
    have h1 : ((((p + q) / 2 - (Nat.ceil (Real.sqrt ((p * q : ℕ) : ℝ)) + scanWidth ℓ) + 1) / 2 : ℕ) : ℝ) ≤
        ((p + q : ℕ) : ℝ) / 2 - Real.sqrt ((p * q : ℕ) : ℝ) + 1 := by
      have hcast_le : ((((p + q) / 2 - (Nat.ceil (Real.sqrt ((p * q : ℕ) : ℝ)) + scanWidth ℓ) + 1) / 2 : ℕ) : ℝ) ≤
          (((p + q) / 2 - Nat.ceil (Real.sqrt ((p * q : ℕ) : ℝ)) + 1 : ℕ) : ℝ) := by exact_mod_cast hstep_le
      have hmid_le : (((p + q) / 2 : ℕ) : ℝ) ≤ ((p + q : ℕ) : ℝ) / 2 := by
        have h2 : 2 * ((p + q) / 2) ≤ p + q := Nat.mul_div_le (p + q) 2
        have h2r : (2 : ℝ) * (((p + q) / 2 : ℕ) : ℝ) ≤ ((p + q : ℕ) : ℝ) := by exact_mod_cast h2
        linarith
      have hceil_ge : Real.sqrt ((p * q : ℕ) : ℝ) ≤ (Nat.ceil (Real.sqrt ((p * q : ℕ) : ℝ)) : ℝ) := Nat.le_ceil _
      have hsub_le : (((p + q) / 2 - Nat.ceil (Real.sqrt ((p * q : ℕ) : ℝ)) : ℕ) : ℝ) ≤
          ((p + q : ℕ) : ℝ) / 2 - Real.sqrt ((p * q : ℕ) : ℝ) := by
        by_cases hge : Nat.ceil (Real.sqrt ((p * q : ℕ) : ℝ)) ≤ (p + q) / 2
        · rw [Nat.cast_sub hge]; linarith
        · push Not at hge
          rw [Nat.sub_eq_zero_of_le (le_of_lt hge), Nat.cast_zero]
          have hmid_eq : ((p + q : ℕ) : ℝ) / 2 - Real.sqrt ((p * q : ℕ) : ℝ) =
              (Real.sqrt (q : ℝ) - Real.sqrt (p : ℝ)) ^ 2 / 2 := by
            push_cast; rw [Real.sqrt_mul (le_of_lt hp_pos)]
            have hsqp := Real.sq_sqrt (le_of_lt hp_pos)
            have hsqq := Real.sq_sqrt (show (0 : ℝ) ≤ (q : ℝ) by linarith)
            calc ((p : ℝ) + (q : ℝ)) / 2 - Real.sqrt (p : ℝ) * Real.sqrt (q : ℝ)
                = (Real.sqrt (p : ℝ) ^ 2 + Real.sqrt (q : ℝ) ^ 2) / 2 - Real.sqrt (p : ℝ) * Real.sqrt (q : ℝ) := by
                    rw [hsqp, hsqq]
              _ = (Real.sqrt (q : ℝ) - Real.sqrt (p : ℝ)) ^ 2 / 2 := by ring
          rw [hmid_eq]; positivity
      rw [Nat.cast_add, Nat.cast_one] at hcast_le
      linarith only [hcast_le, hsub_le]
    have hmid_eq : ((p + q : ℕ) : ℝ) / 2 - Real.sqrt ((p * q : ℕ) : ℝ) =
        ((q : ℝ) - (p : ℝ)) ^ 2 / (2 * (Real.sqrt (q : ℝ) + Real.sqrt (p : ℝ)) ^ 2) := by
      have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
      have hsum_pos : 0 < Real.sqrt (q : ℝ) + Real.sqrt (p : ℝ) := by positivity
      have h1' : ((p + q : ℕ) : ℝ) / 2 - Real.sqrt ((p * q : ℕ) : ℝ) =
          (Real.sqrt (q : ℝ) - Real.sqrt (p : ℝ)) ^ 2 / 2 := by
        push_cast; rw [Real.sqrt_mul (le_of_lt hp_pos)]
        have hsqp := Real.sq_sqrt (le_of_lt hp_pos)
        have hsqq := Real.sq_sqrt (le_of_lt hq_pos)
        calc ((p : ℝ) + (q : ℝ)) / 2 - Real.sqrt (p : ℝ) * Real.sqrt (q : ℝ)
            = (Real.sqrt (p : ℝ) ^ 2 + Real.sqrt (q : ℝ) ^ 2) / 2 - Real.sqrt (p : ℝ) * Real.sqrt (q : ℝ) := by
                rw [hsqp, hsqq]
          _ = (Real.sqrt (q : ℝ) - Real.sqrt (p : ℝ)) ^ 2 / 2 := by ring
      rw [h1']
      have hmul : (Real.sqrt (q : ℝ) - Real.sqrt (p : ℝ)) * (Real.sqrt (q : ℝ) + Real.sqrt (p : ℝ)) =
          (q : ℝ) - (p : ℝ) := by
        rw [mul_comm, ← sq_sub_sq, Real.sq_sqrt (le_of_lt hq_pos), Real.sq_sqrt (le_of_lt hp_pos)]
      rw [← hmul, mul_pow]
      field_simp [ne_of_gt hsum_pos]
    have hden_ge : 4 * Y ≤ 2 * (Real.sqrt (q : ℝ) + Real.sqrt (p : ℝ)) ^ 2 := by
      have h2sq : 2 * Real.sqrt (p : ℝ) ≤ Real.sqrt (q : ℝ) + Real.sqrt (p : ℝ) := by
        have : Real.sqrt (p : ℝ) ≤ Real.sqrt (q : ℝ) := Real.sqrt_le_sqrt hp_le_q
        linarith
      have hsq : (2 * Real.sqrt (p : ℝ)) ^ 2 = 4 * (p : ℝ) := by
        rw [mul_pow, Real.sq_sqrt (le_of_lt hp_pos)]; ring
      have hle' : (2 * Real.sqrt (p : ℝ)) ^ 2 ≤ (Real.sqrt (q : ℝ) + Real.sqrt (p : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h2sq 2
      linarith
    have hqp_sq : ((q : ℝ) - (p : ℝ)) ^ 2 ≤ 9 * (ℓ : ℝ) ^ 2 * Y := by
      calc ((q : ℝ) - (p : ℝ)) ^ 2 ≤ (3 * (ℓ : ℝ) * Real.sqrt Y) ^ 2 :=
            pow_le_pow_left₀ (by linarith only [hp_le_q]) hqp_le 2
        _ = 9 * (ℓ : ℝ) ^ 2 * Y := by rw [mul_pow, mul_pow, Real.sq_sqrt (le_of_lt hY_pos)]; ring
    have hfrac_le : ((q : ℝ) - (p : ℝ)) ^ 2 / (2 * (Real.sqrt (q : ℝ) + Real.sqrt (p : ℝ)) ^ 2) ≤
        (9 / 4 : ℝ) * (ℓ : ℝ) ^ 2 := by
      calc _ ≤ (9 * (ℓ : ℝ) ^ 2 * Y) / (4 * Y) :=
            le_trans (div_le_div_of_nonneg_right hqp_sq (by positivity))
              (div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge)
        _ = (9 / 4 : ℝ) * (ℓ : ℝ) ^ 2 := by field_simp [ne_of_gt hY_pos]
    have h1_le : (1 : ℝ) ≤ (ℓ : ℝ) ^ 2 := one_le_pow₀ (by linarith)
    linarith only [h1, hmid_eq, hfrac_le, h1_le]

set_option maxHeartbeats 600000 in
/-- Evaluation of the reference-set sum `∑_{i ∈ refPrimeIndices ℓ} (ℓ / 64) * max 0 (α - τ_ℓ(p_i))`:
eventually in `ℓ`, uniformly for `α ∈ [0, 1]`, its average over `refPrimeIndices ℓ` equals
`(ℓ / 64) * ((α - 2 (1 - 2^(-α/2)) / log 2) / (1 - 2^(-1/2))) + O(1)`. -/
theorem ref_sum_max_approx :
    ∃ C_ref : ℝ, 0 < C_ref ∧ ∀ᶠ ℓ : ℕ in atTop, ∀ α : ℝ, 0 ≤ α → α ≤ 1 →
      let mainTerm : ℝ :=
        ((ℓ : ℝ) / 64) *
          ((α - 2 * (1 - (2 : ℝ) ^ (-α / 2)) / Real.log 2) /
           (1 - (2 : ℝ) ^ (-(1 : ℝ) / 2)))
      |(∑ i ∈ refPrimeIndices ℓ, ((ℓ : ℝ) / 64) * max 0 (α - tauCoord ℓ (nthPrime i))) /
          ((refPrimeIndices ℓ).card : ℝ) - mainTerm| ≤ C_ref := by
  obtain ⟨C_pi, hCpi_pos, hpi_ev⟩ := primeCount_Ico_sub_logIntegral_le 3
  have hcoh_ev := cohort_cards_lower_and_upper
  set C_ref : ℝ := 1 + 4 * (C_pi / 64 + 1) + 4 * (C_pi + 16) + 1
  refine ⟨C_ref, by positivity, ?_⟩
  filter_upwards [hpi_ev, hcoh_ev, eventually_ge_atTop 200] with ℓ hpi hcoh hℓ200
  intro α hα0 hα1
  set Y : ℝ := (2 : ℝ) ^ ((ℓ : ℝ) / 2)
  set mainTerm : ℝ :=
    ((ℓ : ℝ) / 64) *
      ((α - 2 * (1 - (2 : ℝ) ^ (-α / 2)) / Real.log 2) /
       (1 - (2 : ℝ) ^ (-(1 : ℝ) / 2)))
  have hℓ200_r : (200 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ200
  have hℓpos : (0 : ℝ) < (ℓ : ℝ) := by linarith
  have hY_pos : 0 < Y := Real.rpow_pos_of_pos (by norm_num) _
  have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rcases hcoh with ⟨href_lb, href_ub, _⟩
  have href_pos : (0 : ℝ) < ((refPrimeIndices ℓ).card : ℝ) := lt_of_lt_of_le (by positivity) href_lb
  -- Handle α = 0 immediately
  by_cases hα : α = 0
  · subst hα
    have hsum0 : ∑ i ∈ refPrimeIndices ℓ, ((ℓ : ℝ) / 64) * max 0 (0 - tauCoord ℓ (nthPrime i)) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      simp only [refPrimeIndices, Finset.mem_filter] at hi
      obtain ⟨hτ0, _, _⟩ := tauCoord_bounds hi.2.1 hi.2.2
      rw [max_eq_left (by linarith), mul_zero]
    have hmain0 : mainTerm = 0 := by
      dsimp [mainTerm]
      simp [Real.rpow_zero]
    change |(∑ i ∈ refPrimeIndices ℓ, ((ℓ : ℝ) / 64) * max 0 (0 - tauCoord ℓ (nthPrime i))) /
        ((refPrimeIndices ℓ).card : ℝ) - mainTerm| ≤ C_ref
    rw [hsum0, zero_div, hmain0, sub_self, abs_zero]
    positivity
  have hα_pos : 0 < α := lt_of_le_of_ne hα0 (Ne.symm hα)
  -- Partition {i ∈ refPrimeIndices ℓ : tauCoord ℓ p ≤ α} into ℓ slices B_j
  let B : ℕ → Finset ℕ := fun j =>
    (refPrimeIndices ℓ).filter fun i =>
      (j : ℝ) * α / (ℓ : ℝ) < tauCoord ℓ (nthPrime i) ∧
      tauCoord ℓ (nthPrime i) ≤ ((j : ℝ) + 1) * α / (ℓ : ℝ)
  have hdisj : Set.PairwiseDisjoint (Finset.range ℓ : Set ℕ) B := by
    intro j₁ _ j₂ _ hne
    change Disjoint (B j₁) (B j₂)
    rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    simp only [B, Finset.mem_filter] at hi₁ hi₂
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : ((j₁ : ℝ) + 1) ≤ (j₂ : ℝ) := by exact_mod_cast hlt
      have h1 : ((j₁ : ℝ) + 1) * α / (ℓ : ℝ) ≤ (j₂ : ℝ) * α / (ℓ : ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hle hα0) (le_of_lt hℓpos)
      linarith [hi₁.2.2, hi₂.2.1]
    · have hle : ((j₂ : ℝ) + 1) ≤ (j₁ : ℝ) := by exact_mod_cast hgt
      have h1 : ((j₂ : ℝ) + 1) * α / (ℓ : ℝ) ≤ (j₁ : ℝ) * α / (ℓ : ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hle hα0) (le_of_lt hℓpos)
      linarith [hi₂.2.2, hi₁.2.1]
  have hunion : (Finset.range ℓ).biUnion B =
      (refPrimeIndices ℓ).filter (fun i => tauCoord ℓ (nthPrime i) ≤ α) := by
    ext i
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, B]
    constructor
    · rintro ⟨j, hj, ⟨hiref, _, hhi⟩⟩
      refine ⟨hiref, le_trans hhi ?_⟩
      have hle : ((j : ℝ) + 1) ≤ (ℓ : ℝ) := by exact_mod_cast hj
      rw [div_le_iff₀ hℓpos, mul_comm α (ℓ : ℝ)]
      exact mul_le_mul_of_nonneg_right hle hα0
    · rintro ⟨hiref, hτ_le⟩
      have hi' := hiref
      simp only [refPrimeIndices, Finset.mem_filter] at hi'
      obtain ⟨hτ0, _, _⟩ := tauCoord_bounds hi'.2.1 hi'.2.2
      set x : ℝ := tauCoord ℓ (nthPrime i) / α * (ℓ : ℝ)
      have hx_pos : 0 < x := by positivity
      have hx_le : x ≤ (ℓ : ℝ) := by
        dsimp [x]
        have : tauCoord ℓ (nthPrime i) / α ≤ 1 := (div_le_one hα_pos).mpr hτ_le
        calc tauCoord ℓ (nthPrime i) / α * (ℓ : ℝ) ≤ 1 * (ℓ : ℝ) :=
              mul_le_mul_of_nonneg_right this (le_of_lt hℓpos)
          _ = (ℓ : ℝ) := one_mul _
      have hceil_pos : 1 ≤ ⌈x⌉₊ := Nat.one_le_iff_ne_zero.mpr (ne_of_gt (Nat.ceil_pos.mpr hx_pos))
      have hceil_le : ⌈x⌉₊ ≤ ℓ := Nat.ceil_le.mpr hx_le
      refine ⟨⌈x⌉₊ - 1, by omega, hiref, ?_, ?_⟩
      · have hcast : ((⌈x⌉₊ - 1 : ℕ) : ℝ) = (⌈x⌉₊ : ℝ) - 1 := by rw [Nat.cast_sub hceil_pos, Nat.cast_one]
        rw [hcast, div_lt_iff₀ hℓpos]
        have hlt : (⌈x⌉₊ : ℝ) - 1 < x := by linarith [Nat.ceil_lt_add_one (le_of_lt hx_pos)]
        have hx_mul : x * α = tauCoord ℓ (nthPrime i) * (ℓ : ℝ) := by
          dsimp [x]; field_simp [ne_of_gt hα_pos]
        nlinarith
      · have hcast : (((⌈x⌉₊ - 1 : ℕ) : ℝ) + 1) = (⌈x⌉₊ : ℝ) := by
          rw [Nat.cast_sub hceil_pos, Nat.cast_one]; ring
        rw [hcast, le_div_iff₀ hℓpos]
        have hle : x ≤ (⌈x⌉₊ : ℝ) := Nat.le_ceil x
        have hx_mul : x * α = tauCoord ℓ (nthPrime i) * (ℓ : ℝ) := by
          dsimp [x]; field_simp [ne_of_gt hα_pos]
        nlinarith
  -- Step 1: Replace max 0 (α - τ) by α - j α / ℓ on each slice B_j
  set S_ref : ℝ := ∑ i ∈ refPrimeIndices ℓ, ((ℓ : ℝ) / 64) * max 0 (α - tauCoord ℓ (nthPrime i))
  set S_slice : ℝ := ∑ j ∈ Finset.range ℓ, ((ℓ : ℝ) / 64) * (α - (j : ℝ) * α / (ℓ : ℝ)) * (B j).card
  have hS_ref_eq : S_ref =
      ∑ j ∈ Finset.range ℓ, ∑ i ∈ B j, ((ℓ : ℝ) / 64) * max 0 (α - tauCoord ℓ (nthPrime i)) := by
    rw [← Finset.sum_biUnion hdisj, hunion]
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i hiref hnot
    simp only [Finset.mem_filter] at hnot
    have hgt : α < tauCoord ℓ (nthPrime i) := by
      by_contra hle; push Not at hle; exact hnot ⟨hiref, hle⟩
    rw [max_eq_left (by linarith), mul_zero]
  have hstep1 : |S_ref - S_slice| ≤ (1 / 64 : ℝ) * ((refPrimeIndices ℓ).card : ℝ) := by
    rw [hS_ref_eq]
    have hsub : (∑ j ∈ Finset.range ℓ, ∑ i ∈ B j, ((ℓ : ℝ) / 64) * max 0 (α - tauCoord ℓ (nthPrime i))) - S_slice =
        ∑ j ∈ Finset.range ℓ, ∑ i ∈ B j,
          (((ℓ : ℝ) / 64) * max 0 (α - tauCoord ℓ (nthPrime i)) - ((ℓ : ℝ) / 64) * (α - (j : ℝ) * α / (ℓ : ℝ))) := by
      dsimp [S_slice]
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [hsub]
    calc |∑ j ∈ Finset.range ℓ, ∑ i ∈ B j, _|
        ≤ ∑ j ∈ Finset.range ℓ, |∑ i ∈ B j, _| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range ℓ, ∑ i ∈ B j, (1 / 64 : ℝ) := by
          apply Finset.sum_le_sum
          intro j _
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun i hi => ?_)
          simp only [B, Finset.mem_filter] at hi
          have hhi : tauCoord ℓ (nthPrime i) ≤ α := by
            have hle : ((j : ℝ) + 1) ≤ (ℓ : ℝ) := by
              have : j ∈ Finset.range ℓ := by assumption
              rw [Finset.mem_range] at this
              exact_mod_cast this
            have h1 : ((j : ℝ) + 1) * α / (ℓ : ℝ) ≤ α := by
              rw [div_le_iff₀ hℓpos, mul_comm α (ℓ : ℝ)]; exact mul_le_mul_of_nonneg_right hle hα0
            linarith [hi.2.2]
          rw [max_eq_right (by linarith : 0 ≤ α - tauCoord ℓ (nthPrime i)), ← mul_sub,
            abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (ℓ : ℝ) / 64)]
          have hdiff : |(α - tauCoord ℓ (nthPrime i)) - (α - (j : ℝ) * α / (ℓ : ℝ))| ≤ α / (ℓ : ℝ) := by
            rw [abs_le]
            have h1 : ((j : ℝ) + 1) * α / (ℓ : ℝ) - (j : ℝ) * α / (ℓ : ℝ) = α / (ℓ : ℝ) := by ring
            constructor <;> linarith [hi.2.1, hi.2.2]
          calc ((ℓ : ℝ) / 64) * |(α - tauCoord ℓ (nthPrime i)) - (α - (j : ℝ) * α / (ℓ : ℝ))|
              ≤ ((ℓ : ℝ) / 64) * (α / (ℓ : ℝ)) := mul_le_mul_of_nonneg_left hdiff (by positivity)
            _ = α / 64 := by field_simp [ne_of_gt hℓpos]
            _ ≤ 1 / 64 := by linarith
      _ = (1 / 64 : ℝ) * (((Finset.range ℓ).biUnion B).card : ℝ) := by
          rw [← Finset.sum_biUnion hdisj, Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ (1 / 64 : ℝ) * ((refPrimeIndices ℓ).card : ℝ) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          rw [hunion]
          exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
  -- Step 2: Replace (B j).card by (b_j - a_j) / log Y using primeCount_Ico_sub_logIntegral_le 3 + logIntegral_sub_bounds
  let xpt : ℕ → ℝ := fun j => Y * (2 : ℝ) ^ (-((j : ℝ) * α / (ℓ : ℝ)) / 2)
  set S_geom : ℝ := ∑ j ∈ Finset.range ℓ, ((ℓ : ℝ) / 64) * (α - (j : ℝ) * α / (ℓ : ℝ)) * ((xpt j - xpt (j + 1)) / Real.log Y)
  have hlogY : Real.log Y = ((ℓ : ℝ) / 2) * Real.log 2 := Real.log_rpow (by norm_num) _
  have hlogY_pos : 0 < Real.log Y := by rw [hlogY]; positivity
  have hlog2_lb : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hY_div_logY : Y / Real.log Y ≤ 4 * (Y / (ℓ : ℝ)) := by
    have hlogY_lb : (ℓ : ℝ) / 4 ≤ Real.log Y := by rw [hlogY]; nlinarith
    calc Y / Real.log Y ≤ Y / ((ℓ : ℝ) / 4) := div_le_div_of_nonneg_left (le_of_lt hY_pos) (by positivity) hlogY_lb
      _ = 4 * (Y / (ℓ : ℝ)) := by ring
  have hstep2 : |S_slice - S_geom| ≤ (C_pi / 64 + 1 / 2) * (Y / (ℓ : ℝ)) := by
    have hsub : S_slice - S_geom =
        ∑ j ∈ Finset.range ℓ, ((ℓ : ℝ) / 64) * (α - (j : ℝ) * α / (ℓ : ℝ)) *
          (((B j).card : ℝ) - (xpt j - xpt (j + 1)) / Real.log Y) := by
      dsimp [S_slice, S_geom]
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro j _; ring
    rw [hsub]
    have hterm : ∀ j ∈ Finset.range ℓ,
        |((B j).card : ℝ) - (xpt j - xpt (j + 1)) / Real.log Y| ≤
          C_pi * (Y / (ℓ : ℝ) ^ 3) + (2 / (ℓ : ℝ)) * ((xpt j - xpt (j + 1)) / Real.log Y) := by
      intro j hj
      rw [Finset.mem_range] at hj
      have hj1_le : ((j : ℝ) + 1) ≤ (ℓ : ℝ) := by exact_mod_cast hj
      have ha_ge : Y / 2 ≤ xpt (j + 1) := by
        dsimp [xpt]
        have hexp : -(1 : ℝ) ≤ -(((j + 1 : ℕ) : ℝ) * α / (ℓ : ℝ)) / 2 := by
          push_cast
          have h1 : ((j : ℝ) + 1) * α / (ℓ : ℝ) ≤ 1 := by
            rw [div_le_one hℓpos]; nlinarith
          linarith
        have h1 : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-(((j + 1 : ℕ) : ℝ) * α / (ℓ : ℝ)) / 2) := by
          calc (1 / 2 : ℝ) = (2 : ℝ) ^ (-(1 : ℝ)) := by norm_num
            _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
        have := mul_le_mul_of_nonneg_left h1 (le_of_lt hY_pos)
        linarith
      have hab : xpt (j + 1) ≤ xpt j := by
        dsimp [xpt]
        apply mul_le_mul_of_nonneg_left _ (le_of_lt hY_pos)
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        push_cast
        have : (j : ℝ) * α / (ℓ : ℝ) ≤ ((j : ℝ) + 1) * α / (ℓ : ℝ) :=
          div_le_div_of_nonneg_right (by nlinarith) (le_of_lt hℓpos)
        linarith
      have hb_le : xpt j ≤ Y := by
        dsimp [xpt]
        have h1 : (2 : ℝ) ^ (-((j : ℝ) * α / (ℓ : ℝ)) / 2) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by
            have : 0 ≤ (j : ℝ) * α / (ℓ : ℝ) := by positivity
            linarith)
        calc Y * (2 : ℝ) ^ (-((j : ℝ) * α / (ℓ : ℝ)) / 2) ≤ Y * 1 := mul_le_mul_of_nonneg_left h1 (le_of_lt hY_pos)
          _ = Y := mul_one _
      have hB_eq : B j = (Finset.range (2 ^ ℓ)).filter fun i =>
          xpt (j + 1) ≤ (nthPrime i : ℝ) ∧ (nthPrime i : ℝ) < xpt j := by
        ext i
        simp only [B, refPrimeIndices, Finset.mem_filter, xpt]
        have hY1_le : Y / Real.sqrt 2 ≤ Y * (2 : ℝ) ^ (-(((j + 1 : ℕ) : ℝ) * α / (ℓ : ℝ)) / 2) := by
          rw [div_eq_mul_inv, Real.sqrt_eq_rpow, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
          apply mul_le_mul_of_nonneg_left _ (le_of_lt hY_pos)
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
          push_cast
          have h1 : ((j : ℝ) + 1) * α / (ℓ : ℝ) ≤ 1 := by rw [div_le_one hℓpos]; nlinarith
          linarith
        have hlt_Y : Y * (2 : ℝ) ^ (-((j : ℝ) * α / (ℓ : ℝ)) / 2) ≤ Y := hb_le
        constructor
        · rintro ⟨⟨hr, hlo, _⟩, h1, h2⟩
          have hp_pos : 0 < nthPrime i := (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i).pos
          refine ⟨hr, ?_, ?_⟩
          · have := (tauCoord_le_iff (ℓ := ℓ) (p := nthPrime i) (v := ((j + 1 : ℕ) : ℝ) * α / (ℓ : ℝ)) hp_pos).mp
              (by push_cast; exact h2)
            exact this
          · by_contra hge; push Not at hge
            have := (tauCoord_le_iff (ℓ := ℓ) (p := nthPrime i) (v := (j : ℝ) * α / (ℓ : ℝ)) hp_pos).mpr hge
            linarith
        · rintro ⟨hr, hge, hlt⟩
          have hp_pos : 0 < nthPrime i := (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i).pos
          refine ⟨⟨hr, le_trans hY1_le hge, lt_of_lt_of_le hlt hlt_Y⟩, ?_, ?_⟩
          · by_contra hle; push Not at hle
            have := (tauCoord_le_iff (ℓ := ℓ) (p := nthPrime i) (v := (j : ℝ) * α / (ℓ : ℝ)) hp_pos).mp hle
            linarith
          · have := (tauCoord_le_iff (ℓ := ℓ) (p := nthPrime i) (v := ((j + 1 : ℕ) : ℝ) * α / (ℓ : ℝ)) hp_pos).mpr hge
            push_cast at this; exact this
      have hcnt_err : |((B j).card : ℝ) - (logIntegral (xpt j) - logIntegral (xpt (j + 1)))| ≤
          C_pi * (Y / (ℓ : ℝ) ^ 3) := by
        rw [hB_eq]; exact hpi (xpt (j + 1)) (xpt j) ha_ge hab hb_le
      have ha_ge2 : 2 ≤ xpt (j + 1) := by
        have h8 : (8 : ℝ) ≤ Y := by
          calc (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) := by norm_num
            _ ≤ (2 : ℝ) ^ ((ℓ : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        linarith
      have hli_bds := logIntegral_sub_bounds ha_ge2 hab
      have hli_lo : (xpt j - xpt (j + 1)) / Real.log Y ≤ logIntegral (xpt j) - logIntegral (xpt (j + 1)) := by
        have hlog_le : Real.log (xpt j) ≤ Real.log Y := Real.log_le_log (by linarith) hb_le
        have hlog_pos : 0 < Real.log (xpt j) := Real.log_pos (by linarith)
        exact le_trans (div_le_div_of_nonneg_left (by linarith) hlog_pos hlog_le) hli_bds.1
      have hli_hi : logIntegral (xpt j) - logIntegral (xpt (j + 1)) ≤
          (1 + 2 / (ℓ : ℝ)) * ((xpt j - xpt (j + 1)) / Real.log Y) := by
        have hlog_a_lb : (((ℓ : ℝ) - 1) / 2) * Real.log 2 ≤ Real.log (xpt (j + 1)) := by
          have hY1_le : Y / Real.sqrt 2 ≤ xpt (j + 1) := by
            dsimp [xpt]
            rw [div_eq_mul_inv, Real.sqrt_eq_rpow, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
            apply mul_le_mul_of_nonneg_left _ (le_of_lt hY_pos)
            apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
            push_cast
            have h1 : ((j : ℝ) + 1) * α / (ℓ : ℝ) ≤ 1 := by rw [div_le_one hℓpos]; nlinarith
            linarith
          have hlogY1 : Real.log (Y / Real.sqrt 2) = (((ℓ : ℝ) - 1) / 2) * Real.log 2 := by
            rw [Real.log_div (ne_of_gt hY_pos) (ne_of_gt hsq2_pos), hlogY, Real.log_sqrt (by norm_num)]; ring
          rw [← hlogY1]; exact Real.log_le_log (by positivity) hY1_le
        have hlog_a_pos : 0 < Real.log (xpt (j + 1)) := lt_of_lt_of_le (by nlinarith) hlog_a_lb
        have hrat : Real.log Y / Real.log (xpt (j + 1)) ≤ 1 + 2 / (ℓ : ℝ) := by
          rw [div_le_iff₀ hlog_a_pos, hlogY]
          have h1 : (ℓ : ℝ) ≤ (1 + 2 / (ℓ : ℝ)) * ((ℓ : ℝ) - 1) := by
            have : (1 + 2 / (ℓ : ℝ)) * ((ℓ : ℝ) - 1) = (ℓ : ℝ) + 1 - 2 / (ℓ : ℝ) := by
              field_simp [ne_of_gt hℓpos]; ring
            rw [this]
            have : 2 / (ℓ : ℝ) ≤ 1 := by rw [div_le_one hℓpos]; linarith
            linarith
          nlinarith
        calc logIntegral (xpt j) - logIntegral (xpt (j + 1))
            ≤ (xpt j - xpt (j + 1)) / Real.log (xpt (j + 1)) := hli_bds.2
          _ = (Real.log Y / Real.log (xpt (j + 1))) * ((xpt j - xpt (j + 1)) / Real.log Y) := by
              field_simp [ne_of_gt hlogY_pos, ne_of_gt hlog_a_pos]
          _ ≤ (1 + 2 / (ℓ : ℝ)) * ((xpt j - xpt (j + 1)) / Real.log Y) :=
              mul_le_mul_of_nonneg_right hrat (div_nonneg (by linarith) (le_of_lt hlogY_pos))
      have hli_diff : |(logIntegral (xpt j) - logIntegral (xpt (j + 1))) -
          (xpt j - xpt (j + 1)) / Real.log Y| ≤
          (2 / (ℓ : ℝ)) * ((xpt j - xpt (j + 1)) / Real.log Y) := by
        rw [abs_le]; constructor <;> linarith
      have htri := abs_sub_le ((B j).card : ℝ)
        (logIntegral (xpt j) - logIntegral (xpt (j + 1))) ((xpt j - xpt (j + 1)) / Real.log Y)
      linarith
    have htel : ∑ j ∈ Finset.range ℓ, (xpt j - xpt (j + 1)) = xpt 0 - xpt ℓ := by
      simpa using Finset.sum_range_sub' xpt ℓ
    have htel_le : ∑ j ∈ Finset.range ℓ, (xpt j - xpt (j + 1)) ≤ Y := by
      rw [htel]
      have hx0 : xpt 0 = Y := by dsimp [xpt]; simp
      have hxℓ : 0 ≤ xpt ℓ := by dsimp [xpt]; positivity
      linarith
    calc |∑ j ∈ Finset.range ℓ, _|
        ≤ ∑ j ∈ Finset.range ℓ, |((ℓ : ℝ) / 64) * (α - (j : ℝ) * α / (ℓ : ℝ)) *
            (((B j).card : ℝ) - (xpt j - xpt (j + 1)) / Real.log Y)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range ℓ, ((ℓ : ℝ) / 64) *
            (C_pi * (Y / (ℓ : ℝ) ^ 3) + (2 / (ℓ : ℝ)) * ((xpt j - xpt (j + 1)) / Real.log Y)) := by
          apply Finset.sum_le_sum
          intro j hj
          have hw_nn : 0 ≤ α - (j : ℝ) * α / (ℓ : ℝ) := by
            rw [Finset.mem_range] at hj
            have : (j : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast le_of_lt hj
            have : (j : ℝ) * α / (ℓ : ℝ) ≤ α := by rw [div_le_iff₀ hℓpos]; nlinarith
            linarith
          have hw_le1 : α - (j : ℝ) * α / (ℓ : ℝ) ≤ 1 := by
            have : 0 ≤ (j : ℝ) * α / (ℓ : ℝ) := by positivity
            linarith
          rw [abs_mul, abs_of_nonneg (mul_nonneg (by positivity) hw_nn)]
          calc ((ℓ : ℝ) / 64) * (α - (j : ℝ) * α / (ℓ : ℝ)) *
                |((B j).card : ℝ) - (xpt j - xpt (j + 1)) / Real.log Y|
              ≤ ((ℓ : ℝ) / 64) * 1 * (C_pi * (Y / (ℓ : ℝ) ^ 3) +
                  (2 / (ℓ : ℝ)) * ((xpt j - xpt (j + 1)) / Real.log Y)) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hw_le1 (by positivity))
                  (hterm j hj) (abs_nonneg _) (by positivity)
            _ = _ := by ring
      _ = (C_pi / 64) * (Y / (ℓ : ℝ)) + (2 / 64 : ℝ) * ((∑ j ∈ Finset.range ℓ, (xpt j - xpt (j + 1))) / Real.log Y) := by
          simp_rw [mul_add]
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          have h2 : ∑ j ∈ Finset.range ℓ, ((ℓ : ℝ) / 64) * ((2 / (ℓ : ℝ)) * ((xpt j - xpt (j + 1)) / Real.log Y)) =
              (2 / 64 : ℝ) * ((∑ j ∈ Finset.range ℓ, (xpt j - xpt (j + 1))) / Real.log Y) := by
            rw [Finset.sum_div, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro j _
            field_simp [ne_of_gt hℓpos]
          rw [h2]
          congr 1
          field_simp [ne_of_gt hℓpos]
      _ ≤ (C_pi / 64) * (Y / (ℓ : ℝ)) + (2 / 64 : ℝ) * (4 * (Y / (ℓ : ℝ))) := by
          have h1 : (∑ j ∈ Finset.range ℓ, (xpt j - xpt (j + 1))) / Real.log Y ≤ 4 * (Y / (ℓ : ℝ)) :=
            le_trans (div_le_div_of_nonneg_right htel_le (le_of_lt hlogY_pos)) hY_div_logY
          linarith
      _ ≤ (C_pi / 64 + 1 / 2) * (Y / (ℓ : ℝ)) := by linarith
  -- Step 3: Evaluate S_geom via geom_sum_sbp_approx
  set M_num : ℝ := ((ℓ : ℝ) / 64) * (Y / Real.log Y) * (α - 2 * (1 - (2 : ℝ) ^ (-α / 2)) / Real.log 2)
  set M_den : ℝ := (Y / Real.log Y) * (1 - (2 : ℝ) ^ (-(1 : ℝ) / 2))
  have hstep3 : |S_geom - M_num| ≤ (1 / 4 : ℝ) * (Y / (ℓ : ℝ)) := by
    have hfactor : S_geom = ((ℓ : ℝ) / 64) * (Y / Real.log Y) *
        ∑ j ∈ Finset.range ℓ, (α - (j : ℝ) * α / (ℓ : ℝ)) *
          ((2 : ℝ) ^ (-((j : ℝ) * α / (ℓ : ℝ)) / 2) -
           (2 : ℝ) ^ (-(((j : ℝ) + 1) * α / (ℓ : ℝ)) / 2)) := by
      dsimp [S_geom, xpt]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j _
      push_cast; ring
    rw [hfactor]
    dsimp [M_num]
    rw [← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < ((ℓ : ℝ) / 64) * (Y / Real.log Y))]
    have hgs := geom_sum_sbp_approx (by omega : 16 ≤ ℓ) hα0 hα1
    calc ((ℓ : ℝ) / 64) * (Y / Real.log Y) * _
        ≤ ((ℓ : ℝ) / 64) * (Y / Real.log Y) * (4 / (ℓ : ℝ)) :=
          mul_le_mul_of_nonneg_left hgs (by positivity)
      _ = (1 / 16 : ℝ) * (Y / Real.log Y) := by field_simp [ne_of_gt hℓpos]; ring
      _ ≤ (1 / 16 : ℝ) * (4 * (Y / (ℓ : ℝ))) := mul_le_mul_of_nonneg_left hY_div_logY (by norm_num)
      _ = (1 / 4 : ℝ) * (Y / (ℓ : ℝ)) := by ring
  -- Step 4: Compare (refPrimeIndices ℓ).card with M_den
  have hden_err : |((refPrimeIndices ℓ).card : ℝ) - M_den| ≤ (C_pi + 8) * (Y / (ℓ : ℝ) ^ 2) := by
    have ha_ge : Y / 2 ≤ Y / Real.sqrt 2 := by
      apply div_le_div_of_nonneg_left (le_of_lt hY_pos) hsq2_pos
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have ha_le : Y / Real.sqrt 2 ≤ Y := by
      have h1 : (1 : ℝ) ≤ Real.sqrt 2 := by
        calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
          _ ≤ Real.sqrt 2 := Real.sqrt_le_sqrt (by norm_num)
      exact div_le_self (le_of_lt hY_pos) h1
    have hcnt : |((refPrimeIndices ℓ).card : ℝ) - (logIntegral Y - logIntegral (Y / Real.sqrt 2))| ≤
        C_pi * (Y / (ℓ : ℝ) ^ 3) := hpi (Y / Real.sqrt 2) Y ha_ge ha_le (le_refl Y)
    have hY1_ge2 : 2 ≤ Y / Real.sqrt 2 := by
      have h8 : (8 : ℝ) ≤ Y := by
        calc (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) := by norm_num
          _ ≤ (2 : ℝ) ^ ((ℓ : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have hsq2_lt2 : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      rw [le_div_iff₀ hsq2_pos]; linarith
    have hli_bds := logIntegral_sub_bounds hY1_ge2 ha_le
    have hsqrt_eq : Y - Y / Real.sqrt 2 = Y * (1 - (2 : ℝ) ^ (-(1 : ℝ) / 2)) := by
      rw [div_eq_mul_inv, Real.sqrt_eq_rpow, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]; ring_nf
    have hM_den_eq : M_den = (Y - Y / Real.sqrt 2) / Real.log Y := by
      dsimp [M_den]; rw [hsqrt_eq]; ring
    have hlogY1 : Real.log (Y / Real.sqrt 2) = (((ℓ : ℝ) - 1) / 2) * Real.log 2 := by
      rw [Real.log_div (ne_of_gt hY_pos) (ne_of_gt hsq2_pos), hlogY, Real.log_sqrt (by norm_num)]; ring
    have hlogY1_pos : 0 < Real.log (Y / Real.sqrt 2) := by rw [hlogY1]; nlinarith
    have hrat : Real.log Y / Real.log (Y / Real.sqrt 2) ≤ 1 + 2 / (ℓ : ℝ) := by
      rw [div_le_iff₀ hlogY1_pos, hlogY, hlogY1]
      have h1 : (ℓ : ℝ) ≤ (1 + 2 / (ℓ : ℝ)) * ((ℓ : ℝ) - 1) := by
        have : (1 + 2 / (ℓ : ℝ)) * ((ℓ : ℝ) - 1) = (ℓ : ℝ) + 1 - 2 / (ℓ : ℝ) := by
          field_simp [ne_of_gt hℓpos]; ring
        rw [this]
        have : 2 / (ℓ : ℝ) ≤ 1 := by rw [div_le_one hℓpos]; linarith
        linarith
      nlinarith
    have hli_diff : |(logIntegral Y - logIntegral (Y / Real.sqrt 2)) - M_den| ≤ 8 * (Y / (ℓ : ℝ) ^ 2) := by
      rw [hM_den_eq, abs_le]
      have hhi : logIntegral Y - logIntegral (Y / Real.sqrt 2) ≤ (1 + 2 / (ℓ : ℝ)) * ((Y - Y / Real.sqrt 2) / Real.log Y) := by
        calc logIntegral Y - logIntegral (Y / Real.sqrt 2)
            ≤ (Y - Y / Real.sqrt 2) / Real.log (Y / Real.sqrt 2) := hli_bds.2
          _ = (Real.log Y / Real.log (Y / Real.sqrt 2)) * ((Y - Y / Real.sqrt 2) / Real.log Y) := by
              field_simp [ne_of_gt hlogY_pos, ne_of_gt hlogY1_pos]
          _ ≤ (1 + 2 / (ℓ : ℝ)) * ((Y - Y / Real.sqrt 2) / Real.log Y) :=
              mul_le_mul_of_nonneg_right hrat (div_nonneg (by linarith) (le_of_lt hlogY_pos))
      have hbd2 : (2 / (ℓ : ℝ)) * ((Y - Y / Real.sqrt 2) / Real.log Y) ≤ 8 * (Y / (ℓ : ℝ) ^ 2) := by
        have h1 : (Y - Y / Real.sqrt 2) / Real.log Y ≤ Y / Real.log Y :=
          div_le_div_of_nonneg_right (by linarith [div_pos hY_pos hsq2_pos]) (le_of_lt hlogY_pos)
        calc (2 / (ℓ : ℝ)) * ((Y - Y / Real.sqrt 2) / Real.log Y)
            ≤ (2 / (ℓ : ℝ)) * (4 * (Y / (ℓ : ℝ))) :=
              mul_le_mul_of_nonneg_left (le_trans h1 hY_div_logY) (by positivity)
          _ = 8 * (Y / (ℓ : ℝ) ^ 2) := by ring
      constructor <;> linarith [hli_bds.1]
    have hcnt2 : C_pi * (Y / (ℓ : ℝ) ^ 3) ≤ C_pi * (Y / (ℓ : ℝ) ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ (le_of_lt hCpi_pos)
      exact div_le_div_of_nonneg_left (le_of_lt hY_pos) (sq_pos_of_pos hℓpos) (by nlinarith)
    have htri := abs_sub_le ((refPrimeIndices ℓ).card : ℝ)
      (logIntegral Y - logIntegral (Y / Real.sqrt 2)) M_den
    linarith
  -- Step 5: Combine via |a/b - c/d| ≤ (|a - c| + |c/d| * |b - d|) / b
  have h1m_pos : 0 < 1 - (2 : ℝ) ^ (-(1 : ℝ) / 2) := by
    have : (2 : ℝ) ^ (-(1 : ℝ) / 2) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
    linarith
  have hM_den_pos : 0 < M_den := by dsimp [M_den]; positivity
  have hmain_eq : M_num / M_den = mainTerm := by
    dsimp [M_num, M_den, mainTerm]
    field_simp [ne_of_gt hY_pos, ne_of_gt hlogY_pos, ne_of_gt h1m_pos]
  have hmain_abs : |mainTerm| ≤ (ℓ : ℝ) / 16 := by
    dsimp [mainTerm]
    have h1m_lb : (1 / 4 : ℝ) ≤ 1 - (2 : ℝ) ^ (-(1 : ℝ) / 2) := by
      rw [show (2 : ℝ) ^ (-(1 : ℝ) / 2) = (Real.sqrt 2)⁻¹ by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]; ring_nf]
      have hsq2_gt : (1.4 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
      have hinv : (Real.sqrt 2)⁻¹ ≤ 3 / 4 := by rw [inv_le_comm₀ hsq2_pos (by norm_num)]; linarith
      linarith
    have hnum_le : |α - 2 * (1 - (2 : ℝ) ^ (-α / 2)) / Real.log 2| ≤ 1 := by
      have h1 : 0 ≤ 1 - (2 : ℝ) ^ (-α / 2) := by
        have : (2 : ℝ) ^ (-α / 2) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
        linarith
      have h2 : 1 - (2 : ℝ) ^ (-α / 2) ≤ α * Real.log 2 / 2 := by
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
        have : Real.log 2 * (-α / 2) = -(α * Real.log 2 / 2) := by ring
        rw [this]; linarith [Real.add_one_le_exp (-(α * Real.log 2 / 2))]
      have h3 : 2 * (1 - (2 : ℝ) ^ (-α / 2)) / Real.log 2 ≤ α := by
        rw [div_le_iff₀ hlog2]; linarith
      have h4 : 0 ≤ 2 * (1 - (2 : ℝ) ^ (-α / 2)) / Real.log 2 := by positivity
      rw [abs_le]; constructor <;> linarith
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (ℓ : ℝ) / 64), abs_div, abs_of_pos h1m_pos]
    calc ((ℓ : ℝ) / 64) * (|α - 2 * (1 - (2 : ℝ) ^ (-α / 2)) / Real.log 2| / (1 - (2 : ℝ) ^ (-(1 : ℝ) / 2)))
        ≤ ((ℓ : ℝ) / 64) * (1 / (1 / 4)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact le_trans (div_le_div_of_nonneg_right hnum_le (le_of_lt h1m_pos))
            (div_le_div_of_nonneg_left (by norm_num) (by norm_num) h1m_lb)
      _ = (ℓ : ℝ) / 16 := by ring
  have hnum_err : |S_ref - M_num| ≤ (1 / 64 : ℝ) * ((refPrimeIndices ℓ).card : ℝ) +
      (C_pi / 64 + 1) * (Y / (ℓ : ℝ)) := by
    have t1 := abs_sub_le S_ref S_slice M_num
    have t2 := abs_sub_le S_slice S_geom M_num
    linarith
  have hratio_id : S_ref / ((refPrimeIndices ℓ).card : ℝ) - mainTerm =
      ((S_ref - M_num) + mainTerm * (M_den - ((refPrimeIndices ℓ).card : ℝ))) /
        ((refPrimeIndices ℓ).card : ℝ) := by
    rw [← hmain_eq]
    field_simp [ne_of_gt href_pos, ne_of_gt hM_den_pos]
    ring
  change |S_ref / ((refPrimeIndices ℓ).card : ℝ) - mainTerm| ≤ C_ref
  rw [hratio_id, abs_div, abs_of_pos href_pos]
  have htot_num : |(S_ref - M_num) + mainTerm * (M_den - ((refPrimeIndices ℓ).card : ℝ))| ≤
      (1 / 64 : ℝ) * ((refPrimeIndices ℓ).card : ℝ) +
        (C_pi / 64 + 1 + (C_pi + 8) / 16) * (Y / (ℓ : ℝ)) := by
    have t1 := abs_add_le (S_ref - M_num) (mainTerm * (M_den - ((refPrimeIndices ℓ).card : ℝ)))
    rw [abs_mul, abs_sub_comm M_den] at t1
    have hprod : |mainTerm| * |((refPrimeIndices ℓ).card : ℝ) - M_den| ≤
        ((C_pi + 8) / 16) * (Y / (ℓ : ℝ)) := by
      calc |mainTerm| * |((refPrimeIndices ℓ).card : ℝ) - M_den|
          ≤ ((ℓ : ℝ) / 16) * ((C_pi + 8) * (Y / (ℓ : ℝ) ^ 2)) :=
            mul_le_mul hmain_abs hden_err (abs_nonneg _) (by positivity)
        _ = ((C_pi + 8) / 16) * (Y / (ℓ : ℝ)) := by field_simp [ne_of_gt hℓpos]
    linarith
  calc |(S_ref - M_num) + mainTerm * (M_den - ((refPrimeIndices ℓ).card : ℝ))| / ((refPrimeIndices ℓ).card : ℝ)
      ≤ ((1 / 64 : ℝ) * ((refPrimeIndices ℓ).card : ℝ) +
          (C_pi / 64 + 1 + (C_pi + 8) / 16) * (Y / (ℓ : ℝ))) / ((refPrimeIndices ℓ).card : ℝ) :=
        div_le_div_of_nonneg_right htot_num (le_of_lt href_pos)
    _ = (1 / 64 : ℝ) + (C_pi / 64 + 1 + (C_pi + 8) / 16) * ((Y / (ℓ : ℝ)) / ((refPrimeIndices ℓ).card : ℝ)) := by
        field_simp [ne_of_gt href_pos]
    _ ≤ (1 / 64 : ℝ) + (C_pi / 64 + 1 + (C_pi + 8) / 16) * 4 := by
        have hdiv : (Y / (ℓ : ℝ)) / ((refPrimeIndices ℓ).card : ℝ) ≤ 4 := by
          rw [div_le_iff₀ href_pos]; linarith
        have := mul_le_mul_of_nonneg_left hdiv (show (0 : ℝ) ≤ C_pi / 64 + 1 + (C_pi + 8) / 16 by positivity)
        linarith
    _ ≤ C_ref := by dsimp [C_ref]; linarith

set_option maxHeartbeats 400000 in
/-- **Release-1 Root 3 (Theorem 2(3), equation (1.15)).** -/
theorem bitCellPostWindowExcess_asymptotic_proved
    (_hGrid : ShortIntervalPrimeGrid) (hTail : ExceptionalExcessTail) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ ℓ : ℕ in Filter.atTop,
      ∀ α : ℝ, 0 ≤ α → α ≤ 1 →
        let meanU : ℝ :=
          (∑ i ∈ bitCellCohort ℓ α,
            (postWindowExcess ℓ (nthPrime i) (nthPrime (i + rankRule ℓ α (nthPrime i))) : ℝ)) /
          ((bitCellCohort ℓ α).card : ℝ)
        let mainTerm : ℝ :=
          ((ℓ : ℝ) / 64) *
            ((α - 2 * (1 - (2 : ℝ) ^ (-α / 2)) / Real.log 2) /
             (1 - (2 : ℝ) ^ (-(1 : ℝ) / 2)))
        0 < (bitCellCohort ℓ α).card ∧
        |meanU - mainTerm| ≤ C := by
  obtain ⟨C_t, hCt_pos, htail_ev⟩ := hTail
  obtain ⟨C_ref, hCref_pos, href_ev⟩ := ref_sum_max_approx
  have hcoh_ev := cohort_cards_lower_and_upper
  -- Dominance: 128 * (1 + cStar) * ℓ^4 ≤ √Y
  have hdom_ev : ∀ᶠ ℓ : ℕ in atTop,
      128 * (1 + cStar) * (ℓ : ℝ) ^ 4 ≤ Real.sqrt ((2 : ℝ) ^ ((ℓ : ℝ) / 2)) := by
    have hlim : Tendsto (fun x : ℝ => x ^ 4 / Real.exp (Real.log 2 / 4 * x)) atTop (nhds 0) := by
      have h := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 4
      have hsc : Tendsto (fun x : ℝ => Real.log 2 / 4 * x) atTop atTop :=
        Tendsto.const_mul_atTop (div_pos (Real.log_pos (by norm_num)) (by norm_num)) tendsto_id
      have hcomp := (h.comp hsc).const_mul (((Real.log 2 / 4) ^ 4)⁻¹)
      rw [mul_zero] at hcomp
      refine hcomp.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x _
      have hc : (Real.log 2 / 4 : ℝ) ≠ 0 := ne_of_gt (div_pos (Real.log_pos (by norm_num)) (by norm_num))
      rw [Function.comp_apply, mul_pow, Real.exp_neg, div_eq_mul_inv]
      field_simp [hc]
    have hpos_c : 0 < 128 * (1 + cStar) := by have := cStar_pos; positivity
    have hnat := hlim.comp tendsto_natCast_atTop_atTop
    filter_upwards [hnat.eventually (Metric.ball_mem_nhds 0 (inv_pos.mpr hpos_c)),
      eventually_ge_atTop 1] with ℓ hℓ hℓ1
    have hsq_eq : Real.sqrt ((2 : ℝ) ^ ((ℓ : ℝ) / 2)) = Real.exp (Real.log 2 / 4 * (ℓ : ℝ)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      ring_nf
    have hsq_pos : 0 < Real.sqrt ((2 : ℝ) ^ ((ℓ : ℝ) / 2)) :=
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos (by norm_num) _)
    rw [Function.comp_apply, ← hsq_eq, dist_zero_right, Real.norm_eq_abs,
      abs_of_pos (div_pos (pow_pos (by exact_mod_cast hℓ1 : (0 : ℝ) < ℓ) 4) hsq_pos)] at hℓ
    have h1 := (div_lt_iff₀ hsq_pos).mp hℓ
    have h2 := mul_lt_mul_of_pos_left h1 hpos_c
    have h3 : (128 * (1 + cStar)) * ((128 * (1 + cStar))⁻¹ * Real.sqrt ((2 : ℝ) ^ ((ℓ : ℝ) / 2))) =
        Real.sqrt ((2 : ℝ) ^ ((ℓ : ℝ) / 2)) := by
      rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hpos_c), one_mul]
    linarith
  set C : ℝ := C_ref + 2 * C_t + 25
  refine ⟨C, by positivity, ?_⟩
  filter_upwards [htail_ev, href_ev, hcoh_ev, hdom_ev, eventually_ge_atTop 200] with
      ℓ htail href_approx hcoh hdom hℓ200
  intro α hα0 hα1
  set Y : ℝ := (2 : ℝ) ^ ((ℓ : ℝ) / 2)
  set meanU : ℝ :=
    (∑ i ∈ bitCellCohort ℓ α,
      (postWindowExcess ℓ (nthPrime i) (nthPrime (i + rankRule ℓ α (nthPrime i))) : ℝ)) /
    ((bitCellCohort ℓ α).card : ℝ)
  set mainTerm : ℝ :=
    ((ℓ : ℝ) / 64) *
      ((α - 2 * (1 - (2 : ℝ) ^ (-α / 2)) / Real.log 2) /
       (1 - (2 : ℝ) ^ (-(1 : ℝ) / 2)))
  have hℓ200_r : (200 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ200
  have hℓpos : (0 : ℝ) < (ℓ : ℝ) := by linarith
  have hY_pos : 0 < Y := Real.rpow_pos_of_pos (by norm_num) _
  rcases hcoh with ⟨href_lb, href_ub, hcoh_α⟩
  obtain ⟨hcoh_lb, hcoh_pos⟩ := hcoh_α α hα0 hα1
  have hcoh_pos_r : (0 : ℝ) < ((bitCellCohort ℓ α).card : ℝ) := by exact_mod_cast hcoh_pos
  have href_pos_r : (0 : ℝ) < ((refPrimeIndices ℓ).card : ℝ) := lt_of_lt_of_le (by positivity) href_lb
  refine ⟨hcoh_pos, ?_⟩
  -- Define good/bad split on bitCellCohort ℓ α
  let good : ℕ → Prop := fun i =>
    let p := nthPrime i
    let q := nthPrime (i + rankRule ℓ α p)
    |(q : ℝ) - (p : ℝ) - (rankRule ℓ α p : ℝ) * Real.log (p : ℝ)| ≤ Real.sqrt Y / (ℓ : ℝ) ^ 3
  let U : ℕ → ℝ := fun i =>
    (postWindowExcess ℓ (nthPrime i) (nthPrime (i + rankRule ℓ α (nthPrime i))) : ℝ)
  let V : ℕ → ℝ := fun i =>
    ((ℓ : ℝ) / 64) * max 0 (α - tauCoord ℓ (nthPrime i))
  obtain ⟨hbad_card, hbad_sum⟩ := htail α hα0 hα1
  set bad := (bitCellCohort ℓ α).filter (fun i => ¬ good i)
  set goodSet := (bitCellCohort ℓ α).filter good
  set goodRef := goodSet ∩ refPrimeIndices ℓ
  set goodDiff := goodSet \ refPrimeIndices ℓ
  -- Bound 2K * 4 ℓ^2 ≤ |bitCellCohort ℓ α|
  have hsymm := bitCellCohort_symmDiff_ref_le (by omega : 6 ≤ ℓ) hα0 hα1
  set K : ℕ := ⌊2 * cStar * Real.sqrt Y⌋₊
  have h2K_ℓ2 : (2 * K : ℝ) * (4 * (ℓ : ℝ) ^ 2) ≤ ((bitCellCohort ℓ α).card : ℝ) := by
    have hK_le : (K : ℝ) ≤ 2 * cStar * Real.sqrt Y :=
      Nat.floor_le (by have := cStar_pos; positivity)
    have hsq_sq : Real.sqrt Y * Real.sqrt Y = Y := Real.mul_self_sqrt (le_of_lt hY_pos)
    have h1 : 16 * cStar * (ℓ : ℝ) ^ 3 ≤ (1 / 8 : ℝ) * Real.sqrt Y := by
      have hℓ3_le : (ℓ : ℝ) ^ 3 ≤ (ℓ : ℝ) ^ 4 :=
        pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ (ℓ : ℝ)) (by norm_num)
      have hc_nn : 0 ≤ cStar := le_of_lt cStar_pos
      have h2 : 128 * cStar * (ℓ : ℝ) ^ 3 ≤ 128 * (1 + cStar) * (ℓ : ℝ) ^ 4 :=
        mul_le_mul (by linarith) hℓ3_le (pow_nonneg (le_of_lt hℓpos) 3) (by positivity)
      linarith
    have h2 : 16 * cStar * (ℓ : ℝ) ^ 2 * Real.sqrt Y ≤ (1 / 8 : ℝ) * (Y / (ℓ : ℝ)) := by
      rw [show (1 / 8 : ℝ) * (Y / (ℓ : ℝ)) = ((1 / 8 : ℝ) * Y) / (ℓ : ℝ) by ring,
        le_div_iff₀ hℓpos]
      have h3 := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg Y)
      calc 16 * cStar * (ℓ : ℝ) ^ 2 * Real.sqrt Y * (ℓ : ℝ)
          = (16 * cStar * (ℓ : ℝ) ^ 3) * Real.sqrt Y := by ring
        _ ≤ (1 / 8 : ℝ) * Real.sqrt Y * Real.sqrt Y := h3
        _ = (1 / 8 : ℝ) * Y := by rw [mul_assoc, hsq_sq]
    have h3 : (2 * K : ℝ) * (4 * (ℓ : ℝ) ^ 2) ≤ 16 * cStar * (ℓ : ℝ) ^ 2 * Real.sqrt Y := by
      have := mul_le_mul_of_nonneg_right (show (2 * K : ℝ) ≤ 4 * cStar * Real.sqrt Y by linarith)
        (show (0 : ℝ) ≤ 4 * (ℓ : ℝ) ^ 2 by positivity)
      linarith
    linarith
  -- Step A: |∑_{i ∈ bitCellCohort} U - ∑_{i ∈ goodRef} V| ≤ (C_t + 21) * |bitCellCohort|
  have hsum_split : ∑ i ∈ bitCellCohort ℓ α, U i =
      (∑ i ∈ bad, U i) + (∑ i ∈ goodDiff, U i) + (∑ i ∈ goodRef, U i) := by
    have h1 : ∑ i ∈ bitCellCohort ℓ α, U i = (∑ i ∈ goodSet, U i) + (∑ i ∈ bad, U i) :=
      (Finset.sum_filter_add_sum_filter_not (bitCellCohort ℓ α) good U).symm
    have h2 : ∑ i ∈ goodSet, U i = (∑ i ∈ goodRef, U i) + (∑ i ∈ goodDiff, U i) := by
      have hdisj : Disjoint goodRef goodDiff := Finset.disjoint_left.mpr fun i hi1 hi2 => by
        simp only [goodRef, goodDiff, Finset.mem_inter, Finset.mem_sdiff] at hi1 hi2
        exact hi2.2 hi1.2
      have hu : goodRef ∪ goodDiff = goodSet := by
        ext i; simp only [goodRef, goodDiff, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
        tauto
      rw [← Finset.sum_union hdisj, hu]
    linarith
  have hgoodDiff_bound : ∑ i ∈ goodDiff, U i ≤ ((bitCellCohort ℓ α).card : ℝ) := by
    have hsub : goodDiff ⊆ bitCellCohort ℓ α \ refPrimeIndices ℓ := by
      intro i hi
      simp only [goodDiff, goodSet, Finset.mem_sdiff, Finset.mem_filter] at hi ⊢
      exact ⟨hi.1.1, hi.2⟩
    have hcard_le : (goodDiff.card : ℝ) ≤ (2 * K : ℝ) := by
      have h1 := Finset.card_le_card hsub
      have hsymm' : (refPrimeIndices ℓ \ bitCellCohort ℓ α).card +
          (bitCellCohort ℓ α \ refPrimeIndices ℓ).card ≤ 2 * K := hsymm
      exact_mod_cast (by omega : goodDiff.card ≤ 2 * K)
    have hdom2 : 16 * (ℓ : ℝ) ^ 2 ≤ Real.sqrt Y := by
      have hc_nn : 0 ≤ cStar := le_of_lt cStar_pos
      have hℓ2_le : (ℓ : ℝ) ^ 2 ≤ (ℓ : ℝ) ^ 4 :=
        pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ (ℓ : ℝ)) (by norm_num)
      have h1 : 16 * (ℓ : ℝ) ^ 2 ≤ 128 * (1 + cStar) * (ℓ : ℝ) ^ 4 :=
        mul_le_mul (by linarith) hℓ2_le (sq_nonneg _) (by positivity)
      linarith
    calc ∑ i ∈ goodDiff, U i ≤ ∑ _i ∈ goodDiff, (4 * (ℓ : ℝ) ^ 2) := by
          apply Finset.sum_le_sum
          intro i hi
          simp only [goodDiff, goodSet, Finset.mem_sdiff, Finset.mem_filter] at hi
          exact postWindowExcess_good_cohort_bound hℓ200 hα0 hα1 hi.1.1 hi.1.2 hdom2
      _ = (goodDiff.card : ℝ) * (4 * (ℓ : ℝ) ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * K : ℝ) * (4 * (ℓ : ℝ) ^ 2) := mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ ≤ ((bitCellCohort ℓ α).card : ℝ) := h2K_ℓ2
  have hgoodRef_diff : |∑ i ∈ goodRef, U i - ∑ i ∈ goodRef, V i| ≤ 20 * ((bitCellCohort ℓ α).card : ℝ) := by
    rw [← Finset.sum_sub_distrib]
    have hdom4 : 4 * (ℓ : ℝ) ^ 4 ≤ Real.sqrt Y := by
      have hc_nn : 0 ≤ cStar := le_of_lt cStar_pos
      have h1 : 4 * (ℓ : ℝ) ^ 4 ≤ 128 * (1 + cStar) * (ℓ : ℝ) ^ 4 :=
        mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (le_of_lt hℓpos) 4)
      linarith
    calc |∑ i ∈ goodRef, (U i - V i)|
        ≤ ∑ i ∈ goodRef, |U i - V i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ goodRef, (20 : ℝ) := by
          apply Finset.sum_le_sum
          intro i hi
          simp only [goodRef, goodSet, bitCellCohort, refPrimeIndices, Finset.mem_inter, Finset.mem_filter] at hi
          rcases hi with ⟨⟨⟨_, hp2, hlo_pq, hhi_pq⟩, hgood⟩, ⟨_, hp_lo, hp_hi⟩⟩
          have hp_pr : (nthPrime i).Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i
          have hq_pr : (nthPrime (i + rankRule ℓ α (nthPrime i))).Prime :=
            Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _
          have hk_pos : 1 ≤ rankRule ℓ α (nthPrime i) := by
            have hc_lb : (1 / 2 : ℝ) < cStar := by
              unfold cStar
              have hsq2_lt : Real.sqrt 2 < 1.5 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
              have hlog2_lt : Real.log 2 < 1 := by
                rw [Real.log_lt_iff_lt_exp (by norm_num)]
                linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
              rw [lt_div_iff₀ (mul_pos (Real.sqrt_pos.mpr (by norm_num)) (Real.log_pos (by norm_num)))]
              have hmul : Real.sqrt 2 * Real.log 2 < 1.5 * 1 :=
                mul_lt_mul'' hsq2_lt hlog2_lt (Real.sqrt_nonneg _) (le_of_lt (Real.log_pos (by norm_num)))
              linarith
            have hsqp_ge2 : (2 : ℝ) ≤ Real.sqrt (nthPrime i : ℝ) := by
              have hsq2_lt2 : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
              have h1 : Y / 4 ≤ (nthPrime i : ℝ) :=
                le_trans (div_le_div_of_nonneg_left (le_of_lt hY_pos) (Real.sqrt_pos.mpr (by norm_num)) (by linarith)) hp_lo
              have h2 : Real.sqrt Y / 2 ≤ Real.sqrt (nthPrime i : ℝ) := by
                calc Real.sqrt Y / 2 = Real.sqrt (Y / 4) := by
                      rw [Real.sqrt_div (le_of_lt hY_pos), show Real.sqrt 4 = 2 by
                        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
                  _ ≤ Real.sqrt (nthPrime i : ℝ) := Real.sqrt_le_sqrt h1
              have h3 : (4 : ℝ) ≤ Real.sqrt Y := by
                have h4 : (1 : ℝ) ≤ (ℓ : ℝ) ^ 4 := one_le_pow₀ (by linarith)
                have hc_nn : 0 ≤ cStar := le_of_lt cStar_pos
                nlinarith
              linarith
            have h1α : (1 : ℝ) ≤ 1 + α / (ℓ : ℝ) := by linarith [div_nonneg hα0 (le_of_lt hℓpos)]
            have hge1 : (1 : ℝ) ≤ cStar * (1 + α / (ℓ : ℝ)) * Real.sqrt (nthPrime i : ℝ) := by
              calc (1 : ℝ) = (1 / 2 : ℝ) * 1 * 2 := by norm_num
                _ ≤ cStar * (1 + α / (ℓ : ℝ)) * Real.sqrt (nthPrime i : ℝ) :=
                    mul_le_mul (mul_le_mul (le_of_lt hc_lb) h1α (by norm_num) (le_of_lt cStar_pos))
                      hsqp_ge2 (by norm_num) (by have := cStar_pos; positivity)
            exact Nat.le_floor (by exact_mod_cast hge1)
          have hpq : nthPrime i < nthPrime (i + rankRule ℓ α (nthPrime i)) :=
            Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega)
          exact postWindowExcess_good_approx hℓ200 hα0 hα1 hp_pr hq_pr hp2 hpq hlo_pq hhi_pq
            hp_lo hp_hi hgood hdom4
      _ = (goodRef.card : ℝ) * 20 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((bitCellCohort ℓ α).card : ℝ) * 20 := by
          apply mul_le_mul_of_nonneg_right _ (by norm_num)
          exact_mod_cast Finset.card_le_card (Finset.inter_subset_left.trans (Finset.filter_subset _ _))
      _ = 20 * ((bitCellCohort ℓ α).card : ℝ) := by ring
  -- Step B: |∑_{i ∈ refPrimeIndices ℓ} V - ∑_{i ∈ goodRef} V| ≤ (C_t + 1) * |bitCellCohort ℓ α|
  have href_V_diff : |∑ i ∈ refPrimeIndices ℓ, V i - ∑ i ∈ goodRef, V i| ≤
      (C_t + 1) * ((bitCellCohort ℓ α).card : ℝ) := by
    have hsub_gr : goodRef ⊆ refPrimeIndices ℓ := Finset.inter_subset_right
    have hdiff_eq : ∑ i ∈ refPrimeIndices ℓ, V i - ∑ i ∈ goodRef, V i =
        ∑ i ∈ refPrimeIndices ℓ \ goodRef, V i := by
      have h := Finset.sum_sdiff hsub_gr (f := V)
      linarith
    rw [hdiff_eq]
    have hV_nn : ∀ i ∈ refPrimeIndices ℓ \ goodRef, 0 ≤ V i := fun i _ => by dsimp [V]; positivity
    rw [abs_of_nonneg (Finset.sum_nonneg hV_nn)]
    have hV_le : ∀ i ∈ refPrimeIndices ℓ \ goodRef, V i ≤ (ℓ : ℝ) / 64 := by
      intro i hi
      simp only [Finset.mem_sdiff, refPrimeIndices, Finset.mem_filter] at hi
      obtain ⟨hτ0, _, _⟩ := tauCoord_bounds hi.1.2.1 hi.1.2.2
      dsimp [V]
      have hmax_le1 : max 0 (α - tauCoord ℓ (nthPrime i)) ≤ 1 := max_le (by norm_num) (by linarith)
      calc ((ℓ : ℝ) / 64) * max 0 (α - tauCoord ℓ (nthPrime i)) ≤ ((ℓ : ℝ) / 64) * 1 :=
            mul_le_mul_of_nonneg_left hmax_le1 (by positivity)
        _ = (ℓ : ℝ) / 64 := mul_one _
    have hsdiff_sub : refPrimeIndices ℓ \ goodRef ⊆ (refPrimeIndices ℓ \ bitCellCohort ℓ α) ∪ bad := by
      intro i hi
      simp only [goodRef, goodSet, bad, Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter, Finset.mem_filter] at hi ⊢
      by_cases hc : i ∈ bitCellCohort ℓ α
      · right
        refine ⟨hc, fun hg => hi.2 ⟨⟨hc, hg⟩, hi.1⟩⟩
      · left
        exact ⟨hi.1, hc⟩
    have hcard_le : ((refPrimeIndices ℓ \ goodRef).card : ℝ) ≤
        (2 * K : ℝ) + C_t * ((bitCellCohort ℓ α).card : ℝ) / (ℓ : ℝ) := by
      have h1 := le_trans (Finset.card_le_card hsdiff_sub) (Finset.card_union_le _ _)
      have hsymm' : (refPrimeIndices ℓ \ bitCellCohort ℓ α).card +
          (bitCellCohort ℓ α \ refPrimeIndices ℓ).card ≤ 2 * K := hsymm
      have h2 : (refPrimeIndices ℓ \ goodRef).card ≤ 2 * K + bad.card := by omega
      have h2r : ((refPrimeIndices ℓ \ goodRef).card : ℝ) ≤ (2 * K : ℝ) + (bad.card : ℝ) := by exact_mod_cast h2
      linarith
    have h2K_ℓ : (2 * K : ℝ) * ((ℓ : ℝ) / 64) ≤ ((bitCellCohort ℓ α).card : ℝ) := by
      have h1 : (ℓ : ℝ) / 64 ≤ 4 * (ℓ : ℝ) ^ 2 := by nlinarith
      exact le_trans (mul_le_mul_of_nonneg_left h1 (by positivity)) h2K_ℓ2
    calc ∑ i ∈ refPrimeIndices ℓ \ goodRef, V i
        ≤ ∑ _i ∈ refPrimeIndices ℓ \ goodRef, ((ℓ : ℝ) / 64) := Finset.sum_le_sum hV_le
      _ = ((refPrimeIndices ℓ \ goodRef).card : ℝ) * ((ℓ : ℝ) / 64) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((2 * K : ℝ) + C_t * ((bitCellCohort ℓ α).card : ℝ) / (ℓ : ℝ)) * ((ℓ : ℝ) / 64) :=
          mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ = (2 * K : ℝ) * ((ℓ : ℝ) / 64) + (C_t / 64) * ((bitCellCohort ℓ α).card : ℝ) := by
          field_simp [ne_of_gt hℓpos]
      _ ≤ ((bitCellCohort ℓ α).card : ℝ) + C_t * ((bitCellCohort ℓ α).card : ℝ) := by
          have : (C_t / 64) * ((bitCellCohort ℓ α).card : ℝ) ≤ C_t * ((bitCellCohort ℓ α).card : ℝ) :=
            mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hcoh_pos_r)
          linarith
      _ = (C_t + 1) * ((bitCellCohort ℓ α).card : ℝ) := by ring
  -- Step C: Combine numerator difference and denominator swap
  have hU_nn : ∀ i, 0 ≤ U i := fun i => Nat.cast_nonneg _
  have hsum_U_V : |∑ i ∈ bitCellCohort ℓ α, U i - ∑ i ∈ refPrimeIndices ℓ, V i| ≤
      (2 * C_t + 22) * ((bitCellCohort ℓ α).card : ℝ) := by
    have hdecomp : ∑ i ∈ bitCellCohort ℓ α, U i - ∑ i ∈ refPrimeIndices ℓ, V i =
        (∑ i ∈ bad, U i) + (∑ i ∈ goodDiff, U i) +
        (∑ i ∈ goodRef, U i - ∑ i ∈ goodRef, V i) -
        (∑ i ∈ refPrimeIndices ℓ, V i - ∑ i ∈ goodRef, V i) := by linarith [hsum_split]
    rw [hdecomp]
    have hbad_abs : |∑ i ∈ bad, U i| ≤ C_t * ((bitCellCohort ℓ α).card : ℝ) := by
      rw [abs_of_nonneg (Finset.sum_nonneg fun i _ => hU_nn i)]; exact hbad_sum
    have hgd_abs : |∑ i ∈ goodDiff, U i| ≤ ((bitCellCohort ℓ α).card : ℝ) := by
      rw [abs_of_nonneg (Finset.sum_nonneg fun i _ => hU_nn i)]; exact hgoodDiff_bound
    have t1 := abs_sub ((∑ i ∈ bad, U i) + (∑ i ∈ goodDiff, U i) + (∑ i ∈ goodRef, U i - ∑ i ∈ goodRef, V i))
      (∑ i ∈ refPrimeIndices ℓ, V i - ∑ i ∈ goodRef, V i)
    have t2 := abs_add_le ((∑ i ∈ bad, U i) + (∑ i ∈ goodDiff, U i)) (∑ i ∈ goodRef, U i - ∑ i ∈ goodRef, V i)
    have t3 := abs_add_le (∑ i ∈ bad, U i) (∑ i ∈ goodDiff, U i)
    linarith
  -- Denominator swap: |(∑_{ref} V) / |cohort| - (∑_{ref} V) / |ref|| ≤ 1
  have hden_swap : |(∑ i ∈ refPrimeIndices ℓ, V i) / ((bitCellCohort ℓ α).card : ℝ) -
      (∑ i ∈ refPrimeIndices ℓ, V i) / ((refPrimeIndices ℓ).card : ℝ)| ≤ 1 := by
    have hV_sum_le : |∑ i ∈ refPrimeIndices ℓ, V i| ≤ ((refPrimeIndices ℓ).card : ℝ) * ((ℓ : ℝ) / 64) := by
      have hnn : 0 ≤ ∑ i ∈ refPrimeIndices ℓ, V i := Finset.sum_nonneg fun i _ => by dsimp [V]; positivity
      rw [abs_of_nonneg hnn]
      calc ∑ i ∈ refPrimeIndices ℓ, V i ≤ ∑ _i ∈ refPrimeIndices ℓ, ((ℓ : ℝ) / 64) := by
            apply Finset.sum_le_sum; intro i hi
            simp only [refPrimeIndices, Finset.mem_filter] at hi
            obtain ⟨hτ0, _, _⟩ := tauCoord_bounds hi.2.1 hi.2.2
            dsimp [V]
            have h1 : max 0 (α - tauCoord ℓ (nthPrime i)) ≤ 1 := max_le (by norm_num) (by linarith)
            calc ((ℓ : ℝ) / 64) * max 0 (α - tauCoord ℓ (nthPrime i)) ≤ ((ℓ : ℝ) / 64) * 1 :=
                  mul_le_mul_of_nonneg_left h1 (by positivity)
              _ = (ℓ : ℝ) / 64 := mul_one _
        _ = ((refPrimeIndices ℓ).card : ℝ) * ((ℓ : ℝ) / 64) := by rw [Finset.sum_const, nsmul_eq_mul]
    have hcard_diff : |((refPrimeIndices ℓ).card : ℝ) - ((bitCellCohort ℓ α).card : ℝ)| ≤ (2 * K : ℝ) := by
      have h1 : refPrimeIndices ℓ ⊆ bitCellCohort ℓ α ∪ (refPrimeIndices ℓ \ bitCellCohort ℓ α) := by
        intro i hi; by_cases hc : i ∈ bitCellCohort ℓ α
        · exact Finset.mem_union_left _ hc
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hi, hc⟩)
      have h2 : bitCellCohort ℓ α ⊆ refPrimeIndices ℓ ∪ (bitCellCohort ℓ α \ refPrimeIndices ℓ) := by
        intro i hi; by_cases hr : i ∈ refPrimeIndices ℓ
        · exact Finset.mem_union_left _ hr
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hi, hr⟩)
      have hc1 := le_trans (Finset.card_le_card h1) (Finset.card_union_le _ _)
      have hc2 := le_trans (Finset.card_le_card h2) (Finset.card_union_le _ _)
      have hsymm' : (refPrimeIndices ℓ \ bitCellCohort ℓ α).card +
          (bitCellCohort ℓ α \ refPrimeIndices ℓ).card ≤ 2 * K := hsymm
      rw [abs_le]
      have h1r : ((refPrimeIndices ℓ).card : ℝ) ≤ ((bitCellCohort ℓ α).card : ℝ) + (2 * K : ℝ) := by
        exact_mod_cast (by omega : (refPrimeIndices ℓ).card ≤ (bitCellCohort ℓ α).card + 2 * K)
      have h2r : ((bitCellCohort ℓ α).card : ℝ) ≤ ((refPrimeIndices ℓ).card : ℝ) + (2 * K : ℝ) := by
        exact_mod_cast (by omega : (bitCellCohort ℓ α).card ≤ (refPrimeIndices ℓ).card + 2 * K)
      constructor <;> linarith
    have hid : (∑ i ∈ refPrimeIndices ℓ, V i) / ((bitCellCohort ℓ α).card : ℝ) -
        (∑ i ∈ refPrimeIndices ℓ, V i) / ((refPrimeIndices ℓ).card : ℝ) =
        ((∑ i ∈ refPrimeIndices ℓ, V i) / ((refPrimeIndices ℓ).card : ℝ)) *
          ((((refPrimeIndices ℓ).card : ℝ) - ((bitCellCohort ℓ α).card : ℝ)) /
            ((bitCellCohort ℓ α).card : ℝ)) := by
      field_simp [ne_of_gt hcoh_pos_r, ne_of_gt href_pos_r]
    rw [hid, abs_mul, abs_div, abs_div, abs_of_pos href_pos_r, abs_of_pos hcoh_pos_r]
    have hq1 : |∑ i ∈ refPrimeIndices ℓ, V i| / ((refPrimeIndices ℓ).card : ℝ) ≤ (ℓ : ℝ) / 64 := by
      rw [div_le_iff₀ href_pos_r]; linarith
    have hq2 : |((refPrimeIndices ℓ).card : ℝ) - ((bitCellCohort ℓ α).card : ℝ)| /
        ((bitCellCohort ℓ α).card : ℝ) ≤ (2 * K : ℝ) / ((bitCellCohort ℓ α).card : ℝ) :=
      div_le_div_of_nonneg_right hcard_diff (le_of_lt hcoh_pos_r)
    calc (|∑ i ∈ refPrimeIndices ℓ, V i| / ((refPrimeIndices ℓ).card : ℝ)) *
          (|((refPrimeIndices ℓ).card : ℝ) - ((bitCellCohort ℓ α).card : ℝ)| / ((bitCellCohort ℓ α).card : ℝ))
        ≤ ((ℓ : ℝ) / 64) * ((2 * K : ℝ) / ((bitCellCohort ℓ α).card : ℝ)) :=
          mul_le_mul hq1 hq2 (by positivity) (by positivity)
      _ = ((2 * K : ℝ) * ((ℓ : ℝ) / 64)) / ((bitCellCohort ℓ α).card : ℝ) := by ring
      _ ≤ ((bitCellCohort ℓ α).card : ℝ) / ((bitCellCohort ℓ α).card : ℝ) := by
          apply div_le_div_of_nonneg_right _ (le_of_lt hcoh_pos_r)
          have h1 : (ℓ : ℝ) / 64 ≤ 4 * (ℓ : ℝ) ^ 2 := by nlinarith
          exact le_trans (mul_le_mul_of_nonneg_left h1 (by positivity)) h2K_ℓ2
      _ = 1 := div_self (ne_of_gt hcoh_pos_r)
  have hmean_sub_ref : |meanU - (∑ i ∈ refPrimeIndices ℓ, V i) / ((bitCellCohort ℓ α).card : ℝ)| ≤
      2 * C_t + 22 := by
    change |(∑ i ∈ bitCellCohort ℓ α, U i) / ((bitCellCohort ℓ α).card : ℝ) -
      (∑ i ∈ refPrimeIndices ℓ, V i) / ((bitCellCohort ℓ α).card : ℝ)| ≤ 2 * C_t + 22
    rw [← sub_div, abs_div, abs_of_pos hcoh_pos_r, div_le_iff₀ hcoh_pos_r]
    exact hsum_U_V
  have href_main : |(∑ i ∈ refPrimeIndices ℓ, V i) / ((refPrimeIndices ℓ).card : ℝ) - mainTerm| ≤ C_ref :=
    href_approx α hα0 hα1
  have t1 := abs_sub_le meanU ((∑ i ∈ refPrimeIndices ℓ, V i) / ((bitCellCohort ℓ α).card : ℝ)) mainTerm
  have t2 := abs_sub_le ((∑ i ∈ refPrimeIndices ℓ, V i) / ((bitCellCohort ℓ α).card : ℝ))
    ((∑ i ∈ refPrimeIndices ℓ, V i) / ((refPrimeIndices ℓ).card : ℝ)) mainTerm
  dsimp [C]
  linarith only [t1, t2, hmean_sub_ref, hden_swap, href_main]

end FermatRank
