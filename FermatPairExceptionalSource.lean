module
public import FermatUnorderedPairAsymptotic
@[expose] public section

/-! # Exceptional prime counts sufficient for equation (1.12) -/

namespace FermatRank

open Filter Finset Asymptotics
open scoped Topology Classical

/-- The consequence of manuscript Lemma 2 needed for unordered-pair
coverage. Its exponent can be weakened to `3/4` on this scale. -/
def SqrtLogPrimeExceptionalInput : Prop :=
  ∀ a : ℝ, 0 < a → |a - cStar| < cStar → ∀ δ : ℝ, 0 < δ →
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
      ((dyadicPrimeValues X).filter (fun p : ℕ => δ * Real.sqrt (p : ℝ) <
        |(primeSuccessorCount p (sqrtLogPairWindow a p) : ℝ) - a * Real.sqrt p|)).card
          ≤ C * X ^ (3/4 : ℝ)

/-- A power-saving exceptional set supplies the averaged forward counts,
even with the trivial bound for each exceptional start. -/
theorem sqrtLogPrimeCountInput_of_exceptional (source : SqrtLogPrimeExceptionalInput) :
    SqrtLogPrimeCountInput := by
  intro a ha har
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨C, hC, hbad⟩ := source a ha har (ε / 4) (by positivity)
  have hsmall : Tendsto (fun X : ℝ => (48 * C * a) * (Real.log X ^ 2 / X ^ (1/4 : ℝ)))
      atTop (𝓝 0) := by
    have h := (isLittleO_log_rpow_rpow_atTop ((2 : ℕ) : ℝ)
      (show (0 : ℝ) < 1/4 by norm_num)).tendsto_div_nhds_zero.const_mul (48*C*a)
    simpa only [Real.rpow_natCast, mul_zero] using h
  filter_upwards [hbad, eventually_sqrtLogPairWindow_bound ha, eventually_primeStartIndices_card_lower,
    hsmall.eventually (gt_mem_nhds (show 0 < ε/2 by positivity)),
    eventually_ge_atTop (2 : ℝ), Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ))] with
    X hb hw hN hdec hX hlog
  have hx : 0 < X := by linarith
  have hL : 0 < Real.log X := by linarith
  have hs := Real.sqrt_pos.2 hx
  let P := dyadicPrimeValues X
  let H := 4 * a * Real.sqrt X * Real.log X
  let err (p : ℕ) := |(primeSuccessorCount p (sqrtLogPairWindow a p) : ℝ) - a * Real.sqrt p|
  let E := P.filter (fun p : ℕ => ε/4 * Real.sqrt (p : ℝ) < err p)
  have hH : 1 ≤ H := hw.1
  have hsqrt (p : ℕ) (hp : p ∈ P) : Real.sqrt (p : ℝ) ≤ 2 * Real.sqrt X := by
    have hr := ((mem_dyadicPrimeValues_iff hx.le p).1 hp).2.2
    apply (Real.sqrt_le_iff).2
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt hx.le]
    linarith
  have hbound (p : ℕ) (hp : p ∈ P) : err p ≤ 3 * H := by
    have hc := primeSuccessorCount_le_ceil p (hw.2.2 p hp).1
    have hceil : (⌈H⌉₊ : ℝ) ≤ 2 * H := by
      linarith [Nat.ceil_lt_add_one (show 0 ≤ H by linarith)]
    have hp1 : (primeSuccessorCount p (sqrtLogPairWindow a p) : ℝ) ≤ 2 * H :=
      (Nat.cast_le.mpr (hc.trans (Nat.ceil_mono (hw.2.2 p hp).2))).trans hceil
    have hp2 : a * Real.sqrt (p : ℝ) ≤ H := by
      have hm := mul_le_mul_of_nonneg_left (hsqrt p hp) ha.le
      have ht : 2 * a * Real.sqrt X ≤ H := by
        calc
          _ ≤ 4 * a * Real.sqrt X * 1 := by nlinarith only [show 0 ≤ a * Real.sqrt X by positivity]
          _ ≤ H := mul_le_mul_of_nonneg_left hlog (by positivity)
      linarith
    dsimp only [err]
    rw [abs_le]
    constructor <;> linarith only [hp1, hp2, Nat.cast_nonneg (α := ℝ)
      (primeSuccessorCount p (sqrtLogPairWindow a p)), show 0 ≤ a * Real.sqrt (p : ℝ) by positivity]
  have hsum : (∑ p ∈ P, err p) ≤ P.card * (ε/2 * Real.sqrt X) + E.card * (3 * H) := by
    calc
      _ ≤ ∑ p ∈ P, (ε/2 * Real.sqrt X + if p ∈ E then 3 * H else 0) := by
        apply sum_le_sum
        intro p hp
        by_cases hpe : p ∈ E
        · rw [ite_eq_left hpe]
          exact (hbound p hp).trans (le_add_of_nonneg_left (by positivity))
        · rw [ite_eq_right hpe, add_zero]
          have he : err p ≤ ε/4 * Real.sqrt (p : ℝ) :=
            le_of_not_gt (fun hh => hpe (mem_filter.mpr ⟨hp, hh⟩))
          exact he.trans ((mul_le_mul_of_nonneg_left (hsqrt p hp) (by positivity)).trans_eq (by ring))
      _ = _ := by
        rw [sum_add_distrib, ← sum_filter, filter_mem_eq_inter,
          inter_eq_right.mpr (filter_subset _ _), sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have hscale : (X / (4 * Real.log X)) * Real.sqrt X ≤ pairCountScale X := by
    rw [pairCountScale, card_dyadicPrimeValues_eq X hx.le]
    exact mul_le_mul_of_nonneg_right hN hs.le
  have hZ : 0 < pairCountScale X := (show 0 < (X / (4 * Real.log X)) * Real.sqrt X by positivity).trans_le hscale
  have hbadPart : (E.card : ℝ) * (3 * H) / pairCountScale X ≤
      (48 * C * a) * (Real.log X ^ 2 / X ^ (1/4 : ℝ)) := by
    have hnum : (E.card : ℝ) * (3 * H) ≤ (C * X ^ (3/4 : ℝ)) * (3 * H) :=
      mul_le_mul_of_nonneg_right hb (by positivity)
    calc
      _ ≤ ((C * X ^ (3/4 : ℝ)) * (3 * H)) / ((X / (4 * Real.log X)) * Real.sqrt X) :=
        (div_le_div_of_nonneg_right hnum hZ.le).trans
          (div_le_div_of_nonneg_left (by positivity) (by positivity) hscale)
      _ = _ := by
        have hp : X ^ (3/4 : ℝ) * X ^ (1/4 : ℝ) = X := by
          rw [← Real.rpow_add hx]
          norm_num
        dsimp [H]
        have hq := Real.rpow_pos_of_pos hx (1/4 : ℝ)
        field_simp [hs.ne', hq.ne', hx.ne', hL.ne']
        linear_combination 48 * hp
  change dist ((∑ p ∈ P, err p) / pairCountScale X) 0 < ε
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  refine lt_of_le_of_lt (div_le_div_of_nonneg_right hsum hZ.le) ?_
  rw [add_div]
  have hone : (P.card : ℝ) * (ε/2 * Real.sqrt X) / pairCountScale X = ε/2 := by
    have hn : 0 < (P.card : ℝ) := by
      have hNP : X / (4 * Real.log X) ≤ (P.card : ℝ) := by
        change X / (4 * Real.log X) ≤ ((dyadicPrimeValues X).card : ℝ)
        rwa [card_dyadicPrimeValues_eq X hx.le]
      exact (div_pos hx (by positivity)).trans_le hNP
    unfold pairCountScale
    change (P.card : ℝ) * (ε/2 * Real.sqrt X) / ((P.card : ℝ) * Real.sqrt X) = _
    field_simp
  rw [hone]
  linarith [hbadPart.trans_lt hdec]

/-- Equation (1.12) with the exceptional-prime input stated at its actual
forward-window lengths. -/
theorem unorderedDyadicPrimePairAsymptotic_of_exceptional (source : SqrtLogPrimeExceptionalInput) :
    Tendsto (fun X =>
      (((hitUnorderedDyadicPrimePairs X).card : ℝ) / (unorderedDyadicPrimePairs X).card) /
        (Real.log X / Real.sqrt X))
      atTop (𝓝 ((4 * cStar / 3) * ((2 : ℝ) ^ (3 / 2 : ℝ) - 1))) :=
  unorderedDyadicPrimePairAsymptotic (sqrtLogPrimeCountInput_of_exceptional source)

end FermatRank
