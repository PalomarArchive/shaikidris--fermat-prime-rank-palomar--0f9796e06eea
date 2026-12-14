module
public import FermatPairCutoffScale
public import FermatPairEndpointLoss
public import FermatPairNormalization
@[expose] public section

/-!
# The unordered-pair asymptotic (1.12)

The remaining prime input concerns counts in forward windows of length
`a √p log p`. The bit-length cutoff, pair counting, right endpoint loss,
and evaluation of the constant use checked arithmetic and the pinned
global prime number theorem.
-/

namespace FermatRank

open Filter Finset Asymptotics
open scoped Topology Classical

/-- Forward-window length on the square-root logarithmic scale. -/
noncomputable def sqrtLogPairWindow (a : ℝ) (p : ℕ) : ℝ := a * (Real.sqrt (p : ℝ) * Real.log p)

/-- A local prime-count input, requiring only averaged absolute errors
for the two fixed widths approaching the cutoff from either side. -/
def SqrtLogPrimeCountInput : Prop :=
  ∀ a : ℝ, 0 < a → |a - cStar| < cStar →
    Tendsto (fun X => (∑ p ∈ dyadicPrimeValues X,
      |(primeSuccessorCount p (sqrtLogPairWindow a p) : ℝ) - a * Real.sqrt p|) / pairCountScale X)
      atTop (𝓝 0)

private theorem eventually_pairCountScale_pos :
    ∀ᶠ X : ℝ in atTop, 0 < pairCountScale X := by
  filter_upwards [eventually_primeStartIndices_card_lower, eventually_ge_atTop (2 : ℝ)] with X hN hX
  have hx : 0 < X := by linarith
  have hl : 0 < Real.log X := Real.log_pos (by linarith)
  rw [pairCountScale, card_dyadicPrimeValues_eq X hx.le]
  exact mul_pos ((div_pos hx (by positivity)).trans_le hN) (Real.sqrt_pos.2 hx)

/-- The forward windows are nonnegative and uniformly bounded on the prime block. -/
theorem eventually_sqrtLogPairWindow_bound {a : ℝ} (ha : 0 < a) :
    ∀ᶠ X : ℝ in atTop, 1 ≤ 4 * a * Real.sqrt X * Real.log X ∧
      4 * a * Real.sqrt X * Real.log X ≤ X ∧
      ∀ p ∈ dyadicPrimeValues X,
        0 ≤ sqrtLogPairWindow a p ∧ sqrtLogPairWindow a p ≤ 4 * a * Real.sqrt X * Real.log X := by
  have hsmall := (isLittleO_iff.mp (isLittleO_log_rpow_rpow_atTop 1
    (show (0 : ℝ) < 1/2 by norm_num))) (show 0 < 1/(4*a) by positivity)
  filter_upwards [hsmall, eventually_ge_atTop (2 : ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ)),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1/(4*a)))] with X ht hX hlog hsize
  have hx : 0 < X := by linarith
  have hs : 1 ≤ Real.sqrt X := by simpa using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ X by linarith)
  have mulLog : 1 ≤ 4 * a * Real.log X := by
    have h := (div_le_iff₀ (show 0 < 4*a by positivity)).1 hsize
    linarith
  have hlog0 : 0 ≤ Real.log X := by linarith
  have ht' : Real.log X ≤ (1/(4*a)) * Real.sqrt X := by
    simpa only [Real.rpow_one, ← Real.sqrt_eq_rpow, Real.norm_of_nonneg hlog0,
      Real.norm_of_nonneg (Real.sqrt_nonneg X)] using ht
  have hmul : 4 * a * Real.log X ≤ Real.sqrt X := by
    have heq : 4 * a * (1 / (4 * a) * Real.sqrt X) = Real.sqrt X := by
      field_simp
    exact (mul_le_mul_of_nonneg_left ht' (by positivity)).trans_eq heq
  refine ⟨?_, ?_, ?_⟩
  · calc
      1 = 1 * (1 : ℝ) := by ring
      _ ≤ (4 * a * Real.log X) * Real.sqrt X := mul_le_mul mulLog hs zero_le_one (by positivity)
      _ = _ := by ring
  · have h := mul_le_mul_of_nonneg_right hmul (Real.sqrt_nonneg X)
    rw [← pow_two, Real.sq_sqrt hx.le] at h
    simpa only [mul_right_comm] using h
  · intro p hp
    obtain ⟨_, hp1, hp2⟩ := (mem_dyadicPrimeValues_iff hx.le p).1 hp
    have hp0 := hx.trans hp1
    have hpl : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by linarith)
    have hs2 : Real.sqrt (p : ℝ) ≤ 2 * Real.sqrt X := by
      calc
        _ ≤ Real.sqrt (2 * X) := Real.sqrt_le_sqrt hp2
        _ = Real.sqrt 2 * Real.sqrt X := Real.sqrt_mul (by norm_num) X
        _ ≤ _ := mul_le_mul_of_nonneg_right (by
          have := Real.sqrt_le_sqrt (show (2 : ℝ) ≤ 2 ^ 2 by norm_num)
          simpa only [Real.sqrt_sq (show (0 : ℝ) ≤ 2 by norm_num)] using this) (Real.sqrt_nonneg X)
    have hl2 : Real.log (p : ℝ) ≤ 2 * Real.log X := by
      have hb := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hX
      have hc := Real.log_le_log hp0 hp2
      rw [Real.log_mul (by norm_num) hx.ne'] at hc
      linarith
    unfold sqrtLogPairWindow
    exact ⟨by positivity, (mul_le_mul_of_nonneg_left (mul_le_mul hs2 hl2 hpl (by positivity)) ha.le).trans_eq (by ring)⟩

private theorem tendsto_dyadicPairEndpointLoss {a : ℝ} (ha : 0 < a) :
    Tendsto (fun X =>
      ((∑ p ∈ dyadicPrimeValues X, (primeSuccessorCount p (sqrtLogPairWindow a p) : ℝ)) -
        ∑ p ∈ dyadicPrimeValues X, ((dyadicPartnersInSpan X p (sqrtLogPairWindow a p)).card : ℝ)) /
        pairCountScale X) atTop (𝓝 0) := by
  have hdom : Tendsto (fun X : ℝ => (384 * a ^ 2) * (Real.log X ^ 3 / Real.sqrt X)) atTop (𝓝 0) := by
    have h := (isLittleO_log_rpow_rpow_atTop ((3 : ℕ) : ℝ)
      (show (0 : ℝ) < 1/2 by norm_num)).tendsto_div_nhds_zero.const_mul (384*a^2)
    simpa only [Real.rpow_natCast, ← Real.sqrt_eq_rpow, mul_zero] using h
  refine squeeze_zero' ?_ ?_ hdom
  · filter_upwards [eventually_ge_atTop (2 : ℝ), eventually_sqrtLogPairWindow_bound ha,
      eventually_pairCountScale_pos] with X hX hw hs
    have hx : 0 ≤ X := by linarith
    exact div_nonneg (sub_nonneg.mpr (sum_le_sum fun p hp =>
      Nat.cast_le.mpr (card_dyadicPartnersInSpan_le hx (hw.2.2 p hp).1 hp))) hs.le
  · filter_upwards [eventually_ge_atTop (2 : ℝ), eventually_sqrtLogPairWindow_bound ha,
      eventually_primeStartIndices_card_lower, eventually_pairCountScale_pos] with X hX hw hN hs
    have hx : 0 < X := by linarith
    have hL : 0 < Real.log X := Real.log_pos (by linarith)
    have hsX := Real.sqrt_pos.2 hx
    let H := 4 * a * Real.sqrt X * Real.log X
    have hH : 1 ≤ H := hw.1
    have hceil : (⌈H⌉₊ : ℝ) ≤ 2 * H := by linarith [Nat.ceil_lt_add_one (show 0 ≤ H by linarith)]
    have hce : (⌈H⌉₊ : ℝ) + 1 ≤ 3 * H := by linarith
    have hf := sum_dyadic_partner_endpoint_loss hx.le (show 0 ≤ H by linarith) hw.2.1
      (sqrtLogPairWindow a) hw.2.2
    have hscale : (X / (4 * Real.log X)) * Real.sqrt X ≤ pairCountScale X := by
      rw [pairCountScale, card_dyadicPrimeValues_eq X hx.le]
      exact mul_le_mul_of_nonneg_right hN hsX.le
    have hlo : 0 < (X / (4 * Real.log X)) * Real.sqrt X := by positivity
    have hbound : ((⌈H⌉₊ : ℝ) + 1) * ⌈H⌉₊ ≤ 6 * H ^ 2 := calc
      _ ≤ (3 * H) * (2 * H) := mul_le_mul hce hceil (Nat.cast_nonneg _) (by positivity)
      _ = _ := by ring
    refine (div_le_div_of_nonneg_right (hf.trans hbound) hs.le).trans ?_
    calc
      6 * H ^ 2 / pairCountScale X ≤ 6 * H ^ 2 / ((X / (4 * Real.log X)) * Real.sqrt X) :=
        div_le_div_of_nonneg_left (by positivity) hlo hscale
      _ = _ := by
        dsimp [H]
        rw [mul_pow, mul_pow, Real.sq_sqrt hx.le]
        field_simp
        norm_num

private theorem tendsto_dyadicPartnerCount {a : ℝ} (ha : 0 < a) (har : |a - cStar| < cStar)
    (source : SqrtLogPrimeCountInput) :
    Tendsto (fun X => (∑ p ∈ dyadicPrimeValues X,
      ((dyadicPartnersInSpan X p (sqrtLogPairWindow a p)).card : ℝ)) / pairCountScale X)
      atTop (𝓝 (a * dyadicSquareRootMean)) := by
  let uncut (X : ℝ) := (∑ p ∈ dyadicPrimeValues X,
    (primeSuccessorCount p (sqrtLogPairWindow a p) : ℝ)) / pairCountScale X
  let reference (X : ℝ) := a * ((∑ p ∈ dyadicPrimeValues X, Real.sqrt (p : ℝ)) / pairCountScale X)
  have href : Tendsto reference atTop (𝓝 (a * dyadicSquareRootMean)) :=
    tendsto_dyadicPrimeSquareRootMean.const_mul a
  have herror : Tendsto (fun X => |uncut X - reference X|) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ (source a ha har)
    filter_upwards [eventually_pairCountScale_pos] with X hX
    dsimp only [uncut, reference]
    rw [← mul_div_assoc, mul_sum, ← sub_div, ← sum_sub_distrib, abs_div, abs_of_pos hX]
    exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) hX.le
  have herr := tendsto_iff_dist_tendsto_zero.2 (show Tendsto (fun X => dist (uncut X - reference X) 0)
      atTop (𝓝 0) by simpa only [Real.dist_eq, sub_zero] using herror)
  have huncut : Tendsto uncut atTop (𝓝 (a * dyadicSquareRootMean)) := by
    simpa only [sub_add_cancel, zero_add] using herr.add href
  have hclip := tendsto_dyadicPairEndpointLoss ha
  simpa only [uncut, sub_div, sub_sub_cancel, sub_zero] using huncut.sub hclip

private theorem eventually_hit_count_bracket (η : ℝ) (hη : 0 < η) :
    ∀ᶠ X : ℝ in atTop,
      (∑ p ∈ dyadicPrimeValues X, ((dyadicPartnersInSpan X p (sqrtLogPairWindow (cStar - η) p)).card : ℝ))
        ≤ (hitUnorderedDyadicPrimePairs X).card ∧
      ((hitUnorderedDyadicPrimePairs X).card : ℝ) ≤
        ∑ p ∈ dyadicPrimeValues X, ((dyadicPartnersInSpan X p (sqrtLogPairWindow (cStar + η) p)).card : ℝ) := by
  filter_upwards [eventually_fermatPairPrefixHit_bracket η hη] with X hX
  rw [card_hitUnorderedDyadicPrimePairs_eq_sum, Nat.cast_sum]
  constructor
  · apply sum_le_sum
    intro p hp
    apply Nat.cast_le.mpr
    apply card_le_card
    intro q hq
    obtain ⟨hqm, hlt, hw⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨hqm, hlt, (hX p q hp hqm hlt).1 hw⟩
  · apply sum_le_sum
    intro p hp
    apply Nat.cast_le.mpr
    apply card_le_card
    intro q hq
    obtain ⟨hqm, hlt, hh⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨hqm, hlt, (hX p q hp hqm hlt).2 hh⟩

/-- The actual unordered hit count, on the natural forward-partner
scale, has the constant obtained from the dyadic square-root mean. -/
theorem tendsto_unorderedDyadicPrimeHitCount (source : SqrtLogPrimeCountInput) :
    Tendsto (fun X => ((hitUnorderedDyadicPrimePairs X).card : ℝ) / pairCountScale X)
      atTop (𝓝 (cStar * dyadicSquareRootMean)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let A := dyadicSquareRootMean
  have hA := dyadicSquareRootMean_pos
  have hc : 0 < cStar := by unfold cStar; positivity
  let η := min (cStar / 2) (ε / (2*A))
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  have hηc : η < cStar := (min_le_left _ _).trans_lt (by linarith)
  have hηA : η * A ≤ ε/2 := by
    have ht : η ≤ ε / (2*A) := min_le_right _ _
    nlinarith only [(le_div_iff₀ (show 0 < 2*A by positivity)).1 ht]
  have hlo := tendsto_dyadicPartnerCount (sub_pos.mpr hηc)
    (by rw [sub_sub_cancel_left, abs_neg, abs_of_pos hη]; exact hηc) source
  have hhi := tendsto_dyadicPartnerCount (add_pos hc hη)
    (by rw [add_sub_cancel_left, abs_of_pos hη]; exact hηc) source
  have hleft : cStar * A - ε < (cStar - η) * A := by nlinarith only [hηA, hε]
  have hright : (cStar + η) * A < cStar * A + ε := by nlinarith only [hηA, hε]
  filter_upwards [hlo.eventually (lt_mem_nhds hleft), hhi.eventually (gt_mem_nhds hright),
    eventually_hit_count_bracket η hη, eventually_pairCountScale_pos] with X hl hh hbr hX
  have hl' := hl.trans_le (div_le_div_of_nonneg_right hbr.1 hX.le)
  have hh' := (div_le_div_of_nonneg_right hbr.2 hX.le).trans_lt hh
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- Theorem 2, equation (1.12). The ratio of actual unordered hit pairs to
all actual unordered dyadic prime pairs is asymptotic to
`(4 cStar / 3) (2^(3/2)-1) log X / √X`, under the forward prime-count input. -/
theorem unorderedDyadicPrimePairAsymptotic (source : SqrtLogPrimeCountInput) :
    Tendsto (fun X =>
      (((hitUnorderedDyadicPrimePairs X).card : ℝ) / (unorderedDyadicPrimePairs X).card) /
        (Real.log X / Real.sqrt X))
      atTop (𝓝 ((4 * cStar / 3) * ((2 : ℝ) ^ (3 / 2 : ℝ) - 1))) := by
  have h := tendsto_unorderedPairFraction_of_count (fun X => (hitUnorderedDyadicPrimePairs X).card)
    (tendsto_unorderedDyadicPrimeHitCount source)
  have heq : 2 * (cStar * dyadicSquareRootMean) = (4 * cStar / 3) * ((2 : ℝ) ^ (3 / 2 : ℝ) - 1) := by
    unfold dyadicSquareRootMean
    ring
  rwa [heq] at h

end FermatRank
