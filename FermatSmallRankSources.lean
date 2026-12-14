module
public import FermatPrimeGapCharging
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
@[expose] public section

/-!
# Prime-count and gap-sum inputs for small-rank moments

The prime-count estimate controls every individual successor span. The gap
estimates sum lengths of distinct elementary gaps on actual dyadic starts.
-/

namespace FermatRank

open Filter Asymptotics Finset

/-- The dyadic sum of elementary prime gaps above `X ^ threshold` has exponent `power`. -/
def DyadicPrimeGapLengthBound (threshold power : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
    primeGapLengthSum (primeStartIndices X) (X ^ threshold) ≤ C * X ^ (power + δ)

/-- The lower-bound part of the pointwise prime-number theorem for lengths
`u ^ θ` with `17/30 < θ < 1`. The prime count uses both floor endpoints. -/
def PointwisePrimeSupplyAboveSeventeenThirtieths : Prop :=
  ∀ θ : ℝ, 17 / 30 < θ → θ < 1 → ∀ᶠ u : ℝ in atTop,
    u ^ θ / (2 * Real.log u) ≤
      ((Nat.primeCounting ⌊u + u ^ θ⌋₊ - Nat.primeCounting ⌊u⌋₊ : ℕ) : ℝ)

private theorem primeGapLengthSum_anti (starts : Finset ℕ) {a b : ℝ} (hab : a ≤ b) :
    primeGapLengthSum starts b ≤ primeGapLengthSum starts a :=
  sum_le_sum_of_subset_of_nonneg (fun _j hj =>
    mem_filter.mpr ⟨(mem_filter.mp hj).1, hab.trans (mem_filter.mp hj).2⟩)
    (fun j _ _ => primeGap_nonneg j)

/-- The two dyadic gap sums cover the gaps starting in `(X, 4X]`.
The common threshold dominates both separate dyadic thresholds. -/
theorem eventually_two_block_primeGapLengthSum_le {threshold power δ : ℝ}
    (hthreshold : threshold ≤ 1)
    (hgap : DyadicPrimeGapLengthBound threshold power) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
      primeGapLengthSum (primeStartIndices X ∪ primeStartIndices (2 * X))
        (2 * X ^ threshold) ≤ C * X ^ (power + δ) := by
  obtain ⟨C, hC, hbound⟩ := hgap δ hδ
  refine ⟨C * (1 + (2 : ℝ) ^ (power + δ)), by positivity, ?_⟩
  have hscale : Tendsto (fun X : ℝ => 2 * X) atTop atTop :=
    tendsto_id.const_mul_atTop (show (0 : ℝ) < 2 by norm_num)
  have hbound2 : ∀ᶠ X : ℝ in atTop,
      primeGapLengthSum (primeStartIndices (2 * X)) ((2 * X) ^ threshold) ≤
        C * (2 * X) ^ (power + δ) := hscale.eventually hbound
  filter_upwards [eventually_ge_atTop (1 : ℝ), hbound, hbound2] with X hX hXbound h2Xbound
  have hx : 0 ≤ X := by linarith
  have hfirst : X ^ threshold ≤ 2 * X ^ threshold := by
    nlinarith only [Real.rpow_nonneg hx threshold]
  have hsecond : (2 * X) ^ threshold ≤ 2 * X ^ threshold := by
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hx]
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hx threshold)
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) hthreshold).trans_eq (Real.rpow_one 2)
  have hdisjoint : Disjoint (primeStartIndices X) (primeStartIndices (2 * X)) := by
    rw [Finset.disjoint_left]
    intro i hi hj
    exact ((mem_primeStartIndices_iff (by positivity) i).1 hj).1.not_ge
      ((mem_primeStartIndices_iff hx i).1 hi).2
  have hsum : primeGapLengthSum (primeStartIndices X ∪ primeStartIndices (2 * X))
      (2 * X ^ threshold) = primeGapLengthSum (primeStartIndices X) (2 * X ^ threshold) +
        primeGapLengthSum (primeStartIndices (2 * X)) (2 * X ^ threshold) := by
    unfold primeGapLengthSum
    rw [filter_union, sum_union (hdisjoint.mono (filter_subset _ _) (filter_subset _ _))]
  change primeGapLengthSum (primeStartIndices (2 * X)) ((2 * X) ^ threshold) ≤
    C * (2 * X) ^ (power + δ) at h2Xbound
  rw [hsum]
  calc
    _ ≤ C * X ^ (power + δ) + C * (2 * X) ^ (power + δ) :=
      add_le_add ((primeGapLengthSum_anti _ hfirst).trans hXbound)
        ((primeGapLengthSum_anti _ hsecond).trans h2Xbound)
    _ = _ := by rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hx]; ring

private theorem primeCounting_nthPrime (i : ℕ) : Nat.primeCounting (nthPrime i) = i + 1 := by
  unfold Nat.primeCounting Nat.primeCounting' nthPrime
  exact Nat.count_nth_succ_of_infinite Nat.infinite_setOfPred_prime i

private theorem nthPrime_le_of_lt_primeCounting {u : ℝ} (hu : 0 ≤ u) {i : ℕ}
    (hi : i < Nat.primeCounting ⌊u⌋₊) : (nthPrime i : ℝ) ≤ u := by
  by_contra! hlt
  apply hi.not_ge
  unfold Nat.primeCounting Nat.primeCounting'
  rw [Nat.count_le_iff_le_nth Nat.infinite_setOfPred_prime]
  exact Nat.lt_iff_add_one_le.mp ((Nat.floor_lt hu).mpr hlt)

/-- Pointwise prime supply bounds the span of every start, for all rank rules
bounded by `X ^ (1/20)`, and ensures that all the spans end by `4X`. -/
theorem eventually_smallRank_span_le (hsupply : PointwisePrimeSupplyAboveSeventeenThirtieths)
    {θ : ℝ} (hθ : 17 / 30 < θ) (hθ' : θ < 1) : ∀ᶠ X : ℝ in atTop,
    ∀ (K : ℕ) (rank : ℕ → ℕ), (K : ℝ) ≤ X ^ (1 / 20 : ℝ) →
      (∀ i ∈ primeStartIndices X, rank i ≤ K) → ∀ i ∈ primeStartIndices X,
        primeSpan i (rank i) ≤ 2 * X ^ θ ∧ (nthPrime (i + rank i) : ℝ) ≤ 4 * X := by
  have hlog : ∀ᶠ u : ℝ in atTop, Real.log u ≤ (1 / 2) * u ^ (θ - 1 / 20) := by
    have h := (isLittleO_iff.mp (isLittleO_log_rpow_atTop
      (show 0 < θ - 1 / 20 by linarith))) (show (0 : ℝ) < 1 / 2 by norm_num)
    filter_upwards [h, eventually_ge_atTop (1 : ℝ)] with u hu hu1
    rw [Real.norm_of_nonneg (Real.log_nonneg hu1), Real.norm_of_nonneg (by positivity)] at hu
    exact hu
  obtain ⟨L, hL⟩ := eventually_atTop.1 ((hsupply θ hθ hθ').and hlog)
  filter_upwards [eventually_ge_atTop (max L (2 : ℝ))] with X hX K rank hK hrank i hi
  have hX2 : 2 ≤ X := (le_max_right _ _).trans hX
  have hx : 0 < X := by linarith
  let p : ℝ := nthPrime i
  have hp : X < p ∧ p ≤ 2 * X := (mem_primeStartIndices_iff hx.le i).1 hi
  have hp1 : 1 < p := by linarith [hp.1]
  have hppos : 0 < p := by linarith
  obtain ⟨hcount, hlogp⟩ := hL p ((le_max_left _ _).trans (hX.trans hp.1.le))
  have hrankR : (rank i : ℝ) ≤ p ^ (1 / 20 : ℝ) :=
    ((show (rank i : ℝ) ≤ K by exact_mod_cast hrank i hi).trans hK).trans
      (Real.rpow_le_rpow hx.le hp.1.le (by norm_num))
  have hli : p ^ (1 / 20 : ℝ) ≤ p ^ θ / (2 * Real.log p) := by
    apply (le_div_iff₀ (mul_pos (by norm_num) (Real.log_pos hp1))).2
    calc
      _ ≤ p ^ (1 / 20 : ℝ) * p ^ (θ - 1 / 20) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith
      _ = _ := by rw [← Real.rpow_add hppos]; congr 1; ring
  have hrankCount : rank i ≤ Nat.primeCounting ⌊p + p ^ θ⌋₊ - Nat.primeCounting ⌊p⌋₊ := by
    exact_mod_cast hrankR.trans (hli.trans hcount)
  have hfloor : ⌊p⌋₊ = nthPrime i := by simp [p]
  rw [hfloor, primeCounting_nthPrime] at hrankCount
  have hcountmono : i + 1 ≤ Nat.primeCounting ⌊p + p ^ θ⌋₊ := by
    rw [← primeCounting_nthPrime, ← hfloor]
    exact Nat.monotone_primeCounting (Nat.floor_mono (le_add_of_nonneg_right (Real.rpow_nonneg hppos.le θ)))
  have hq : (nthPrime (i + rank i) : ℝ) ≤ p + p ^ θ :=
    nthPrime_le_of_lt_primeCounting (by positivity) (by omega)
  have hpow : p ^ θ ≤ 2 * X ^ θ := calc
    _ ≤ (2 * X) ^ θ := Real.rpow_le_rpow hppos.le hp.2 (by linarith)
    _ = (2 : ℝ) ^ θ * X ^ θ := Real.mul_rpow (by norm_num) hx.le
    _ ≤ _ := mul_le_mul_of_nonneg_right
      ((Real.rpow_le_rpow_of_exponent_le (by norm_num) hθ'.le).trans_eq (Real.rpow_one 2))
      (by positivity)
  have hpowX : X ^ θ ≤ X :=
    (Real.rpow_le_rpow_of_exponent_le (by linarith) hθ'.le).trans_eq (Real.rpow_one X)
  constructor
  · change (nthPrime (i + rank i) : ℝ) - p ≤ 2 * X ^ θ
    linarith
  · linarith [hp.2]

end FermatRank
