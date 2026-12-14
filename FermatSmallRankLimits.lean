module
public import FermatSmallRankAsymptotic
@[expose] public section

/-!
# Bounded and growing rank consequences of the two-gap moment bound

The decay is uniform over the rank rules within their respective common caps.
-/

namespace FermatRank

open Filter Finset
open scoped Topology

/-- An actual excess moment is nonnegative. -/
theorem fermatRankExcessMean_nonneg (X r : ℝ) (rank : ℕ → ℕ) :
    0 ≤ fermatRankExcessMean X r rank := by
  unfold fermatRankExcessMean
  positivity

private theorem eventually_fixed_cap (K : ℕ) : ∀ᶠ X : ℝ in atTop, (K : ℝ) ≤ X ^ (1 / 20 : ℝ) :=
  (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 20)).eventually (eventually_ge_atTop (K : ℝ))

/-- Bounded ranks have mean excess `O_{K,ε}(X ^ (-259/300 + ε))`. -/
theorem eventually_boundedRank_mean_excess_le
    (hgapShort : DyadicPrimeGapLengthBound (9 / 20) (63 / 100))
    (hgapLong : DyadicPrimeGapLengthBound (1 / 2) (57 / 100))
    (hsupply : PointwisePrimeSupplyAboveSeventeenThirtieths)
    (K : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, ∀ rank : ℕ → ℕ,
      (∀ i ∈ primeStartIndices X, 1 ≤ rank i ∧ rank i ≤ K) →
        fermatRankExcessMean X 1 rank ≤ C * X ^ (-259 / 300 + ε) := by
  obtain ⟨C, hC, hbound⟩ := fermatRankExcessMean_le_two_gap_rates hgapShort hgapLong hsupply
    1 le_rfl ε hε
  refine ⟨C * ((K : ℝ) ^ (2 : ℕ) + K + 1), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_fixed_cap K, hbound] with X hX hcap h rank hrank
  have hX0 : 0 ≤ X := by linarith
  have hpower : X ^ (-87 / 100 + ε) ≤ X ^ (-259 / 300 + ε) :=
    Real.rpow_le_rpow_of_exponent_le hX (by linarith)
  have hmain := h K rank hcap hrank
  rw [show 2 * (1 : ℝ) = 2 by norm_num, Real.rpow_two,
    show -93 / 100 + ((2 : ℝ) - 1) / 15 = -259 / 300 by norm_num] at hmain
  calc
    _ ≤ _ := hmain
    _ ≤ C * ((K : ℝ) ^ (2 : ℕ) * X ^ (-259 / 300 + ε) + (K : ℝ) * X ^ (-259 / 300 + ε)) :=
      mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_left hpower (show 0 ≤ (K : ℝ) ^ (2 : ℕ) by positivity)) le_rfl) hC.le
    _ ≤ _ := by nlinarith only [show 0 ≤ C * X ^ (-259 / 300 + ε) by positivity]

/-- For `1 ≤ r < 299/40`, a fixed rank cap gives a power-decaying bound
uniformly over the rank rule. -/
theorem eventually_boundedRank_excessMoment_power_decay
    (hgapShort : DyadicPrimeGapLengthBound (9 / 20) (63 / 100))
    (hgapLong : DyadicPrimeGapLengthBound (1 / 2) (57 / 100))
    (hsupply : PointwisePrimeSupplyAboveSeventeenThirtieths)
    (K : ℕ) (r : ℝ) (hr : 1 ≤ r) (hr' : r < 299 / 40) :
    ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ ∀ᶠ X : ℝ in atTop, ∀ rank : ℕ → ℕ,
      (∀ i ∈ primeStartIndices X, 1 ≤ rank i ∧ rank i ≤ K) →
        fermatRankExcessMean X r rank ≤ C * X ^ (-η) := by
  let η := min (87 / 100 : ℝ) (93 / 100 - (2 * r - 1) / 15) / 2
  have hη : 0 < η := div_pos (lt_min (by norm_num) (by linarith)) (by norm_num)
  obtain ⟨C, hC, hbound⟩ := fermatRankExcessMean_le_two_gap_rates hgapShort hgapLong hsupply
    r hr η hη
  refine ⟨C * ((K : ℝ) ^ (2 * r) + K + 1), η, by positivity, hη, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_fixed_cap K, hbound] with X hX hcap h rank hrank
  have hX0 : 0 ≤ X := by linarith
  have hsmall : -87 / 100 + η ≤ -η := by
    dsimp [η]
    linarith [min_le_left (87 / 100 : ℝ) (93 / 100 - (2 * r - 1) / 15)]
  have hlarge : -93 / 100 + (2 * r - 1) / 15 + η ≤ -η := by
    dsimp [η]
    linarith [min_le_right (87 / 100 : ℝ) (93 / 100 - (2 * r - 1) / 15)]
  calc
    _ ≤ _ := h K rank hcap hrank
    _ ≤ C * ((K : ℝ) ^ (2 * r) * X ^ (-η) + (K : ℝ) * X ^ (-η)) :=
      mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX hsmall) (by positivity))
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX hlarge) (by positivity))) hC.le
    _ ≤ _ := by nlinarith only [show 0 ≤ C * X ^ (-η) by positivity]

/-- At the full cap `X ^ (1/20)`, the excess moment has a uniform decaying
power bound for `1 ≤ r < 71/10`. -/
theorem eventually_smallRank_excessMoment_uniform_power_decay
    (hgapShort : DyadicPrimeGapLengthBound (9 / 20) (63 / 100))
    (hgapLong : DyadicPrimeGapLengthBound (1 / 2) (57 / 100))
    (hsupply : PointwisePrimeSupplyAboveSeventeenThirtieths)
    (r : ℝ) (hr : 1 ≤ r) (hr' : r < 71 / 10) :
    ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ ∀ᶠ X : ℝ in atTop, ∀ (K : ℕ) (rank : ℕ → ℕ),
      (K : ℝ) ≤ X ^ (1 / 20 : ℝ) →
      (∀ i ∈ primeStartIndices X, 1 ≤ rank i ∧ rank i ≤ K) →
        fermatRankExcessMean X r rank ≤ C * X ^ (-η) := by
  let η := min (87 / 100 - r / 10) (88 / 100 - (2 * r - 1) / 15) / 2
  have hη : 0 < η := div_pos (lt_min (by linarith) (by linarith)) (by norm_num)
  obtain ⟨C, hC, hbound⟩ := fermatRankExcessMean_le_two_gap_rates hgapShort hgapLong hsupply
    r hr η hη
  refine ⟨2 * C, η, by positivity, hη, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), hbound] with X hX h K rank hcap hrank
  have hX0 : 0 < X := by linarith
  have hsmall : r / 10 + (-87 / 100 + η) ≤ -η := by
    dsimp [η]
    linarith [min_le_left (87 / 100 - r / 10) (88 / 100 - (2 * r - 1) / 15)]
  have hlarge : 1 / 20 + (-93 / 100 + (2 * r - 1) / 15 + η) ≤ -η := by
    dsimp [η]
    linarith [min_le_right (87 / 100 - r / 10) (88 / 100 - (2 * r - 1) / 15)]
  have hcapPow : (K : ℝ) ^ (2 * r) ≤ X ^ (r / 10) := calc
    _ ≤ (X ^ (1 / 20 : ℝ)) ^ (2 * r) := Real.rpow_le_rpow (Nat.cast_nonneg _) hcap (by linarith)
    _ = X ^ (r / 10) := by rw [← Real.rpow_mul hX0.le]; congr 1; ring
  have hsmallterm : (K : ℝ) ^ (2 * r) * X ^ (-87 / 100 + η) ≤ X ^ (-η) := calc
    _ ≤ X ^ (r / 10) * X ^ (-87 / 100 + η) := mul_le_mul_of_nonneg_right hcapPow (by positivity)
    _ ≤ _ := by rw [← Real.rpow_add hX0]; exact Real.rpow_le_rpow_of_exponent_le hX hsmall
  have hlargeterm : (K : ℝ) * X ^ (-93 / 100 + (2 * r - 1) / 15 + η) ≤ X ^ (-η) := calc
    _ ≤ X ^ (1 / 20 : ℝ) * X ^ (-93 / 100 + (2 * r - 1) / 15 + η) :=
      mul_le_mul_of_nonneg_right hcap (by positivity)
    _ ≤ _ := by rw [← Real.rpow_add hX0]; exact Real.rpow_le_rpow_of_exponent_le hX hlarge
  calc
    _ ≤ _ := h K rank hcap hrank
    _ ≤ C * (X ^ (-η) + X ^ (-η)) := mul_le_mul_of_nonneg_left (add_le_add hsmallterm hlargeterm) hC.le
    _ = _ := by ring

/-- The actual excess moment tends to zero at fixed rank cap throughout the
bounded-rank range, also for rank rules varying with `X`. -/
theorem tendsto_boundedRank_fermatRankExcessMean
    (hgapShort : DyadicPrimeGapLengthBound (9 / 20) (63 / 100))
    (hgapLong : DyadicPrimeGapLengthBound (1 / 2) (57 / 100))
    (hsupply : PointwisePrimeSupplyAboveSeventeenThirtieths)
    (K : ℕ) (r : ℝ) (hr : 1 ≤ r) (hr' : r < 299 / 40) (rank : ℝ → ℕ → ℕ)
    (hrank : ∀ᶠ X : ℝ in atTop, ∀ i ∈ primeStartIndices X, 1 ≤ rank X i ∧ rank X i ≤ K) :
    Tendsto (fun X => fermatRankExcessMean X r (rank X)) atTop (𝓝 0) := by
  obtain ⟨C, η, _, hη, hbound⟩ := eventually_boundedRank_excessMoment_power_decay
    hgapShort hgapLong hsupply K r hr hr'
  apply squeeze_zero' (Eventually.of_forall (fun X => fermatRankExcessMean_nonneg X r (rank X)))
    (g := fun X => C * X ^ (-η))
  · filter_upwards [hbound, hrank] with X hX hrankX
    exact hX (rank X) hrankX
  · simpa using (tendsto_rpow_neg_atTop hη).const_mul C

/-- The actual excess moment tends to zero throughout the uniform range,
for arbitrary caps up to `X ^ (1/20)` and arbitrary varying rank rules. -/
theorem tendsto_smallRank_fermatRankExcessMean
    (hgapShort : DyadicPrimeGapLengthBound (9 / 20) (63 / 100))
    (hgapLong : DyadicPrimeGapLengthBound (1 / 2) (57 / 100))
    (hsupply : PointwisePrimeSupplyAboveSeventeenThirtieths)
    (r : ℝ) (hr : 1 ≤ r) (hr' : r < 71 / 10) (K : ℝ → ℕ) (rank : ℝ → ℕ → ℕ)
    (hrank : ∀ᶠ X : ℝ in atTop, (K X : ℝ) ≤ X ^ (1 / 20 : ℝ) ∧
      ∀ i ∈ primeStartIndices X, 1 ≤ rank X i ∧ rank X i ≤ K X) :
    Tendsto (fun X => fermatRankExcessMean X r (rank X)) atTop (𝓝 0) := by
  obtain ⟨C, η, _, hη, hbound⟩ := eventually_smallRank_excessMoment_uniform_power_decay
    hgapShort hgapLong hsupply r hr hr'
  apply squeeze_zero' (Eventually.of_forall (fun X => fermatRankExcessMean_nonneg X r (rank X)))
    (g := fun X => C * X ^ (-η))
  · filter_upwards [hbound, hrank] with X hX hrankX
    exact hX (K X) (rank X) hrankX.1 hrankX.2
  · simpa using (tendsto_rpow_neg_atTop hη).const_mul C

end FermatRank
