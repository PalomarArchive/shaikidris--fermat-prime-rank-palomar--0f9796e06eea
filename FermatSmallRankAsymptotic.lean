module
public import FermatSmallRankMoment
public import FermatSmallRankSources
public import FermatDyadicPrimeCount
@[expose] public section

/-!
# The asymptotic two-gap bound for small-rank Fermat moments

The two gap-sum estimates and pointwise short-interval prime supply are
explicit analytic hypotheses. The actual start-set normalization uses the
prime number theorem.
-/

namespace FermatRank

open Filter Asymptotics Finset


private theorem shortContribution_eq {X k r α δ A : ℝ} (hx : 0 < X) (hk : 0 < k)
    (hα : α = 2 * r - 1) :
    (4 * X ^ δ / X) * ((4 * k * Real.sqrt X) ^ α / X ^ r *
      (2 * k * (A * X ^ (63 / 100 + δ)))) =
      (8 * (4 : ℝ) ^ α * A) * (k ^ (2 * r) * X ^ (-87 / 100 + 2 * δ)) := by
  have hkpow : k ^ α * k = k ^ (2 * r) := by
    rw [show 2 * r = α + 1 by linarith, Real.rpow_add hk, Real.rpow_one]
  have hxpow : X ^ δ * X ^ ((1 / 2 : ℝ) * α) * X ^ (63 / 100 + δ) / (X * X ^ r) =
      X ^ (-87 / 100 + 2 * δ) := by
    rw [← Real.rpow_add hx δ, ← Real.rpow_add hx (δ + (1 / 2 : ℝ) * α),
      show X * X ^ r = X ^ (1 + r) by rw [Real.rpow_add hx, Real.rpow_one], ← Real.rpow_sub hx]
    congr 1
    linarith
  rw [Real.mul_rpow (by positivity : 0 ≤ 4 * k) (Real.sqrt_nonneg _),
    Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) hk.le, Real.sqrt_eq_rpow,
    ← Real.rpow_mul hx.le]
  calc
    _ = (8 * (4 : ℝ) ^ α * A) * ((k ^ α * k) *
        (X ^ δ * X ^ ((1 / 2 : ℝ) * α) * X ^ (63 / 100 + δ) / (X * X ^ r))) := by ring
    _ = _ := by rw [hkpow, hxpow]

private theorem longContribution_eq {X k r α δ θ B : ℝ} (hx : 0 < X) :
    (4 * X ^ δ / X) * ((2 * X ^ θ) ^ α / X ^ r *
      (2 * k * (B * X ^ (57 / 100 + δ)))) =
      (8 * (2 : ℝ) ^ α * B) * (k * X ^ (57 / 100 + 2 * δ + θ * α - r - 1)) := by
  have hxpow : X ^ δ * X ^ (θ * α) * X ^ (57 / 100 + δ) / (X * X ^ r) =
      X ^ (57 / 100 + 2 * δ + θ * α - r - 1) := by
    rw [← Real.rpow_add hx δ, ← Real.rpow_add hx (δ + θ * α),
      show X * X ^ r = X ^ (1 + r) by rw [Real.rpow_add hx, Real.rpow_one], ← Real.rpow_sub hx]
    congr 1
    ring
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by positivity), ← Real.rpow_mul hx.le]
  calc
    _ = (8 * (2 : ℝ) ^ α * B) * (k *
        (X ^ δ * X ^ (θ * α) * X ^ (57 / 100 + δ) / (X * X ^ r))) := by ring
    _ = _ := by rw [hxpow]

/-- The exact small-rank Fermat excess-moment rates, uniform over all rank
rules and common bounds at most `X ^ (1/20)`. The remaining source inputs
are the two separate dyadic gap bounds and the pointwise prime supply. -/
theorem fermatRankExcessMean_le_two_gap_rates
    (hgapShort : DyadicPrimeGapLengthBound (9 / 20) (63 / 100))
    (hgapLong : DyadicPrimeGapLengthBound (1 / 2) (57 / 100))
    (hsupply : PointwisePrimeSupplyAboveSeventeenThirtieths)
    (r : ℝ) (hr : 1 ≤ r) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
      ∀ (K : ℕ) (rank : ℕ → ℕ), (K : ℝ) ≤ X ^ (1 / 20 : ℝ) →
        (∀ i ∈ primeStartIndices X, 1 ≤ rank i ∧ rank i ≤ K) →
        fermatRankExcessMean X r rank ≤ C *
          ((K : ℝ) ^ (2 * r) * X ^ (-87 / 100 + ε) +
            (K : ℝ) * X ^ (-93 / 100 + (2 * r - 1) / 15 + ε)) := by
  let α := 2 * r - 1
  let δ := ε / 4
  let ζ := min (1 / 100) (ε / (4 * α))
  let θ := (17 / 30 : ℝ) + ζ
  have hα : 0 < α := by dsimp [α]; linarith
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hζ : 0 < ζ := lt_min (by norm_num) (div_pos hε (by positivity))
  have hθ : (17 / 30 : ℝ) < θ := lt_add_of_pos_right _ hζ
  have hθ' : θ < 1 := by dsimp [θ]; linarith [min_le_left (1 / 100 : ℝ) (ε / (4 * α))]
  have hloss : ζ * α ≤ ε / 4 := by
    have h := (le_div_iff₀ (show 0 < 4 * α by positivity)).mp
      (min_le_right (1 / 100 : ℝ) (ε / (4 * α)))
    change ζ * (4 * α) ≤ ε at h
    nlinarith only [h]
  obtain ⟨A, hA, hsmall⟩ := eventually_two_block_primeGapLengthSum_le
    (by norm_num) hgapShort hδ
  obtain ⟨B, hB, hlarge⟩ := eventually_two_block_primeGapLengthSum_le
    (by norm_num) hgapLong hδ
  refine ⟨8 * (4 : ℝ) ^ α * A + 8 * (2 : ℝ) ^ α * B, by positivity, ?_⟩
  have hlog' : ∀ᶠ X : ℝ in atTop, Real.log X ≤ X ^ δ := by
    have h := (isLittleO_iff.mp (isLittleO_log_rpow_atTop hδ)) (show (0 : ℝ) < 1 by norm_num)
    filter_upwards [h, eventually_ge_atTop (1 : ℝ)] with X hXlog hX
    simpa [Real.norm_of_nonneg (Real.log_nonneg hX), Real.norm_of_nonneg (show 0 ≤ X ^ δ by positivity)]
      using hXlog
  filter_upwards [eventually_ge_atTop (3 : ℝ), hsmall, hlarge, hlog',
    eventually_primeStartIndices_card_lower, eventually_smallRank_span_le hsupply hθ hθ'] with
    X hX hsmall hlarge hlog hcard hspans K rank hK hrank
  have hXpos : 0 < X := by linarith
  have hlogpos : 0 < Real.log X := Real.log_pos (by linarith)
  have hcardpos : (0 : ℝ) < (primeStartIndices X).card :=
    (div_pos hXpos (by positivity)).trans_le hcard
  have hcapK : 0 < (K : ℝ) := by
    have hnat : 0 < (primeStartIndices X).card := by exact_mod_cast hcardpos
    obtain ⟨i, hi⟩ := card_pos.mp hnat
    exact_mod_cast (hrank i hi).1.trans (hrank i hi).2
  have gr := hspans K rank hK (fun i hi => (hrank i hi).2)
  have hfinite := sum_fermatRankExcess_rpow_le_two_gap_sums (by linarith : 2 < X) hr
    (show 0 ≤ 2 * X ^ θ by positivity) rank K hK hrank (fun i hi => (gr i hi).1)
    (fun i hi => (gr i hi).2)
  rw [← Real.sqrt_eq_rpow] at hlarge
  let S := ∑ i ∈ primeStartIndices X, (fermatRankExcess i (rank i) : ℝ) ^ r
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hscaled : fermatRankExcessMean X r rank ≤ (4 * X ^ δ / X) * S := by
    change S / ((primeStartIndices X).card : ℝ) ≤ _
    calc
      _ ≤ S / (X / (4 * Real.log X)) :=
        div_le_div_of_nonneg_left hS (by positivity) hcard
      _ = (4 * Real.log X / X) * S := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog (by norm_num)) hXpos.le) hS
  have hshortgap : 2 * (K : ℝ) * primeGapLengthSum
      (primeStartIndices X ∪ primeStartIndices (2 * X)) (2 * X ^ (9 / 20 : ℝ)) ≤
        2 * (K : ℝ) * (A * X ^ (63 / 100 + δ)) :=
    mul_le_mul_of_nonneg_left hsmall (by positivity)
  have hlonggap : 2 * (K : ℝ) * primeGapLengthSum
      (primeStartIndices X ∪ primeStartIndices (2 * X)) (2 * Real.sqrt X) ≤
        2 * (K : ℝ) * (B * X ^ (57 / 100 + δ)) :=
    mul_le_mul_of_nonneg_left hlarge (by positivity)
  have hshortExp : (-87 / 100 : ℝ) + 2 * δ ≤ -87 / 100 + ε := by dsimp [δ]; linarith
  have hlongExp : 57 / 100 + 2 * δ + θ * α - r - 1 ≤ -93 / 100 + α / 15 + ε := by
    dsimp [θ, δ]
    nlinarith only [show α = 2 * r - 1 from rfl, hloss, hε]
  have hshortReduction :
      (8 * (4 : ℝ) ^ α * A) * ((K : ℝ) ^ (2 * r) * X ^ (-87 / 100 + 2 * δ)) ≤
        (8 * (4 : ℝ) ^ α * A) * ((K : ℝ) ^ (2 * r) * X ^ (-87 / 100 + ε)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by linarith) hshortExp) (by positivity)) (by positivity)
  have hlongReduction :
      (8 * (2 : ℝ) ^ α * B) * ((K : ℝ) * X ^ (57 / 100 + 2 * δ + θ * α - r - 1)) ≤
        (8 * (2 : ℝ) ^ α * B) * ((K : ℝ) * X ^ (-93 / 100 + α / 15 + ε)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by linarith) hlongExp) (by positivity)) (by positivity)
  calc
    _ ≤ (4 * X ^ δ / X) * S := hscaled
    _ ≤ (4 * X ^ δ / X) *
        ((4 * K * Real.sqrt X) ^ α / X ^ r * (2 * K * (A * X ^ (63 / 100 + δ))) +
          (2 * X ^ θ) ^ α / X ^ r * (2 * K * (B * X ^ (57 / 100 + δ)))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact hfinite.trans (add_le_add
        (mul_le_mul_of_nonneg_left hshortgap (by positivity))
        (mul_le_mul_of_nonneg_left hlonggap (by positivity)))
    _ = (8 * (4 : ℝ) ^ α * A) * ((K : ℝ) ^ (2 * r) * X ^ (-87 / 100 + 2 * δ)) +
        (8 * (2 : ℝ) ^ α * B) * ((K : ℝ) * X ^ (57 / 100 + 2 * δ + θ * α - r - 1)) := by
      rw [mul_add, shortContribution_eq hXpos hcapK (show α = 2 * r - 1 from rfl),
        longContribution_eq hXpos]
    _ ≤ (8 * (4 : ℝ) ^ α * A) * ((K : ℝ) ^ (2 * r) * X ^ (-87 / 100 + ε)) +
        (8 * (2 : ℝ) ^ α * B) * ((K : ℝ) * X ^ (-93 / 100 + α / 15 + ε)) :=
      add_le_add hshortReduction hlongReduction
    _ ≤ _ := by
      change _ ≤ (8 * (4 : ℝ) ^ α * A + 8 * (2 : ℝ) ^ α * B) *
        ((K : ℝ) ^ (2 * r) * X ^ (-87 / 100 + ε) + (K : ℝ) * X ^ (-93 / 100 + α / 15 + ε))
      rw [add_mul, mul_add, mul_add]
      nlinarith only [show 0 ≤ (8 * (4 : ℝ) ^ α * A) *
          ((K : ℝ) * X ^ (-93 / 100 + α / 15 + ε)) by positivity,
        show 0 ≤ (8 * (2 : ℝ) ^ α * B) * ((K : ℝ) ^ (2 * r) * X ^ (-87 / 100 + ε)) by positivity]

/-- The same bounds with a real common cap and a rank rule written as a
function of the prime, as in the small-rank statement. -/
theorem fermatRankExcessMean_le_two_gap_rates_of_prime_rule
    (hgapShort : DyadicPrimeGapLengthBound (9 / 20) (63 / 100))
    (hgapLong : DyadicPrimeGapLengthBound (1 / 2) (57 / 100))
    (hsupply : PointwisePrimeSupplyAboveSeventeenThirtieths)
    (r : ℝ) (hr : 1 ≤ r) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
      ∀ (K : ℝ) (rank : ℕ → ℕ), 1 ≤ K → K ≤ X ^ (1 / 20 : ℝ) →
        (∀ i ∈ primeStartIndices X, 1 ≤ rank (nthPrime i) ∧ (rank (nthPrime i) : ℝ) ≤ K) →
        fermatRankExcessMean X r (fun i => rank (nthPrime i)) ≤ C *
          (K ^ (2 * r) * X ^ (-87 / 100 + ε) + K * X ^ (-93 / 100 + (2 * r - 1) / 15 + ε)) := by
  obtain ⟨C, hC, h⟩ := fermatRankExcessMean_le_two_gap_rates hgapShort hgapLong hsupply r hr ε hε
  refine ⟨C, hC, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), h] with X hX h K rank hK hKcap hrank
  have hX0 : 0 ≤ X := by linarith
  have hfloor : (⌊K⌋₊ : ℝ) ≤ K := Nat.floor_le (by linarith)
  refine (h ⌊K⌋₊ (fun i => rank (nthPrime i)) (hfloor.trans hKcap)
    (fun i hi => ⟨(hrank i hi).1, Nat.le_floor (hrank i hi).2⟩)).trans ?_
  apply mul_le_mul_of_nonneg_left _ hC.le
  exact add_le_add (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (Nat.cast_nonneg _) hfloor (by linarith)) (by positivity))
    (mul_le_mul_of_nonneg_right hfloor (by positivity))

end FermatRank
