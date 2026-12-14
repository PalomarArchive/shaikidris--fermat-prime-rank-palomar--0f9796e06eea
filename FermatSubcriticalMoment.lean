module
public import FermatSubcriticalShortSpans
public import FermatSpanMomentSums
public import FermatStepLadderExceptionalWork
public import FermatRankFiniteMean
public import FermatSmallRankAsymptotic
@[expose] public section

/-!
# The subcritical Fermat excess moment at the strip endpoint

The short and long prime-deficit counts are separate analytic inputs. Finite
span charging and dyadic summation give the exact rank factor and exponent.
-/

namespace FermatRank

open Filter Finset


/-- The decay exponent corresponding to the exact endpoint moment order. -/
theorem fermatEndpointMomentOrder_decay :
    2 * fermatEndpointMomentOrder - 1 = (409894541 / 276568856 : ℝ) := by
  unfold fermatEndpointMomentOrder
  norm_num

/-- The long-window prime-deficit count with the endpoint decay exponent.
The length starts at any fixed positive power above the square-root scale. -/
def EndpointMomentPrimeDeficitCount : Prop :=
  ∀ δ ε : ℝ, 0 < δ → 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
    ∀ Y : ℕ, X ^ (1 / 2 + δ) ≤ (Y : ℝ) → (Y : ℝ) ≤ X ^ (3 / 5 : ℝ) →
      ((fermatDeficitStarts X Y).card : ℝ) ≤ C * X ^ (9845 / 14012 + ε) *
        (Real.sqrt X / Y) ^ (2 * fermatEndpointMomentOrder - 1)

private theorem cap_subcritical_rank {X κ : ℝ} (hX : 4 ≤ X) (hL : 1 ≤ Real.log X)
    (hκ : 0 < κ) (i k : ℕ) (hi : i ∈ primeStartIndices X)
    (hcap : (k : ℝ) ≤ (4 - κ) * Real.sqrt (nthPrime i : ℝ) / Real.log (nthPrime i : ℝ)) :
    (k : ℝ) ≤ 8 * Real.sqrt X := by
  have hx : 0 < X := by linarith
  obtain ⟨hp, hpEnd⟩ := (mem_primeStartIndices_iff hx.le i).1 hi
  have hpLog := hL.trans (Real.log_le_log hx hp.le)
  have hSqrt : Real.sqrt (nthPrime i : ℝ) ≤ 2 * Real.sqrt X := by
    apply (Real.sqrt_le_sqrt hpEnd).trans
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_right
      (by nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg (2 : ℝ)])
      (Real.sqrt_nonneg _)
  calc
    _ ≤ (4 - κ) * Real.sqrt (nthPrime i : ℝ) / Real.log (nthPrime i : ℝ) := hcap
    _ ≤ 4 * Real.sqrt (nthPrime i : ℝ) / Real.log (nthPrime i : ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))
        (by linarith)
    _ ≤ (4 * Real.sqrt (nthPrime i : ℝ)) / 1 :=
      div_le_div_of_nonneg_left (by positivity) zero_lt_one hpLog
    _ ≤ _ := by rw [div_one]; nlinarith only [hSqrt]

private theorem excess_rpow_mono {n : ℕ} {r s : ℝ} (hr : 0 < r) (hrs : r ≤ s) :
    (n : ℝ) ^ r ≤ (n : ℝ) ^ s := by
  by_cases hn : n = 0
  · simp [hn, Real.zero_rpow hr.ne', Real.zero_rpow (hr.trans_le hrs).ne']
  · have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hn)
    exact Real.rpow_le_rpow_of_exponent_le hn' hrs

/-- The full unconditional-range conclusion of (1.5) as a deduction from
three prime-count estimates. The bound is uniform over the rank cap and
rule, and over all moment orders from one through the exact endpoint. -/
theorem eventually_subcritical_excessMoment_le (hshort : ShortPrimeDeficitCount)
    (hlong : EndpointMomentPrimeDeficitCount) (hsupply : StepLadderPrimeSupply)
    (κ ε : ℝ) (hκ : 0 < κ) (hκ' : κ < 4) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, ∀ (rank : ℕ → ℕ) (K : ℕ),
      (∀ i ∈ primeStartIndices X, 1 ≤ rank i ∧ rank i ≤ K ∧
        (rank i : ℝ) ≤ (4 - κ) * Real.sqrt (nthPrime i : ℝ) / Real.log (nthPrime i : ℝ)) →
      ∀ r : ℝ, 1 ≤ r → r ≤ fermatEndpointMomentOrder →
        fermatRankExcessMean X r rank ≤ C * (K : ℝ) * X ^ (-11173 / 14012 + ε) := by
  let θ : ℝ := 9845 / 14012
  let δ := ε / 5
  let R := fermatEndpointMomentOrder
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hR : 1 ≤ R := by dsimp [R, fermatEndpointMomentOrder]; norm_num
  have hR' : 2 * R ≤ 3 := by dsimp [R, fermatEndpointMomentOrder]; norm_num
  obtain ⟨A, hA, hshortCount⟩ := eventually_card_firstStepMiss_le hshort κ δ hκ hκ' hδ
  obtain ⟨B, hB, hlongCount⟩ := hlong δ δ hδ hδ
  let D := A * (2 : ℝ) ^ (2 * R) + 3 * B
  have hD : 0 < D := by dsimp [D]; positivity
  have hlogOne := Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ))
  have hlogSmall := eventually_log_le_mul_rpow (c := (1024 : ℝ)⁻¹) hδ (by norm_num)
  have hlogNorm := eventually_log_le_mul_rpow (c := 1) hδ (by norm_num)
  refine ⟨4 * D, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (4 : ℝ), hlogOne, hlogSmall, hlogNorm, hshortCount, hlongCount,
    eventually_primeStartIndices_card_lower, eventually_squareRootRank_span_cap hsupply 8 (by norm_num),
    eventually_dyadic_bin_count_le hδ] with X hX hL hLsmall hLnorm hS hB' hcard hspan hbins rank K hRank r hr hr'
  have hx : 0 < X := by linarith
  have hl : 0 < Real.log X := by linarith
  let P := Real.sqrt X
  have hP : 0 < P := Real.sqrt_pos.mpr hx
  let J := min K ⌊8 * P⌋₊
  have hJK : J ≤ K := min_le_left _ _
  have hJ : (J : ℝ) ≤ 8 * P :=
    (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le (by positivity))
  have hcap (i : ℕ) (hi : i ∈ primeStartIndices X) := cap_subcritical_rank hX hL hκ i (rank i) hi (hRank i hi).2.2
  have hRankJ (i : ℕ) (hi : i ∈ primeStartIndices X) :
      1 ≤ rank i ∧ rank i ≤ J ∧ (rank i : ℝ) ≤
        (4 - κ) * Real.sqrt (nthPrime i : ℝ) / Real.log (nthPrime i : ℝ) :=
    ⟨(hRank i hi).1, le_min (hRank i hi).2.1 (Nat.le_floor (hcap i hi)), (hRank i hi).2.2⟩
  let W := X ^ (1 / 2 + δ)
  let H : ℕ := ⌈W⌉₊
  have hW : 0 < W := Real.rpow_pos_of_pos hx _
  have hWH : W ≤ (H : ℝ) := Nat.le_ceil _
  have hWsqrt : P ≤ W := by
    dsimp only [P, W]
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hH2 : 2 ≤ H := by
    have htwo : (2 : ℝ) ≤ P := by
      have hh := Real.sqrt_le_sqrt hX
      norm_num at hh
      exact hh
    exact_mod_cast htwo.trans (hWsqrt.trans hWH)
  have hBudget : (J : ℝ) ≤ (H : ℝ) / (128 * Real.log X) := by
    apply (le_div_iff₀ (by positivity : 0 < 128 * Real.log X)).2
    calc
      _ ≤ 8 * P * (128 * Real.log X) := mul_le_mul_of_nonneg_right hJ (by positivity)
      _ ≤ 8 * P * (128 * ((1024 : ℝ)⁻¹ * X ^ δ)) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hLsmall (by norm_num)) (by positivity)
      _ = W := by dsimp [P, W]; rw [Real.sqrt_eq_rpow, Real.rpow_add hx]; ring
      _ ≤ _ := hWH
  have hHle : (H : ℝ) ≤ 2 * W := by
    have hW1 : 1 ≤ W := Real.one_le_rpow (by linarith) (by linarith)
    exact (Nat.ceil_lt_add_one hW.le).le.trans (by linarith)
  have hHP : (H : ℝ) / P ≤ 2 * X ^ δ := calc
    _ ≤ 2 * W / P := div_le_div_of_nonneg_right hHle hP.le
    _ = _ := by dsimp [W, P]; rw [Real.sqrt_eq_rpow, Real.rpow_add hx]; field_simp
  have hShortFactor : ((H : ℝ) / P) ^ (2 * R) ≤ (2 : ℝ) ^ (2 * R) * X ^ (3 * δ) := calc
    _ ≤ (2 * X ^ δ) ^ (2 * R) := Real.rpow_le_rpow (by positivity) hHP (by linarith)
    _ = (2 : ℝ) ^ (2 * R) * X ^ (δ * (2 * R)) := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by positivity), ← Real.rpow_mul hx.le]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith)
      (by nlinarith only [mul_le_mul_of_nonneg_left hR' hδ.le])) (by positivity)
  have hbin : ((Nat.log 2 ⌊X ^ (3 / 5 : ℝ)⌋₊ + 1 : ℕ) : ℝ) ≤ X ^ δ := by
    have hpow : X ^ (3 / 5 : ℝ) ≤ X :=
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num : (3 / 5 : ℝ) ≤ 1)).trans_eq
        (Real.rpow_one X)
    exact le_trans (by exact_mod_cast Nat.add_le_add_right (Nat.log_mono_right (Nat.floor_mono hpow)) 1) hbins
  let U := B * X ^ (θ + δ)
  have hu : 0 ≤ U := by dsimp [U]; positivity
  have hfinite := sum_fermatRankExcess_rpow_le_of_deficitMoments (by linarith : 2 < X)
    hu hR J H hH2 hBudget rank (fun i hi => ⟨(hRankJ i hi).1, (hRankJ i hi).2.1⟩)
    (fun i hi => hspan i hi (rank i) (hcap i hi))
    (fun Y hHY hY => hB' Y (hWH.trans (Nat.cast_le.mpr hHY)) hY)
  let S := (primeStartIndices X).filter fun i => 1 < fermatStepsAtRank i (rank i)
  have hShortSize : (S.card : ℝ) ≤ A * (J : ℝ) * X ^ (θ + δ) / P := hS rank J hRankJ
  have hShortSum : (S.card : ℝ) * ((H : ℝ) / P) ^ (2 * R) ≤
      (A * (2 : ℝ) ^ (2 * R)) * (J : ℝ) * X ^ (θ + 4 * δ) / P := calc
    _ ≤ (A * (J : ℝ) * X ^ (θ + δ) / P) * ((2 : ℝ) ^ (2 * R) * X ^ (3 * δ)) :=
      mul_le_mul hShortSize hShortFactor (by positivity) (by positivity)
    _ = _ := by
      rw [show θ + 4 * δ = (θ + δ) + 3 * δ by ring, Real.rpow_add hx (θ + δ) (3 * δ)]
      ring
  have hLongSum : ((Nat.log 2 ⌊X ^ (3 / 5 : ℝ)⌋₊ + 1 : ℕ) : ℝ) * (3 * (J : ℝ) * U / P) ≤
      (3 * B) * (J : ℝ) * X ^ (θ + 4 * δ) / P := calc
    _ ≤ X ^ δ * (3 * (J : ℝ) * U / P) := mul_le_mul_of_nonneg_right hbin (by positivity)
    _ = (3 * B) * (J : ℝ) * X ^ (θ + 2 * δ) / P := by
      dsimp only [U]
      rw [show θ + 2 * δ = δ + (θ + δ) by ring, Real.rpow_add hx δ (θ + δ)]
      ring
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ hP.le
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
        (by positivity)
  have hsum : ∑ i ∈ primeStartIndices X, (fermatRankExcess i (rank i) : ℝ) ^ r ≤
      D * (J : ℝ) * X ^ (θ + 4 * δ) / P := calc
    _ ≤ ∑ i ∈ primeStartIndices X, (fermatRankExcess i (rank i) : ℝ) ^ R :=
      sum_le_sum (fun i _ => excess_rpow_mono (by linarith) hr')
    _ ≤ _ := hfinite.trans ((add_le_add hShortSum hLongSum).trans_eq (by dsimp [D]; ring))
  have hNorm : D * (J : ℝ) * X ^ (θ + 4 * δ) / P ≤
      (4 * D * (K : ℝ) * X ^ (-11173 / 14012 + ε)) * (primeStartIndices X).card := by
    have hlX : Real.log X ≤ X ^ δ := by simpa using hLnorm
    have hE : X ^ (-11173 / 14012 + ε) = (X ^ (θ + 4 * δ) / P) * X ^ δ / X := by
      rw [show (-11173 / 14012 : ℝ) + ε = ((θ + 4 * δ) - 1 / 2 + δ) - 1 by dsimp [θ, δ]; ring,
        Real.rpow_sub hx _ 1, Real.rpow_one, Real.rpow_add hx _ δ,
        Real.rpow_sub hx (θ + 4 * δ) (1 / 2), ← Real.sqrt_eq_rpow]
    calc
      _ ≤ D * (K : ℝ) * X ^ (θ + 4 * δ) / P := by
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hJK) hD.le) (by positivity)) hP.le
      _ = (4 * D * (K : ℝ) * X ^ (-11173 / 14012 + ε)) * (X / (4 * X ^ δ)) := by
        rw [hE]
        field_simp
      _ ≤ (4 * D * (K : ℝ) * X ^ (-11173 / 14012 + ε)) * (X / (4 * Real.log X)) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hx.le (by positivity)
          (mul_le_mul_of_nonneg_left hlX (by norm_num))) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left hcard (by positivity)
  exact (div_le_iff₀ ((div_pos hx (by positivity)).trans_le hcard)).2 (hsum.trans hNorm)

/-- The mean of the actual step count equals one plus the order-one excess
mean on a nonempty dyadic block of positive ranks. -/
theorem fermatRankMean_eq_one_add_excessMean {X : ℝ} (hX : 2 ≤ X) (rank : ℕ → ℕ)
    (hc : 0 < ((primeStartIndices X).card : ℝ)) (hrank : ∀ i ∈ primeStartIndices X, 1 ≤ rank i) :
    fermatRankMean X rank = 1 + fermatRankExcessMean X 1 rank := by
  unfold fermatRankMean fermatRankExcessMean
  simp only [Real.rpow_one]
  have hsum : (∑ i ∈ primeStartIndices X, (fermatRankExcess i (rank i) : ℝ)) =
      (∑ i ∈ primeStartIndices X, (fermatStepsAtRank i (rank i) : ℝ)) - (primeStartIndices X).card := by
    have he : (∑ i ∈ primeStartIndices X, (fermatRankExcess i (rank i) : ℝ)) =
        ∑ i ∈ primeStartIndices X, ((fermatStepsAtRank i (rank i) : ℝ) - 1) := by
      apply sum_congr rfl
      intro i hi
      have hp := ((mem_primeStartIndices_iff (by linarith : 0 ≤ X) i).1 hi).1
      have hp2 : 2 < nthPrime i := by exact_mod_cast (hX.trans_lt hp)
      have hT := one_le_fermatStepsAtRank hp2 (hrank i hi)
      change (((fermatStepsAtRank i (rank i) - 1 : ℕ) : ℝ)) = _
      rw [Nat.cast_sub hT, Nat.cast_one]
    rw [he, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one]
  rw [hsum]
  field_simp [hc.ne']
  ring

/-- The actual mean-excess bound in (1.5), uniform over every allowed rank
rule and cap. The analytic inputs are the two prime-deficit counts and the
pointwise prime supply used for the maximum span. -/
theorem eventually_subcritical_mean_le (hshort : ShortPrimeDeficitCount)
    (hlong : EndpointMomentPrimeDeficitCount) (hsupply : StepLadderPrimeSupply)
    (κ ε : ℝ) (hκ : 0 < κ) (hκ' : κ < 4) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, ∀ (rank : ℕ → ℕ) (K : ℕ),
      (∀ i ∈ primeStartIndices X, 1 ≤ rank i ∧ rank i ≤ K ∧
        (rank i : ℝ) ≤ (4 - κ) * Real.sqrt (nthPrime i : ℝ) / Real.log (nthPrime i : ℝ)) →
      1 ≤ fermatRankMean X rank ∧
        fermatRankMean X rank ≤ 1 + C * (K : ℝ) * X ^ (-11173 / 14012 + ε) := by
  obtain ⟨C, hC, h⟩ := eventually_subcritical_excessMoment_le hshort hlong hsupply κ ε hκ hκ' hε
  refine ⟨C, hC, ?_⟩
  filter_upwards [h, eventually_primeStartIndices_card_lower, eventually_ge_atTop (2 : ℝ)] with
    X hX hCard hX2 rank K hrank
  have hpos : 0 < ((primeStartIndices X).card : ℝ) := (div_pos (by linarith)
    (by have := Real.log_pos (show 1 < X by linarith); positivity)).trans_le hCard
  refine ⟨one_le_fermatRankMean hX2 rank hpos (fun i hi => (hrank i hi).1), ?_⟩
  rw [fermatRankMean_eq_one_add_excessMean hX2 rank hpos (fun i hi => (hrank i hi).1)]
  exact add_le_add le_rfl (hX rank K hrank 1 le_rfl (by unfold fermatEndpointMomentOrder; norm_num))

/-- Both assertions in (1.5) with an arbitrary real common cap, including
caps and rank rules that vary with the dyadic scale. -/
theorem eventually_subcritical_mean_and_moments_le_real_cap (hshort : ShortPrimeDeficitCount)
    (hlong : EndpointMomentPrimeDeficitCount) (hsupply : StepLadderPrimeSupply)
    (κ ε : ℝ) (hκ : 0 < κ) (hκ' : κ < 4) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, ∀ (rank : ℕ → ℕ) (K : ℝ),
      (∀ i ∈ primeStartIndices X, 1 ≤ rank i ∧ (rank i : ℝ) ≤ K ∧
        (rank i : ℝ) ≤ (4 - κ) * Real.sqrt (nthPrime i : ℝ) / Real.log (nthPrime i : ℝ)) →
      (1 ≤ fermatRankMean X rank ∧ fermatRankMean X rank ≤ 1 + C * K * X ^ (-11173 / 14012 + ε)) ∧
      ∀ r : ℝ, 1 ≤ r → r ≤ fermatEndpointMomentOrder →
        fermatRankExcessMean X r rank ≤ C * K * X ^ (-11173 / 14012 + ε) := by
  obtain ⟨C, hC, h⟩ := eventually_subcritical_excessMoment_le hshort hlong hsupply κ ε hκ hκ' hε
  refine ⟨C, hC, ?_⟩
  filter_upwards [h, eventually_primeStartIndices_card_lower, eventually_ge_atTop (2 : ℝ)] with
    X hX hCard hX2 rank K hrank
  have hx : 0 < X := by linarith
  have hl : 0 < Real.log X := Real.log_pos (by linarith)
  have hpos : 0 < ((primeStartIndices X).card : ℝ) := (div_pos hx (by positivity)).trans_le hCard
  have hposN : 0 < (primeStartIndices X).card := by exact_mod_cast hpos
  obtain ⟨i, hi⟩ := card_pos.mp hposN
  have hK : 0 ≤ K := (Nat.cast_nonneg (rank i)).trans (hrank i hi).2.1
  have hall (r : ℝ) (hr : 1 ≤ r) (hr' : r ≤ fermatEndpointMomentOrder) :
      fermatRankExcessMean X r rank ≤ C * K * X ^ (-11173 / 14012 + ε) := by
    refine (hX rank ⌊K⌋₊ (fun j hj => ⟨(hrank j hj).1,
      Nat.le_floor (hrank j hj).2.1, (hrank j hj).2.2⟩) r hr hr').trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Nat.floor_le hK) hC.le) (by positivity)
  refine ⟨⟨one_le_fermatRankMean hX2 rank hpos (fun j hj => (hrank j hj).1), ?_⟩, hall⟩
  rw [fermatRankMean_eq_one_add_excessMean hX2 rank hpos (fun j hj => (hrank j hj).1)]
  exact add_le_add le_rfl (hall 1 le_rfl (by unfold fermatEndpointMomentOrder; norm_num))

end FermatRank
