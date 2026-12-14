module
public import FermatSqrtDeficitRH
public import FermatSmallRankAsymptotic
public import FermatMainRH

@[expose] public section

/-! # Counting all failures of the first Fermat step

Use the same length twice the rounded-up square root at every start.
Every failure supplies at least the square root many deficient integers.
A given integer can be charged by at most K starts.
-/

namespace FermatRank
open Filter Finset
open scoped Classical

/-- Size of the set with positive excess, uniformly over variable ranks. -/
theorem eventually_positive_excess_card_rh (h : RiemannHypothesis) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
      ∀ (K : ℕ) (rank : ℕ → ℕ), (K : ℝ) ≤ Real.sqrt X / (128 * Real.log X) →
        (∀ i ∈ primeStartIndices X, 1 ≤ rank i ∧ rank i ≤ K) →
        (((primeStartIndices X).filter (fun i => 0 < fermatRankExcess i (rank i))).card : ℝ)
          ≤ C*K*X^ε := by
  obtain ⟨C,hC,hcard⟩ := eventually_sqrt_deficit_card_rh h hε
  refine ⟨C,hC,?_⟩
  have htail := (tendsto_rpow_atTop (show (0:ℝ) < 1/10 by norm_num)).eventually
    (eventually_ge_atTop (3:ℝ))
  filter_upwards [hcard,htail,eventually_ge_atTop (4:ℝ)] with X hc ht hX K rank hK hr
  have hX1 : 1 < X := by linarith
  have hx : 0 < X := by linarith
  let P := Real.sqrt X
  let Y : ℕ := 2 * ⌈P⌉₊
  have hp : 2 ≤ P := by have hs := Real.sqrt_le_sqrt hX; norm_num at hs; exact hs
  have hp0 : 0 < P := by linarith
  have hhalf : P ≤ ((Y/2:ℕ):ℝ) := by
    have he : Y/2 = ⌈P⌉₊ := by dsimp [Y]; omega
    rw [he]; exact Nat.le_ceil P
  have hy : P ≤ (Y:ℝ) := by
    dsimp [Y]; push_cast; linarith [Nat.le_ceil P]
  have hy3 : (Y:ℝ) ≤ 3*P := by
    dsimp [Y]; push_cast; linarith [Nat.ceil_lt_add_one hp0.le]
  have hy' : (Y:ℝ) ≤ X^(3/5:ℝ) := calc
    _ ≤ 3*P := hy3
    _ ≤ X^(1/10:ℝ)*P := mul_le_mul_of_nonneg_right ht hp0.le
    _ = _ := by dsimp [P]; rw [Real.sqrt_eq_rpow,← Real.rpow_add hx]; norm_num
  have hYX : (Y : ℝ) ≤ X := hy'.trans (by
    simpa using Real.rpow_le_rpow_of_exponent_le hX1.le (by norm_num : (3/5:ℝ) ≤ 1))
  have hL : 0 < Real.log X := Real.log_pos hX1
  have hov := card_longSpan_mul_half_le_deficitStarts hX1 Y K hYX
    (hK.trans (div_le_div_of_nonneg_right hy (by positivity))) rank (fun i hi => (hr i hi).2)
  let bad := (primeStartIndices X).filter (fun i => 0 < fermatRankExcess i (rank i))
  let long := (primeStartIndices X).filter (fun i => (Y:ℝ) < primeSpan i (rank i))
  have hsub : bad ⊆ long := by
    intro i hi
    obtain ⟨hi,he⟩ := mem_filter.mp hi
    have hf := four_sqrt_le_span_of_excess (by linarith : 2 < X)
      ((mem_primeStartIndices_iff hx.le i).mp hi).1 (hr i hi).1 he
    exact mem_filter.mpr ⟨hi,lt_of_lt_of_le (by change (Y:ℝ) < 4*P; linarith) hf⟩
  have hd := hc Y (by rw [← Real.sqrt_eq_rpow]; exact hy) hy'
  apply le_of_mul_le_mul_right _ hp0
  calc
    (bad.card : ℝ)*P ≤ (long.card : ℝ)*((Y/2:ℕ):ℝ) :=
      mul_le_mul (Nat.cast_le.mpr (card_le_card hsub)) hhalf hp0.le (by positivity)
    _ ≤ (K:ℝ)*(fermatDeficitStarts X Y).card := by exact_mod_cast hov
    _ ≤ (K:ℝ)*(C*X^ε*P) := mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg _)
    _ = _ := by ring

/-- Subpower pointwise bound at each start, including the exceptional starts. -/
theorem eventually_first_step_excess_rpow_rh (h : RiemannHypothesis)
    {r ε : ℝ} (hr : 1 ≤ r) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ i ∈ primeStartIndices X, ∀ K : ℕ, 1 ≤ K →
      (K : ℝ) ≤ Real.sqrt X / (128 * Real.log X) →
        (fermatRankExcess i K : ℝ) ^ r ≤ X ^ ε := by
  let δ := min (ε/(2*r)) (1/2)
  let θ := 1/2+δ
  have hr0 : 0 < r := by linarith
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hθ : 1/2 < θ := by dsimp [θ]; linarith
  have hθ0 : 0 < θ := by linarith
  have hθ1 : θ ≤ 1 := by dsimp [θ]; linarith [min_le_right (ε/(2*r)) (1/2:ℝ)]
  obtain ⟨M,hM⟩ := eventually_atTop.mp (power_prime_supply_rh h hθ hθ1)
  filter_upwards [eventually_ge_atTop (max M (3 : ℝ)),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ))]
    with X hX hlog i hi K hK1 hsmall
  have hX3 := (le_max_right M (3 : ℝ)).trans hX
  have hx : 0 < X := by linarith
  obtain ⟨hp, hp'⟩ := (mem_primeStartIndices_iff hx.le i).1 hi
  let p : ℝ := nthPrime i
  have hL0 : 0 < Real.log X := by linarith
  have hp0 : 0 < p := hx.trans hp
  have hl : 0 < Real.log p := Real.log_pos (by change 1 < (nthPrime i : ℝ); linarith)
  have hl' : Real.log p ≤ 2 * Real.log X := by
    have ht := Real.log_le_log hp0 hp'
    rw [Real.log_mul (by norm_num) hx.ne'] at ht
    have hn := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hcount := hM p ((le_max_left _ _).trans (hX.trans hp.le))
  have hK : (K:ℝ) ≤ p^θ / (2 * Real.log p) := by
    apply hsmall.trans
    refine (div_le_div_of_nonneg_right ?_ (by positivity : 0 ≤ 128*Real.log X)).trans
      (div_le_div_of_nonneg_left (by positivity : 0 ≤ p^θ) (by positivity) (by linarith))
    rw [Real.sqrt_eq_rpow]
    exact (Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ X) hθ.le).trans
      (Real.rpow_le_rpow hx.le hp.le hθ0.le)
  have hK' : K ≤ primeSuccessorCount (nthPrime i) (p ^ θ) := by
    have ht : K ≤ Nat.primeCounting ⌊p+p^θ⌋₊ - Nat.primeCounting ⌊p⌋₊ := by
      exact_mod_cast hK.trans hcount
    simpa only [primeSuccessorCount, p, Nat.floor_natCast] using ht
  have hspan : primeSpan i K ≤ 2*X^θ := calc
    _ ≤ p ^ θ := (primeSpan_le_iff_le_primeSuccessorCount _ _ (by positivity)).2 hK'
    _ ≤ (2*X) ^ θ := Real.rpow_le_rpow hp0.le hp' hθ0.le
    _ ≤ 2 * X ^ θ := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hx.le]
      exact mul_le_mul_of_nonneg_right (by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
          (by norm_num : (1 : ℝ) ≤ 2) hθ1) (by positivity)
  have hsq : primeSpan i K ^ 2 ≤ (2*X^θ)^2 := by
    have hle : nthPrime i ≤ nthPrime (i + K) :=
      (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (by omega)
    exact pow_le_pow_left₀ (sub_nonneg.mpr (Nat.cast_le.mpr hle)) hspan 2
  have hbase : (fermatRankExcess i K : ℝ) ≤ X^(2*δ) := by
    refine (fermatRankExcess_le_span_sq (by linarith : 2 < X) hp hK1).trans ?_
    apply (div_le_iff₀ (by positivity : 0 < 16*X)).2
    calc
      _ ≤ (2*X^θ)^2 := hsq
      _ = 4 * X^(2*δ) * X := by
        rw [mul_pow, sq (X^θ), ← Real.rpow_add hx, show θ+θ = 2*δ+1 by dsimp [θ]; ring,
          Real.rpow_add hx,Real.rpow_one]
        ring
      _ ≤ _ := by nlinarith only [show 0 ≤ X^(2*δ)*X by positivity]
  refine (Real.rpow_le_rpow (Nat.cast_nonneg _) hbase hr0.le).trans ?_
  rw [← Real.rpow_mul hx.le]
  apply Real.rpow_le_rpow_of_exponent_le (by linarith)
  linarith only [(le_div_iff₀ (by positivity : 0 < 2*r)).mp
    (show δ ≤ ε/(2*r) from min_le_left _ _)]

end FermatRank
