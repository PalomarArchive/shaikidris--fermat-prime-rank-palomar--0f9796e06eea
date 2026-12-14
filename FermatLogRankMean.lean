module
public import FermatLogRankArithmetic
public import FermatStepLadderSources
public import FermatRankFiniteMean
public import FermatDyadicPrimeCount
@[expose] public section

/-!
# The actual Fermat mean at logarithmic rank

The prime-span estimates are separated by the typical, moderate, and extreme
start sets. The exact step estimate pays each contribution to the mean.
-/

namespace FermatRank

open Filter Finset Asymptotics

/-- Prime-span hypotheses for the logarithmic continuum. The exponent of
the moderate count is the weakest logarithmic saving used in the mean. -/
structure LogRankSpanDecomposition (X c γ A : ℝ) where
  extreme : Finset ℕ
  moderate : Finset ℕ
  extreme_subset : extreme ⊆ primeStartIndices X
  moderate_subset : moderate ⊆ primeStartIndices X
  disjoint : Disjoint extreme moderate
  extreme_count : (extreme.card : ℝ) ≤ A * X ^ (-77 / 260 + 1 / 100 : ℝ) * (primeStartIndices X).card
  moderate_count : (moderate.card : ℝ) ≤ A / Real.log X ^ (2 * (1 - γ)) * (primeStartIndices X).card
  extreme_span : ∀ i ∈ extreme, primeSpan i (fermatLogRank c γ (nthPrime i)) ≤
    A * X ^ (17 / 30 + 1 / 100 : ℝ)
  moderate_span : ∀ i ∈ moderate, primeSpan i (fermatLogRank c γ (nthPrime i)) ≤
    A * (Real.sqrt (nthPrime i : ℝ) * Real.log (nthPrime i : ℝ) ^ (1 - γ))
  typical_span : ∀ i ∈ primeStartIndices X \ (extreme ∪ moderate),
    |primeSpan i (fermatLogRank c γ (nthPrime i)) -
      c * (Real.sqrt (nthPrime i : ℝ) * Real.log (nthPrime i : ℝ) ^ (1 - γ))| ≤
        A * (Real.sqrt (nthPrime i : ℝ) * Real.log (nthPrime i : ℝ) ^ (-(1 - γ)))

/-- The literal logarithmic-rank mean and its error in (1.7), from the
separate prime-span estimates for the three sets of starting primes. -/
theorem eventually_fermatLogRankMean_sub_le (c γ : ℝ) (hc : 0 < c) (hγ : γ < 1)
    (hspan : ∃ A : ℝ, 0 < A ∧ ∀ᶠ X : ℝ in atTop, Nonempty (LogRankSpanDecomposition X c γ A)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
      |fermatRankMean X (fun i => fermatLogRank c γ (nthPrime i)) -
        c ^ 2 / 16 * Real.log X ^ (2 - 2 * γ)| ≤ C * (Real.log X ^ (1 - 2 * γ) + 1) := by
  obtain ⟨A, hA, hsource⟩ := hspan
  let a := 1 - γ
  let b := 2 * a
  let g : ℝ := 2 * (17 / 30 + 1 / 100) - 1
  let θ : ℝ := 77 / 260 - 1 / 100
  let Bt := 1 + (c + A) ^ 3 / 32 + A * (2 * c + A) / 16
  let Bv := c ^ 2 / 16 * (b * (1 + (2 : ℝ) ^ (b - 1)) * Real.log 2)
  let Bm := 1 + A ^ 2 / 16 * (2 : ℝ) ^ b + c ^ 2 / 16
  let Bx := 1 + A ^ 2 / 16 + c ^ 2 / 16
  let C := Bt + Bv + A * Bm + A * Bx
  have ha : 0 < a := by dsimp [a]; linarith
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hg : 0 < g := by dsimp [g]; norm_num
  have hdecay : g - θ ≤ 0 := by dsimp [g, θ]; norm_num
  have hlargeLog := Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ))
  have hpoly := (isLittleO_iff.mp (isLittleO_log_rpow_rpow_atTop b hg)) (show (0 : ℝ) < 1 by norm_num)
  refine ⟨C, by dsimp [C, Bt, Bv, Bm, Bx]; positivity, ?_⟩
  filter_upwards [hsource, eventually_primeStartIndices_card_lower, hlargeLog, hpoly,
    eventually_ge_atTop (3 : ℝ), eventually_one_le_fermatLogRank c γ hc,
    eventually_logRank_step_approximation c a A hc.le ha hA.le] with X hsourceX hmass hLX hpolyX hX hposRank hstep
  obtain ⟨S⟩ := hsourceX
  have hx : 0 < X := by linarith
  let L := Real.log X
  let Q := c ^ 2 / 16 * L ^ b
  let N : ℝ := (primeStartIndices X).card
  let rank (i : ℕ) := fermatLogRank c γ (nthPrime i)
  let T (i : ℕ) : ℝ := fermatStepsAtRank i (rank i)
  let d (i : ℕ) := primeSpan i (rank i)
  let G := primeStartIndices X \ (S.extreme ∪ S.moderate)
  have hL : 0 < L := by change 0 < Real.log X; linarith
  have hN : 0 < N := (div_pos hx (by positivity)).trans_le hmass
  have hLg : L ^ b ≤ X ^ g := by
    simpa only [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg hL.le b),
      Real.norm_of_nonneg (Real.rpow_nonneg hx.le g), L] using hpolyX
  have hXg : 1 ≤ X ^ g := Real.one_le_rpow (by linarith) hg.le
  have hLpow : 1 ≤ L ^ b := Real.one_le_rpow hLX hb
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have common (i : ℕ) (hi : i ∈ primeStartIndices X) :
      X < (nthPrime i : ℝ) ∧ (nthPrime i : ℝ) ≤ 2 * X ∧ 2 < nthPrime i ∧
      nthPrime i < nthPrime (i + rank i) ∧ 0 ≤ d i := by
    obtain ⟨hp, hpEnd⟩ := (mem_primeStartIndices_iff hx.le i).1 hi
    have hk : 1 ≤ rank i := hposRank (nthPrime i) hp.le
    have hlt : nthPrime i < nthPrime (i + rank i) :=
      Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega)
    exact ⟨hp, hpEnd, by exact_mod_cast (show 2 < (nthPrime i : ℝ) by linarith), hlt,
      primeSpan_nonneg i (rank i)⟩
  have Tupper (i : ℕ) (hi : i ∈ primeStartIndices X) :
      T i ≤ 1 + d i ^ 2 / (16 * (nthPrime i : ℝ)) := by
    exact (fermatStepCount_quadratic_bounds (p := nthPrime i) (Nat.prime_nth_prime _)
      (Nat.prime_nth_prime _) (common i hi).2.2.1 (common i hi).2.2.2.1).2
  have hTQ (i : ℕ) : |T i - Q| ≤ T i + Q :=
    (abs_sub (T i) Q).trans_eq (by rw [abs_of_nonneg (by dsimp [T]; positivity), abs_of_nonneg hQ])
  have ht (i : ℕ) (hi : i ∈ G) : |T i - Q| ≤ Bt + Bv * L ^ (b - 1) := by
    have hi' := (mem_sdiff.mp hi).1
    obtain ⟨hp, hpEnd, hp2, hpq, _⟩ := common i hi'
    have hlocal := hstep (nthPrime i) (nthPrime (i + rank i)) hp.le
      (Nat.prime_nth_prime _) (Nat.prime_nth_prime _) hp2 hpq (S.typical_span i hi)
    change |T i - c ^ 2 / 16 * Real.log (nthPrime i : ℝ) ^ b| ≤ Bt at hlocal
    calc
      _ ≤ |T i - c ^ 2 / 16 * Real.log (nthPrime i : ℝ) ^ b| +
          |c ^ 2 / 16 * Real.log (nthPrime i : ℝ) ^ b - Q| := abs_sub_le _ _ _
      _ ≤ _ := by
        apply add_le_add hlocal
        dsimp only [Q, Bv]
        rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ c ^ 2 / 16)]
        exact (mul_le_mul_of_nonneg_left (abs_dyadic_log_rpow_sub_le hb (by linarith) hp.le hpEnd)
          (by positivity)).trans_eq (by dsimp [L]; ring)
  have hm (i : ℕ) (hi : i ∈ S.moderate) : |T i - Q| ≤ Bm * L ^ b := by
    have hi' := S.moderate_subset hi
    obtain ⟨hp, hpEnd, _, _, hd⟩ := common i hi'
    let p : ℝ := nthPrime i
    let u := Real.sqrt p * Real.log p ^ a
    have hp0 : 0 < p := hx.trans hp
    have hlp : 0 < Real.log p := Real.log_pos (by dsimp [p]; linarith)
    have hlo : L ≤ Real.log p := Real.log_le_log hx hp.le
    have hloghi : Real.log p ≤ 2 * L := by
      have h := Real.log_le_log hp0 hpEnd
      rw [Real.log_mul (by norm_num) hx.ne'] at h
      have h' := Real.log_le_log (by norm_num : (0 : ℝ) < 2) (show 2 ≤ X by linarith)
      dsimp only [L] at *
      linarith
    have hpPow : Real.log p ^ b ≤ (2 : ℝ) ^ b * L ^ b :=
      (Real.rpow_le_rpow hlp.le hloghi hb).trans_eq (Real.mul_rpow (by norm_num) hL.le)
    have hu : u ^ 2 / p = Real.log p ^ b := by
      dsimp [u, b]
      rw [mul_pow, Real.sq_sqrt hp0.le, ← Real.rpow_two (Real.log p ^ a),
        ← Real.rpow_mul hlp.le, mul_comm a 2]
      field_simp
    have hstepBound : T i ≤ 1 + A ^ 2 / 16 * ((2 : ℝ) ^ b * L ^ b) := calc
      _ ≤ _ := Tupper i hi'
      _ ≤ 1 + (A * u) ^ 2 / (16 * p) := add_le_add_right
        (div_le_div_of_nonneg_right (pow_le_pow_left₀ hd (S.moderate_span i hi) 2) (by positivity)) 1
      _ = 1 + A ^ 2 / 16 * Real.log p ^ b := by rw [← hu]; ring
      _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_left hpPow (by positivity)) 1
    refine (hTQ i).trans ((add_le_add hstepBound (show Q ≤ Q from le_rfl)).trans ?_)
    calc
      _ ≤ L ^ b + A ^ 2 / 16 * ((2 : ℝ) ^ b * L ^ b) + Q :=
        add_le_add (add_le_add hLpow le_rfl) le_rfl
      _ = _ := by dsimp only [Bm, Q]; ring
  have he (i : ℕ) (hi : i ∈ S.extreme) : |T i - Q| ≤ Bx * X ^ g := by
    have hi' := S.extreme_subset hi
    obtain ⟨hp, _, _, _, hd⟩ := common i hi'
    have hT : T i ≤ 1 + A ^ 2 / 16 * X ^ g := calc
      _ ≤ _ := Tupper i hi'
      _ ≤ 1 + (A * X ^ (17 / 30 + 1 / 100 : ℝ)) ^ 2 / (16 * X) := by
        apply add_le_add_right
        exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ hd (S.extreme_span i hi) 2)
          (by positivity)).trans (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
            (mul_le_mul_of_nonneg_left hp.le (by norm_num)))
      _ = _ := by
        rw [mul_pow, ← Real.rpow_two (X ^ (17 / 30 + 1 / 100 : ℝ)), ← Real.rpow_mul hx.le]
        have hp' : X ^ ((17 / 30 + 1 / 100) * 2 : ℝ) / X = X ^ g := by
          dsimp [g]
          rw [Real.rpow_sub hx, Real.rpow_one, mul_comm (17 / 30 + 1 / 100 : ℝ) 2]
        rw [← hp']
        ring
    have hQ' : Q ≤ c ^ 2 / 16 * X ^ g := mul_le_mul_of_nonneg_left hLg (by positivity)
    refine (hTQ i).trans ((add_le_add hT hQ').trans ?_)
    calc
      _ ≤ X ^ g + A ^ 2 / 16 * X ^ g + c ^ 2 / 16 * X ^ g :=
        add_le_add (add_le_add hXg le_rfl) le_rfl
      _ = _ := by dsimp only [Bx]; ring
  have htsum : ∑ i ∈ G, |T i - Q| ≤ (Bt + Bv * L ^ (b - 1)) * N := calc
    _ ≤ ∑ _i ∈ G, (Bt + Bv * L ^ (b - 1)) := sum_le_sum ht
    _ = (G.card : ℝ) * (Bt + Bv * L ^ (b - 1)) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ N * (Bt + Bv * L ^ (b - 1)) := mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (card_le_card sdiff_subset)) (by dsimp [Bt, Bv]; positivity)
    _ = _ := by ring
  have hmsum : ∑ i ∈ S.moderate, |T i - Q| ≤ (A * Bm) * N := calc
    _ ≤ ∑ _i ∈ S.moderate, Bm * L ^ b := sum_le_sum hm
    _ = (S.moderate.card : ℝ) * (Bm * L ^ b) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (A / L ^ b * N) * (Bm * L ^ b) := mul_le_mul_of_nonneg_right S.moderate_count
      (by dsimp [Bm]; positivity)
    _ = _ := by field_simp
  have hesum : ∑ i ∈ S.extreme, |T i - Q| ≤ (A * Bx) * N := calc
    _ ≤ ∑ _i ∈ S.extreme, Bx * X ^ g := sum_le_sum he
    _ = (S.extreme.card : ℝ) * (Bx * X ^ g) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (A * X ^ (-θ) * N) * (Bx * X ^ g) := by
      apply mul_le_mul_of_nonneg_right _ (by dsimp [Bx]; positivity)
      rw [show -θ = (-77 / 260 + 1 / 100 : ℝ) by dsimp [θ]; ring]
      exact S.extreme_count
    _ = ((A * Bx) * N) * X ^ (g - θ) := by
      rw [show g - θ = (-θ) + g by ring, Real.rpow_add hx]; ring
    _ ≤ ((A * Bx) * N) * 1 := mul_le_mul_of_nonneg_left
      ((Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ X) hdecay).trans_eq (Real.rpow_zero X))
      (by dsimp [Bx]; positivity)
    _ = _ := mul_one _
  have hpart : ∑ i ∈ primeStartIndices X, |T i - Q| =
      (∑ i ∈ G, |T i - Q|) + (∑ i ∈ S.extreme, |T i - Q|) + (∑ i ∈ S.moderate, |T i - Q|) := by
    rw [← sum_sdiff (union_subset S.extreme_subset S.moderate_subset), sum_union S.disjoint]
    ring
  have hsum : ∑ i ∈ primeStartIndices X, |T i - Q| ≤ (C * (L ^ (b - 1) + 1)) * N := by
    rw [hpart]
    have htot := add_le_add (add_le_add htsum hesum) hmsum
    have hconst : Bt + A * Bm + A * Bx ≤ C := by
      dsimp only [C]
      linarith [show 0 ≤ Bv by dsimp [Bv]; positivity]
    have hvar : Bv ≤ C := by
      dsimp only [C]
      linarith [show 0 ≤ Bt + A * Bm + A * Bx by dsimp [Bt, Bm, Bx]; positivity]
    calc
      _ ≤ _ := htot
      _ = ((Bt + A * Bm + A * Bx) + Bv * L ^ (b - 1)) * N := by ring
      _ ≤ (C + C * L ^ (b - 1)) * N := mul_le_mul_of_nonneg_right
        (add_le_add hconst (mul_le_mul_of_nonneg_right hvar (by positivity))) hN.le
      _ = _ := by ring
  have hmean := abs_fermatRankMean_sub_le_of_sum rank hN hsum
  change _ ≤ C * (Real.log X ^ (1 - 2 * γ) + 1)
  simpa only [rank, Q, L, show b = 2 - 2 * γ by dsimp [b, a]; ring,
    show 2 - 2 * γ - 1 = 1 - 2 * γ by ring] using hmean

end FermatRank
