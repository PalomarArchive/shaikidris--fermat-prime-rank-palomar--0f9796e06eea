module
public import FermatPrimeSuccessorCount
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
@[expose] public section

/-!
# Exact Fermat step-ladder cutoffs

The lower and upper step thresholds use the exact parity-compatible count.
The two possible values at a boundary are distinguished by the exact span.
-/

namespace FermatRank

open Filter



/-- At positive ranks the exact step count is at least one. -/
theorem one_le_fermatStepsAtRank {i k : ℕ} (hp : 2 < nthPrime i) (hk : 1 ≤ k) :
    1 ≤ fermatStepsAtRank i k := by
  unfold fermatStepsAtRank
  rw [fermatStepCount_eq (p := nthPrime i) (q := nthPrime (i + k))
    (Nat.prime_nth_prime _) (Nat.prime_nth_prime _) hp
    (Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega))]
  omega

/-- The exact budget criterion in the span coordinate. -/
theorem fermatStepsAtRank_le_iff_span {i k t : ℕ} (hp : 2 < nthPrime i) (hk : 1 ≤ k)
    (ht : 1 ≤ t) :
    fermatStepsAtRank i k ≤ t ↔
      primeSpan i k < 4 * Real.sqrt (nthPrime i : ℝ) * Real.sqrt (t : ℝ) + 4 * t := by
  unfold fermatStepsAtRank
  rw [fermatStepCount_le_iff (p := nthPrime i) (q := nthPrime (i + k))
    (Nat.prime_nth_prime _) (Nat.prime_nth_prime _) hp
    (Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega)) ht]
  have heq : (Real.sqrt (nthPrime i : ℝ) + 2 * Real.sqrt (t : ℝ)) ^ 2 =
      (nthPrime i : ℝ) + (4 * Real.sqrt (nthPrime i : ℝ) * Real.sqrt (t : ℝ) + 4 * t) := by
    nlinarith only [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (nthPrime i)),
      Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) t)]
  rw [heq]
  exact (sub_lt_iff_lt_add').symm

/-- Increasing a positive rank can only increase the step count. -/
theorem fermatStepsAtRank_mono {i k l : ℕ} (hp : 2 < nthPrime i) (hk : 1 ≤ k) (hkl : k ≤ l) :
    fermatStepsAtRank i k ≤ fermatStepsAtRank i l := by
  apply (fermatStepsAtRank_le_iff_span hp hk (one_le_fermatStepsAtRank hp (hk.trans hkl))).2
  have hspan : primeSpan i k ≤ primeSpan i l := sub_le_sub_right (by
    exact_mod_cast (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (Nat.add_le_add_left hkl i)) _
  exact hspan.trans_lt ((fermatStepsAtRank_le_iff_span hp (hk.trans hkl)
    (one_le_fermatStepsAtRank hp (hk.trans hkl))).1 le_rfl)

private theorem le_steps_of_lower_span {i k n : ℕ} (hp : 2 < nthPrime i) (hk : 1 ≤ k)
    (hlower : ∀ t : ℕ, n = t + 1 → 1 ≤ t →
       4 * Real.sqrt (nthPrime i : ℝ) * Real.sqrt (t : ℝ) + 4 * t ≤ primeSpan i k) :
    n ≤ fermatStepsAtRank i k := by
  cases n with
  | zero => exact Nat.zero_le _
  | succ t =>
    by_cases ht : 1 ≤ t
    · have hnot : ¬fermatStepsAtRank i k ≤ t := by
        intro hle
        exact not_lt_of_ge (hlower t rfl ht) ((fermatStepsAtRank_le_iff_span hp hk ht).1 hle)
      omega
    · have := one_le_fermatStepsAtRank hp hk
      omega

/-- Strict inequalities against the two limiting thresholds give a stable
integer interval for the actual step count on sufficiently large primes. -/
theorem eventually_fermatStepLadder_interval (lo hi : ℕ) (hhi : 1 ≤ hi) (c : ℝ)
    (hcUpper : c < 4 * Real.sqrt (hi : ℝ))
    (hcLower : ∀ t : ℕ, lo = t + 1 → 1 ≤ t → 4 * Real.sqrt (t : ℝ) < c) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ p : ℝ in atTop, ∀ i k : ℕ,
      (nthPrime i : ℝ) = p → 1 ≤ k →
      |primeSpan i k - c * Real.sqrt p| ≤ η * Real.sqrt p →
      lo ≤ fermatStepsAtRank i k ∧ fermatStepsAtRank i k ≤ hi := by
  let t := lo - 1
  let ηU := (4 * Real.sqrt (hi : ℝ) - c) / 2
  let ηL := if 1 ≤ t then (c - 4 * Real.sqrt (t : ℝ)) / 4 else 1
  let η := min ηU ηL
  have hηU : 0 < ηU := by dsimp [ηU]; linarith
  have hηL : 0 < ηL := by
    dsimp only [ηL]
    split
    · rename_i ht
      have htEq : lo = t + 1 := by dsimp [t] at *; omega
      linarith [hcLower t htEq ht]
    · norm_num
  have hη : 0 < η := lt_min hηU hηL
  refine ⟨η, hη, ?_⟩
  have hlarge : ∀ᶠ p : ℝ in atTop, 4 * (t : ℝ) / η ≤ Real.sqrt p :=
    Real.tendsto_sqrt_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [eventually_ge_atTop (3 : ℝ), hlarge] with p hp hpLarge i k hpi hk herr
  have hp2 : 2 < nthPrime i := by exact_mod_cast (show 2 < (nthPrime i : ℝ) by linarith)
  have hsqrt : 0 < Real.sqrt p := Real.sqrt_pos.mpr (by linarith)
  have hUpper : fermatStepsAtRank i k ≤ hi := by
    apply (fermatStepsAtRank_le_iff_span hp2 hk hhi).2
    rw [hpi]
    have hηcap : η ≤ ηU := min_le_left _ _
    have hηgap : c + η < 4 * Real.sqrt (hi : ℝ) := by dsimp [ηU] at hηcap; linarith
    have hlt := mul_lt_mul_of_pos_right hηgap hsqrt
    have hspan := (abs_le.mp herr).2
    nlinarith only [hlt, hspan, Nat.cast_nonneg (α := ℝ) hi]
  refine ⟨le_steps_of_lower_span hp2 hk (fun j hj hjpos => ?_), hUpper⟩
  have hEq : j = t := by dsimp [t]; omega
  subst j
  rw [hpi]
  have hηcap : η ≤ ηL := min_le_right _ _
  have hηgap : 4 * Real.sqrt (t : ℝ) + 2 * η ≤ c := by
    simp only [ηL, ite_eq_left hjpos] at hηcap
    have h := hcLower t hj hjpos
    linarith
  have hbig : 4 * (t : ℝ) ≤ η * Real.sqrt p := by
    have := (div_le_iff₀ hη).1 hpLarge
    nlinarith only [this]
  have hmul := mul_le_mul_of_nonneg_right hηgap hsqrt.le
  have hspan := (abs_le.mp herr).1
  nlinarith only [hbig, hmul, hspan]

/-- Away from an integer boundary, the actual step count is locally stable
at `1 + ⌊c²/16⌋` under a fixed relative span tolerance. -/
theorem eventually_fermatStepLadder_eq (c : ℝ) (hc : 0 < c)
    (hnoninteger : (⌊c ^ 2 / 16⌋₊ : ℝ) < c ^ 2 / 16) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ p : ℝ in atTop, ∀ i k : ℕ,
      (nthPrime i : ℝ) = p → 1 ≤ k →
      |primeSpan i k - c * Real.sqrt p| ≤ η * Real.sqrt p →
        fermatStepsAtRank i k = 1 + ⌊c ^ 2 / 16⌋₊ := by
  let m := ⌊c ^ 2 / 16⌋₊
  have hUpper : c < 4 * Real.sqrt ((m + 1 : ℕ) : ℝ) := by
    have h : c ^ 2 / 16 < ((m + 1 : ℕ) : ℝ) := by
      simpa only [m, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (c ^ 2 / 16)
    have hs := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (m + 1))
    by_contra! hnot
    have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ 4 * Real.sqrt ((m + 1 : ℕ) : ℝ)) hnot 2
    nlinarith only [hsq, hs, h]
  have hLower (t : ℕ) (ht : m + 1 = t + 1) (_ : 1 ≤ t) : 4 * Real.sqrt (t : ℝ) < c := by
    have hEq : t = m := by omega
    rw [hEq]
    have hs := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) m)
    have hn := Real.sqrt_nonneg (m : ℝ)
    change (m : ℝ) < c ^ 2 / 16 at hnoninteger
    nlinarith
  obtain ⟨η, hη, h⟩ := eventually_fermatStepLadder_interval (m + 1) (m + 1) (by omega) c hUpper hLower
  refine ⟨η, hη, ?_⟩
  filter_upwards [h] with p hp i k hi hk he
  have := hp i k hi hk he
  omega

/-- At the integer boundary the actual step count lies on either side of
the jump. The exact budget test distinguishes the two values. -/
theorem eventually_fermatStepLadder_boundary (c : ℝ) (hc : 0 < c) (m : ℕ) (hm : 1 ≤ m)
    (hboundary : c ^ 2 / 16 = (m : ℝ)) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ p : ℝ in atTop, ∀ i k : ℕ,
      (nthPrime i : ℝ) = p → 1 ≤ k → |primeSpan i k - c * Real.sqrt p| ≤ η * Real.sqrt p →
      m ≤ fermatStepsAtRank i k ∧ fermatStepsAtRank i k ≤ m + 1 ∧
      (fermatStepsAtRank i k = m ↔ primeSpan i k < 4 * Real.sqrt p * Real.sqrt (m : ℝ) + 4 * m) := by
  have hUpper : c < 4 * Real.sqrt ((m + 1 : ℕ) : ℝ) := by
    have hs := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (m + 1))
    by_contra! hnot
    have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ 4 * Real.sqrt ((m + 1 : ℕ) : ℝ)) hnot 2
    have hstep : (m : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self m
    nlinarith only [hsq, hs, hstep, hboundary]
  have hLower (t : ℕ) (ht : m = t + 1) (_ : 1 ≤ t) : 4 * Real.sqrt (t : ℝ) < c := by
    have hs := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) t)
    have hn := Real.sqrt_nonneg (t : ℝ)
    have htR : (m : ℝ) = (t : ℝ) + 1 := by exact_mod_cast ht
    nlinarith
  obtain ⟨η, hη, h⟩ := eventually_fermatStepLadder_interval m (m + 1) (by omega) c hUpper hLower
  refine ⟨η, hη, ?_⟩
  filter_upwards [h, eventually_ge_atTop (3 : ℝ)] with p hp hp3 i k hi hk herr
  obtain ⟨hlo, hu⟩ := hp i k hi hk herr
  have hp2 : 2 < nthPrime i := by exact_mod_cast (show 2 < (nthPrime i : ℝ) by linarith)
  refine ⟨hlo, hu, ?_⟩
  rw [show fermatStepsAtRank i k = m ↔ fermatStepsAtRank i k ≤ m by omega,
    fermatStepsAtRank_le_iff_span hp2 hk hm, hi]

end FermatRank
