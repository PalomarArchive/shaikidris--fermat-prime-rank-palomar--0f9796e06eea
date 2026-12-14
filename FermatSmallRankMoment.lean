module
public import FermatPrimeGapCharging
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
@[expose] public section

/-!
# Finite excess moments of small variable prime ranks

The two span ranges use different elementary gap thresholds. The proof
retains the true Fermat count and the actual dyadic starting primes.
-/

namespace FermatRank

open Finset


/-- A positive excess needs a span of length at least `4√X`. -/
theorem four_sqrt_le_span_of_excess {X : ℝ} (hX : 2 < X) {i k : ℕ}
    (hstart : X < (nthPrime i : ℝ)) (hk : 1 ≤ k) (hexcess : 0 < fermatRankExcess i k) :
    4 * Real.sqrt X ≤ primeSpan i k := by
  have hpq : nthPrime i < nthPrime (i + k) :=
    Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega)
  have hp2 : 2 < nthPrime i := by exact_mod_cast hX.trans hstart
  have hstep : ¬fermatStepCount (nthPrime i) (nthPrime (i + k)) ≤ 1 := by
    unfold fermatRankExcess at hexcess
    omega
  have hsq : (Real.sqrt (nthPrime i : ℝ) + 2) ^ 2 ≤ (nthPrime (i + k) : ℝ) := by
    have hbudget := (fermatStepCount_le_iff (p := nthPrime i) (q := nthPrime (i + k))
      (Nat.prime_nth_prime _) (Nat.prime_nth_prime _) hp2 hpq (Nat.le_refl 1))
    simpa using (not_lt.mp (fun hlt => hstep (hbudget.2 hlt)))
  have hpSq := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (nthPrime i))
  have hroot := Real.sqrt_le_sqrt hstart.le
  unfold primeSpan
  nlinarith only [hsq, hpSq, hroot]

/-- The exact floor identity bounds the excess by the squared span over `16X`. -/
theorem fermatRankExcess_le_span_sq {X : ℝ} (hX : 2 < X) {i k : ℕ}
    (hstart : X < (nthPrime i : ℝ)) (hk : 1 ≤ k) :
    (fermatRankExcess i k : ℝ) ≤ primeSpan i k ^ 2 / (16 * X) := by
  have hpq : nthPrime i < nthPrime (i + k) :=
    Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega)
  have hp2 : 2 < nthPrime i := by exact_mod_cast hX.trans hstart
  let p : ℝ := nthPrime i
  let q : ℝ := nthPrime (i + k)
  let a := Real.sqrt q - Real.sqrt p
  let b := Real.sqrt q + Real.sqrt p
  have hp : 0 ≤ p := Nat.cast_nonneg _
  have hq : 0 ≤ q := Nat.cast_nonneg _
  have hpa : p ≤ q := by
    dsimp [p, q]
    exact_mod_cast hpq.le
  have heq : (fermatRankExcess i k : ℝ) = (⌊a ^ 2 / 4⌋₊ : ℝ) := by
    unfold fermatRankExcess
    rw [fermatStepCount_eq (p := nthPrime i) (q := nthPrime (i + k))
      (Nat.prime_nth_prime _) (Nat.prime_nth_prime _) hp2 hpq]
    simp only [Nat.add_sub_cancel_left, a, p, q]
  have hab : primeSpan i k = a * b := by
    unfold primeSpan a b
    change q - p = _
    nlinarith only [Real.sq_sqrt hp, Real.sq_sqrt hq]
  have hpSqrt := Real.sq_sqrt hp
  have hbSqrt : 2 * Real.sqrt p ≤ b := by
    dsimp [b]
    linarith [Real.sqrt_le_sqrt hpa]
  have hbSq : 4 * X ≤ b ^ 2 := by
    have := pow_le_pow_left₀ (by positivity : 0 ≤ 2 * Real.sqrt p) hbSqrt 2
    change X < p at hstart
    nlinarith only [this, hpSqrt, hstart]
  calc
    _ ≤ a ^ 2 / 4 := by rw [heq]; exact Nat.floor_le (by positivity)
    _ ≤ _ := by
      apply (le_div_iff₀ (by linarith : 0 < 16 * X)).2
      rw [hab, mul_pow]
      nlinarith only [mul_nonneg (sq_nonneg a) (sub_nonneg.mpr hbSq)]

private theorem excess_rpow_le_spanFactor {X r B : ℝ} (hX : 2 < X) (hr : 1 ≤ r)
    {i k : ℕ} (hstart : X < (nthPrime i : ℝ)) (hk : 1 ≤ k) (hspan : primeSpan i k ≤ B) :
    (fermatRankExcess i k : ℝ) ^ r ≤
      (B ^ (2 * r - 1) / X ^ r) * primeSpan i k := by
  let Δ := primeSpan i k
  have hΔ : 0 ≤ Δ := primeSpan_nonneg i k
  have hXpos : 0 < X := by linarith
  have hle : (fermatRankExcess i k : ℝ) ≤ Δ ^ 2 / X :=
    (fermatRankExcess_le_span_sq hX hstart hk).trans (div_le_div_of_nonneg_left
      (sq_nonneg Δ) hXpos (by linarith))
  have hfactor : Δ ^ (2 * r) = Δ ^ (2 * r - 1) * Δ := by
    have hΔpos : 0 < Δ := by
      apply sub_pos.mpr
      exact_mod_cast (Nat.nth_strictMono Nat.infinite_setOfPred_prime (show i < i + k by omega))
    calc
      _ = Δ ^ ((2 * r - 1) + 1) := congrArg (fun t : ℝ => Δ ^ t) (by ring)
      _ = _ := by rw [Real.rpow_add hΔpos, Real.rpow_one]
  calc
    _ ≤ (Δ ^ 2 / X) ^ r := Real.rpow_le_rpow (Nat.cast_nonneg _) hle (by linarith)
    _ = Δ ^ (2 * r) / X ^ r := by rw [Real.div_rpow (sq_nonneg _) hXpos.le,
      Real.rpow_mul hΔ, Real.rpow_two]
    _ = (Δ ^ (2 * r - 1) / X ^ r) * Δ := by rw [hfactor]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (Real.rpow_le_rpow hΔ hspan (by linarith)) (by positivity)) hΔ

/-- The finite two-threshold moment bound on all prescribed prime starts.
`B` is any uniform span bound. Each factor comes from its own gap sum. -/
theorem sum_fermatRankExcess_rpow_le_two_gap_sums {X r B : ℝ} (hX : 2 < X) (hr : 1 ≤ r)
    (hB : 0 ≤ B)
    (rank : ℕ → ℕ) (K : ℕ) (hK : (K : ℝ) ≤ X ^ (1 / 20 : ℝ))
    (hrank : ∀ i ∈ primeStartIndices X, 1 ≤ rank i ∧ rank i ≤ K)
    (hspan : ∀ i ∈ primeStartIndices X, primeSpan i (rank i) ≤ B)
    (hendpoint : ∀ i ∈ primeStartIndices X, (nthPrime (i + rank i) : ℝ) ≤ 4 * X) :
    ∑ i ∈ primeStartIndices X, (fermatRankExcess i (rank i) : ℝ) ^ r ≤
      ((4 * K * Real.sqrt X) ^ (2 * r - 1) / X ^ r) *
        (2 * K * primeGapLengthSum (primeStartIndices X ∪ primeStartIndices (2 * X))
          (2 * X ^ (9 / 20 : ℝ))) +
      (B ^ (2 * r - 1) / X ^ r) *
        (2 * K * primeGapLengthSum (primeStartIndices X ∪ primeStartIndices (2 * X))
          (2 * Real.sqrt X)) := by
  let starts := primeStartIndices X
  let gaps := starts ∪ primeStartIndices (2 * X)
  let Δ (i : ℕ) := primeSpan i (rank i)
  let excess (i : ℕ) := fermatRankExcess i (rank i)
  let cost (i : ℕ) := (excess i : ℝ) ^ r
  let bound := 4 * (K : ℝ) * Real.sqrt X
  let active := starts.filter (fun i => 0 < excess i)
  let short := active.filter (fun i => Δ i < bound)
  let long := active.filter (fun i => ¬Δ i < bound)
  have hXpos : 0 < X := by linarith
  have hstart {i : ℕ} (hi : i ∈ active) : i ∈ starts := (mem_filter.mp hi).1
  have hleft {i : ℕ} (hi : i ∈ active) : X < (nthPrime i : ℝ) :=
    ((mem_primeStartIndices_iff hXpos.le i).1 (hstart hi)).1
  have hsplit : (∑ i ∈ starts, cost i) = (∑ i ∈ short, cost i) + ∑ i ∈ long, cost i := by
    rw [show (∑ i ∈ short, cost i) + (∑ i ∈ long, cost i) = ∑ i ∈ active, cost i from
      sum_filter_add_sum_filter_not active (fun i => Δ i < bound) cost]
    symm
    apply sum_subset (filter_subset _ _)
    intro i hi hnot
    have hzero : excess i = 0 := by simpa [active, hi] using hnot
    simp [cost, hzero, Real.zero_rpow (by linarith : r ≠ 0)]
  have hcharge (s : Finset ℕ) (hs : s ⊆ active) (threshold cap : ℝ)
      (hthreshold : 0 ≤ threshold) (hcap : 0 ≤ cap)
      (hcapSpan : ∀ i ∈ s, Δ i ≤ cap)
      (hthresholdSpan : ∀ i ∈ s, 2 * (rank i : ℝ) * threshold ≤ Δ i) :
      ∑ i ∈ s, cost i ≤ (cap ^ (2 * r - 1) / X ^ r) *
        (2 * K * primeGapLengthSum gaps threshold) := by
    calc
      _ ≤ ∑ i ∈ s, (cap ^ (2 * r - 1) / X ^ r) * Δ i := sum_le_sum (fun i hi =>
        excess_rpow_le_spanFactor hX hr (hleft (hs hi)) (hrank i (hstart (hs hi))).1 (hcapSpan i hi))
      _ = (cap ^ (2 * r - 1) / X ^ r) * ∑ i ∈ s, Δ i := (mul_sum ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (sum_primeSpan_le_gapLength s gaps rank K threshold hthreshold
          (fun i hi => (hrank i (hstart (hs hi))).2)
          (fun i hi => span_gaps_subset_two_blocks hXpos.le i (rank i)
            (hleft (hs hi)) (hendpoint i (hstart (hs hi)))) hthresholdSpan) (by positivity)
  have hshort := hcharge short (filter_subset _ _) (2 * X ^ (9 / 20 : ℝ)) bound
    (by positivity) (by positivity) (fun i hi => (mem_filter.mp hi).2.le) (by
      intro i hi
      have ha := (mem_filter.mp hi).1
      have hk := hrank i (hstart ha)
      have hkR : (rank i : ℝ) ≤ X ^ (1 / 20 : ℝ) :=
        (show (rank i : ℝ) ≤ K by exact_mod_cast hk.2).trans hK
      have hmult := mul_le_mul_of_nonneg_right hkR
        (Real.rpow_nonneg hXpos.le (9 / 20 : ℝ))
      rw [← Real.rpow_add hXpos, show (1 / 20 + 9 / 20 : ℝ) = 1 / 2 by norm_num,
        ← Real.sqrt_eq_rpow] at hmult
      have hpositive := (mem_filter.mp ha).2
      have hfour := four_sqrt_le_span_of_excess hX (hleft ha) hk.1 hpositive
      change 2 * (rank i : ℝ) * (2 * X ^ (9 / 20 : ℝ)) ≤ primeSpan i (rank i)
      nlinarith only [hmult, hfour])
  have hlong := hcharge long (filter_subset _ _) (2 * Real.sqrt X) B
    (by positivity) hB (fun i hi => hspan i (hstart (mem_filter.mp hi).1)) (by
      intro i hi
      have ha := (mem_filter.mp hi).1
      have hk : (rank i : ℝ) ≤ K := by exact_mod_cast (hrank i (hstart ha)).2
      have hmult := mul_le_mul_of_nonneg_right hk (Real.sqrt_nonneg X)
      have hlarge : bound ≤ Δ i := not_lt.mp (mem_filter.mp hi).2
      dsimp [bound, Δ] at hlarge
      change 2 * (rank i : ℝ) * (2 * Real.sqrt X) ≤ primeSpan i (rank i)
      nlinarith only [hmult, hlarge])
  change (∑ i ∈ starts, cost i) ≤ _
  rw [hsplit]
  exact add_le_add hshort hlong

end FermatRank
