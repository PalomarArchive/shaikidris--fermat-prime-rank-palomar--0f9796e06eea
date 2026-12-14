module
public import FermatStepLadderArithmetic
public import Mathlib.Order.Lattice.Nat
@[expose] public section

/-! # The parity-rounded prediction and the worst restart at a prime start -/

namespace FermatRank

open scoped Classical




/-- The actual midpoint of two odd factors has the parity encoded by
their product. -/
theorem midpoint_mod_two_eq_fermatCenterParity {p q : ℕ} (hp : p % 2 = 1) (hq : q % 2 = 1) :
    ((p + q) / 2) % 2 = fermatCenterParity (p * q) := by
  have hp4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
  have hq4 : q % 4 = 1 ∨ q % 4 = 3 := by omega
  unfold fermatCenterParity
  rw [Nat.mul_mod p q 4]
  rcases hp4 with hp4 | hp4 <;> rcases hq4 with hq4 | hq4 <;> rw [hp4, hq4] <;> norm_num <;> omega

/-- The half-open rounding interval is exact. Its included endpoint gives
the larger integer at a tie. -/
theorem roundFermatCenter_eq_iff {N a : ℕ} (ha : a % 2 = fermatCenterParity N) (z : ℝ) :
    roundFermatCenter N z = a ↔ -1 < (a : ℝ) - z ∧ (a : ℝ) - z ≤ 1 := by
  let b := a / 2
  have hab : a = fermatCenterParity N + 2 * b := by dsimp [b]; omega
  have habI : (a : ℤ) = (fermatCenterParity N : ℤ) + 2 * (b : ℤ) := by exact_mod_cast hab
  have habR : (a : ℝ) = (fermatCenterParity N : ℝ) + 2 * (b : ℝ) := by exact_mod_cast hab
  have heq : roundFermatCenter N z = a ↔ ⌊(z - fermatCenterParity N + 1) / 2⌋ = (b : ℤ) := by
    rw [roundFermatCenter, habI]
    constructor <;> intro h <;> omega
  rw [heq, Int.floor_eq_iff, Int.cast_natCast]
  constructor
  · rintro ⟨hl, hu⟩
    constructor <;> linarith
  · rintro ⟨hl, hu⟩
    constructor <;> linarith



/-- At an odd starting prime and a positive rank, any absolute prediction
error strictly below one yields the exact prescribed hit. -/
theorem fermatPredictionHit_of_abs_lt_one {i : ℕ} {c : ℝ} (hp : 2 < nthPrime i)
    (hk : 1 ≤ fermatPredictionRank i c)
    (h : |((nthPrime i + nthPrime (i + fermatPredictionRank i c) : ℕ) : ℝ) / 2 -
      fermatPredictedCenter (nthPrime i * nthPrime (i + fermatPredictionRank i c)) c| < 1) :
    fermatPredictionHit i c := by
  let p := nthPrime i
  let q := nthPrime (i + fermatPredictionRank i c)
  have hq : p < q := Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega)
  have hpo : p % 2 = 1 := (Nat.prime_nth_prime i).eq_two_or_odd.resolve_left (by omega : p ≠ 2)
  have hqo : q % 2 = 1 := (Nat.prime_nth_prime (i + fermatPredictionRank i c)).eq_two_or_odd.resolve_left
    (by change q ≠ 2; omega)
  have hpq : ((p + q) / 2) * 2 = p + q := by omega
  have hmid : (((p + q) / 2 : ℕ) : ℝ) = ((p : ℝ) + (q : ℝ)) / 2 := by
    have ht : (((p + q) / 2 : ℕ) : ℝ) * 2 = (p : ℝ) + q := by exact_mod_cast hpq
    linarith
  change roundFermatCenter (p * q) (fermatPredictedCenter (p * q) c) = ↑((p + q) / 2)
  apply (roundFermatCenter_eq_iff (midpoint_mod_two_eq_fermatCenterParity hpo hqo) _).2
  rw [hmid]
  push_cast at h
  obtain ⟨hl, hu⟩ := abs_lt.mp h
  exact ⟨hl, hu.le⟩





private theorem restartCosts_le_steps {S : ℝ} {i K : ℕ} (hp : 2 < nthPrime i)
    (hK : ∀ c, fermatRestartAdmissible S i c → fermatPredictionRank i c ≤ K)
    {b : ℕ} (hb : b ∈ fermatRestartCosts S i) : b ≤ fermatStepsAtRank i K := by
  rcases Set.mem_insert_iff.mp hb with rfl | ⟨c, hc, rfl⟩
  · exact Nat.zero_le _
  unfold fermatRestartCost
  split
  · exact Nat.zero_le _
  · exact fermatStepsAtRank_mono hp hc.2.2 (hK c hc)

/-- The common largest rank dominates every restart, without choosing
any representative coefficient for a rank. -/
theorem fermatRestartMax_le_steps {S : ℝ} {i K : ℕ} (hp : 2 < nthPrime i)
    (hK : ∀ c, fermatRestartAdmissible S i c → fermatPredictionRank i c ≤ K) :
    fermatRestartMax S i ≤ fermatStepsAtRank i K :=
  csSup_le (Set.insert_nonempty _ _) (fun _ hb => restartCosts_le_steps hp hK hb)

/-- If all coefficients hit, the supremum of restart work is zero. -/
theorem fermatRestartMax_eq_zero_of_forall_hit {S : ℝ} {i : ℕ}
    (h : ∀ c, fermatRestartAdmissible S i c → fermatPredictionHit i c) :
    fermatRestartMax S i = 0 := by
  apply Nat.eq_zero_of_le_zero
  unfold fermatRestartMax
  apply csSup_le (Set.insert_nonempty _ _)
  intro b hb
  rcases Set.mem_insert_iff.mp hb with rfl | ⟨c, hc, rfl⟩
  · exact le_rfl
  simp [fermatRestartCost, h c hc]

/-- Every actual restart cost is bounded by the supremum. -/
theorem fermatRestartCost_le_max {S : ℝ} {i K : ℕ} (hp : 2 < nthPrime i)
    (hK : ∀ c, fermatRestartAdmissible S i c → fermatPredictionRank i c ≤ K)
    {c : ℝ} (hc : fermatRestartAdmissible S i c) :
    fermatRestartCost i c ≤ fermatRestartMax S i := by
  exact le_csSup ⟨fermatStepsAtRank i K, fun _ hb => restartCosts_le_steps hp hK hb⟩
    (Set.mem_insert_of_mem _ ⟨c, hc, rfl⟩)

/-- At any positive moment order, the manuscript's supremum of powers
equals the power of the actual worst restart cost. -/
theorem sSup_fermatRestartCost_rpow_eq {S r : ℝ} {i K : ℕ}
    (hp : 2 < nthPrime i) (hr : 0 < r)
    (hK : ∀ c, fermatRestartAdmissible S i c → fermatPredictionRank i c ≤ K) :
    sSup (insert 0 {x : ℝ | ∃ c : ℝ, fermatRestartAdmissible S i c ∧
      (fermatRestartCost i c : ℝ) ^ r = x}) = (fermatRestartMax S i : ℝ) ^ r := by
  let costs : Set ℝ := insert 0 {x : ℝ | ∃ c : ℝ, fermatRestartAdmissible S i c ∧
    (fermatRestartCost i c : ℝ) ^ r = x}
  have hub (x : ℝ) (hx : x ∈ costs) : x ≤ (fermatRestartMax S i : ℝ) ^ r := by
    rcases Set.mem_insert_iff.mp hx with rfl | ⟨c, hc, rfl⟩
    · positivity
    · exact Real.rpow_le_rpow (Nat.cast_nonneg _)
        (Nat.cast_le.mpr (fermatRestartCost_le_max hp hK hc)) hr.le
  have hmax := Nat.sSup_mem (Set.insert_nonempty 0 {b : ℕ | ∃ c : ℝ,
    fermatRestartAdmissible S i c ∧ fermatRestartCost i c = b})
    ⟨fermatStepsAtRank i K, fun _ hb => restartCosts_le_steps hp hK hb⟩
  change fermatRestartMax S i ∈ fermatRestartCosts S i at hmax
  have hmem : (fermatRestartMax S i : ℝ) ^ r ∈ costs := by
    rcases Set.mem_insert_iff.mp hmax with hz | ⟨c, hc, he⟩
    · rw [hz, Nat.cast_zero, Real.zero_rpow hr.ne']
      exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ ⟨c, hc, by rw [he]⟩
  exact le_antisymm (csSup_le (Set.insert_nonempty _ _) hub) (le_csSup ⟨_, hub⟩ hmem)

end FermatRank
