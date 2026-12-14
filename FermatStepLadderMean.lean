module
public import FermatStepLadderExceptionalWork
public import FermatRankFiniteMean
@[expose] public section

/-!
# The actual step-ladder means, including the boundary and uniform cap
-/

namespace FermatRank

open Filter Finset

/-- The logarithmic rule at exponent one is the literal step-ladder rank. -/
theorem fermatLogRank_one_eq (c : ℝ) (p : ℕ) (hp : 1 ≤ p) :
    fermatLogRank c 1 p = ⌊c * Real.sqrt (p : ℝ) / Real.log (p : ℝ)⌋₊ := by
  have hpR : (1 : ℝ) ≤ p := by exact_mod_cast hp
  rw [fermatLogRank, Real.rpow_neg (Real.log_nonneg hpR),
    Real.rpow_one, ← div_eq_mul_inv]

private theorem eventually_stepLadder_mean_between (hcount : SquareRootPrimeCountExceptions)
    (hdef : LongPrimeDeficitCount) (hsupply : StepLadderPrimeSupply)
    (c ε : ℝ) (hc : 0 < c) (hε : 0 < ε) (lo hi : ℕ)
    (hpoint : ∃ η : ℝ, 0 < η ∧ ∀ᶠ p : ℝ in atTop, ∀ i k : ℕ,
      (nthPrime i : ℝ) = p → 1 ≤ k → |primeSpan i k - c * Real.sqrt p| ≤ η * Real.sqrt p →
      lo ≤ fermatStepsAtRank i k ∧ fermatStepsAtRank i k ≤ hi) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
      (lo : ℝ) - C * X ^ (-4167 / 14012 + ε) ≤
        fermatRankMean X (fun i => fermatLogRank c 1 (nthPrime i)) ∧
      fermatRankMean X (fun i => fermatLogRank c 1 (nthPrime i)) ≤
        (hi : ℝ) + C * X ^ (-4167 / 14012 + ε) := by
  obtain ⟨η, hη, hlocal⟩ := hpoint
  obtain ⟨M, hM⟩ := eventually_atTop.mp hlocal
  obtain ⟨A, hA, hwork⟩ := eventually_stepLadder_exceptional_work hcount hdef hsupply c η ε hc hη hε
  refine ⟨((lo : ℝ) + 1) * A, by positivity, ?_⟩
  filter_upwards [hwork, eventually_primeStartIndices_card_lower,
    eventually_ge_atTop (max (2 : ℝ) M), eventually_one_le_fermatLogRank c 1 hc] with
    X hX hmass hXM hposRank
  obtain ⟨bad, hbSub, hbCount, hbWork, hgood⟩ := hX
  have hX2 : 2 ≤ X := (le_max_left _ _).trans hXM
  have hMX : M ≤ X := (le_max_right _ _).trans hXM
  have hx : 0 < X := by linarith
  have hl : 0 < Real.log X := Real.log_pos (by linarith)
  have hN : 0 < ((primeStartIndices X).card : ℝ) := (div_pos hx (by positivity)).trans_le hmass
  let r (i : ℕ) := fermatLogRank c 1 (nthPrime i)
  let e := X ^ (-4167 / 14012 + ε)
  have he : 0 ≤ e := by dsimp [e]; positivity
  have hgood' (i : ℕ) (hMem : i ∈ primeStartIndices X \ bad) :
      (lo : ℝ) ≤ (fermatStepsAtRank i (r i) : ℝ) ∧ (fermatStepsAtRank i (r i) : ℝ) ≤ hi := by
    have hp := ((mem_primeStartIndices_iff hx.le i).1 (mem_sdiff.mp hMem).1).1
    obtain ⟨hla, hha⟩ := hM (nthPrime i : ℝ) (hMX.trans hp.le) i (r i) rfl
      (hposRank (nthPrime i) hp.le) (hgood i hMem)
    exact ⟨by exact_mod_cast hla, by exact_mod_cast hha⟩
  obtain ⟨hlo, hhi⟩ := fermatRankMean_between_of_exceptional_work r bad hbSub hN
    (Nat.cast_nonneg lo) (Nat.cast_nonneg hi) hbCount hbWork hgood'
  change (lo : ℝ) - lo * (A * e) ≤ fermatRankMean X r at hlo
  change fermatRankMean X r ≤ (hi : ℝ) + A * e at hhi
  change (lo : ℝ) - ((lo : ℝ) + 1) * A * e ≤ fermatRankMean X r ∧
    fermatRankMean X r ≤ (hi : ℝ) + ((lo : ℝ) + 1) * A * e
  have hlow : (lo : ℝ) * (A * e) ≤ ((lo : ℝ) + 1) * A * e :=
    (mul_le_mul_of_nonneg_right (show (lo : ℝ) ≤ lo + 1 by linarith) (mul_nonneg hA.le he)).trans_eq
      (by ring)
  have hhigh : A * e ≤ ((lo : ℝ) + 1) * A * e := by
    have h := mul_le_mul_of_nonneg_right
      (show (1 : ℝ) ≤ (lo : ℝ) + 1 from le_add_of_nonneg_left (Nat.cast_nonneg lo)) (mul_nonneg hA.le he)
    simpa only [one_mul, mul_assoc] using h
  exact ⟨(sub_le_sub_left hlow _).trans hlo, hhi.trans (add_le_add le_rfl hhigh)⟩

/-- The actual untruncated step-ladder mean off the integer boundary, with
the literal exponent and the exact floor in the prescribed rank rule. -/
theorem eventually_fermatStepLadderMean_sub_le (hcount : SquareRootPrimeCountExceptions)
    (hdef : LongPrimeDeficitCount) (hsupply : StepLadderPrimeSupply)
    (c ε : ℝ) (hc : 0 < c) (hnoninteger : (⌊c ^ 2 / 16⌋₊ : ℝ) < c ^ 2 / 16) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
      |fermatRankMean X (fun i => fermatLogRank c 1 (nthPrime i)) -
        ((1 + ⌊c ^ 2 / 16⌋₊ : ℕ) : ℝ)| ≤ C * X ^ (-4167 / 14012 + ε) := by
  let m := 1 + ⌊c ^ 2 / 16⌋₊
  have hpoint : ∃ η : ℝ, 0 < η ∧ ∀ᶠ p : ℝ in atTop, ∀ i k : ℕ,
      (nthPrime i : ℝ) = p → 1 ≤ k → |primeSpan i k - c * Real.sqrt p| ≤ η * Real.sqrt p →
      m ≤ fermatStepsAtRank i k ∧ fermatStepsAtRank i k ≤ m := by
    obtain ⟨η, hη, h⟩ := eventually_fermatStepLadder_eq c hc hnoninteger
    refine ⟨η, hη, ?_⟩
    filter_upwards [h] with p hp i k hi hk herr
    exact ⟨(hp i k hi hk herr).ge, (hp i k hi hk herr).le⟩
  obtain ⟨C, hC, h⟩ := eventually_stepLadder_mean_between hcount hdef hsupply c ε hc hε m m hpoint
  refine ⟨C, hC, ?_⟩
  filter_upwards [h] with X hx
  exact abs_le.mpr ⟨by linarith only [hx.1], by linarith only [hx.2]⟩

/-- Both sides of the mean sandwich at a positive integer boundary. -/
theorem eventually_fermatStepLadderMean_boundary (hcount : SquareRootPrimeCountExceptions)
    (hdef : LongPrimeDeficitCount) (hsupply : StepLadderPrimeSupply)
    (c ε : ℝ) (hc : 0 < c) (hε : 0 < ε) (m : ℕ) (hm : 1 ≤ m) (hboundary : c ^ 2 / 16 = (m : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
      (m : ℝ) - C * X ^ (-4167 / 14012 + ε) ≤
        fermatRankMean X (fun i => fermatLogRank c 1 (nthPrime i)) ∧
      fermatRankMean X (fun i => fermatLogRank c 1 (nthPrime i)) ≤
        (m : ℝ) + 1 + C * X ^ (-4167 / 14012 + ε) := by
  have hpoint : ∃ η : ℝ, 0 < η ∧ ∀ᶠ p : ℝ in atTop, ∀ i k : ℕ,
      (nthPrime i : ℝ) = p → 1 ≤ k → |primeSpan i k - c * Real.sqrt p| ≤ η * Real.sqrt p →
      m ≤ fermatStepsAtRank i k ∧ fermatStepsAtRank i k ≤ m + 1 := by
    obtain ⟨η, hη, h⟩ := eventually_fermatStepLadder_boundary c hc m hm hboundary
    refine ⟨η, hη, ?_⟩
    filter_upwards [h] with p hp i k hi hk herr
    exact ⟨(hp i k hi hk herr).1, (hp i k hi hk herr).2.1⟩
  simpa only [Nat.cast_add, Nat.cast_one] using
    eventually_stepLadder_mean_between hcount hdef hsupply c ε hc hε m (m + 1) hpoint

/-- The same error bound holds uniformly over every rank rule capped by
`⌊(4-κ) √p/log p⌋`, by monotonicity of the actual step count. -/
theorem eventually_fermatRankMean_subcritical_le_stepLadder_rate
    (hcount : SquareRootPrimeCountExceptions) (hdef : LongPrimeDeficitCount)
    (hsupply : StepLadderPrimeSupply)
    (κ ε : ℝ) (hκ : 0 < κ) (hκ' : κ < 4) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, ∀ rank : ℕ → ℕ,
      (∀ i ∈ primeStartIndices X, 1 ≤ rank i ∧ rank i ≤ fermatLogRank (4 - κ) 1 (nthPrime i)) →
      1 ≤ fermatRankMean X rank ∧ fermatRankMean X rank ≤ 1 + C * X ^ (-4167 / 14012 + ε) := by
  let c := 4 - κ
  have hc : 0 < c := by dsimp [c]; linarith
  have hcs : c ^ 2 / 16 < 1 := by
    have hc4 : c < 4 := by dsimp [c]; linarith
    nlinarith only [mul_pos hc (show 0 < 4 - c by linarith), mul_pos (show 0 < 4 + c by linarith)
      (show 0 < 4 - c by linarith)]
  have hfloor : ⌊c ^ 2 / 16⌋₊ = 0 := by
    have h := (Nat.floor_lt (by positivity : 0 ≤ c ^ 2 / 16) (n := 1)).2 (by simpa using hcs)
    omega
  have hnon : (⌊c ^ 2 / 16⌋₊ : ℝ) < c ^ 2 / 16 := by rw [hfloor, Nat.cast_zero]; positivity
  obtain ⟨C, hC, h⟩ := eventually_fermatStepLadderMean_sub_le hcount hdef hsupply c ε hc hnon hε
  refine ⟨C, hC, ?_⟩
  filter_upwards [h, eventually_primeStartIndices_card_lower, eventually_ge_atTop (2 : ℝ)] with
    X hX hmass hX2 rank hr
  have hN : 0 < ((primeStartIndices X).card : ℝ) := (div_pos (by linarith)
    (by have := Real.log_pos (show 1 < X by linarith); positivity)).trans_le hmass
  refine ⟨one_le_fermatRankMean hX2 rank hN (fun i hi => (hr i hi).1), ?_⟩
  have hm := (abs_le.mp hX).2
  rw [hfloor, add_zero, Nat.cast_one] at hm
  exact (fermatRankMean_mono hX2 rank (fun i => fermatLogRank c 1 (nthPrime i)) hr).trans (by linarith)

end FermatRank
