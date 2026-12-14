module
public import FermatStepLadderArithmetic
@[expose] public section

/-!
# Prime-count inputs and the typical step-ladder spans

Only a fixed relative tolerance at the square-root scale is required to
locate the two step thresholds. The rank floor is handled explicitly.
-/

namespace FermatRank

open Filter Asymptotics Finset

/-- The number of prime starts with a square-root-scale count discrepancy.
This is the fixed-tolerance consequence of the variable-length estimate. -/
def SquareRootPrimeCountExceptions : Prop :=
  ∀ H δ ε : ℝ, 0 < H → 0 < δ → 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
    ∃ bad : Finset ℕ, bad ⊆ primeStartIndices X ∧ (bad.card : ℝ) ≤ C * X ^ (9845 / 14012 + ε) ∧
      ∀ i ∈ primeStartIndices X \ bad, ∀ y : ℝ, 0 ≤ y → y ≤ H * Real.sqrt X →
        |(primeSuccessorCount (nthPrime i) y : ℝ) - y / Real.log (nthPrime i)| ≤
          δ * Real.sqrt X / Real.log X

/-- The floor in a logarithmic-rank rule is eventually a positive rank. -/
theorem eventually_one_le_fermatLogRank (c γ : ℝ) (hc : 0 < c) :
    ∀ᶠ x : ℝ in atTop, ∀ p : ℕ, x ≤ (p : ℝ) → 1 ≤ fermatLogRank c γ p := by
  have hv := (isLittleO_iff.mp (isLittleO_log_rpow_rpow_atTop γ (by norm_num : (0 : ℝ) < 1 / 2))) hc
  obtain ⟨B, hB⟩ := eventually_atTop.mp hv
  filter_upwards [eventually_ge_atTop (max B (2 : ℝ))] with x hx p hp
  have hp2 : 2 ≤ (p : ℝ) := (le_max_right _ _).trans (hx.trans hp)
  have hl : 0 < Real.log (p : ℝ) := Real.log_pos (by linarith)
  have hsize := hB (p : ℝ) ((le_max_left _ _).trans (hx.trans hp))
  have hsize' : Real.log (p : ℝ) ^ γ ≤ c * Real.sqrt (p : ℝ) := by
    simpa only [Real.norm_of_nonneg (Real.rpow_nonneg hl.le γ),
      ← Real.sqrt_eq_rpow, Real.norm_of_nonneg (Real.sqrt_nonneg (p : ℝ))] using hsize
  apply Nat.le_floor
  rw [Nat.cast_one, Real.rpow_neg hl.le, ← div_eq_mul_inv]
  exact (one_le_div (Real.rpow_pos_of_pos hl γ)).2 hsize'

/-- Fixed-tolerance counts give square-root spans outside the same number
of exceptional starts, with no additional distribution input. -/
theorem eventually_stepLadder_typical_spans (hcount : SquareRootPrimeCountExceptions)
    (c η ε : ℝ) (hc : 0 < c) (hη : 0 < η) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
      ∃ bad : Finset ℕ, bad ⊆ primeStartIndices X ∧ (bad.card : ℝ) ≤ C * X ^ (9845 / 14012 + ε) ∧
        ∀ i ∈ primeStartIndices X \ bad,
          |primeSpan i (fermatLogRank c 1 (nthPrime i)) - c * Real.sqrt (nthPrime i : ℝ)| ≤
            η * Real.sqrt (nthPrime i : ℝ) := by
  let δ := η / 16
  let H := 2 * (c + η)
  obtain ⟨C, hC, h⟩ := hcount H δ ε (by dsimp [H]; positivity) (by dsimp [δ]; positivity) hε
  have hlog := (isLittleO_iff.mp (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)))
    (show 0 < η / 2 by positivity)
  obtain ⟨B, hB⟩ := eventually_atTop.mp hlog
  refine ⟨C, hC, ?_⟩
  filter_upwards [h, eventually_ge_atTop (max B (2 : ℝ))] with X hX hXB
  obtain ⟨bad, hbSub, hbCard, hb⟩ := hX
  refine ⟨bad, hbSub, hbCard, ?_⟩
  intro i hi
  have hX2 : 2 ≤ X := (le_max_right _ _).trans hXB
  have hx : 0 < X := by linarith
  obtain ⟨hpStart, hpEnd⟩ := (mem_primeStartIndices_iff hx.le i).1 (mem_sdiff.mp hi).1
  let p := nthPrime i
  let k := fermatLogRank c 1 p
  let L := Real.log X
  let lp := Real.log (p : ℝ)
  let s := Real.sqrt (p : ℝ)
  let m := (k : ℝ) * lp
  let r := (η / 2) * s
  let e := δ * Real.sqrt X / L
  have hL : 0 < L := Real.log_pos (by linarith)
  have hlp : L ≤ lp := Real.log_le_log hx hpStart.le
  have hlp0 : 0 < lp := hL.trans_le hlp
  have hs : 0 < s := Real.sqrt_pos.mpr (hx.trans hpStart)
  have hr : 0 < r := by dsimp [r]; positivity
  have hm : 0 ≤ m := mul_nonneg (Nat.cast_nonneg _) hlp0.le
  have hlp2 : lp ≤ 2 * L := by
    have hu := Real.log_le_log (hx.trans hpStart) hpEnd
    rw [Real.log_mul (by norm_num) hx.ne'] at hu
    have hu2 := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hX2
    change lp ≤ Real.log 2 + L at hu
    change Real.log 2 ≤ L at hu2
    linarith
  have hfloor : (k : ℝ) ≤ c * s / lp := by
    dsimp [k, fermatLogRank, s, lp]
    rw [Real.rpow_neg (show 0 ≤ Real.log (p : ℝ) from hlp0.le), Real.rpow_one, ← div_eq_mul_inv]
    exact Nat.floor_le (by positivity)
  have hfloor' : c * s / lp < (k : ℝ) + 1 := by
    dsimp [k, fermatLogRank, s, lp]
    rw [Real.rpow_neg (show 0 ≤ Real.log (p : ℝ) from hlp0.le), Real.rpow_one, ← div_eq_mul_inv]
    exact Nat.lt_floor_add_one _
  have hmCap : m ≤ c * s := (le_div_iff₀ hlp0).1 hfloor
  have hmErr : |m - c * s| ≤ r := by
    have ht := hB (p : ℝ) ((le_max_left _ _).trans (hXB.trans hpStart.le))
    have hlogp : lp ≤ r := by
      change Real.log (p : ℝ) ≤ (η / 2) * Real.sqrt (p : ℝ)
      simpa only [Real.norm_of_nonneg (show 0 ≤ Real.log (p : ℝ) from hlp0.le),
        ← Real.sqrt_eq_rpow, Real.norm_of_nonneg (Real.sqrt_nonneg (p : ℝ))] using ht
    have hfloorR := (div_lt_iff₀ hlp0).1 hfloor'
    rw [abs_of_nonpos (sub_nonpos.mpr hmCap), neg_sub]
    dsimp only [m]
    nlinarith only [hfloorR, hlogp]
  have hsX : Real.sqrt X ≤ s := Real.sqrt_le_sqrt hpStart.le
  have hs2X : s ≤ 2 * Real.sqrt X := by
    apply (Real.sqrt_le_sqrt hpEnd).trans
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_right
      (by nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg (2 : ℝ)])
      (Real.sqrt_nonneg X)
  have hyCap : m + r ≤ H * Real.sqrt X := by
    dsimp [r, H]
    nlinarith only [hmCap, mul_le_mul_of_nonneg_left hs2X (show 0 ≤ c + η / 2 by positivity),
      mul_nonneg hη.le (Real.sqrt_nonneg X)]
  have heR : e < r / lp := by
    have hmul := mul_le_mul_of_nonneg_left hlp2 (show 0 ≤ e by dsimp [e, δ]; positivity)
    have hle : e * lp ≤ (η / 8) * Real.sqrt X := calc
      _ ≤ e * (2 * L) := hmul
      _ = _ := by dsimp [e, δ]; field_simp; ring
    apply (lt_div_iff₀ hlp0).2
    have hsX' := mul_le_mul_of_nonneg_left hsX (show 0 ≤ η / 8 by positivity)
    dsimp [r]
    nlinarith only [hle, hsX', mul_pos hη hs]
  have hmdiv : m / lp = k := by dsimp [m]; field_simp
  have hlow (hlow : 0 ≤ m - r) : primeSuccessorCount p (m - r) < k := by
    have hh := (abs_le.mp (hb i hi (m - r) hlow (by linarith))).2
    change (primeSuccessorCount p (m - r) : ℝ) - (m - r) / lp ≤ e at hh
    rw [sub_div, hmdiv] at hh
    exact_mod_cast (show (primeSuccessorCount p (m - r) : ℝ) < (k : ℝ) by linarith)
  have hhigh : k ≤ primeSuccessorCount p (m + r) := by
    have hh := (abs_le.mp (hb i hi (m + r) (add_nonneg hm hr.le) hyCap)).1
    change -e ≤ (primeSuccessorCount p (m + r) : ℝ) - (m + r) / lp at hh
    rw [add_div, hmdiv] at hh
    exact_mod_cast (show (k : ℝ) ≤ (primeSuccessorCount p (m + r) : ℝ) by linarith)
  calc
    _ ≤ |primeSpan i k - m| + |m - c * s| := abs_sub_le _ _ _
    _ ≤ r + r := add_le_add (abs_primeSpan_sub_le_of_count_bracket i k m r hm hr.le hlow hhigh) hmErr
    _ = _ := by dsimp [r, s]; ring

end FermatRank
