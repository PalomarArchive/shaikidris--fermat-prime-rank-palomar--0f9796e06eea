module
public import FermatSpanOverlap
public import FermatStepLadderArithmetic
@[expose] public section

/-!
# Charging starts above the first step to short prime deficits

A rank below the first-step scale gives a fixed positive prime-count deficit
on a whole block of starts whenever its actual cost exceeds one.
-/

namespace FermatRank

open Filter Finset

/-- Integer starts with a one-sided square-root-scale count defect at
some real test length at most `H √X`. -/
noncomputable def fermatShortDeficitStarts (X H δ : ℝ) : Finset ℕ := by
  classical
  exact (Ioc ⌊X⌋₊ ⌊3 * X⌋₊).filter fun n => ∃ y : ℝ,
    0 ≤ y ∧ y ≤ H * Real.sqrt X ∧ (primeSuccessorCount n y : ℝ) ≤
      y / Real.log n - δ * Real.sqrt X / Real.log X

/-- Fixed-tolerance counts of defective integer starts. Only the one-sided
version at fixed multiples of the square-root scale is used. -/
def ShortPrimeDeficitCount : Prop :=
  ∀ H δ ε : ℝ, 0 < H → 0 < δ → 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
    ((fermatShortDeficitStarts X H δ).card : ℝ) ≤ C * X ^ (9845 / 14012 + ε)

/-- Finite charging of actual starts whose Fermat count exceeds one.
The rank cap controls overlap and the coefficient margin supplies the deficit. -/
theorem card_firstStepMiss_mul_width_le_deficit {X κ : ℝ} (hX : 3 ≤ X) (hκ : 0 < κ)
    (hκ' : κ < 4) (hlog : Real.log 3 ≤ κ / 16 * Real.log X)
    (rank : ℕ → ℕ) (K : ℕ)
    (hrank : ∀ i ∈ primeStartIndices X, 1 ≤ rank i ∧ rank i ≤ K ∧
      (rank i : ℝ) ≤ (4 - κ) * Real.sqrt (nthPrime i : ℝ) / Real.log (nthPrime i : ℝ)) :
    ((primeStartIndices X).filter (fun i => 1 < fermatStepsAtRank i (rank i))).card *
      ⌊κ * Real.sqrt X / 8⌋₊ ≤ K * (fermatShortDeficitStarts X 8 (κ / 8)).card := by
  classical
  let S := (primeStartIndices X).filter (fun i => 1 < fermatStepsAtRank i (rank i))
  let w := ⌊κ * Real.sqrt X / 8⌋₊
  have hx : 0 < X := by linarith
  have hL : 0 < Real.log X := Real.log_pos (by linarith)
  have hP : 0 < Real.sqrt X := Real.sqrt_pos.mpr hx
  have hw : (w : ℝ) ≤ κ * Real.sqrt X / 8 := Nat.floor_le (by positivity)
  apply card_mul_width_le_of_span_charge S (fermatShortDeficitStarts X 8 (κ / 8)) rank K w
    (fun i hi => (hrank i (mem_filter.mp hi).1).2.1)
  intro i hi n hn
  obtain ⟨hstart, hmiss⟩ := mem_filter.mp hi
  obtain ⟨hpl, hpr⟩ := (mem_primeStartIndices_iff hx.le i).1 hstart
  obtain ⟨hpn, hnr⟩ := mem_Ico.mp hn
  obtain ⟨hk, _, hkBound⟩ := hrank i hstart
  let p := nthPrime i
  let y := (4 - κ / 2) * Real.sqrt (p : ℝ)
  have hp0 : 0 < (p : ℝ) := hx.trans hpl
  have hp2 : 2 < p := by exact_mod_cast (show (2 : ℝ) < (p : ℝ) by linarith)
  have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos (by linarith)
  have hn0 : 0 < (n : ℝ) := hp0.trans_le (Nat.cast_le.mpr hpn)
  have hnl : X < (n : ℝ) := hpl.trans_le (Nat.cast_le.mpr hpn)
  have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  have hy : 0 ≤ y := mul_nonneg (by linarith) (Real.sqrt_nonneg _)
  have hnrR : (n : ℝ) ≤ (p : ℝ) + (w : ℝ) := by exact_mod_cast hnr.le
  have hlen : 4 * Real.sqrt (p : ℝ) + 4 ≤ primeSpan i (rank i) := by
    have hs := not_lt.mp (fun h => hmiss.not_ge ((fermatStepsAtRank_le_iff_span hp2 hk (t := 1)
      (by omega)).2 h))
    simpa only [Nat.cast_one, Real.sqrt_one, mul_one] using hs
  have hsqrt : Real.sqrt X ≤ Real.sqrt (p : ℝ) := Real.sqrt_le_sqrt hpl.le
  have hwsqrt : (w : ℝ) ≤ (κ / 8) * Real.sqrt (p : ℝ) :=
    (hw.trans_eq (by ring)).trans (mul_le_mul_of_nonneg_left hsqrt (by positivity))
  have hinside : (n : ℝ) + y - (p : ℝ) < primeSpan i (rank i) := by
    dsimp [y]
    nlinarith only [hnrR, hwsqrt, hlen, mul_nonneg hκ.le (Real.sqrt_nonneg (p : ℝ))]
  have hnext : n < nthPrime (i + rank i) := by
    change (n : ℝ) + y - (p : ℝ) < (nthPrime (i + rank i) : ℝ) - (p : ℝ) at hinside
    exact_mod_cast (show (n : ℝ) < (nthPrime (i + rank i) : ℝ) by linarith)
  have hradius : 0 ≤ (n : ℝ) + y - (p : ℝ) := by
    have hpnR : (p : ℝ) ≤ n := by exact_mod_cast hpn
    linarith
  have hcnt : primeSuccessorCount n y ≤ rank i := by
    have hcountLong : primeSuccessorCount p ((n : ℝ) + y - (p : ℝ)) < rank i :=
      not_le.mp (fun h => hinside.not_ge ((primeSpan_le_iff_le_primeSuccessorCount i (rank i) hradius).2 h))
    exact (primeSuccessorCount_le_of_window hpn (by linarith :
      (n : ℝ) + y ≤ (p : ℝ) + ((n : ℝ) + y - (p : ℝ)))).trans hcountLong.le
  have hP2 : Real.sqrt X ≤ X := by
    have h := Real.sq_sqrt hx.le
    nlinarith only [h, hP, hX, mul_nonneg hP.le (show (0 : ℝ) ≤ Real.sqrt X - 1 by
      have := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ X by linarith)
      exact sub_nonneg.mpr (by simpa only [Real.sqrt_one] using this))]
  have hnhi : (n : ℝ) ≤ 3 * X := by
    nlinarith only [hnrR, hw, hpr, hκ', hP2, mul_nonneg (show 0 ≤ 4 - κ by linarith) hP.le]
  have hlogn' : Real.log (n : ℝ) ≤ (1 + κ / 16) * Real.log (p : ℝ) := by
    have hnp : (n : ℝ) ≤ 3 * (p : ℝ) := by linarith
    have hh := Real.log_le_log hn0 hnp
    rw [Real.log_mul (by norm_num) hp0.ne'] at hh
    have hlogXL : Real.log X ≤ Real.log (p : ℝ) := Real.log_le_log hx hpl.le
    nlinarith only [hh, hlog, mul_le_mul_of_nonneg_left hlogXL (show 0 ≤ κ / 16 by positivity)]
  have hmean : (4 - 3 * κ / 4) * Real.sqrt (p : ℝ) / Real.log (p : ℝ) ≤ y / Real.log (n : ℝ) := by
    apply (le_div_iff₀ hlogn).2
    calc
      _ ≤ ((4 - 3 * κ / 4) * Real.sqrt (p : ℝ) / Real.log (p : ℝ)) * ((1 + κ / 16) * Real.log (p : ℝ)) :=
        mul_le_mul_of_nonneg_left hlogn' (div_nonneg (mul_nonneg (by linarith) (Real.sqrt_nonneg _)) hlogp.le)
      _ = ((4 - 3 * κ / 4) * (1 + κ / 16)) * Real.sqrt (p : ℝ) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith only [sq_nonneg κ]) (Real.sqrt_nonneg _)
  have hlogp2 : Real.log (p : ℝ) ≤ 2 * Real.log X := by
    have hl := Real.log_le_log hp0 hpr
    rw [Real.log_mul (by norm_num) hx.ne'] at hl
    linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 2) (show 2 ≤ X by linarith)]
  have hdef : κ / 8 * Real.sqrt X / Real.log X ≤ κ / 4 * Real.sqrt (p : ℝ) / Real.log (p : ℝ) := calc
    _ ≤ κ / 8 * Real.sqrt (p : ℝ) / Real.log X := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsqrt (by positivity)) hL.le
    _ = κ / 4 * Real.sqrt (p : ℝ) / (2 * Real.log X) := by ring
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hlogp hlogp2
  have hcountR : (primeSuccessorCount n y : ℝ) ≤ (4 - κ) * Real.sqrt (p : ℝ) / Real.log (p : ℝ) :=
    (Nat.cast_le.mpr hcnt).trans hkBound
  have hcompare : (primeSuccessorCount n y : ℝ) ≤ y / Real.log (n : ℝ) - κ / 8 * Real.sqrt X / Real.log X := by
    have heq : (4 - κ) * Real.sqrt (p : ℝ) / Real.log (p : ℝ) +
        κ / 4 * Real.sqrt (p : ℝ) / Real.log (p : ℝ) =
          (4 - 3 * κ / 4) * Real.sqrt (p : ℝ) / Real.log (p : ℝ) := by ring
    have hh := add_le_add hcountR hdef
    rw [heq] at hh
    exact (le_sub_iff_add_le).2 (hh.trans hmean)
  have hs2 : Real.sqrt (p : ℝ) ≤ 2 * Real.sqrt X := by
    apply (Real.sqrt_le_sqrt hpr).trans
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_right
      (by nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg (2 : ℝ)]) hP.le
  have hyhi : y ≤ 8 * Real.sqrt X := by
    change (4 - κ / 2) * Real.sqrt (p : ℝ) ≤ _
    have h := mul_le_mul hs2 (show (4 - κ / 2 : ℝ) ≤ 4 by linarith)
      (by linarith : 0 ≤ 4 - κ / 2) (by positivity : 0 ≤ 2 * Real.sqrt X)
    nlinarith only [h]
  refine ⟨?_, hnext⟩
  unfold fermatShortDeficitStarts
  exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(Nat.floor_lt hx.le).2 hnl, Nat.le_floor hnhi⟩,
    y, hy, hyhi, hcompare⟩

/-- The finite overlap gives the sharp linear-in-rank count of starts above
one step, from the genuine short-window deficit count. -/
theorem eventually_card_firstStepMiss_le (hshort : ShortPrimeDeficitCount) (κ ε : ℝ)
    (hκ : 0 < κ) (hκ' : κ < 4) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, ∀ (rank : ℕ → ℕ) (K : ℕ),
      (∀ i ∈ primeStartIndices X, 1 ≤ rank i ∧ rank i ≤ K ∧
        (rank i : ℝ) ≤ (4 - κ) * Real.sqrt (nthPrime i : ℝ) / Real.log (nthPrime i : ℝ)) →
      (((primeStartIndices X).filter fun i => 1 < fermatStepsAtRank i (rank i)).card : ℝ) ≤
        C * (K : ℝ) * X ^ (9845 / 14012 + ε) / Real.sqrt X := by
  obtain ⟨A, hA, h⟩ := hshort 8 (κ / 8) ε (by norm_num) (by positivity) hε
  have hlog : ∀ᶠ X : ℝ in atTop, Real.log 3 ≤ κ / 16 * Real.log X :=
    (Real.tendsto_log_atTop.const_mul_atTop (by positivity : 0 < κ / 16)).eventually (eventually_ge_atTop _)
  have hwide : ∀ᶠ X : ℝ in atTop, 2 ≤ κ / 8 * Real.sqrt X :=
    (Real.tendsto_sqrt_atTop.const_mul_atTop (by positivity : 0 < κ / 8)).eventually (eventually_ge_atTop 2)
  refine ⟨16 * A / κ, by positivity, ?_⟩
  filter_upwards [h, hlog, hwide, eventually_ge_atTop (3 : ℝ)] with X hSize hlogX hwideX hX rank K hrank
  have h := card_firstStepMiss_mul_width_le_deficit hX hκ hκ' hlogX rank K hrank
  let S := (primeStartIndices X).filter fun i => 1 < fermatStepsAtRank i (rank i)
  let w := ⌊κ * Real.sqrt X / 8⌋₊
  have hWidth : κ * Real.sqrt X / 16 ≤ (w : ℝ) := by
    have hh := Nat.lt_floor_add_one (κ * Real.sqrt X / 8)
    change κ * Real.sqrt X / 8 < (w : ℝ) + 1 at hh
    linarith
  have hpos : 0 < κ * Real.sqrt X / 16 := by positivity
  have hcast : (S.card : ℝ) * (w : ℝ) ≤ (K : ℝ) * (fermatShortDeficitStarts X 8 (κ / 8)).card := by
    exact_mod_cast h
  change (S.card : ℝ) ≤ _
  calc
    _ ≤ ((K : ℝ) * (fermatShortDeficitStarts X 8 (κ / 8)).card) / (κ * Real.sqrt X / 16) :=
      (le_div_iff₀ hpos).2 ((mul_le_mul_of_nonneg_left hWidth (Nat.cast_nonneg S.card)).trans hcast)
    _ ≤ ((K : ℝ) * (A * X ^ (9845 / 14012 + ε))) / (κ * Real.sqrt X / 16) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hSize (by positivity)) hpos.le
    _ = _ := by ring

end FermatRank
