module
public import FermatShortLogRH
public import FermatLogLongSumRH
public import FermatSubcriticalMoment

@[expose] public section

/-! # The sharper RH mean in Theorem 1, equation (1.5) -/

namespace FermatRank
open Filter Finset
open scoped Classical

theorem eventually_card_firstStepMiss_log_rh (hrh : RiemannHypothesis) (κ : ℝ)
    (hκ : 0 < κ) (hκ' : κ < 4) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, ∀ (rank : ℕ → ℕ) (K : ℕ),
      (∀ i ∈ primeStartIndices X, 1 ≤ rank i ∧ rank i ≤ K ∧
        (rank i : ℝ) ≤ (4 - κ) * Real.sqrt (nthPrime i : ℝ) / Real.log (nthPrime i : ℝ)) →
      (((primeStartIndices X).filter fun i => 1 < fermatStepsAtRank i (rank i)).card : ℝ) ≤
        C * (K : ℝ) * (Real.log X)^2 := by
  obtain ⟨A,hA,h⟩ := eventually_sqrt_short_deficit_log_rh hrh
    (show 0 < κ/8 by positivity)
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
    _ ≤ ((K : ℝ) * (A * Real.sqrt X * (Real.log X)^2)) / (κ * Real.sqrt X / 16) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hSize (by positivity)) hpos.le
    _ = _ := by
      have hp : 0 < Real.sqrt X := Real.sqrt_pos.mpr (by linarith)
      field_simp

/-- Sharp logarithmic rate for the actual, untruncated mean in (1.5).
The real cap and the rank rule are chosen after the starting scale. -/
theorem eventually_subcritical_mean_log_rh (hrh : RiemannHypothesis)
    (κ : ℝ) (hκ : 0 < κ) (hκ' : κ < 4) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, ∀ (rank : ℕ → ℕ) (K : ℝ),
      (∀ i ∈ primeStartIndices X, 1 ≤ rank i ∧ (rank i : ℝ) ≤ K ∧
        (rank i : ℝ) ≤ (4 - κ) * Real.sqrt (nthPrime i : ℝ) / Real.log (nthPrime i : ℝ)) →
      1 ≤ fermatRankMean X rank ∧ fermatRankMean X rank ≤
        1 + C * K / X * (Real.log X)^3 * Real.log (Real.log X) := by
  obtain ⟨A,hA,hshort⟩ := eventually_card_firstStepMiss_log_rh hrh κ hκ hκ'
  obtain ⟨B,hB,hlong⟩ := eventually_log_long_sum_rh hrh
  refine ⟨4*(A*1025^2+B),by positivity,?_⟩
  filter_upwards [hshort,hlong,eventually_primeStartIndices_card_lower,
    eventually_ge_atTop (4:ℝ),Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ)),
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually (eventually_ge_atTop (1:ℝ))]
    with X hS hB' hcard hX hL hLL rank K hrank
  have hx : 0 < X := by linarith
  have hl : 0 < Real.log X := by linarith
  change 1 ≤ Real.log (Real.log X) at hLL
  have hll : 0 < Real.log (Real.log X) := zero_lt_one.trans_le hLL
  have hpos : 0 < ((primeStartIndices X).card:ℝ) := (div_pos hx (by positivity)).trans_le hcard
  have hposN : 0 < (primeStartIndices X).card := by exact_mod_cast hpos
  obtain ⟨i,hi⟩ := card_pos.mp hposN
  have hK : 0 ≤ K := (Nat.cast_nonneg (rank i)).trans (hrank i hi).2.1
  let W := 8*Real.sqrt X/Real.log X
  let J := ⌊min K W⌋₊
  have hJ : (J:ℝ) ≤ min K W := Nat.floor_le (le_min hK (by dsimp [W]; positivity))
  have hJW := hJ.trans (min_le_right K W)
  have hJK := hJ.trans (min_le_left K W)
  have hRankJ (i : ℕ) (hi : i ∈ primeStartIndices X) :
      1 ≤ rank i ∧ rank i ≤ J ∧ (rank i : ℝ) ≤
        (4-κ)*Real.sqrt (nthPrime i:ℝ)/Real.log (nthPrime i:ℝ) :=
    ⟨(hrank i hi).1,Nat.le_floor (le_min (hrank i hi).2.1
      (log_cap_subcritical_rank hX hL hκ i (rank i) hi (hrank i hi).2.2)),(hrank i hi).2.2⟩
  have hsum := hB' rank J hJW (fun i hi => ⟨(hRankJ i hi).1,(hRankJ i hi).2.1⟩)
  have hcnt := hS rank J hRankJ
  have htotal : (∑ i ∈ primeStartIndices X, (fermatRankExcess i (rank i):ℝ)) ≤
      (A*1025^2+B)*K*(Real.log X)^2*Real.log (Real.log X) := by
    refine hsum.trans ((add_le_add (mul_le_mul_of_nonneg_right hcnt (by positivity))
      (le_refl _)).trans ?_)
    have hs := le_mul_of_one_le_right
      (show 0 ≤ A*J*(Real.log X)^2*1025^2 by positivity) hLL
    calc
      _ ≤ (A*1025^2+B)*J*(Real.log X)^2*Real.log (Real.log X) := by linarith only [hs]
      _ ≤ _ := by gcongr
  have hX2 : 2 ≤ X := by linarith
  refine ⟨one_le_fermatRankMean hX2 rank hpos (fun j hj => (hrank j hj).1),?_⟩
  rw [fermatRankMean_eq_one_add_excessMean hX2 rank hpos (fun j hj => (hrank j hj).1)]
  apply add_le_add le_rfl
  unfold fermatRankExcessMean
  simp only [Real.rpow_one]
  refine (div_le_div_of_nonneg_right htotal hpos.le).trans ?_
  refine (div_le_div_of_nonneg_left (by positivity) (by positivity) hcard).trans_eq ?_
  field_simp

end FermatRank
