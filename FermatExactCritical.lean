module
public import FermatMovingLaw
@[expose] public section
namespace FermatRank
open Filter Real
open scoped Topology

/-- The exact square-root critical coefficient lies in the scaling window. -/
theorem exactCriticalAlpha_mem (ℓ : ℕ) (hℓ : 64 ≤ ℓ) :
    0 ≤ exactCriticalAlpha ℓ ∧ exactCriticalAlpha ℓ ≤ 1 := by
  have hl : (0:ℝ) < ℓ := by exact_mod_cast (show 0 < ℓ by omega)
  have hl64 : (64:ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have ⟨hd1,hd2⟩ := dEll_bounds ℓ
  let x : ℝ := 64*dEll ℓ/(ℓ:ℝ)^2
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hs0 : 0 ≤ Real.sqrt (1+x) := Real.sqrt_nonneg _
  have hs2 : (Real.sqrt (1+x))^2 = 1+x := Real.sq_sqrt (by linarith)
  have hs1 : 1 ≤ Real.sqrt (1+x) := by nlinarith
  have hsupper : Real.sqrt (1+x) ≤ 1+x/2 := by nlinarith [sq_nonneg x]
  have hbound : (ℓ:ℝ)*(x/2) ≤ 1 := by
    dsimp [x]
    have hnum : 32*dEll ℓ ≤ (ℓ:ℝ) := by nlinarith
    have hh : 32*dEll ℓ/(ℓ:ℝ) ≤ 1 := (div_le_one hl).2 hnum
    have hid : (ℓ:ℝ) * (64*dEll ℓ/(ℓ:ℝ)^2/2) = 32*dEll ℓ/(ℓ:ℝ) := by
      field_simp [ne_of_gt hl]; ring
    linarith
  unfold exactCriticalAlpha
  change 0 ≤ (ℓ:ℝ)*(Real.sqrt (1+x)-1) ∧ (ℓ:ℝ)*(Real.sqrt (1+x)-1) ≤ 1
  constructor
  · positivity
  · nlinarith

/-- At the square-root coefficient the unclamped and clamped crossings vanish. -/
theorem exactCriticalAlpha_zero (ℓ : ℕ) (hℓ : 0 < ℓ) :
    tEll ℓ (exactCriticalAlpha ℓ) = 0 ∧ vEll ℓ (exactCriticalAlpha ℓ) = 0 := by
  have hl : (0:ℝ) < ℓ := by exact_mod_cast hℓ
  have hd := dEll_bounds ℓ
  have hd0 : 0 ≤ dEll ℓ := by linarith [hd.1]
  have hx : 0 < 1+64*dEll ℓ/(ℓ:ℝ)^2 := by positivity
  have hs : 0 < Real.sqrt (1+64*dEll ℓ/(ℓ:ℝ)^2) := Real.sqrt_pos.mpr hx
  have ha : 1 + exactCriticalAlpha ℓ/(ℓ:ℝ) = Real.sqrt (1+64*dEll ℓ/(ℓ:ℝ)^2) := by
    unfold exactCriticalAlpha
    field_simp [ne_of_gt hl]
    ring
  have ht : tEll ℓ (exactCriticalAlpha ℓ) = 0 := by
    unfold tEll
    rw [ha, div_self (ne_of_gt hs)]
    ring
  exact ⟨ht, by simp [vEll,ht]⟩

/-- The exact square-root coefficient has arbitrary inverse-polynomial miss
probability, conditional on the short-interval prime grid. -/
theorem exactCritical_cohort_probability (hGrid : ShortIntervalPrimeGrid) (A : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ ℓ : ℕ in atTop,
      let α := exactCriticalAlpha ℓ
      0 < (bitCellCohort ℓ α).card ∧
      (cohortMissCount ℓ α : ℝ) / ((bitCellCohort ℓ α).card : ℝ) ≤ C/(ℓ:ℝ)^A := by
  obtain ⟨C,C₁,hC,hC₁,he⟩ := bitCellMissProb_asymptotic_proved hGrid A
  refine ⟨C,hC,?_⟩
  filter_upwards [he,eventually_ge_atTop 64] with ℓ he hℓ
  obtain ⟨h0,h1⟩ := exactCriticalAlpha_mem ℓ hℓ
  obtain ⟨hcard,happrox,_⟩ := he (exactCriticalAlpha ℓ) h0 h1
  have hv := (exactCriticalAlpha_zero ℓ (by omega)).2
  simp only [hv, neg_zero, zero_div, Real.rpow_zero, mul_one, sub_self, zero_div, sub_zero] at happrox
  exact ⟨hcard, le_trans (le_abs_self _) happrox⟩

#print axioms exactCriticalAlpha_mem
#print axioms exactCriticalAlpha_zero
#print axioms exactCritical_cohort_probability
end FermatRank
