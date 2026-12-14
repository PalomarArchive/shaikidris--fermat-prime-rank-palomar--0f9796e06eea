module
public import FermatRank.CohortPrimeMass
@[expose] public section
namespace FermatRank
open Finset Filter Real
open scoped Topology Classical

/-- Exceptional reference primes at the grid's error threshold. -/
noncomputable def gridBadPrimes (D : ℕ) (C : ℝ) (ℓ : ℕ) : Finset ℕ :=
  let Y : ℝ := (2:ℝ)^((ℓ:ℝ)/2)
  (refPrimeIndices ℓ).filter fun i =>
    let p := nthPrime i
    let cCount : ℝ := ((Nat.primeCounting (prefixCutoff ℓ p) - Nat.primeCounting p : ℕ) : ℝ)
    let hLen : ℝ := ((prefixCutoff ℓ p - p : ℕ) : ℝ)
    C * Real.sqrt Y/(Real.log Y)^D < |cCount - hLen/Real.log (p:ℝ)|

/-- An absolute exceptional-prime bound with one extra logarithmic power
implies the relative prime-grid hypothesis, using the proved reference-cohort
lower bound. The absolute estimate remains an explicit input. -/
theorem short_interval_grid_of_absolute_bounds
    (habs : ∀ D : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ ℓ : ℕ in atTop,
      let Y : ℝ := (2:ℝ)^((ℓ:ℝ)/2)
      ((gridBadPrimes D C ℓ).card:ℝ) ≤ C*Y/(ℓ:ℝ)^(D+1)) :
    ShortIntervalPrimeGrid := by
  classical
  intro D
  obtain ⟨C,hC,hbound⟩ := habs D
  refine ⟨4*C,by positivity,?_⟩
  filter_upwards [hbound,cohort_cards_lower_and_upper,eventually_ge_atTop 1] with ℓ hb href hℓ
  let Y : ℝ := (2:ℝ)^((ℓ:ℝ)/2)
  have hℓpos : (0:ℝ) < ℓ := by exact_mod_cast (show 0 < ℓ by omega)
  have hpow : 0 ≤ (ℓ:ℝ)^D := (pow_pos hℓpos _).le
  have hY : 0 < Y := Real.rpow_pos_of_pos (by norm_num) _
  have hlogY : 0 ≤ Real.log Y := Real.log_nonneg (by
    dsimp [Y]
    exact Real.one_le_rpow (by norm_num) (by positivity))
  have hthreshold : C*Real.sqrt Y/(Real.log Y)^D ≤ (4*C)*Real.sqrt Y/(Real.log Y)^D := by
    apply div_le_div_of_nonneg_right _ (pow_nonneg hlogY _)
    nlinarith [Real.sqrt_nonneg Y]
  have hsub : gridBadPrimes D (4*C) ℓ ⊆ gridBadPrimes D C ℓ := by
    intro i hi
    obtain ⟨hi,herr⟩ := Finset.mem_filter.mp hi
    apply Finset.mem_filter.mpr
    exact ⟨hi,lt_of_le_of_lt hthreshold herr⟩
  have hc : ((gridBadPrimes D (4*C) ℓ).card:ℝ) ≤ (gridBadPrimes D C ℓ).card := by
    exact_mod_cast Finset.card_le_card hsub
  have href' : (1/4:ℝ)*(Y/(ℓ:ℝ)) ≤ (refPrimeIndices ℓ).card := href.1
  have hn : C*(Y/(ℓ:ℝ)) ≤ (4*C)*(refPrimeIndices ℓ).card := by
    nlinarith [mul_le_mul_of_nonneg_left href' (show 0 ≤ 4*C by positivity)]
  have hb' : C*Y/(ℓ:ℝ)^(D+1) ≤ (4*C)*(refPrimeIndices ℓ).card/(ℓ:ℝ)^D := by
    calc
      _ = (C*(Y/(ℓ:ℝ)))/(ℓ:ℝ)^D := by rw [pow_succ]; ring
      _ ≤ ((4*C)*(refPrimeIndices ℓ).card)/(ℓ:ℝ)^D := div_le_div_of_nonneg_right hn hpow
  change ((gridBadPrimes D (4*C) ℓ).card:ℝ) ≤ (4*C)*(refPrimeIndices ℓ).card/(ℓ:ℝ)^D
  exact hc.trans (hb.trans hb')

#print axioms short_interval_grid_of_absolute_bounds
end FermatRank
