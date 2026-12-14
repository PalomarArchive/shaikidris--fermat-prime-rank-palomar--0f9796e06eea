module
public import PrimeOrdinaryXiWeightBound
public import Mathlib.Order.Filter.Cofinite

@[expose] public section

namespace PrimeShifts
open Filter
open scoped Classical

/-- Xi divisor indices whose imaginary parts lie in an open unit window. -/
def xiNearWindow (T : ℝ) : Set RiemannXiDivisorZeroIndex :=
  {p | |T - (riemannXiDivisorZeroValue p).im| < 1}

/-- Local xi windows are finite and have logarithmically bounded multiplicity. -/
theorem exists_xi_near_window_card_le_log :
    ∃ B D : ℝ, 0 < B ∧ 0 < D ∧ ∀ T : ℝ,
      (xiNearWindow T).Finite ∧
      (((xiNearWindow T).ncard : ℕ) : ℝ) ≤ 8 * (B + D * Real.log (|T| + 2)) := by
  obtain ⟨B,D,hB,hD,hcount⟩ := exists_xi_zero_local_finset_card_le_log
  obtain ⟨B',D',hB',hD',hweight⟩ := exists_xi_zero_vertical_weight_le_log
  refine ⟨B,D,hB,hD,?_⟩
  intro T
  let w : RiemannXiDivisorZeroIndex → ℝ := fun p =>
    1 / (1 + (T - (riemannXiDivisorZeroValue p).im)^2)
  have hw : Summable w := (hweight T).1
  have hevent : ∀ᶠ p in Filter.cofinite, w p < (1 : ℝ) / 2 :=
    hw.tendsto_cofinite_zero.eventually_lt_const (by norm_num)
  have hlarge : {p | ¬w p < (1 : ℝ) / 2}.Finite := Filter.eventually_cofinite.mp hevent
  have hfinite : (xiNearWindow T).Finite := by
    apply hlarge.subset
    intro p hp
    have hsq : (T - (riemannXiDivisorZeroValue p).im)^2 < 1 := by
      have hp' : |T - (riemannXiDivisorZeroValue p).im| < |(1:ℝ)| := by simpa [xiNearWindow] using hp
      have hh := (sq_lt_sq).2 hp'
      simpa using hh
    have hwge : (1:ℝ)/2 ≤ w p := by
      dsimp [w]
      apply one_div_le_one_div_of_le (by positivity)
      linarith
    exact not_lt_of_ge hwge
  refine ⟨hfinite,?_⟩
  rw [Set.ncard_eq_toFinset_card _ hfinite]
  exact hcount T hfinite.toFinset (by
    intro p hp
    exact (hfinite.mem_toFinset.mp hp))

#print axioms exists_xi_near_window_card_le_log
end PrimeShifts
