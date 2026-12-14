module
public import FermatMovingExpansion
@[expose] public section
namespace FermatRank

/-- From ℓ=16 onward the moving crossing lies inside the bit cell. -/
theorem moving_crossing_in_cell (ℓ : ℕ) (hℓ : 16 ≤ ℓ) :
    0 ≤ tEll ℓ (32*dEll ℓ/(ℓ:ℝ)) ∧ tEll ℓ (32*dEll ℓ/(ℓ:ℝ)) ≤ 1 := by
  have hℓpos : (0:ℝ) < ℓ := by exact_mod_cast (show 0 < ℓ by omega)
  have hℓ16 : (16:ℝ) ≤ ℓ := by exact_mod_cast hℓ
  obtain ⟨hd1,hd2⟩ := dEll_bounds ℓ
  have hd0 : 0 ≤ dEll ℓ := by linarith
  have ht0 : 0 ≤ tEll ℓ (32*dEll ℓ/(ℓ:ℝ)) := by
    rw [moving_crossing_exact ℓ (by omega)]
    positivity
  have hp3 : (16:ℝ)^3 ≤ (ℓ:ℝ)^3 := pow_le_pow_left₀ (by norm_num) hℓ16 3
  have hp5 : (16:ℝ)^5 ≤ (ℓ:ℝ)^5 := pow_le_pow_left₀ (by norm_num) hℓ16 5
  have hdsq : (dEll ℓ)^2 ≤ 4 := by nlinarith
  have hmain : 512*(dEll ℓ)^2/(ℓ:ℝ)^3 ≤ 1/2 := by
    apply (div_le_iff₀ (pow_pos hℓpos 3)).2
    norm_num at hp3
    nlinarith
  have herr : (524288:ℝ)/(ℓ:ℝ)^5 ≤ 1/2 := by
    apply (div_le_iff₀ (pow_pos hℓpos 5)).2
    norm_num at hp5
    nlinarith
  have he := moving_crossing_explicit_error ℓ hℓ
  have he' := (abs_le.mp he).2
  exact ⟨ht0, by linarith⟩

/-- Clamping has no effect on the moving crossing. -/
theorem moving_vEll_eq_tEll (ℓ : ℕ) (hℓ : 16 ≤ ℓ) :
    vEll ℓ (32*dEll ℓ/(ℓ:ℝ)) = tEll ℓ (32*dEll ℓ/(ℓ:ℝ)) := by
  obtain ⟨h0,h1⟩ := moving_crossing_in_cell ℓ hℓ
  simp [vEll, max_eq_right h0, min_eq_right h1]

/-- The explicit ℓ⁻⁵ remainder applies to the manuscript's clamped
threshold as well. -/
theorem moving_vEll_explicit_error (ℓ : ℕ) (hℓ : 16 ≤ ℓ) :
    |vEll ℓ (32*dEll ℓ/(ℓ:ℝ)) - 512*(dEll ℓ)^2/(ℓ:ℝ)^3| ≤
      524288/(ℓ:ℝ)^5 := by
  rw [moving_vEll_eq_tEll ℓ hℓ]
  exact moving_crossing_explicit_error ℓ hℓ

#print axioms moving_crossing_in_cell
#print axioms moving_vEll_eq_tEll
#print axioms moving_vEll_explicit_error
end FermatRank
