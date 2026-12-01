module
public import FermatRank.Definitions
public import Mathlib.Tactic
@[expose] public section

/-!
# Bit-Cell Coordinate Crossing `t_ℓ(α)` and Mod-64 Shift (P3-T6)

Proves basic properties of `mod64Residue`, `dEll ∈ [1, 2)`, the smooth crossing function
`g_ℓ(τ) = c_* (ℓ / (ℓ - τ)) √(1 + 64 d_ℓ / ℓ²)`, the exact crossing identity
`g_ℓ(t_ℓ(α)) = c_* (1 + α / ℓ)`, and the `O(ℓ⁻¹)` deviation `|t_ℓ(α) - α| ≤ C / ℓ`
uniformly for `α ∈ [0, 1]`.
-/

namespace FermatRank

/-- `dEll ℓ` satisfies `1 ≤ dEll ℓ < 2` for every `ℓ : ℕ`. -/
theorem dEll_bounds (ℓ : ℕ) : 1 ≤ dEll ℓ ∧ dEll ℓ < 2 := by
  unfold dEll mod64Residue
  have hlt : (64 - ℓ ^ 2 % 64) % 64 < 64 := Nat.mod_lt _ (by norm_num)
  have hltR : (((64 - ℓ ^ 2 % 64) % 64 : ℕ) : ℝ) < 64 := by exact_mod_cast hlt
  have hnn : (0 : ℝ) ≤ (((64 - ℓ ^ 2 % 64) % 64 : ℕ) : ℝ) := Nat.cast_nonneg _
  constructor <;> linarith

/-- Exact identity `u_ℓ = scanWidth ℓ + 1 = ℓ² / 64 + d_ℓ`. -/
theorem scanWidth_add_one_eq (ℓ : ℕ) :
    ((scanWidth ℓ + 1 : ℕ) : ℝ) = (ℓ : ℝ) ^ 2 / 64 + dEll ℓ := by
  unfold scanWidth dEll mod64Residue
  have hnat : 64 * ((ℓ ^ 2 + 63) / 64) = ℓ ^ 2 + (64 - ℓ ^ 2 % 64) % 64 := by
    omega
  have hR : (64 : ℝ) * (((ℓ ^ 2 + 63) / 64 : ℕ) : ℝ) =
      (ℓ : ℝ) ^ 2 + (((64 - ℓ ^ 2 % 64) % 64 : ℕ) : ℝ) := by
    exact_mod_cast hnat
  push_cast
  linarith

/-- Smooth leading bit-cell curve `g_ℓ(τ) = c_* * (ℓ / (ℓ - τ)) * √(1 + 64 d_ℓ / ℓ²)`. -/
noncomputable def gEll (ℓ : ℕ) (τ : ℝ) : ℝ :=
  cStar * ((ℓ : ℝ) / ((ℓ : ℝ) - τ)) * Real.sqrt (1 + 64 * dEll ℓ / (ℓ : ℝ) ^ 2)

/-- `cStar > 0`. -/
theorem cStar_pos : 0 < cStar := by
  unfold cStar
  have h1 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have h2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  positivity

/-- Exact crossing equation: `gEll ℓ (tEll ℓ α) = cStar * (1 + α / ℓ)` for `ℓ ≥ 1`, `α ≥ 0`. -/
theorem gEll_tEll_eq {ℓ : ℕ} {α : ℝ} (hℓ : 1 ≤ ℓ) (hα : 0 ≤ α) :
    gEll ℓ (tEll ℓ α) = cStar * (1 + α / (ℓ : ℝ)) := by
  unfold gEll tEll
  have hℓpos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ
  have h1α : (0 : ℝ) < 1 + α / (ℓ : ℝ) := by positivity
  have hd : 1 ≤ dEll ℓ := (dEll_bounds ℓ).1
  have hrad : (0 : ℝ) < 1 + 64 * dEll ℓ / (ℓ : ℝ) ^ 2 := by positivity
  have hsqrt : (0 : ℝ) < Real.sqrt (1 + 64 * dEll ℓ / (ℓ : ℝ) ^ 2) := Real.sqrt_pos.mpr hrad
  field_simp [ne_of_gt hℓpos, ne_of_gt h1α, ne_of_gt hsqrt]
  ring

/-- Uniform `O(ℓ⁻¹)` bound `|t_ℓ(α) - α| ≤ 66 / ℓ` for `ℓ ≥ 16` and `0 ≤ α ≤ 1`. -/
theorem abs_tEll_sub_le {ℓ : ℕ} {α : ℝ} (hℓ : 16 ≤ ℓ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    |tEll ℓ α - α| ≤ 66 / (ℓ : ℝ) := by
  unfold tEll
  have hℓpos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (by omega : 0 < ℓ)
  have hℓ16 : (16 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  obtain ⟨hd1, hd2⟩ := dEll_bounds ℓ
  set x : ℝ := 64 * dEll ℓ / (ℓ : ℝ) ^ 2
  have hx0 : 0 ≤ x := by positivity
  have hx_le : x ≤ 128 / (ℓ : ℝ) ^ 2 := by
    have : 64 * dEll ℓ ≤ 128 := by linarith
    exact div_le_div_of_nonneg_right this (sq_nonneg _)
  have hsqrt_ge : 1 ≤ Real.sqrt (1 + x) := by
    calc
      (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (1 + x) := Real.sqrt_le_sqrt (by linarith)
  have hsqrt_le : Real.sqrt (1 + x) ≤ 1 + x / 2 := by
    have hnn : 0 ≤ 1 + x / 2 := by positivity
    rw [← Real.sqrt_sq hnn]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hdenom_pos : (0 : ℝ) < 1 + α / (ℓ : ℝ) := by positivity
  have hdenom_ge : (1 : ℝ) ≤ 1 + α / (ℓ : ℝ) := by linarith [div_nonneg hα0 (le_of_lt hℓpos)]
  have hident : (ℓ : ℝ) * (1 - Real.sqrt (1 + x) / (1 + α / (ℓ : ℝ))) - α =
      -(α ^ 2 / (ℓ : ℝ) + (ℓ : ℝ) * (Real.sqrt (1 + x) - 1)) / (1 + α / (ℓ : ℝ)) := by
    field_simp [ne_of_gt hℓpos, ne_of_gt hdenom_pos]
    ring
  rw [hident, abs_div, abs_of_pos hdenom_pos, abs_neg]
  have hnum_nn : 0 ≤ α ^ 2 / (ℓ : ℝ) + (ℓ : ℝ) * (Real.sqrt (1 + x) - 1) := by
    have h1 : 0 ≤ α ^ 2 / (ℓ : ℝ) := by positivity
    have h2 : 0 ≤ (ℓ : ℝ) * (Real.sqrt (1 + x) - 1) := mul_nonneg (le_of_lt hℓpos) (by linarith)
    linarith
  rw [abs_of_nonneg hnum_nn]
  have hterm1 : α ^ 2 / (ℓ : ℝ) ≤ 1 / (ℓ : ℝ) := by
    have : α ^ 2 ≤ 1 := by nlinarith
    exact div_le_div_of_nonneg_right this (le_of_lt hℓpos)
  have hterm2 : (ℓ : ℝ) * (Real.sqrt (1 + x) - 1) ≤ 64 / (ℓ : ℝ) := by
    have h1 : Real.sqrt (1 + x) - 1 ≤ x / 2 := by linarith
    have h2 : (ℓ : ℝ) * (Real.sqrt (1 + x) - 1) ≤ (ℓ : ℝ) * (x / 2) :=
      mul_le_mul_of_nonneg_left h1 (le_of_lt hℓpos)
    have h3 : (ℓ : ℝ) * (x / 2) ≤ (ℓ : ℝ) * (128 / (ℓ : ℝ) ^ 2 / 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hℓpos)
    have h4 : (ℓ : ℝ) * (128 / (ℓ : ℝ) ^ 2 / 2) = 64 / (ℓ : ℝ) := by
      field_simp [ne_of_gt hℓpos]; ring
    linarith
  calc
    (α ^ 2 / (ℓ : ℝ) + (ℓ : ℝ) * (Real.sqrt (1 + x) - 1)) / (1 + α / (ℓ : ℝ))
      ≤ (α ^ 2 / (ℓ : ℝ) + (ℓ : ℝ) * (Real.sqrt (1 + x) - 1)) / 1 :=
        div_le_div_of_nonneg_left hnum_nn (by norm_num) hdenom_ge
    _ = α ^ 2 / (ℓ : ℝ) + (ℓ : ℝ) * (Real.sqrt (1 + x) - 1) := div_one _
    _ ≤ 1 / (ℓ : ℝ) + 64 / (ℓ : ℝ) := by linarith
    _ ≤ 66 / (ℓ : ℝ) := by
        rw [← add_div]
        exact div_le_div_of_nonneg_right (by norm_num) (le_of_lt hℓpos)

/-- Same `O(ℓ⁻¹)` bound for the clamped threshold `vEll ℓ α = max 0 (min 1 (tEll ℓ α))`. -/
theorem abs_vEll_sub_le {ℓ : ℕ} {α : ℝ} (hℓ : 16 ≤ ℓ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    |vEll ℓ α - α| ≤ 66 / (ℓ : ℝ) := by
  have h := abs_tEll_sub_le hℓ hα0 hα1
  rw [abs_le] at h ⊢
  unfold vEll
  have hdiv_nn : (0 : ℝ) ≤ 66 / (ℓ : ℝ) := by positivity
  constructor
  · have hmin : α - 66 / (ℓ : ℝ) ≤ min 1 (tEll ℓ α) :=
      le_min (by linarith) (by linarith)
    linarith [le_max_right (0 : ℝ) (min 1 (tEll ℓ α))]
  · have hmax : max 0 (min 1 (tEll ℓ α)) ≤ α + 66 / (ℓ : ℝ) := by
      apply max_le
      · linarith
      · exact le_trans (min_le_right _ _) (by linarith)
    linarith

end FermatRank
