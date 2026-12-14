module
public import CompleteWeightedEstimate
public import BombieriVinogradov.Assembly.SiegelWalfisz.ExplicitFormula.Main
public import BombieriVinogradov.Assembly.SiegelWalfisz.ExplicitFormula.RetainedBandSumBound
public import BombieriVinogradov.Proof.SiegelWalfisz.ExplicitFormula.CriticalStripZeroValues
public import BombieriVinogradov.Proof.SiegelWalfisz.ExplicitFormula.Cutoff.ASCIIExpansion
@[expose] public section

/-!
# GRH and the nonprincipal zeros at growing conductor

The index set retains multiplicities. The exceptional term is handled
separately even when a choice is made at a small conductor.
-/

namespace PrimeShifts
open Real Finset
open BombieriVinogradov.SiegelWalfisz

def DirichletGRH : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
    0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1 / 2

theorem norm_grh_zero_term {x : ℕ} (hx : 0 < x) {s : ℂ} (hs : s.re = 1/2) :
    ‖(x:ℂ)^s / s‖ = √(x:ℝ) * ‖(1:ℂ) / s‖ := by
  rw [norm_div, Complex.norm_natCast_cpow_of_pos hx, hs, ← Real.sqrt_eq_rpow,
    norm_div, norm_one, mul_one_div]

theorem norm_grh_truncated_sum (hg : DirichletGRH) {d x : ℕ} [NeZero d]
    {χ : DirichletCharacter ℂ d} (hn : χ ≠ 1) (hp : χ.IsPrimitive)
    (hx : 0 < x) (T : ℝ) (e : Option ℂ) :
    ‖truncatedCriticalZeroSum χ x T e‖ ≤ √(x:ℝ) *
      ∑ p ∈ retainedCriticalZeroIndices χ T e, ‖(1:ℂ) / symmetricCompletedZeroValue p‖ := by
  rw [truncatedCriticalZeroSum_eq_sum_symmetricCompletedZeroValue, mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum ?_)
  intro p h
  have ht := (mem_retainedCriticalZeroIndices_iff.mp h).1
  have hs := mem_criticalStripZeroTruncation_iff.mp ht
  have hz := LFunction_eq_zero_of_mem_criticalStripZeroTruncation hn hp ht
  exact (norm_grh_zero_term hx (hg d χ _ hs.1 hs.2.1 hz)).le

theorem norm_grh_exceptional (hg : DirichletGRH) {d x : ℕ} [NeZero d]
    {χ : DirichletCharacter ℂ d} (hx : 0 < x) {c : ℝ} {e : Option ℂ}
    (he : IsExceptionalZeroChoice c χ e) :
    ‖exceptionalZeroContribution x e‖ ≤ √(x:ℝ) * 2 := by
  cases e with
  | none => simp [exceptionalZeroContribution, sqrt_nonneg]
  | some s =>
    change IsExceptionalZero c χ s at he
    have hs := hg d χ s he.2.2.1 he.2.2.2.1 he.1
    rw [exceptionalZeroContribution, norm_grh_zero_term hx hs]
    refine mul_le_mul_of_nonneg_left ?_ (sqrt_nonneg _)
    have hn : 1/2 ≤ ‖s‖ := by rw [← hs]; exact Complex.re_le_norm s
    rw [norm_div, norm_one]
    exact (div_le_iff₀ (by linarith : 0 < ‖s‖)).mpr (by linarith)

theorem mangoldtTwist_eq_characterChebyshevSum {d : ℕ}
    (χ : DirichletCharacter ℂ d) (x : ℕ) :
    mangoldtTwist χ x = characterChebyshevSum x χ := by
  have he : Ioc 0 x = Icc 1 x := by ext; simp; omega
  unfold mangoldtTwist
  rw [he]
  rfl

end PrimeShifts
