module
public import CompleteCharacterZeros
@[expose] public section

/-!
# Nonprincipal primitive characters up to the summation limit

Take the truncation height to be n. Both logarithms involving the
conductor are then bounded by a constant times log n uniformly for d ≤ n.
-/
namespace PrimeShifts
open Real Filter Finset
open BombieriVinogradov.SiegelWalfisz

private theorem conductor_logs {d x : ℕ} (hd : 3 ≤ d) (hdx : d ≤ x) :
    (log d + log ((⌈(x:ℝ)⌉₊:ℝ) + 2)) ^ 2 ≤ 9 * log (x:ℝ) ^ 2 ∧
    (log ((d*x:ℕ):ℝ)) ^ 2 ≤ 4 * log (x:ℝ) ^ 2 := by
  have hd' : (3:ℝ) ≤ d := by exact_mod_cast hd
  have hx' : (d:ℝ) ≤ x := by exact_mod_cast hdx
  have hl := log_le_log (show (0:ℝ) < d by linarith) hx'
  have hdl := log_nonneg (show (1:ℝ) ≤ d by linarith)
  have hxl := hdl.trans hl
  have hxl' := log_nonneg (show (1:ℝ) ≤ (x:ℝ)+2 by linarith)
  have h : log ((x:ℝ)+2) ≤ 2 * log x := by
    have he : log ((x:ℝ)^2) = 2 * log x := by rw [Real.log_pow]; norm_num
    rw [← he]
    exact log_le_log (by linarith) (by nlinarith)
  rw [Nat.ceil_natCast, Nat.cast_mul, Real.log_mul (by linarith) (by linarith)]
  constructor
  · nlinarith [sq_le_sq₀ (add_nonneg hdl hxl') (show (0:ℝ) ≤ 3 * log x by positivity) |>.mpr
      (show log d + log ((x:ℝ)+2) ≤ 3 * log x by linarith)]
  · nlinarith [sq_le_sq₀ (add_nonneg hdl hxl) (show (0:ℝ) ≤ 2 * log x by positivity) |>.mpr
      (show log d + log x ≤ 2 * log x by linarith)]

private theorem conductor_remainder {d x : ℕ} (hd : 3 ≤ d) (hdx : d ≤ x)
    (hl : 1 ≤ log (x:ℝ)) :
    explicitFormulaRemainderMajorant d x x ≤ 5 * √(x:ℝ) * log (x:ℝ) ^ 2 := by
  have hx : (1:ℝ) ≤ x := by exact_mod_cast (show 1 ≤ x by omega)
  have hs : 1 ≤ √(x:ℝ) := (le_sqrt (by norm_num) (by positivity)).mpr (by linarith)
  have hr : (x:ℝ) ^ (1/4:ℝ) ≤ √(x:ℝ) := by
    rw [Real.sqrt_eq_rpow]
    exact rpow_le_rpow_of_exponent_le hx (by norm_num)
  have hl2 : log (x:ℝ) ≤ log (x:ℝ)^2 := by nlinarith
  unfold explicitFormulaRemainderMajorant
  rw [div_self (by linarith : (x:ℝ) ≠ 0), one_mul]
  have h1 := (conductor_logs hd hdx).2
  have h2 := mul_le_mul hr hl2 (by linarith) (sqrt_nonneg _)
  have h3 := le_mul_of_one_le_left (sq_nonneg (log (x:ℝ))) hs
  linarith only [h1,h2,h3]

/-- A GRH estimate uniform in every nonprincipal primitive character
of conductor at most x. No assumption on the untwisted prime count enters. -/
theorem primitive_nonprincipal_mangoldt_grh (hg : DirichletGRH) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ x : ℕ in atTop,
      ∀ d : ℕ, 0 < d → d ≤ x → ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive →
      χ ≠ 1 → ‖mangoldtTwist χ x‖ ≤ B * √(x:ℝ) * log (x:ℝ)^2 := by
  classical
  obtain ⟨c,hc,hfree,C,hC,hform⟩ := dirichletExplicitFormula
  obtain ⟨K,hK,hrec⟩ := exists_sum_norm_one_div_retainedCriticalZeroIndices_le hc
  refine ⟨5*C+9*K+2,by positivity,?_⟩
  filter_upwards [(tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop (1:ℝ))] with x hl
  change 1 ≤ log (x:ℝ) at hl
  intro d hd hdx χ hp hn
  let : NeZero d := ⟨hd.ne'⟩
  have hd3 := BombieriVinogradov.DirichletCharacter.three_le_level_of_ne_one χ hn
  have hx : 2 ≤ x := by omega
  have hx0 : 0 < x := by omega
  have hx2 : (2:ℝ) ≤ x := by exact_mod_cast hx
  have ht : (0:ℝ) < x := by positivity
  obtain ⟨e,he⟩ : ∃ e, IsExceptionalZeroChoice c χ e := by
    by_cases h : ∃ s, IsExceptionalZero c χ s
    · obtain ⟨s,hs⟩ := h
      exact ⟨some s,hs⟩
    · exact ⟨none,h⟩
  have hdata := hfree χ hn
  have hsum := hrec hd3 hn hp hdata.regularGap hdata.realUnique e he (x:ℝ) ht
  have hform' := (hform hn hx hx2 le_rfl e he).trans
    (mul_le_mul_of_nonneg_left (conductor_remainder hd3 hdx hl) hC.le)
  have hzero := (norm_grh_truncated_sum hg hn hp hx0 x e).trans
    (mul_le_mul_of_nonneg_left (hsum.trans (mul_le_mul_of_nonneg_left
      (conductor_logs hd3 hdx).1 hK.le)) (sqrt_nonneg _))
  have hex := norm_grh_exceptional hg hx0 he
  have h2 : 1 ≤ log (x:ℝ)^2 := one_le_pow₀ hl
  have h3 := le_mul_of_one_le_right (sqrt_nonneg (x:ℝ)) h2
  rw [mangoldtTwist_eq_characterChebyshevSum]
  let z := truncatedCriticalZeroSum χ x x e
  let y := exceptionalZeroContribution x e
  have h4 : ‖characterChebyshevSum x χ‖ ≤
      ‖characterChebyshevSum x χ + z + y‖ + ‖y‖ + ‖z‖ := by
    have hi := norm_sub_le (characterChebyshevSum x χ + z + y) y
    have hj := norm_sub_le (characterChebyshevSum x χ + z) z
    rw [add_sub_cancel_right] at hi hj
    exact hj.trans (add_le_add_left hi _)
  dsimp [z,y] at h4
  linarith only [h4,hform',hex,h3,hzero]

end PrimeShifts
