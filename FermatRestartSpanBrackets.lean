module
public import FermatRestartPrediction
@[expose] public section

/-! # Inverting the short prime-count discrepancy at every nominal rank -/

namespace FermatRank


/-- The actual short prime-count error in the half-open window. -/
noncomputable def fermatShortCountError (p : ℕ) (y : ℝ) : ℝ :=
  |(primeSuccessorCount p y : ℝ) - y / Real.log (p : ℝ)|

/-- Every admissible rank is below the same cap; the square-root factor
allows the full dyadic block. -/
theorem fermatPredictionRank_le_cap {X S : ℝ} {i : ℕ} (hX : 0 ≤ X)
    (hi : i ∈ primeStartIndices X) {c : ℝ} (hc : fermatRestartAdmissible S i c) :
    fermatPredictionRank i c ≤ ⌊3 * Real.sqrt X * S⌋₊ := by
  have hS : 0 ≤ S := hc.1.le.trans hc.2.1
  have hp := ((mem_primeStartIndices_iff hX i).1 hi).2
  have hs : Real.sqrt (nthPrime i : ℝ) ≤ 2 * Real.sqrt X := by
    apply (Real.sqrt_le_iff).2
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt hX]
    linarith
  unfold fermatPredictionRank
  apply Nat.floor_mono
  calc
    _ ≤ S * (2 * Real.sqrt X) := mul_le_mul hc.2.1 hs (Real.sqrt_nonneg _) hS
    _ ≤ _ := by nlinarith only [mul_nonneg (Real.sqrt_nonneg X) hS]

/-- The actual short-window estimate controls the spans simultaneously,
including small ranks at which the lower comparison length can be negative. -/
theorem abs_primeSpan_sub_rank_log_le_of_shortError {X S : ℝ} (hX : 2 < X)
    (hL : 2 ≤ Real.log X) (hS : 1 ≤ S) {i k : ℕ}
    (hp : X < (nthPrime i : ℝ)) (hp2 : (nthPrime i : ℝ) ≤ 3 * X)
    (hk : 1 ≤ k) (hkcap : (k : ℝ) ≤ 3 * Real.sqrt X * S)
    (hcount : ∀ y : ℝ, 0 ≤ y → y ≤ 10 * Real.sqrt X * S * Real.log X →
      fermatShortCountError (nthPrime i) y ≤ Real.sqrt X / (S ^ 3 * Real.log X)) :
    |primeSpan i k - (k : ℝ) * Real.log (nthPrime i : ℝ)| ≤ 4 * Real.sqrt X / S ^ 3 := by
  let p : ℝ := nthPrime i
  let P := Real.sqrt X
  let L := Real.log X
  let l := Real.log p
  let e := P / (S ^ 3 * L)
  have hx : 0 < X := by linarith
  have hs : 0 < S := by linarith
  have hL0 : 0 < L := by dsimp [L]; linarith
  have hP : 0 < P := Real.sqrt_pos.2 hx
  have he : 0 < e := by dsimp [e]; positivity
  have hl0 : 0 < l := Real.log_pos (by change 1 < (nthPrime i : ℝ); linarith)
  have hl : l ≤ 2 * L := by
    have ht := Real.log_le_log (hx.trans hp) hp2
    rw [Real.log_mul (by norm_num) hx.ne'] at ht
    have h3 : Real.log 3 ≤ 2 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
      linarith
    change Real.log p ≤ Real.log 3 + L at ht
    linarith
  have hes : 2 * e ≤ P * S := by
    have hs3 : 1 ≤ S ^ 3 := one_le_pow₀ hS
    have hsl : 2 ≤ S ^ 3 * L := by
      have ht := mul_le_mul hs3 (show 2 ≤ L from hL) (by norm_num : (0 : ℝ) ≤ 2) (by positivity)
      nlinarith only [ht, hs3]
    have h2e : 2 * e ≤ P := by
      dsimp only [e]
      rw [← mul_div_assoc]
      exact (div_le_iff₀ (show 0 < S ^ 3 * L by positivity)).2 (by
        simpa only [mul_comm (2 : ℝ)] using mul_le_mul_of_nonneg_left hsl hP.le)
    exact h2e.trans (by nlinarith only [mul_nonneg hP.le (sub_nonneg.mpr hS)])
  have hupper : (k : ℝ) * l + 2 * e * l ≤ 10 * P * S * L := calc
    _ = ((k : ℝ) + 2 * e) * l := by ring
    _ ≤ (4 * P * S) * (2 * L) := mul_le_mul (by linarith only [hkcap, hes]) hl hl0.le (by positivity)
    _ ≤ _ := by nlinarith only [show 0 ≤ P * S * L by positivity]
  have hbracket : |primeSpan i k - (k : ℝ) * l| ≤ 2 * e * l := by
    apply abs_primeSpan_sub_le_of_count_bracket i k ((k : ℝ) * l) (2 * e * l) (by positivity) (by positivity)
    · intro hy
      have ht := hcount ((k : ℝ) * l - 2 * e * l) hy (by linarith [show 0 ≤ 2 * e * l by positivity])
      unfold fermatShortCountError at ht
      change |(primeSuccessorCount (nthPrime i) _ : ℝ) - ((k : ℝ) * l - 2 * e * l) / l| ≤ e at ht
      have heq : ((k : ℝ) * l - 2 * e * l) / l = k - 2 * e := by field_simp
      rw [heq] at ht
      exact_mod_cast (show (primeSuccessorCount (nthPrime i) _ : ℝ) < (k : ℝ) by
        linarith only [(abs_le.mp ht).2, he])
    · have ht := hcount ((k : ℝ) * l + 2 * e * l) (by positivity) hupper
      unfold fermatShortCountError at ht
      change |(primeSuccessorCount (nthPrime i) _ : ℝ) - ((k : ℝ) * l + 2 * e * l) / l| ≤ e at ht
      have heq : ((k : ℝ) * l + 2 * e * l) / l = k + 2 * e := by field_simp
      rw [heq] at ht
      exact_mod_cast (show (k : ℝ) ≤ (primeSuccessorCount (nthPrime i) _ : ℝ) by
        linarith only [(abs_le.mp ht).1, he])
  refine hbracket.trans ?_
  calc
    _ ≤ 2 * e * (2 * L) := mul_le_mul_of_nonneg_left hl (by positivity)
    _ = _ := by dsimp only [e, P]; field_simp; norm_num

end FermatRank
