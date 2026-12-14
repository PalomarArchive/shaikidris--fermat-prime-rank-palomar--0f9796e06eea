module
public import CompletePrimorial
@[expose] public section

/-!
# Absorbing the class-count error in the complete cover

Fix a coefficient K strictly larger than exp(-γ). At the selected radius,
the density log(log X)/(K log X W) leaves enough mass to remove the source
itself and both progression errors, uniformly in the reduced class.
-/

namespace PrimeShifts
open Filter Real
open scoped Topology

private theorem cover_margin_algebra (L A T w φ m S K C : ℝ)
    (hL : 0 < L) (hA : 0 < A) (hT : 0 < T) (hw : 0 < w)
    (hφ : 1 ≤ φ) (hK : 0 < K) (hC : 0 ≤ C)
    (hSL : 1 ≤ S * L) (hm : S * L^2 ≤ m)
    (h : T/L * (φ/w * A) * (1/K + (2*C+2/log 2+1)/A) ≤ 1) :
    2 * (C*S*L + 1/log 2/φ) + 1 ≤
      (1/T/φ - A/(K*L)/w) * (m*w) := by
  have hφ0 := zero_lt_one.trans_le hφ
  have h2 : 0 < log 2 := log_pos (by norm_num)
  let D := 2*C+2/log 2+1
  have hD : 0 < D := by unfold D; positivity
  have hs : 0 < S := pos_of_mul_pos_left (zero_lt_one.trans_le hSL) hL.le
  have h₁ : 2 * (C*S*L + 1/log 2/φ) + 1 ≤ D * (S*L) := by
    have hx := div_le_self (show 0 ≤ 1/log 2 by positivity) hφ
    have hy := mul_le_mul_of_nonneg_left hSL (show 0 ≤ 2/log 2 by positivity)
    dsimp [D]
    rw [show 2/log 2 = 2 * (1/log 2) by ring] at hy ⊢
    linarith only [hx,hy,hSL]
  have h₂ : D/L ≤ (1/T/φ - A/(K*L)/w) * w := by
    change T/L * (φ/w * A) * (1/K + D/A) ≤ 1 at h
    rw [sub_mul, div_mul_cancel₀ _ hw.ne']
    field_simp at h ⊢
    linarith only [h]
  calc
    _ ≤ _ := h₁
    _ = D/L * (S*L^2) := by field_simp
    _ ≤ D/L * m := mul_le_mul_of_nonneg_left hm (by positivity)
    _ ≤ ((1/T/φ - A/(K*L)/w) * w) * m :=
      mul_le_mul_of_nonneg_right h₂ (le_trans (by positivity) hm)
    _ = _ := by ring

/-- The rounded number of shifts of either sign per unit of modulus. -/
noncomputable def completeMultiplier (X : ℝ) : ℕ := ⌈√X * (log X)^2⌉₊

noncomputable def coverSlope (X K : ℝ) (w : ℕ) : ℝ :=
  log (log X) / (K * log X) / w

theorem cover_margin_eventually (C K : ℝ) (hC : 0 ≤ C)
    (hK : exp (-eulerMascheroniConstant) < K) :
    ∀ᶠ X : ℝ in atTop, ∀ w : ℕ, LargestCoverPrimorial X w →
      2*(C*√X*log X + 1/log 2/w.totient)+1 ≤
        (1/log (2*X)/w.totient - coverSlope X K w) *
          ((completeMultiplier X*w:ℕ):ℝ) := by
  obtain ⟨b,hb,hbK⟩ := exists_between hK
  have hk := (exp_pos _).trans hK
  let D := 2*C+2/log 2+1
  have hA : Tendsto (fun X : ℝ => log (log X)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_log_atTop
  have hs : Tendsto (fun X : ℝ => log 2 / log X) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_log_atTop
  have hd : Tendsto (fun X : ℝ => D / log (log X)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hA
  have hlim := (((tendsto_const_nhds (x := (1:ℝ))).add hs).mul_const b).mul
    ((tendsto_const_nhds (x := 1/K)).add hd)
  simp only [add_zero,one_mul,mul_one_div] at hlim
  have hnear := hlim.eventually (gt_mem_nhds ((div_lt_one hk).mpr hbK))
  filter_upwards [hnear, largestCoverPrimorial_totient_upper b hb,
      tendsto_log_atTop.eventually (eventually_gt_atTop 1),eventually_gt_atTop (2:ℝ)]
      with X hXb htot hL hX
  intro w hw
  have hwp : 0 < w := by obtain ⟨n,he⟩ := hw.1; rw [he]; exact primorial_pos _
  have hx : 0 < X := by linarith
  have hA0 := log_pos hL
  have hl : 0 < log X := by linarith
  have ht : 0 < log (2*X) := log_pos (by linarith)
  have hf : (1:ℝ) ≤ w.totient := by exact_mod_cast Nat.totient_pos.mpr hwp
  have hsl : 1 ≤ √X * log X :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_sqrt.mpr (by linarith)) hL.le
  rw [Nat.cast_mul]
  apply cover_margin_algebra _ _ _ _ _ _ _ _ _ hl hA0 ht (by positivity)
    hf hk hC hsl (Nat.le_ceil _)
  have h2 : 0 < log 2 := log_pos (by norm_num)
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (htot w hw)
    (div_pos ht hl).le) (by positivity)) ?_
  rw [show log (2*X) / log X = 1+log 2/log X by
    rw [log_mul (by norm_num) hx.ne']; field_simp; ring]
  exact hXb.le

end PrimeShifts
