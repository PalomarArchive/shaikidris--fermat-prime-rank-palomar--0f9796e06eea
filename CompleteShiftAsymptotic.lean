module
public import CompleteShiftRadius
public import CompleteShiftBlock
@[expose] public section

/-!
# The asymptotic complete cover from the progression input (2.5)
-/

namespace PrimeShifts
open Finset Real Filter
open scoped Topology

theorem complete_log_radius_eventually (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ X : ℝ in atTop, ∀ w : ℕ, LargestCoverPrimorial X w →
      2*log (4*((completeMultiplier X*w:ℕ)+1:ℝ)) ≤ (1+δ)*log X := by
  have hA : Tendsto (fun X : ℝ => log (log X)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_log_atTop
  have hl : Tendsto (fun X : ℝ => log X / log (log X)) atTop atTop :=
    reduced_window_ratio_tendsto.comp tendsto_log_atTop
  filter_upwards [eventually_gt_atTop (2:ℝ),tendsto_log_atTop.eventually (eventually_gt_atTop 1),
    tendsto_log_atTop.eventually (eventually_ge_atTop (6*log 16/δ)),
    hA.eventually (eventually_ge_atTop (6/δ)),hl.eventually (eventually_ge_atTop (12/δ))]
    with X hX hL hb ha ht
  intro w hw
  have hlog := log_pos hL
  have h₁ := (div_le_iff₀ hδ).mp hb
  have h₂ := (div_le_iff₀ hδ).mp ha
  have h₃ := (div_le_div_iff₀ hδ hlog).mp ht
  have h₄ : 6 * log X / log (log X) ≤ δ * log X := by
    apply (div_le_iff₀ hlog).mpr
    linarith only [mul_le_mul_of_nonneg_left h₂ (by linarith : 0 ≤ log X)]
  apply (complete_radius_bounds X w hX hL hw).2.trans
  rw [mul_div_assoc] at h₄ ⊢
  linarith only [h₁,h₃,h₄]

private theorem cover_budget_rounding (L A T K η : ℝ) (w : ℕ)
    (hL : 1 ≤ L) (hA : 0 < A) (hk : 0 < K) (hw : 0 < w)
    (hη : 0 < η) (ht : 0 ≤ T) (hT : T ≤ (1+η/(2*K))*L)
    (hlarge : 2/η ≤ L/A) :
    (⌈T / (A/(K*L)/w*w)⌉₊ : ℝ) ≤ (K+η) * L^2 / A := by
  have hl := zero_lt_one.trans_le hL
  rw [div_mul_cancel₀ _ (show (w:ℝ) ≠ 0 by positivity)]
  refine (Nat.ceil_lt_add_one (by positivity)).le.trans ?_
  have h₁ : A ≤ η/2 * L^2 := by
    have h := (div_le_div_iff₀ hη hA).mp hlarge
    linarith only [h,mul_le_mul_of_nonneg_left (show L ≤ L^2 by nlinarith) hη.le]
  have h₂ := mul_le_mul_of_nonneg_right hT (show 0 ≤ K*L by positivity)
  field_simp at h₂ ⊢
  linarith only [h₁,mul_le_mul_of_nonneg_right h₂ hl.le]


/-- Uniformity in the modulus is part of this hypothesis. The additive
constant B allows either conventional normalization of the logarithmic
integral. -/
def CompleteProgressionEstimate : Prop :=
  ∃ B C : ℝ, 0 ≤ C ∧ ∀ᶠ X : ℝ in atTop, ∀ w : ℕ, LargestCoverPrimorial X w →
    ∀ n : ℕ, n.Coprime w → ∀ z : ℝ, X ≤ z → z ≤ 2*X →
      |(primeClassPrefix w n ⌊z⌋₊:ℝ) - progressionMain w B z| ≤ C * √X * log X

/-- Parts (a) and (b) on every admissible block, with arbitrary positive
slack on the leading coefficient. This theorem assumes (2.5). -/
theorem complete_cover_from_progressions (hprog : CompleteProgressionEstimate)
    (η : ℝ) (hη : 0 < η) :
    ∀ᶠ X : ℝ in atTop, ∀ w : ℕ, LargestCoverPrimorial X w →
      ∀ Y : ℝ, ((completeMultiplier X*w:ℕ):ℝ) ≤ Y → Y ≤ X →
        ∃ H : Finset ℤ, AdmissibleShifts ((completeMultiplier X*w:ℕ):ℝ) H ∧
          (H.card:ℝ) ≤ (exp (-eulerMascheroniConstant) + η) * (log X)^2 / log (log X) ∧
          (∀ n ∈ Ioc ⌊X⌋₊ ⌊X+Y⌋₊, n.Coprime w →
            ∃ h ∈ H, ∃ q ∈ primesInBlock X Y, (n:ℤ)+h = q) ∧
          coveredPrimesInBlock X Y H = primesInBlock X Y := by
  obtain ⟨B,C,hC,hest⟩ := hprog
  let K := exp (-eulerMascheroniConstant) + η/2
  have hK : exp (-eulerMascheroniConstant) < K := by unfold K; linarith
  have hk := (exp_pos _).trans hK
  have hl : Tendsto (fun X : ℝ => log X / log (log X)) atTop atTop :=
    reduced_window_ratio_tendsto.comp tendsto_log_atTop
  filter_upwards [hest,cover_margin_eventually C K hC hK,
    complete_log_radius_eventually (η/2/(2*K)) (by positivity),
    hl.eventually (eventually_ge_atTop (2/(η/2))),
    tendsto_log_atTop.eventually (eventually_gt_atTop 1),
    eventually_gt_atTop (2:ℝ)] with X he hm hb hlX hL hX
  intro w hw Y hY hYX
  have hx : 0 < X := by linarith
  have hA := log_pos hL
  have hL0 : 0 < log X := by linarith
  have hw0 : 0 < w := by obtain ⟨n,h⟩ := hw.1; rw [h]; exact primorial_pos _
  have hm0 : 0 < completeMultiplier X := Nat.ceil_pos.mpr (by positivity)
  have hwX : w ≤ ⌊X⌋₊ :=
    (Nat.le_mul_of_pos_left w hm0).trans (Nat.le_floor (hY.trans hYX))
  have hr := complete_radius_bounds X w hX hL hw
  have hρ : 0 < coverSlope X K w := by unfold coverSlope; positivity
  obtain ⟨H,hH,hcard,hall,hprimes⟩ := complete_real_block_from_progression X Y B
    (C*√X*log X) _ _ w hX.le hm0 hw0 hwX hr.1 hY hYX (by positivity) hρ
    (he w hw) (hm w hw)
  refine ⟨H,hH, (Nat.cast_le (α := ℝ)).mpr hcard |>.trans ?_,hall,hprimes⟩
  rw [show exp (-eulerMascheroniConstant) + η = K + η/2 by dsimp [K]; ring]
  exact cover_budget_rounding _ _ _ K (η/2) w hL.le hA hk hw0 (by positivity)
    (mul_nonneg (by norm_num) (log_nonneg (by
      have h : 0 ≤ ((completeMultiplier X*w:ℕ):ℝ) := by positivity
      linarith))) (hb w hw) hlX


/-- The selected radius fits every fixed exponent above one half. -/
theorem complete_radius_fits (θ : ℝ) (hθ : 1/2 < θ) :
    ∀ᶠ X : ℝ in atTop, ∀ w : ℕ, LargestCoverPrimorial X w →
      ((completeMultiplier X*w:ℕ):ℝ) ≤ X ^ θ := by
  filter_upwards [complete_log_radius_eventually (2*θ-1) (by linarith),
    eventually_gt_atTop (1:ℝ)] with X hr hX
  intro w hw
  have hx : 0 < X := by linarith
  let R : ℝ := ((completeMultiplier X*w:ℕ):ℝ)
  have hn : 0 ≤ R := by unfold R; positivity
  have hl : log (4*(R+1)) ≤ log X * θ := by
    have h := hr w hw
    change 2*log (4*(R+1)) ≤ _ at h
    linarith only [h]
  refine le_trans (show R ≤ 4*(R+1) by linarith) ?_
  rw [Real.rpow_def_of_pos hx]
  exact (log_le_iff_le_exp (by positivity)).mp hl

/-- The power block of part (a) with its actual prime sources and targets. -/
theorem complete_power_cover_from_progressions (hprog : CompleteProgressionEstimate)
    (θ η : ℝ) (hθ : 1/2 < θ) (hθ1 : θ ≤ 1) (hη : 0 < η) :
    ∀ᶠ X : ℝ in atTop, ∀ w : ℕ, LargestCoverPrimorial X w →
      ∃ H : Finset ℤ, AdmissibleShifts ((completeMultiplier X*w:ℕ):ℝ) H ∧
        (H.card:ℝ) ≤ (exp (-eulerMascheroniConstant) + η) * (log X)^2 / log (log X) ∧
        coveredPrimesInBlock X (X^θ) H = primesInBlock X (X^θ) := by
  filter_upwards [complete_cover_from_progressions hprog η hη,complete_radius_fits θ hθ,
    eventually_ge_atTop (1:ℝ)] with X h hf hx
  intro w hw
  have hY : X ^ θ ≤ X := by simpa using rpow_le_rpow_of_exponent_le hx hθ1
  obtain ⟨H,hH,hcard,_,hc⟩ := h w hw (X^θ) (hf w hw) hY
  exact ⟨H,hH,hcard,hc⟩

end PrimeShifts
