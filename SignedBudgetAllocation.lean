module
public import SignedWindowEnvelope
public import PNTSharpBudgetLimit
@[expose] public section

/-!
# Rounding a signed list and accounting for the discarded diagonal
-/

namespace PrimeShifts
open Filter Real
open scoped Topology

/-- The strict inequalities allow the normalized length to be fixed
before choosing the block. -/
theorem signed_coefficient_slack (c lam η : ℝ) (hc : 0 < c) (hc1 : c < 1)
    (hlam : 0 < lam) (hη : 0 < η) :
    ∃ a lam₀ δ : ℝ, 0 < a ∧ 0 < lam₀ ∧ lam₀ < lam ∧ 0 < δ ∧
      exp δ * signedMiss a < 1 - c ∧
      a * exp (-eulerMascheroniConstant) / lam₀ <
        exp (-eulerMascheroniConstant) * signedPhi c / lam + η := by
  let K := exp (-eulerMascheroniConstant)
  have hf : Tendsto (fun r : ℝ => (signedPhi c + r) * K / (lam - r)) (𝓝[>] 0)
      (𝓝 (K * signedPhi c / lam)) := by
    have hf : ContinuousAt (fun r : ℝ => (signedPhi c + r) * K / (lam - r)) 0 :=
      ContinuousAt.div (by fun_prop) (by fun_prop) (by simpa using hlam.ne')
    simpa only [add_zero, sub_zero, mul_comm (signedPhi c) K] using
      (hf.continuousWithinAt (s := Set.Ioi 0)).tendsto
  have hp : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  have hl : ∀ᶠ r : ℝ in 𝓝[>] 0, r < lam := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hlam)
  obtain ⟨r,hr,hrl,hB⟩ := (hp.and (hl.and
    (hf.eventually (gt_mem_nhds (lt_add_of_pos_right _ hη))))).exists
  have hs := signedPhi_budget_slack hc hc1
    (show signedPhi c < signedPhi c + r from lt_add_of_pos_right _ hr)
  have he : Tendsto (fun δ : ℝ => exp δ * signedMiss (signedPhi c + r)) (𝓝[>] 0)
      (𝓝 (signedMiss (signedPhi c + r))) := by
    simpa only [exp_zero, one_mul] using
      (continuous_exp.continuousWithinAt (x := (0:ℝ)) (s := Set.Ioi 0)).tendsto.mul_const
        (signedMiss (signedPhi c + r))
  obtain ⟨δ,hδ,heδ⟩ := (hp.and (he.eventually (gt_mem_nhds hs.2))).exists
  exact ⟨_,lam-r,δ,hs.1,sub_pos.mpr hrl,sub_lt_self lam hr,hδ,heδ,hB⟩

/-- Round down the final advertised budget. Charge one normalized
draw before using the prime supply. -/
theorem signed_floor_allocation (a S Phi W N Y L g lam B : ℝ)
    (hW : 0 < W)
    (hY : 0 < Y) (hL : 0 < L) (hg : 0 < g) (hlam : 0 < lam)
    (hsup : lam * Y ≤ N * L)
    (hnear : a * (S / Y) * (Phi / W * g) / lam + g/L < B) :
    a * (S * Phi) ≤ (⌊B * L / g⌋₊ : ℝ) * (N * W) := by
  let k : ℝ := ⌊B * L / g⌋₊
  have hf : B * L / g < k + 1 := Nat.lt_floor_add_one _
  have ht : a * (S / Y) * (Phi / W * g) / lam < k * g / L := by
    have h := (div_lt_iff₀ hg).mp hf
    have hB : B < (k+1) * g / L := (lt_div_iff₀ hL).mpr h
    linarith only [hnear,hB,show (k+1)*g/L = k*g/L + g/L by ring]
  have hu : a * S * Phi * L ≤ k * (lam * Y) * W := by
    field_simp at ht
    linarith only [ht]
  have hv := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hsup (show 0 ≤ k by unfold k; positivity)) hW.le
  change a * (S * Phi) ≤ k * (N * W)
  apply le_of_mul_le_mul_right _ hL
  linarith only [hu,hv]

end PrimeShifts
