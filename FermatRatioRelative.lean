module
public import FermatRank.MissLaw
@[expose] public section
namespace FermatRank
open Filter Real
open scoped Topology

set_option maxHeartbeats 400000 in
/-- The logarithmic-integral comparison retains the small threshold factor. -/
theorem liRatio_relative_to_threshold {ℓ : ℕ} {α : ℝ} (hℓ : 16 ≤ ℓ) :
    let Y : ℝ := (2 : ℝ) ^ ((ℓ : ℝ) / 2)
    let liRatio : ℝ :=
      (logIntegral Y - logIntegral (Y * (2 : ℝ) ^ (-vEll ℓ α / 2))) /
      (logIntegral Y - logIntegral (Y / Real.sqrt 2))
    |liRatio - phiCell (vEll ℓ α)| ≤ phiCell (vEll ℓ α) * (2 / (ℓ : ℝ)) := by
  intro Y liRatio
  set v := vEll ℓ α
  have hv0 : 0 ≤ v := le_max_left 0 _
  have hv1 : v ≤ 1 := max_le (by norm_num) (min_le_left 1 _)
  have hℓ16 : (16 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  have hℓpos : (0 : ℝ) < (ℓ : ℝ) := by linarith
  have hY_pos : 0 < Y := Real.rpow_pos_of_pos (by norm_num) _
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsq2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hY_ge8 : 8 ≤ Y := by
    calc (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) := by norm_num
      _ ≤ (2 : ℝ) ^ ((ℓ : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hsqrt_eq : Y / Real.sqrt 2 = Y * (2 : ℝ) ^ (-(1 : ℝ) / 2) := by
    rw [div_eq_mul_inv, Real.sqrt_eq_rpow, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    ring_nf
  have hYv_ge2 : 2 ≤ Y * (2 : ℝ) ^ (-v / 2) := by
    have h1 : (2 : ℝ) ^ (-(1 : ℝ) / 2) ≤ (2 : ℝ) ^ (-v / 2) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have hsq2_lt2 : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have h2 : 2 ≤ Y / Real.sqrt 2 := by rw [le_div_iff₀ hsq2]; linarith
    rw [hsqrt_eq] at h2
    exact le_trans h2 (mul_le_mul_of_nonneg_left h1 (le_of_lt hY_pos))
  have hYv_le_Y : Y * (2 : ℝ) ^ (-v / 2) ≤ Y := by
    have h1 : (2 : ℝ) ^ (-v / 2) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
    calc Y * (2 : ℝ) ^ (-v / 2) ≤ Y * 1 := mul_le_mul_of_nonneg_left h1 (le_of_lt hY_pos)
      _ = Y := mul_one _
  have hY1_ge2 : 2 ≤ Y / Real.sqrt 2 := by
    have hsq2_lt2 : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    rw [le_div_iff₀ hsq2]; linarith
  have hY1_le_Y : Y / Real.sqrt 2 ≤ Y := by
    have h1 : (1 : ℝ) ≤ Real.sqrt 2 := by
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt 2 := Real.sqrt_le_sqrt (by norm_num)
    exact div_le_self (le_of_lt hY_pos) h1
  have hbds_num := logIntegral_sub_bounds hYv_ge2 hYv_le_Y
  have hbds_den := logIntegral_sub_bounds hY1_ge2 hY1_le_Y
  have hlogY : Real.log Y = ((ℓ : ℝ) / 2) * Real.log 2 := Real.log_rpow (by norm_num) _
  have hlogY_pos : 0 < Real.log Y := by rw [hlogY]; positivity
  have hlogYv : Real.log (Y * (2 : ℝ) ^ (-v / 2)) = (((ℓ : ℝ) - v) / 2) * Real.log 2 := by
    rw [Real.log_mul (ne_of_gt hY_pos) (ne_of_gt (Real.rpow_pos_of_pos (by norm_num) _)),
      hlogY, Real.log_rpow (by norm_num)]
    ring
  have hlogY1 : Real.log (Y / Real.sqrt 2) = (((ℓ : ℝ) - 1) / 2) * Real.log 2 := by
    rw [Real.log_div (ne_of_gt hY_pos) (ne_of_gt hsq2), hlogY, Real.log_sqrt (by norm_num)]
    ring
  have hlogY1_pos : 0 < Real.log (Y / Real.sqrt 2) := by rw [hlogY1]; nlinarith
  have hlogYv_pos : 0 < Real.log (Y * (2 : ℝ) ^ (-v / 2)) := by rw [hlogYv]; nlinarith
  have hratio_log : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      Real.log Y / ((((ℓ : ℝ) - t) / 2) * Real.log 2) ≤ 1 + 2 / (ℓ : ℝ) := by
    intro t ht0 ht1
    rw [hlogY]
    have hden_pos : 0 < (((ℓ : ℝ) - t) / 2) * Real.log 2 := by nlinarith
    rw [div_le_iff₀ hden_pos]
    have h1 : (ℓ : ℝ) ≤ (1 + 2 / (ℓ : ℝ)) * ((ℓ : ℝ) - t) := by
      have : (1 + 2 / (ℓ : ℝ)) * ((ℓ : ℝ) - t) = (ℓ : ℝ) + (2 - t) - 2 * t / (ℓ : ℝ) := by
        field_simp [ne_of_gt hℓpos]; ring
      rw [this]
      have : 2 * t / (ℓ : ℝ) ≤ 1 := by rw [div_le_iff₀ hℓpos]; linarith
      linarith
    nlinarith
  set N := logIntegral Y - logIntegral (Y * (2 : ℝ) ^ (-v / 2))
  set D := logIntegral Y - logIntegral (Y / Real.sqrt 2)
  have hN_lo : Y * (1 - (2 : ℝ) ^ (-v / 2)) / Real.log Y ≤ N := by
    have : Y - Y * (2 : ℝ) ^ (-v / 2) = Y * (1 - (2 : ℝ) ^ (-v / 2)) := by ring
    rw [← this]; exact hbds_num.1
  have hN_hi : N ≤ (1 + 2 / (ℓ : ℝ)) * (Y * (1 - (2 : ℝ) ^ (-v / 2)) / Real.log Y) := by
    have h1 : Y - Y * (2 : ℝ) ^ (-v / 2) = Y * (1 - (2 : ℝ) ^ (-v / 2)) := by ring
    have h2 : 0 ≤ Y * (1 - (2 : ℝ) ^ (-v / 2)) := by linarith
    have h3 : (Y * (1 - (2 : ℝ) ^ (-v / 2))) / Real.log (Y * (2 : ℝ) ^ (-v / 2)) =
        (Real.log Y / Real.log (Y * (2 : ℝ) ^ (-v / 2))) * (Y * (1 - (2 : ℝ) ^ (-v / 2)) / Real.log Y) := by
      field_simp [ne_of_gt hlogY_pos, ne_of_gt hlogYv_pos]
    calc N ≤ (Y - Y * (2 : ℝ) ^ (-v / 2)) / Real.log (Y * (2 : ℝ) ^ (-v / 2)) := hbds_num.2
      _ = (Real.log Y / Real.log (Y * (2 : ℝ) ^ (-v / 2))) * (Y * (1 - (2 : ℝ) ^ (-v / 2)) / Real.log Y) := by
          rw [h1, h3]
      _ ≤ (1 + 2 / (ℓ : ℝ)) * (Y * (1 - (2 : ℝ) ^ (-v / 2)) / Real.log Y) := by
          apply mul_le_mul_of_nonneg_right _ (div_nonneg h2 (le_of_lt hlogY_pos))
          rw [hlogYv]; exact hratio_log v hv0 hv1
  have hD_lo : Y * (1 - (2 : ℝ) ^ (-(1 : ℝ) / 2)) / Real.log Y ≤ D := by
    have : Y - Y / Real.sqrt 2 = Y * (1 - (2 : ℝ) ^ (-(1 : ℝ) / 2)) := by rw [hsqrt_eq]; ring
    rw [← this]; exact hbds_den.1
  have hD_hi : D ≤ (1 + 2 / (ℓ : ℝ)) * (Y * (1 - (2 : ℝ) ^ (-(1 : ℝ) / 2)) / Real.log Y) := by
    have h1 : Y - Y / Real.sqrt 2 = Y * (1 - (2 : ℝ) ^ (-(1 : ℝ) / 2)) := by rw [hsqrt_eq]; ring
    have h2 : 0 ≤ Y * (1 - (2 : ℝ) ^ (-(1 : ℝ) / 2)) := by linarith
    have h3 : (Y * (1 - (2 : ℝ) ^ (-(1 : ℝ) / 2))) / Real.log (Y / Real.sqrt 2) =
        (Real.log Y / Real.log (Y / Real.sqrt 2)) * (Y * (1 - (2 : ℝ) ^ (-(1 : ℝ) / 2)) / Real.log Y) := by
      field_simp [ne_of_gt hlogY_pos, ne_of_gt hlogY1_pos]
    calc D ≤ (Y - Y / Real.sqrt 2) / Real.log (Y / Real.sqrt 2) := hbds_den.2
      _ = (Real.log Y / Real.log (Y / Real.sqrt 2)) * (Y * (1 - (2 : ℝ) ^ (-(1 : ℝ) / 2)) / Real.log Y) := by
          rw [h1, h3]
      _ ≤ (1 + 2 / (ℓ : ℝ)) * (Y * (1 - (2 : ℝ) ^ (-(1 : ℝ) / 2)) / Real.log Y) := by
          apply mul_le_mul_of_nonneg_right _ (div_nonneg h2 (le_of_lt hlogY_pos))
          rw [hlogY1]; exact hratio_log 1 (by norm_num) (le_refl 1)
  have h1m_pos : 0 < 1 - (2 : ℝ) ^ (-(1 : ℝ) / 2) := by
    have : (2 : ℝ) ^ (-(1 : ℝ) / 2) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
    linarith
  have hD_pos : 0 < D := lt_of_lt_of_le (by positivity) hD_lo
  have hphi_v_nn : 0 ≤ phiCell v := by
    unfold phiCell
    have : (2 : ℝ) ^ (-v / 2) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
    exact div_nonneg (by linarith) (le_of_lt h1m_pos)
  have hphi_v_le1 : phiCell v ≤ 1 := by
    unfold phiCell
    rw [div_le_one h1m_pos]
    have : (2 : ℝ) ^ (-(1 : ℝ) / 2) ≤ (2 : ℝ) ^ (-v / 2) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    linarith
  -- |N / D - phiCell v| ≤ 2 / ℓ
  have hND_sub_phiv : |liRatio - phiCell v| ≤ phiCell v * (2 / (ℓ : ℝ)) := by
    change |N / D - phiCell v| ≤ phiCell v * (2 / (ℓ : ℝ))
    have hphi_eq : phiCell v =
        (Y * (1 - (2 : ℝ) ^ (-v / 2)) / Real.log Y) /
        (Y * (1 - (2 : ℝ) ^ (-(1 : ℝ) / 2)) / Real.log Y) := by
      unfold phiCell
      field_simp [ne_of_gt hY_pos, ne_of_gt hlogY_pos, ne_of_gt h1m_pos]
    have hphi_mul : phiCell v * (Y * (1 - (2 : ℝ) ^ (-(1 : ℝ) / 2)) / Real.log Y) =
        Y * (1 - (2 : ℝ) ^ (-v / 2)) / Real.log Y := by
      unfold phiCell
      rw [show (1 - (2 : ℝ) ^ (-v / 2)) / (1 - (2 : ℝ) ^ (-(1 : ℝ) / 2)) *
          (Y * (1 - (2 : ℝ) ^ (-(1 : ℝ) / 2)) / Real.log Y) =
          Y * ((1 - (2 : ℝ) ^ (-v / 2)) / (1 - (2 : ℝ) ^ (-(1 : ℝ) / 2)) *
            (1 - (2 : ℝ) ^ (-(1 : ℝ) / 2))) / Real.log Y by ring,
        div_mul_cancel₀ _ (ne_of_gt h1m_pos)]
    have hupper : N / D ≤ (1 + 2 / (ℓ : ℝ)) * phiCell v := by
      rw [div_le_iff₀ hD_pos]
      calc N ≤ (1 + 2 / (ℓ : ℝ)) * (Y * (1 - (2 : ℝ) ^ (-v / 2)) / Real.log Y) := hN_hi
        _ = (1 + 2 / (ℓ : ℝ)) * phiCell v * (Y * (1 - (2 : ℝ) ^ (-(1 : ℝ) / 2)) / Real.log Y) := by
            rw [← hphi_mul]; ring
        _ ≤ (1 + 2 / (ℓ : ℝ)) * phiCell v * D :=
            mul_le_mul_of_nonneg_left hD_lo (by positivity)
    have hlower : phiCell v ≤ (1 + 2 / (ℓ : ℝ)) * (N / D) := by
      rw [mul_div_assoc', le_div_iff₀ hD_pos]
      calc phiCell v * D
          ≤ phiCell v * ((1 + 2 / (ℓ : ℝ)) * (Y * (1 - (2 : ℝ) ^ (-(1 : ℝ) / 2)) / Real.log Y)) :=
            mul_le_mul_of_nonneg_left hD_hi hphi_v_nn
        _ = (1 + 2 / (ℓ : ℝ)) * (Y * (1 - (2 : ℝ) ^ (-v / 2)) / Real.log Y) := by
            rw [← hphi_mul]; ring
        _ ≤ (1 + 2 / (ℓ : ℝ)) * N := mul_le_mul_of_nonneg_left hN_lo (by positivity)
    rw [abs_le]
    constructor
    · have h3 : (1 + 2 / (ℓ : ℝ)) * (phiCell v * (1 - 2 / (ℓ : ℝ))) ≤ phiCell v := by
        have hid : (1 + 2 / (ℓ : ℝ)) * (phiCell v * (1 - 2 / (ℓ : ℝ))) =
            phiCell v - phiCell v * (2 / (ℓ : ℝ)) ^ 2 := by ring
        rw [hid]
        have hsq : 0 ≤ phiCell v * (2 / (ℓ : ℝ)) ^ 2 := mul_nonneg hphi_v_nn (sq_nonneg _)
        linarith
      have h2 : phiCell v * (1 - 2 / (ℓ : ℝ)) ≤ N / D :=
        le_of_mul_le_mul_left (le_trans h3 hlower) (by positivity)
      linarith
    · linarith
  exact hND_sub_phiv

#print axioms liRatio_relative_to_threshold
end FermatRank
