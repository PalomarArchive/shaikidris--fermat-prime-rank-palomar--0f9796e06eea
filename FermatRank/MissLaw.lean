module
public import FermatRank.Definitions
public import FermatRank.PrefixCutoff
public import FermatRank.BitCellCrossing
public import FermatRank.CohortPrimeMass
public import Mathlib.Tactic
@[expose] public section

/-!
# Theorem 2(2): Bit-Cell Miss Probability Law (P3-T7, Release-1 Root 2)

Proves `bitCellMissProb_asymptotic_proved`, closing the second Release-1 root
`FermatRank.bitCellMissProb_asymptotic` from `ShortIntervalPrimeGrid`,
`FermatRank.PrefixCutoff`, `FermatRank.BitCellCrossing`, and
`FermatRank.CohortPrimeMass`.
-/

namespace FermatRank

open Filter Real

/-- Bit-cell logarithmic coordinate `τ_ℓ(p) = ℓ - 2 * log p / log 2`. -/
noncomputable def tauCoord (ℓ : ℕ) (p : ℕ) : ℝ :=
  (ℓ : ℝ) - 2 * Real.log (p : ℝ) / Real.log 2

/-- For `Y / √2 ≤ p < Y` with `Y = 2^(ℓ/2)`, we have `0 < tauCoord ℓ p ≤ 1` and
`Real.log p = ((ℓ - tauCoord ℓ p) / 2) * Real.log 2`. -/
theorem tauCoord_bounds {ℓ p : ℕ}
    (hlo : (2 : ℝ) ^ ((ℓ : ℝ) / 2) / Real.sqrt 2 ≤ (p : ℝ))
    (hhi : (p : ℝ) < (2 : ℝ) ^ ((ℓ : ℝ) / 2)) :
    0 < tauCoord ℓ p ∧ tauCoord ℓ p ≤ 1 ∧
      Real.log (p : ℝ) = (((ℓ : ℝ) - tauCoord ℓ p) / 2) * Real.log 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hY_pos : 0 < (2 : ℝ) ^ ((ℓ : ℝ) / 2) := Real.rpow_pos_of_pos (by norm_num) _
  have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hp_pos : (0 : ℝ) < (p : ℝ) := lt_of_lt_of_le (div_pos hY_pos hsq2_pos) hlo
  have hlog_hi : Real.log (p : ℝ) < ((ℓ : ℝ) / 2) * Real.log 2 := by
    calc Real.log (p : ℝ) < Real.log ((2 : ℝ) ^ ((ℓ : ℝ) / 2)) := Real.log_lt_log hp_pos hhi
      _ = ((ℓ : ℝ) / 2) * Real.log 2 := Real.log_rpow (by norm_num) _
  have hlog_lo : (((ℓ : ℝ) - 1) / 2) * Real.log 2 ≤ Real.log (p : ℝ) := by
    calc (((ℓ : ℝ) - 1) / 2) * Real.log 2
        = Real.log ((2 : ℝ) ^ ((ℓ : ℝ) / 2) / Real.sqrt 2) := by
            rw [Real.log_div (ne_of_gt hY_pos) (ne_of_gt hsq2_pos),
              Real.log_rpow (by norm_num), Real.log_sqrt (by norm_num)]
            ring
      _ ≤ Real.log (p : ℝ) := Real.log_le_log (div_pos hY_pos hsq2_pos) hlo
  refine ⟨?_, ?_, ?_⟩
  · unfold tauCoord
    have : 2 * Real.log (p : ℝ) / Real.log 2 < (ℓ : ℝ) := by
      rw [div_lt_iff₀ hlog2]; linarith
    linarith
  · unfold tauCoord
    have : (ℓ : ℝ) - 1 ≤ 2 * Real.log (p : ℝ) / Real.log 2 := by
      rw [le_div_iff₀ hlog2]; linarith
    linarith
  · unfold tauCoord
    field_simp [ne_of_gt hlog2]
    ring

/-- Equivalence between `tauCoord ℓ p ≤ v` and `Y * 2^(-v/2) ≤ p`. -/
theorem tauCoord_le_iff {ℓ p : ℕ} {v : ℝ} (hp : 0 < p) :
    tauCoord ℓ p ≤ v ↔ (2 : ℝ) ^ ((ℓ : ℝ) / 2) * (2 : ℝ) ^ (-v / 2) ≤ (p : ℝ) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hrhs_pos : 0 < (2 : ℝ) ^ ((ℓ : ℝ) / 2) * (2 : ℝ) ^ (-v / 2) := by positivity
  rw [← Real.log_le_log_iff hrhs_pos hp_pos,
    Real.log_mul (ne_of_gt (Real.rpow_pos_of_pos (by norm_num) _))
      (ne_of_gt (Real.rpow_pos_of_pos (by norm_num) _)),
    Real.log_rpow (by norm_num), Real.log_rpow (by norm_num)]
  unfold tauCoord
  constructor <;> intro h
  · have h1 : (ℓ : ℝ) - v ≤ 2 * Real.log (p : ℝ) / Real.log 2 := by linarith
    have h2 := (le_div_iff₀ hlog2).mp h1
    linarith
  · have h1 : ((ℓ : ℝ) - v) * Real.log 2 ≤ 2 * Real.log (p : ℝ) := by linarith
    have h2 : (ℓ : ℝ) - v ≤ 2 * Real.log (p : ℝ) / Real.log 2 := (le_div_iff₀ hlog2).mpr h1
    linarith

/-- Leading-term approximation of the prefix window length:
`|((prefixCutoff ℓ p - p : ℕ) : ℝ) / log p - gEll ℓ (tauCoord ℓ p) * √p| ≤ 8 * ℓ`. -/
theorem hLen_div_log_sub_gEll_le {ℓ p : ℕ} (hℓ : 16 ≤ ℓ)
    (hlo : (2 : ℝ) ^ ((ℓ : ℝ) / 2) / Real.sqrt 2 ≤ (p : ℝ))
    (hhi : (p : ℝ) < (2 : ℝ) ^ ((ℓ : ℝ) / 2)) :
    let hLen : ℝ := ((prefixCutoff ℓ p - p : ℕ) : ℝ)
    |hLen / Real.log (p : ℝ) - gEll ℓ (tauCoord ℓ p) * Real.sqrt (p : ℝ)| ≤ 8 * (ℓ : ℝ) := by
  intro hLen
  have hℓpos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (by omega : 0 < ℓ)
  have hℓ16 : (16 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsq2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  obtain ⟨hτ0, hτ1, hlogp_eq⟩ := tauCoord_bounds hlo hhi
  set τ := tauCoord ℓ p
  set u := scanWidth ℓ + 1
  have hu_eq : (u : ℝ) = (ℓ : ℝ) ^ 2 / 64 + dEll ℓ := scanWidth_add_one_eq ℓ
  obtain ⟨hd1, hd2⟩ := dEll_bounds ℓ
  have hp_pos : (0 : ℝ) < (p : ℝ) := lt_of_lt_of_le (by positivity) hlo
  have hlogp_pos : 0 < Real.log (p : ℝ) := by
    rw [hlogp_eq]; nlinarith
  have hlogp_lb : (ℓ : ℝ) / 8 ≤ Real.log (p : ℝ) := by
    rw [hlogp_eq]
    have hlog2_lb : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    nlinarith
  -- Exact identity: √(8 * u * p) / log p = gEll ℓ τ * √p
  have hrad_eq : Real.sqrt (8 * (u : ℝ) * (p : ℝ)) / Real.log (p : ℝ) =
      gEll ℓ τ * Real.sqrt (p : ℝ) := by
    have h8u : 8 * (u : ℝ) * (p : ℝ) =
        ((ℓ : ℝ) ^ 2 / 8) * (1 + 64 * dEll ℓ / (ℓ : ℝ) ^ 2) * (p : ℝ) := by
      rw [hu_eq]; field_simp [ne_of_gt hℓpos]; ring
    rw [h8u, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
    have hsq_coeff : Real.sqrt ((ℓ : ℝ) ^ 2 / 8) = (ℓ : ℝ) / (2 * Real.sqrt 2) := by
      rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (le_of_lt hℓpos)]
      have h8 : Real.sqrt 8 = 2 * Real.sqrt 2 := by
        rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
          Real.sqrt_sq (by norm_num)]
      rw [h8]
    rw [hsq_coeff, hlogp_eq]
    unfold gEll cStar
    have hℓτ : (ℓ : ℝ) - τ ≠ 0 := by linarith
    field_simp [ne_of_gt hsq2, ne_of_gt hlog2, hℓτ]
  -- Bound |hLen - √(8 * u * p)| ≤ ℓ^2
  have hhLen_eq : hLen = (2 * u : ℝ) + (Nat.sqrt (8 * u * p - 1) : ℝ) := by
    dsimp [hLen, prefixCutoff, u]
    have hsub : p + 2 * (scanWidth ℓ + 1) + Nat.sqrt (8 * (scanWidth ℓ + 1) * p - 1) - p =
        2 * (scanWidth ℓ + 1) + Nat.sqrt (8 * (scanWidth ℓ + 1) * p - 1) := by omega
    rw [hsub]
    push_cast
    ring
  have hsqrt_le : (Nat.sqrt (8 * u * p - 1) : ℝ) ≤ Real.sqrt (8 * (u : ℝ) * (p : ℝ)) := by
    have h1 : (Nat.sqrt (8 * u * p - 1)) ^ 2 ≤ 8 * u * p - 1 := by
      simpa [sq] using Nat.sqrt_le (8 * u * p - 1)
    have h2 : (Nat.sqrt (8 * u * p - 1)) ^ 2 ≤ 8 * u * p := le_trans h1 (Nat.sub_le _ _)
    have h3 : ((Nat.sqrt (8 * u * p - 1) : ℝ)) ^ 2 ≤ 8 * (u : ℝ) * (p : ℝ) := by exact_mod_cast h2
    exact le_trans (le_of_eq (Real.sqrt_sq (Nat.cast_nonneg _)).symm) (Real.sqrt_le_sqrt h3)
  have hsqrt_ge : Real.sqrt (8 * (u : ℝ) * (p : ℝ)) - 1 ≤ (Nat.sqrt (8 * u * p - 1) : ℝ) := by
    have h1 : 8 * u * p - 1 < (Nat.sqrt (8 * u * p - 1) + 1) ^ 2 := by
      simpa [sq] using Nat.lt_succ_sqrt (8 * u * p - 1)
    have h2 : 8 * u * p ≤ (Nat.sqrt (8 * u * p - 1) + 1) ^ 2 := by omega
    have h3 : 8 * (u : ℝ) * (p : ℝ) ≤ ((Nat.sqrt (8 * u * p - 1) : ℝ) + 1) ^ 2 := by
      exact_mod_cast h2
    have h4 : Real.sqrt (8 * (u : ℝ) * (p : ℝ)) ≤ (Nat.sqrt (8 * u * p - 1) : ℝ) + 1 := by
      calc Real.sqrt (8 * (u : ℝ) * (p : ℝ))
          ≤ Real.sqrt (((Nat.sqrt (8 * u * p - 1) : ℝ) + 1) ^ 2) := Real.sqrt_le_sqrt h3
        _ = (Nat.sqrt (8 * u * p - 1) : ℝ) + 1 := Real.sqrt_sq (by positivity)
    linarith
  have h2u_le : (2 * u : ℝ) ≤ (ℓ : ℝ) ^ 2 := by
    rw [hu_eq]; nlinarith
  have hdiff_le : |hLen - Real.sqrt (8 * (u : ℝ) * (p : ℝ))| ≤ (ℓ : ℝ) ^ 2 := by
    rw [hhLen_eq, abs_le]
    have hu_nn : (0 : ℝ) ≤ (2 * u : ℝ) := by positivity
    constructor <;> nlinarith
  rw [← hrad_eq, ← sub_div, abs_div, abs_of_pos hlogp_pos]
  calc
    |hLen - Real.sqrt (8 * (u : ℝ) * (p : ℝ))| / Real.log (p : ℝ)
      ≤ (ℓ : ℝ) ^ 2 / ((ℓ : ℝ) / 8) :=
        le_trans (div_le_div_of_nonneg_right hdiff_le (le_of_lt hlogp_pos))
          (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hlogp_lb)
    _ = 8 * (ℓ : ℝ) := by field_simp [ne_of_gt hℓpos]

/-- Lower bound on the slope of `gEll ℓ`: for `16 ≤ ℓ` and `τ₂ ≤ τ₁ ≤ 2`,
`(cStar / (2 * ℓ)) * (τ₁ - τ₂) ≤ gEll ℓ τ₁ - gEll ℓ τ₂`. -/
theorem gEll_sub_ge {ℓ : ℕ} {τ₁ τ₂ : ℝ} (hℓ : 16 ≤ ℓ)
    (h1_lo : -1 ≤ τ₁) (h1_hi : τ₁ ≤ 2) (h2_lo : -1 ≤ τ₂) (h2_hi : τ₂ ≤ 2) (hle : τ₂ ≤ τ₁) :
    (cStar / (2 * (ℓ : ℝ))) * (τ₁ - τ₂) ≤ gEll ℓ τ₁ - gEll ℓ τ₂ := by
  have hℓ16 : (16 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  have hℓpos : (0 : ℝ) < (ℓ : ℝ) := by linarith
  have h1pos : 0 < (ℓ : ℝ) - τ₁ := by linarith
  have h2pos : 0 < (ℓ : ℝ) - τ₂ := by linarith
  have hc_pos : 0 < cStar := cStar_pos
  have hsq_ge1 : 1 ≤ Real.sqrt (1 + 64 * dEll ℓ / (ℓ : ℝ) ^ 2) := by
    have hd : 1 ≤ dEll ℓ := (dEll_bounds ℓ).1
    have hnn : (0 : ℝ) ≤ 64 * dEll ℓ / (ℓ : ℝ) ^ 2 := by positivity
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (1 + 64 * dEll ℓ / (ℓ : ℝ) ^ 2) := Real.sqrt_le_sqrt (by linarith)
  have hident : gEll ℓ τ₁ - gEll ℓ τ₂ =
      cStar * Real.sqrt (1 + 64 * dEll ℓ / (ℓ : ℝ) ^ 2) *
        ((ℓ : ℝ) * (τ₁ - τ₂) / (((ℓ : ℝ) - τ₁) * ((ℓ : ℝ) - τ₂))) := by
    unfold gEll
    field_simp [ne_of_gt h1pos, ne_of_gt h2pos]
    ring
  rw [hident]
  have hden_le : ((ℓ : ℝ) - τ₁) * ((ℓ : ℝ) - τ₂) ≤ 2 * (ℓ : ℝ) ^ 2 := by nlinarith
  have hfrac : (τ₁ - τ₂) / (2 * (ℓ : ℝ)) ≤
      (ℓ : ℝ) * (τ₁ - τ₂) / (((ℓ : ℝ) - τ₁) * ((ℓ : ℝ) - τ₂)) := by
    have hnn : 0 ≤ (ℓ : ℝ) * (τ₁ - τ₂) := mul_nonneg (le_of_lt hℓpos) (by linarith)
    calc (τ₁ - τ₂) / (2 * (ℓ : ℝ))
        = (ℓ : ℝ) * (τ₁ - τ₂) / (2 * (ℓ : ℝ) ^ 2) := by field_simp [ne_of_gt hℓpos]
      _ ≤ (ℓ : ℝ) * (τ₁ - τ₂) / (((ℓ : ℝ) - τ₁) * ((ℓ : ℝ) - τ₂)) :=
          div_le_div_of_nonneg_left hnn (mul_pos h1pos h2pos) hden_le
  have h1 : cStar * ((τ₁ - τ₂) / (2 * (ℓ : ℝ))) ≤
      cStar * ((ℓ : ℝ) * (τ₁ - τ₂) / (((ℓ : ℝ) - τ₁) * ((ℓ : ℝ) - τ₂))) :=
    mul_le_mul_of_nonneg_left hfrac (le_of_lt hc_pos)
  have h2 : cStar * ((ℓ : ℝ) * (τ₁ - τ₂) / (((ℓ : ℝ) - τ₁) * ((ℓ : ℝ) - τ₂))) ≤
      cStar * Real.sqrt (1 + 64 * dEll ℓ / (ℓ : ℝ) ^ 2) *
        ((ℓ : ℝ) * (τ₁ - τ₂) / (((ℓ : ℝ) - τ₁) * ((ℓ : ℝ) - τ₂))) := by
    have hnn : 0 ≤ (ℓ : ℝ) * (τ₁ - τ₂) / (((ℓ : ℝ) - τ₁) * ((ℓ : ℝ) - τ₂)) :=
      div_nonneg (mul_nonneg (le_of_lt hℓpos) (by linarith)) (le_of_lt (mul_pos h1pos h2pos))
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (le_of_lt hc_pos) hsq_ge1) hnn
  have heq : (cStar / (2 * (ℓ : ℝ))) * (τ₁ - τ₂) = cStar * ((τ₁ - τ₂) / (2 * (ℓ : ℝ))) := by ring
  linarith

/-- Thin-strip prime count: for any `v ∈ [0, 1]` and `0 < δ ≤ 1/2`, the number of
`i ∈ refPrimeIndices ℓ` with `|tauCoord ℓ (nthPrime i) - v| ≤ δ` is at most
`2 * Y * δ + 3` where `Y = 2^(ℓ/2)`. -/
theorem thin_strip_card_le {ℓ : ℕ} {v δ : ℝ}
    (hv0 : 0 ≤ v) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    let Y : ℝ := (2 : ℝ) ^ ((ℓ : ℝ) / 2)
    (((refPrimeIndices ℓ).filter fun i => |tauCoord ℓ (nthPrime i) - v| ≤ δ).card : ℝ) ≤
      2 * Y * δ + 3 := by
  intro Y
  set a : ℝ := Y * (2 : ℝ) ^ (-(v + δ) / 2)
  set b : ℝ := Y * (2 : ℝ) ^ (-(v - δ) / 2)
  set S := (refPrimeIndices ℓ).filter fun i => |tauCoord ℓ (nthPrime i) - v| ≤ δ
  have hinj : Function.Injective nthPrime :=
    (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective
  have himg_sub : S.image nthPrime ⊆ Finset.Icc ⌊a⌋₊ ⌈b⌉₊ := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨i, hi, rfl⟩
    simp only [S, refPrimeIndices, Finset.mem_filter] at hi
    rcases hi with ⟨⟨_, hlo, _⟩, hstrip⟩
    rw [abs_le] at hstrip
    have hp_pos : 0 < nthPrime i := (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i).pos
    have hle_b : (nthPrime i : ℝ) ≤ b := by
      have h1 : v - δ ≤ tauCoord ℓ (nthPrime i) := by linarith
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hp_r : (0 : ℝ) < (nthPrime i : ℝ) := by exact_mod_cast hp_pos
      have hb_pos : 0 < b := by positivity
      rw [← Real.log_le_log_iff hp_r hb_pos]
      have hlogb : Real.log b = (((ℓ : ℝ) - (v - δ)) / 2) * Real.log 2 := by
        dsimp [b, Y]
        rw [Real.log_mul (ne_of_gt (Real.rpow_pos_of_pos (by norm_num) _))
          (ne_of_gt (Real.rpow_pos_of_pos (by norm_num) _)),
          Real.log_rpow (by norm_num), Real.log_rpow (by norm_num)]
        ring
      rw [hlogb]
      unfold tauCoord at h1
      have h2 : 2 * Real.log (nthPrime i : ℝ) / Real.log 2 ≤ (ℓ : ℝ) - (v - δ) := by linarith
      have h3 := (div_le_iff₀ hlog2).mp h2
      linarith
    have hge_a : a ≤ (nthPrime i : ℝ) := (tauCoord_le_iff hp_pos).mp (by linarith)
    rw [Finset.mem_Icc]
    refine ⟨Nat.floor_le_of_le hge_a, ?_⟩
    exact Nat.le_of_not_lt fun h => by
      have : (⌈b⌉₊ : ℝ) < (nthPrime i : ℝ) := by exact_mod_cast h
      linarith [Nat.le_ceil b]
  have hcard_le : S.card ≤ (Finset.Icc ⌊a⌋₊ ⌈b⌉₊).card := by
    calc S.card = (S.image nthPrime).card := (Finset.card_image_of_injective S hinj).symm
      _ ≤ (Finset.Icc ⌊a⌋₊ ⌈b⌉₊).card := Finset.card_le_card himg_sub
  have hIcc_le : ((Finset.Icc ⌊a⌋₊ ⌈b⌉₊).card : ℝ) ≤ b - a + 3 := by
    rw [Nat.card_Icc]
    have ha_nn : 0 ≤ a := by positivity
    have hb_nn : 0 ≤ b := by positivity
    have hfl : a - 1 ≤ (⌊a⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one a]
    have hcl : (⌈b⌉₊ : ℝ) ≤ b + 1 := by linarith [Nat.ceil_lt_add_one hb_nn]
    have hab : ⌊a⌋₊ ≤ ⌈b⌉₊ := by
      have : a ≤ b := by
        dsimp [a, b]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      exact Nat.floor_le_of_le (le_trans this (Nat.le_ceil b))
    have hcast : ((⌈b⌉₊ + 1 - ⌊a⌋₊ : ℕ) : ℝ) = (⌈b⌉₊ : ℝ) + 1 - (⌊a⌋₊ : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
    rw [hcast]
    linarith
  -- Bound b - a ≤ 2 * Y * δ
  have hba_le : b - a ≤ 2 * Y * δ := by
    have hY_pos : 0 < Y := Real.rpow_pos_of_pos (by norm_num) _
    have h2v : (2 : ℝ) ^ (-v / 2) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
    have hx : 0 ≤ δ * Real.log 2 / 2 := by positivity
    have hx_le : δ * Real.log 2 / 2 ≤ 1 / 2 := by
      have hlog2_lt1 : Real.log 2 < 1 := by
        rw [Real.log_lt_iff_lt_exp (by norm_num)]
        linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
      nlinarith
    have hexp_hi : (2 : ℝ) ^ (δ / 2) ≤ 1 + 2 * (δ * Real.log 2 / 2) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hu : Real.log 2 * (δ / 2) = δ * Real.log 2 / 2 := by ring
      rw [hu]
      have h1 : 1 - δ * Real.log 2 / 2 ≤ Real.exp (-(δ * Real.log 2 / 2)) := by
        linarith [Real.add_one_le_exp (-(δ * Real.log 2 / 2))]
      have hmul : (1 - δ * Real.log 2 / 2) * Real.exp (δ * Real.log 2 / 2) ≤ 1 := by
        calc (1 - δ * Real.log 2 / 2) * Real.exp (δ * Real.log 2 / 2)
            ≤ Real.exp (-(δ * Real.log 2 / 2)) * Real.exp (δ * Real.log 2 / 2) :=
              mul_le_mul_of_nonneg_right h1 (le_of_lt (Real.exp_pos _))
          _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      nlinarith
    have hexp_lo : 1 - δ * Real.log 2 / 2 ≤ (2 : ℝ) ^ (-δ / 2) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hu : Real.log 2 * (-δ / 2) = -(δ * Real.log 2 / 2) := by ring
      rw [hu]
      linarith [Real.add_one_le_exp (-(δ * Real.log 2 / 2))]
    have hdiff_rpow : (2 : ℝ) ^ (δ / 2) - (2 : ℝ) ^ (-δ / 2) ≤ 2 * δ := by
      have hlog2_lt1 : Real.log 2 < 1 := by
        rw [Real.log_lt_iff_lt_exp (by norm_num)]
        linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
      nlinarith
    have hfactor : b - a = Y * (2 : ℝ) ^ (-v / 2) * ((2 : ℝ) ^ (δ / 2) - (2 : ℝ) ^ (-δ / 2)) := by
      dsimp [a, b]
      calc Y * (2 : ℝ) ^ (-(v - δ) / 2) - Y * (2 : ℝ) ^ (-(v + δ) / 2)
          = Y * (2 : ℝ) ^ (-v / 2 + δ / 2) - Y * (2 : ℝ) ^ (-v / 2 + -δ / 2) := by ring_nf
        _ = Y * ((2 : ℝ) ^ (-v / 2) * (2 : ℝ) ^ (δ / 2)) -
            Y * ((2 : ℝ) ^ (-v / 2) * (2 : ℝ) ^ (-δ / 2)) := by
            rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2),
              Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        _ = Y * (2 : ℝ) ^ (-v / 2) * ((2 : ℝ) ^ (δ / 2) - (2 : ℝ) ^ (-δ / 2)) := by ring
    rw [hfactor]
    have hnn : 0 ≤ (2 : ℝ) ^ (δ / 2) - (2 : ℝ) ^ (-δ / 2) := by
      have : (2 : ℝ) ^ (-δ / 2) ≤ (2 : ℝ) ^ (δ / 2) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      linarith
    have h1 : Y * (2 : ℝ) ^ (-v / 2) ≤ Y := by
      calc Y * (2 : ℝ) ^ (-v / 2) ≤ Y * 1 := mul_le_mul_of_nonneg_left h2v (le_of_lt hY_pos)
        _ = Y := mul_one _
    calc Y * (2 : ℝ) ^ (-v / 2) * ((2 : ℝ) ^ (δ / 2) - (2 : ℝ) ^ (-δ / 2))
        ≤ Y * ((2 : ℝ) ^ (δ / 2) - (2 : ℝ) ^ (-δ / 2)) := mul_le_mul_of_nonneg_right h1 hnn
      _ ≤ Y * (2 * δ) := mul_le_mul_of_nonneg_left hdiff_rpow (le_of_lt hY_pos)
      _ = 2 * Y * δ := by ring
  have hcard_r : (S.card : ℝ) ≤ ((Finset.Icc ⌊a⌋₊ ⌈b⌉₊).card : ℝ) := by exact_mod_cast hcard_le
  linarith

set_option maxHeartbeats 400000 in
/-- Uniform `O(1 / ℓ)` closeness of the logarithmic-integral ratio to `phiCell α`:
for `16 ≤ ℓ` and `0 ≤ α ≤ 1`, `|liRatio - phiCell α| ≤ 270 / ℓ`. -/
theorem liRatio_sub_phiCell_le {ℓ : ℕ} {α : ℝ} (hℓ : 16 ≤ ℓ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    let Y : ℝ := (2 : ℝ) ^ ((ℓ : ℝ) / 2)
    let liRatio : ℝ :=
      (logIntegral Y - logIntegral (Y * (2 : ℝ) ^ (-vEll ℓ α / 2))) /
      (logIntegral Y - logIntegral (Y / Real.sqrt 2))
    |liRatio - phiCell α| ≤ 270 / (ℓ : ℝ) := by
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
  have hND_sub_phiv : |liRatio - phiCell v| ≤ 2 / (ℓ : ℝ) := by
    change |N / D - phiCell v| ≤ 2 / (ℓ : ℝ)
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
    have h2ℓ_nn : (0 : ℝ) ≤ 2 / (ℓ : ℝ) := by positivity
    have hmul_le : phiCell v * (2 / (ℓ : ℝ)) ≤ 2 / (ℓ : ℝ) := by
      calc phiCell v * (2 / (ℓ : ℝ)) ≤ 1 * (2 / (ℓ : ℝ)) :=
            mul_le_mul_of_nonneg_right hphi_v_le1 h2ℓ_nn
        _ = 2 / (ℓ : ℝ) := one_mul _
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
  -- |phiCell v - phiCell α| ≤ 4 * |v - α| ≤ 264 / ℓ
  have hphiv_sub_phia : |phiCell v - phiCell α| ≤ 264 / (ℓ : ℝ) := by
    have hv_sub : |v - α| ≤ 66 / (ℓ : ℝ) := abs_vEll_sub_le hℓ hα0 hα1
    have h1m_lb : (1 / 4 : ℝ) ≤ 1 - (2 : ℝ) ^ (-(1 : ℝ) / 2) := by
      rw [show (2 : ℝ) ^ (-(1 : ℝ) / 2) = (Real.sqrt 2)⁻¹ by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]; ring_nf]
      have hsq2_gt : (1.4 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
      have hinv : (Real.sqrt 2)⁻¹ ≤ 3 / 4 := by
        rw [inv_le_comm₀ hsq2 (by norm_num)]; linarith
      linarith
    have hrpow_lip : |(2 : ℝ) ^ (-v / 2) - (2 : ℝ) ^ (-α / 2)| ≤ |v - α| := by
      have hlip_le : ∀ x y : ℝ, 0 ≤ x → x ≤ y → (2 : ℝ) ^ (-x / 2) - (2 : ℝ) ^ (-y / 2) ≤ y - x := by
        intro x y hx hxy
        have hlog2_lt1 : Real.log 2 < 1 := by
          rw [Real.log_lt_iff_lt_exp (by norm_num)]
          linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
        have h2x_le1 : (2 : ℝ) ^ (-x / 2) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
        have hexp : 1 - (y - x) * Real.log 2 / 2 ≤ (2 : ℝ) ^ (-(y - x) / 2) := by
          rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
          have hu : Real.log 2 * (-(y - x) / 2) = -((y - x) * Real.log 2 / 2) := by ring
          rw [hu]; linarith [Real.add_one_le_exp (-((y - x) * Real.log 2 / 2))]
        have hfac : (2 : ℝ) ^ (-x / 2) - (2 : ℝ) ^ (-y / 2) =
            (2 : ℝ) ^ (-x / 2) * (1 - (2 : ℝ) ^ (-(y - x) / 2)) := by
          rw [mul_sub, mul_one, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          ring_nf
        rw [hfac]
        have h1 : 1 - (2 : ℝ) ^ (-(y - x) / 2) ≤ (y - x) * Real.log 2 / 2 := by linarith
        have hnn : 0 ≤ 1 - (2 : ℝ) ^ (-(y - x) / 2) := by
          have : (2 : ℝ) ^ (-(y - x) / 2) ≤ 1 :=
            Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
          linarith
        calc (2 : ℝ) ^ (-x / 2) * (1 - (2 : ℝ) ^ (-(y - x) / 2))
            ≤ 1 * (1 - (2 : ℝ) ^ (-(y - x) / 2)) := mul_le_mul_of_nonneg_right h2x_le1 hnn
          _ = 1 - (2 : ℝ) ^ (-(y - x) / 2) := one_mul _
          _ ≤ (y - x) * Real.log 2 / 2 := h1
          _ ≤ (y - x) * 1 / 2 := by
              exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (le_of_lt hlog2_lt1) (by linarith)) (by norm_num)
          _ ≤ y - x := by linarith
      rcases le_total v α with h | h
      · rw [abs_of_nonneg (by
            have : (2 : ℝ) ^ (-α / 2) ≤ (2 : ℝ) ^ (-v / 2) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
            linarith),
          abs_of_nonpos (by linarith), neg_sub]
        exact hlip_le v α hv0 h
      · rw [abs_sub_comm, abs_of_nonneg (by
            have : (2 : ℝ) ^ (-v / 2) ≤ (2 : ℝ) ^ (-α / 2) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
            linarith),
          abs_of_nonneg (by linarith)]
        exact hlip_le α v hα0 h
    unfold phiCell
    rw [← sub_div, abs_div, abs_of_pos h1m_pos]
    have hnum_eq : (1 - (2 : ℝ) ^ (-v / 2)) - (1 - (2 : ℝ) ^ (-α / 2)) =
        -((2 : ℝ) ^ (-v / 2) - (2 : ℝ) ^ (-α / 2)) := by ring
    rw [hnum_eq, abs_neg]
    calc
      |(2 : ℝ) ^ (-v / 2) - (2 : ℝ) ^ (-α / 2)| / (1 - (2 : ℝ) ^ (-(1 : ℝ) / 2))
        ≤ |v - α| / (1 / 4) :=
          le_trans (div_le_div_of_nonneg_right hrpow_lip (le_of_lt h1m_pos))
            (div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) h1m_lb)
      _ = 4 * |v - α| := by ring
      _ ≤ 4 * (66 / (ℓ : ℝ)) := mul_le_mul_of_nonneg_left hv_sub (by norm_num)
      _ = 264 / (ℓ : ℝ) := by ring
  have htri := abs_sub_le liRatio (phiCell v) (phiCell α)
  have hsum : 2 / (ℓ : ℝ) + 264 / (ℓ : ℝ) ≤ 270 / (ℓ : ℝ) := by
    rw [← add_div]; exact div_le_div_of_nonneg_right (by norm_num) (le_of_lt hℓpos)
  linarith

set_option maxHeartbeats 400000 in
/-- **Release-1 Root 2 (Theorem 2(2), equations (1.13)–(1.14)).** -/
theorem bitCellMissProb_asymptotic_proved
    (hGrid : ShortIntervalPrimeGrid) (A : ℕ) :
    ∃ C_A C_1 : ℝ, 0 < C_A ∧ 0 < C_1 ∧ ∀ᶠ ℓ : ℕ in Filter.atTop,
      ∀ α : ℝ, 0 ≤ α → α ≤ 1 →
        let Y : ℝ := (2 : ℝ) ^ ((ℓ : ℝ) / 2)
        let prob : ℝ := (cohortMissCount ℓ α : ℝ) / ((bitCellCohort ℓ α).card : ℝ)
        let liRatio : ℝ :=
          (logIntegral Y - logIntegral (Y * (2 : ℝ) ^ (-vEll ℓ α / 2))) /
          (logIntegral Y - logIntegral (Y / Real.sqrt 2))
        0 < (bitCellCohort ℓ α).card ∧
        |prob - liRatio| ≤ C_A / (ℓ : ℝ) ^ A ∧
        |prob - phiCell α| ≤ C_1 / (ℓ : ℝ) := by
  set A' : ℕ := max A 1
  set D : ℕ := A' + 3
  obtain ⟨C_g, hCg_pos, hgrid_ev⟩ := hGrid D
  obtain ⟨C_pi, hCpi_pos, hpi_ev⟩ := primeCount_Ico_sub_logIntegral_le (A' + 1)
  have hcoh_ev := cohort_cards_lower_and_upper
  -- Constants for the thin strip width δ = C_δ / ℓ^(A'+1)
  set cLog : ℝ := Real.log 2 / 2
  have hcLog_pos : 0 < cLog := div_pos (Real.log_pos (by norm_num)) (by norm_num)
  set C_err : ℝ := C_g / cLog ^ D + 10
  have hCerr_pos : 0 < C_err := by positivity
  set C_δ : ℝ := 4 * C_err / cStar
  have hCδ_pos : 0 < C_δ := div_pos (by positivity) cStar_pos
  -- Overall constants
  set C_A : ℝ := 8 * (3 + 4 * C_g + 2 * C_δ + 2 * C_pi) + 1
  set C_1 : ℝ := C_A + 270
  have hCA_pos : 0 < C_A := by positivity
  have hC1_pos : 0 < C_1 := by positivity
  refine ⟨C_A, C_1, hCA_pos, hC1_pos, ?_⟩
  -- Asymptotic dominance conditions on ℓ:
  -- 1) 4 * cStar * ℓ^(A'+1) ≤ √Y  (so 2K ≤ Y / ℓ^(A'+1))
  have h2K_dom : ∀ᶠ ℓ : ℕ in atTop,
      4 * cStar * (ℓ : ℝ) ^ (A' + 1) ≤ Real.sqrt ((2 : ℝ) ^ ((ℓ : ℝ) / 2)) := by
    have hlim : Tendsto (fun x : ℝ => x ^ (A' + 1) / Real.exp (Real.log 2 / 4 * x)) atTop (nhds 0) := by
      have h := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (A' + 1)
      have hsc : Tendsto (fun x : ℝ => Real.log 2 / 4 * x) atTop atTop :=
        Tendsto.const_mul_atTop (div_pos (Real.log_pos (by norm_num)) (by norm_num)) tendsto_id
      have hcomp := (h.comp hsc).const_mul (((Real.log 2 / 4) ^ (A' + 1))⁻¹)
      rw [mul_zero] at hcomp
      refine hcomp.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x _
      have hc : (Real.log 2 / 4 : ℝ) ≠ 0 := ne_of_gt (div_pos (Real.log_pos (by norm_num)) (by norm_num))
      rw [Function.comp_apply, mul_pow, Real.exp_neg, div_eq_mul_inv]
      field_simp [hc]
    have heps : (0 : ℝ) < (4 * cStar)⁻¹ := inv_pos.mpr (mul_pos (by norm_num) cStar_pos)
    have hnat := hlim.comp tendsto_natCast_atTop_atTop
    filter_upwards [hnat.eventually (Metric.ball_mem_nhds 0 heps),
      eventually_ge_atTop 1] with ℓ hℓ hℓ1
    have hsq_eq : Real.sqrt ((2 : ℝ) ^ ((ℓ : ℝ) / 2)) = Real.exp (Real.log 2 / 4 * (ℓ : ℝ)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      ring_nf
    have hsq_pos : 0 < Real.sqrt ((2 : ℝ) ^ ((ℓ : ℝ) / 2)) :=
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos (by norm_num) _)
    rw [Function.comp_apply, ← hsq_eq, dist_zero_right, Real.norm_eq_abs,
      abs_of_pos (div_pos (pow_pos (by exact_mod_cast hℓ1 : (0 : ℝ) < ℓ) (A' + 1)) hsq_pos)] at hℓ
    have h1 := (div_lt_iff₀ hsq_pos).mp hℓ
    have h2 := mul_lt_mul_of_pos_left h1 (mul_pos (by norm_num : (0 : ℝ) < 4) cStar_pos)
    have h3 : 4 * cStar * ((4 * cStar)⁻¹ * Real.sqrt ((2 : ℝ) ^ ((ℓ : ℝ) / 2))) =
        Real.sqrt ((2 : ℝ) ^ ((ℓ : ℝ) / 2)) := by
      field_simp [ne_of_gt cStar_pos]
    linarith
  -- 2) 3 * ℓ^(A'+1) ≤ Y (for the +3 constant in thin_strip_card_le)
  -- 3) 10 * ℓ^(D + 1) ≤ √Y (so 8 * ℓ + 1 ≤ 10 * √Y / ℓ^D)
  have h10_dom : ∀ᶠ ℓ : ℕ in atTop,
      10 * (ℓ : ℝ) ^ (D + 1) ≤ Real.sqrt ((2 : ℝ) ^ ((ℓ : ℝ) / 2)) := by
    have hlim : Tendsto (fun x : ℝ => x ^ (D + 1) / Real.exp (Real.log 2 / 4 * x)) atTop (nhds 0) := by
      have h := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (D + 1)
      have hsc : Tendsto (fun x : ℝ => Real.log 2 / 4 * x) atTop atTop :=
        Tendsto.const_mul_atTop (div_pos (Real.log_pos (by norm_num)) (by norm_num)) tendsto_id
      have hcomp := (h.comp hsc).const_mul (((Real.log 2 / 4) ^ (D + 1))⁻¹)
      rw [mul_zero] at hcomp
      refine hcomp.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x _
      have hc : (Real.log 2 / 4 : ℝ) ≠ 0 := ne_of_gt (div_pos (Real.log_pos (by norm_num)) (by norm_num))
      rw [Function.comp_apply, mul_pow, Real.exp_neg, div_eq_mul_inv]
      field_simp [hc]
    have hnat := hlim.comp tendsto_natCast_atTop_atTop
    filter_upwards [hnat.eventually (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 10)),
      eventually_ge_atTop 1] with ℓ hℓ hℓ1
    have hsq_eq : Real.sqrt ((2 : ℝ) ^ ((ℓ : ℝ) / 2)) = Real.exp (Real.log 2 / 4 * (ℓ : ℝ)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      ring_nf
    have hsq_pos : 0 < Real.sqrt ((2 : ℝ) ^ ((ℓ : ℝ) / 2)) :=
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos (by norm_num) _)
    rw [Function.comp_apply, ← hsq_eq, dist_zero_right, Real.norm_eq_abs,
      abs_of_pos (div_pos (pow_pos (by exact_mod_cast hℓ1 : (0 : ℝ) < ℓ) (D + 1)) hsq_pos)] at hℓ
    have h1 := (div_lt_iff₀ hsq_pos).mp hℓ
    linarith
  filter_upwards [hgrid_ev, hpi_ev, hcoh_ev, h2K_dom, h10_dom,
    eventually_ge_atTop (max 200 (Nat.ceil (2 * C_δ) + 1))] with
      ℓ hgrid hpi hcoh h2K h10 hℓ_ge
  intro α hα0 hα1
  set Y : ℝ := (2 : ℝ) ^ ((ℓ : ℝ) / 2)
  set prob : ℝ := (cohortMissCount ℓ α : ℝ) / ((bitCellCohort ℓ α).card : ℝ)
  set liRatio : ℝ :=
    (logIntegral Y - logIntegral (Y * (2 : ℝ) ^ (-vEll ℓ α / 2))) /
    (logIntegral Y - logIntegral (Y / Real.sqrt 2))
  have hℓ200 : 200 ≤ ℓ := le_trans (le_max_left _ _) hℓ_ge
  have hℓpos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (by omega : 0 < ℓ)
  have hℓge1 : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast (by omega : 1 ≤ ℓ)
  have hY_pos : 0 < Y := Real.rpow_pos_of_pos (by norm_num) _
  have hsqY_pos : 0 < Real.sqrt Y := Real.sqrt_pos.mpr hY_pos
  have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  rcases hcoh with ⟨href_lb, href_ub, hcoh_α⟩
  obtain ⟨hcoh_lb, hcoh_pos⟩ := hcoh_α α hα0 hα1
  refine ⟨hcoh_pos, ?_⟩
  -- Core proof: |prob - liRatio| ≤ C_A / ℓ^A'
  have hprob_li_A' : |prob - liRatio| ≤ C_A / (ℓ : ℝ) ^ A' := by
    set v := vEll ℓ α
    set δ : ℝ := C_δ / (ℓ : ℝ) ^ (A' + 1)
    have hv0 : 0 ≤ v := le_max_left 0 _
    have hv1 : v ≤ 1 := max_le (by norm_num) (min_le_left 1 _)
    have hδ_pos : 0 < δ := by positivity
    have hδ_le_half : δ ≤ 1 / 2 := by
      have h1 : 2 * C_δ ≤ (ℓ : ℝ) := by
        have hceil : Nat.ceil (2 * C_δ) ≤ ℓ := by
          have := le_trans (le_max_right 200 _) hℓ_ge; omega
        exact le_trans (Nat.le_ceil _) (by exact_mod_cast hceil)
      have hpow : (ℓ : ℝ) ≤ (ℓ : ℝ) ^ (A' + 1) := by
        simpa [pow_one] using pow_le_pow_right₀ hℓge1 (by omega : 1 ≤ A' + 1)
      dsimp [δ]
      rw [div_le_iff₀ (pow_pos hℓpos (A' + 1))]
      linarith
    -- Define the reference sets
    set missPred : ℕ → Prop := fun i => ¬ (nthPrime (i + rankRule ℓ α (nthPrime i)) ≤ prefixCutoff ℓ (nthPrime i))
    set intPred : ℕ → Prop := fun i => Y * (2 : ℝ) ^ (-v / 2) ≤ (nthPrime i : ℝ)
    set refMiss := (refPrimeIndices ℓ).filter missPred
    set refInt := (refPrimeIndices ℓ).filter intPred
    set badGrid := (refPrimeIndices ℓ).filter fun i =>
      let p := nthPrime i
      let cCount : ℝ := ((Nat.primeCounting (prefixCutoff ℓ p) - Nat.primeCounting p : ℕ) : ℝ)
      let hLen : ℝ := ((prefixCutoff ℓ p - p : ℕ) : ℝ)
      C_g * Real.sqrt Y / (Real.log Y) ^ D < |cCount - hLen / Real.log (p : ℝ)|
    set strip := (refPrimeIndices ℓ).filter fun i => |tauCoord ℓ (nthPrime i) - v| ≤ δ
    -- Step 1: On refPrimeIndices ℓ \ (badGrid ∪ strip), missPred ↔ intPred
    have hagree : ∀ i ∈ refPrimeIndices ℓ, i ∉ badGrid → i ∉ strip → (missPred i ↔ intPred i) := by
      intro i hi hng hns
      have hi_ref := hi
      simp only [refPrimeIndices, Finset.mem_filter] at hi_ref
      rcases hi_ref with ⟨_, hp_lo, hp_hi⟩
      set p := nthPrime i
      have hp_pos : 0 < p := (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i).pos
      have hp_r_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pos
      have hp_sq_lo : Real.sqrt Y / 2 ≤ Real.sqrt (p : ℝ) := by
        have h1 : Y / 4 ≤ (p : ℝ) := by
          have hsq2_lt2 : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
          have : Y / 4 ≤ Y / Real.sqrt 2 :=
            div_le_div_of_nonneg_left (le_of_lt hY_pos) hsq2_pos (by linarith)
          linarith
        calc Real.sqrt Y / 2 = Real.sqrt (Y / 4) := by
              rw [Real.sqrt_div (le_of_lt hY_pos), show Real.sqrt 4 = 2 by
                rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
          _ ≤ Real.sqrt (p : ℝ) := Real.sqrt_le_sqrt h1
      -- Extract good-grid bound
      have hgrid_ok : |((Nat.primeCounting (prefixCutoff ℓ p) - Nat.primeCounting p : ℕ) : ℝ) -
          ((prefixCutoff ℓ p - p : ℕ) : ℝ) / Real.log (p : ℝ)| ≤
          C_g * Real.sqrt Y / (Real.log Y) ^ D := by
        by_contra hlt
        push Not at hlt
        exact hng (Finset.mem_filter.mpr ⟨hi, hlt⟩)
      have hlogY : Real.log Y = cLog * (ℓ : ℝ) := by
        dsimp [Y, cLog]; rw [Real.log_rpow (by norm_num)]; ring
      have hgrid_ℓ : |((Nat.primeCounting (prefixCutoff ℓ p) - Nat.primeCounting p : ℕ) : ℝ) -
          ((prefixCutoff ℓ p - p : ℕ) : ℝ) / Real.log (p : ℝ)| ≤
          (C_g / cLog ^ D) * Real.sqrt Y / (ℓ : ℝ) ^ D := by
        rw [hlogY, mul_pow] at hgrid_ok
        calc _ ≤ C_g * Real.sqrt Y / (cLog ^ D * (ℓ : ℝ) ^ D) := hgrid_ok
          _ = (C_g / cLog ^ D) * Real.sqrt Y / (ℓ : ℝ) ^ D := by ring
      -- Bound |cCount - gEll ℓ τ * √p| and |rankRule - gEll ℓ (tEll ℓ α) * √p|
      have hhLen := hLen_div_log_sub_gEll_le (by omega : 16 ≤ ℓ) hp_lo hp_hi
      have h10_bound : 8 * (ℓ : ℝ) + 1 ≤ 10 * Real.sqrt Y / (ℓ : ℝ) ^ D := by
        have h1 : 8 * (ℓ : ℝ) + 1 ≤ 10 * (ℓ : ℝ) := by linarith
        have h2 : 10 * (ℓ : ℝ) * (ℓ : ℝ) ^ D = 10 * (ℓ : ℝ) ^ (D + 1) := by ring
        rw [le_div_iff₀ (pow_pos hℓpos D)]
        nlinarith [pow_pos hℓpos D]
      set τ := tauCoord ℓ p
      obtain ⟨hτ0, hτ1, _⟩ := tauCoord_bounds hp_lo hp_hi
      have hrank_eq : gEll ℓ (tEll ℓ α) * Real.sqrt (p : ℝ) =
          cStar * (1 + α / (ℓ : ℝ)) * Real.sqrt (p : ℝ) := by
        rw [gEll_tEll_eq (by omega : 1 ≤ ℓ) hα0]
      have hrank_nn : 0 ≤ cStar * (1 + α / (ℓ : ℝ)) * Real.sqrt (p : ℝ) := by
        have := cStar_pos; positivity
      have hrank_fl1 : (rankRule ℓ α p : ℝ) ≤ gEll ℓ (tEll ℓ α) * Real.sqrt (p : ℝ) := by
        rw [hrank_eq]; exact Nat.floor_le hrank_nn
      have hrank_fl2 : gEll ℓ (tEll ℓ α) * Real.sqrt (p : ℝ) - 1 < (rankRule ℓ α p : ℝ) := by
        rw [hrank_eq]
        dsimp [rankRule]
        linarith [Nat.lt_floor_add_one (cStar * (1 + α / (ℓ : ℝ)) * Real.sqrt (p : ℝ))]
      have hrank_pos : 1 ≤ rankRule ℓ α p := by
        have h1 : (1 : ℝ) ≤ cStar * (1 + α / (ℓ : ℝ)) * Real.sqrt (p : ℝ) := by
          have hc_lb : (1 / 2 : ℝ) < cStar := by
            unfold cStar
            have hsq2_lt : Real.sqrt 2 < 1.5 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
            have hlog2_lt : Real.log 2 < 1 := by
              rw [Real.log_lt_iff_lt_exp (by norm_num)]
              linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
            rw [lt_div_iff₀ (mul_pos hsq2_pos (Real.log_pos (by norm_num)))]
            have hmul : Real.sqrt 2 * Real.log 2 < 1.5 * 1 :=
              mul_lt_mul'' hsq2_lt hlog2_lt (le_of_lt hsq2_pos) (le_of_lt (Real.log_pos (by norm_num)))
            linarith
          have hY_big : (16 : ℝ) ≤ Real.sqrt Y := by
            have h100 : (100 : ℝ) ≤ (ℓ : ℝ) / 2 := by
              have : (200 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ200
              linarith
            have h256 : (256 : ℝ) ≤ Y := by
              calc (256 : ℝ) = (2 : ℝ) ^ (8 : ℝ) := by norm_num
                _ ≤ (2 : ℝ) ^ ((ℓ : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
            calc (16 : ℝ) = Real.sqrt 256 := by
                  rw [show (256 : ℝ) = 16 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
              _ ≤ Real.sqrt Y := Real.sqrt_le_sqrt h256
          have h1α : (1 : ℝ) ≤ 1 + α / (ℓ : ℝ) := by linarith [div_nonneg hα0 (le_of_lt hℓpos)]
          have hsqp_ge2 : (2 : ℝ) ≤ Real.sqrt (p : ℝ) := by linarith
          calc (1 : ℝ) = (1 / 2 : ℝ) * 1 * 2 := by norm_num
            _ ≤ cStar * (1 + α / (ℓ : ℝ)) * Real.sqrt (p : ℝ) := by
                have hm1 : (1 / 2 : ℝ) * 1 ≤ cStar * (1 + α / (ℓ : ℝ)) :=
                  mul_le_mul (le_of_lt hc_lb) h1α (by norm_num) (le_of_lt cStar_pos)
                exact mul_le_mul hm1 hsqp_ge2 (by norm_num) (by have := cStar_pos; positivity)
        exact Nat.le_floor (by exact_mod_cast h1)
      -- Combine total error: |((cCount - rankRule)) - (gEll ℓ τ - gEll ℓ (tEll ℓ α)) * √p| ≤ C_err * √Y / ℓ^D
      set cCount : ℝ := ((Nat.primeCounting (prefixCutoff ℓ p) - Nat.primeCounting p : ℕ) : ℝ)
      have htot_err : |(cCount - (rankRule ℓ α p : ℝ)) -
          (gEll ℓ τ - gEll ℓ (tEll ℓ α)) * Real.sqrt (p : ℝ)| ≤
          C_err * Real.sqrt Y / (ℓ : ℝ) ^ D := by
        have h1 : (cCount - (rankRule ℓ α p : ℝ)) -
            (gEll ℓ τ - gEll ℓ (tEll ℓ α)) * Real.sqrt (p : ℝ) =
            (cCount - ((prefixCutoff ℓ p - p : ℕ) : ℝ) / Real.log (p : ℝ)) +
            (((prefixCutoff ℓ p - p : ℕ) : ℝ) / Real.log (p : ℝ) - gEll ℓ τ * Real.sqrt (p : ℝ)) +
            (gEll ℓ (tEll ℓ α) * Real.sqrt (p : ℝ) - (rankRule ℓ α p : ℝ)) := by ring
        rw [h1]
        have ht1 := abs_add_le
          ((cCount - ((prefixCutoff ℓ p - p : ℕ) : ℝ) / Real.log (p : ℝ)) +
           (((prefixCutoff ℓ p - p : ℕ) : ℝ) / Real.log (p : ℝ) - gEll ℓ τ * Real.sqrt (p : ℝ)))
          (gEll ℓ (tEll ℓ α) * Real.sqrt (p : ℝ) - (rankRule ℓ α p : ℝ))
        have ht2 := abs_add_le
          (cCount - ((prefixCutoff ℓ p - p : ℕ) : ℝ) / Real.log (p : ℝ))
          (((prefixCutoff ℓ p - p : ℕ) : ℝ) / Real.log (p : ℝ) - gEll ℓ τ * Real.sqrt (p : ℝ))
        have hfl_abs : |gEll ℓ (tEll ℓ α) * Real.sqrt (p : ℝ) - (rankRule ℓ α p : ℝ)| ≤ 1 := by
          rw [abs_le]; constructor <;> linarith
        have hC_eq : C_err * Real.sqrt Y / (ℓ : ℝ) ^ D =
            (C_g / cLog ^ D) * Real.sqrt Y / (ℓ : ℝ) ^ D + 10 * Real.sqrt Y / (ℓ : ℝ) ^ D := by
          dsimp [C_err]; ring
        linarith
      -- Now use i ∉ strip: |τ - v| > δ
      have hstrip_gt : δ < |τ - v| := by
        by_contra hle
        push Not at hle
        exact hns (Finset.mem_filter.mpr ⟨hi, hle⟩)
      -- Bounds on tEll ℓ α ∈ [-1, 2]
      have htEll_bds : -1 ≤ tEll ℓ α ∧ tEll ℓ α ≤ 2 := by
        have h := abs_tEll_sub_le (by omega : 16 ≤ ℓ) hα0 hα1
        rw [abs_le] at h
        have h66 : 66 / (ℓ : ℝ) ≤ 1 := by
          rw [div_le_iff₀ hℓpos]
          have : (200 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ200
          linarith
        constructor <;> linarith
      -- Key signal > noise inequality: (cStar / (2 * ℓ)) * δ * (√Y / 2) > C_err * √Y / ℓ^D
      have hsignal_gt_noise : C_err * Real.sqrt Y / (ℓ : ℝ) ^ D <
          (cStar / (2 * (ℓ : ℝ))) * δ * Real.sqrt (p : ℝ) := by
        have h1 : (cStar / (2 * (ℓ : ℝ))) * δ * (Real.sqrt Y / 2) =
            C_err * Real.sqrt Y / (ℓ : ℝ) ^ (A' + 2) := by
          dsimp [δ, C_δ]
          have hc : cStar ≠ 0 := ne_of_gt cStar_pos
          field_simp [hc, ne_of_gt hℓpos]
          ring
        have h2 : (ℓ : ℝ) ^ (A' + 2) < (ℓ : ℝ) ^ D := by
          dsimp [D]
          have hℓgt1 : (1 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (by omega : 1 < ℓ)
          exact pow_lt_pow_right₀ hℓgt1 (by omega)
        have h3 : C_err * Real.sqrt Y / (ℓ : ℝ) ^ D < C_err * Real.sqrt Y / (ℓ : ℝ) ^ (A' + 2) :=
          div_lt_div_of_pos_left (mul_pos hCerr_pos hsqY_pos) (pow_pos hℓpos (A' + 2)) h2
        have h4 : (cStar / (2 * (ℓ : ℝ))) * δ * (Real.sqrt Y / 2) ≤
            (cStar / (2 * (ℓ : ℝ))) * δ * Real.sqrt (p : ℝ) :=
          mul_le_mul_of_nonneg_left hp_sq_lo (by have := cStar_pos; positivity)
        linarith
      -- Connect missPred i with rankRule > cCount via nthPrime_le_iff_primeCounting
      have hmiss_iff : missPred i ↔ cCount < (rankRule ℓ α p : ℝ) := by
        dsimp [missPred, cCount, p]
        rw [nthPrime_le_iff_primeCounting i (rankRule ℓ α (nthPrime i)) (prefixCutoff ℓ (nthPrime i)) hrank_pos]
        constructor
        · intro h
          have : Nat.primeCounting (prefixCutoff ℓ (nthPrime i)) - Nat.primeCounting (nthPrime i) <
              rankRule ℓ α (nthPrime i) := by omega
          exact_mod_cast this
        · intro h
          have : Nat.primeCounting (prefixCutoff ℓ (nthPrime i)) - Nat.primeCounting (nthPrime i) <
              rankRule ℓ α (nthPrime i) := by exact_mod_cast h
          omega
      rw [hmiss_iff]
      dsimp [intPred, p]
      rw [← tauCoord_le_iff hp_pos]
      change cCount < (rankRule ℓ α p : ℝ) ↔ τ ≤ v
      rcases lt_or_gt_of_ne (ne_of_gt (lt_of_lt_of_le hδ_pos (le_of_lt hstrip_gt)) |> fun h =>
          sub_ne_zero.mp (abs_pos.mp (lt_of_lt_of_le hδ_pos (le_of_lt hstrip_gt)))) with hlt | hgt
      · -- Case τ < v: then τ ≤ v - δ, so v > 0, so v ≤ tEll ℓ α, so τ ≤ tEll ℓ α - δ
        have hτ_le_vδ : τ ≤ v - δ := by
          rw [abs_of_neg (sub_neg.mpr hlt)] at hstrip_gt; linarith
        have hv_pos : 0 < v := by linarith
        have hv_le_t : v ≤ tEll ℓ α := by
          dsimp [v, vEll] at hv_pos ⊢
          have hmin_pos : 0 < min 1 (tEll ℓ α) := by
            rcases max_choice (0 : ℝ) (min 1 (tEll ℓ α)) with h | h
            · linarith
            · linarith
          rw [max_eq_right (le_of_lt hmin_pos)]
          exact min_le_right 1 (tEll ℓ α)
        have hslope := gEll_sub_ge (by omega : 16 ≤ ℓ) htEll_bds.1 htEll_bds.2
          (by linarith) (by linarith) (by linarith : τ ≤ tEll ℓ α)
        have hgap : (cStar / (2 * (ℓ : ℝ))) * δ * Real.sqrt (p : ℝ) ≤
            (gEll ℓ (tEll ℓ α) - gEll ℓ τ) * Real.sqrt (p : ℝ) := by
          have h1 : (cStar / (2 * (ℓ : ℝ))) * δ ≤ gEll ℓ (tEll ℓ α) - gEll ℓ τ := by
            have : δ ≤ tEll ℓ α - τ := by linarith only [hτ_le_vδ, hv_le_t]
            exact le_trans (mul_le_mul_of_nonneg_left this (div_nonneg (le_of_lt cStar_pos) (by linarith only [hℓpos]))) hslope
          exact mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)
        rw [abs_le] at htot_err
        have hc_lt : cCount < (rankRule ℓ α p : ℝ) := by
          linarith only [htot_err.2, hsignal_gt_noise, hgap]
        exact ⟨fun _ => le_of_lt hlt, fun _ => hc_lt⟩
      · -- Case v < τ: then v + δ ≤ τ, so v < 1, so tEll ℓ α ≤ v, so tEll ℓ α + δ ≤ τ
        have hvδ_le_τ : v + δ ≤ τ := by
          rw [abs_of_pos (sub_pos.mpr hgt)] at hstrip_gt; linarith only [hstrip_gt]
        have hv_lt1 : v < 1 := by linarith only [hvδ_le_τ, hδ_pos, hτ1]
        have ht_le_v : tEll ℓ α ≤ v := by
          dsimp [v, vEll] at hv_lt1 ⊢
          have hmin_lt1 : min 1 (tEll ℓ α) < 1 := lt_of_le_of_lt (le_max_right 0 _) hv_lt1
          have ht_lt1 : tEll ℓ α < 1 := by
            rcases min_choice (1 : ℝ) (tEll ℓ α) with h | h
            · linarith only [h, hmin_lt1]
            · linarith only [h, hmin_lt1]
          rw [min_eq_right (le_of_lt ht_lt1)]
          exact le_max_right 0 (tEll ℓ α)
        have hslope := gEll_sub_ge (by omega : 16 ≤ ℓ) (by linarith only [hτ0]) (by linarith only [hτ1])
          htEll_bds.1 htEll_bds.2 (by linarith only [ht_le_v, hvδ_le_τ, hδ_pos] : tEll ℓ α ≤ τ)
        have hgap : (cStar / (2 * (ℓ : ℝ))) * δ * Real.sqrt (p : ℝ) ≤
            (gEll ℓ τ - gEll ℓ (tEll ℓ α)) * Real.sqrt (p : ℝ) := by
          have h1 : (cStar / (2 * (ℓ : ℝ))) * δ ≤ gEll ℓ τ - gEll ℓ (tEll ℓ α) := by
            have : δ ≤ τ - tEll ℓ α := by linarith only [hvδ_le_τ, ht_le_v]
            exact le_trans (mul_le_mul_of_nonneg_left this (div_nonneg (le_of_lt cStar_pos) (by linarith only [hℓpos]))) hslope
          exact mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)
        rw [abs_le] at htot_err
        have hc_ge : (rankRule ℓ α p : ℝ) < cCount := by
          linarith only [htot_err.1, hsignal_gt_noise, hgap]
        exact ⟨fun h => absurd h (not_lt_of_gt hc_ge), fun h => absurd h (not_le_of_gt hgt)⟩
    -- Step 2: Cardinality bounds
    have h2K_le : (2 * ⌊2 * cStar * Real.sqrt Y⌋₊ : ℝ) ≤ Y / (ℓ : ℝ) ^ (A' + 1) := by
      have hfl : (⌊2 * cStar * Real.sqrt Y⌋₊ : ℝ) ≤ 2 * cStar * Real.sqrt Y :=
        Nat.floor_le (by have := cStar_pos; positivity)
      have hsq_sq : Real.sqrt Y * Real.sqrt Y = Y := Real.mul_self_sqrt (le_of_lt hY_pos)
      have h1 : 4 * cStar * Real.sqrt Y * (ℓ : ℝ) ^ (A' + 1) ≤ Y := by
        calc 4 * cStar * Real.sqrt Y * (ℓ : ℝ) ^ (A' + 1)
            = 4 * cStar * (ℓ : ℝ) ^ (A' + 1) * Real.sqrt Y := by ring
          _ ≤ Real.sqrt Y * Real.sqrt Y := mul_le_mul_of_nonneg_right h2K (Real.sqrt_nonneg Y)
          _ = Y := hsq_sq
      have h2 : 4 * cStar * Real.sqrt Y ≤ Y / (ℓ : ℝ) ^ (A' + 1) :=
        (le_div_iff₀ (pow_pos hℓpos (A' + 1))).mpr h1
      linarith
    have hsymm := bitCellCohort_symmDiff_ref_le (by omega : 6 ≤ ℓ) hα0 hα1
    -- |cohortMissCount - refMiss.card| ≤ 2K
    have hmiss_cohort_diff : |(cohortMissCount ℓ α : ℝ) - (refMiss.card : ℝ)| ≤ Y / (ℓ : ℝ) ^ (A' + 1) := by
      have h1 : (bitCellCohort ℓ α).filter missPred ⊆
          refMiss ∪ (bitCellCohort ℓ α \ refPrimeIndices ℓ) := by
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff, refMiss] at hi ⊢
        by_cases hr : i ∈ refPrimeIndices ℓ
        · exact Or.inl ⟨hr, hi.2⟩
        · exact Or.inr ⟨hi.1, hr⟩
      have h2 : refMiss ⊆
          (bitCellCohort ℓ α).filter missPred ∪ (refPrimeIndices ℓ \ bitCellCohort ℓ α) := by
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff, refMiss] at hi ⊢
        by_cases hc : i ∈ bitCellCohort ℓ α
        · exact Or.inl ⟨hc, hi.2⟩
        · exact Or.inr ⟨hi.1, hc⟩
      have hc1 := le_trans (Finset.card_le_card h1) (Finset.card_union_le _ _)
      have hc2 := le_trans (Finset.card_le_card h2) (Finset.card_union_le _ _)
      have hcm : cohortMissCount ℓ α = ((bitCellCohort ℓ α).filter missPred).card := rfl
      rw [hcm, abs_le]
      have hsymm' : (refPrimeIndices ℓ \ bitCellCohort ℓ α).card +
          (bitCellCohort ℓ α \ refPrimeIndices ℓ).card ≤ 2 * ⌊2 * cStar * Real.sqrt Y⌋₊ := hsymm
      have hc1_r : (((bitCellCohort ℓ α).filter missPred).card : ℝ) ≤
          (refMiss.card : ℝ) + (2 * ⌊2 * cStar * Real.sqrt Y⌋₊ : ℝ) := by
        exact_mod_cast (by omega : ((bitCellCohort ℓ α).filter missPred).card ≤
          refMiss.card + 2 * ⌊2 * cStar * Real.sqrt Y⌋₊)
      have hc2_r : (refMiss.card : ℝ) ≤
          (((bitCellCohort ℓ α).filter missPred).card : ℝ) + (2 * ⌊2 * cStar * Real.sqrt Y⌋₊ : ℝ) := by
        exact_mod_cast (by omega : refMiss.card ≤
          ((bitCellCohort ℓ α).filter missPred).card + 2 * ⌊2 * cStar * Real.sqrt Y⌋₊)
      constructor <;> linarith
    -- |refMiss.card - refInt.card| ≤ badGrid.card + strip.card
    have href_miss_int_diff : |(refMiss.card : ℝ) - (refInt.card : ℝ)| ≤
        (4 * C_g + 2 * C_δ + 1) * (Y / (ℓ : ℝ) ^ (A' + 1)) := by
      have h1 : refMiss ⊆ refInt ∪ (badGrid ∪ strip) := by
        intro i hi
        simp only [refMiss, refInt, Finset.mem_filter, Finset.mem_union] at hi ⊢
        by_cases hb : i ∈ badGrid
        · exact Or.inr (Or.inl hb)
        · by_cases hs : i ∈ strip
          · exact Or.inr (Or.inr hs)
          · exact Or.inl ⟨hi.1, (hagree i hi.1 hb hs).mp hi.2⟩
      have h2 : refInt ⊆ refMiss ∪ (badGrid ∪ strip) := by
        intro i hi
        simp only [refMiss, refInt, Finset.mem_filter, Finset.mem_union] at hi ⊢
        by_cases hb : i ∈ badGrid
        · exact Or.inr (Or.inl hb)
        · by_cases hs : i ∈ strip
          · exact Or.inr (Or.inr hs)
          · exact Or.inl ⟨hi.1, (hagree i hi.1 hb hs).mpr hi.2⟩
      have hc1 := le_trans (Finset.card_le_card h1) (Finset.card_union_le _ _)
      have hc2 := le_trans (Finset.card_le_card h2) (Finset.card_union_le _ _)
      have hc3 := Finset.card_union_le badGrid strip
      have hbad_le : (badGrid.card : ℝ) ≤ 4 * C_g * (Y / (ℓ : ℝ) ^ (A' + 1)) := by
        have hpow_ge : (ℓ : ℝ) ^ A' ≤ (ℓ : ℝ) ^ D :=
          pow_le_pow_right₀ hℓge1 (by omega)
        calc (badGrid.card : ℝ)
            ≤ C_g * ((refPrimeIndices ℓ).card : ℝ) / (ℓ : ℝ) ^ D := hgrid
          _ ≤ C_g * (4 * (Y / (ℓ : ℝ))) / (ℓ : ℝ) ^ A' := by
              have hnum : C_g * ((refPrimeIndices ℓ).card : ℝ) ≤ C_g * (4 * (Y / (ℓ : ℝ))) :=
                mul_le_mul_of_nonneg_left href_ub (le_of_lt hCg_pos)
              exact le_trans (div_le_div_of_nonneg_right hnum (pow_nonneg (le_of_lt hℓpos) D))
                (div_le_div_of_nonneg_left (by positivity) (pow_pos hℓpos A') hpow_ge)
          _ = 4 * C_g * (Y / (ℓ : ℝ) ^ (A' + 1)) := by rw [pow_succ]; ring
      have hstrip_le : (strip.card : ℝ) ≤ (2 * C_δ + 1) * (Y / (ℓ : ℝ) ^ (A' + 1)) := by
        have hst := thin_strip_card_le (ℓ := ℓ) hv0 hδ_pos hδ_le_half
        have h3_le : (3 : ℝ) ≤ Y / (ℓ : ℝ) ^ (A' + 1) := by
          have hpow : (ℓ : ℝ) ^ (A' + 1) ≤ (ℓ : ℝ) ^ (D + 1) :=
            pow_le_pow_right₀ hℓge1 (by omega)
          have hsq_le_Y : Real.sqrt Y ≤ Y := by
            have h1 : (1 : ℝ) ≤ Real.sqrt Y := by
              calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
                _ ≤ Real.sqrt Y := Real.sqrt_le_sqrt (by
                  calc (1 : ℝ) = (2 : ℝ) ^ (0 : ℝ) := by norm_num
                    _ ≤ (2 : ℝ) ^ ((ℓ : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by positivity))
            have hsq_sq : Real.sqrt Y * Real.sqrt Y = Y := Real.mul_self_sqrt (le_of_lt hY_pos)
            calc Real.sqrt Y = 1 * Real.sqrt Y := (one_mul _).symm
              _ ≤ Real.sqrt Y * Real.sqrt Y := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg Y)
              _ = Y := hsq_sq
          rw [le_div_iff₀ (pow_pos hℓpos (A' + 1))]
          have h3_le10 : 3 * (ℓ : ℝ) ^ (A' + 1) ≤ 10 * (ℓ : ℝ) ^ (D + 1) := by
            have hnn := pow_nonneg (le_of_lt hℓpos) (A' + 1)
            linarith only [hpow, hnn]
          linarith only [h3_le10, h10, hsq_le_Y]
        have h2Yδ : 2 * Y * δ = 2 * C_δ * (Y / (ℓ : ℝ) ^ (A' + 1)) := by dsimp [δ]; ring
        linarith only [hst, h3_le, h2Yδ]
      rw [abs_le]
      have h1r : (refMiss.card : ℝ) ≤ (refInt.card : ℝ) + (badGrid.card : ℝ) + (strip.card : ℝ) := by
        exact_mod_cast (by omega : refMiss.card ≤ refInt.card + badGrid.card + strip.card)
      have h2r : (refInt.card : ℝ) ≤ (refMiss.card : ℝ) + (badGrid.card : ℝ) + (strip.card : ℝ) := by
        exact_mod_cast (by omega : refInt.card ≤ refMiss.card + badGrid.card + strip.card)
      constructor <;> linarith
    -- |refInt.card - (li(Y) - li(Y * 2^(-v/2)))| ≤ C_pi * Y / ℓ^(A'+1)
    have hrefInt_li_diff : |(refInt.card : ℝ) -
        (logIntegral Y - logIntegral (Y * (2 : ℝ) ^ (-v / 2)))| ≤
        C_pi * (Y / (ℓ : ℝ) ^ (A' + 1)) := by
      have hYv_ge : Y / 2 ≤ Y * (2 : ℝ) ^ (-v / 2) := by
        have h1 : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-v / 2) := by
          calc (1 / 2 : ℝ) = (2 : ℝ) ^ (-(1 : ℝ)) := by norm_num
            _ ≤ (2 : ℝ) ^ (-v / 2) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        have := mul_le_mul_of_nonneg_left h1 (le_of_lt hY_pos)
        linarith
      have hYv_le : Y * (2 : ℝ) ^ (-v / 2) ≤ Y := by
        have h1 : (2 : ℝ) ^ (-v / 2) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
        calc Y * (2 : ℝ) ^ (-v / 2) ≤ Y * 1 := mul_le_mul_of_nonneg_left h1 (le_of_lt hY_pos)
          _ = Y := mul_one _
      have hrefInt_eq : refInt = (Finset.range (2 ^ ℓ)).filter fun i =>
          Y * (2 : ℝ) ^ (-v / 2) ≤ (nthPrime i : ℝ) ∧ (nthPrime i : ℝ) < Y := by
        ext i
        simp only [refInt, refPrimeIndices, intPred, Finset.mem_filter]
        have hY1_le_Yv : Y / Real.sqrt 2 ≤ Y * (2 : ℝ) ^ (-v / 2) := by
          rw [div_eq_mul_inv, Real.sqrt_eq_rpow, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
          apply mul_le_mul_of_nonneg_left _ (le_of_lt hY_pos)
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        constructor
        · rintro ⟨⟨hr, _, hhi⟩, hge⟩; exact ⟨hr, hge, hhi⟩
        · rintro ⟨hr, hge, hhi⟩; exact ⟨⟨hr, le_trans hY1_le_Yv hge, hhi⟩, hge⟩
      rw [hrefInt_eq]
      exact hpi (Y * (2 : ℝ) ^ (-v / 2)) Y hYv_ge hYv_le (le_refl Y)
    -- |(bitCellCohort ℓ α).card - (li(Y) - li(Y/√2))| ≤ (1 + C_pi) * Y / ℓ^(A'+1)
    have hcoh_li_diff : |((bitCellCohort ℓ α).card : ℝ) -
        (logIntegral Y - logIntegral (Y / Real.sqrt 2))| ≤
        (1 + C_pi) * (Y / (ℓ : ℝ) ^ (A' + 1)) := by
      have hcoh_ref : |((bitCellCohort ℓ α).card : ℝ) - ((refPrimeIndices ℓ).card : ℝ)| ≤
          Y / (ℓ : ℝ) ^ (A' + 1) := by
        have h1 : bitCellCohort ℓ α ⊆ refPrimeIndices ℓ ∪ (bitCellCohort ℓ α \ refPrimeIndices ℓ) := by
          intro i hi; by_cases hr : i ∈ refPrimeIndices ℓ
          · exact Finset.mem_union_left _ hr
          · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hi, hr⟩)
        have h2 : refPrimeIndices ℓ ⊆ bitCellCohort ℓ α ∪ (refPrimeIndices ℓ \ bitCellCohort ℓ α) := by
          intro i hi; by_cases hc : i ∈ bitCellCohort ℓ α
          · exact Finset.mem_union_left _ hc
          · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hi, hc⟩)
        have hc1 := le_trans (Finset.card_le_card h1) (Finset.card_union_le _ _)
        have hc2 := le_trans (Finset.card_le_card h2) (Finset.card_union_le _ _)
        have hsymm' : (refPrimeIndices ℓ \ bitCellCohort ℓ α).card +
            (bitCellCohort ℓ α \ refPrimeIndices ℓ).card ≤ 2 * ⌊2 * cStar * Real.sqrt Y⌋₊ := hsymm
        rw [abs_le]
        have h1r : ((bitCellCohort ℓ α).card : ℝ) ≤
            ((refPrimeIndices ℓ).card : ℝ) + (2 * ⌊2 * cStar * Real.sqrt Y⌋₊ : ℝ) := by
          exact_mod_cast (by omega : (bitCellCohort ℓ α).card ≤
            (refPrimeIndices ℓ).card + 2 * ⌊2 * cStar * Real.sqrt Y⌋₊)
        have h2r : ((refPrimeIndices ℓ).card : ℝ) ≤
            ((bitCellCohort ℓ α).card : ℝ) + (2 * ⌊2 * cStar * Real.sqrt Y⌋₊ : ℝ) := by
          exact_mod_cast (by omega : (refPrimeIndices ℓ).card ≤
            (bitCellCohort ℓ α).card + 2 * ⌊2 * cStar * Real.sqrt Y⌋₊)
        constructor <;> linarith
      have ha_ge : Y / 2 ≤ Y / Real.sqrt 2 := by
        apply div_le_div_of_nonneg_left (le_of_lt hY_pos) hsq2_pos
        rw [Real.sqrt_le_left (by norm_num)]; norm_num
      have ha_le : Y / Real.sqrt 2 ≤ Y := by
        have h1 : (1 : ℝ) ≤ Real.sqrt 2 := by
          calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
            _ ≤ Real.sqrt 2 := Real.sqrt_le_sqrt (by norm_num)
        exact div_le_self (le_of_lt hY_pos) h1
      have href_li : |((refPrimeIndices ℓ).card : ℝ) -
          (logIntegral Y - logIntegral (Y / Real.sqrt 2))| ≤
          C_pi * (Y / (ℓ : ℝ) ^ (A' + 1)) := hpi (Y / Real.sqrt 2) Y ha_ge ha_le (le_refl Y)
      have htri := abs_sub_le ((bitCellCohort ℓ α).card : ℝ) ((refPrimeIndices ℓ).card : ℝ)
        (logIntegral Y - logIntegral (Y / Real.sqrt 2))
      linarith
    -- Step 3: Ratio bound |a/b - c/d| ≤ (|a - c| + |b - d|) / b when 0 ≤ c/d ≤ 1
    set a_num : ℝ := (cohortMissCount ℓ α : ℝ)
    set b_den : ℝ := ((bitCellCohort ℓ α).card : ℝ)
    set c_num : ℝ := logIntegral Y - logIntegral (Y * (2 : ℝ) ^ (-v / 2))
    set d_den : ℝ := logIntegral Y - logIntegral (Y / Real.sqrt 2)
    have hb_pos : 0 < b_den := by dsimp [b_den]; exact_mod_cast hcoh_pos
    have hd_pos : 0 < d_den := by
      have hY1_ge2 : 2 ≤ Y / Real.sqrt 2 := by
        have h8 : (8 : ℝ) ≤ Y := by
          calc (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) := by norm_num
            _ ≤ (2 : ℝ) ^ ((ℓ : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
              have : (200 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ200
              linarith)
        have hsq2_lt2 : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
        rw [le_div_iff₀ hsq2_pos]; linarith
      have hY1_lt_Y : Y / Real.sqrt 2 < Y := by
        have hsq2_gt1 : (1 : ℝ) < Real.sqrt 2 := by
          calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
            _ < Real.sqrt 2 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
        exact div_lt_self hY_pos hsq2_gt1
      have hbd := (logIntegral_sub_bounds hY1_ge2 (le_of_lt hY1_lt_Y)).1
      have hlogY_pos : 0 < Real.log Y := Real.log_pos (by linarith)
      exact lt_of_lt_of_le (div_pos (by linarith) hlogY_pos) hbd
    have hcd_nn : 0 ≤ c_num / d_den := by
      have hc_nn : 0 ≤ c_num := by
        have hYv_ge2 : 2 ≤ Y * (2 : ℝ) ^ (-v / 2) := by
          have h1 : Y / Real.sqrt 2 ≤ Y * (2 : ℝ) ^ (-v / 2) := by
            rw [div_eq_mul_inv, Real.sqrt_eq_rpow, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
            apply mul_le_mul_of_nonneg_left _ (le_of_lt hY_pos)
            exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          have h8 : (8 : ℝ) ≤ Y := by
            calc (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) := by norm_num
              _ ≤ (2 : ℝ) ^ ((ℓ : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
                have : (200 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ200
                linarith)
          have hsq2_lt2 : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
          have h2 : 2 ≤ Y / Real.sqrt 2 := by rw [le_div_iff₀ hsq2_pos]; linarith
          linarith
        have hYv_le_Y : Y * (2 : ℝ) ^ (-v / 2) ≤ Y := by
          have : (2 : ℝ) ^ (-v / 2) ≤ 1 :=
            Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
          calc Y * (2 : ℝ) ^ (-v / 2) ≤ Y * 1 := mul_le_mul_of_nonneg_left this (le_of_lt hY_pos)
            _ = Y := mul_one _
        have hbd := (logIntegral_sub_bounds hYv_ge2 hYv_le_Y).1
        have hlogY_pos : 0 < Real.log Y := Real.log_pos (by linarith)
        exact le_trans (div_nonneg (by linarith) (le_of_lt hlogY_pos)) hbd
      exact div_nonneg hc_nn (le_of_lt hd_pos)
    have hcd_le1 : c_num / d_den ≤ 1 := by
      rw [div_le_one hd_pos]
      have hYv_ge_Y1 : Y / Real.sqrt 2 ≤ Y * (2 : ℝ) ^ (-v / 2) := by
        rw [div_eq_mul_inv, Real.sqrt_eq_rpow, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
        apply mul_le_mul_of_nonneg_left _ (le_of_lt hY_pos)
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have hY1_ge2 : 2 ≤ Y / Real.sqrt 2 := by
        have h8 : (8 : ℝ) ≤ Y := by
          calc (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) := by norm_num
            _ ≤ (2 : ℝ) ^ ((ℓ : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
              have : (200 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ200
              linarith)
        have hsq2_lt2 : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
        rw [le_div_iff₀ hsq2_pos]; linarith
      have hbd := (logIntegral_sub_bounds hY1_ge2 hYv_ge_Y1).1
      have hlogYv_pos : 0 < Real.log (Y * (2 : ℝ) ^ (-v / 2)) := Real.log_pos (by linarith)
      have hge0 : 0 ≤ logIntegral (Y * (2 : ℝ) ^ (-v / 2)) - logIntegral (Y / Real.sqrt 2) :=
        le_trans (div_nonneg (by linarith) (le_of_lt hlogYv_pos)) hbd
      dsimp [c_num, d_den]
      linarith
    have hnum_err : |a_num - c_num| ≤ (1 + 4 * C_g + 2 * C_δ + 1 + C_pi) * (Y / (ℓ : ℝ) ^ (A' + 1)) := by
      have t1 := abs_sub_le a_num (refMiss.card : ℝ) c_num
      have t2 := abs_sub_le (refMiss.card : ℝ) (refInt.card : ℝ) c_num
      linarith
    have hratio_id : a_num / b_den - c_num / d_den =
        ((a_num - c_num) + (c_num / d_den) * (d_den - b_den)) / b_den := by
      field_simp [ne_of_gt hb_pos, ne_of_gt hd_pos]
      ring
    change |a_num / b_den - c_num / d_den| ≤ C_A / (ℓ : ℝ) ^ A'
    rw [hratio_id, abs_div, abs_of_pos hb_pos]
    have hnum_tot : |(a_num - c_num) + (c_num / d_den) * (d_den - b_den)| ≤
        (1 + 4 * C_g + 2 * C_δ + 1 + 2 * C_pi + 1) * (Y / (ℓ : ℝ) ^ (A' + 1)) := by
      have t1 := abs_add_le (a_num - c_num) ((c_num / d_den) * (d_den - b_den))
      rw [abs_mul, abs_of_nonneg hcd_nn, abs_sub_comm d_den b_den] at t1
      have h2 : (c_num / d_den) * |b_den - d_den| ≤ |b_den - d_den| := by
        calc (c_num / d_den) * |b_den - d_den| ≤ 1 * |b_den - d_den| :=
              mul_le_mul_of_nonneg_right hcd_le1 (abs_nonneg _)
          _ = |b_den - d_den| := one_mul _
      linarith
    calc
      |(a_num - c_num) + (c_num / d_den) * (d_den - b_den)| / b_den
        ≤ ((1 + 4 * C_g + 2 * C_δ + 1 + 2 * C_pi + 1) * (Y / (ℓ : ℝ) ^ (A' + 1))) /
            ((1 / 8 : ℝ) * (Y / (ℓ : ℝ))) := by
          exact le_trans (div_le_div_of_nonneg_right hnum_tot (le_of_lt hb_pos))
            (div_le_div_of_nonneg_left (by positivity) (by positivity) hcoh_lb)
      _ = (8 * (1 + 4 * C_g + 2 * C_δ + 1 + 2 * C_pi + 1)) / (ℓ : ℝ) ^ A' := by
          rw [pow_succ]; field_simp [ne_of_gt hY_pos, ne_of_gt hℓpos]
      _ ≤ C_A / (ℓ : ℝ) ^ A' := by
          apply div_le_div_of_nonneg_right _ (pow_nonneg (le_of_lt hℓpos) A')
          dsimp [C_A]; linarith
  constructor
  · calc |prob - liRatio| ≤ C_A / (ℓ : ℝ) ^ A' := hprob_li_A'
      _ ≤ C_A / (ℓ : ℝ) ^ A :=
          div_le_div_of_nonneg_left (le_of_lt hCA_pos) (pow_pos hℓpos A)
            (pow_le_pow_right₀ hℓge1 (le_max_left A 1))
  · have hli_phi := liRatio_sub_phiCell_le (by omega : 16 ≤ ℓ) hα0 hα1
    have hprob_1 : |prob - liRatio| ≤ C_A / (ℓ : ℝ) := by
      calc |prob - liRatio| ≤ C_A / (ℓ : ℝ) ^ A' := hprob_li_A'
        _ ≤ C_A / (ℓ : ℝ) ^ 1 :=
            div_le_div_of_nonneg_left (le_of_lt hCA_pos) (pow_pos hℓpos 1)
              (pow_le_pow_right₀ hℓge1 (le_max_right A 1))
        _ = C_A / (ℓ : ℝ) := by rw [pow_one]
    have htri := abs_sub_le prob liRatio (phiCell α)
    have hsum : C_A / (ℓ : ℝ) + 270 / (ℓ : ℝ) = C_1 / (ℓ : ℝ) := by dsimp [C_1]; ring
    linarith

end FermatRank
