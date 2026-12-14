module
public import PNTSharpBudgetLimit
@[expose] public section

/-!
# The positive-shift coefficient for a fixed covered fraction

The unrestricted budget statement forgets the sign of the witnesses. The
finite greedy lemma retains membership in the forward window. Carry that
membership's strict positivity through the rounded threshold, primorial
choice and two limits on the supply constant and diagonal loss.

The finite and limiting arguments specialize the proof in WindowEnergyReal,
SharpBudget, SharpThreshold, PNTSharpPowerParameters and PNTSharpBudgetLimit
at prime-siblings-palomar-theorem1 revision 25cdef3.
-/

namespace PrimeShifts
open Filter Finset
open scoped Topology

private theorem positive_prime_moving_window_greedy_relative_error (X Y D : ℝ) (a b : ℤ)
    (d w threshold n : ℕ) (ε : ℝ)
    (hP : 0 < (primesInBlock X Y).card) (ht : 0 < threshold)
    (hw : 0 < w) (hwd : w < d) (hε : 0 ≤ ε)
    (hJ : AdmissibleShifts D (forwardWindowShifts d w))
    (hPbounds : ∀ p ∈ primesInBlock X Y, a ≤ (p : ℤ) ∧ (p : ℤ) < b)
    (hPred : ∀ p ∈ primesInBlock X Y, w.Coprime (((p : ℤ) % (w : ℤ)).toNat))
    (hsmall : ((Ico a (b + (d : ℤ))).card : ℝ) * (w.totient : ℝ) ≤
      ε * d * threshold)
    (hbudget : ((primesInBlock X Y).card : ℝ) / threshold - 1 <
      (n : ℝ) * (((primesInBlock X Y).card : ℝ) * ((1 - ε) * w /
        (((Ico a (b + (d : ℤ))).card : ℝ) * w.totient)))) :
    ∃ H : Finset ℤ, (AdmissibleShifts D H ∧ ∀ j ∈ H, 0 < j) ∧ H.card ≤ n ∧
      (primesInBlock X Y \ coveredPrimesInBlock X Y H).card ≤ threshold := by
  let P := primesInBlock X Y
  let Pz := P.image (fun p : ℕ => (p : ℤ))
  have hcard : Pz.card = P.card := by
    dsimp [Pz]
    exact card_image_of_injective _ (fun _ _ h => by exact_mod_cast h)
  have hPz : 0 < Pz.card := by simpa [hcard, P] using hP
  have hbounds : ∀ p ∈ Pz, a ≤ p ∧ p < b := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hp
    exact hPbounds q hq
  have hred : ∀ p ∈ Pz, w.Coprime ((p % (w : ℤ)).toNat) := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hp
    exact hPred q hq
  have hbudgetz : (Pz.card : ℝ) / threshold - 1 <
      (n : ℝ) * ((Pz.card : ℝ) * ((1 - ε) * w /
        (((Ico a (b + (d : ℤ))).card : ℝ) * w.totient))) := by
    simpa [hcard, P] using hbudget
  obtain ⟨H, hHJ, hcardH, hremain⟩ := moving_window_greedy_relative_error
    Pz a b d w threshold n ε hPz ht hw hwd hε hbounds hred hsmall hbudgetz
  have hpositive : ∀ j ∈ H, 0 < j := by
    intro j hj
    exact (mem_Ico.mp (mem_filter.mp (hHJ hj)).1).1
  refine ⟨H, ⟨fun h hh => hJ h (hHJ hh), hpositive⟩, hcardH, ?_⟩
  have hsub := uncovered_prime_image_subset P X Y H (by intro p hp; exact hp)
  have hle := card_le_card hsub
  have himage : ((P \ coveredPrimesInBlock X Y H).image (fun p : ℕ => (p : ℤ))).card =
      (P \ coveredPrimesInBlock X Y H).card :=
    card_image_of_injective _ (fun _ _ h => by exact_mod_cast h)
  rw [himage] at hle
  exact hle.trans hremain

private theorem positive_prime_moving_window_explicit_budget (X Y D : ℝ) (a b : ℤ)
    (d w threshold : ℕ) (ε : ℝ)
    (hP : 0 < (primesInBlock X Y).card) (ht : 0 < threshold)
    (htP : threshold ≤ (primesInBlock X Y).card)
    (hw : 0 < w) (hwd : w < d) (hε : 0 ≤ ε) (hε1 : ε < 1)
    (hD : (d : ℝ) ≤ D)
    (hPbounds : ∀ p ∈ primesInBlock X Y, a ≤ (p : ℤ) ∧ (p : ℤ) < b)
    (hlarge : ∀ p ∈ primesInBlock X Y, w < p)
    (hsmall : ((Ico a (b + (d : ℤ))).card : ℝ) * (w.totient : ℝ) ≤
      ε * d * threshold) :
    ∃ H : Finset ℤ, (AdmissibleShifts D H ∧ ∀ j ∈ H, 0 < j) ∧
      (primesInBlock X Y \ coveredPrimesInBlock X Y H).card ≤ threshold ∧
      (H.card : ℝ) ≤
        ((((primesInBlock X Y).card : ℝ) / threshold - 1) *
          (((Ico a (b + (d : ℤ))).card : ℝ) * w.totient)) /
            (((primesInBlock X Y).card : ℝ) * ((1 - ε) * w)) + 1 := by
  let N : ℝ := (primesInBlock X Y).card
  let C : ℝ := ((Ico a (b + (d : ℤ))).card : ℝ) * w.totient
  let κ : ℝ := (1 - ε) * w / C
  have hN : 0 < N := by dsimp [N]; exact_mod_cast hP
  have hT : (0 : ℝ) < threshold := by exact_mod_cast ht
  have hTN : (threshold : ℝ) ≤ N := by dsimp [N]; exact_mod_cast htP
  have hC : 0 < C := by
    obtain ⟨p, hp⟩ := Finset.card_pos.mp hP
    obtain ⟨hpa, hpb⟩ := hPbounds p hp
    have hs : (Ico a (b + (d : ℤ))).Nonempty := ⟨p, mem_Ico.mpr ⟨hpa, by omega⟩⟩
    have hspos := Finset.card_pos.mpr hs
    have hphi := Nat.totient_pos.mpr hw
    dsimp [C]
    positivity
  have hκ : 0 < κ := by dsimp [κ]; positivity
  let B := (N / threshold - 1) / (N * κ)
  let n := ⌊B⌋₊ + 1
  have hround := sharp_greedy_budget_rounding N threshold κ hN hT hTN hκ
  change N / threshold - 1 < (n : ℝ) * (N * κ) ∧ (n : ℝ) ≤ B + 1 at hround
  have hbudget : ((primesInBlock X Y).card : ℝ) / threshold - 1 <
      (n : ℝ) * (((primesInBlock X Y).card : ℝ) * ((1 - ε) * w /
        (((Ico a (b + (d : ℤ))).card : ℝ) * w.totient))) := by
    simpa [N, κ, C] using hround.1
  obtain ⟨H, hH, hHn, hremain⟩ := positive_prime_moving_window_greedy_relative_error
    X Y D a b d w threshold n ε hP ht hw hwd hε
    (forward_window_shifts_admissible d w D hD) hPbounds
    (block_primes_reduced_above_modulus X Y w hw hlarge) hsmall hbudget
  refine ⟨H, hH, hremain, ?_⟩
  have hcast : (H.card : ℝ) ≤ n := by exact_mod_cast hHn
  have hB : B = ((N / threshold - 1) * C) / (N * ((1 - ε) * w)) := by
    dsimp [B, κ]
    field_simp
  dsimp [N, C] at *
  rw [hB] at hround
  exact hcast.trans hround.2

private theorem positive_prime_moving_window_fraction_explicit_budget (X Y D c : ℝ) (a b : ℤ)
    (d w threshold : ℕ) (ε : ℝ)
    (hP : 0 < (primesInBlock X Y).card) (ht : 0 < threshold)
    (htP : threshold ≤ (primesInBlock X Y).card)
    (hw : 0 < w) (hwd : w < d) (hε : 0 ≤ ε) (hε1 : ε < 1)
    (hD : (d : ℝ) ≤ D)
    (hPbounds : ∀ p ∈ primesInBlock X Y, a ≤ (p : ℤ) ∧ (p : ℤ) < b)
    (hlarge : ∀ p ∈ primesInBlock X Y, w < p)
    (hsmall : ((Ico a (b + (d : ℤ))).card : ℝ) * (w.totient : ℝ) ≤
      ε * d * threshold)
    (hfrac : c * ((primesInBlock X Y).card : ℝ) + threshold ≤
      ((primesInBlock X Y).card : ℝ)) :
    ∃ H : Finset ℤ, (AdmissibleShifts D H ∧ ∀ j ∈ H, 0 < j) ∧
      c * ((primesInBlock X Y).card : ℝ) ≤ (coveredPrimesInBlock X Y H).card ∧
      (H.card : ℝ) ≤
        ((((primesInBlock X Y).card : ℝ) / threshold - 1) *
          (((Ico a (b + (d : ℤ))).card : ℝ) * w.totient)) /
            (((primesInBlock X Y).card : ℝ) * ((1 - ε) * w)) + 1 := by
  obtain ⟨H, hH, hremain, hbudget⟩ := positive_prime_moving_window_explicit_budget
    X Y D a b d w threshold ε hP ht htP hw hwd hε hε1 hD hPbounds hlarge hsmall
  exact ⟨H, hH, coverage_fraction_of_remainder X Y c H threshold hremain hfrac, hbudget⟩

private theorem positive_prime_moving_window_rounded_fraction_budget (X Y D c : ℝ) (a b : ℤ)
    (d w : ℕ) (ε : ℝ)
    (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hP : 0 < (primesInBlock X Y).card)
    (hlargeN : 1 ≤ (1 - c) * ((primesInBlock X Y).card : ℝ))
    (hw : 0 < w) (hwd : w < d) (hε : 0 ≤ ε) (hε1 : ε < 1)
    (hD : (d : ℝ) ≤ D)
    (hPbounds : ∀ p ∈ primesInBlock X Y, a ≤ (p : ℤ) ∧ (p : ℤ) < b)
    (hlarge : ∀ p ∈ primesInBlock X Y, w < p)
    (hsmall : ((Ico a (b + (d : ℤ))).card : ℝ) * (w.totient : ℝ) ≤
      ε * d * (⌊(1 - c) * ((primesInBlock X Y).card : ℝ)⌋₊ : ℝ)) :
    ∃ H : Finset ℤ, (AdmissibleShifts D H ∧ ∀ j ∈ H, 0 < j) ∧
      c * ((primesInBlock X Y).card : ℝ) ≤ (coveredPrimesInBlock X Y H).card ∧
      (H.card : ℝ) ≤
        ((((primesInBlock X Y).card : ℝ) /
          (⌊(1 - c) * ((primesInBlock X Y).card : ℝ)⌋₊ : ℝ) - 1) *
          (((Ico a (b + (d : ℤ))).card : ℝ) * w.totient)) /
            (((primesInBlock X Y).card : ℝ) * ((1 - ε) * w)) + 1 := by
  let N : ℕ := (primesInBlock X Y).card
  let T : ℕ := ⌊(1 - c) * (N : ℝ)⌋₊
  have ht : 0 < T := by
    have hle : 1 ≤ T := Nat.le_floor (by simpa [N] using hlargeN)
    omega
  have hfrac : c * (N : ℝ) + T ≤ N :=
    sharp_threshold_covers_fraction N c (by positivity) hc1.le
  have htNreal : (T : ℝ) ≤ N := by nlinarith [mul_nonneg hc0 (show (0 : ℝ) ≤ N by positivity)]
  have htN : T ≤ N := by exact_mod_cast htNreal
  apply positive_prime_moving_window_fraction_explicit_budget X Y D c a b d w T ε
    hP ht (by simpa [N] using htN) hw hwd hε hε1 hD hPbounds hlarge
    (by simpa [T, N] using hsmall) (by simpa [N] using hfrac)

open Asymptotics Real Nat

private theorem positive_sharp_reduced_power_cover_eventually (θ c ε : ℝ) (D : ℝ → ℝ)
    (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hε : 0 < ε) (hε1 : ε < 1) (hsupply : ShortIntervalPrimeSupply θ)
    (hupper : ∀ᶠ X : ℝ in atTop, D X ≤ X ^ θ)
    (hD : Tendsto (fun X : ℝ => D X / Real.log X) atTop atTop) :
    ∀ᶠ X : ℝ in atTop, ∃ H : Finset ℤ, (AdmissibleShifts (D X) H ∧ ∀ j ∈ H, 0 < j) ∧
      c * ((primesInBlock X (X ^ θ)).card : ℝ) ≤
        (coveredPrimesInBlock X (X ^ θ) H).card ∧
      (H.card : ℝ) ≤
        ((((primesInBlock X (X ^ θ)).card : ℝ) /
          (⌊(1 - c) * ((primesInBlock X (X ^ θ)).card : ℝ)⌋₊ : ℝ) - 1) *
          (((Finset.Ico (sharpBlockStart X)
            (sharpBlockEnd X (X ^ θ) + (sharpReducedWidth D X : ℤ))).card : ℝ) *
              (sharpReducedPrimorial D X).totient)) /
        (((primesInBlock X (X ^ θ)).card : ℝ) *
          ((1 - ε) * sharpReducedPrimorial D X)) + 1 := by
  have hN := prime_supply_block_count_tendsto θ hθ hsupply
  have hNscaled : Tendsto (fun X : ℝ => (1 - c) *
      ((primesInBlock X (X ^ θ)).card : ℝ)) atTop atTop :=
    hN.const_mul_atTop (by linarith)
  have hparams := sharp_reduced_parameters_eventually θ D hθ1 hupper hD
  have hdiag := sharp_reduced_power_diagonal_eventually θ c ε D hθ hθ1 hc1 hε hsupply hupper hD
  filter_upwards [hparams, hdiag, hN.eventually (eventually_gt_atTop 0),
    hNscaled.eventually (eventually_ge_atTop 1)] with X hp hd hn hnscaled
  have hP : 0 < (primesInBlock X (X ^ θ)).card := by exact_mod_cast hn
  have hY : 0 ≤ X ^ θ := le_trans (by positivity : (0 : ℝ) ≤ sharpReducedWidth D X) hp.2.1
  have hlarge : ∀ p ∈ primesInBlock X (X ^ θ), sharpReducedPrimorial D X < p :=
    prime_block_above_modulus X (X ^ θ) (sharpReducedPrimorial D X) hp.2.2.2.2
  exact positive_prime_moving_window_rounded_fraction_budget X (X ^ θ) (D X) c
    (sharpBlockStart X) (sharpBlockEnd X (X ^ θ)) (sharpReducedWidth D X)
    (sharpReducedPrimorial D X) ε hc0 hc1 hP hnscaled (by omega) hp.2.2.2.1
    hε.le hε1 hp.1 (sharp_block_primes_inside X (X ^ θ) hY) hlarge hd

private theorem positive_sharp_reduced_power_cover_with_slack (θ c ε lam δ : ℝ) (D : ℝ → ℝ)
    (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hε : 0 < ε) (hε1 : ε < 1) (hlam : 0 < lam) (hδ : 0 < δ)
    (hsupply : ShortIntervalPrimeSupply θ)
    (hquant : ∀ᶠ X : ℝ in atTop, lam * X ^ θ ≤
      ((primesInBlock X (X ^ θ)).card : ℝ) * Real.log X)
    (hupper : ∀ᶠ X : ℝ in atTop, D X ≤ X ^ θ)
    (hD : Tendsto (fun X : ℝ => D X / Real.log X) atTop atTop) :
    ∀ᶠ X : ℝ in atTop, ∃ H : Finset ℤ, (AdmissibleShifts (D X) H ∧ ∀ j ∈ H, 0 < j) ∧
      c * ((primesInBlock X (X ^ θ)).card : ℝ) ≤
        (coveredPrimesInBlock X (X ^ θ) H).card ∧
      (H.card : ℝ) ≤
        (c / (1 - c) * Real.exp (-eulerMascheroniConstant) / (lam * (1 - ε)) + δ) *
          Real.log X / Real.log (Real.log (D X / Real.log X)) := by
  let N : ℝ → ℝ := fun X => ((primesInBlock X (X ^ θ)).card : ℝ)
  let T : ℝ → ℝ := fun X => (⌊(1 - c) * N X⌋₊ : ℝ)
  let S : ℝ → ℝ := fun X => ((Finset.Ico (sharpBlockStart X)
    (sharpBlockEnd X (X ^ θ) + (sharpReducedWidth D X : ℤ))).card : ℝ)
  let W : ℝ → ℝ := fun X => sharpReducedPrimorial D X
  let Phi : ℝ → ℝ := fun X => (sharpReducedPrimorial D X).totient
  let g : ℝ → ℝ := fun X => Real.log (Real.log (D X / Real.log X))
  let k : ℝ := Real.exp (-eulerMascheroniConstant)
  let bound : ℝ := c / (1 - c) * k / (lam * (1 - ε))
  have hN := prime_supply_block_count_tendsto θ hθ hsupply
  have hp := sharp_threshold_potential_tendsto N c hc1 hN
  have hs := sharp_reduced_support_ratio_tendsto θ D hθ hupper hD
  have hw := sharp_reduced_totient_normalized_tendsto D hD
  have hr := sharp_budget_rounding_normalized_tendsto θ D hθ1 hupper hD
  have hproduct : Tendsto (fun X : ℝ =>
      ((N X / T X - 1) * (S X / X ^ θ) * ((Phi X / W X) * g X)) /
        (lam * (1 - ε)) + g X / Real.log X) atTop (𝓝 bound) := by
    have h := (((hp.mul hs).mul hw).div_const (lam * (1 - ε))).add hr
    simpa [N, T, S, W, Phi, g, k, bound] using h
  have hnear := hproduct.eventually (gt_mem_nhds (show bound < bound + δ by linarith))
  have hcover := positive_sharp_reduced_power_cover_eventually θ c ε D hθ hθ1 hc0 hc1
    hε hε1 hsupply hupper hD
  have hvalid := sharp_threshold_eventually_valid N c hc0 hc1 hN
  have hg : Tendsto g atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp hD)
  filter_upwards [hnear, hcover, hvalid, hquant,
    hN.eventually (eventually_gt_atTop (0 : ℝ)),
    Real.tendsto_log_atTop.eventually (eventually_gt_atTop (0 : ℝ)),
    hg.eventually (eventually_gt_atTop (0 : ℝ)), eventually_gt_atTop (0 : ℝ)] with
    X hnear hcover hv hsup hn hL hgX hX
  obtain ⟨H, hH, hfrac, hbudget⟩ := hcover
  have hT : 0 < T X := by dsimp [T]; exact_mod_cast hv.1
  have hTN : T X ≤ N X := hv.2.1
  have hY : 0 < X ^ θ := Real.rpow_pos_of_pos hX θ
  have hW : 0 < W X := by
    dsimp [W, sharpReducedPrimorial, sharpWindowPrimorial]
    exact_mod_cast primorial_pos _
  have hS : 0 ≤ S X := by dsimp [S]; positivity
  have hφ : 0 ≤ Phi X := by dsimp [Phi]; positivity
  have hcompare := sharp_budget_normalized_le (N X) (T X) (S X) (Phi X) (W X)
    (X ^ θ) (Real.log X) (g X) ε lam hn hT hTN hS hφ hW hY hL hgX.le hε1 hlam hsup
  have hfactor : 0 < g X / Real.log X := div_pos hgX hL
  have hmult := mul_le_mul_of_nonneg_right hbudget hfactor.le
  change (H.card : ℝ) * (g X / Real.log X) ≤
    (((N X / T X - 1) * (S X * Phi X)) / (N X * ((1 - ε) * W X)) + 1) *
      (g X / Real.log X) at hmult
  have hnorm : (H.card : ℝ) * (g X / Real.log X) ≤ bound + δ :=
    hmult.trans (hcompare.trans hnear.le)
  have hquot := (le_div_iff₀ hfactor).2 hnorm
  refine ⟨H, hH, hfrac, ?_⟩
  have heq : (bound + δ) / (g X / Real.log X) =
      (bound + δ) * Real.log X / g X := by field_simp
  simpa [heq, bound, k, g] using hquot

private theorem positive_sharp_reduced_power_cover_coefficient (θ c lam η : ℝ) (D : ℝ → ℝ)
    (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hlam : 0 < lam) (hη : 0 < η) (hsupply : ShortIntervalPrimeSupply θ)
    (hquant : ∀ lam₀ : ℝ, 0 < lam₀ → lam₀ < lam →
      ∀ᶠ X : ℝ in atTop, lam₀ * X ^ θ ≤
        ((primesInBlock X (X ^ θ)).card : ℝ) * Real.log X)
    (hupper : ∀ᶠ X : ℝ in atTop, D X ≤ X ^ θ)
    (hD : Tendsto (fun X : ℝ => D X / Real.log X) atTop atTop) :
    ∀ᶠ X : ℝ in atTop, ∃ H : Finset ℤ, (AdmissibleShifts (D X) H ∧ ∀ j ∈ H, 0 < j) ∧
      c * ((primesInBlock X (X ^ θ)).card : ℝ) ≤
        (coveredPrimesInBlock X (X ^ θ) H).card ∧
      (H.card : ℝ) ≤
        (Real.exp (-eulerMascheroniConstant) * c / (lam * (1 - c)) + η) *
          Real.log X / Real.log (Real.log (D X / Real.log X)) := by
  let K : ℝ := c / (1 - c) * Real.exp (-eulerMascheroniConstant)
  let B : ℝ := K / lam
  let ε : ℝ := min (1 / 4) (η / (8 * (B + 1)))
  let lam₀ : ℝ := lam / (1 + ε)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hεq : ε ≤ 1 / 4 := min_le_left _ _
  have hεsmall : ε ≤ η / (8 * (B + 1)) := min_le_right _ _
  have hε1 : ε < 1 := by linarith
  have hlam₀ : 0 < lam₀ := by dsimp [lam₀]; positivity
  have hlamlt : lam₀ < lam := by
    dsimp [lam₀]
    apply (div_lt_iff₀ (by positivity : 0 < 1 + ε)).2
    nlinarith
  have hratio : (1 + ε) / (1 - ε) ≤ 1 + 4 * ε := by
    apply (div_le_iff₀ (show 0 < 1 - ε by linarith)).2
    nlinarith [sq_nonneg ε, mul_nonneg hε.le (show 0 ≤ 1 - 2 * ε by linarith)]
  have hεbudget : 8 * ε * (B + 1) ≤ η := by
    have h := (le_div_iff₀ (show 0 < 8 * (B + 1) by positivity)).mp hεsmall
    nlinarith
  have hcoef : K / (lam₀ * (1 - ε)) ≤ B + η / 2 := by
    have hscale := mul_le_mul_of_nonneg_left hratio hB
    have heq : K / (lam₀ * (1 - ε)) = B * ((1 + ε) / (1 - ε)) := by
      dsimp [B, lam₀]
      field_simp
    rw [heq]
    nlinarith
  have hslack := positive_sharp_reduced_power_cover_with_slack θ c ε lam₀ (η / 2) D
    hθ hθ1 hc0 hc1 hε hε1 hlam₀ (by linarith) hsupply
    (hquant lam₀ hlam₀ hlamlt) hupper hD
  have hL := Real.tendsto_log_atTop.eventually (eventually_gt_atTop (0 : ℝ))
  have hg := (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp hD)).eventually
    (eventually_gt_atTop (0 : ℝ))
  filter_upwards [hslack, hL, hg] with X hcover hlog hgX
  obtain ⟨H, hH, hcover, hsize⟩ := hcover
  refine ⟨H, hH, hcover, ?_⟩
  have hfactor : 0 ≤ Real.log X / Real.log (Real.log (D X / Real.log X)) :=
    div_nonneg hlog.le hgX.le
  have hbound : K / (lam₀ * (1 - ε)) + η / 2 ≤ B + η := by linarith
  have hscaled := mul_le_mul_of_nonneg_right hbound hfactor
  have hmatch : B = Real.exp (-eulerMascheroniConstant) * c / (lam * (1 - c)) := by
    dsimp [B, K]
    field_simp
  change (H.card : ℝ) ≤ (K / (lam₀ * (1 - ε)) + η / 2) *
    Real.log X / Real.log (Real.log (D X / Real.log X)) at hsize
  rw [← hmatch]
  exact hsize.trans (by simpa [div_eq_mul_inv, mul_assoc] using hscaled)

/-- Under lower prime supply with coefficient λ, positive shifts alone
achieve the coefficient exp(−γ) c / (λ (1−c)) with in-block targets. The
bound holds eventually for every prescribed positive additive slack. -/
theorem positive_inBlock_fraction_coefficient (θ c lam η : ℝ) (D : ℝ → ℝ)
    (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hlam : 0 < lam) (hη : 0 < η)
    (hquant : ∀ lam₀ : ℝ, 0 < lam₀ → lam₀ < lam →
      ∀ᶠ X : ℝ in atTop, lam₀ * X ^ θ ≤
        ((primesInBlock X (X ^ θ)).card : ℝ) * Real.log X)
    (hupper : ∀ᶠ X : ℝ in atTop, D X ≤ X ^ θ)
    (hD : Tendsto (fun X : ℝ => D X / Real.log X) atTop atTop) :
    ∀ᶠ X : ℝ in atTop, ∃ H : Finset ℤ, (AdmissibleShifts (D X) H ∧ ∀ j ∈ H, 0 < j) ∧
      c * ((primesInBlock X (X ^ θ)).card : ℝ) ≤
        (coveredPrimesInBlock X (X ^ θ) H).card ∧
      (H.card : ℝ) ≤
        (Real.exp (-eulerMascheroniConstant) * c / (lam * (1 - c)) + η) *
          Real.log X / Real.log (Real.log (D X / Real.log X)) := by
  have hsupply : ShortIntervalPrimeSupply θ := by
    refine ⟨lam / 2, by positivity, ?_⟩
    filter_upwards [hquant (lam / 2) (by positivity) (by linarith),
      Real.tendsto_log_atTop.eventually (eventually_gt_atTop (0 : ℝ))] with X hq hL
    have hdiv : (lam / 2) * (X ^ θ / Real.log X) =
        ((lam / 2) * X ^ θ) / Real.log X := by ring
    rw [hdiv]
    exact (div_le_iff₀ hL).2 hq
  exact positive_sharp_reduced_power_cover_coefficient θ c lam η D hθ hθ1 hc0 hc1 hlam hη
    hsupply hquant hupper hD

end PrimeShifts
