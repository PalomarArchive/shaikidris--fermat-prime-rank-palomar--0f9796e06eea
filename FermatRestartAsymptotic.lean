module
public import FermatRestartMomentTransfer
public import FermatRestartUniformHit
public import FermatSubcriticalMoment
@[expose] public section

/-! # The simultaneous restart moment at the strip endpoint (1.17) -/

namespace FermatRank

open Filter Finset
open scoped Classical Topology

/-- The integer-start short prime-count premise from (3.3). The witness
length is allowed to vary with the integer start. -/
def FermatRestartShortCount (ν : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ A : ℝ, 0 < A ∧ ∀ᶠ X : ℝ in atTop,
    let S := fermatPredictionCap ν X
    (((Icc ⌈X⌉₊ ⌊3*X⌋₊).filter fun n : ℕ => ∃ y : ℝ, 0 ≤ y ∧
      y ≤ 10 * Real.sqrt X * S * Real.log X ∧
      A * Real.sqrt X / (S^4 * Real.log X) < fermatShortCountError n y).card : ℝ)
        ≤ A * X ^ (9845/14012 + ε)

private theorem eventually_restartPrimeExceptions {ν ε : ℝ}
    (hν : 0 < ν) (hν' : ν < 1) (hε : 0 < ε) (hshort : FermatRestartShortCount ν) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ X : ℝ in atTop, ∃ bad : Finset ℕ,
      bad ⊆ primeStartIndices X ∧ (bad.card : ℝ) ≤ A * X ^ (9845/14012 + ε) ∧
      ∀ i ∈ sdiff (primeStartIndices X) bad, ∀ c : ℝ,
        fermatRestartAdmissible (fermatPredictionCap ν X) i c → fermatPredictionHit i c := by
  obtain ⟨A, hA, h⟩ := hshort ε hε
  refine ⟨A, hA, ?_⟩
  have hcap : Tendsto (fermatPredictionCap ν) atTop atTop :=
    Real.tendsto_exp_atTop.comp ((tendsto_rpow_atTop hν).comp Real.tendsto_log_atTop)
  filter_upwards [h, hcap.eventually (eventually_ge_atTop A), eventually_ge_atTop (3 : ℝ),
    eventually_fermatPredictionHit_of_shortCount hν hν'] with X hX hS hX3 hhit
  let S := fermatPredictionCap ν X
  let violates (n : ℕ) :=
    ∃ y : ℝ, 0 ≤ y ∧ y ≤ 10 * Real.sqrt X * S * Real.log X ∧
      A * Real.sqrt X / (S^4 * Real.log X) < fermatShortCountError n y
  let bad := (primeStartIndices X).filter fun i => violates (nthPrime i)
  have hx : 0 ≤ X := by linarith
  refine ⟨bad, filter_subset _ _, ?_, ?_⟩
  · refine (Nat.cast_le.mpr (card_le_card_of_injOn nthPrime
      (t := (Icc ⌈X⌉₊ ⌊3*X⌋₊).filter violates) ?_ ?_)).trans hX
    · intro i hi
      obtain ⟨his, hv⟩ := mem_filter.mp hi
      obtain ⟨hp, hp'⟩ := (mem_primeStartIndices_iff hx i).1 his
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.ceil_le.mpr hp.le,
        Nat.le_floor (hp'.trans (by linarith))⟩, hv⟩
    · exact (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective.injOn
  · intro i hi
    obtain ⟨his, hin⟩ := mem_sdiff.mp hi
    refine hhit i his (fun y hy hy' => ?_)
    have hyCount : fermatShortCountError (nthPrime i) y ≤ A * Real.sqrt X / (S^4 * Real.log X) :=
      le_of_not_gt (fun herror => hin (mem_filter.mpr ⟨his, ⟨y, hy, hy', herror⟩⟩))
    have hS0 : 0 < S := hA.trans_le hS
    have hL : 0 < Real.log X := Real.log_pos (by linarith)
    have heq : S * Real.sqrt X / (S^4 * Real.log X) = Real.sqrt X / (S^3 * Real.log X) := by
      field_simp
    exact hyCount.trans ((div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hS (Real.sqrt_nonneg _)) (by positivity)).trans_eq heq)

/-- The pointwise (7/12) prime supply bounds all spans at the maximum
nominal rank by the (3/5) dyadic cutoff. -/
theorem eventually_fermatRestartRank_span_cap {ν : ℝ} (hν : ν < 1)
    (hsupply : StepLadderPrimeSupply) :
    ∀ᶠ X : ℝ in atTop, ∀ i ∈ primeStartIndices X,
      primeSpan i ⌊3 * Real.sqrt X * fermatPredictionCap ν X⌋₊ ≤ X ^ (3/5 : ℝ) := by
  obtain ⟨M, hM⟩ := eventually_atTop.mp hsupply
  have hcoef := eventually_fermatPredictionCap_mul_log_le (ν := ν) (δ := 1/12) (A := 1/12)
    hν (by norm_num) (by norm_num)
  have htail := (tendsto_rpow_atTop (show (0 : ℝ) < 3/5 - 7/12 by norm_num)).eventually
    (eventually_ge_atTop (2 : ℝ))
  filter_upwards [hcoef, htail, eventually_ge_atTop (max M (3 : ℝ)),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ))] with X hcoefX htailX hX hlog i hi
  have hX3 := (le_max_right M (3 : ℝ)).trans hX
  have hx : 0 < X := by linarith
  obtain ⟨hp, hp'⟩ := (mem_primeStartIndices_iff hx.le i).1 hi
  let p : ℝ := nthPrime i
  let S := fermatPredictionCap ν X
  let K := ⌊3 * Real.sqrt X * S⌋₊
  have hS0 : 0 < S := Real.exp_pos _
  have hL0 : 0 < Real.log X := by linarith
  have hp0 : 0 < p := hx.trans hp
  have hl : 0 < Real.log p := Real.log_pos (by change 1 < (nthPrime i : ℝ); linarith)
  have hl' : Real.log p ≤ 2 * Real.log X := by
    have ht := Real.log_le_log hp0 hp'
    rw [Real.log_mul (by norm_num) hx.ne'] at ht
    have hn := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hcount := hM p ((le_max_left _ _).trans (hX.trans hp.le))
  have hK : (K : ℝ) ≤ p ^ (7/12 : ℝ) / (2*Real.log p) := by
    apply (le_div_iff₀ (show 0 < 2*Real.log p by positivity)).2
    calc
      _ ≤ (3 * Real.sqrt X * S) * (4 * Real.log X) := mul_le_mul
        (Nat.floor_le (by positivity)) (by linarith) (by positivity) (by positivity)
      _ = 12 * Real.sqrt X * (S * Real.log X) := by ring
      _ ≤ 12 * Real.sqrt X * ((1/12) * X ^ (1/12 : ℝ)) :=
        mul_le_mul_of_nonneg_left hcoefX (by positivity)
      _ = X ^ (7/12 : ℝ) := by
        rw [Real.sqrt_eq_rpow, show (12 : ℝ) * X ^ (1/2 : ℝ) *
          (1/12 * X ^ (1/12 : ℝ)) = X ^ (1/2 : ℝ) * X ^ (1/12 : ℝ) by ring,
          ← Real.rpow_add hx]
        norm_num
      _ ≤ _ := Real.rpow_le_rpow hx.le hp.le (by norm_num)
  have hK' : K ≤ primeSuccessorCount (nthPrime i) (p ^ (7/12 : ℝ)) := by
    have ht : K ≤ Nat.primeCounting ⌊p+p^(7/12 : ℝ)⌋₊ - Nat.primeCounting ⌊p⌋₊ := by
      exact_mod_cast hK.trans hcount
    simpa only [primeSuccessorCount, p, Nat.floor_natCast] using ht
  calc
    _ ≤ p ^ (7/12 : ℝ) := (primeSpan_le_iff_le_primeSuccessorCount _ _ (by positivity)).2 hK'
    _ ≤ (2*X) ^ (7/12 : ℝ) := Real.rpow_le_rpow hp0.le hp' (by norm_num)
    _ ≤ 2 * X ^ (7/12 : ℝ) := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hx.le]
      exact mul_le_mul_of_nonneg_right (by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
          (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (7/12 : ℝ) ≤ 1)) (by positivity)
    _ ≤ X ^ (3/5 : ℝ) := calc
      _ ≤ X ^ (3/5 - 7/12 : ℝ) * X ^ (7/12 : ℝ) := mul_le_mul_of_nonneg_right htailX (by positivity)
      _ = _ := by rw [← Real.rpow_add hx]; congr 1; ring

private theorem restart_rpow_mono {B : ℕ} {r R : ℝ} (hr : 0 < r) (hR : r ≤ R) :
    (B : ℝ) ^ r ≤ (B : ℝ) ^ R := by
  by_cases h : B = 0
  · simp only [h, Nat.cast_zero, Real.zero_rpow hr.ne', Real.zero_rpow (hr.trans_le hR).ne', le_refl]
  · have hB : 1 ≤ B := Nat.one_le_iff_ne_zero.mpr h
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hB) hR

/-- Equation (1.17) on the actual dyadic prime starts and full real
coefficient band, uniformly for the moment orders from one through the
manuscript's endpoint. -/
theorem eventually_fermatRestartMoment_le (ν ε : ℝ) (hν : 0 < ν) (hν' : ν < 1/3) (hε : 0 < ε)
    (hshort : FermatRestartShortCount ν) (hlong : EndpointMomentPrimeDeficitCount)
    (hsupply : StepLadderPrimeSupply) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, ∀ r : ℝ, 1 ≤ r → r ≤ fermatEndpointMomentOrder →
      fermatRestartMoment X (fermatPredictionCap ν X) r ≤ C * X ^ (-4167/14012 + ε) := by
  let δ := ε / 6
  let θ : ℝ := 9845 / 14012
  let R := fermatEndpointMomentOrder
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hR1 : 1 ≤ R := by norm_num [R,fermatEndpointMomentOrder]
  have hR2 : 2*R ≤ 3 := by norm_num [R,fermatEndpointMomentOrder]
  have hν1 : ν < 1 := by linarith
  obtain ⟨A, hA, hgood⟩ := eventually_restartPrimeExceptions hν hν1 hδ hshort
  obtain ⟨B, hB, hlongX⟩ := hlong δ δ hδ hδ
  let D := (2 : ℝ)^R * (A * (1 + (2 : ℝ)^(2*R)) + 9*B)
  refine ⟨4 * D, by dsimp [D]; positivity, ?_⟩
  have hcoef := eventually_fermatPredictionCap_mul_log_le (ν := ν) (δ := δ) (A := 1/384)
    hν1 hδ (by norm_num)
  filter_upwards [hgood, hlongX, hcoef, eventually_fermatRestartRank_span_cap hν1 hsupply,
    eventually_dyadic_bin_count_le hδ, eventually_primeStartIndices_card_lower,
    eventually_log_le_mul_rpow hδ (show (0 : ℝ) < 1 by norm_num),
    eventually_ge_atTop (4 : ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ))] with X hg hd hcoefX hspan hbin hcard hlogX hX hl r hr hr'
  obtain ⟨bad, hbad, hbadcount, hhit⟩ := hg
  have hx : 0 < X := by linarith
  have hx1 : 1 ≤ X := by linarith
  let P := Real.sqrt X
  let S := fermatPredictionCap ν X
  let L := Real.log X
  let W := X ^ (1/2 + δ)
  let K := ⌊3*P*S⌋₊
  let H := ⌈W⌉₊
  let U := B * X ^ (θ + δ)
  let F := X ^ δ
  have hP : 0 < P := Real.sqrt_pos.2 hx
  have hP1 : 2 ≤ P := by
    have ht := Real.sqrt_le_sqrt hX
    norm_num at ht
    exact ht
  have hF : 1 ≤ F := Real.one_le_rpow hx1 hδ.le
  have hL : 0 < L := by dsimp [L]; linarith
  have hS : 1 ≤ S := one_le_fermatPredictionCap ν hx1
  have hS0 : 0 < S := zero_lt_one.trans_le hS
  have hSL : S * L ≤ F / 384 := by
    calc
      _ ≤ (1/384 : ℝ) * F := hcoefX
      _ = _ := by ring
  have hSle : S ≤ F := by
    calc
      _ ≤ S * L := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hl hS0.le
      _ ≤ F / 384 := hSL
      _ ≤ _ := by linarith
  have hW : W = P * F := by
    dsimp [W,P,F]
    rw [Real.sqrt_eq_rpow, Real.rpow_add hx]
  have hW2 : 2 ≤ W := by
    rw [hW]
    simpa only [mul_one] using mul_le_mul hP1 hF zero_le_one hP.le
  have hH2 : 2 ≤ H := by exact_mod_cast hW2.trans (Nat.le_ceil W)
  have hKle : (K : ℝ) ≤ 3*P*S := Nat.floor_le (by positivity)
  have hK1 : 1 ≤ K := by
    apply Nat.le_floor
    norm_cast
    nlinarith only [mul_nonneg hP.le (sub_nonneg.mpr hS), hP1]
  have hh : (H : ℝ) ≤ 2 * W := by
    linarith [Nat.ceil_lt_add_one (show 0 ≤ W by linarith)]
  have hbudget : (K : ℝ) ≤ H / (128 * L) := by
    apply (le_div_iff₀ (show 0 < 128*L by positivity)).2
    calc
      _ ≤ (3*P*S) * (128*L) := mul_le_mul_of_nonneg_right hKle (by positivity)
      _ = (384*P)*(S*L) := by ring
      _ ≤ (384*P)*(F/384) := mul_le_mul_of_nonneg_left hSL (by positivity)
      _ = W := by rw [hW]; ring
      _ ≤ _ := Nat.le_ceil W
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hdef (Y : ℕ) (hHY : H ≤ Y) (hY : (Y : ℝ) ≤ X^(3/5 : ℝ)) :
      ((fermatDeficitStarts X Y).card : ℝ) ≤ U * (P/Y)^(2*R-1) :=
    hd Y ((Nat.le_ceil W).trans (Nat.cast_le.mpr hHY)) hY
  have hraw := sum_fermatRestartMax_rpow_le_of_deficitCounts (by linarith : 2 < X)
    hU hR1 K H hK1 hH2 hbudget (fun i hi c hc => fermatPredictionRank_le_cap hx.le hi hc)
    hspan hdef bad hbad hhit
  have hB' : ((Nat.log 2 ⌊X ^ (3 / 5 : ℝ)⌋₊ + 1 : ℕ) : ℝ) ≤ F := by
    refine le_trans ?_ hbin
    have hq : X ^ (3/5 : ℝ) ≤ X := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (3/5 : ℝ) ≤ 1)
    exact Nat.cast_le.mpr (Nat.add_le_add_right (Nat.log_mono_right (Nat.floor_mono hq)) 1)
  have hshort' : (H / P : ℝ)^(2*R) ≤ (2 : ℝ)^(2*R) * X^(3*δ) := by
    have hi : (H : ℝ)/P ≤ 2*F := by
      apply (div_le_iff₀ hP).2
      exact hh.trans_eq (by rw [hW]; ring)
    calc
      _ ≤ (2*F)^(2*R) := Real.rpow_le_rpow (by positivity) hi (by linarith)
      _ ≤ _ := by
        rw [Real.mul_rpow (by norm_num) (by positivity : 0 ≤ F)]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        dsimp [F]
        rw [← Real.rpow_mul hx.le]
        exact Real.rpow_le_rpow_of_exponent_le hx1
          (by nlinarith only [mul_nonneg hδ.le (sub_nonneg.mpr hR2)])
  have hshort'' : (bad.card : ℝ) * (1+(H/P : ℝ)^(2*R)) ≤
      (A * (1+(2:ℝ)^(2*R))) * X^(θ+4*δ) := by
    have hW1 : 1 ≤ X^(3*δ) := Real.one_le_rpow hx1 (by positivity)
    calc
      _ ≤ (A*X^(θ+δ)) * ((1+(2:ℝ)^(2*R))*X^(3*δ)) := by
        apply mul_le_mul hbadcount _ (by positivity) (by positivity)
        rw [add_mul, one_mul]
        exact add_le_add hW1 hshort'
      _ = _ := by
        have hp : X^(θ+4*δ) = X^(θ+δ)*X^(3*δ) := by
          rw [← Real.rpow_add hx]
          congr 1
          ring
        rw [hp]
        ring
  have hratio : (K : ℝ) / P ≤ 3*F := by
    apply (div_le_iff₀ hP).2
    exact hKle.trans ((mul_le_mul_of_nonneg_left hSle (by positivity)).trans_eq (by ring))
  have hlong' : ((Nat.log 2 ⌊X ^ (3 / 5 : ℝ)⌋₊ + 1 : ℕ) : ℝ) * (3*K*U/P) ≤
      9*B * X^(θ+4*δ) := by
    have hprod : 3*(K/P : ℝ)*U ≤ 3*(3*F)*U :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hratio (by norm_num)) hU
    calc
      _ ≤ F * (3*(3*F)*U) := by
        rw [show 3*(K:ℝ)*U/P = 3*(K/P:ℝ)*U by ring]
        exact mul_le_mul hB' hprod (by positivity) (by positivity)
      _ = 9*B * X^(θ+3*δ) := by
        rw [show θ+3*δ = (δ+δ)+(θ+δ) by ring, Real.rpow_add hx, Real.rpow_add hx]
        dsimp [F,U]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)) (by positivity)
  have ht := hraw.trans (mul_le_mul_of_nonneg_left (add_le_add hshort'' hlong') (by positivity))
  have hmain : ∑ i ∈ primeStartIndices X, (fermatRestartMax S i : ℝ)^R ≤ D * X^(θ+4*δ) :=
    ht.trans_eq (by dsimp [D]; ring)
  have hN : (0 : ℝ) < (primeStartIndices X).card :=
    (div_pos hx (show 0 < 4*L by positivity)).trans_le hcard
  unfold fermatRestartMoment
  calc
    _ ≤ (D * X^(θ+4*δ)) / (primeStartIndices X).card := by
      apply div_le_div_of_nonneg_right _ hN.le
      exact (sum_le_sum (fun _ _ => restart_rpow_mono (by linarith) hr')).trans hmain
    _ ≤ (D * X^(θ+4*δ)) / (X/(4*L)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hcard
    _ = (4*D) * X^(θ+4*δ-1) * L := by
      rw [Real.rpow_sub hx, Real.rpow_one]
      field_simp
    _ ≤ (4*D) * X^(θ-1+5*δ) := by
      rw [show θ-1+5*δ = (θ+4*δ-1)+δ by ring, Real.rpow_add hx]
      calc
        _ ≤ ((4*D) * X^(θ+4*δ-1)) * X^δ := mul_le_mul_of_nonneg_left
          (by simpa only [one_mul] using hlogX) (by positivity)
        _ = _ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1
      (by dsimp [θ,δ]; linarith)) (by positivity)

private theorem restartCost_le_max_at_admissible {S c : ℝ} {i : ℕ}
    (hp : 2 < nthPrime i) (hc : fermatRestartAdmissible S i c) :
    fermatRestartCost i c ≤ fermatRestartMax S i :=
  fermatRestartCost_le_max hp (K := fermatPredictionRank i S)
    (fun _ ha => Nat.floor_mono (mul_le_mul_of_nonneg_right ha.2.1 (Real.sqrt_nonneg _))) hc

/-- The explicit consequences of (1.17) for a coefficient chosen at each prime
and for the probability that some admissible coefficient incurs a large restart. -/
theorem eventually_fermatRestartMeanTotal_and_tail_le_of_moment (ν ε : ℝ)
    (hMoment : ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
      ∀ r : ℝ, 1 ≤ r → r ≤ fermatEndpointMomentOrder →
        fermatRestartMoment X (fermatPredictionCap ν X) r ≤ C * X ^ (-4167/14012 + ε)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
      let P := primeStartIndices X
      let S := fermatPredictionCap ν X
      let bound := C * X ^ (-4167/14012 + ε)
      (∀ coeff : ℕ → ℝ, (∀ i ∈ P, fermatRestartAdmissible S i (coeff i)) →
        1 ≤ (∑ i ∈ P, (1 + (fermatRestartCost i (coeff i) : ℝ))) / P.card ∧
        (∑ i ∈ P, (1 + (fermatRestartCost i (coeff i) : ℝ))) / P.card ≤ 1 + bound) ∧
      (∀ u : ℝ, 1 ≤ u →
        ((P.filter fun i => ∃ c, fermatRestartAdmissible S i c ∧
          u ≤ (fermatRestartCost i c : ℝ)).card : ℝ) / P.card ≤
          bound * u ^ (-fermatEndpointMomentOrder)) := by
  obtain ⟨C, hC, hMoment⟩ := hMoment
  refine ⟨C, hC, ?_⟩
  filter_upwards [hMoment, eventually_primeStartIndices_card_lower, eventually_ge_atTop (3 : ℝ)]
    with X hMoment hSize hX
  let P := primeStartIndices X
  let S := fermatPredictionCap ν X
  let bound := C * X ^ (-4167/14012 + ε)
  have hP : 0 < (P.card : ℝ) := (show 0 < X / (4 * Real.log X) from
    div_pos (by linarith) (by exact mul_pos (by norm_num) (Real.log_pos (by linarith)))).trans_le hSize
  have hp (i : ℕ) (hi : i ∈ P) : 2 < nthPrime i := by
    have hi' := ((mem_primeStartIndices_iff (by linarith : 0 ≤ X) i).mp hi).1
    exact_mod_cast (show (2 : ℝ) < nthPrime i by linarith)
  have hr : 1 ≤ fermatEndpointMomentOrder := by norm_num [fermatEndpointMomentOrder]
  have hMean := hMoment 1 le_rfl hr
  have hEnd := hMoment fermatEndpointMomentOrder hr le_rfl
  constructor
  · intro coeff hcoeff
    have hLower : (P.card : ℝ) ≤ ∑ i ∈ P, (1 + (fermatRestartCost i (coeff i) : ℝ)) := by
      simpa using (sum_le_sum fun i (_ : i ∈ P) =>
        (show (1 : ℝ) ≤ 1 + (fermatRestartCost i (coeff i) : ℝ) from
          le_add_of_nonneg_right (Nat.cast_nonneg _)))
    refine ⟨(le_div_iff₀ hP).mpr (by simpa), ?_⟩
    have hUpper : (∑ i ∈ P, (fermatRestartCost i (coeff i) : ℝ)) ≤
        ∑ i ∈ P, (fermatRestartMax S i : ℝ) :=
      sum_le_sum fun i hi => Nat.cast_le.mpr (restartCost_le_max_at_admissible (hp i hi) (hcoeff i hi))
    change (∑ i ∈ P, (1 + (fermatRestartCost i (coeff i) : ℝ))) / P.card ≤ 1 + bound
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one, add_div, div_self hP.ne']
    exact add_le_add le_rfl ((div_le_div_of_nonneg_right hUpper hP.le).trans
      (by simpa [fermatRestartMoment, P, S, bound] using hMean))
  · intro u hu
    let E := P.filter fun i => ∃ c, fermatRestartAdmissible S i c ∧ u ≤ (fermatRestartCost i c : ℝ)
    let r := fermatEndpointMomentOrder
    have hu₀ : 0 < u := zero_lt_one.trans_le hu
    have huv : 0 < u ^ r := Real.rpow_pos_of_pos hu₀ _
    have hSum : (E.card : ℝ) * u ^ r ≤ ∑ i ∈ P, (fermatRestartMax S i : ℝ) ^ r := by
      calc
        _ = ∑ _i ∈ E, u ^ r := by rw [sum_const, nsmul_eq_mul]
        _ ≤ ∑ i ∈ E, (fermatRestartMax S i : ℝ) ^ r := by
          apply sum_le_sum
          intro i hi
          obtain ⟨hiP, c, hc, huc⟩ := mem_filter.mp hi
          exact Real.rpow_le_rpow hu₀.le
            (huc.trans (Nat.cast_le.mpr (restartCost_le_max_at_admissible (hp i hiP) hc)))
            (zero_le_one.trans hr)
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
    change (E.card : ℝ) / P.card ≤ bound * u ^ (-r)
    rw [Real.rpow_neg hu₀.le, ← div_eq_mul_inv]
    apply (le_div_iff₀ huv).mpr
    rw [div_mul_eq_mul_div]
    exact (div_le_div_of_nonneg_right hSum hP.le).trans
      (by simpa [fermatRestartMoment, P, S, bound, r] using hEnd)

end FermatRank
