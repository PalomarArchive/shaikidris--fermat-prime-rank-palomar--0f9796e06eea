module
public import FermatBitFixedCohort
public import FermatPsiShortCountRH
public import FermatRank.PrefixCutoff

@[expose] public section

/-! # The critical and fixed-coefficient bit-cell power rates -/

namespace FermatRank

open Filter Finset Real
open scoped Classical Topology

/-- The strict midpoint-gap condition is the exact comparison with the
integer cutoff, using the irrational square root of a distinct prime product. -/
theorem fermatBit_midpointGap_lt_iff {ℓ p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp₂ : 2 < p) (hpq : p < q) :
    (((p+q)/2:ℕ):ℝ) - Real.sqrt ((p*q:ℕ):ℝ) < ((scanWidth ℓ+1:ℕ):ℝ) ↔ q ≤ prefixCutoff ℓ p := by
  rw [← prefix_contains_midpoint_iff hp hq hp₂ hpq]
  have hc := ceil_sqrt_mul_prime hp hq hpq
  obtain ⟨h₁,h₂⟩ := sqrt_mul_prime_bounds hp hq hpq
  constructor
  · intro h
    refine ⟨ceil_sqrt_le_midpoint hp hq hp₂ hpq,?_⟩
    rw [hc]
    have h' : (((p+q)/2:ℕ):ℝ) < ((Nat.sqrt (p*q)+1+scanWidth ℓ+1:ℕ):ℝ) := by
      push_cast at *
      linarith
    have hn : (p+q)/2 < Nat.sqrt (p*q)+1+scanWidth ℓ+1 := by exact_mod_cast h'
    omega
  · rintro ⟨_,h⟩
    rw [hc] at h
    have h' : (((p+q)/2:ℕ):ℝ) ≤ ((Nat.sqrt (p*q)+1+scanWidth ℓ:ℕ):ℝ) := by exact_mod_cast h
    push_cast at *
    linarith

private theorem cStar_log_squared : cStar^2*(Real.log 2)^2/32 = (1/64:ℝ) := by
  unfold cStar
  have hL := Real.log_pos (show (1:ℝ)<2 by norm_num)
  rw [div_pow,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
  field_simp [hL.ne']
  ring

private theorem eventually_bit_supercritical_margin {c : ℝ} (hc : cStar < c) :
    ∀ᶠ ℓ : ℕ in atTop,
      (ℓ:ℝ)^2/64+3 ≤ c^2*(((ℓ:ℝ)-1)*Real.log 2)^2/32 := by
  let B := c^2*(Real.log 2)^2/32
  have hB : 1/64 < B := by
    have h := pow_lt_pow_left₀ (n := 2) hc cStar_pos.le (by norm_num)
    have hL := Real.log_pos (show (1:ℝ)<2 by norm_num)
    rw [← cStar_log_squared]
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right h (sq_pos_of_pos hL)) (by norm_num)
  have hB₀ : 0 < B := (by norm_num : (0:ℝ)<1/64).trans hB
  have hh : 0 < B-1/64 := sub_pos.mpr hB
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop ((2*B+3)/(B-1/64)),
    eventually_ge_atTop (1:ℕ)] with ℓ hℓ hℓ'
  have h₁ : (1:ℝ) ≤ ℓ := by exact_mod_cast hℓ'
  have h₂ := (div_le_iff₀ hh).1 hℓ
  have h₃ := mul_le_mul_of_nonneg_right h₂ (by linarith : 0 ≤ (ℓ:ℝ))
  change _ ≤ c^2*(((ℓ:ℝ)-1)*Real.log 2)^2/32
  calc
    _ ≤ B*((ℓ:ℝ)-1)^2 := by nlinarith only [h₃,h₁,hB₀]
    _ = _ := by dsimp only [B]; ring

/-- The phase of a correctly rounded start is determined by its own
product and the coefficient, including the critical endpoint. -/
theorem fermatBit_prefix_phase_of_hit {ℓ i : ℕ} {c : ℝ}
    (hℓ : 1 ≤ ℓ) (hc : 0 < c) (hi : i ∈ bitCellCohort ℓ (fermatFixedCoefficientAlpha ℓ c))
    (hk : 1 ≤ fermatPredictionRank i c) (hh : fermatPredictionHit i c)
    (hmargin : cStar < c → (ℓ:ℝ)^2/64+3 ≤ c^2*(((ℓ:ℝ)-1)*Real.log 2)^2/32) :
    (nthPrime (i+fermatPredictionRank i c) ≤ prefixCutoff ℓ (nthPrime i) ↔ c ≤ cStar) := by
  let p := nthPrime i
  let k := fermatPredictionRank i c
  let q := nthPrime (i+k)
  let N := p*q
  let a := (p+q)/2
  have he := rankRule_fixedCoefficient (show 0 < ℓ by omega) c i
  have hmem := (mem_filter.mp hi).2
  change 2 < p ∧ 2^(ℓ-1) ≤ p*nthPrime (i+rankRule ℓ (fermatFixedCoefficientAlpha ℓ c) p) ∧
    p*nthPrime (i+rankRule ℓ (fermatFixedCoefficientAlpha ℓ c) p) < 2^ℓ at hmem
  change rankRule ℓ (fermatFixedCoefficientAlpha ℓ c) p = k at he
  rw [he] at hmem
  obtain ⟨hp,hlo,hhi⟩ := hmem
  change 2^(ℓ-1) ≤ N at hlo
  change N < 2^ℓ at hhi
  have hpq : p < q := Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega : i < i+k)
  have hpp : p.Prime := Nat.prime_nth_prime _
  have hqp : q.Prime := Nat.prime_nth_prime _
  have hpo := hpp.eq_two_or_odd.resolve_left (by omega : p ≠ 2)
  have hqo := hqp.eq_two_or_odd.resolve_left (by omega : q ≠ 2)
  have hround := (roundFermatCenter_eq_iff (midpoint_mod_two_eq_fermatCenterParity hpo hqo) _).1 hh
  change -1 < (a:ℝ)-fermatPredictedCenter N c ∧ (a:ℝ)-fermatPredictedCenter N c ≤ 1 at hround
  unfold fermatPredictedCenter at hround
  have hNpos : 0 < N := Nat.mul_pos hpp.pos hqp.pos
  have hN : 0 < (N:ℝ) := Nat.cast_pos.mpr hNpos
  have hN₁ : 1 ≤ (N:ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hL : 0 ≤ Real.log N := Real.log_nonneg hN₁
  have hlog₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogHi : Real.log N < (ℓ:ℝ)*Real.log 2 := by
    have hn : (N:ℝ) < (2:ℝ)^ℓ := by exact_mod_cast hhi
    simpa only [Real.log_pow] using Real.log_lt_log hN hn
  have hlogLo : ((ℓ:ℝ)-1)*Real.log 2 ≤ Real.log N := by
    have hn : (2:ℝ)^(ℓ-1) ≤ (N:ℝ) := by exact_mod_cast hlo
    simpa only [Real.log_pow,Nat.cast_sub hℓ,Nat.cast_one] using Real.log_le_log (by positivity) hn
  have hℓ' : (1:ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hu := scanWidth_add_one_eq ℓ
  have hd := dEll_bounds ℓ
  change q ≤ prefixCutoff ℓ p ↔ _
  rw [← fermatBit_midpointGap_lt_iff hpp hqp hp hpq]
  change (a:ℝ)-Real.sqrt (N:ℝ) < ((scanWidth ℓ+1:ℕ):ℝ) ↔ _
  constructor
  · intro hHit
    by_contra! hn
    have hm := hmargin hn
    have hpos : 0 ≤ ((ℓ:ℝ)-1)*Real.log 2 := mul_nonneg (sub_nonneg.mpr hℓ') hlog₂.le
    have hsq := pow_le_pow_left₀ hpos hlogLo 2
    have hscale := mul_le_mul_of_nonneg_left hsq (sq_nonneg c)
    linarith only [hHit,hround.1,hm,hscale,hu,hd.2]
  · intro hC
    have hc₂ := pow_le_pow_left₀ hc.le hC 2
    have hsq := pow_lt_pow_left₀ (n := 2) hlogHi hL (by norm_num)
    have hscale := (mul_le_mul_of_nonneg_right hc₂ (sq_nonneg (Real.log N))).trans_lt
      (mul_lt_mul_of_pos_left hsq (sq_pos_of_pos cStar_pos))
    have heq : cStar^2*((ℓ:ℝ)*Real.log 2)^2/32 = (ℓ:ℝ)^2/64 := by
      rw [mul_pow]
      nlinarith only [congrArg (fun x : ℝ => (ℓ:ℝ)^2*x) cStar_log_squared]
    linarith only [hscale,hround.2,hu,hd.1,heq]

/-- The actual fixed-coefficient starts eventually have positive ranks
and the correct prefix phase at every nonexceptional start. -/
theorem eventually_fermatBit_fixedPhase_of_RH (hRH : RiemannHypothesis)
    {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ ℓ : ℕ in atTop,
      let Y := fermatBitScale ℓ
      let X := Y/2
      let α := fermatFixedCoefficientAlpha ℓ c
      ((fermatBitShortBadStarts A X).card:ℝ) ≤ A*Y^(9845/14012+ε) ∧
      ∀ i ∈ bitCellCohort ℓ α,
        1 ≤ rankRule ℓ α (nthPrime i) ∧ i ∈ primeStartIndices X ∧
        (nthPrime i ∉ fermatBitShortBadStarts A X →
          (nthPrime (i+rankRule ℓ α (nthPrime i)) ≤ prefixCutoff ℓ (nthPrime i) ↔ c ≤ cStar)) := by
  obtain ⟨A,hA,hCount⟩ := (fermatRestartShortCount_of_RH (ν := 1/4)
    (by norm_num) (by norm_num) hRH) ε hε
  have hX := tendsto_fermatBitScale_atTop.atTop_div_const (by norm_num : (0:ℝ)<2)
  have hS : Tendsto (fermatPredictionCap (1/4)) atTop atTop :=
    Real.tendsto_exp_atTop.comp ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/4)).comp
      Real.tendsto_log_atTop)
  have hmargin : ∀ᶠ ℓ : ℕ in atTop, cStar < c →
      (ℓ:ℝ)^2/64+3 ≤ c^2*(((ℓ:ℝ)-1)*Real.log 2)^2/32 := by
    by_cases h : cStar < c
    · exact (eventually_bit_supercritical_margin h).mono fun _ h' _ => h'
    · exact Eventually.of_forall (fun _ h' => (h h').elim)
  refine ⟨A,hA,?_⟩
  filter_upwards [hX.eventually hCount,
    eventually_fermatBitCohort_geometry (stepLadderPrimeSupply_rh hRH) c hc,
    hX.eventually (eventually_fermatPredictionHit_of_shortCount (ν := 1/4) (by norm_num) (by norm_num)),
    (hS.comp hX).eventually_ge_atTop (max c A),hX.eventually_ge_atTop (max 3 ((1/c)^2)),
    eventually_ge_atTop (1:ℕ),hmargin]
    with ℓ hCount hGeo hHit hS' hX' hℓ hmarginℓ
  let Y := fermatBitScale ℓ
  let X := Y/2
  let S := fermatPredictionCap (1/4) X
  let α := fermatFixedCoefficientAlpha ℓ c
  have hX₃ : 3 ≤ X := (le_max_left _ _).trans hX'
  have hX₀ : 0 < X := by linarith
  have hXY : X ≤ Y := by
    change 0 < Y/2 at hX₀
    change Y/2 ≤ Y
    linarith only [hX₀]
  have hY₀ : 0 < Y := Real.rpow_pos_of_pos (by norm_num) _
  have hS₁ : 1 ≤ S := one_le_fermatPredictionCap _ (by linarith)
  have hL : 0 < Real.log X := Real.log_pos (by linarith)
  have hceil : 0 < ℓ := by omega
  have hcEq := bitFixedCoefficient_eq hceil c
  have hCS : c ≤ S := (le_max_left _ _).trans hS'
  have hAS : A ≤ S := (le_max_right _ _).trans hS'
  have hBound : ((fermatBitShortBadStarts A X).card:ℝ) ≤ A*Y^(9845/14012+ε) := by
    have h₀ : ((fermatBitShortBadStarts A X).card:ℝ) ≤ A*X^(9845/14012+ε) := hCount
    exact h₀.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hX₀.le hXY (by positivity)) hA.le)
  refine ⟨hBound,?_⟩
  intro i hi
  have hP := (hGeo α (hcEq.symm ▸ hc.le) hcEq.le i hi).1
  have hp := ((mem_primeStartIndices_iff hX₀.le i).1 hP)
  have hsq : (1/c)^2 ≤ (nthPrime i:ℝ) := ((le_max_right _ _).trans hX').trans hp.1.le
  have hks : 1/c ≤ Real.sqrt (nthPrime i:ℝ) := Real.le_sqrt_of_sq_le hsq
  have hkc : 1 ≤ c*Real.sqrt (nthPrime i:ℝ) := by
    have hh := mul_le_mul_of_nonneg_left hks hc.le
    rwa [mul_one_div,div_self hc.ne'] at hh
  have hk : 1 ≤ fermatPredictionRank i c := Nat.le_floor (by exact_mod_cast hkc)
  have he := rankRule_fixedCoefficient hceil c i
  refine ⟨he.symm ▸ hk,hP,?_⟩
  intro hNot
  have hpR : nthPrime i ∈ Icc ⌈X⌉₊ ⌊3*X⌋₊ :=
    mem_Icc.mpr ⟨Nat.ceil_le.mpr hp.1.le,(Nat.le_floor_iff (by positivity)).2 (by linarith [hp.2])⟩
  have hGood (y : ℝ) (hy : 0 ≤ y) (hy' : y ≤ 10*Real.sqrt X*S*Real.log X) :
      fermatShortCountError (nthPrime i) y ≤ Real.sqrt X/(S^3*Real.log X) := by
    have hComp : fermatShortCountError (nthPrime i) y ≤ A*Real.sqrt X/(S^4*Real.log X) := by
      by_contra! hToo
      exact hNot (mem_filter.mpr ⟨hpR,y,hy,hy',hToo⟩)
    refine hComp.trans ((div_le_div_iff₀ (by positivity) (by positivity)).mpr ?_)
    have hh := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hAS (Real.sqrt_nonneg X))
      (by positivity : 0 ≤ S^3*Real.log X)
    exact hh.trans_eq (by ring)
  have hh : fermatPredictionHit i c := hHit i hP hGood c ⟨hc,hCS,hk⟩
  rw [he]
  exact fermatBit_prefix_phase_of_hit hℓ hc hi hk hh hmarginℓ


/-- Only the short-count exceptional starts can be in the opposite phase. -/
theorem eventually_fermatFixedOppositePhaseCount_le_rh (hRH : RiemannHypothesis)
    {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ ℓ : ℕ in atTop,
      (fermatFixedOppositePhaseCount ℓ c : ℝ) ≤ A*(fermatBitScale ℓ)^(9845/14012+ε) := by
  obtain ⟨A,hA,h⟩ := eventually_fermatBit_fixedPhase_of_RH hRH hc hε
  refine ⟨A,hA,?_⟩
  filter_upwards [h] with ℓ hℓ
  let α := fermatFixedCoefficientAlpha ℓ c
  let s := (bitCellCohort ℓ α).filter fun i =>
    let p := nthPrime i
    let q := nthPrime (i+rankRule ℓ α p)
    if c ≤ cStar then ¬q ≤ prefixCutoff ℓ p else q ≤ prefixCutoff ℓ p
  let B := fermatBitShortBadStarts A (fermatBitScale ℓ/2)
  have hinj : Function.Injective nthPrime := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective
  have hsub : s.image nthPrime ⊆ B := by
    intro p hp
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    obtain ⟨hico,hbad⟩ := mem_filter.mp hi
    by_contra! hn
    have hp := (hℓ.2 i hico).2.2 hn
    by_cases hC : c ≤ cStar
    · have hMiss := hp.mpr hC
      exact (show ¬_ from by simpa [hC] using hbad) hMiss
    · exact hC (hp.mp (by simpa [hC] using hbad))
  have hcards : (s.card:ℝ) ≤ (B.card:ℝ) := by
    exact_mod_cast ((card_image_of_injective s hinj).symm.le.trans (card_le_card hsub))
  exact hcards.trans hℓ.1

/-- The literal bit exponent for misses at or below the critical
coefficient and for hits above it. The normalization uses the actual
cohort at the fixed coefficient. -/
theorem eventually_fermatFixedOppositePhaseProb_le_rh (hRH : RiemannHypothesis)
    {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ ℓ : ℕ in atTop,
      let C := bitCellCohort ℓ (fermatFixedCoefficientAlpha ℓ c)
      0 < C.card ∧ (fermatFixedOppositePhaseCount ℓ c : ℝ) / C.card ≤
        A*(2:ℝ)^(-(4167/28024-ε)*(ℓ:ℝ)) := by
  obtain ⟨A,hA,h⟩ := eventually_fermatFixedOppositePhaseCount_le_rh hRH hc hε
  refine ⟨8*A,by positivity,?_⟩
  filter_upwards [h,eventually_fermatFixedCohort_card_lower c hc,
    eventually_bitPolynomial_le_scale_rpow 1 ε zero_lt_one hε 1,
    eventually_ge_atTop 1] with ℓ hn hD hp hℓ
  let Y := fermatBitScale ℓ
  let C := bitCellCohort ℓ (fermatFixedCoefficientAlpha ℓ c)
  let N := fermatFixedOppositePhaseCount ℓ c
  have hY : 0 < Y := Real.rpow_pos_of_pos (by norm_num) _
  have hC : (0:ℝ) < C.card := by exact_mod_cast hD.2
  have hℓ₀ : 0 < (ℓ:ℝ) := by exact_mod_cast (show 0 < ℓ by omega)
  have hp' : (ℓ:ℝ) ≤ Y^ε := by linarith [show (ℓ:ℝ)+8 ≤ Y^ε by simpa only [one_mul,pow_one] using hp]
  refine ⟨hD.2,?_⟩
  change (N:ℝ)/(C.card:ℝ) ≤ 8*A*(2:ℝ)^(-(4167/28024-ε)*(ℓ:ℝ))
  apply (div_le_iff₀ hC).mpr
  have hD' : (1/8:ℝ)*(Y/(ℓ:ℝ)) ≤ (C.card:ℝ) := hD.1
  have hsmall : Y/(ℓ:ℝ) ≤ 8*(C.card:ℝ) := by linarith only [hD']
  have hr : (2:ℝ)^(-(4167/28024-ε)*(ℓ:ℝ)) = Y^(-(4167/14012:ℝ)+2*ε) := by
    dsimp only [Y,fermatBitScale]
    rw [← Real.rpow_mul (by norm_num)]
    congr 1
    ring
  rw [hr]
  calc
    _ ≤ A*Y^(9845/14012+ε) := hn
    _ ≤ A*(Y^(-(4167/14012:ℝ)+2*ε)*(Y/(ℓ:ℝ))) := by
      apply mul_le_mul_of_nonneg_left _ hA.le
      rw [← mul_div_assoc,← Real.rpow_add_one hY.ne']
      apply (le_div_iff₀ hℓ₀).mpr
      refine (mul_le_mul_of_nonneg_left hp' (Real.rpow_nonneg hY.le _)).trans_eq ?_
      rw [← Real.rpow_add hY]
      congr 1
      ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hsmall (Real.rpow_nonneg hY.le _)) hA.le).trans_eq (by ring)

/-- In particular the critical miss probability has the stated
bit-length power saving at the fixed coefficient `cStar`. -/
theorem eventually_fermatBitCriticalMissProb_le_rh (hRH : RiemannHypothesis)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ ℓ : ℕ in atTop,
      0 < (bitCellCohort ℓ 0).card ∧
      (cohortMissCount ℓ 0 : ℝ) / (bitCellCohort ℓ 0).card ≤
        A*(2:ℝ)^(-(4167/28024-ε)*(ℓ:ℝ)) := by
  obtain ⟨A,hA,h⟩ := eventually_fermatFixedOppositePhaseProb_le_rh hRH cStar_pos hε
  refine ⟨A,hA,?_⟩
  exact h.mono (fun ℓ hℓ => by
    simpa [fermatFixedOppositePhaseCount,fermatFixedCoefficientAlpha,cohortMissCount,
      cStar_pos.ne'] using hℓ)

end FermatRank
