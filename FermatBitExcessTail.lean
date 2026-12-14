module
public import FermatBitCohortGeometry
public import FermatRank.PostWindowExcess

@[expose] public section

/-! # Exceptional tail on the actual product-bit cohort -/

namespace FermatRank

open Filter Finset Real
open scoped Classical Topology

/-- The same short-count exceptional set controls the span at every
permitted rank to any inverse-bit-power precision. -/
theorem eventually_bitGoodSpan_of_shortCount (hshort : FermatRestartShortCount (1/4)) (D : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ ℓ : ℕ in atTop,
      let Y := fermatBitScale ℓ
      let X := Y/2
      let S := fermatPredictionCap (1/4) X
      ((fermatBitShortBadStarts A X).card : ℝ) ≤ A*Y^(3/4 : ℝ) ∧
      ∀ i ∈ primeStartIndices X, ∀ k : ℕ, 1 ≤ k → (k:ℝ) ≤ 3*Real.sqrt X*S →
        nthPrime i ∉ fermatBitShortBadStarts A X →
        |primeSpan i k-(k:ℝ)*Real.log (nthPrime i:ℝ)| ≤ Real.sqrt Y/(ℓ:ℝ)^D := by
  obtain ⟨A,hA,h⟩ := hshort (3/4-9845/14012) (by norm_num)
  let Q := 12/Real.log 2
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have hX := tendsto_fermatBitScale_atTop.atTop_div_const (by norm_num : (0:ℝ)<2)
  have hS : Tendsto (fermatPredictionCap (1/4)) atTop atTop :=
    Real.tendsto_exp_atTop.comp ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/4)).comp
      Real.tendsto_log_atTop)
  refine ⟨A,hA,?_⟩
  filter_upwards [hX.eventually h, hX.eventually_ge_atTop 3,
    (hS.comp hX).eventually_ge_atTop A,
    (Real.tendsto_log_atTop.comp hX).eventually_ge_atTop 2,
    hX.eventually (source_decay_absorbs_log_powers D (4*Q^D) 1 (by positivity) zero_lt_one),
    eventually_ge_atTop (4:ℕ)] with ℓ hCard hX' hSA hLog hDecay hℓ
  let Y := fermatBitScale ℓ
  let X := Y/2
  let S := fermatPredictionCap (1/4) X
  let L := Real.log X
  have hX₃ : 3 ≤ X := hX'
  have hX₀ : 0 < X := by linarith
  have hY₀ : 0 < Y := Real.rpow_pos_of_pos (by norm_num) _
  have hL : 2 ≤ L := hLog
  have hL₀ : 0 < L := by linarith
  have hS₁ : 1 ≤ S := one_le_fermatPredictionCap _ (by linarith)
  have hS₀ : 0 < S := zero_lt_one.trans_le hS₁
  have hXY : X ≤ Y := by dsimp [X]; linarith
  have hCard' : ((fermatBitShortBadStarts A X).card:ℝ) ≤ A*Y^(3/4 : ℝ) := by
    have hC : ((fermatBitShortBadStarts A X).card:ℝ) ≤ A*X^(9845/14012+(3/4-9845/14012) : ℝ) := hCard
    norm_num at hC
    exact hC.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hX₀.le hXY (by norm_num)) hA.le)
  refine ⟨hCard',?_⟩
  intro i hi k hk hkcap hbad
  have ⟨hp,hp'⟩ := (mem_primeStartIndices_iff hX₀.le i).1 hi
  have hpR : nthPrime i ∈ Icc ⌈X⌉₊ ⌊3*X⌋₊ := by
    exact mem_Icc.mpr ⟨Nat.ceil_le.mpr hp.le,(Nat.le_floor_iff (by positivity)).2 (by linarith)⟩
  have hcount (y : ℝ) (hy : 0 ≤ y) (hy' : y ≤ 10*Real.sqrt X*S*L) :
      fermatShortCountError (nthPrime i) y ≤ Real.sqrt X/(S^3*L) := by
    have hNo : fermatShortCountError (nthPrime i) y ≤ A*Real.sqrt X/(S^4*L) := by
      by_contra! hh
      exact hbad (mem_filter.mpr ⟨hpR,y,hy,hy',hh⟩)
    have hAS : A ≤ S := hSA
    refine hNo.trans ?_
    apply (div_le_div_iff₀ (by positivity : 0 < S^4*L) (by positivity : 0 < S^3*L)).2
    calc
      _ ≤ (S*Real.sqrt X)*(S^3*L) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hAS (Real.sqrt_nonneg _)) (by positivity)
      _ = _ := by ring
  have hSpan := abs_primeSpan_sub_rank_log_le_of_shortError (by linarith : 2 < X)
    hL hS₁ hp (by linarith only [hp',hX₃]) hk hkcap hcount
  have hℓ' : (4:ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hLform : L = (((ℓ:ℝ)/2)-1)*Real.log 2 := by
    dsimp only [L,X]
    rw [Real.log_div hY₀.ne' (by norm_num),log_fermatBitScale]
    ring
  have hℓL : (ℓ:ℝ) ≤ Q*L := by
    rw [hLform]
    dsimp [Q]
    field_simp
    nlinarith
  have hD : 4*(ℓ:ℝ)^D ≤ S^3 := by
    change 4*Q^D*L^D*Real.exp (-(L^(1/4 : ℝ))) ≤ 1 at hDecay
    rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _),one_mul] at hDecay
    have hh := pow_le_pow_left₀ (by linarith : (0:ℝ)≤ℓ) hℓL D
    rw [mul_pow] at hh
    have hPow := mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ)≤4)
    have hS' : S ≤ S^3 := by
      rw [show (3:ℕ)=1+2 by decide,pow_add,pow_one]
      exact le_mul_of_one_le_right hS₀.le (one_le_pow₀ hS₁)
    change 4*Q^D*L^D ≤ S at hDecay
    exact (hPow.trans (by simpa only [mul_assoc] using hDecay)).trans hS'
  refine hSpan.trans ?_
  apply (div_le_div_iff₀ (by positivity : 0 < S^3) (pow_pos (by linarith : (0:ℝ)<ℓ) _)).2
  calc
    _ = (4*(ℓ:ℝ)^D)*Real.sqrt X := by ring
    _ ≤ S^3*Real.sqrt X := mul_le_mul_of_nonneg_right hD (Real.sqrt_nonneg _)
    _ ≤ _ := by rw [mul_comm]; exact
      mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hXY) (by positivity)

theorem postWindowExcess_le_rankExcess {ℓ : ℕ} (hℓ : 0 < ℓ) (i k : ℕ) :
    postWindowExcess ℓ (nthPrime i) (nthPrime (i+k)) ≤ fermatRankExcess i k := by
  have hW : 1 ≤ scanWidth ℓ := by
    unfold scanWidth
    have hpos : 0 < ℓ^2 := pow_pos hℓ _
    omega
  unfold postWindowExcess fermatRankExcess fermatStepCount
  split_ifs <;> omega

/-- The released post-window mean consumes a tail estimate on the actual
cohort. The uniform square-root-rank span cap bounds the cost of each bad
start, and (3.3) bounds their number. -/
theorem exceptionalExcessTail_of_restartShortCount_rh
    (hshort : FermatRestartShortCount (1/4)) (hRH : RiemannHypothesis) :
    ExceptionalExcessTail := by
  obtain ⟨A,hA,hGood⟩ := eventually_bitGoodSpan_of_shortCount hshort 3
  have hX := tendsto_fermatBitScale_atTop.atTop_div_const (by norm_num : (0:ℝ)<2)
  have hS : Tendsto (fermatPredictionCap (1/4)) atTop atTop :=
    Real.tendsto_exp_atTop.comp ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/4)).comp
      Real.tendsto_log_atTop)
  refine ⟨8*A,by positivity,?_⟩
  filter_upwards [hGood,eventually_fermatBitRank_window_bounds hRH,cohort_cards_lower_and_upper,
    (hS.comp hX).eventually_ge_atTop (2*cStar),hX.eventually_ge_atTop 3,
    eventually_bitPolynomial_le_scale_rpow 1 (1/12) zero_lt_one (by norm_num) 2,
    eventually_ge_atTop (1:ℕ)] with ℓ hg hGeom hC hS' hX' hPol hℓ α hα hα'
  let Y := fermatBitScale ℓ
  let X := Y/2
  let S := fermatPredictionCap (1/4) X
  let cohort := bitCellCohort ℓ α
  let good (i : ℕ) := |primeSpan i (rankRule ℓ α (nthPrime i)) -
    (rankRule ℓ α (nthPrime i):ℝ)*Real.log (nthPrime i:ℝ)| ≤ Real.sqrt Y/(ℓ:ℝ)^3
  let bad := cohort.filter (fun i => ¬good i)
  let waste (i : ℕ) := (postWindowExcess ℓ (nthPrime i) (nthPrime (i+rankRule ℓ α (nthPrime i))) : ℝ)
  have hY₀ : 0 < Y := Real.rpow_pos_of_pos (by norm_num) _
  have hX₃ : 3 ≤ X := hX'
  have hX₀ : 0 < X := by linarith
  have hY₁ : 1 ≤ Y := by dsimp [X] at hX₃; linarith
  have hS₀ : 0 ≤ S := Real.exp_nonneg _
  have hℓ₁ : (1:ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hℓ₀ : (0:ℝ) < ℓ := zero_lt_one.trans_le hℓ₁
  have hsmall (i : ℕ) (hi : i ∈ cohort) : (rankRule ℓ α (nthPrime i):ℝ) ≤ 3*Real.sqrt X*S := by
    obtain ⟨_,hp,_,hk,_⟩ := hGeom α hα hα' i hi
    have hsqrt : Real.sqrt (nthPrime i:ℝ) ≤ 2*Real.sqrt X := by
      apply (Real.sqrt_le_iff).2
      refine ⟨by positivity,?_⟩
      rw [mul_pow,Real.sq_sqrt hX₀.le]
      dsimp [X]
      nlinarith
    calc
      _ ≤ _ := hk
      _ ≤ S*(2*Real.sqrt X) := mul_le_mul hS' hsqrt (Real.sqrt_nonneg _) hS₀
      _ ≤ _ := by nlinarith only [mul_nonneg hS₀ (Real.sqrt_nonneg X)]
  have hb : (bad.card : ℝ) ≤ A*Y^(3/4 : ℝ) := by
    have hi : bad.image nthPrime ⊆ fermatBitShortBadStarts A X := by
      intro p hp
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
      obtain ⟨hic,hib⟩ := mem_filter.mp hi
      obtain ⟨hP,_,hk,_,_⟩ := hGeom α hα hα' i hic
      by_contra hn
      exact hib (hg.2 i hP _ hk (hsmall i hic) hn)
    have hc : bad.card ≤ (fermatBitShortBadStarts A X).card := by
      rw [← card_image_of_injective bad (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective]
      exact card_le_card hi
    exact (Nat.cast_le.mpr hc).trans hg.1
  have hWaste (i : ℕ) (hi : i ∈ bad) : waste i ≤ Y^(1/6 : ℝ) := by
    obtain ⟨hP,hpy,hk,_,hspan⟩ := hGeom α hα hα' i (mem_filter.mp hi).1
    have hp := ((mem_primeStartIndices_iff hX₀.le i).1 hP).1
    let k := rankRule ℓ α (nthPrime i)
    have hspan' : primeSpan i k ≤ Y^(7/12 : ℝ) :=
      hspan.trans (Real.rpow_le_rpow (Nat.cast_nonneg _) hpy.le (by norm_num))
    have hspan₀ : 0 ≤ primeSpan i k := sub_nonneg.mpr
      (by exact_mod_cast Nat.nth_monotone Nat.infinite_setOfPred_prime (Nat.le_add_right i k))
    calc
      _ ≤ (fermatRankExcess i k : ℝ) := by
        change (postWindowExcess ℓ (nthPrime i) (nthPrime (i+k)):ℝ) ≤ _
        exact_mod_cast postWindowExcess_le_rankExcess (show 0 < ℓ by omega) i k
      _ ≤ (primeSpan i k)^2/(16*X) := fermatRankExcess_le_span_sq (by linarith) hp hk
      _ ≤ (Y^(7/12 : ℝ))^2/(16*X) :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ hspan₀ hspan' 2) (by positivity)
      _ ≤ Y^(1/6 : ℝ) := by
        have he : (Y^(7/12 : ℝ))^2 = Y^(1/6 : ℝ)*Y := by
          rw [← Real.rpow_add_one hY₀.ne']
          rw [← Real.rpow_natCast _ 2,← Real.rpow_mul hY₀.le]
          norm_num
        rw [he]
        apply (div_le_iff₀ (by positivity : 0 < 16*X)).mpr
        apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hY₀.le _)
        dsimp [X]
        linarith
  have hc : (1/8:ℝ)*(Y/(ℓ:ℝ)) ≤ (cohort.card:ℝ) := (hC.2.2 α hα hα').1
  have hp : (ℓ:ℝ)^2 ≤ Y^(1/12 : ℝ) :=
    (pow_le_pow_left₀ hℓ₀.le (by linarith : (ℓ:ℝ)≤(ℓ:ℝ)+8) 2).trans
      (by simpa only [one_mul] using hPol)
  have hlY : (ℓ:ℝ) ≤ Y^(1/12 : ℝ) := (by nlinarith : (ℓ:ℝ)≤(ℓ:ℝ)^2).trans hp
  have he : Y^(11/12 : ℝ)*Y^(1/12 : ℝ) = Y := by rw [← Real.rpow_add hY₀]; norm_num
  have hcount : (bad.card:ℝ) ≤ 8*A*(cohort.card:ℝ)/(ℓ:ℝ) := by
    apply (le_div_iff₀ hℓ₀).mpr
    have hAY : A*Y ≤ 8*A*(cohort.card:ℝ)*(ℓ:ℝ) := by
      have hh := mul_le_mul_of_nonneg_right hc hℓ₀.le
      rw [mul_assoc,div_mul_cancel₀ _ hℓ₀.ne'] at hh
      nlinarith only [mul_le_mul_of_nonneg_left hh hA.le]
    -- Use the lower cohort normalization once after absorbing both bit powers.
    have hpow : (bad.card:ℝ)*(ℓ:ℝ)^2 ≤ A*Y := by
      calc
        _ ≤ (A*Y^(3/4 : ℝ))*Y^(1/12 : ℝ) :=
          mul_le_mul hb hp (by positivity) (by positivity)
        _ ≤ _ := by
          rw [mul_assoc,← Real.rpow_add hY₀]
          exact mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow_of_exponent_le hY₁
            (by norm_num : (3/4+1/12 : ℝ) ≤ 1)).trans_eq (Real.rpow_one _)) hA.le
    have hco : A*Y ≤ (8*A*(cohort.card:ℝ))*(ℓ:ℝ) := hAY
    apply le_of_mul_le_mul_right _ hℓ₀
    rw [mul_assoc,← pow_two]
    exact hpow.trans hco
  have hsum : (∑ i ∈ bad, waste i) ≤ 8*A*(cohort.card:ℝ) := by
    apply le_of_mul_le_mul_right _ hℓ₀
    have h₀ : (∑ i ∈ bad, waste i) ≤ A*Y^(11/12 : ℝ) := by
      calc
        _ ≤ ∑ _i ∈ bad, Y^(1/6 : ℝ) := sum_le_sum hWaste
        _ = (bad.card:ℝ)*Y^(1/6 : ℝ) := by simp
        _ ≤ (A*Y^(3/4 : ℝ))*Y^(1/6 : ℝ) := mul_le_mul_of_nonneg_right hb (by positivity)
        _ = _ := by rw [mul_assoc,← Real.rpow_add hY₀]; norm_num
    calc
      _ ≤ (A*Y^(11/12 : ℝ))*Y^(1/12 : ℝ) :=
        mul_le_mul h₀ hlY hℓ₀.le (by positivity)
      _ = A*Y := by rw [mul_assoc,he]
      _ ≤ _ := by
        have hh := mul_le_mul_of_nonneg_right hc hℓ₀.le
        rw [mul_assoc,div_mul_cancel₀ _ hℓ₀.ne'] at hh
        nlinarith only [mul_le_mul_of_nonneg_left hh hA.le]
  exact ⟨hcount,hsum⟩

end FermatRank
