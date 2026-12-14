module
public import FermatBitCriticalPhase
public import FermatBitExcessTail

@[expose] public section

/-! # Critical mean post-window excess -/

namespace FermatRank

open Filter Finset Real
open scoped Classical Topology

/-- At the fixed critical coefficient, the actual mean post-window
work obeys the same bit-power saving as the miss count. Under RH the
pointwise span cap is available with any positive power margin. -/
theorem eventually_fermatBitCriticalMeanExcess_le_rh (hRH : RiemannHypothesis)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ ℓ : ℕ in atTop,
      let C := bitCellCohort ℓ 0
      let meanU : ℝ :=
        (∑ i ∈ C, (postWindowExcess ℓ (nthPrime i)
          (nthPrime (i+rankRule ℓ 0 (nthPrime i))) : ℝ)) / (C.card:ℝ)
      0 < C.card ∧ meanU ≤ A*(2:ℝ)^(-(4167/28024-ε)*(ℓ:ℝ)) := by
  let u := min (ε/4) (1/12 : ℝ)
  have hu : 0 < u := lt_min (by positivity : 0 < ε/4) (by norm_num)
  have hub : u ≤ 1/12 := min_le_right _ _
  have hb : 1/2 < 1/2+u := by linarith
  obtain ⟨M,hM⟩ := eventually_atTop.mp (eventually_span_at_prime_le hb
    (power_prime_supply_rh hRH hb (by linarith)) (2*cStar) (by have := cStar_pos; positivity))
  obtain ⟨A,hA,h⟩ := eventually_fermatBit_fixedPhase_of_RH hRH cStar_pos hu
  have hX := tendsto_fermatBitScale_atTop.atTop_div_const (by norm_num : (0:ℝ)<2)
  refine ⟨8*A,by positivity,?_⟩
  filter_upwards [h,eventually_fermatBitRank_window_bounds hRH,cohort_cards_lower_and_upper,
    hX.eventually_ge_atTop (max M 3),
    eventually_bitPolynomial_le_scale_rpow 1 u zero_lt_one hu 1,eventually_ge_atTop 1]
    with ℓ hBad hRank hCards hX' hLt hℓ
  let Y := fermatBitScale ℓ
  let X := Y/2
  let C := bitCellCohort ℓ 0
  let B := C.filter fun i => nthPrime i ∈ fermatBitShortBadStarts A X
  let waste (i : ℕ) : ℝ := postWindowExcess ℓ (nthPrime i) (nthPrime (i+rankRule ℓ 0 (nthPrime i)))
  have hα : fermatFixedCoefficientAlpha ℓ cStar = 0 := by simp [fermatFixedCoefficientAlpha,cStar_pos.ne']
  simp only [hα] at hBad
  have hcards := hCards.2.2 0 le_rfl zero_le_one
  have hC : (0:ℝ) < C.card := by exact_mod_cast hcards.2
  have hY : 0 < Y := Real.rpow_pos_of_pos (by norm_num) _
  have hY₁ : 1 ≤ Y := by
    have hh : 3 ≤ X := (le_max_right M 3).trans hX'
    dsimp only [X] at hh
    linarith
  have hX₃ : 3 ≤ X := (le_max_right M 3).trans hX'
  have hℓ₀ : (0:ℝ) < ℓ := by exact_mod_cast (show 0 < ℓ by omega)
  have hℓu : (ℓ:ℝ) ≤ Y^u := by linarith [show (ℓ:ℝ)+8 ≤ Y^u by simpa only [one_mul,pow_one] using hLt]
  have hBc : (B.card:ℝ) ≤ A*Y^(9845/14012+u) := by
    have hinj : Function.Injective nthPrime := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective
    have hsub : B.image nthPrime ⊆ fermatBitShortBadStarts A X := by
      intro p hp
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
      exact (mem_filter.mp hi).2
    exact ((Nat.cast_le.mpr ((card_image_of_injective B hinj).symm.le.trans
      (card_le_card hsub))) : (B.card:ℝ) ≤ _).trans hBad.1
  have hWork (i : ℕ) (hi : i ∈ C) : waste i ≤ Y^(2*u) := by
    let k := rankRule ℓ 0 (nthPrime i)
    obtain ⟨hP,hpY,hk,hkcap,_⟩ := hRank 0 le_rfl zero_le_one i hi
    have hp := ((mem_primeStartIndices_iff (by linarith : 0 ≤ X) i).1 hP).1
    have hSpan := hM (nthPrime i) ((le_max_left _ _).trans (hX'.trans hp.le)) i k rfl hkcap
    have hSpan' : primeSpan i k ≤ Y^(1/2+u) :=
      hSpan.trans (Real.rpow_le_rpow (Nat.cast_nonneg _) hpY.le (by positivity))
    have hSpan₀ : 0 ≤ primeSpan i k := sub_nonneg.mpr
      (by exact_mod_cast Nat.nth_monotone Nat.infinite_setOfPred_prime (Nat.le_add_right i k))
    calc
      _ ≤ (fermatRankExcess i k : ℝ) := by
        change (postWindowExcess ℓ (nthPrime i) (nthPrime (i+k)):ℝ) ≤ _
        exact_mod_cast postWindowExcess_le_rankExcess (show 0 < ℓ by omega) i k
      _ ≤ (primeSpan i k)^2/(16*X) := fermatRankExcess_le_span_sq (by linarith) hp hk
      _ ≤ (Y^(1/2+u))^2/(16*X) :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ hSpan₀ hSpan' 2) (by positivity)
      _ ≤ Y^(2*u) := by
        have hpow : (Y^(1/2+u))^2 = Y^(2*u)*Y := by
          rw [← Real.rpow_add_one hY.ne']
          rw [← Real.rpow_natCast _ 2,← Real.rpow_mul hY.le]
          congr 1
          norm_num
          ring
        rw [hpow]
        apply (div_le_iff₀ (by positivity : 0 < 16*X)).mpr
        apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hY.le _)
        dsimp [X]
        linarith
  have hsumEq : (∑ i ∈ C,waste i) = ∑ i ∈ B,waste i := by
    rw [← sum_filter_add_sum_filter_not C (fun i => nthPrime i ∈ fermatBitShortBadStarts A X)]
    suffices (∑ i ∈ C.filter (fun i => nthPrime i ∉ fermatBitShortBadStarts A X),waste i) = 0 by
      rw [this,add_zero]
    apply sum_eq_zero
    intro i hi
    have hh := (hBad.2 i (mem_filter.mp hi).1).2.2 (mem_filter.mp hi).2
    have hhit := hh.mpr le_rfl
    simp [waste,postWindowExcess,hhit]
  have hsum : (∑ i ∈ C,waste i) ≤ A*Y^(9845/14012+3*u) := by
    rw [hsumEq]
    calc
      _ ≤ ∑ _i ∈ B, Y^(2*u) := sum_le_sum (fun i hi => hWork i (mem_filter.mp hi).1)
      _ = (B.card:ℝ)*Y^(2*u) := by simp
      _ ≤ (A*Y^(9845/14012+u))*Y^(2*u) :=
        mul_le_mul_of_nonneg_right hBc (Real.rpow_nonneg hY.le _)
      _ = _ := by rw [mul_assoc,← Real.rpow_add hY]; congr 2; ring
  refine ⟨hcards.2,?_⟩
  change (∑ i ∈ C,waste i)/(C.card:ℝ) ≤ 8*A*(2:ℝ)^(-(4167/28024-ε)*(ℓ:ℝ))
  apply (div_le_iff₀ hC).mpr
  have hD : (1/8:ℝ)*(Y/(ℓ:ℝ)) ≤ (C.card:ℝ) := hcards.1
  have hsmall : Y/(ℓ:ℝ) ≤ 8*(C.card:ℝ) := by linarith only [hD]
  have hr : (2:ℝ)^(-(4167/28024-ε)*(ℓ:ℝ)) = Y^(-(4167/14012:ℝ)+2*ε) := by
    dsimp only [Y,fermatBitScale]
    rw [← Real.rpow_mul (by norm_num)]
    congr 1
    ring
  rw [hr]
  calc
    _ ≤ A*Y^(9845/14012+3*u) := hsum
    _ ≤ A*(Y^(-(4167/14012:ℝ)+2*ε)*(Y/(ℓ:ℝ))) := by
      apply mul_le_mul_of_nonneg_left _ hA.le
      rw [← mul_div_assoc,← Real.rpow_add_one hY.ne']
      apply (le_div_iff₀ hℓ₀).mpr
      refine (mul_le_mul_of_nonneg_left hℓu (Real.rpow_nonneg hY.le _)).trans ?_
      rw [← Real.rpow_add hY]
      exact Real.rpow_le_rpow_of_exponent_le hY₁ (by linarith only [min_le_left (ε/4) (1/12:ℝ),hε])
    _ ≤ _ := (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hsmall (Real.rpow_nonneg hY.le _)) hA.le).trans_eq (by ring)

end FermatRank
