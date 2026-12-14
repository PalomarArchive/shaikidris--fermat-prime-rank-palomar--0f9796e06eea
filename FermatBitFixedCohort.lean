module
public import FermatBitCohortGeometry

@[expose] public section

/-! # The actual bit cohort for a fixed nominal coefficient -/

namespace FermatRank

open Finset Filter Real
open scoped Classical Topology


theorem bitFixedCoefficient_eq {ℓ : ℕ} (hℓ : 0 < ℓ) (c : ℝ) :
    cStar*(1+fermatFixedCoefficientAlpha ℓ c/(ℓ:ℝ)) = c := by
  have h : (ℓ:ℝ) ≠ 0 := (Nat.cast_pos.mpr hℓ).ne'
  unfold fermatFixedCoefficientAlpha
  field_simp [h,cStar_pos.ne']
  ring

theorem rankRule_fixedCoefficient {ℓ : ℕ} (hℓ : 0 < ℓ) (c : ℝ) (i : ℕ) :
    rankRule ℓ (fermatFixedCoefficientAlpha ℓ c) (nthPrime i) = fermatPredictionRank i c := by
  unfold rankRule fermatPredictionRank
  rw [bitFixedCoefficient_eq hℓ c]

/-- For any fixed coefficient the symmetric difference is bounded
directly in prime indices. No analytic span estimate is used here. -/
theorem bitCellCohort_symmDiff_ref_le_of_coefficient {ℓ : ℕ} {α C : ℝ}
    (hℓ : 6 ≤ ℓ) (hC₀ : 0 ≤ cStar*(1+α/(ℓ:ℝ))) (hC : cStar*(1+α/(ℓ:ℝ)) ≤ C) :
    let K := ⌊C*Real.sqrt (fermatBitScale ℓ)⌋₊
    (refPrimeIndices ℓ \ bitCellCohort ℓ α).card +
      (bitCellCohort ℓ α \ refPrimeIndices ℓ).card ≤ 2*K := by
  intro K
  let Y := fermatBitScale ℓ
  let a := Y/Real.sqrt 2
  let S := (range (2^ℓ)).filter fun i => (nthPrime i:ℝ) < Y
  let k (i : ℕ) := rankRule ℓ α (nthPrime i)
  let A := S.filter fun i => a ≤ (nthPrime i:ℝ) ∧ (nthPrime i:ℝ) < Y
  let B := S.filter fun i => a^2 ≤ (nthPrime i:ℝ)*(nthPrime (i+k i):ℝ) ∧
    (nthPrime i:ℝ)*(nthPrime (i+k i):ℝ) < Y^2
  have hY : 0 < Y := Real.rpow_pos_of_pos (by norm_num) _
  have ha : 0 < a := div_pos hY (Real.sqrt_pos.mpr (by norm_num))
  have haY : a ≤ Y := div_le_self hY.le (Real.one_le_sqrt.mpr (by norm_num))
  have ha' : 2 < a := by
    have hℓ' : (6:ℝ) ≤ ℓ := by exact_mod_cast hℓ
    have hY' : 8 ≤ Y := by
      calc
        _ = (2:ℝ)^(3:ℝ) := by norm_num
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have hs : Real.sqrt (2:ℝ) ≤ 2 := (Real.sqrt_le_iff).2 ⟨by norm_num,by norm_num⟩
    dsimp only [a]
    apply (lt_div_iff₀ (by positivity)).2
    linarith
  have hasq : a^2 = (2^(ℓ-1) : ℕ) := by
    dsimp only [a]
    rw [div_pow,Real.sq_sqrt (by norm_num),fermatBitScale_half_sq (by omega)]
  have hk : ∀ i ∈ S, k i ≤ K := by
    intro i hi
    have hip := (mem_filter.mp hi).2
    unfold k rankRule
    apply Nat.floor_mono
    exact mul_le_mul hC (Real.sqrt_le_sqrt hip.le) (Real.sqrt_nonneg _) (hC₀.trans hC)
  have hsym := cohort_symmDiff_card_le S k K ha haY hk
  have hA : refPrimeIndices ℓ = A := by
    ext i
    simp only [refPrimeIndices,A,S,mem_filter,Y,a,fermatBitScale]
    tauto
  have hsub : bitCellCohort ℓ α ⊆ B := by
    intro i hi
    obtain ⟨hir,_,hlo,hhi⟩ := mem_filter.mp hi
    have hlo' : a^2 ≤ (nthPrime i:ℝ)*(nthPrime (i+k i):ℝ) := by rw [hasq]; exact_mod_cast hlo
    have hhi' : (nthPrime i:ℝ)*(nthPrime (i+k i):ℝ) < Y^2 := by
      rw [fermatBitScale_sq]
      exact_mod_cast hhi
    have hmono : (nthPrime i:ℝ) ≤ nthPrime (i+k i) := by
      exact_mod_cast (Nat.nth_monotone Nat.infinite_setOfPred_prime (Nat.le_add_right i (k i)))
    have hp : (nthPrime i:ℝ) < Y := by
      by_contra! hn
      have hle : Y*Y ≤ (nthPrime i:ℝ)*(nthPrime (i+k i):ℝ) :=
        mul_le_mul hn (hn.trans hmono) hY.le (Nat.cast_nonneg _)
      rw [pow_two] at hhi'
      exact hhi'.not_ge hle
    unfold B
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hir,hp⟩,hlo',hhi'⟩
  have hBoth : A ∩ B ⊆ bitCellCohort ℓ α := by
    intro i hi
    obtain ⟨hAi,hBi⟩ := mem_inter.mp hi
    unfold A at hAi
    unfold B at hBi
    have hp := (mem_filter.mp hAi).2.1
    obtain ⟨hs,hlo,hhi⟩ := mem_filter.mp hBi
    rw [hasq] at hlo
    rw [fermatBitScale_sq] at hhi
    exact mem_filter.mpr ⟨(mem_filter.mp hs).1,(by have hh := ha'.trans_le hp; exact_mod_cast hh),
      (by exact_mod_cast hlo),(by exact_mod_cast hhi)⟩
  have h1 : refPrimeIndices ℓ \ bitCellCohort ℓ α ⊆ A \ B := by
    intro i hi
    obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
    rw [hA] at hi
    exact mem_sdiff.mpr ⟨hi,fun hb => hn (hBoth (mem_inter.mpr ⟨hi,hb⟩))⟩
  have h2 : bitCellCohort ℓ α \ refPrimeIndices ℓ ⊆ B \ A := by
    rw [hA]
    exact fun i hi => mem_sdiff.mpr ⟨hsub (mem_sdiff.mp hi).1,(mem_sdiff.mp hi).2⟩
  exact (Nat.add_le_add (card_le_card h1) (card_le_card h2)).trans hsym

/-- The uniform reference count transfers to the actual cohort at any
fixed positive coefficient. -/
theorem eventually_fermatFixedCohort_card_lower (c : ℝ) (hc : 0 < c) :
    ∀ᶠ ℓ : ℕ in atTop, let Y := fermatBitScale ℓ
      (1/8:ℝ)*(Y/(ℓ:ℝ)) ≤ (bitCellCohort ℓ (fermatFixedCoefficientAlpha ℓ c)).card ∧
      0 < (bitCellCohort ℓ (fermatFixedCoefficientAlpha ℓ c)).card := by
  filter_upwards [cohort_cards_lower_and_upper,eventually_ge_atTop (6:ℕ),
    eventually_bitPolynomial_le_scale_rpow (16*c) (1/2) (by positivity) (by norm_num) 1]
    with ℓ hRef hℓ hp
  let Y := fermatBitScale ℓ
  let K := ⌊c*Real.sqrt Y⌋₊
  let α := fermatFixedCoefficientAlpha ℓ c
  let C := bitCellCohort ℓ α
  have hℓ₁ : (1:ℝ) ≤ ℓ := by exact_mod_cast (show 1 ≤ ℓ by omega)
  have hℓ₀ : (0:ℝ) < ℓ := zero_lt_one.trans_le hℓ₁
  have hC := bitFixedCoefficient_eq (show 0 < ℓ by omega) c
  have hdiff := bitCellCohort_symmDiff_ref_le_of_coefficient (C := c) hℓ
    (hC.symm ▸ hc.le) hC.le
  change (refPrimeIndices ℓ \ C).card + _ ≤ 2*K at hdiff
  have hRef' : (1/4:ℝ)*(Y/(ℓ:ℝ)) ≤ (refPrimeIndices ℓ).card := hRef.1
  have hunion : refPrimeIndices ℓ ⊆ C ∪ (refPrimeIndices ℓ \ C) := by
    intro i hi
    by_cases h : i ∈ C
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hi,h⟩)
  have hcards : ((refPrimeIndices ℓ).card:ℝ) ≤ (C.card:ℝ)+2*(K:ℝ) := by
    have hh := (card_le_card hunion).trans (card_union_le _ _)
    exact_mod_cast (show (refPrimeIndices ℓ).card ≤ C.card+2*K by omega)
  have hY₀ : 0 < Y := Real.rpow_pos_of_pos (by norm_num) _
  have hK : (K:ℝ) ≤ c*Real.sqrt Y := Nat.floor_le (by positivity)
  have hp' : 16*c*(ℓ:ℝ) ≤ Real.sqrt Y := by
    rw [Real.sqrt_eq_rpow]
    exact (mul_le_mul_of_nonneg_left (by linarith : (ℓ:ℝ) ≤ (ℓ:ℝ)+8)
      (by positivity : 0 ≤ 16*c)).trans (by simpa only [pow_one] using hp)
  have hSmall : 2*(K:ℝ) ≤ (1/8:ℝ)*(Y/(ℓ:ℝ)) := by
    have hh := mul_le_mul_of_nonneg_right hp' (Real.sqrt_nonneg Y)
    rw [← pow_two,Real.sq_sqrt hY₀.le] at hh
    have hk' := mul_le_mul_of_nonneg_right hK hℓ₀.le
    rw [← mul_div_assoc]
    exact (le_div_iff₀ hℓ₀).2 (by nlinarith only [hh,hk'])
  have hLower : (1/8:ℝ)*(Y/(ℓ:ℝ)) ≤ (C.card:ℝ) := by
    linarith only [hcards,hSmall,hRef']
  exact ⟨hLower,by exact_mod_cast (show 0 < (C.card:ℝ) from
    (mul_pos (by norm_num : (0:ℝ)<1/8) (div_pos hY₀ hℓ₀)).trans_le hLower)⟩

end FermatRank
