module
public import Mathlib.Analysis.PSeries
public import Mathlib.Algebra.Order.Floor.Ring
@[expose] public section

/-! # Passing from a decaying frequency kernel to unit-scale energy -/

namespace FermatRank

open Finset
open scoped Classical

/-- The integrable inverse-square cutoff on a frequency difference. -/
noncomputable def fermatFrequencyKernel (t : ℝ) : ℝ := 1/(1+|t|)^2

private theorem fermatFrequencyKernel_nonneg (t : ℝ) : 0 ≤ fermatFrequencyKernel t := by
  unfold fermatFrequencyKernel
  positivity

private theorem fermatFrequencyKernel_even (t : ℝ) :
    fermatFrequencyKernel (-t) = fermatFrequencyKernel t := by
  simp only [fermatFrequencyKernel,abs_neg]

/-- The unit-bin energy dominates the decaying weighted convolution
uniformly over the size, location, and weights of the finite frequency set. -/
theorem exists_fermat_frequency_convolution_le_unit_energy :
    ∃ K : ℝ, 0 < K ∧ ∀ {ι : Type} (s : Finset ι) (freq weight : ι → ℝ),
      (∀ i ∈ s, 0 ≤ weight i) →
      (∑ i ∈ s, ∑ j ∈ s, weight i*weight j*fermatFrequencyKernel (freq i-freq j)) ≤
        K * ∑ i ∈ s, ∑ j ∈ s, if |freq i-freq j| ≤ 1 then weight i*weight j else 0 := by
  let k (z : ℤ) := fermatFrequencyKernel (z : ℝ)
  have hnat : Summable (fun n : ℕ => k n) := by
    have h := (summable_nat_add_iff (f := fun n : ℕ => 1/(n : ℝ)^2) 1).2
      (Real.summable_one_div_nat_pow.2 (show 1 < (2 : ℕ) by norm_num))
    simpa only [k,fermatFrequencyKernel,Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _),
      Nat.cast_add,Nat.cast_one,add_comm] using h
  have hsum : Summable k := Summable.of_nat_of_neg hnat (by
    simpa only [k,Int.cast_neg,fermatFrequencyKernel_even] using hnat)
  let C := ∑' z : ℤ, k z
  have hC0 : 0 ≤ C := tsum_nonneg (fun z => fermatFrequencyKernel_nonneg z)
  have hrow (B : Finset ℤ) (a : ℤ) : ∑ b ∈ B, k (a-b) ≤ C := by
    calc
      _ = ∑ z ∈ B.image (fun b => a-b), k z := by
        classical
        rw [sum_image]
        intro x _ y _ h
        exact sub_right_injective h
      _ ≤ _ := hsum.sum_le_tsum _ (fun z _ => fermatFrequencyKernel_nonneg z)
  have hsym (a b : ℤ) : k (a-b) = k (b-a) := by
    dsimp [k]
    rw [Int.cast_sub,Int.cast_sub,← neg_sub,fermatFrequencyKernel_even]
  have hbin_kernel (x y : ℝ) :
      fermatFrequencyKernel (x-y) ≤ 4*k (⌊x⌋-⌊y⌋) := by
    have hx := Int.floor_le x
    have hx' := Int.lt_floor_add_one x
    have hy := Int.floor_le y
    have hy' := Int.lt_floor_add_one y
    have ha : |((⌊x⌋-⌊y⌋ : ℤ) : ℝ)| ≤ |x-y|+1 := by
      rw [Int.cast_sub,abs_le]
      constructor
      · linarith only [hy,hx',neg_abs_le (x-y)]
      · linarith only [hx,hy',le_abs_self (x-y)]
    have hb : 1+|((⌊x⌋-⌊y⌋ : ℤ) : ℝ)| ≤ 2*(1+|x-y|) := by
      linarith only [ha,abs_nonneg (x-y)]
    unfold fermatFrequencyKernel
    dsimp [k,fermatFrequencyKernel]
    have hp := pow_le_pow_left₀ (show 0 ≤ 1+|((⌊x⌋-⌊y⌋ : ℤ) : ℝ)| by positivity) hb 2
    have hpos : 0 < (1+|x-y|)^2 := by positivity
    have hpos' : 0 < (1+|((⌊x⌋-⌊y⌋ : ℤ) : ℝ)|)^2 := by positivity
    rw [← mul_div_assoc,mul_one]
    apply (div_le_div_iff₀ hpos hpos').2
    nlinarith only [hp]
  refine ⟨4*(C+1), by positivity, ?_⟩
  intro ι s freq weight hw
  let label (i : ι) := ⌊freq i⌋
  let B := s.image label
  let W (b : ℤ) := ∑ i ∈ s.filter (fun j => label j=b), weight i
  have hW (b : ℤ) : 0 ≤ W b := sum_nonneg (fun i hi => hw i (mem_filter.mp hi).1)
  have hlinear (f : ℤ → ℝ) :
      (∑ i ∈ s, weight i * f (label i)) = ∑ b ∈ B, W b*f b := by
    rw [← sum_fiberwise_of_maps_to (fun i (hi : i ∈ s) => mem_image_of_mem label hi)]
    apply sum_congr rfl
    intro b _
    dsimp only [W]
    rw [sum_mul]
    apply sum_congr rfl
    intro i hi
    rw [(mem_filter.mp hi).2]
  have hbin :
      (∑ i ∈ s, ∑ j ∈ s, weight i*weight j*k (label i-label j)) =
        ∑ a ∈ B, ∑ b ∈ B, W a*W b*k (a-b) := by
    calc
      _ = ∑ i ∈ s, weight i * (∑ j ∈ s, weight j*k (label i-label j)) := by
        apply sum_congr rfl
        intro i _
        simp only [mul_sum,mul_assoc]
      _ = ∑ i ∈ s, weight i * (∑ b ∈ B, W b*k (label i-b)) := by
        apply sum_congr rfl
        intro i _
        rw [hlinear (fun b => k (label i-b))]
      _ = ∑ a ∈ B, W a*(∑ b ∈ B,W b*k (a-b)) := hlinear (fun a => ∑ b ∈ B, W b*k (a-b))
      _ = _ := by simp only [mul_sum,mul_assoc]
  have hbinBound : (∑ a ∈ B,∑ b ∈ B,W a*W b*k (a-b)) ≤ C*(∑ a ∈ B,W a^2) := by
    have hhalf : (∑ a ∈ B,∑ b ∈ B,W a*W b*k (a-b)) ≤
        ∑ a ∈ B,∑ b ∈ B,((W a^2+W b^2)/2)*k (a-b) := by
      apply sum_le_sum
      intro a _
      apply sum_le_sum
      intro b _
      exact mul_le_mul_of_nonneg_right (by nlinarith only [sq_nonneg (W a-W b)])
        (fermatFrequencyKernel_nonneg _)
    have heq : (∑ a ∈ B,∑ b ∈ B,((W a^2+W b^2)/2)*k (a-b)) =
        ∑ a ∈ B, W a^2*(∑ b ∈ B,k (a-b)) := by
      have hswap : (∑ a ∈ B, ∑ b ∈ B, W b^2*k (a-b)) =
          ∑ a ∈ B, ∑ b ∈ B, W a^2*k (a-b) := by
        rw [sum_comm]
        apply sum_congr rfl
        intro a _
        apply sum_congr rfl
        intro b _
        rw [hsym b a]
      calc
        _ = (1/2 : ℝ) * ((∑ a ∈ B,∑ b ∈ B,W a^2*k (a-b)) +
            ∑ a ∈ B,∑ b ∈ B,W b^2*k (a-b)) := by
          rw [mul_add]
          simp only [mul_sum, ← sum_add_distrib]
          apply sum_congr rfl
          intro a _
          apply sum_congr rfl
          intro b _
          ring
        _ = _ := by
          rw [hswap, ← two_mul, ← mul_assoc]
          norm_num
          simp only [mul_sum]
    rw [heq] at hhalf
    refine hhalf.trans ?_
    rw [mul_sum]
    apply sum_le_sum
    intro a _
    exact ((mul_le_mul_of_nonneg_left (hrow B a) (sq_nonneg (W a))).trans_eq (mul_comm _ _))
  have hnear (i j : ι) (hij : label i=label j) : |freq i-freq j| ≤ 1 := by
    have hi := Int.floor_le (freq i)
    have hi' := Int.lt_floor_add_one (freq i)
    have hj := Int.floor_le (freq j)
    have hj' := Int.lt_floor_add_one (freq j)
    have he : (⌊freq i⌋ : ℝ) = (⌊freq j⌋ : ℝ) := by exact_mod_cast hij
    rw [abs_le]
    constructor <;> linarith only [hi,hi',hj,hj',he]
  have henergy : (∑ a ∈ B,W a^2) ≤
      ∑ i ∈ s, ∑ j ∈ s, if |freq i-freq j| ≤ 1 then weight i*weight j else 0 := by
    calc
      _ = ∑ i ∈ s, weight i * W (label i) := by
        rw [hlinear]
        simp only [pow_two]
      _ = ∑ i ∈ s, ∑ j ∈ s, if label j=label i then weight i*weight j else 0 := by
        apply sum_congr rfl
        intro i _
        dsimp only [W]
        rw [mul_sum,sum_filter]
      _ ≤ _ := by
        apply sum_le_sum
        intro i hi
        apply sum_le_sum
        intro j hj
        by_cases h : label j=label i
        · simp only [ite_eq_left h,ite_eq_left (hnear i j h.symm),le_refl]
        · rw [ite_eq_right h]
          split_ifs
          · exact mul_nonneg (hw i hi) (hw j hj)
          · rfl
  calc
    _ ≤ 4*(∑ i ∈ s,∑ j ∈ s,weight i*weight j*k (label i-label j)) := by
      simp only [mul_sum]
      apply sum_le_sum
      intro i hi
      apply sum_le_sum
      intro j hj
      calc
        _ ≤ weight i*weight j*(4*k (label i-label j)) :=
          mul_le_mul_of_nonneg_left (hbin_kernel (freq i) (freq j)) (mul_nonneg (hw i hi) (hw j hj))
        _ = _ := by ring
    _ ≤ 4*(C*(∑ a ∈ B,W a^2)) :=
      mul_le_mul_of_nonneg_left (hbin.trans_le hbinBound) (by norm_num)
    _ ≤ _ := by
      have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left henergy hC0) (by norm_num : (0 : ℝ) ≤ 4)
      refine h1.trans ?_
      have hNonneg : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, if |freq i-freq j| ≤ 1 then weight i*weight j else 0 := by
        apply sum_nonneg
        intro i hi
        apply sum_nonneg
        intro j hj
        split_ifs
        · exact mul_nonneg (hw i hi) (hw j hj)
        · rfl
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith) hNonneg

end FermatRank
