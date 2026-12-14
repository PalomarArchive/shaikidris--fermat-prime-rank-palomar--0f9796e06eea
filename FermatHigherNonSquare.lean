module
public import FermatHigherPowerGlobal
@[expose] public section
namespace FermatRank
open Finset Chebyshev ArithmeticFunction
open scoped ArithmeticFunction.vonMangoldt BigOperators

/-- Von Mangoldt weight after removing all prime and square terms. -/
noncomputable def nonsquareCompositeWeight (n : ℕ) : ℝ := by
  classical
  exact if n.Prime ∨ (∃ k : ℕ, k*k=n) then 0 else vonMangoldt n

/-- The global non-prime, non-square von Mangoldt contribution is bounded
by the exponent-at-least-three Chebyshev tail. -/
theorem nonsquare_weight_le_higher_tail (T : ℝ) (hT : 1 ≤ T) :
    (∑ n ∈ Finset.Ioc 0 ⌊T⌋₊, nonsquareCompositeWeight n) ≤
      (⌊Real.log T / Real.log 2⌋₊:ℝ)*Real.log 4*T^((1:ℝ)/3) := by
  classical
  let N := ⌊Real.log T / Real.log 2⌋₊
  let w := nonsquareCompositeWeight
  let inner : ℕ → ℝ := fun k =>
    ∑ p ∈ (Finset.Ioc 0 ⌊T^((1:ℝ)/k)⌋₊).filter Nat.Prime, w (p^k)
  have hprimepow : (∑ n ∈ Finset.Ioc 0 ⌊T⌋₊, w n) =
      ∑ n ∈ (Finset.Ioc 0 ⌊T⌋₊).filter IsPrimePow, w n := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro n hn
    by_cases hp : IsPrimePow n
    · simp [hp]
    · have hz : vonMangoldt n = 0 := vonMangoldt_eq_zero_iff.mpr hp
      simp [hp,w,nonsquareCompositeWeight,hz]
  have hreindex : (∑ n ∈ (Finset.Ioc 0 ⌊T⌋₊).filter IsPrimePow, w n) =
      ∑ k ∈ Finset.Icc 1 N, inner k := by
    simpa [N,inner] using (Chebyshev.sum_PrimePow_eq_sum_sum w (show 0 ≤ T by linarith))
  have hsubset : Finset.Icc 3 N ⊆ Finset.Icc 1 N := by
    intro k hk
    simp only [Finset.mem_Icc] at hk ⊢
    omega
  have hzero : ∀ k ∈ Finset.Icc 1 N, k ∉ Finset.Icc 3 N → inner k = 0 := by
    intro k hk hknot
    have hk' := Finset.mem_Icc.mp hk
    have hlt : k < 3 := by
      by_contra hn
      exact hknot (Finset.mem_Icc.mpr ⟨by omega,hk'.2⟩)
    have hk12 : k=1 ∨ k=2 := by omega
    rcases hk12 with rfl | rfl
    · dsimp [inner]
      apply Finset.sum_eq_zero
      intro p hp
      have hprime := (Finset.mem_filter.mp hp).2
      simp [w,nonsquareCompositeWeight,hprime]
    · dsimp [inner]
      apply Finset.sum_eq_zero
      intro p hp
      have hs : ∃ q : ℕ, q*q=p^2 := ⟨p,by ring⟩
      simp [w,nonsquareCompositeWeight,hs]
  have hcut : (∑ k ∈ Finset.Icc 1 N, inner k) =
      ∑ k ∈ Finset.Icc 3 N, inner k := (Finset.sum_subset hsubset hzero).symm
  have hinner : ∀ k ∈ Finset.Icc 3 N, inner k ≤ Chebyshev.theta (T^((1:ℝ)/k)) := by
    intro k hk
    have hk0 : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
    dsimp [inner,Chebyshev.theta]
    apply Finset.sum_le_sum
    intro p hp
    have hprime := (Finset.mem_filter.mp hp).2
    have heq : vonMangoldt (p^k) = Real.log p := by
      rw [vonMangoldt_apply_pow hk0, vonMangoldt_apply_prime hprime]
    dsimp [w,nonsquareCompositeWeight]
    split_ifs with hh
    · exact Real.log_nonneg (by exact_mod_cast hprime.one_le)
    · exact le_of_eq heq
  have htail := higher_power_theta_tail T N hT
  calc
    _ = ∑ k ∈ Finset.Icc 3 N, inner k := hprimepow.trans (hreindex.trans hcut)
    _ ≤ ∑ k ∈ Finset.Icc 3 N, Chebyshev.theta (T^((1:ℝ)/k)) := Finset.sum_le_sum hinner
    _ ≤ _ := htail

#print axioms nonsquare_weight_le_higher_tail
end FermatRank
