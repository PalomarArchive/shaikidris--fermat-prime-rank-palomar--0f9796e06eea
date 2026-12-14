module
public import FermatHigherNonSquare
@[expose] public section
namespace FermatRank
open Finset ArithmeticFunction
open scoped ArithmeticFunction.vonMangoldt BigOperators

/-- Total non-prime von Mangoldt weight in an integer window. -/
noncomputable def nonprimeWindowWeight (a h : ℕ) : ℝ :=
  ∑ n ∈ (Finset.Ioc a (a+h)).filter (fun n => ¬ n.Prime), vonMangoldt n

/-- A short-window bound separates squares, whose number depends on the
window length, from the global cube-root tail of non-square prime powers. -/
theorem nonprime_window_weight_bound (a h : ℕ) (ha : 1 ≤ a) :
    nonprimeWindowWeight a h * ((2*Nat.sqrt a:ℕ):ℝ) ≤
      ((h+2*Nat.sqrt a:ℕ):ℝ)*Real.log (a+h:ℕ) +
      (⌊Real.log (a+h:ℕ)/Real.log 2⌋₊:ℝ)*Real.log 4*((a+h:ℕ):ℝ)^((1:ℝ)/3)*((2*Nat.sqrt a:ℕ):ℝ) := by
  classical
  let S := Finset.Ioc a (a+h)
  let Q : ℝ := ((2*Nat.sqrt a:ℕ):ℝ)
  let T : ℝ := (a+h:ℕ)
  have hT : 1 ≤ T := by dsimp [T]; exact_mod_cast (show 1 ≤ a+h by omega)
  have hsub : S ⊆ Finset.Ioc 0 ⌊T⌋₊ := by
    intro n hn
    have hn' := Finset.mem_Ioc.mp hn
    apply Finset.mem_Ioc.mpr
    constructor
    · omega
    · change n ≤ ⌊((a+h:ℕ):ℝ)⌋₊
      rw [Nat.floor_natCast]
      exact hn'.2
  have hw0 : ∀ n : ℕ, 0 ≤ nonsquareCompositeWeight n := by
    intro n
    dsimp [nonsquareCompositeWeight]
    split_ifs <;> simp [vonMangoldt_nonneg]
  have hglobal := nonsquare_weight_le_higher_tail T hT
  have hlocal : (∑ n ∈ S, nonsquareCompositeWeight n) ≤
      (⌊Real.log T / Real.log 2⌋₊:ℝ)*Real.log 4*T^((1:ℝ)/3) :=
    (Finset.sum_le_sum_of_subset_of_nonneg hsub (by intro n hn hnot; exact hw0 n)).trans hglobal
  have hpoint : ∀ n ∈ S, (if ¬ n.Prime then vonMangoldt n else 0) ≤
      (if ∃ k : ℕ, k*k=n then vonMangoldt n else 0) + nonsquareCompositeWeight n := by
    intro n hn
    by_cases hp : n.Prime <;> by_cases hs : ∃ k : ℕ, k*k=n <;>
      simp [nonsquareCompositeWeight,hp,hs,vonMangoldt_nonneg]
  have hsum := Finset.sum_le_sum hpoint
  have hsplit : nonprimeWindowWeight a h ≤
      (∑ n ∈ squareWindow a h, vonMangoldt n) + ∑ n ∈ S, nonsquareCompositeWeight n := by
    simpa only [nonprimeWindowWeight,squareWindow,S,Finset.sum_filter,Finset.sum_add_distrib] using hsum
  have hq : 0 ≤ Q := by dsimp [Q]; positivity
  have hmul := mul_le_mul_of_nonneg_right (hsplit.trans (add_le_add (le_refl _) hlocal)) hq
  have hsquare := square_window_mangoldt_bound a h ha
  change (∑ n ∈ squareWindow a h, vonMangoldt n) * Q ≤
      ((h+2*Nat.sqrt a:ℕ):ℝ)*Real.log T at hsquare
  change nonprimeWindowWeight a h * Q ≤
      ((h+2*Nat.sqrt a:ℕ):ℝ)*Real.log T +
      (⌊Real.log T/Real.log 2⌋₊:ℝ)*Real.log 4*T^((1:ℝ)/3)*Q
  nlinarith

#print axioms nonprime_window_weight_bound
end FermatRank
