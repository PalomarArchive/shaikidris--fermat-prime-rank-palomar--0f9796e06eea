module
public import FermatPsiFourthMoment
@[expose] public section

/-! # Absolute summation over the high zeta zeros -/

namespace FermatRank

open Finset Filter
open scoped Classical

/-- Weighted zero count at distance at most `η` from the line `Re ρ = 1`,
restricted to the actual high strip. -/
noncomputable def fermatPsiHighDensityCount (T η : ℝ) : ℝ :=
  ∑ ρ ∈ (fermatPsiHighZeros T).filter (fun ρ => 1-ρ.re ≤ η), (riemannZeta.order ρ : ℝ)

/-- A uniform bound on the high-strip zero counts yields exponential
decay after each unit bin in the scaled distance from the line has
been charged through its upper endpoint. -/
theorem fermatPsiHighMass_le_exp {T L A G : ℝ} (hL : 1 ≤ L) (hA : 0 ≤ A)
    (hgap : ∀ ρ ∈ fermatPsiHighZeros T, G ≤ (1-ρ.re)*L)
    (hcount : ∀ η : ℝ, 0 ≤ η → η ≤ 21/100 →
      fermatPsiHighDensityCount T η ≤ A*Real.exp ((99/100)*η*L)) :
    (∑ ρ ∈ fermatPsiHighZeros T, (riemannZeta.order ρ : ℝ)
      * Real.exp (-(1-ρ.re)*L)) ≤
      2*L*A*Real.exp (1-G/100) := by
  let s := fermatPsiHighZeros T
  let w (ρ : ℂ) := (riemannZeta.order ρ : ℝ)
  let e (ρ : ℂ) := 1-ρ.re
  let label (ρ : ℂ) := ⌊e ρ*L⌋₊
  let N := ⌊L⌋₊ + 1
  let M := A*Real.exp (1-G/100)
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hs : s ⊆ fermatZetaZeros T := filter_subset _ _
  have hw (ρ : ℂ) (hρ : ρ ∈ s) : 0 ≤ w ρ := fermatZetaZeros_order_nonneg (hs hρ)
  have he (ρ : ℂ) (hρ : ρ ∈ s) : 0 ≤ e ρ ∧ e ρ ≤ 21/100 := by
    have h₁ := (fermatZetaZeros_realPart (hs hρ)).2
    have h₂ : 79/100 ≤ ρ.re := (mem_filter.mp hρ).2
    dsimp [e]
    constructor <;> linarith
  have hmap : ∀ ρ ∈ s, label ρ ∈ range N := by
    intro ρ hρ
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono (by
      have hh := mul_le_mul_of_nonneg_right (he ρ hρ).2 hL₀.le
      linarith)))
  have hM : 0 ≤ M := mul_nonneg hA (Real.exp_nonneg _)
  have hbin (k : ℕ) :
      (∑ ρ ∈ s.filter (fun ρ => label ρ = k), w ρ*Real.exp (-(e ρ)*L)) ≤ M := by
    let u := s.filter (fun ρ => label ρ = k)
    let η := min (21/100 : ℝ) (((k:ℝ)+1)/L)
    change (∑ ρ ∈ u, w ρ*Real.exp (-(e ρ)*L)) ≤ M
    rcases u.eq_empty_or_nonempty with hu | ⟨p,hp⟩
    · simpa [hu] using hM
    have hkLo : G-1 ≤ (k:ℝ) := by
      have hh := Nat.lt_floor_add_one (e p*L)
      rw [show ⌊e p*L⌋₊ = k from (mem_filter.mp hp).2] at hh
      have hg := hgap p (mem_filter.mp hp).1
      change G ≤ e p*L at hg
      linarith only [hh,hg]
    have hk (ρ : ℂ) (hρ : ρ ∈ u) : (k:ℝ) ≤ e ρ*L ∧ e ρ ≤ η := by
      have ⟨h₁,h₂⟩ := mem_filter.mp hρ
      have h₀ := Nat.floor_le (mul_nonneg (he ρ h₁).1 hL₀.le)
      have h₃ := Nat.lt_floor_add_one (e ρ*L)
      change ⌊e ρ*L⌋₊ = k at h₂
      rw [h₂] at h₀ h₃
      exact ⟨h₀,le_min (he ρ h₁).2 ((le_div_iff₀ hL₀).2 h₃.le)⟩
    have hη : 0 ≤ η := le_min (by norm_num) (by positivity)
    have hη' := (le_div_iff₀ hL₀).mp (min_le_right (21/100 : ℝ) (((k:ℝ)+1)/L))
    have hsub : u ⊆ s.filter (fun ρ => e ρ ≤ η) := fun ρ hρ =>
      mem_filter.mpr ⟨(mem_filter.mp hρ).1,(hk ρ hρ).2⟩
    have hcount' : (∑ ρ ∈ u, w ρ) ≤ A*Real.exp ((99/100)*η*L) :=
      (sum_le_sum_of_subset_of_nonneg hsub (fun ρ hρ _ => hw ρ (mem_filter.mp hρ).1)).trans
        (hcount η hη (min_le_left _ _))
    calc
      _ ≤ ∑ ρ ∈ u, w ρ*Real.exp (-k : ℝ) := by
        exact sum_le_sum (fun ρ hρ => mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (by linarith only [(hk ρ hρ).1]))
          (hw ρ (mem_filter.mp hρ).1))
      _ ≤ (A*Real.exp ((99/100)*η*L))*Real.exp (-k : ℝ) := by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right hcount' (Real.exp_nonneg _)
      _ ≤ _ := by
        rw [mul_assoc,← Real.exp_add]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith only [hη',hkLo])) hA
  calc
    _ = ∑ k ∈ range N, ∑ ρ ∈ s.filter (fun ρ => label ρ = k), w ρ*Real.exp (-(e ρ)*L) :=
      (sum_fiberwise_of_maps_to hmap _).symm
    _ ≤ ∑ _k ∈ range N, M := sum_le_sum (fun k _ => hbin k)
    _ = (N:ℝ)*M := by simp
    _ ≤ _ := by
      have hN : (N:ℝ) ≤ 2*L := by
        simp only [N,Nat.cast_add,Nat.cast_one]
        linarith only [Nat.floor_le hL₀.le,hL]
      exact (mul_le_mul_of_nonneg_right hN hM).trans_eq (by dsimp [M]; ring)

/-- The relative explicit-formula coefficient and the high-strip gap
turn the weighted exponential mass into a pointwise bound on `[X,3X]`. -/
theorem norm_fermatPsiHighZeroSum_le_weightedMass {T d X x : ℝ}
    (hX : 1 ≤ X) (hd : 0 ≤ d) (hx : x ∈ Set.Icc X (3*X)) :
    ‖fermatPsiZeroSum (fermatPsiHighZeros T) d x‖ ≤
      (3*d*X) * ∑ ρ ∈ fermatPsiHighZeros T, (riemannZeta.order ρ : ℝ) *
        Real.exp (-(1-ρ.re)*Real.log X) := by
  have hX₀ : 0 < X := zero_lt_one.trans_le hX
  have hx₀ : 0 < x := hX₀.trans_le hx.1
  unfold fermatPsiZeroSum
  refine (norm_sum_le _ _).trans ?_
  rw [mul_sum]
  apply sum_le_sum
  intro ρ hρ
  have h := (mem_filter.mp hρ).1
  have hβ := fermatZetaZeros_realPart h
  have hw := fermatZetaZeros_order_nonneg h
  rw [norm_mul,norm_mul,Complex.norm_intCast,abs_of_nonneg hw,
    Complex.norm_cpow_eq_rpow_re_of_pos hx₀]
  have hpow : x^ρ.re ≤ 3*X * Real.exp (-(1-ρ.re)*Real.log X) := by
    have hexp : ρ.re = 1 + (ρ.re-1) := by ring
    conv_lhs => rw [hexp,Real.rpow_add hx₀,Real.rpow_one]
    have hdec : x^(ρ.re-1) ≤ X^(ρ.re-1) :=
      Real.rpow_le_rpow_of_nonpos hX₀ hx.1 (by linarith only [hβ.2])
    refine (mul_le_mul hx.2 hdec (Real.rpow_nonneg hx₀.le _) (by positivity)).trans_eq ?_
    rw [Real.rpow_def_of_pos hX₀]
    congr 1
    congr 1
    ring
  refine (mul_le_mul_of_nonneg_right (mul_le_mul
    (norm_fermatPsiZeroCoefficient_le hd hβ.1 hβ.2.le) hpow (Real.rpow_nonneg hx₀.le _) hd) hw).trans_eq ?_
  ring

end FermatRank
