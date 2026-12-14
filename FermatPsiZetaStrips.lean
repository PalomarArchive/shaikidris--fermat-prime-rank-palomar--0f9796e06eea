module
public import FermatShortPsiGrid
public import PrimeNumberTheoremAnd.IEANTN.ZetaDefinitions
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
@[expose] public section

/-! # The actual truncated zeta sums for the proof of (3.3) -/

namespace FermatRank

open Finset Filter
open scoped Classical

/-- The nontrivial zeros through height `T` form a finite set. Their
orders are used separately in every sum. -/
theorem fermatZetaRect_finite (T : ℝ) :
    (riemannZeta.zeroes_rect (Set.Ioo 0 1) (Set.Icc (-T) T)).Finite := by
  rw [riemannZeta.zeroes_rect_eq]
  have hK : IsCompact (Complex.re ⁻¹' Set.Icc (0 : ℝ) 1 ∩ Complex.im ⁻¹' Set.Icc (-T) T) := by
    exact Complex.equivRealProdCLM.toHomeomorph.isClosedEmbedding.isCompact_preimage
      (isCompact_Icc.prod isCompact_Icc)
  refine (riemannZeta.zeroes_on_Compact_finite' hK).subset ?_
  intro ρ hρ
  exact ⟨⟨Set.Ioo_subset_Icc_self hρ.1.1, hρ.1.2⟩, hρ.2⟩

/-- The actual nontrivial zeta zeros with `|Im ρ| ≤ T`. -/
noncomputable def fermatZetaZeros (T : ℝ) : Finset ℂ :=
  (fermatZetaRect_finite T).toFinset

/-- Multiplicity of the actual zeta zero in the explicit formula. -/
noncomputable def fermatZetaPrimitive (T x : ℝ) : ℂ :=
  ∑ ρ ∈ fermatZetaZeros T, (((x : ℂ)^ρ)/ρ) * (riemannZeta.order ρ : ℂ)

/-- The difference coefficient in the relative explicit formula. -/
noncomputable def fermatPsiZeroCoefficient (d : ℝ) (ρ : ℂ) : ℂ :=
  ((((1+d : ℝ) : ℂ)^ρ)-1)/ρ

/-- A relative-window zero sum over a specified finite set of zeros. -/
noncomputable def fermatPsiZeroSum (zeros : Finset ℂ) (d x : ℝ) : ℂ :=
  ∑ ρ ∈ zeros, fermatPsiZeroCoefficient d ρ * (x : ℂ)^ρ * (riemannZeta.order ρ : ℂ)

/-- The left part of the critical strip, handled by the second moment. -/
noncomputable def fermatPsiLowZeros (T : ℝ) : Finset ℂ :=
  (fermatZetaZeros T).filter fun ρ => ρ.re < 1/2

/-- The high-real-part region, handled by pointwise estimates. -/
noncomputable def fermatPsiHighZeros (T : ℝ) : Finset ℂ :=
  (fermatZetaZeros T).filter fun ρ => 79/100 ≤ ρ.re

/-- A half-open real-part strip of width `w` at the same height cutoff. -/
noncomputable def fermatPsiStripZeros (T σ w : ℝ) : Finset ℂ :=
  (fermatZetaZeros T).filter fun ρ => σ ≤ ρ.re ∧ ρ.re < σ+w

/-- Width of one of the `m` equally spaced middle strips. -/
noncomputable def fermatPsiStripWidth (m : ℕ) : ℝ := (79/100-1/2)/(m:ℝ)

/-- Lower real-part endpoint of the indexed middle strip. -/
noncomputable def fermatPsiStripStart (m i : ℕ) : ℝ := 1/2+(i:ℝ)*fermatPsiStripWidth m

/-- The manuscript truncation scale `√X S⁴ (log X)⁴`. -/
noncomputable def fermatPsiTruncationHeight (ν X : ℝ) : ℝ :=
  Real.sqrt X * (fermatPredictionCap ν X)^4 * (Real.log X)^4

/-- Continuity follows from the finite actual zero set and positivity of
each real part. No moment estimate is needed for measurability. -/
theorem continuous_fermatPsiZeroSum {T : ℝ} {zeros : Finset ℂ} (hsub : zeros ⊆ fermatZetaZeros T)
    (d : ℝ) : Continuous (fermatPsiZeroSum zeros d) := by
  unfold fermatPsiZeroSum
  apply continuous_finsetSum
  intro ρ hρ
  have hp : ρ ∈ riemannZeta.zeroes_rect (Set.Ioo 0 1) (Set.Icc (-T) T) := by
    simpa only [fermatZetaZeros, Set.Finite.mem_toFinset] using hsub hρ
  have hρr : 0 < ρ.re := hp.1.1
  exact (continuous_const.mul (Complex.continuous_ofReal_cpow_const hρr)).mul continuous_const

/-- The relative-window sum is the difference of the two truncated
primitives, with the same zeros and height on both endpoints. -/
theorem fermatZetaPrimitive_sub_eq_zeroSum {T d x : ℝ} (hd : 0 ≤ d) (hx : 0 ≤ x) :
    fermatZetaPrimitive T ((1+d)*x) - fermatZetaPrimitive T x =
      fermatPsiZeroSum (fermatZetaZeros T) d x := by
  unfold fermatZetaPrimitive fermatPsiZeroSum
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro ρ _
  rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (by positivity : 0 ≤ 1+d) hx]
  unfold fermatPsiZeroCoefficient
  ring

/-- Subtracting two instances of the truncated explicit formula gives
the relative Chebyshev discrepancy with twice the endpoint error. -/
theorem abs_relativePsiError_le_zeroSum {T d x R : ℝ} (hd : 0 ≤ d) (hx : 0 ≤ x)
    (h₁ : |Chebyshev.psi x-x+(fermatZetaPrimitive T x).re| ≤ R)
    (h₂ : |Chebyshev.psi ((1+d)*x)-(1+d)*x+(fermatZetaPrimitive T ((1+d)*x)).re| ≤ R) :
    fermatRelativePsiError d x ≤ ‖fermatPsiZeroSum (fermatZetaZeros T) d x‖ + 2*R := by
  let z := fermatPsiZeroSum (fermatZetaZeros T) d x
  have hz := congrArg Complex.re (fermatZetaPrimitive_sub_eq_zeroSum (T := T) hd hx)
  change (fermatZetaPrimitive T ((1+d)*x) - fermatZetaPrimitive T x).re = z.re at hz
  rw [Complex.sub_re] at hz
  have hre : |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm z
  unfold fermatRelativePsiError
  have heq : Chebyshev.psi ((1+d)*x)-Chebyshev.psi x-d*x =
      (Chebyshev.psi ((1+d)*x)-(1+d)*x+(fermatZetaPrimitive T ((1+d)*x)).re -
        (Chebyshev.psi x-x+(fermatZetaPrimitive T x).re)) - z.re := by
    rw [← hz]
    ring
  rw [heq]
  exact (abs_sub _ _).trans (by
    have hj := (abs_sub _ _).trans (add_le_add h₂ h₁)
    linarith only [hj,hre])

/-- The finite middle endpoints stay in the analytic fourth-moment
range and have the prescribed maximum width. -/
theorem fermatPsiStripStart_bounds {m i : ℕ} (hm : 0 < m) (hi : i < m) :
    1/2 ≤ fermatPsiStripStart m i ∧ 0 < fermatPsiStripWidth m ∧
      fermatPsiStripStart m i + fermatPsiStripWidth m ≤ 79/100 := by
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hw : 0 < fermatPsiStripWidth m := by unfold fermatPsiStripWidth; positivity
  have hn : (i : ℝ)+1 ≤ m := by exact_mod_cast Nat.succ_le_of_lt hi
  refine ⟨by unfold fermatPsiStripStart; linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) i) hw.le], hw, ?_⟩
  have hmul := mul_le_mul_of_nonneg_right hn hw.le
  have he : (m : ℝ)*fermatPsiStripWidth m = 79/100-1/2 := by unfold fermatPsiStripWidth; field_simp
  rw [he,add_mul,one_mul] at hmul
  unfold fermatPsiStripStart
  linarith only [hmul]

/-- The truncated sum is exactly the low, middle, and high contributions
with no duplication at the strip endpoints. -/
theorem fermatPsiZeroSum_eq_strips {m : ℕ} (hm : 0 < m) (T d x : ℝ) :
    fermatPsiZeroSum (fermatZetaZeros T) d x =
      fermatPsiZeroSum (fermatPsiLowZeros T) d x +
      (∑ i ∈ range m, fermatPsiZeroSum (fermatPsiStripZeros T
        (fermatPsiStripStart m i) (fermatPsiStripWidth m)) d x) +
      fermatPsiZeroSum (fermatPsiHighZeros T) d x := by
  let P := fermatZetaZeros T
  let w := fermatPsiStripWidth m
  let M := P.filter fun ρ => 1/2 ≤ ρ.re ∧ ρ.re < 79/100
  let g (ρ : ℂ) := ⌊(ρ.re-1/2)/w⌋₊
  let f (ρ : ℂ) := fermatPsiZeroCoefficient d ρ * (x : ℂ)^ρ * (riemannZeta.order ρ : ℂ)
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hw : 0 < w := by dsimp [w,fermatPsiStripWidth]; positivity
  have hmul : (m : ℝ)*w = 79/100-1/2 := by dsimp [w,fermatPsiStripWidth]; field_simp
  have hmaps : ∀ ρ ∈ M, g ρ ∈ range m := by
    intro ρ hρ
    have hr := (mem_filter.mp hρ).2
    apply mem_range.mpr
    exact (Nat.floor_lt (div_nonneg (sub_nonneg.mpr hr.1) hw.le)).2
      ((div_lt_iff₀ hw).2 (by rw [hmul]; linarith only [hr.2]))
  have hmid : (∑ ρ ∈ M, f ρ) = ∑ i ∈ range m,
      fermatPsiZeroSum (fermatPsiStripZeros T (fermatPsiStripStart m i) w) d x := by
    rw [← sum_fiberwise_of_maps_to hmaps f]
    apply sum_congr rfl
    intro i hi
    have hiM := mem_range.mp hi
    have hb := fermatPsiStripStart_bounds hm hiM
    have hset : M.filter (fun ρ => g ρ=i) = fermatPsiStripZeros T (fermatPsiStripStart m i) w := by
      apply Finset.ext
      intro ρ
      change (ρ ∈ M.filter (fun ρ => g ρ=i)) ↔
        ρ ∈ P.filter (fun ρ => fermatPsiStripStart m i ≤ ρ.re ∧ ρ.re < fermatPsiStripStart m i+w)
      rw [mem_filter,mem_filter,mem_filter]
      constructor
      · rintro ⟨⟨hP,hR⟩,hg⟩
        have hh := (Nat.floor_eq_iff (div_nonneg (sub_nonneg.mpr hR.1) hw.le)).1 hg
        obtain ⟨hl,hr⟩ := hh
        refine ⟨hP,?_⟩
        unfold fermatPsiStripStart
        change 1/2+(i:ℝ)*w ≤ ρ.re ∧ ρ.re < 1/2+(i:ℝ)*w+w
        constructor
        · linarith only [(le_div_iff₀ hw).1 hl]
        · have := (div_lt_iff₀ hw).1 hr
          rw [add_mul,one_mul] at this
          linarith
      · rintro ⟨hP,hR⟩
        have hmid' : 1/2 ≤ ρ.re ∧ ρ.re < 79/100 := ⟨hb.1.trans hR.1,hR.2.trans_le hb.2.2⟩
        refine ⟨⟨hP,hmid'⟩,(Nat.floor_eq_iff (div_nonneg (sub_nonneg.mpr hmid'.1) hw.le)).2 ?_⟩
        unfold fermatPsiStripStart at hR
        change 1/2+(i:ℝ)*w ≤ ρ.re ∧ ρ.re < 1/2+(i:ℝ)*w+w at hR
        constructor
        · exact (le_div_iff₀ hw).2 (by linarith only [hR.1])
        · exact (div_lt_iff₀ hw).2 (by rw [add_mul,one_mul]; linarith only [hR.2])
    rw [hset]
    rfl
  rw [← hmid]
  change (∑ ρ ∈ P, f ρ) = (∑ ρ ∈ P.filter (fun ρ => ρ.re < 1/2), f ρ) +
    (∑ ρ ∈ P.filter (fun ρ => 1/2 ≤ ρ.re ∧ ρ.re < 79/100), f ρ) +
    (∑ ρ ∈ P.filter (fun ρ => 79/100 ≤ ρ.re), f ρ)
  rw [sum_filter,sum_filter,sum_filter,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro ρ _
  by_cases h₁ : ρ.re < 1/2
  · have h₂ : ¬(1/2 ≤ ρ.re ∧ ρ.re < 79/100) := fun h => h₁.not_ge h.1
    have h₃ : ¬79/100 ≤ ρ.re := by linarith
    simp only [ite_eq_left h₁, ite_eq_right h₂, ite_eq_right h₃, add_zero]
  · by_cases h₃ : 79/100 ≤ ρ.re
    · have h₂ : ¬(1/2 ≤ ρ.re ∧ ρ.re < 79/100) := fun h => h.2.not_ge h₃
      simp only [ite_eq_right h₁, ite_eq_right h₂, ite_eq_left h₃, zero_add]
    · have h₂ : 1/2 ≤ ρ.re ∧ ρ.re < 79/100 := ⟨le_of_not_gt h₁,lt_of_not_ge h₃⟩
      simp only [ite_eq_right h₁, ite_eq_left h₂, ite_eq_right h₃, zero_add, add_zero]

end FermatRank
