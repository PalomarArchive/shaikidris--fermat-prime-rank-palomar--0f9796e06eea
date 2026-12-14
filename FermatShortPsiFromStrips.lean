module
public import FermatPsiStripScales
public import FermatPsiStripMeasure
public import FermatShortPsiUnweight
@[expose] public section

/-!
# Explicit formula and strip moments sufficient for (3.3)

The analytic hypotheses concern the common-height explicit formula,
the upper part of the zero sum, and the raw moments of the actual left
and middle strip sums. The threshold measure is derived from them.
-/

namespace FermatRank

open Filter Finset MeasureTheory
open scoped Classical ENNReal Topology

/-- The truncated formula at a common height for every endpoint in
`[X,6X]`, with error at most `A X (log X)² / T`. -/
def FermatPsiTruncatedFormula (ν : ℝ) : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∀ᶠ X : ℝ in atTop, ∃ T ∈ fermatPsiAdmissibleHeight ν X,
    ∀ x ∈ Set.Icc X (6*X), |Chebyshev.psi x-x+(fermatZetaPrimitive T x).re| ≤
      A*X*(Real.log X)^2/T

/-- The pointwise high-zero estimate. Its stretched-logarithmic saving
can use any exponent between `ν` and `1/3`. -/
def FermatPsiHighZeroTail (ν : ℝ) : Prop :=
  ∃ β c A : ℝ, ν < β ∧ β < 1/3 ∧ 0 < c ∧ 0 < A ∧
    ∀ᶠ X : ℝ in atTop, ∀ T ∈ fermatPsiAdmissibleHeight ν X,
      ∀ j : ℕ, j ≤ fermatShortPsiGridSize ν X →
        ∀ x ∈ Set.Icc X (3*X),
          let d := fermatShortPsiGridLength ν X j
          ‖fermatPsiZeroSum (fermatPsiHighZeros T) d x‖ ≤
            A*(d*X)*Real.exp (-c*(Real.log X)^β)

/-- The unnormalized second-moment estimate for the left part of the
zero sum. The power `T^δ` allows the logarithms and the total zero count
in the usual second-moment estimate. -/
def FermatPsiLowSecondMoment (ν : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ A : ℝ, 0 < A ∧ ∀ᶠ X : ℝ in atTop,
    ∀ T ∈ fermatPsiAdmissibleHeight ν X, ∀ j : ℕ, j ≤ fermatShortPsiGridSize ν X →
      let d := fermatShortPsiGridLength ν X j
      fermatPsiNormMoment X 2 (fermatPsiZeroSum (fermatPsiLowZeros T) d) ≤
        ENNReal.ofReal (A*d^2*X^2*T^(1+δ))

/-- The unnormalized fourth-moment estimate with the affine zero-energy
power at the lower endpoint of each fixed middle strip. The constants
can depend on the finite mesh and the height-power tolerance. -/
def FermatPsiMiddleFourthMoment (ν : ℝ) : Prop :=
  ∀ (m : ℕ) (δ : ℝ), 0 < m → 0 < δ → ∃ A : ℝ, 0 < A ∧ ∀ᶠ X : ℝ in atTop,
    ∀ T ∈ fermatPsiAdmissibleHeight ν X, ∀ j : ℕ, j ≤ fermatShortPsiGridSize ν X →
      ∀ i : ℕ, i < m →
        let d := fermatShortPsiGridLength ν X j
        let σ := fermatPsiStripStart m i
        let w := fermatPsiStripWidth m
        fermatPsiNormMoment X 4 (fermatPsiZeroSum (fermatPsiStripZeros T σ w) d) ≤
          ENNReal.ofReal (A*d^4*X^(1+4*(σ+w))*T^(fermatShortPsiEnergyExponent σ+δ))

private theorem fermatPsiHighZeroTail_on_budget {ν : ℝ} (hν : 0 < ν)
    (hhigh : FermatPsiHighZeroTail ν) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ X : ℝ in atTop, ∀ T ∈ fermatPsiAdmissibleHeight ν X,
      ∀ j : ℕ, j ≤ fermatShortPsiGridSize ν X →
        ∀ x ∈ Set.Icc X (3*X),
          ‖fermatPsiZeroSum (fermatPsiHighZeros T) (fermatShortPsiGridLength ν X j) x‖ ≤
            A*fermatShortPsiScale ν X := by
  obtain ⟨β,c,A,hβ,_,hc,hA,h⟩ := hhigh
  refine ⟨11*A, by positivity, ?_⟩
  filter_upwards [h,eventually_fermatPsiHighGrid_absorb hν hβ hc, eventually_ge_atTop (2 : ℝ)] with
    X hX hgrid hX2 T hT j hj x hx
  let U := fermatShortPsiScale ν X
  let e := Real.exp (-c*(Real.log X)^β)
  have hx0 : 0 < X := by linarith
  have hU : 0 ≤ U := by dsimp [U,fermatShortPsiScale]; positivity
  have hval : fermatShortPsiGridLength ν X j * X = (j : ℝ)*U := by
    unfold fermatShortPsiGridLength
    exact div_mul_cancel₀ _ hx0.ne'
  have he : (j : ℝ)*e ≤ 11 :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) (Real.exp_nonneg _)).trans hgrid
  refine (hX T hT j hj x hx).trans ?_
  rw [hval]
  calc
    _ = (A*U)*((j : ℝ)*e) := by dsimp [U,e]; ring
    _ ≤ (A*U)*11 := mul_le_mul_of_nonneg_left he (by positivity)
    _ = _ := by ring

private theorem norm_fermatPsiZeroSum_le_of_strip_bounds {m : ℕ} (hm : 0 < m)
    {T d x U A : ℝ} (hlo : ‖fermatPsiZeroSum (fermatPsiLowZeros T) d x‖ ≤ U)
    (hmids : ∀ i ∈ range m, ‖fermatPsiZeroSum
      (fermatPsiStripZeros T (fermatPsiStripStart m i) (fermatPsiStripWidth m)) d x‖ ≤ U)
    (hhi : ‖fermatPsiZeroSum (fermatPsiHighZeros T) d x‖ ≤ A*U) :
    ‖fermatPsiZeroSum (fermatZetaZeros T) d x‖ ≤ (1+m+A)*U := by
  let mids (i : ℕ) := fermatPsiZeroSum
    (fermatPsiStripZeros T (fermatPsiStripStart m i) (fermatPsiStripWidth m)) d x
  have hsum : ‖∑ i ∈ range m, mids i‖ ≤ (m : ℝ)*U := calc
    _ ≤ ∑ i ∈ range m, ‖mids i‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ range m, U := sum_le_sum hmids
    _ = _ := by simp only [sum_const,nsmul_eq_mul,card_range]
  rw [fermatPsiZeroSum_eq_strips hm]
  refine (norm_add_le _ _).trans ?_
  exact (add_le_add ((norm_add_le _ _).trans (add_le_add hlo hsum)) hhi).trans_eq (by ring)

/-- The actual explicit formula, high-zero bound, and strip moments give
the continuous Chebyshev measure at every relative grid length in (3.3).
The choice of mesh and all losses in the exponent are proved here. -/
theorem fermatShortPsiGridMeasure_of_zeta_strip_moments {ν : ℝ} (hν : 0 < ν) (hν' : ν < 1/3)
    (hformula : FermatPsiTruncatedFormula ν) (hhigh : FermatPsiHighZeroTail ν)
    (hlo : FermatPsiLowSecondMoment ν) (hmid : FermatPsiMiddleFourthMoment ν) :
    FermatShortPsiGridMeasure ν := by
  intro ε hε
  let δ := min (ε/20) (1/100)
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδsmall : δ ≤ 1/2 := (min_le_right _ _).trans (by norm_num)
  have hδε : 13*δ ≤ ε := by
    have hd : δ ≤ ε/20 := min_le_left _ _
    linarith
  have hν1 : ν < 1 := by linarith
  let m := ⌈1/δ⌉₊
  have hm : 0 < m := Nat.ceil_pos.mpr (by positivity)
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hw : fermatPsiStripWidth m ≤ δ := by
    unfold fermatPsiStripWidth
    apply (div_le_iff₀ hmR).2
    have h := (div_le_iff₀ hδ).1 (Nat.le_ceil (1/δ))
    change (1 : ℝ) ≤ (m : ℝ)*δ at h
    linarith only [h]
  obtain ⟨Af,hAf,hf⟩ := hformula
  obtain ⟨Ah,hAh,hh⟩ := fermatPsiHighZeroTail_on_budget hν hhigh
  obtain ⟨A₂,hA₂,h₂⟩ := hlo δ hδ
  obtain ⟨A₄,hA₄,h₄⟩ := hmid m δ hm hδ
  let C := A₂ + m*A₄ + (1+m+Ah) + 2*Af + 1
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  filter_upwards [hf, hh, h₂, h₄, eventually_fermatPsiStripScales hν1 hδ hδsmall,
    eventually_ge_atTop (2 : ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ))] with
    X hfX hhX h₂X h₄X hs hX hL j hj
  obtain ⟨T,hT,hformulaX⟩ := hfX
  obtain ⟨hT0,hheight,hscales⟩ := hs T hT
  obtain ⟨hd,hd1,hidx⟩ := hscales j hj
  let U := fermatShortPsiScale ν X
  let d := fermatShortPsiGridLength ν X j
  let M := X^(fermatShortPsiExponent+13*δ)
  let low := fermatPsiZeroSum (fermatPsiLowZeros T) d
  let middle (i : ℕ) := fermatPsiZeroSum
    (fermatPsiStripZeros T (fermatPsiStripStart m i) (fermatPsiStripWidth m)) d
  let lowBad := fermatPsiStripExceptional X U low
  let midBad (i : ℕ) := fermatPsiStripExceptional X U (middle i)
  have hx : 0 < X := by linarith
  have hx1 : 1 ≤ X := by linarith
  have hU : 0 < U := by dsimp [U,fermatShortPsiScale,fermatPredictionCap]; positivity
  have hlowMeas : volume lowBad ≤ ENNReal.ofReal (A₂ * M) := by
    have h := fermatPsiStripExceptional_measure_le hU
      (continuous_fermatPsiZeroSum (filter_subset _ _) d) (h₂X T hT j hj)
    exact h.trans (ENNReal.ofReal_le_ofReal (fermatShortPsi_second_threshold_power hx1 hT0 hU
      hd hδ.le hδsmall hA₂.le hheight hidx))
  have hmidMeas (i : ℕ) (hi : i ∈ range m) : volume (midBad i) ≤ ENNReal.ofReal (A₄*M) := by
    have hi' := mem_range.mp hi
    obtain ⟨hσ,hw0,hσw⟩ := fermatPsiStripStart_bounds hm hi'
    have hσ' : fermatPsiStripStart m i ≤ 79/100 := by linarith only [hw0,hσw]
    have h := fermatPsiStripExceptional_measure_le hU
      (continuous_fermatPsiZeroSum (filter_subset _ _) d) (h₄X T hT j hj i hi')
    exact h.trans (ENNReal.ofReal_le_ofReal (fermatShortPsi_fourth_threshold_power hx1 hT0 hU
      hd hδ.le hδsmall hA₄.le hσ hσ' hw hheight hidx))
  have hsub : fermatRelativePsiBadReals X d (C*U) ⊆ lowBad ∪ ⋃ i ∈ range m, midBad i := by
    intro x hxB
    obtain ⟨hxI,herr⟩ := hxB
    have hx0 : 0 ≤ x := hx.le.trans hxI.1
    by_contra hbad
    have hlow' : ‖low x‖ ≤ U := le_of_not_gt (fun h => hbad (Or.inl ⟨hxI,h⟩))
    have hmid' (i : ℕ) (hi : i ∈ range m) : ‖middle i x‖ ≤ U :=
      le_of_not_gt (fun h => hbad (Or.inr (Set.mem_iUnion₂.mpr ⟨i,hi,⟨hxI,h⟩⟩)))
    have hhi := hhX T hT j hj x hxI
    have htotal := norm_fermatPsiZeroSum_le_of_strip_bounds hm hlow' hmid' hhi
    have hxI' : (1+d)*x ∈ Set.Icc X (6*X) := by
      constructor
      · exact hxI.1.trans (by nlinarith only [mul_nonneg hd hx0])
      · have hp := mul_le_mul (show 1+d ≤ 2 by linarith only [hd1]) hxI.2 hx0
          (show 0 ≤ (2 : ℝ) by norm_num)
        linarith
    have hxI6 : x ∈ Set.Icc X (6*X) := ⟨hxI.1,hxI.2.trans (by linarith)⟩
    have hformula₁ := hformulaX x hxI6
    have hformula₂ := hformulaX ((1+d)*x) hxI'
    have hbudget := mul_le_mul_of_nonneg_left (fermatPsi_endpoint_budget hx1 hL hT) hAf.le
    have hbudget' : Af*X*(Real.log X)^2/T ≤ Af*U := by
      rw [show Af*X*(Real.log X)^2/T = Af*(X*(Real.log X)^2/T) by ring]
      exact hbudget
    have hformula₁' := hformula₁.trans hbudget'
    have hformula₂' := hformula₂.trans hbudget'
    have herror := abs_relativePsiError_le_zeroSum hd hx0 hformula₁' hformula₂'
    have hlast : (1+m+Ah)*U+2*(Af*U) ≤ C*U := by
      rw [← mul_assoc (2 : ℝ) Af U, ← add_mul]
      apply mul_le_mul_of_nonneg_right _ hU.le
      dsimp [C]
      nlinarith only [hA₂,hA₄,mul_nonneg (Nat.cast_nonneg (α := ℝ) m) hA₄.le]
    exact (not_lt_of_ge ((herror.trans (add_le_add htotal le_rfl)).trans hlast)) herr
  have hmidSum : volume (⋃ i ∈ range m, midBad i) ≤ ENNReal.ofReal (m*A₄*M) := by
    calc
      _ ≤ ∑ i ∈ range m, volume (midBad i) := measure_biUnion_finset_le _ _
      _ ≤ ∑ _i ∈ range m, ENNReal.ofReal (A₄*M) := sum_le_sum hmidMeas
      _ = _ := by
        rw [sum_const, card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        congr 1
        ring
  have hsum : ENNReal.ofReal (A₂*M)+ENNReal.ofReal (m*A₄*M) ≤
      ENNReal.ofReal (C*X^(9845/14012+ε)) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [← add_mul]
    change (A₂+(m : ℝ)*A₄)*X^(fermatShortPsiExponent+13*δ) ≤ C*X^(9845/14012+ε)
    apply mul_le_mul _ _ (by positivity) (by positivity)
    · dsimp [C]
      linarith only [hAf,hAh,Nat.cast_nonneg (α := ℝ) m]
    · unfold fermatShortPsiExponent
      exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans
    ((add_le_add hlowMeas hmidSum).trans hsum))

/-- The strip-level analytic hypotheses supply (3.3), with its literal
relative grid and full uniform range of lengths. -/
theorem fermatRestartShortCount_of_zeta_strip_moments {ν : ℝ} (hν : 0 < ν) (hν' : ν < 1/3)
    (hformula : FermatPsiTruncatedFormula ν) (hhigh : FermatPsiHighZeroTail ν)
    (hlo : FermatPsiLowSecondMoment ν) (hmid : FermatPsiMiddleFourthMoment ν) :
    FermatRestartShortCount ν :=
  fermatRestartShortCount_of_shortPsiGridMeasure (by linarith)
    (fermatShortPsiGridMeasure_of_zeta_strip_moments hν hν' hformula hhigh hlo hmid)

end FermatRank
