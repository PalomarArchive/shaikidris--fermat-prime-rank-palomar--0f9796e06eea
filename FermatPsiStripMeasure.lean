module
public import FermatPsiZetaStrips
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
@[expose] public section

/-! # Threshold bounds and the exact affine fourth-moment exponent -/

namespace FermatRank

open Filter Finset MeasureTheory
open scoped Classical ENNReal Topology

/-- The short-discrepancy exponent in Lemma 3. -/
noncomputable def fermatShortPsiExponent : ℝ := 9845/14012

/-- The affine majorant for the exponent of the zero energy. -/
noncomputable def fermatShortPsiEnergyExponent (σ : ℝ) : ℝ := 2*(fermatShortPsiExponent+3-4*σ)

/-- The lower real-part power from the fourth moment and the height
power from the affine energy bound give the exact exponent. -/
theorem fermatShortPsi_affine_exponent (σ : ℝ) :
    4*σ-3+fermatShortPsiEnergyExponent σ/2 = fermatShortPsiExponent := by
  unfold fermatShortPsiEnergyExponent
  ring

/-- The refined rational fourth-moment row reaches the exponent at
the actual endpoint `165/226`. -/
theorem fermatShortPsi_exponent_at_refined_row :
    4*(165/226 : ℝ)-3 + (45-44*(165/226 : ℝ))/(15+2*(165/226 : ℝ)) =
      fermatShortPsiExponent := by norm_num [fermatShortPsiExponent]

/-- The middle-strip affine exponent lies in the nonnegative range
needed when substituting the common truncation height. -/
theorem fermatShortPsiEnergyExponent_bounds {σ : ℝ} (hσ : 1/2 ≤ σ) (hσ' : σ ≤ 79/100) :
    0 ≤ fermatShortPsiEnergyExponent σ ∧ fermatShortPsiEnergyExponent σ ≤ 4 := by
  unfold fermatShortPsiEnergyExponent fermatShortPsiExponent
  constructor <;> linarith

/-- The total norm moment on the actual real interval `[X,3X]`. -/
noncomputable def fermatPsiNormMoment (X : ℝ) (k : ℕ) (f : ℝ → ℂ) : ℝ≥0∞ :=
  ∫⁻ x in Set.Icc X (3*X), ENNReal.ofReal (‖f x‖^k)

/-- The exact threshold set for one strip norm. -/
def fermatPsiStripExceptional (X U : ℝ) (f : ℝ → ℂ) : Set ℝ :=
  {x ∈ Set.Icc X (3*X) | U < ‖f x‖}

/-- Chebyshev's inequality gives the threshold-set measure from the
raw integral moment, with its exact `U^k` denominator. -/
theorem fermatPsiStripExceptional_measure_le {X U B : ℝ} {k : ℕ} {f : ℝ → ℂ}
    (hU : 0 < U) (hf : Continuous f)
    (hM : fermatPsiNormMoment X k f ≤ ENNReal.ofReal B) :
    volume (fermatPsiStripExceptional X U f) ≤ ENNReal.ofReal (B/U^k) := by
  let I := Set.Icc X (3*X)
  let g (x : ℝ) := ENNReal.ofReal (‖f x‖^k)
  have hg : Measurable g := (hf.norm.pow k).measurable.ennreal_ofReal
  have ht : (ENNReal.ofReal (U^k)) ≠ 0 := by positivity
  have hsub : fermatPsiStripExceptional X U f ⊆ {x | ENNReal.ofReal (U^k) ≤ g x} := by
    intro x hx
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hU.le hx.2.le k)
  have hsubI : fermatPsiStripExceptional X U f ⊆ I := fun _ hx => hx.1
  have hr : (volume.restrict I) (fermatPsiStripExceptional X U f) =
      volume (fermatPsiStripExceptional X U f) := by
    rw [Measure.restrict_apply' measurableSet_Icc, Set.inter_eq_left.mpr hsubI]
  rw [← hr]
  refine (measure_mono hsub).trans ((meas_ge_le_lintegral_div hg.aemeasurable ht ENNReal.ofReal_ne_top).trans ?_)
  change fermatPsiNormMoment X k f / ENNReal.ofReal (U^k) ≤ _
  rw [ENNReal.ofReal_div_of_pos (show 0 < U^k by positivity)]
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact mul_le_mul_left hM _

/-- The second moment at height `T ≤ X^(1/2+δ)` incurs at most
`4δ` in addition to the exponent `1/2`. Here `j=dX/U`
is the actual grid index. -/
theorem fermatShortPsi_second_threshold_power {X T U d δ A : ℝ}
    (hX : 1 ≤ X) (hT : 0 ≤ T) (hU : 0 < U) (hd : 0 ≤ d)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/2) (hA : 0 ≤ A)
    (hheight : T ≤ X^(1/2+δ)) (hindex : d*X/U ≤ X^δ) :
    (A*d^2*X^2*T^(1+δ))/U^2 ≤ A*X^(fermatShortPsiExponent+13*δ) := by
  have hx : 0 < X := by linarith
  have hindex0 : 0 ≤ d*X/U := by positivity
  have hTexp : 0 ≤ 1+δ := by linarith
  calc
    _ = A*(d*X/U)^2*T^(1+δ) := by ring
    _ ≤ A*(X^δ)^2*(X^(1/2+δ))^(1+δ) := mul_le_mul
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hindex0 hindex 2) hA)
      (Real.rpow_le_rpow hT hheight hTexp) (by positivity) (by positivity)
    _ = A*X^(2*δ+(1/2+δ)*(1+δ)) := by
      rw [← Real.rpow_mul_natCast hx.le, ← Real.rpow_mul hx.le, mul_assoc, ← Real.rpow_add hx]
      congr 2
      push_cast
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX (by
      unfold fermatShortPsiExponent
      nlinarith only [hδ, mul_nonneg hδ (sub_nonneg.mpr hδ')])) hA

/-- The fourth moment gives `θ₀+13δ` for mesh width at most `δ`.
The four factors contributed by the threshold are handled through the
actual grid index, independently of the zero-density estimate. -/
theorem fermatShortPsi_fourth_threshold_power {X T U d δ A σ w : ℝ}
    (hX : 1 ≤ X) (hT : 0 ≤ T) (hU : 0 < U) (hd : 0 ≤ d)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/2) (hA : 0 ≤ A)
    (hσ : 1/2 ≤ σ) (hσ' : σ ≤ 79/100) (hw : w ≤ δ)
    (hheight : T ≤ X^(1/2+δ)) (hindex : d*X/U ≤ X^δ) :
    (A*d^4*X^(1+4*(σ+w))*T^(fermatShortPsiEnergyExponent σ+δ))/U^4 ≤
      A*X^(fermatShortPsiExponent+13*δ) := by
  have hx : 0 < X := by linarith
  let F := fermatShortPsiEnergyExponent σ
  obtain ⟨hF,hF'⟩ := fermatShortPsiEnergyExponent_bounds hσ hσ'
  have hindex0 : 0 ≤ d*X/U := by positivity
  have hTexp : 0 ≤ F+δ := add_nonneg hF hδ
  have hXp : X^(1+4*(σ+w)) = X^4*X^(4*(σ+w)-3) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hx]
    congr 1
    push_cast
    ring
  calc
    _ = (A*(d*X/U)^4*X^(4*(σ+w)-3))*T^(F+δ) := by rw [hXp]; ring
    _ ≤ (A*(X^δ)^4*X^(4*(σ+w)-3))*(X^(1/2+δ))^(F+δ) := mul_le_mul
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hindex0 hindex 4) hA)
        (by positivity)) (Real.rpow_le_rpow hT hheight hTexp) (by positivity) (by positivity)
    _ = A*X^(4*δ+(4*(σ+w)-3)+(1/2+δ)*(F+δ)) := by
      rw [← Real.rpow_mul_natCast hx.le, ← Real.rpow_mul hx.le, mul_assoc, mul_assoc,
        ← Real.rpow_add hx, ← Real.rpow_add hx]
      congr 2
      push_cast
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX (by
      have hFexact : 4*σ-3+F/2 = fermatShortPsiExponent := fermatShortPsi_affine_exponent σ
      nlinarith only [hFexact,hw,mul_le_mul_of_nonneg_left (show F ≤ 4 from hF') hδ,
        mul_le_mul_of_nonneg_left hδ' hδ])) hA

end FermatRank
