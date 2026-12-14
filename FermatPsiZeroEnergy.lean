module
public import FermatShortPsiFromStrips
@[expose] public section

/-! # Separating the fourth-moment estimate from the zeta zero-energy bound -/

namespace FermatRank

open Filter Finset MeasureTheory
open scoped Classical ENNReal Topology

/-- The weighted zero-additive-energy count at ordinate tolerance one,
over the actual signed ordinates in the height cutoff. Each ordered
quadruple is counted with the product of the zero multiplicities. -/
noncomputable def fermatPsiZeroEnergy (σ T : ℝ) : ℝ :=
  let z := (fermatZetaZeros T).filter (fun ρ => σ ≤ ρ.re)
  ∑ ρ₁ ∈ z, ∑ ρ₂ ∈ z, ∑ ρ₃ ∈ z, ∑ ρ₄ ∈ z,
    if |ρ₁.im+ρ₂.im-ρ₃.im-ρ₄.im| ≤ 1 then
      (riemannZeta.order ρ₁ : ℝ) * (riemannZeta.order ρ₂ : ℝ) *
        (riemannZeta.order ρ₃ : ℝ) * (riemannZeta.order ρ₄ : ℝ)
    else 0

/-- The fourth-moment convolution bound with the actual additive-energy
count as a factor. This premise does not specify a density exponent. -/
def FermatPsiFourthMomentEnergyBound (ν : ℝ) : Prop :=
  ∀ m : ℕ, 0 < m → ∃ A : ℝ, 0 < A ∧ ∀ᶠ X : ℝ in atTop,
    ∀ T ∈ fermatPsiAdmissibleHeight ν X, ∀ j : ℕ, j ≤ fermatShortPsiGridSize ν X →
      ∀ i : ℕ, i < m →
        let d := fermatShortPsiGridLength ν X j
        let σ := fermatPsiStripStart m i
        let w := fermatPsiStripWidth m
        fermatPsiNormMoment X 4 (fermatPsiZeroSum (fermatPsiStripZeros T σ w) d) ≤
          ENNReal.ofReal (A*d^4*X^(1+4*(σ+w))*fermatPsiZeroEnergy σ T)

/-- The affine envelope for the actual additive-energy count, on the
finitely many lower endpoints used in each fixed mesh. -/
def FermatPsiAffineEnergyBound (ν : ℝ) : Prop :=
  ∀ (m : ℕ) (δ : ℝ), 0 < m → 0 < δ → ∃ B : ℝ, 0 < B ∧ ∀ᶠ X : ℝ in atTop,
    ∀ T ∈ fermatPsiAdmissibleHeight ν X, ∀ i : ℕ, i < m →
      fermatPsiZeroEnergy (fermatPsiStripStart m i) T ≤
        B*T^(fermatShortPsiEnergyExponent (fermatPsiStripStart m i)+δ)

/-- Substituting the energy bound into the raw fourth-moment estimate
gives the factored height power required by the strip transfer. -/
theorem fermatPsiMiddleFourthMoment_of_energy {ν : ℝ}
    (hraw : FermatPsiFourthMomentEnergyBound ν) (henergy : FermatPsiAffineEnergyBound ν) :
    FermatPsiMiddleFourthMoment ν := by
  intro m δ hm hδ
  obtain ⟨A,hA,h⟩ := hraw m hm
  obtain ⟨B,hB,h'⟩ := henergy m δ hm hδ
  refine ⟨A*B, by positivity, ?_⟩
  filter_upwards [h,h',eventually_ge_atTop (1 : ℝ)] with X hX hX' hx T hT j hj i hi
  let d := fermatShortPsiGridLength ν X j
  let σ := fermatPsiStripStart m i
  let w := fermatPsiStripWidth m
  refine (hX T hT j hj i hi).trans (ENNReal.ofReal_le_ofReal ?_)
  change A*d^4*X^(1+4*(σ+w))*fermatPsiZeroEnergy σ T ≤
    A*B*d^4*X^(1+4*(σ+w))*T^(fermatShortPsiEnergyExponent σ+δ)
  calc
    _ ≤ A*d^4*X^(1+4*(σ+w))*(B*T^(fermatShortPsiEnergyExponent σ+δ)) :=
      mul_le_mul_of_nonneg_left (hX' T hT i hi) (by positivity)
    _ = _ := by ring

/-- Equation (3.3) with separate inputs for the fourth-moment convolution
and the affine additive-energy estimate. -/
theorem fermatRestartShortCount_of_zeta_energy {ν : ℝ} (hν : 0 < ν) (hν' : ν < 1/3)
    (hformula : FermatPsiTruncatedFormula ν) (hhigh : FermatPsiHighZeroTail ν)
    (hlo : FermatPsiLowSecondMoment ν) (hraw : FermatPsiFourthMomentEnergyBound ν)
    (henergy : FermatPsiAffineEnergyBound ν) : FermatRestartShortCount ν :=
  fermatRestartShortCount_of_zeta_strip_moments hν hν' hformula hhigh hlo
    (fermatPsiMiddleFourthMoment_of_energy hraw henergy)

end FermatRank
