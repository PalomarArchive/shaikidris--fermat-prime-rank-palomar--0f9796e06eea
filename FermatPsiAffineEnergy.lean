module
public import FermatPsiAffineRows
public import FermatPsiElementaryEnergy
public import FermatPsiZeroDensityAssembly

@[expose] public section

/-! # Passing the tabulated energy bounds to the actual fixed mesh -/

namespace FermatRank

open Filter Finset
open scoped Classical Topology

/-- Source-level fixed-line estimates for unit-tolerance additive energy.
The source is only needed above the unconditional cubic-energy cutoff.
The exponent loss is arbitrary, and the constant may depend on the
selected row, line, and loss. -/
def FermatPsiTabulatedEnergyBounds : Prop :=
  ∀ (i : Fin 11) (σ : ℝ),
    σ ∈ Set.Icc (fermatPsiEnergyRow i).lower (fermatPsiEnergyRow i).upper →
    (fermatShortPsiExponent+3/2)/4 < σ →
    ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop,
      fermatPsiZeroEnergy σ T ≤ C*T^((fermatPsiEnergyRow i).exponent σ+δ)

/-- The eleven source rows give the affine energy envelope at every
fixed line. The positive power tolerance is preserved. -/
theorem eventually_fermatPsiZeroEnergy_le_affine_of_table
    (h : FermatPsiTabulatedEnergyBounds) {σ δ : ℝ} (hlo : 1/2 ≤ σ)
    (hhi : σ ≤ 79/100) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop,
      fermatPsiZeroEnergy σ T ≤ C*T^(fermatShortPsiEnergyExponent σ+δ) := by
  by_cases hlow : σ ≤ (fermatShortPsiExponent+3/2)/4
  · obtain ⟨C,hC,hC'⟩ := eventually_fermatPsiZeroEnergy_le_affine_low hδ
    exact ⟨C,hC,hC'.mono fun _ hT => hT σ hlow⟩
  obtain ⟨i,hi⟩ := exists_fermatPsiEnergyRow_mem hlo hhi
  obtain ⟨C,hC,hbound⟩ := h i σ hi (lt_of_not_ge hlow) δ hδ
  refine ⟨C,hC,?_⟩
  filter_upwards [hbound,eventually_ge_atTop (1 : ℝ)] with T hT hT₁
  exact hT.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hT₁
    (add_le_add_left (fermatPsiEnergyRow_le_affine i hi) δ)) hC.le)

theorem eventually_fermatPsiAdmissibleHeight_ge (ν R : ℝ) :
    ∀ᶠ X : ℝ in atTop, ∀ T ∈ fermatPsiAdmissibleHeight ν X, R ≤ T := by
  filter_upwards [eventually_ge_atTop (R^2),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ))]
    with X hX hL T hT
  have hS : 1 ≤ fermatPredictionCap ν X :=
    Real.one_le_exp_iff.mpr (Real.rpow_nonneg (zero_le_one.trans hL) _)
  calc
    R ≤ Real.sqrt X := Real.le_sqrt_of_sq_le hX
    _ ≤ Real.sqrt X*((fermatPredictionCap ν X)^4*(Real.log X)^4) :=
      le_mul_of_one_le_right (Real.sqrt_nonneg X)
        (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hS) (one_le_pow₀ hL))
    _ ≤ T := by simpa only [fermatPsiTruncationHeight,mul_assoc] using hT.1

/-- For a fixed mesh, a single constant and a single eventual-height
threshold suffice for all the selected lower endpoints. -/
theorem fermatPsiAffineEnergyBound_of_table (ν : ℝ) (h : FermatPsiTabulatedEnergyBounds) :
    FermatPsiAffineEnergyBound ν := by
  intro m δ hm hδ
  have hline (i : Fin m) :
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop,
        fermatPsiZeroEnergy (fermatPsiStripStart m i) T ≤
          C*T^(fermatShortPsiEnergyExponent (fermatPsiStripStart m i)+δ) := by
    have hr := fermatPsiStripStart_bounds hm i.isLt
    exact eventually_fermatPsiZeroEnergy_le_affine_of_table h hr.1
      (le_trans (le_add_of_nonneg_right hr.2.1.le) hr.2.2) hδ
  choose C hC hbound using hline
  let B := 1+∑ i : Fin m, C i
  have hB : 0 < B := by
    exact add_pos_of_pos_of_nonneg one_pos (sum_nonneg (fun i _ => (hC i).le))
  have hBound := (eventually_all_finset (univ : Finset (Fin m))).mpr (fun i _ => hbound i)
  obtain ⟨R,hR⟩ := eventually_atTop.mp (hBound.and (eventually_ge_atTop (1 : ℝ)))
  refine ⟨B,hB,?_⟩
  filter_upwards [eventually_fermatPsiAdmissibleHeight_ge ν R] with X hX T hT i hi
  let j : Fin m := ⟨i,hi⟩
  have hBT := hR T (hX T hT)
  have hCj : C j ≤ B := by
    exact (single_le_sum (fun i _ => (hC i).le) (mem_univ j)).trans
      (le_add_of_nonneg_left zero_le_one)
  exact (hBT.1 j (mem_univ j)).trans (mul_le_mul_of_nonneg_right hCj
    (Real.rpow_nonneg (zero_le_one.trans hBT.2) _))

/-- Equation (3.3) with the literal source rows in place of an affine
energy premise. -/
theorem fermatRestartShortCount_of_zero_free_density_tables {ν : ℝ}
    (hν : 0 < ν) (hν' : ν < 1/3)
    (hvk : FermatPsiVinogradovKorobovAtOrdinate)
    (hnear : FermatPsiNearOneDensity) (hfixed : FermatPsiFixedHighDensity)
    (henergy : FermatPsiTabulatedEnergyBounds) :
    FermatRestartShortCount ν :=
  fermatRestartShortCount_of_zero_free_density_energy hν hν' hvk hnear hfixed
    (fermatPsiAffineEnergyBound_of_table ν henergy)

end FermatRank
