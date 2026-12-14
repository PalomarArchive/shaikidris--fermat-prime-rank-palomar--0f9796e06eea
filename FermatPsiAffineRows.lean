module
public import FermatPsiZeroEnergy
@[expose] public section

/-! # Exact rational comparisons for the refined zero-energy table -/

namespace FermatRank

open scoped Classical

/-- A source interval and the coefficients of its linear fractional
upper bound for the additive-energy exponent. -/
structure FermatPsiEnergyRow where
  lower : ℝ
  upper : ℝ
  a : ℝ
  b : ℝ
  d : ℝ
  e : ℝ

noncomputable def FermatPsiEnergyRow.exponent (r : FermatPsiEnergyRow) (σ : ℝ) : ℝ :=
  (r.a+r.b*σ)/(r.d+r.e*σ)

noncomputable def energyCutOne : ℝ := (5831+Real.sqrt 60001)/8240
noncomputable def energyCutTwo : ℝ := (1273-Real.sqrt 128689)/1184

/-- The refined table uses the first three rows of Tao--Trudgian--Yang
Theorem 12.8 and the subsequent rows used in the manuscript. -/
noncomputable def fermatPsiEnergyRow (i : Fin 11) : FermatPsiEnergyRow :=
  ![⟨1/2,5/7,10,-11,2,-1⟩,
    ⟨5/7,315/433,75,-81,16,-8⟩,
    ⟨315/433,165/226,90,-88,15,2⟩,
    ⟨165/226,energyCutOne,457,-546,122,-116⟩,
    ⟨energyCutOne,42/55,90,-95,6,10⟩,
    ⟨42/55,97/127,18,-19,-66,90⟩,
    ⟨97/127,79/103,54,-57,-4,16⟩,
    ⟨79/103,33/43,18,-19,-54,74⟩,
    ⟨33/43,84/109,90,-95,-6,26⟩,
    ⟨84/109,energyCutTwo,18,-19,-18,27⟩,
    ⟨energyCutTwo,79/100,40,-36,-5,20⟩] i

private noncomputable def energyCheckLeft (i : Fin 11) : ℝ :=
  ![1/2,5/7,315/433,165/226,737/1000,42/55,97/127,79/103,33/43,84/109,772/1000] i

private noncomputable def energyCheckRight (i : Fin 11) : ℝ :=
  ![5/7,315/433,165/226,738/1000,42/55,97/127,79/103,33/43,84/109,773/1000,79/100] i

private theorem energyCutOne_bounds : (737/1000 : ℝ) ≤ energyCutOne ∧ energyCutOne ≤ 738/1000 := by
  have hlo : (8240*(737/1000)-5831 : ℝ) ≤ Real.sqrt 60001 :=
    (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
  have hhi : Real.sqrt 60001 ≤ (8240*(738/1000)-5831 : ℝ) :=
    (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
  unfold energyCutOne
  constructor <;> linarith

private theorem energyCutTwo_bounds : (772/1000 : ℝ) ≤ energyCutTwo ∧ energyCutTwo ≤ 773/1000 := by
  have hlo : (1273-1184*(773/1000) : ℝ) ≤ Real.sqrt 128689 :=
    (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
  have hhi : Real.sqrt 128689 ≤ (1273-1184*(772/1000) : ℝ) :=
    (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
  unfold energyCutTwo
  constructor <;> linarith

private theorem energyCheckLeft_le (i : Fin 11) : energyCheckLeft i ≤ (fermatPsiEnergyRow i).lower := by
  fin_cases i <;> norm_num [energyCheckLeft,fermatPsiEnergyRow]
  · linarith only [energyCutOne_bounds.1]
  · linarith only [energyCutTwo_bounds.1]

private theorem le_energyCheckRight (i : Fin 11) : (fermatPsiEnergyRow i).upper ≤ energyCheckRight i := by
  fin_cases i <;> norm_num [energyCheckRight,fermatPsiEnergyRow]
  · linarith only [energyCutOne_bounds.2]
  · linarith only [energyCutTwo_bounds.2]

private noncomputable def rowDen (r : FermatPsiEnergyRow) (σ : ℝ) : ℝ := r.d+r.e*σ

private noncomputable def rowGap (r : FermatPsiEnergyRow) (σ : ℝ) : ℝ :=
  rowDen r σ * fermatShortPsiEnergyExponent σ-(r.a+r.b*σ)

private theorem row_certificate (i : Fin 11) :
    let r := fermatPsiEnergyRow i
    let u := energyCheckLeft i
    let v := energyCheckRight i
    u < v ∧ 0 < rowDen r u ∧ 0 < rowDen r v ∧
      0 ≤ rowGap r u ∧ 0 ≤ rowGap r v ∧
      0 ≤ rowGap r u+rowGap r v+8*r.e*(v-u)^2 := by
  fin_cases i <;>
    norm_num [fermatPsiEnergyRow,energyCheckLeft,energyCheckRight,rowDen,rowGap,
      fermatShortPsiEnergyExponent,fermatShortPsiExponent]

/-- On its closed source interval, each refined row lies below the
literal affine exponent. The quadratic comparison uses its Bernstein
coefficients on a rational interval containing the source interval. -/
theorem fermatPsiEnergyRow_le_affine (i : Fin 11) {σ : ℝ}
    (hσ : σ ∈ Set.Icc (fermatPsiEnergyRow i).lower (fermatPsiEnergyRow i).upper) :
    (fermatPsiEnergyRow i).exponent σ ≤ fermatShortPsiEnergyExponent σ := by
  let r := fermatPsiEnergyRow i
  let u := energyCheckLeft i
  let v := energyCheckRight i
  obtain ⟨huv,hdu,hdv,hgu,hgv,hgm⟩ := row_certificate i
  change u < v at huv
  change 0 < rowDen r u at hdu
  change 0 < rowDen r v at hdv
  change 0 ≤ rowGap r u at hgu
  change 0 ≤ rowGap r v at hgv
  change 0 ≤ rowGap r u+rowGap r v+8*r.e*(v-u)^2 at hgm
  have hu : u ≤ σ := (energyCheckLeft_le i).trans hσ.1
  have hv : σ ≤ v := hσ.2.trans (le_energyCheckRight i)
  have hduv : 0 < v-u := sub_pos.mpr huv
  have hds : 0 < rowDen r σ := by
    have he : (v-u)*rowDen r σ = (v-σ)*rowDen r u+(σ-u)*rowDen r v := by
      unfold rowDen
      ring
    apply (mul_pos_iff_of_pos_left hduv).mp
    rw [he]
    by_cases heq : σ = v
    · subst σ
      exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr le_rfl) hdu.le) (mul_pos hduv hdv)
    · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr (lt_of_le_of_ne hv heq)) hdu)
        (mul_nonneg (sub_nonneg.mpr hu) hdv.le)
  have hgs : 0 ≤ rowGap r σ := by
    apply (mul_nonneg_iff_of_pos_left (pow_pos hduv 2)).mp
    have he : (v-u)^2*rowGap r σ =
        rowGap r u*(v-σ)^2+(rowGap r u+rowGap r v+8*r.e*(v-u)^2)*(σ-u)*(v-σ)+
          rowGap r v*(σ-u)^2 := by
      unfold rowGap rowDen fermatShortPsiEnergyExponent
      ring
    rw [he]
    exact add_nonneg (add_nonneg (mul_nonneg hgu (sq_nonneg _))
      (mul_nonneg (mul_nonneg hgm (sub_nonneg.mpr hu)) (sub_nonneg.mpr hv)))
      (mul_nonneg hgv (sq_nonneg _))
  change (r.a+r.b*σ)/rowDen r σ ≤ fermatShortPsiEnergyExponent σ
  exact (div_le_iff₀ hds).mpr (by unfold rowGap at hgs; linarith only [hgs])

/-- Every real part in the middle strip belongs to a refined source row. -/
theorem exists_fermatPsiEnergyRow_mem {σ : ℝ} (hlo : 1/2 ≤ σ) (hhi : σ ≤ 79/100) :
    ∃ i : Fin 11, σ ∈ Set.Icc (fermatPsiEnergyRow i).lower (fermatPsiEnergyRow i).upper := by
  rcases le_or_gt σ (5/7) with h | h₀
  · exact ⟨0,by simpa [fermatPsiEnergyRow] using And.intro hlo h⟩
  rcases le_or_gt σ (315/433) with h | h₁
  · exact ⟨1,by simpa [fermatPsiEnergyRow] using And.intro h₀.le h⟩
  rcases le_or_gt σ (165/226) with h | h₂
  · exact ⟨2,by simpa [fermatPsiEnergyRow] using And.intro h₁.le h⟩
  rcases le_or_gt σ energyCutOne with h | h₃
  · exact ⟨3,by simpa [fermatPsiEnergyRow] using And.intro h₂.le h⟩
  rcases le_or_gt σ (42/55) with h | h₄
  · exact ⟨4,by simpa [fermatPsiEnergyRow] using And.intro h₃.le h⟩
  rcases le_or_gt σ (97/127) with h | h₅
  · exact ⟨5,by simpa [fermatPsiEnergyRow] using And.intro h₄.le h⟩
  rcases le_or_gt σ (79/103) with h | h₆
  · exact ⟨6,by simpa [fermatPsiEnergyRow] using And.intro h₅.le h⟩
  rcases le_or_gt σ (33/43) with h | h₇
  · exact ⟨7,by simpa [fermatPsiEnergyRow] using And.intro h₆.le h⟩
  rcases le_or_gt σ (84/109) with h | h₈
  · exact ⟨8,by simpa [fermatPsiEnergyRow] using And.intro h₇.le h⟩
  rcases le_or_gt σ energyCutTwo with h | h₉
  · exact ⟨9,by simpa [fermatPsiEnergyRow] using And.intro h₈.le h⟩
  exact ⟨10,by simpa [fermatPsiEnergyRow] using And.intro h₉.le hhi⟩

end FermatRank
