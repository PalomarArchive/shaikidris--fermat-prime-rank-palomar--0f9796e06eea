module
public import FermatCorrectionAbsorb
@[expose] public section
namespace FermatRank
open MeasureTheory Set intervalIntegral
open scoped Interval BigOperators

/-- The manuscript-grid bad count follows from a continuous mean-square
bound at the explicit stated scale. -/
theorem grid_bad_count_of_continuous_mean (ℓ t : ℕ) (A : ℝ)
    (hA : 1 ≤ A) (ht : 0 < t)
    (hNM : ⌈((2:ℝ)^((ℓ:ℝ)/2))/2⌉₊ ≤ ⌊(2:ℝ)^((ℓ:ℝ)/2)⌋₊+1)
    (hX : Real.exp 256 ≤ ((2:ℝ)^((ℓ:ℝ)/2))/2)
    (hmean :
      let X := ((2:ℝ)^((ℓ:ℝ)/2))/2
      let E := Real.exp (-((Real.log X)^((1:ℝ)/4)))
      (∫ x in (⌈X⌉₊:ℝ)..((⌊2*X⌋₊+1:ℕ):ℝ),
        |continuousPrimeWindow x t - (t:ℝ)/Real.log x|^2) ≤
        (1/4:ℝ)*X*E*(A*(t:ℝ)*E)^2) :
    let X := ((2:ℝ)^((ℓ:ℝ)/2))/2
    let E := Real.exp (-((Real.log X)^((1:ℝ)/4)))
    ((sourceGridBadStarts ℓ t (A*(t:ℝ)*E)).card:ℝ) ≤ X*E := by
  let Y : ℝ := (2:ℝ)^((ℓ:ℝ)/2)
  let X : ℝ := Y/2
  let E : ℝ := Real.exp (-((Real.log X)^((1:ℝ)/4)))
  let N : ℕ := ⌈X⌉₊
  let M : ℕ := ⌊Y⌋₊+1
  have hX' : Real.exp 256 ≤ X := by simpa [X,Y] using hX
  have hXpos : 0 < X := lt_of_lt_of_le (Real.exp_pos _) hX'
  have hXlarge : 1 ≤ X := by have h := Real.add_one_le_exp 256; linarith
  have hYpos : 0 ≤ Y := by dsimp [Y]; positivity
  have hNX : X ≤ (N:ℝ) := Nat.le_ceil X
  have hMbound : ((M-N:ℕ):ℝ) ≤ 3*X := by
    have hm : ((M-N:ℕ):ℝ) ≤ (M:ℝ) := by exact_mod_cast Nat.sub_le M N
    have hf : (⌊Y⌋₊:ℝ) ≤ Y := Nat.floor_le hYpos
    have hMeq : (M:ℝ) = (⌊Y⌋₊:ℝ)+1 := by simp [M]
    dsimp [X] at *
    linarith
  have ht0 : (0:ℝ) ≤ t := Nat.cast_nonneg t
  have htpos : (0:ℝ) < t := by exact_mod_cast ht
  have hEpos : 0 < E := Real.exp_pos _
  have hδpos : 0 < A*(t:ℝ)*E := by positivity
  have hNexp : Real.exp 1 ≤ (N:ℝ) := by
    have he : Real.exp 1 ≤ Real.exp 256 := Real.exp_le_exp.mpr (by norm_num)
    exact he.trans (hX.trans hNX)
  have hb := grid_bad_sq_le_continuous_bounded ℓ t (A*(t:ℝ)*E) hδpos.le hNM hNexp
  have hc := correction_absorbed X (N:ℝ) ((M-N:ℕ):ℝ) A (t:ℝ) hX hNX (Nat.cast_nonneg _) hMbound hA ht0
  have hm : (∫ x in (N:ℝ)..(M:ℝ), |continuousPrimeWindow x t - (t:ℝ)/Real.log x|^2) ≤
      (1/4:ℝ)*X*E*(A*(t:ℝ)*E)^2 := by
    dsimp only at hmean
    have htwo : 2 * ((2:ℝ)^((ℓ:ℝ)/2)/2) = (2:ℝ)^((ℓ:ℝ)/2) := by ring
    rw [htwo] at hmean
    simpa [N,M,X,Y,E] using hmean
  change ((sourceGridBadStarts ℓ t (A*(t:ℝ)*E)).card:ℝ) ≤ X*E
  change ((sourceGridBadStarts ℓ t (A*(t:ℝ)*E)).card:ℝ)*(A*(t:ℝ)*E)^2 ≤
    2*(∫ x in (N:ℝ)..(M:ℝ), |continuousPrimeWindow x t - (t:ℝ)/Real.log x|^2) +
    2*((M-N:ℕ):ℝ)*((t:ℝ)/(N:ℝ))^2 at hb
  have htgt : ((sourceGridBadStarts ℓ t (A*(t:ℝ)*E)).card:ℝ)*(A*(t:ℝ)*E)^2 ≤
      X*E*(A*(t:ℝ)*E)^2 := by nlinarith [hb,hc,hm]
  exact le_of_mul_le_mul_right htgt (sq_pos_of_pos hδpos)

#print axioms grid_bad_count_of_continuous_mean
end FermatRank
