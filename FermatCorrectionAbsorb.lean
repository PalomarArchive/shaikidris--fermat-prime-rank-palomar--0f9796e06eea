module
public import FermatCorrectionScalar
@[expose] public section
namespace FermatRank

/-- Polynomial grid-normalization costs fit inside half the actual
stretched-exponential mean-square budget for sufficiently large `X`. -/
theorem correction_absorbed (X N R A t : ℝ)
    (hX : Real.exp 256 ≤ X) (hN : X ≤ N) (hR : 0 ≤ R) (hRupper : R ≤ 3*X)
    (hA : 1 ≤ A) (ht : 0 ≤ t) :
    2*R*(t/N)^2 ≤ (1/2:ℝ)*X*Real.exp (-((Real.log X)^((1:ℝ)/4))) *
      (A*t*Real.exp (-((Real.log X)^((1:ℝ)/4))))^2 := by
  let E : ℝ := Real.exp (-((Real.log X)^((1:ℝ)/4)))
  have hXpos : 0 < X := lt_of_lt_of_le (Real.exp_pos _) hX
  have hXlarge : 16 ≤ X := by
    have hh := Real.add_one_le_exp 256
    linarith
  have hNpos : 0 < N := lt_of_lt_of_le hXpos hN
  have hE : 0 < E := Real.exp_pos _
  have hXE : 1 ≤ X*E^3 := by simpa [E] using stretched_cube_lower X hX
  have htq : t/N ≤ t/X := div_le_div_of_nonneg_left ht hXpos hN
  have htq0 : 0 ≤ t/N := div_nonneg ht hNpos.le
  have htX0 : 0 ≤ t/X := div_nonneg ht hXpos.le
  have hsq : (t/N)^2 ≤ (t/X)^2 := (sq_le_sq₀ htq0 htX0).2 htq
  have hprod : R*(t/N)^2 ≤ (3*X)*(t/X)^2 :=
    mul_le_mul hRupper hsq (sq_nonneg _) (by positivity)
  have hnormalize : (3*X)*(t/X)^2 = 3*t^2/X := by field_simp
  rw [hnormalize] at hprod
  have hcoef : 6/X ≤ (1/2:ℝ) := (div_le_iff₀ hXpos).2 (by linarith)
  have hsmall := mul_le_mul_of_nonneg_right hcoef (sq_nonneg t)
  have hcomm : 6/X*t^2 = 2*(3*t^2/X) := by ring
  rw [hcomm] at hsmall
  have hA2 : 1 ≤ A^2 := by nlinarith
  have hAX : 1 ≤ A^2*(X*E^3) := by nlinarith [mul_nonneg (sub_nonneg.mpr hA2) (sub_nonneg.mpr hXE)]
  have hbig := mul_le_mul_of_nonneg_right hAX (sq_nonneg t)
  have hidentity : (1/2:ℝ)*X*E*(A*t*E)^2 = (1/2:ℝ)*(A^2*(X*E^3))*t^2 := by ring
  rw [hidentity]
  nlinarith [hprod, hsmall, hbig]

#print axioms correction_absorbed
end FermatRank
