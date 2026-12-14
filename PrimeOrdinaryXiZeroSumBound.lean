module
public import BombieriVinogradov.Proof.SiegelWalfisz.ZeroFree.RiemannZetaLogDerivativeUpperBound
public import BombieriVinogradov.Proof.SiegelWalfisz.ZeroFree.LFunctionLogDerivativeRightHalfPlaneBound
public import Mathlib.NumberTheory.LSeries.Dirichlet

@[expose] public section

namespace PrimeShifts
open BombieriVinogradov.SiegelWalfisz
open scoped Classical

/-- The genus-one xi zero sum at 2+iT has at most logarithmic growth.
Zeros are counted with multiplicity; no character or RH hypothesis is used. -/
theorem exists_riemannXi_zero_sum_re_le_log :
    ∃ B D : ℝ, 0 < B ∧ 0 < D ∧ ∀ T : ℝ,
      (∑' p : RiemannXiDivisorZeroIndex,
        (1 / (((2 : ℂ) + (T : ℂ) * Complex.I) - riemannXiDivisorZeroValue p) +
          1 / riemannXiDivisorZeroValue p)).re ≤ B + D * Real.log (|T| + 2) := by
  obtain ⟨D,hD,hDigamma⟩ := Complex.exists_norm_digamma_le_log
    (a := (3 : ℝ) / 2) (b := 2) (by norm_num)
  let Z : ℝ := ‖-deriv riemannZeta (2 : ℂ) / riemannZeta (2 : ℂ)‖
  let A : ℝ := |(-logDeriv Complex.riemannXi 0).re|
  refine ⟨Z + A + 2,D,?_,hD,?_⟩
  · dsimp [Z,A]
    have h1 := norm_nonneg (-deriv riemannZeta (2 : ℂ) / riemannZeta (2 : ℂ))
    have h2 := abs_nonneg (-(logDeriv Complex.riemannXi 0).re)
    simpa only [Complex.neg_re] using (show 0 < ‖-deriv riemannZeta (2 : ℂ) / riemannZeta (2 : ℂ)‖ + |-(logDeriv Complex.riemannXi 0).re| + 2 by linarith)
  intro T
  let s : ℂ := (2 : ℂ) + (T : ℂ) * Complex.I
  have hsre : s.re = 2 := by simp [s,Complex.mul_re]
  have hsim : s.im = T := by simp [s,Complex.mul_im]
  have hs : 1 < s.re := by rw [hsre]; norm_num
  have hr := norm_neg_logDeriv_LFunction_le_zeta_re (1 : DirichletCharacter ℂ 1) hs
  rw [DirichletCharacter.LFunction_modOne_eq,hsre] at hr
  have hzLower : -Z ≤ (-deriv riemannZeta s / riemannZeta s).re := by
    have h1 := Complex.abs_re_le_norm (-deriv riemannZeta s / riemannZeta s)
    have h2 := neg_le_abs ((-deriv riemannZeta s / riemannZeta s).re)
    have hr' : ‖-deriv riemannZeta s / riemannZeta s‖ ≤ Z := by simpa [Z] using hr
    linarith
  have hArgLo : (3 : ℝ)/2 ≤ (s / 2 + 1).re := by rw [Complex.add_re,Complex.div_ofNat_re,hsre]; norm_num
  have hArgHi : (s / 2 + 1).re ≤ 2 := by rw [Complex.add_re,Complex.div_ofNat_re,hsre]; norm_num
  have hdig := hDigamma (s / 2 + 1) hArgLo hArgHi
  have hdim : (s / 2 + 1).im = T / 2 := by simp [Complex.add_im, Complex.div_ofNat_im,hsim]
  have hscale : Real.log (|(s / 2 + 1).im| + 2) ≤ Real.log (|T| + 2) := by
    rw [hdim, abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)]
    apply Real.log_le_log (by positivity)
    have := abs_nonneg T
    linarith
  have hd : ((1 / 2 : ℂ) * Complex.digamma (s / 2 + 1)).re ≤ D * Real.log (|T| + 2) := by
    have hnorm : ‖(1 / 2 : ℂ) * Complex.digamma (s / 2 + 1)‖ ≤ ‖Complex.digamma (s / 2 + 1)‖ := by
      rw [norm_mul]
      norm_num
      nlinarith [norm_nonneg (Complex.digamma (s / 2 + 1))]
    exact (Complex.re_le_norm _).trans (hnorm.trans (hdig.trans (mul_le_mul_of_nonneg_left hscale hD.le)))
  have hpole : (1 / (s - 1)).re ≤ 1 := by
    have hs1 : s - 1 = 1 + (T : ℂ) * Complex.I := by dsimp [s]; ring
    rw [hs1, one_div, Complex.inv_re]
    simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
    have hnonneg := sq_nonneg T
    have hpos : 0 < 1 + T * T := by nlinarith
    rw [← one_div, div_le_one hpos]
    nlinarith
  have hpi : 0 ≤ ((1/2 : ℂ) * Real.log Real.pi).re := by
    norm_num
    exact (Real.log_pos ((by norm_num : (1 : ℝ) < 3).trans Real.pi_gt_three)).le
  have hA : (-logDeriv Complex.riemannXi 0).re ≤ A := le_abs_self _
  have hformula := Robin1984.neg_riemannZeta_logDeriv_eq_xiDivisor_tsum hs
  have hreal := congrArg Complex.re hformula
  simp only [Complex.add_re,Complex.sub_re] at hreal
  change (∑' p : RiemannXiDivisorZeroIndex,
        (1 / (s - riemannXiDivisorZeroValue p) + 1 / riemannXiDivisorZeroValue p)).re ≤ _
  linarith

#print axioms exists_riemannXi_zero_sum_re_le_log
end PrimeShifts
