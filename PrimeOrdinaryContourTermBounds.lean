module
public import PrimeOrdinaryXiRemainderBound
public import BombieriVinogradov.Proof.SiegelWalfisz.ZeroFree.LFunctionLogDerivativeRightHalfPlaneBound
public import BombieriVinogradov.Proof.SiegelWalfisz.ZeroFree.GammaFactorLogDerivativeScale

@[expose] public section

namespace PrimeShifts
open BombieriVinogradov.SiegelWalfisz
open scoped Classical

/-- The contour terms require only unit distance from the pole. -/
theorem exists_ordinary_contour_terms_away_from_pole :
    ∃ Z C : ℝ, 0 ≤ Z ∧ 0 < C ∧ ∀ {T : ℝ} {s : ℂ},
      s.im = T → -(1:ℝ)/2 ≤ s.re → s.re ≤ 2 → 1 ≤ ‖s-1‖ →
      ‖logDeriv riemannZeta ((2 : ℂ) + (T : ℂ) * Complex.I)‖ ≤ Z ∧
      ‖1/(s-1)‖ ≤ 1 ∧
      ‖1/(((2 : ℂ) + (T : ℂ) * Complex.I)-1)‖ ≤ 1 ∧
      ‖(1/2 : ℂ)*Complex.digamma (s/2+1)‖ ≤ C * Real.log (|T|+2) ∧
      ‖(1/2 : ℂ)*Complex.digamma (((2 : ℂ)+(T : ℂ)*Complex.I)/2+1)‖ ≤
        C * Real.log (|T|+2) := by
  obtain ⟨C,hC,hDigamma⟩ := Complex.exists_norm_digamma_le_log
    (a := (3:ℝ)/4) (b := 2) (by norm_num)
  let Z : ℝ := ‖-deriv riemannZeta (2 : ℂ) / riemannZeta (2 : ℂ)‖
  refine ⟨Z,C,norm_nonneg _,hC,?_⟩
  intro T s hs hlo hhi hT
  let w : ℂ := 2 + (T : ℂ) * Complex.I
  have hwre : w.re = 2 := by simp [w,Complex.mul_re]
  have hwim : w.im = T := by simp [w,Complex.mul_im]
  have href := norm_neg_logDeriv_LFunction_le_zeta_re (1 : DirichletCharacter ℂ 1)
    (s := w) (by rw [hwre]; norm_num)
  rw [DirichletCharacter.LFunction_modOne_eq,hwre] at href
  have href' : ‖logDeriv riemannZeta w‖ ≤ Z := by
    rw [logDeriv_apply]
    simpa [Z] using href
  have hw : 1 ≤ ‖w-1‖ := by
    have hh := Complex.re_le_norm (w-1)
    rw [Complex.sub_re,hwre,Complex.one_re] at hh
    linarith
  have hpole : ∀ z : ℂ, 1 ≤ ‖z-1‖ → ‖1/(z-1)‖ ≤ 1 := by
    intro z hnorm
    rw [norm_div,norm_one]
    simpa using one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) hnorm
  have hgamma : ∀ z : ℂ, z.im = T → -(1:ℝ)/2 ≤ z.re → z.re ≤ 2 →
      ‖(1/2:ℂ)*Complex.digamma (z/2+1)‖ ≤ C * Real.log (|T|+2) := by
    intro z hz hzlo hzhi
    have ha : (3:ℝ)/4 ≤ (z/2+1).re := by simp; linarith
    have hb : (z/2+1).re ≤ 2 := by simp; linarith
    have hd := hDigamma (z/2+1) ha hb
    have him : (z/2+1).im = z.im/2 := by simp
    have hscale : Real.log (|(z/2+1).im|+2) ≤ Real.log (|T|+2) := by
      rw [him,hz,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
      apply Real.log_le_log (by positivity)
      have := abs_nonneg T
      linarith
    have hnorm : ‖(1/2:ℂ)*Complex.digamma (z/2+1)‖ ≤ ‖Complex.digamma (z/2+1)‖ := by
      rw [norm_mul]
      norm_num
      nlinarith [norm_nonneg (Complex.digamma (z/2+1))]
    exact hnorm.trans (hd.trans (mul_le_mul_of_nonneg_left hscale hC.le))
  exact ⟨href',hpole s hT,hpole w hw,hgamma s hs hlo hhi,
    hgamma w hwim (by rw [hwre]; norm_num) (by rw [hwre])⟩

/-- The non-zero-sum terms in the two-point zeta expansion have at most
logarithmic growth on the horizontal strip at heights of magnitude at least one. -/
theorem exists_ordinary_contour_reference_pole_gamma_bounds :
    ∃ Z C : ℝ, 0 ≤ Z ∧ 0 < C ∧ ∀ {T : ℝ} {s : ℂ},
      s.im = T → -(1:ℝ)/2 ≤ s.re → s.re ≤ 2 → 1 ≤ |T| →
      ‖logDeriv riemannZeta ((2 : ℂ) + (T : ℂ) * Complex.I)‖ ≤ Z ∧
      ‖1/(s-1)‖ ≤ 1 ∧
      ‖1/(((2 : ℂ) + (T : ℂ) * Complex.I)-1)‖ ≤ 1 ∧
      ‖(1/2 : ℂ)*Complex.digamma (s/2+1)‖ ≤ C * Real.log (|T|+2) ∧
      ‖(1/2 : ℂ)*Complex.digamma (((2 : ℂ)+(T : ℂ)*Complex.I)/2+1)‖ ≤
        C * Real.log (|T|+2) := by
  obtain ⟨Z,C,hZ,hC,h⟩ := exists_ordinary_contour_terms_away_from_pole
  refine ⟨Z,C,hZ,hC,?_⟩
  intro T s hs hlo hhi hT
  apply h hs hlo hhi
  apply hT.trans
  simpa [Complex.sub_im,hs] using Complex.abs_im_le_norm (s-1)

#print axioms exists_ordinary_contour_reference_pole_gamma_bounds
end PrimeShifts
