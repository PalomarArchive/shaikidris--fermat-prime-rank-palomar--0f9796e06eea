module
public import PrimeOrdinarySelectedNearBound
public import Robin1984.NicolasLandau.XiLogDerivative

@[expose] public section

namespace PrimeShifts
open Complex Filter
open scoped Topology Classical

/-- Kadiri's completed factor agrees with xi on the contour half-plane away
from the removable exceptional points. -/
theorem completed_zeta_factor_eq_xi_of_neg_one_lt {s : ℂ}
    (hs : -1 < s.re) (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    Kadiri.completedZetaFactor s = riemannXi s := by
  have harg : ∀ m : ℕ, s / 2 ≠ -(m : ℂ) := by
    intro m hm
    cases m with
    | zero =>
      simp only [Nat.cast_zero,neg_zero] at hm
      exact hs0 (div_eq_zero_iff.mp hm |>.resolve_right (by norm_num))
    | succ n =>
      have hr := congrArg Complex.re hm
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
      simp at hr
      linarith
  have hGamma : Gamma (s / 2) ≠ 0 := Gamma_ne_zero harg
  have hGammaShift := Gamma_add_one (s / 2) (div_ne_zero hs0 two_ne_zero)
  have hCompleted := completedRiemannZeta_eq_cpow_mul_Gamma_mul_riemannZeta hs0 hGamma
  calc
    Kadiri.completedZetaFactor s =
        (s * (s - 1) / 2) *
          ((Real.pi : ℂ) ^ (-s / 2) * Gamma (s / 2) * riemannZeta s) := by
      rw [Kadiri.completedZetaFactor, Kadiri.zetaPoleFactor,
        Kadiri.zetaGammaFactor, Robin1984.zetaPiFactor_eq_cpow_ascii, hGammaShift]
      rw [show (-(s / 2)) = -s / 2 by ring]
      ring
    _ = (s * (s - 1) / 2) * completedRiemannZeta s := by rw [hCompleted]
    _ = riemannXi s := by rw [riemannXi_eq_mul_completedRiemannZeta hs0 hs1]; ring

/-- The logarithmic derivatives agree at every nonexceptional point of the
contour half-plane. -/
theorem logDeriv_completed_zeta_eq_xi_of_neg_one_lt {s : ℂ}
    (hs : -1 < s.re) (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    logDeriv Kadiri.completedZetaFactor s = logDeriv riemannXi s := by
  have hEventually : Kadiri.completedZetaFactor =ᶠ[𝓝 s] riemannXi := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs,
      isOpen_compl_singleton.mem_nhds (show s ∈ ({0} : Set ℂ)ᶜ by simpa using hs0),
      isOpen_compl_singleton.mem_nhds (show s ∈ ({1} : Set ℂ)ᶜ by simpa using hs1)] with z hz hz0 hz1
    exact completed_zeta_factor_eq_xi_of_neg_one_lt hz (by simpa using hz0) (by simpa using hz1)
  exact (logDeriv_congr_nhds hEventually).self_of_nhds

/-- The multiplicity-indexed xi expansion of `-ζ′/ζ` holds on the contour
half-plane at every nonzero nonpole point where zeta is nonzero. -/
theorem neg_zeta_logDeriv_eq_xi_sum_of_neg_one_lt {s : ℂ}
    (hs : -1 < s.re) (hs0 : s ≠ 0) (hs1 : s ≠ 1)
    (hzeta : riemannZeta s ≠ 0) :
    -deriv riemannZeta s / riemannZeta s =
      -logDeriv riemannXi 0 -
        (∑' p : RiemannXiDivisorZeroIndex,
          (1 / (s - riemannXiDivisorZeroValue p) + 1 / riemannXiDivisorZeroValue p)) +
      1 / (s - 1) - (1 / 2 : ℂ) * Real.log Real.pi +
        (1 / 2 : ℂ) * digamma (s / 2 + 1) := by
  have hargRe : 0 < (s / 2 + 1).re := by
    simp only [Complex.add_re,Complex.div_ofNat_re,Complex.one_re]
    linarith
  have harg : ∀ m : ℕ, s / 2 + 1 ≠ -(m : ℂ) := by
    intro m he
    have hr := congrArg Complex.re he
    have hn : (0:ℝ) ≤ m := Nat.cast_nonneg _
    simp only [Complex.neg_re,Complex.natCast_re] at hr
    linarith
  have hgamma : Kadiri.zetaGammaFactor s ≠ 0 := by
    unfold Kadiri.zetaGammaFactor
    exact Complex.Gamma_ne_zero_of_re_pos hargRe
  have hAway : ∀ p : RiemannXiDivisorZeroIndex, s ≠ riemannXiDivisorZeroValue p := by
    intro p hp
    have hXi : riemannXi s = 0 := by
      rw [hp]
      exact riemannXiDivisorZeroValue_eq_zero p
    exact hzeta (Robin1984.riemannZeta_eq_zero_of_riemannXi_eq_zero hs0 hs1 hXi)
  choose P hP using riemannXi_hadamard_factorization_no_monomial
  have hXiLog := logDeriv_riemannXi_eq_polynomial_derivative_add_tsum
    (P := P) (z := s) hP.2 hAway
  have hPoly : Polynomial.eval s P.derivative = logDeriv riemannXi 0 :=
    Robin1984.riemannXi_hadamardPolynomialDerivative_eval_eq_logDeriv_zero hP.1 hP.2 s
  have hHad : logDeriv Kadiri.completedZetaFactor s = logDeriv riemannXi 0 +
      (∑' p : RiemannXiDivisorZeroIndex,
        (1 / (s - riemannXiDivisorZeroValue p) + 1 / riemannXiDivisorZeroValue p)) := by
    rw [logDeriv_completed_zeta_eq_xi_of_neg_one_lt hs hs0 hs1, hXiLog, hPoly]
  exact Kadiri.neg_zeta_logDeriv_eq_of_completed_hadamard_logDeriv s
    (logDeriv riemannXi 0)
    (∑' p : RiemannXiDivisorZeroIndex,
      (1 / (s - riemannXiDivisorZeroValue p) + 1 / riemannXiDivisorZeroValue p))
    hs1 harg hgamma hzeta hHad

#print axioms neg_zeta_logDeriv_eq_xi_sum_of_neg_one_lt

#print axioms completed_zeta_factor_eq_xi_of_neg_one_lt
#print axioms logDeriv_completed_zeta_eq_xi_of_neg_one_lt
end PrimeShifts
