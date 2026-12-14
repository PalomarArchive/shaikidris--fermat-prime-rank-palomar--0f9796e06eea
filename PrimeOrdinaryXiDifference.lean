module
public import PrimeOrdinaryXiContourIdentity

@[expose] public section

namespace PrimeShifts
open Complex
open scoped Classical

/-- The two-point reciprocal difference is summable and gives the exact change
in the zeta logarithmic derivative, including pole and gamma terms. -/
theorem zeta_logDeriv_two_point_xi_difference {s w : ℂ}
    (hs : -1 < s.re) (hs0 : s ≠ 0) (hs1 : s ≠ 1) (hzs : riemannZeta s ≠ 0)
    (hw : -1 < w.re) (hw0 : w ≠ 0) (hw1 : w ≠ 1) (hzw : riemannZeta w ≠ 0) :
    Summable (fun p : RiemannXiDivisorZeroIndex =>
      1 / (s - riemannXiDivisorZeroValue p) - 1 / (w - riemannXiDivisorZeroValue p)) ∧
    logDeriv riemannZeta s = logDeriv riemannZeta w +
      (∑' p : RiemannXiDivisorZeroIndex,
        (1 / (s - riemannXiDivisorZeroValue p) - 1 / (w - riemannXiDivisorZeroValue p))) -
      1 / (s - 1) + 1 / (w - 1) -
      (1 / 2 : ℂ) * digamma (s / 2 + 1) +
      (1 / 2 : ℂ) * digamma (w / 2 + 1) := by
  have hawayS : ∀ p : RiemannXiDivisorZeroIndex, s ≠ riemannXiDivisorZeroValue p := by
    intro p hp
    have hxi : riemannXi s = 0 := by rw [hp]; exact riemannXiDivisorZeroValue_eq_zero p
    exact hzs (Robin1984.riemannZeta_eq_zero_of_riemannXi_eq_zero hs0 hs1 hxi)
  have hawayW : ∀ p : RiemannXiDivisorZeroIndex, w ≠ riemannXiDivisorZeroValue p := by
    intro p hp
    have hxi : riemannXi w = 0 := by rw [hp]; exact riemannXiDivisorZeroValue_eq_zero p
    exact hzw (Robin1984.riemannZeta_eq_zero_of_riemannXi_eq_zero hw0 hw1 hxi)
  let f : RiemannXiDivisorZeroIndex → ℂ := fun p =>
    1 / (s - riemannXiDivisorZeroValue p) + 1 / riemannXiDivisorZeroValue p
  let g : RiemannXiDivisorZeroIndex → ℂ := fun p =>
    1 / (w - riemannXiDivisorZeroValue p) + 1 / riemannXiDivisorZeroValue p
  let d : RiemannXiDivisorZeroIndex → ℂ := fun p =>
    1 / (s - riemannXiDivisorZeroValue p) - 1 / (w - riemannXiDivisorZeroValue p)
  have hf : Summable f := summable_riemannXi_logDerivTerms_divisorZeroIndex₀ hawayS
  have hg : Summable g := summable_riemannXi_logDerivTerms_divisorZeroIndex₀ hawayW
  have hd : d = f - g := by funext p; dsimp [d,f,g]; ring
  have hds : Summable d := by rw [hd]; exact hf.sub hg
  refine ⟨hds,?_⟩
  have hts : (∑' p, d p) = (∑' p, f p) - ∑' p, g p := by
    rw [hd]
    exact hf.tsum_sub hg
  have hS := neg_zeta_logDeriv_eq_xi_sum_of_neg_one_lt hs hs0 hs1 hzs
  have hW := neg_zeta_logDeriv_eq_xi_sum_of_neg_one_lt hw hw0 hw1 hzw
  change -deriv riemannZeta s / riemannZeta s = -logDeriv riemannXi 0 - (∑' p, f p) +
    1/(s-1) - (1/2:ℂ)*Real.log Real.pi + (1/2:ℂ)*digamma (s/2+1) at hS
  change -deriv riemannZeta w / riemannZeta w = -logDeriv riemannXi 0 - (∑' p, g p) +
    1/(w-1) - (1/2:ℂ)*Real.log Real.pi + (1/2:ℂ)*digamma (w/2+1) at hW
  change logDeriv riemannZeta s = logDeriv riemannZeta w + (∑' p, d p) - _ + _ - _ + _
  rw [hts, logDeriv_apply, logDeriv_apply]
  linear_combination -hS + hW

#print axioms zeta_logDeriv_two_point_xi_difference
end PrimeShifts
