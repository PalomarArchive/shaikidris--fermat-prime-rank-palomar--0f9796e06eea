module
public import ShiftPNT.Mathlib.NumberTheory.LSeries.ZetaFiniteOrder
public import PrimeNumberTheoremAnd.Mathlib.Analysis.Complex.DivisorFiber
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.Analysis.Analytic.Order

@[expose] public section

namespace PrimeShifts
open Filter
open scoped Topology

/-- Completing zeta by its removable pole factor leaves the local analytic
multiplicity unchanged away from one. -/
theorem completed_pole_factor_order_eq_zeta {ρ : ℂ} (hρ1 : ρ ≠ 1) :
    analyticOrderNatAt Complex.zetaTimesSMinusOne_entire ρ =
      analyticOrderNatAt riemannZeta ρ := by
  have hmem : ρ ∈ ({1} : Set ℂ)ᶜ := by simpa using hρ1
  have hnear : ({1} : Set ℂ)ᶜ ∈ 𝓝 ρ := isOpen_compl_singleton.mem_nhds hmem
  have heq : Complex.zetaTimesSMinusOne_entire =ᶠ[𝓝 ρ]
      fun z : ℂ => (z-1)*riemannZeta z := by
    filter_upwards [hnear] with z hz
    have hz1 : z ≠ 1 := by simpa using hz
    exact Complex.zetaTimesSMinusOne_entire_eq_mul_riemannZeta hz1
  have hlin : AnalyticAt ℂ (fun z : ℂ => z-1) ρ := by fun_prop
  have hzeta : AnalyticAt ℂ riemannZeta ρ := analyticOn_riemannZeta ρ hmem
  have hzero : analyticOrderAt (fun z : ℂ => z-1) ρ = 0 :=
    hlin.analyticOrderAt_eq_zero.mpr (sub_ne_zero.mpr hρ1)
  have hprod : analyticOrderAt (fun z : ℂ => (z-1)*riemannZeta z) ρ =
      analyticOrderAt riemannZeta ρ := by
    change analyticOrderAt ((fun z : ℂ => z-1) * riemannZeta) ρ = _
    rw [analyticOrderAt_mul hlin hzeta, hzero, zero_add]
  have horder : analyticOrderAt Complex.zetaTimesSMinusOne_entire ρ =
      analyticOrderAt riemannZeta ρ := (analyticOrderAt_congr heq).trans hprod
  simpa [analyticOrderNatAt] using congrArg ENat.toNat horder

/-- Each nonzero divisor-index fiber contains exactly the analytic multiplicity
of the ordinary zeta zero at that value away from the pole. -/
theorem pole_factor_zero_fiber_card {ρ : ℂ} (hρ0 : ρ ≠ 0) (hρ1 : ρ ≠ 1) :
    (Complex.Hadamard.divisorZeroIndex₀_fiberFinset
      (f := Complex.zetaTimesSMinusOne_entire) ρ).card =
      analyticOrderNatAt riemannZeta ρ := by
  rw [Complex.Hadamard.divisorZeroIndex₀_fiberFinset_card_eq_analyticOrderNatAt
    Complex.zetaTimesSMinusOne_entire_differentiable hρ0]
  exact completed_pole_factor_order_eq_zeta hρ1

#print axioms completed_pole_factor_order_eq_zeta
#print axioms pole_factor_zero_fiber_card
end PrimeShifts
