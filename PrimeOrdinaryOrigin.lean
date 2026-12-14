module
public import PrimeNumberTheoremAnd.IEANTN.KadiriEq12Foundations
public import BombieriVinogradov.Proof.SiegelWalfisz.ExplicitFormula.Integrand
public import Mathlib.NumberTheory.LSeries.RiemannZeta

@[expose] public section

namespace PrimeShifts
open Filter
open scoped Topology

/-- Zeta is nonzero and analytic at zero, so its logarithmic derivative is
analytic there. -/
theorem riemann_zeta_log_derivative_analytic_at_zero :
    AnalyticAt ℂ (logDeriv riemannZeta) (0 : ℂ) := by
  have ha : AnalyticAt ℂ riemannZeta (0 : ℂ) :=
    analyticOn_riemannZeta 0 (by simp)
  have hz : riemannZeta 0 ≠ 0 := by rw [riemannZeta_zero]; norm_num
  unfold logDeriv
  exact ha.deriv.div ha hz

/-- The Perron-kernel pole at zero contributes minus zeta's logarithmic
derivative at zero. No numerical evaluation of this constant is required. -/
theorem ordinary_perron_residue_at_zero (x : ℕ) (hx : 0 < x) :
    residue (fun s : ℂ => logDeriv riemannZeta s * (-((x : ℂ)^s / s))) 0 =
      -logDeriv riemannZeta 0 := by
  have hxC : (x : ℂ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hx
  have hpow : ContinuousAt (fun s : ℂ => (x : ℂ)^s) 0 :=
    (differentiable_id.const_cpow (Or.inl hxC)).continuous.continuousAt
  have hlog := riemann_zeta_log_derivative_analytic_at_zero.continuousAt
  have hmodel : Tendsto (fun s : ℂ => -(logDeriv riemannZeta s * (x : ℂ)^s))
      (𝓝[≠] (0 : ℂ)) (𝓝 (-logDeriv riemannZeta 0)) := by
    change Tendsto (-(logDeriv riemannZeta * fun s : ℂ => (x : ℂ)^s))
      (𝓝[≠] (0 : ℂ)) (𝓝 (-logDeriv riemannZeta 0))
    simpa only [Pi.neg_apply, Pi.mul_apply, Complex.cpow_zero, mul_one] using
      ((hlog.mul hpow).neg.tendsto.mono_left nhdsWithin_le_nhds)
  have heq : (fun s : ℂ => (s-0) *
      (logDeriv riemannZeta s * (-((x : ℂ)^s / s)))) =ᶠ[𝓝[≠] (0 : ℂ)]
      (fun s : ℂ => -(logDeriv riemannZeta s * (x : ℂ)^s)) := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs0 : s ≠ 0 := by simpa using hs
    field_simp [hs0] <;> ring
  apply residue_eq_of_tendsto
  exact hmodel.congr' heq.symm

#print axioms riemann_zeta_log_derivative_analytic_at_zero
#print axioms ordinary_perron_residue_at_zero
end PrimeShifts
