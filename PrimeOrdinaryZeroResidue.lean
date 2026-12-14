module
public import BombieriVinogradov.Proof.SiegelWalfisz.ExplicitFormula.ZeroResidue
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.Analysis.Normed.Module.Connected

@[expose] public section

namespace PrimeShifts
open Filter
open scoped Topology

/-- Every point away from the pole has finite analytic order for zeta. -/
theorem riemann_zeta_analytic_order_finite {ρ : ℂ} (hρ : ρ ≠ 1) :
    analyticOrderAt riemannZeta ρ ≠ ⊤ := by
  intro htop
  have hevent : riemannZeta =ᶠ[𝓝 ρ] (0 : ℂ → ℂ) := by
    change ∀ᶠ z in 𝓝 ρ, riemannZeta z = 0
    exact analyticOrderAt_eq_top.mp htop
  have hmem : ρ ∈ ({1} : Set ℂ)ᶜ := by simpa using hρ
  have hconnected : IsPreconnected (({1} : Set ℂ)ᶜ) :=
    (isConnected_compl_singleton_of_one_lt_rank (by simp) (1 : ℂ)).isPreconnected
  have hzero := analyticOn_riemannZeta.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    hconnected hmem hevent
  have htwo : riemannZeta 2 = 0 := by
    simpa using hzero (show (2 : ℂ) ∈ ({1} : Set ℂ)ᶜ by norm_num)
  exact (riemannZeta_ne_zero_of_one_lt_re (s := (2:ℂ)) (by norm_num)) htwo

/-- At a nonzero point away from the pole, the ordinary zeta Perron
integrand has the negative analytic zero multiplicity as its residue weight.
The result includes nonzeros, where the multiplicity is zero. -/
theorem ordinary_perron_residue_away_pole (x : ℕ) (hx : 0 < x)
    {ρ : ℂ} (hρ0 : ρ ≠ 0) (hρ1 : ρ ≠ 1) :
    residue (fun s : ℂ => logDeriv riemannZeta s * (-((x : ℂ)^s / s))) ρ =
      -((analyticOrderNatAt riemannZeta ρ : ℕ) : ℂ) * ((x : ℂ)^ρ / ρ) := by
  have ha : AnalyticAt ℂ riemannZeta ρ := analyticOn_riemannZeta ρ (by simpa using hρ1)
  have hfin := riemann_zeta_analytic_order_finite hρ1
  let n : ℤ := analyticOrderNatAt riemannZeta ρ
  have horder : meromorphicOrderAt riemannZeta ρ = (n : WithTop ℤ) := by
    rw [ha.meromorphicOrderAt_eq]
    rw [← Nat.cast_analyticOrderNatAt hfin]
    simp [n]
  have hxComplex : (x : ℂ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hx
  have hcofactor : ContinuousAt (fun s : ℂ => -((x : ℂ)^s / s)) ρ :=
    ((differentiable_id.const_cpow (Or.inl hxComplex)).continuous.continuousAt.div
      continuousAt_id hρ0).neg
  have hprincipal := logDeriv_sub_principal_isBigO_one_of_meromorphicOrderAt ha.meromorphicAt horder
  have hr := Kadiri.residue_mul_eq_of_sub_principal_isBigO_one hprincipal hcofactor
  simpa [n] using hr

#print axioms riemann_zeta_analytic_order_finite
#print axioms ordinary_perron_residue_away_pole
end PrimeShifts
