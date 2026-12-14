module
public import PrimeOrdinaryPole
public import PrimeOrdinaryOrigin
public import PrimeOrdinaryZeroResidue
public import PrimeNumberTheoremAnd.ResidueCalcOnRectangles

@[expose] public section

namespace PrimeShifts
open scoped Classical

theorem riemann_zeta_log_derivative_order_ge_neg_one (ρ : ℂ) :
    (-1 : WithTop ℤ) ≤ meromorphicOrderAt (logDeriv riemannZeta) ρ := by
  have hm : MeromorphicAt riemannZeta ρ := by
    by_cases h : ρ = 1
    · subst ρ
      exact riemann_zeta_meromorphic_at_one
    · exact (analyticOn_riemannZeta ρ (by simpa using h)).meromorphicAt
  have hf : meromorphicOrderAt riemannZeta ρ ≠ ⊤ := by
    by_cases h : ρ = 1
    · subst ρ
      rw [riemann_zeta_order_one]
      simp
    · have ha : AnalyticAt ℂ riemannZeta ρ := analyticOn_riemannZeta ρ (by simpa using h)
      have hfin := riemann_zeta_analytic_order_finite h
      have ho : meromorphicOrderAt riemannZeta ρ =
          ((analyticOrderNatAt riemannZeta ρ : ℕ) : WithTop ℤ) := by
        rw [ha.meromorphicOrderAt_eq, ← Nat.cast_analyticOrderNatAt hfin]
        simp
      rw [ho]
      simp
  by_cases hz : meromorphicOrderAt riemannZeta ρ = 0
  · have hneg : ((-1 : ℤ) : WithTop ℤ) ≤ ((0 : ℤ) : WithTop ℤ) := by exact_mod_cast (show (-1 : ℤ) ≤ 0 by omega)
    exact le_trans (by simpa using hneg) (meromorphicOrderAt_logDeriv_nonneg hm hz)
  · rw [meromorphicOrderAt_logDeriv_eq_neg_one hm hz hf]

/-- The ordinary Perron integrand has no poles of order greater than one. -/
theorem ordinary_perron_simple_poles (x : ℕ) (hx : 0 < x) :
    HasSimplePolesOn (fun s : ℂ => logDeriv riemannZeta s * (-((x : ℂ)^s / s))) Set.univ := by
  intro ρ _
  have hxC : (x : ℂ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hx
  have hp (z : ℂ) : AnalyticAt ℂ (fun s : ℂ => (x : ℂ)^s) z := by
    simp_rw [Complex.cpow_def_of_ne_zero hxC]
    fun_prop
  by_cases hρ : ρ = 0
  · subst ρ
    have hg : AnalyticAt ℂ (fun s : ℂ => logDeriv riemannZeta s * (-((x : ℂ)^s))) 0 :=
      riemann_zeta_log_derivative_analytic_at_zero.mul (hp 0).neg
    have hi : MeromorphicAt (fun s : ℂ => s⁻¹) 0 := by fun_prop
    have heq : (fun s : ℂ => logDeriv riemannZeta s * (-((x : ℂ)^s / s))) =
        (fun s : ℂ => logDeriv riemannZeta s * (-((x : ℂ)^s))) * (fun s : ℂ => s⁻¹) := by
      funext s
      simp only [Pi.mul_apply, div_eq_mul_inv]
      ring
    have hinv : meromorphicOrderAt (fun s : ℂ => s⁻¹) 0 = (-1 : WithTop ℤ) := by
      change meromorphicOrderAt ((id : ℂ → ℂ)⁻¹) 0 = _
      rw [meromorphicOrderAt_inv, meromorphicOrderAt_id]
    rw [heq, meromorphicOrderAt_mul hg.meromorphicAt hi, hinv]
    have h := add_le_add_right hg.meromorphicOrderAt_nonneg (-1 : WithTop ℤ)
    simpa [add_comm] using h
  · have hm : MeromorphicAt riemannZeta ρ := by
      by_cases h : ρ = 1
      · subst ρ
        exact riemann_zeta_meromorphic_at_one
      · exact (analyticOn_riemannZeta ρ (by simpa using h)).meromorphicAt
    have hl : MeromorphicAt (logDeriv riemannZeta) ρ := by
      unfold logDeriv
      exact hm.deriv.div hm
    have hk : AnalyticAt ℂ (fun s : ℂ => -((x : ℂ)^s / s)) ρ :=
      ((hp ρ).div analyticAt_id hρ).neg
    change (-1 : WithTop ℤ) ≤ meromorphicOrderAt
      ((logDeriv riemannZeta) * (fun s : ℂ => -((x : ℂ)^s / s))) ρ
    rw [meromorphicOrderAt_mul hl hk.meromorphicAt]
    have h := add_le_add (riemann_zeta_log_derivative_order_ge_neg_one ρ) hk.meromorphicOrderAt_nonneg
    simpa using h

#print axioms riemann_zeta_log_derivative_order_ge_neg_one
#print axioms ordinary_perron_simple_poles
end PrimeShifts
