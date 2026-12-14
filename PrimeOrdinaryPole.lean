module
public import ShiftPNT.Mathlib.NumberTheory.LSeries.ZetaFiniteOrder
public import PrimeNumberTheoremAnd.RectangleArgumentPrinciple
public import PrimeNumberTheoremAnd.IEANTN.KadiriEq12Foundations
public import BombieriVinogradov.Proof.SiegelWalfisz.ExplicitFormula.Integrand

@[expose] public section

namespace PrimeShifts
open Filter Asymptotics
open scoped Topology

/-- Zeta is meromorphic at one with a simple pole. -/
theorem riemann_zeta_meromorphic_at_one : MeromorphicAt riemannZeta (1 : ℂ) := by
  let g : ℂ → ℂ := Complex.zetaTimesSMinusOne_entire
  have hg : MeromorphicAt g (1 : ℂ) :=
    (Complex.zetaTimesSMinusOne_entire_differentiable.analyticAt (1 : ℂ)).meromorphicAt
  have hlin : MeromorphicAt (fun z : ℂ => z-1) (1 : ℂ) := by fun_prop
  have heq : (fun z : ℂ => g z / (z-1)) =ᶠ[𝓝[≠] (1:ℂ)] riemannZeta := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hz1 : z ≠ 1 := by simpa using hz
    rw [show g z = (z-1)*riemannZeta z from Complex.zetaTimesSMinusOne_entire_eq_mul_riemannZeta hz1]
    field_simp
  exact (hg.div hlin).congr heq

/-- Its order is minus one, which fixes the sign of the logarithmic residue. -/
theorem riemann_zeta_order_one : meromorphicOrderAt riemannZeta (1 : ℂ) = ((-1:ℤ) : WithTop ℤ) := by
  let g : ℂ → ℂ := Complex.zetaTimesSMinusOne_entire
  have hg : AnalyticAt ℂ g (1 : ℂ) :=
    Complex.zetaTimesSMinusOne_entire_differentiable.analyticAt (1 : ℂ)
  have hlin : MeromorphicAt (fun z : ℂ => z-1) (1 : ℂ) := by fun_prop
  have hgo : meromorphicOrderAt g (1 : ℂ) = 0 := by
    rw [hg.meromorphicOrderAt_eq]
    simp [hg.analyticOrderAt_eq_zero.mpr (by simp [g])]
  have heq : (fun z : ℂ => g z / (z-1)) =ᶠ[𝓝[≠] (1:ℂ)] riemannZeta := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hz1 : z ≠ 1 := by simpa using hz
    rw [show g z = (z-1)*riemannZeta z from Complex.zetaTimesSMinusOne_entire_eq_mul_riemannZeta hz1]
    field_simp
  rw [← meromorphicOrderAt_congr heq]
  change meromorphicOrderAt (g / (fun z : ℂ => z-1)) (1 : ℂ) = _
  rw [meromorphicOrderAt_div hg.meromorphicAt hlin, hgo, meromorphicOrderAt_id_sub_const]
  simp

/-- The residue of the zeta Perron integrand at the pole is exactly `x`. -/
theorem ordinary_perron_residue_at_one (x : ℕ) (hx : 0 < x) :
    residue (fun s : ℂ => logDeriv riemannZeta s * (-((x : ℂ)^s / s))) 1 = x := by
  have hxComplex : (x : ℂ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hx
  have hcofactor : ContinuousAt (fun s : ℂ => -((x : ℂ)^s / s)) 1 :=
    ((differentiable_id.const_cpow (Or.inl hxComplex)).continuous.continuousAt.div
      continuousAt_id (by norm_num)).neg
  have hprincipal := logDeriv_sub_principal_isBigO_one_of_meromorphicOrderAt
    riemann_zeta_meromorphic_at_one riemann_zeta_order_one
  have hr := Kadiri.residue_mul_eq_of_sub_principal_isBigO_one hprincipal hcofactor
  simpa using hr

#print axioms riemann_zeta_meromorphic_at_one
#print axioms riemann_zeta_order_one
#print axioms ordinary_perron_residue_at_one
end PrimeShifts
