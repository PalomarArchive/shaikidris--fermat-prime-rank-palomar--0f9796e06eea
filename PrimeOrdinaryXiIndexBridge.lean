module
public import PrimeOrdinaryXiLocalCount
public import PrimeOrdinaryZeroResidue
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne

@[expose] public section

namespace PrimeShifts
open Complex Filter
open scoped Topology

/-- Every ordinary zeta zero in the critical strip is represented by an
xi divisor index, retaining at least one copy regardless of multiplicity. -/
theorem exists_xi_index_of_critical_zeta_zero {ρ : ℂ}
    (hz : riemannZeta ρ = 0) (hlo : 0 < ρ.re) (hhi : ρ.re < 1) :
    ∃ p : RiemannXiDivisorZeroIndex, riemannXiDivisorZeroValue p = ρ := by
  have hρ0 : ρ ≠ 0 := by
    intro h
    rw [h] at hlo
    norm_num at hlo
  have hρ1 : ρ ≠ 1 := by
    intro h
    rw [h] at hhi
    norm_num at hhi
  have hGamma : Gammaℝ ρ ≠ 0 := by
    intro h
    obtain ⟨n,hn⟩ := Gammaℝ_eq_zero_iff.mp h
    have hren : ρ.re ≤ 0 := by rw [hn]; simp
    linarith
  have hcompleted : completedRiemannZeta ρ = 0 := by
    have h := riemannZeta_def_of_ne_zero hρ0
    rw [hz] at h
    exact (div_eq_zero_iff.mp h.symm).resolve_right hGamma
  have hxi : riemannXi ρ = 0 := by
    rw [riemannXi_eq_mul_completedRiemannZeta hρ0 hρ1, hcompleted]
    ring
  have ha : AnalyticAt ℂ riemannXi ρ := differentiable_riemannXi.analyticAt ρ
  have hfin : analyticOrderAt riemannXi ρ ≠ ⊤ := by
    intro htop
    have hevent : riemannXi =ᶠ[𝓝 ρ] (0 : ℂ → ℂ) := by
      change ∀ᶠ z in 𝓝 ρ, riemannXi z = 0
      exact analyticOrderAt_eq_top.mp htop
    have hAnalytic : AnalyticOnNhd ℂ riemannXi Set.univ := by
      intro z _
      exact differentiable_riemannXi.analyticAt z
    have hzero := hAnalytic.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_univ (Set.mem_univ ρ) hevent
    have hzero0 : riemannXi 0 = 0 := by simpa using hzero (Set.mem_univ (0:ℂ))
    rw [riemannXi_zero] at hzero0
    norm_num at hzero0
  have hne : analyticOrderAt riemannXi ρ ≠ 0 := ha.analyticOrderAt_ne_zero.mpr hxi
  have hnat : analyticOrderNatAt riemannXi ρ ≠ 0 := by
    intro hzero
    have hc := Nat.cast_analyticOrderNatAt hfin
    rw [hzero, Nat.cast_zero] at hc
    exact hne hc.symm
  have hcard := Complex.Hadamard.divisorZeroIndex₀_fiberFinset_card_eq_analyticOrderNatAt
    differentiable_riemannXi hρ0
  have hpos : 0 < (Complex.Hadamard.divisorZeroIndex₀_fiberFinset (f := riemannXi) ρ).card := by
    rw [hcard]
    exact Nat.pos_of_ne_zero hnat
  obtain ⟨p,hp⟩ := Finset.card_pos.mp hpos
  exact ⟨p, (Complex.Hadamard.mem_divisorZeroIndex₀_fiberFinset riemannXi ρ p).mp hp⟩

#print axioms exists_xi_index_of_critical_zeta_zero
end PrimeShifts
