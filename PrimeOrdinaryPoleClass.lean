module
public import PrimeOrdinaryZeroResidue
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
public import Mathlib.NumberTheory.LSeries.Nonvanishing

@[expose] public section

namespace PrimeShifts
open Complex
open scoped Topology

/-- A zeta zero to the right of -1, other than zero, lies strictly to the
right of the imaginary axis. -/
theorem zeta_zero_re_pos_of_neg_one_lt {ρ : ℂ}
    (hρlo : -1 < ρ.re) (hρ0 : ρ ≠ 0) (hz : riemannZeta ρ = 0) :
    0 < ρ.re := by
  have hGamma : Gammaℝ ρ ≠ 0 := by
    intro hzero
    obtain ⟨n,hn⟩ := Gammaℝ_eq_zero_iff.mp hzero
    cases n with
    | zero =>
      simp only [Nat.cast_zero, mul_zero, neg_zero] at hn
      exact hρ0 hn
    | succ n =>
      have hRe : ρ.re ≤ -2 := by rw [hn]; norm_num [Complex.mul_re]
      linarith
  have hcompleted : completedRiemannZeta ρ = 0 := by
    have h := riemannZeta_def_of_ne_zero hρ0
    rw [hz] at h
    exact (div_eq_zero_iff.mp h.symm).resolve_right hGamma
  by_contra hnot
  have hρle : ρ.re ≤ 0 := le_of_not_gt hnot
  have hmirror0 : 1-ρ ≠ 0 := by
    intro he
    have hρ1 : ρ = 1 := by linear_combination -he
    rw [hρ1] at hρle
    norm_num at hρle
  have hmirror : riemannZeta (1-ρ) = 0 := by
    rw [riemannZeta_def_of_ne_zero hmirror0, completedRiemannZeta_one_sub, hcompleted, zero_div]
  have hmirrorRe : 1 ≤ (1-ρ).re := by simp only [Complex.sub_re, Complex.one_re]; linarith
  exact (riemannZeta_ne_zero_of_one_le_re hmirrorRe) hmirror

/-- Away from zero and one, a pole of the ordinary Perron integrand is a zeta zero. -/
theorem zeta_zero_of_ordinary_perron_pole (x : ℕ) (hx : 0 < x)
    {ρ : ℂ} (hρ0 : ρ ≠ 0) (hρ1 : ρ ≠ 1)
    (hpole : meromorphicOrderAt
      (fun s : ℂ => logDeriv riemannZeta s * (-((x : ℂ)^s / s))) ρ < 0) :
    riemannZeta ρ = 0 := by
  by_contra hne
  have ha : AnalyticAt ℂ riemannZeta ρ := analyticOn_riemannZeta ρ (by simpa using hρ1)
  have hlog : AnalyticAt ℂ (logDeriv riemannZeta) ρ := by
    unfold logDeriv
    exact ha.deriv.div ha hne
  have hxC : (x : ℂ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hx
  have hpow : AnalyticAt ℂ (fun s : ℂ => (x : ℂ)^s) ρ := by
    simp_rw [Complex.cpow_def_of_ne_zero hxC]
    fun_prop
  have hkernel : AnalyticAt ℂ (fun s : ℂ => -((x : ℂ)^s / s)) ρ :=
    (hpow.div (by fun_prop) hρ0).neg
  exact (not_lt_of_ge (hlog.mul hkernel).meromorphicOrderAt_nonneg) hpole

/-- In the half-plane to the right of -1, every nonzero Perron pole is either
the principal pole at one or an ordinary zeta zero in the critical strip. -/
theorem ordinary_perron_pole_classification (x : ℕ) (hx : 0 < x)
    {ρ : ℂ} (hρ0 : ρ ≠ 0) (hρlo : -1 < ρ.re)
    (hpole : meromorphicOrderAt
      (fun s : ℂ => logDeriv riemannZeta s * (-((x : ℂ)^s / s))) ρ < 0) :
    ρ = 1 ∨ (riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1) := by
  by_cases hρ1 : ρ = 1
  · exact Or.inl hρ1
  · have hz := zeta_zero_of_ordinary_perron_pole x hx hρ0 hρ1 hpole
    refine Or.inr ⟨hz,zeta_zero_re_pos_of_neg_one_lt hρlo hρ0 hz,?_⟩
    exact lt_of_not_ge (fun h => (riemannZeta_ne_zero_of_one_le_re h) hz)

#print axioms zeta_zero_re_pos_of_neg_one_lt
#print axioms zeta_zero_of_ordinary_perron_pole
#print axioms ordinary_perron_pole_classification
end PrimeShifts
