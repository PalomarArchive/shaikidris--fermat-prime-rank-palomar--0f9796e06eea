module
public import PrimeOrdinaryZeroIndex
public import PrimeOrdinaryZeroResidue

@[expose] public section

namespace PrimeShifts
open Finset
open scoped Classical

/-- The nonzero divisor index of the entire removable pole factor. -/
abbrev OrdinaryZeroIndex :=
  Complex.Hadamard.divisorZeroIndex₀ Complex.zetaTimesSMinusOne_entire (Set.univ : Set ℂ)

/-- Multiplicity-indexed zeros in the open critical strip and height window. -/
def ordinaryCriticalZeroSet (T : ℝ) : Set OrdinaryZeroIndex :=
  {p | 0 < (Complex.Hadamard.divisorZeroIndex₀_val p).re ∧
    (Complex.Hadamard.divisorZeroIndex₀_val p).re < 1 ∧
    |(Complex.Hadamard.divisorZeroIndex₀_val p).im| < T}

theorem ordinaryCriticalZeroSet_finite (T : ℝ) : (ordinaryCriticalZeroSet T).Finite := by
  apply (Complex.Hadamard.divisorZeroIndex₀_norm_le_finite
    (f := Complex.zetaTimesSMinusOne_entire)
    (U := (Set.univ : Set ℂ)) (B := |T| + 2) (by simp)).subset
  intro p hp
  rcases hp with ⟨hpRePos, hpReLt, hpIm⟩
  have hTPos : 0 < T := (abs_nonneg _).trans_lt hpIm
  have hpReAbs : |(Complex.Hadamard.divisorZeroIndex₀_val p).re| ≤ 1 := by
    rw [abs_of_pos hpRePos]
    exact hpReLt.le
  have hpImAbs : |(Complex.Hadamard.divisorZeroIndex₀_val p).im| ≤ |T| := by
    rw [abs_of_pos hTPos]
    exact hpIm.le
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith)

noncomputable def ordinaryCriticalZeroIndices (T : ℝ) : Finset OrdinaryZeroIndex :=
  (ordinaryCriticalZeroSet_finite T).toFinset

noncomputable def ordinaryCriticalZeroValues (T : ℝ) : Finset ℂ :=
  (ordinaryCriticalZeroIndices T).image Complex.Hadamard.divisorZeroIndex₀_val

@[simp] theorem mem_ordinaryCriticalZeroIndices {T : ℝ} {p : OrdinaryZeroIndex} :
    p ∈ ordinaryCriticalZeroIndices T ↔
      0 < (Complex.Hadamard.divisorZeroIndex₀_val p).re ∧
      (Complex.Hadamard.divisorZeroIndex₀_val p).re < 1 ∧
      |(Complex.Hadamard.divisorZeroIndex₀_val p).im| < T := by
  simp [ordinaryCriticalZeroIndices, ordinaryCriticalZeroSet]

/-- Each value's fiber in the truncated index contains exactly its full zeta
multiplicity. -/
theorem ordinary_critical_zero_fiber_card {T : ℝ} {ρ : ℂ}
    (hρ : ρ ∈ ordinaryCriticalZeroValues T) :
    ((ordinaryCriticalZeroIndices T).filter fun p =>
      Complex.Hadamard.divisorZeroIndex₀_val p = ρ).card =
      analyticOrderNatAt riemannZeta ρ := by
  obtain ⟨p,hp,hpval⟩ := Finset.mem_image.mp hρ
  have hpstrip := mem_ordinaryCriticalZeroIndices.mp hp
  have hstrip : 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| < T := by simpa [hpval] using hpstrip
  have hρ0 : ρ ≠ 0 := by
    intro h
    rw [h] at hstrip
    norm_num at hstrip
  have hρ1 : ρ ≠ 1 := by
    intro h
    rw [h] at hstrip
    norm_num at hstrip
  have hfiber :
      (ordinaryCriticalZeroIndices T).filter (fun p =>
          Complex.Hadamard.divisorZeroIndex₀_val p = ρ) =
        Complex.Hadamard.divisorZeroIndex₀_fiberFinset
          (f := Complex.zetaTimesSMinusOne_entire) ρ := by
    apply Finset.ext
    intro p
    rw [Finset.mem_filter, mem_ordinaryCriticalZeroIndices,
      Complex.Hadamard.mem_divisorZeroIndex₀_fiberFinset]
    constructor
    · intro h
      exact h.2
    · intro hpval'
      exact ⟨by simpa [hpval'] using hstrip, hpval'⟩
  rw [hfiber]
  exact pole_factor_zero_fiber_card hρ0 hρ1

/-- The values of the finite index are exactly the ordinary zeta zeros in
the stated critical strip and height range. -/
theorem mem_ordinaryCriticalZeroValues_iff {T : ℝ} {ρ : ℂ} :
    ρ ∈ ordinaryCriticalZeroValues T ↔
      riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| < T := by
  constructor
  · intro hρ
    obtain ⟨p,hp,hval⟩ := Finset.mem_image.mp hρ
    have hpstrip := mem_ordinaryCriticalZeroIndices.mp hp
    have hstrip : 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| < T := by simpa [hval] using hpstrip
    have hpositive : 0 < ((ordinaryCriticalZeroIndices T).filter fun p =>
        Complex.Hadamard.divisorZeroIndex₀_val p = ρ).card := by
      apply Finset.card_pos.mpr
      exact ⟨p, Finset.mem_filter.mpr ⟨hp,hval⟩⟩
    rw [ordinary_critical_zero_fiber_card hρ] at hpositive
    exact ⟨apply_eq_zero_of_analyticOrderNatAt_ne_zero (by omega), hstrip⟩
  · rintro ⟨hz,hρpos,hρlt,hρT⟩
    have hρ0 : ρ ≠ 0 := by
      intro h
      rw [h] at hρpos
      norm_num at hρpos
    have hρ1 : ρ ≠ 1 := by
      intro h
      rw [h] at hρlt
      norm_num at hρlt
    have ha : AnalyticAt ℂ riemannZeta ρ := analyticOn_riemannZeta ρ (by simpa using hρ1)
    have hne : analyticOrderAt riemannZeta ρ ≠ 0 := ha.analyticOrderAt_ne_zero.mpr hz
    have hfinite := riemann_zeta_analytic_order_finite hρ1
    have hnat : analyticOrderNatAt riemannZeta ρ ≠ 0 := by
      intro hzero
      have hc := Nat.cast_analyticOrderNatAt hfinite
      rw [hzero, Nat.cast_zero] at hc
      exact hne hc.symm
    have hcard := pole_factor_zero_fiber_card hρ0 hρ1
    have hfpos : 0 < (Complex.Hadamard.divisorZeroIndex₀_fiberFinset
        (f := Complex.zetaTimesSMinusOne_entire) ρ).card := by
      rw [hcard]
      exact Nat.pos_of_ne_zero hnat
    obtain ⟨p,hp⟩ := Finset.card_pos.mp hfpos
    have hval := (Complex.Hadamard.mem_divisorZeroIndex₀_fiberFinset Complex.zetaTimesSMinusOne_entire ρ p).mp hp
    apply Finset.mem_image.mpr
    refine ⟨p, ?_, hval⟩
    apply mem_ordinaryCriticalZeroIndices.mpr
    simpa [hval] using And.intro hρpos (And.intro hρlt hρT)

/-- Summing residues over distinct critical-strip values counts each zero
with its analytic multiplicity. -/
theorem ordinary_critical_residue_sum (x : ℕ) (hx : 0 < x) (T : ℝ) :
    (∑ ρ ∈ ordinaryCriticalZeroValues T,
      residue (fun s : ℂ => logDeriv riemannZeta s * (-((x : ℂ)^s / s))) ρ) =
      -(∑ p ∈ ordinaryCriticalZeroIndices T,
        (x : ℂ)^(Complex.Hadamard.divisorZeroIndex₀_val p) /
          Complex.Hadamard.divisorZeroIndex₀_val p) := by
  let indices := ordinaryCriticalZeroIndices T
  let values := ordinaryCriticalZeroValues T
  let term : ℂ → ℂ := fun ρ => (x : ℂ)^ρ / ρ
  have hmaps : ∀ p, p ∈ indices → Complex.Hadamard.divisorZeroIndex₀_val p ∈ values := by
    intro p hp
    exact Finset.mem_image.mpr ⟨p,hp,rfl⟩
  have hfiberterm : ∀ ρ, ρ ∈ values →
      ∑ p ∈ indices with Complex.Hadamard.divisorZeroIndex₀_val p = ρ,
        term (Complex.Hadamard.divisorZeroIndex₀_val p) =
      (analyticOrderNatAt riemannZeta ρ : ℂ) * term ρ := by
    intro ρ hρ
    calc
      _ = ∑ _p ∈ indices.filter (fun p => Complex.Hadamard.divisorZeroIndex₀_val p = ρ), term ρ := by
        apply Finset.sum_congr rfl
        intro p hp
        rw [(Finset.mem_filter.mp hp).2]
      _ = ((indices.filter fun p => Complex.Hadamard.divisorZeroIndex₀_val p = ρ).card : ℂ) * term ρ := by simp
      _ = (analyticOrderNatAt riemannZeta ρ : ℂ) * term ρ := by
        rw [ordinary_critical_zero_fiber_card hρ]
  have hgroup :
      (∑ ρ ∈ values, (analyticOrderNatAt riemannZeta ρ : ℂ) * term ρ) =
      ∑ p ∈ indices, term (Complex.Hadamard.divisorZeroIndex₀_val p) := by
    calc
      _ = ∑ ρ ∈ values, ∑ p ∈ indices with Complex.Hadamard.divisorZeroIndex₀_val p = ρ,
            term (Complex.Hadamard.divisorZeroIndex₀_val p) := by
        apply Finset.sum_congr rfl
        intro ρ hρ
        exact (hfiberterm ρ hρ).symm
      _ = _ := Finset.sum_fiberwise_of_maps_to hmaps (fun p => term (Complex.Hadamard.divisorZeroIndex₀_val p))
  change (∑ ρ ∈ values, residue _ ρ) = -(∑ p ∈ indices, term (Complex.Hadamard.divisorZeroIndex₀_val p))
  calc
    _ = ∑ ρ ∈ values, -((analyticOrderNatAt riemannZeta ρ : ℕ) : ℂ) * term ρ := by
      apply Finset.sum_congr rfl
      intro ρ hρ
      obtain ⟨p,hp,hpval⟩ := Finset.mem_image.mp hρ
      have hpstrip := mem_ordinaryCriticalZeroIndices.mp hp
      have hρ0 : ρ ≠ 0 := by
        intro h
        have hz := Complex.Hadamard.divisorZeroIndex₀_val_ne_zero p
        exact hz (hpval.trans h)
      have hρ1 : ρ ≠ 1 := by
        intro h
        have := hpstrip.2.1
        rw [hpval,h] at this
        norm_num at this
      simpa [term] using ordinary_perron_residue_away_pole x hx hρ0 hρ1
    _ = -(∑ ρ ∈ values, (analyticOrderNatAt riemannZeta ρ : ℂ) * term ρ) := by simp
    _ = _ := by rw [hgroup]

#print axioms ordinaryCriticalZeroSet_finite
#print axioms ordinary_critical_zero_fiber_card
#print axioms mem_ordinaryCriticalZeroValues_iff
#print axioms ordinary_critical_residue_sum
end PrimeShifts
