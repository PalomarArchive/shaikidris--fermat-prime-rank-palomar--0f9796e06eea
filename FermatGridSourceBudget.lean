module
public import FermatShiftedGrid
@[expose] public section
namespace FermatRank
open Finset Real
open scoped Classical

/-- The shifted grid stays in the source theorem's intended length range,
except for at most one spacing above its upper endpoint. -/
theorem shifted_grid_upper (lo hi step t : ℕ) (hlo : lo ≤ hi)
    (ht : t ∈ shiftedLengthGrid lo hi step) : t ≤ hi+step := by
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp ht
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp ha
  have hk' : k ≤ (hi-lo)/step+1 := by
    have := Finset.mem_range.mp hk
    omega
  have hdiv := Nat.div_mul_le_self (hi-lo) step
  have hprod : k*step ≤ ((hi-lo)/step+1)*step := Nat.mul_le_mul_right step hk'
  simp only [Nat.add_mul, Nat.one_mul] at hprod
  omega

/-- A uniform fixed-grid exception bound pays only for the number of grid
lengths, while the source range and spacing requirements remain explicit. -/
theorem shifted_grid_controls_variable_windows_of_uniform_bound
    (P : Finset ℕ) (p target : ℕ → ℕ) (lo hi step : ℕ) (hstep : 0 < step)
    (δ : ℝ) (τ : ℕ → ℝ) (B : ℕ)
    (hlog : ∀ i ∈ P, 0 < Real.log (p i))
    (htarget : ∀ i ∈ P, lo ≤ target i ∧ target i ≤ hi)
    (hbudget : ∀ i ∈ P, δ+(step:ℝ)/Real.log (p i) ≤ τ i)
    (hsource : ∀ t ∈ shiftedLengthGrid lo hi step,
      (P.filter fun i => δ < |primeWindowCount (p i) t - (t:ℝ)/Real.log (p i)|).card ≤ B) :
    ((P.filter fun i => τ i < |primeWindowCount (p i) (target i) -
      (target i:ℝ)/Real.log (p i)|).card) ≤ ((hi-lo)/step+2)*B := by
  calc
    _ ≤ ∑ t ∈ shiftedLengthGrid lo hi step,
      (P.filter fun i => δ < |primeWindowCount (p i) t - (t:ℝ)/Real.log (p i)|).card :=
        shifted_grid_controls_variable_windows P p target lo hi step hstep δ τ hlog htarget hbudget
    _ ≤ ∑ _t ∈ shiftedLengthGrid lo hi step, B := by
      exact Finset.sum_le_sum hsource
    _ = (shiftedLengthGrid lo hi step).card*B := by simp
    _ ≤ ((hi-lo)/step+2)*B := Nat.mul_le_mul_right B (shifted_grid_card_le lo hi step)

#print axioms shifted_grid_upper
#print axioms shifted_grid_controls_variable_windows_of_uniform_bound
end FermatRank
