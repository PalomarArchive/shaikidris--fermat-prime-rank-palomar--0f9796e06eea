module
public import FermatGridUnion
@[expose] public section
namespace FermatRank
open Finset Real
open scoped Classical

/-- A uniform integer grid reaching one step beyond a finite length cap. -/
def uniformLengthGrid (N step : ℕ) : Finset ℕ :=
  (Finset.range (N/step+2)).image (fun k => k*step)

/-- Every length up to the cap is bracketed by two grid points one step apart. -/
theorem uniform_length_grid_brackets (N step t : ℕ)
    (hstep : 0 < step) (ht : t ≤ N) :
    ∃ a ∈ uniformLengthGrid N step, ∃ b ∈ uniformLengthGrid N step,
      a ≤ t ∧ t ≤ b ∧ (b:ℝ)-(a:ℝ) ≤ step := by
  let k := t/step
  let a := k*step
  let b := (k+1)*step
  have hk : k ≤ N/step := Nat.div_le_div_right ht
  have ha : a ≤ t := Nat.div_mul_le_self t step
  have hb : t ≤ b := by
    have hmod := Nat.mod_lt t hstep
    have hdecomp := Nat.div_add_mod t step
    dsimp [a,b,k] at *
    nlinarith
  have hgap : b = a+step := by dsimp [a,b]; ring
  have hab : a ≤ b := by omega
  have haG : a ∈ uniformLengthGrid N step := by
    apply Finset.mem_image.mpr
    refine ⟨k,Finset.mem_range.mpr (by omega),rfl⟩
  have hbG : b ∈ uniformLengthGrid N step := by
    apply Finset.mem_image.mpr
    refine ⟨k+1,Finset.mem_range.mpr (by omega),rfl⟩
  refine ⟨a,haG,b,hbG,ha,hb,?_⟩
  have hcast : (b:ℝ) = (a:ℝ)+(step:ℝ) := by exact_mod_cast hgap
  linarith

/-- The grid uses at most floor(N/step)+2 lengths. -/
theorem uniform_length_grid_card_le (N step : ℕ) :
    (uniformLengthGrid N step).card ≤ N/step+2 := by
  exact (Finset.card_image_le).trans (by simp)

/-- The concrete uniform grid reduces variable-window exceptions to the
sum of exceptions at at most floor(N/step)+2 fixed lengths. -/
theorem uniform_grid_controls_variable_windows
    (P : Finset ℕ) (p target : ℕ → ℕ) (N step : ℕ) (hstep : 0 < step)
    (δ : ℝ) (τ : ℕ → ℝ)
    (hlog : ∀ i ∈ P, 0 < Real.log (p i))
    (htarget : ∀ i ∈ P, target i ≤ N)
    (hbudget : ∀ i ∈ P, δ+(step:ℝ)/Real.log (p i) ≤ τ i) :
    ((P.filter fun i => τ i < |primeWindowCount (p i) (target i) -
      (target i:ℝ)/Real.log (p i)|).card) ≤
    ∑ t ∈ uniformLengthGrid N step,
      (P.filter fun i => δ < |primeWindowCount (p i) t - (t:ℝ)/Real.log (p i)|).card := by
  apply variable_prime_windows_bad_card_le_grid_sum P (uniformLengthGrid N step) p target δ step τ hlog
  · intro i hi
    exact uniform_length_grid_brackets N step (target i) hstep (htarget i hi)
  · exact hbudget

#print axioms uniform_length_grid_brackets
#print axioms uniform_length_grid_card_le
#print axioms uniform_grid_controls_variable_windows
end FermatRank
