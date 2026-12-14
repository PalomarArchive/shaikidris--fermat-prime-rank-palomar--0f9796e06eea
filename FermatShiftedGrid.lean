module
public import FermatFiniteGrid
@[expose] public section
namespace FermatRank
open Finset Real
open scoped Classical

/-- A finite grid of lengths beginning at a positive lower cutoff. -/
def shiftedLengthGrid (lo hi step : ℕ) : Finset ℕ :=
  (uniformLengthGrid (hi-lo) step).image (fun x => lo+x)

theorem shifted_grid_brackets (lo hi step t : ℕ)
    (hstep : 0 < step) (hl : lo ≤ t) (hu : t ≤ hi) :
    ∃ a ∈ shiftedLengthGrid lo hi step, ∃ b ∈ shiftedLengthGrid lo hi step,
      a ≤ t ∧ t ≤ b ∧ (b:ℝ)-(a:ℝ) ≤ step := by
  have ht : t-lo ≤ hi-lo := Nat.sub_le_sub_right hu lo
  obtain ⟨a, ha, b, hb, hat, htb, hgap⟩ :=
    uniform_length_grid_brackets (hi-lo) step (t-lo) hstep ht
  refine ⟨lo+a, Finset.mem_image.mpr ⟨a,ha,rfl⟩,
    lo+b, Finset.mem_image.mpr ⟨b,hb,rfl⟩, ?_, ?_, ?_⟩
  · omega
  · omega
  · push_cast
    linarith

theorem shifted_grid_card_le (lo hi step : ℕ) :
    (shiftedLengthGrid lo hi step).card ≤ (hi-lo)/step+2 := by
  exact Finset.card_image_le.trans (uniform_length_grid_card_le _ _)

theorem shifted_grid_lower (lo hi step t : ℕ)
    (ht : t ∈ shiftedLengthGrid lo hi step) : lo ≤ t := by
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp ht
  omega

theorem shifted_grid_controls_variable_windows
    (P : Finset ℕ) (p target : ℕ → ℕ) (lo hi step : ℕ) (hstep : 0 < step)
    (δ : ℝ) (τ : ℕ → ℝ)
    (hlog : ∀ i ∈ P, 0 < Real.log (p i))
    (htarget : ∀ i ∈ P, lo ≤ target i ∧ target i ≤ hi)
    (hbudget : ∀ i ∈ P, δ+(step:ℝ)/Real.log (p i) ≤ τ i) :
    ((P.filter fun i => τ i < |primeWindowCount (p i) (target i) -
      (target i:ℝ)/Real.log (p i)|).card) ≤
    ∑ t ∈ shiftedLengthGrid lo hi step,
      (P.filter fun i => δ < |primeWindowCount (p i) t - (t:ℝ)/Real.log (p i)|).card := by
  apply variable_prime_windows_bad_card_le_grid_sum P (shiftedLengthGrid lo hi step) p target δ step τ hlog
  · intro i hiP
    exact shifted_grid_brackets lo hi step (target i) hstep (htarget i hiP).1 (htarget i hiP).2
  · exact hbudget

#print axioms shifted_grid_brackets
#print axioms shifted_grid_card_le
#print axioms shifted_grid_lower
#print axioms shifted_grid_controls_variable_windows
end FermatRank
