module
public import FermatGridBracketing
@[expose] public section
namespace FermatRank
open Finset Real
open scoped Classical

/-- A bad variable-length prime window must be bad at some fixed grid
length. Thus its exceptional set is bounded by the sum of fixed-length
exceptional-set sizes. The grid coverage and endpoint errors are explicit. -/
theorem variable_prime_windows_bad_card_le_grid_sum
    (P G : Finset ℕ) (p target : ℕ → ℕ) (δ s : ℝ) (τ : ℕ → ℝ)
    (hlog : ∀ i ∈ P, 0 < Real.log (p i))
    (hcover : ∀ i ∈ P, ∃ a ∈ G, ∃ b ∈ G,
      a ≤ target i ∧ target i ≤ b ∧ (b:ℝ)-(a:ℝ) ≤ s)
    (hbudget : ∀ i ∈ P, δ+s/Real.log (p i) ≤ τ i) :
    ((P.filter fun i => τ i < |primeWindowCount (p i) (target i) -
      (target i:ℝ)/Real.log (p i)|).card) ≤
    ∑ t ∈ G, (P.filter fun i => δ < |primeWindowCount (p i) t - (t:ℝ)/Real.log (p i)|).card := by
  classical
  let B := P.filter fun i => τ i < |primeWindowCount (p i) (target i) -
    (target i:ℝ)/Real.log (p i)|
  let E := fun t => P.filter fun i => δ < |primeWindowCount (p i) t - (t:ℝ)/Real.log (p i)|
  have hsub : B ⊆ G.biUnion E := by
    intro i hi
    obtain ⟨hiP,hibad⟩ := Finset.mem_filter.mp hi
    obtain ⟨a,haG,b,hbG,hat,htb,hspan⟩ := hcover i hiP
    by_contra hnot
    have hgood (u : ℕ) (hu : u ∈ G) :
        |primeWindowCount (p i) u - (u:ℝ)/Real.log (p i)| ≤ δ := by
      by_contra hnotgood
      have hbad : δ < |primeWindowCount (p i) u - (u:ℝ)/Real.log (p i)| := lt_of_not_ge hnotgood
      apply hnot
      exact Finset.mem_biUnion.mpr ⟨u,hu,Finset.mem_filter.mpr ⟨hiP,hbad⟩⟩
    have hmid := prime_window_grid_bracket (p i) a (target i) b δ s
      (hlog i hiP) hat htb hspan (hgood a haG) (hgood b hbG)
    exact (not_le_of_gt hibad) (hmid.trans (hbudget i hiP))
  exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le

#print axioms variable_prime_windows_bad_card_le_grid_sum
end FermatRank
