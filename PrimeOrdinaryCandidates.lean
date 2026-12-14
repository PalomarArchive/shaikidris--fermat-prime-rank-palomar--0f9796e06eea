module
public import PrimeOrdinaryPole
public import PrimeOrdinaryOrigin
public import PrimeOrdinaryPoleClass
public import PrimeOrdinaryZeroSum

@[expose] public section

namespace PrimeShifts
open Finset
open scoped Classical

/-- Possible Perron poles to the right of -1 within a strict height cutoff. -/
noncomputable def ordinaryResidueCandidates (T : ℝ) : Finset ℂ :=
  insert 0 (insert 1 (ordinaryCriticalZeroValues T))

/-- Every pole in the intended left half-plane and height window appears in
the finite candidate list. Boundary avoidance is a separate condition. -/
theorem ordinary_perron_pole_mem_candidates (x : ℕ) (hx : 0 < x)
    (T : ℝ) {ρ : ℂ} (hlo : -1 < ρ.re) (hheight : |ρ.im| < T)
    (hpole : meromorphicOrderAt
      (fun s : ℂ => logDeriv riemannZeta s * (-((x : ℂ)^s / s))) ρ < 0) :
    ρ ∈ ordinaryResidueCandidates T := by
  by_cases hzero : ρ = 0
  · simp [ordinaryResidueCandidates, hzero]
  · rcases ordinary_perron_pole_classification x hx hzero hlo hpole with h1 | ⟨hz,hpos,hlt⟩
    · simp [ordinaryResidueCandidates, h1]
    · have hmem : ρ ∈ ordinaryCriticalZeroValues T :=
        mem_ordinaryCriticalZeroValues_iff.mpr ⟨hz,hpos,hlt,hheight⟩
      simp [ordinaryResidueCandidates, hmem]

/-- The finite candidate residue sum consists of the origin constant, the
principal pole `x`, and the multiplicity-indexed critical-zero sum. -/
theorem ordinary_residue_candidate_sum (x : ℕ) (hx : 0 < x) (T : ℝ) :
    (∑ ρ ∈ ordinaryResidueCandidates T,
      residue (fun s : ℂ => logDeriv riemannZeta s * (-((x : ℂ)^s / s))) ρ) =
      -logDeriv riemannZeta 0 + (x : ℂ) -
        (∑ p ∈ ordinaryCriticalZeroIndices T,
          (x : ℂ)^(Complex.Hadamard.divisorZeroIndex₀_val p) /
            Complex.Hadamard.divisorZeroIndex₀_val p) := by
  have h0 : (0:ℂ) ∉ insert 1 (ordinaryCriticalZeroValues T) := by
    simp [mem_ordinaryCriticalZeroValues_iff]
  have h1 : (1:ℂ) ∉ ordinaryCriticalZeroValues T := by
    simp [mem_ordinaryCriticalZeroValues_iff]
  unfold ordinaryResidueCandidates
  rw [Finset.sum_insert h0, Finset.sum_insert h1,
    ordinary_perron_residue_at_zero x hx,
    ordinary_perron_residue_at_one x hx,
    ordinary_critical_residue_sum x hx]
  ring

#print axioms ordinary_perron_pole_mem_candidates
#print axioms ordinary_residue_candidate_sum
end PrimeShifts
