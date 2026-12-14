module
public import PrimeOrdinaryXiIndexBridge

@[expose] public section

namespace PrimeShifts
open scoped Classical

/-- Distinct ordinary zeta zeros in any unit-height window inherit the
multiplicity-indexed xi zero count. -/
theorem exists_zeta_zero_local_finset_card_le_log :
    ∃ B D : ℝ, 0 < B ∧ 0 < D ∧ ∀ (T : ℝ) (F : Finset ℂ),
      (∀ ρ ∈ F, riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |T - ρ.im| < 1) →
      (F.card : ℝ) ≤ 8 * (B + D * Real.log (|T| + 2)) := by
  obtain ⟨B,D,hB,hD,hcount⟩ := exists_xi_zero_local_finset_card_le_log
  refine ⟨B,D,hB,hD,?_⟩
  intro T F hF
  have hex : ∀ ρ : {z // z ∈ F}, ∃ p : RiemannXiDivisorZeroIndex,
      riemannXiDivisorZeroValue p = ρ.val := by
    intro ρ
    have hρ := hF ρ.val ρ.property
    exact exists_xi_index_of_critical_zeta_zero hρ.1 hρ.2.1 hρ.2.2.1
  let pick : {z // z ∈ F} → RiemannXiDivisorZeroIndex := fun ρ => Classical.choose (hex ρ)
  have hpick : ∀ ρ : {z // z ∈ F}, riemannXiDivisorZeroValue (pick ρ) = ρ.val :=
    fun ρ => Classical.choose_spec (hex ρ)
  have hinj : Function.Injective pick := by
    intro a b hab
    apply Subtype.ext
    calc
      a.val = riemannXiDivisorZeroValue (pick a) := (hpick a).symm
      _ = riemannXiDivisorZeroValue (pick b) := congrArg riemannXiDivisorZeroValue hab
      _ = b.val := hpick b
  let Q : Finset RiemannXiDivisorZeroIndex := F.attach.image pick
  have hcard : Q.card = F.card := by
    dsimp [Q]
    rw [Finset.card_image_of_injective _ hinj]
    simp
  have hQ : ∀ p ∈ Q, |T - (riemannXiDivisorZeroValue p).im| < 1 := by
    intro p hp
    obtain ⟨ρ,hρ,hp⟩ := Finset.mem_image.mp hp
    rw [← hp, hpick]
    exact (hF ρ.val ρ.property).2.2.2
  have hb := hcount T Q hQ
  rw [hcard] at hb
  exact hb

#print axioms exists_zeta_zero_local_finset_card_le_log
end PrimeShifts
