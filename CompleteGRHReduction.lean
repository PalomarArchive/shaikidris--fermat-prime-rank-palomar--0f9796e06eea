module
public import CompleteNonprincipalGRH
@[expose] public section

/-!
# The remaining untwisted Chebyshev estimate

After applying GRH to all nonprincipal characters, the only remaining
weighted estimate is for the ordinary von Mangoldt sum. We keep that
estimate an explicit hypothesis, including its uniform constant.
-/

namespace PrimeShifts
open Real Filter Finset
open scoped Classical

def OrdinaryChebyshevSqrtEstimate : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x : ℕ in atTop,
    |Chebyshev.psi x - (x:ℝ)| ≤ C * √(x:ℝ) * log (x:ℝ)^2

theorem mangoldtTwist_principal_one (x : ℕ) :
    mangoldtTwist (1 : DirichletCharacter ℂ 1) x = (Chebyshev.psi x : ℂ) := by
  unfold mangoldtTwist Chebyshev.psi
  rw [Nat.floor_natCast, Complex.ofReal_sum]
  refine sum_congr rfl fun n _ => ?_
  have hu : IsUnit (n : ZMod 1) := (ZMod.isUnit_iff_coprime n 1).mpr (Nat.coprime_one_right _)
  rw [MulChar.one_apply hu, mul_one]

theorem completeWeighted_of_grh_ordinary (hg : DirichletGRH)
    (hψ : OrdinaryChebyshevSqrtEstimate) : CompletePrimitiveMangoldtEstimate := by
  obtain ⟨B,hB,he⟩ := primitive_nonprincipal_mangoldt_grh hg
  obtain ⟨C,hC,hψ⟩ := hψ
  refine ⟨B+C,by positivity,?_⟩
  filter_upwards [he,hψ] with x hnp hx
  intro d hd hd' χ hp
  let : NeZero d := ⟨hd.ne'⟩
  by_cases hn : χ = 1
  · subst χ
    rw [DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_one] at hp
    subst d
    rw [ite_eq_left rfl, mangoldtTwist_principal_one, ← Complex.ofReal_natCast,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact hx.trans (by gcongr; linarith)
  · rw [ite_eq_right hn, sub_zero]
    exact (hnp d hd hd' χ hp hn).trans (by gcongr; linarith)

theorem completeProgressionEstimate_of_grh_ordinary (hg : DirichletGRH)
    (hψ : OrdinaryChebyshevSqrtEstimate) : CompleteProgressionEstimate :=
  completeProgressionEstimate_of_mangoldt (completeWeighted_of_grh_ordinary hg hψ)

theorem complete_cover_of_grh_ordinary (hg : DirichletGRH)
    (hψ : OrdinaryChebyshevSqrtEstimate)
    (η : ℝ) (hη : 0 < η) :
    ∀ᶠ X : ℝ in atTop, ∀ w : ℕ, LargestCoverPrimorial X w →
      ∀ Y : ℝ, ((completeMultiplier X*w:ℕ):ℝ) ≤ Y → Y ≤ X →
        ∃ H : Finset ℤ, AdmissibleShifts ((completeMultiplier X*w:ℕ):ℝ) H ∧
          (H.card:ℝ) ≤ (exp (-eulerMascheroniConstant) + η) * (log X)^2 / log (log X) ∧
          (∀ n ∈ Ioc ⌊X⌋₊ ⌊X+Y⌋₊, n.Coprime w →
            ∃ h ∈ H, ∃ q ∈ primesInBlock X Y, (n:ℤ)+h = q) ∧
          coveredPrimesInBlock X Y H = primesInBlock X Y :=
  complete_cover_from_progressions (completeProgressionEstimate_of_grh_ordinary hg hψ) η hη

theorem complete_power_cover_of_grh_ordinary (hg : DirichletGRH)
    (hψ : OrdinaryChebyshevSqrtEstimate)
    (θ η : ℝ) (hθ : 1/2 < θ) (hθ1 : θ ≤ 1) (hη : 0 < η) :
    ∀ᶠ X : ℝ in atTop, ∀ w : ℕ, LargestCoverPrimorial X w →
      ∃ H : Finset ℤ, AdmissibleShifts ((completeMultiplier X*w:ℕ):ℝ) H ∧
        (H.card:ℝ) ≤ (exp (-eulerMascheroniConstant) + η) * (log X)^2 / log (log X) ∧
        coveredPrimesInBlock X (X^θ) H = primesInBlock X (X^θ) :=
  complete_power_cover_from_progressions (completeProgressionEstimate_of_grh_ordinary hg hψ) θ η hθ hθ1 hη

end PrimeShifts
