module
public import CompletePrimitiveCharacters
public import CompleteShiftAsymptotic
@[expose] public section

/-!
# Complete lists from primitive character sums

The hypothesis is uniform over all primitive conductors dividing the
chosen growing primorial. It includes conductor one for the untwisted
prime number theorem. No bound for imprimitive sums is assumed.
-/

namespace PrimeShifts
open Finset Real Filter
open scoped Topology

def CompletePrimitivePrimeEstimate : Prop :=
  ∃ B C : ℝ, 0 ≤ C ∧ ∀ᶠ X : ℝ in atTop, ∀ w : ℕ, LargestCoverPrimorial X w →
    ∀ d : ℕ, d ∣ w → ∀ ψ : DirichletCharacter ℂ d, ψ.IsPrimitive →
    ∀ z : ℝ, X ≤ z → z ≤ 2*X →
      ‖primeTwistError ψ ⌊z⌋₊ (B + ∫ t in (2:ℝ)..z, 1 / log t)‖ ≤ C * √X * log X

theorem completeProgressionEstimate_of_primitive
    (hp : CompletePrimitivePrimeEstimate) : CompleteProgressionEstimate := by
  obtain ⟨B,C,hC,he⟩ := hp
  have hA : Tendsto (fun X : ℝ => log (log X)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_log_atTop
  refine ⟨B,C+2,by positivity,?_⟩
  filter_upwards [he, hA.eventually (eventually_ge_atTop 2),
    tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    eventually_gt_atTop (1:ℝ)] with X hX hA' hL hx
  intro w hw n hn z hz hz'
  have hw0 : 0 < w := by
    obtain ⟨k,hk⟩ := hw.1
    rw [hk]
    exact primorial_pos _
  let : NeZero w := ⟨hw0.ne'⟩
  have hx0 : 0 < X := by linarith
  have hsize : (w:ℝ) ≤ √X * log X := by
    refine hw.2.1.trans ?_
    calc
      _ ≤ exp (log X / 2) :=
        exp_le_exp.mpr (div_le_div_of_nonneg_left (by linarith) (by norm_num) hA')
      _ = √X := by rw [← log_sqrt hx0.le, exp_log (by positivity)]
      _ ≤ √X * log X := le_mul_of_one_le_right (sqrt_nonneg _) hL
  unfold progressionMain
  refine (primeClassPrefix_error_of_primitive hn _ _ (C * √X * log X)
    (fun d hd ψ hψ => hX w hw d hd ψ hψ z hz hz')).trans ?_
  linarith only [hsize]

/-- Complete signed cover at all admissible lengths under the uniform
primitive-character input, with both endpoints in the given interval. -/
theorem complete_cover_from_primitive (hp : CompletePrimitivePrimeEstimate)
    (η : ℝ) (hη : 0 < η) :
    ∀ᶠ X : ℝ in atTop, ∀ w : ℕ, LargestCoverPrimorial X w →
      ∀ Y : ℝ, ((completeMultiplier X*w:ℕ):ℝ) ≤ Y → Y ≤ X →
        ∃ H : Finset ℤ, AdmissibleShifts ((completeMultiplier X*w:ℕ):ℝ) H ∧
          (H.card:ℝ) ≤ (exp (-eulerMascheroniConstant) + η) * (log X)^2 / log (log X) ∧
          (∀ n ∈ Ioc ⌊X⌋₊ ⌊X+Y⌋₊, n.Coprime w →
            ∃ h ∈ H, ∃ q ∈ primesInBlock X Y, (n:ℤ)+h = q) ∧
          coveredPrimesInBlock X Y H = primesInBlock X Y :=
  complete_cover_from_progressions (completeProgressionEstimate_of_primitive hp) η hη

theorem complete_power_cover_from_primitive (hp : CompletePrimitivePrimeEstimate)
    (θ η : ℝ) (hθ : 1/2 < θ) (hθ1 : θ ≤ 1) (hη : 0 < η) :
    ∀ᶠ X : ℝ in atTop, ∀ w : ℕ, LargestCoverPrimorial X w →
      ∃ H : Finset ℤ, AdmissibleShifts ((completeMultiplier X*w:ℕ):ℝ) H ∧
        (H.card:ℝ) ≤ (exp (-eulerMascheroniConstant) + η) * (log X)^2 / log (log X) ∧
        coveredPrimesInBlock X (X^θ) H = primesInBlock X (X^θ) :=
  complete_power_cover_from_progressions (completeProgressionEstimate_of_primitive hp) θ η hθ hθ1 hη

end PrimeShifts
