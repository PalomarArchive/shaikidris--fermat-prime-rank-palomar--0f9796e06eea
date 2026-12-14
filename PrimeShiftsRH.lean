module
public import PrimeRHBlockMass
public import CompleteShiftGRH
public import SignedPrimeCoefficient
public import PNTFullAssembly

@[expose] public section

/-! # Theorem 1 on short blocks under ordinary RH -/

namespace PrimeShifts
open Filter Finset Real
open scoped Topology

/-- The prime supply on every real-start block has leading coefficient
one under the ordinary Riemann hypothesis. -/
theorem power_block_normalized_count_rh (h : RiemannHypothesis)
    {θ : ℝ} (hθ : 1/2 < θ) (hθ' : θ ≤ 1) :
    Tendsto (fun X : ℝ => ((primesInBlock X (X^θ)).card:ℝ)*log X/X^θ)
      atTop (𝓝 1) :=
  power_block_normalized_count_of_ordinary (ordinaryChebyshevSqrtEstimate_rh h) hθ hθ'

theorem power_block_lower_count_rh (h : RiemannHypothesis) {θ : ℝ}
    (hθ : 1/2 < θ) (hθ' : θ ≤ 1) :
    ∀ a : ℝ, 0 < a → a < 1 → ∀ᶠ X : ℝ in atTop,
      a * X ^ θ ≤ ((primesInBlock X (X ^ θ)).card : ℝ) * Real.log X := by
  intro a _ ha
  filter_upwards [(power_block_normalized_count_rh h hθ hθ').eventually (lt_mem_nhds ha),
    eventually_gt_atTop (0:ℝ)] with X hb hX
  exact ((lt_div_iff₀ (by positivity : 0 < X^θ)).mp hb).le

theorem short_interval_prime_supply_rh (h : RiemannHypothesis) {θ : ℝ}
    (hθ : 1/2 < θ) (hθ' : θ ≤ 1) : ShortIntervalPrimeSupply θ := by
  refine ⟨1/2,by norm_num,?_⟩
  filter_upwards [power_block_lower_count_rh h hθ hθ' (1/2) (by norm_num) (by norm_num),
    eventually_gt_atTop (1:ℝ)] with X hb hX
  rwa [← mul_div_assoc,div_le_iff₀ (log_pos hX)]

theorem minShiftCover_shortInterval_order_stable_rh (h : RiemannHypothesis)
    (θ c : ℝ) (hθ₁ : 1 / 2 < θ) (hθ₂ : θ ≤ 1) (hc₀ : 0 < c) (hc₁ : c < 1) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ C₁ ≤ C₂ ∧
      ∀ D : ℝ → ℝ,
        (∀ᶠ X : ℝ in Filter.atTop, D X ≤ X ^ θ) →
        Filter.Tendsto (fun X : ℝ => D X / Real.log X) Filter.atTop Filter.atTop →
        ∀ᶠ X : ℝ in Filter.atTop,
          let P := primesInBlock X (X ^ θ)
          let scale := Real.log X / Real.log (Real.log (D X / Real.log X))
          0 < P.card ∧
          0 < Real.log (Real.log (D X / Real.log X)) ∧
          0 < scale ∧
          (∀ H : Finset ℤ, AdmissibleShifts (D X) H →
            c * (P.card : ℝ) ≤ ((coveredPrimes X (X ^ θ) H).card : ℝ) →
            C₁ * scale ≤ (H.card : ℝ)) ∧
          (∃ H : Finset ℤ, AdmissibleShifts (D X) H ∧
            c * (P.card : ℝ) ≤ ((coveredPrimesInBlock X (X ^ θ) H).card : ℝ) ∧
            (H.card : ℝ) ≤ C₂ * scale) :=
  minShiftCover_shortInterval_order_stable θ c hθ₁ hθ₂ hc₀ hc₁ (short_interval_prime_supply_rh h hθ₁ hθ₂)

theorem signed_inBlock_fraction_coefficient_rh (h : RiemannHypothesis) (θ c η : ℝ) (D : ℝ → ℝ)
    (hθ : 1/2 < θ) (hθ1 : θ ≤ 1) (hc : 0 < c) (hc1 : c < 1)
    (hη : 0 < η)
    (hupper : ∀ᶠ X : ℝ in atTop, D X ≤ X ^ θ)
    (hD : Tendsto (fun X : ℝ => D X / Real.log X) atTop atTop) :
    ∀ᶠ X : ℝ in atTop, ∃ H : Finset ℤ, AdmissibleShifts (D X) H ∧
      c * ((primesInBlock X (X ^ θ)).card : ℝ) ≤
        (coveredPrimesInBlock X (X ^ θ) H).card ∧
      (H.card : ℝ) ≤
        (Real.exp (-Real.eulerMascheroniConstant) * signedPhi c + η) *
          Real.log X / Real.log (Real.log (D X / Real.log X)) := by
  simpa only [div_one,one_mul] using
    signed_inBlock_fraction_coefficient θ c 1 η D (by linarith) hθ1 hc hc1
      zero_lt_one hη (power_block_lower_count_rh h hθ hθ1) hupper hD

theorem positive_inBlock_fraction_coefficient_rh (h : RiemannHypothesis) (θ c η : ℝ) (D : ℝ → ℝ)
    (hθ : 1/2 < θ) (hθ1 : θ ≤ 1) (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hη : 0 < η)
    (hupper : ∀ᶠ X : ℝ in atTop, D X ≤ X ^ θ)
    (hD : Tendsto (fun X : ℝ => D X / Real.log X) atTop atTop) :
    ∀ᶠ X : ℝ in atTop, ∃ H : Finset ℤ, (AdmissibleShifts (D X) H ∧ ∀ j ∈ H, 0 < j) ∧
      c * ((primesInBlock X (X ^ θ)).card : ℝ) ≤
        (coveredPrimesInBlock X (X ^ θ) H).card ∧
      (H.card : ℝ) ≤
        (Real.exp (-eulerMascheroniConstant) * c / (1 - c) + η) *
          Real.log X / Real.log (Real.log (D X / Real.log X)) := by
  simpa only [div_one,one_mul] using
    positive_inBlock_fraction_coefficient θ c 1 η D (by linarith) hθ1 hc0 hc1
      zero_lt_one hη (power_block_lower_count_rh h hθ hθ1) hupper hD

end PrimeShifts
