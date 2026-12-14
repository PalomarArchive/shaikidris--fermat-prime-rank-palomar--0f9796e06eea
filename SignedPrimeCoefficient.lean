module
public import SignedPrimeCover
public import SignedBudgetAllocation
public import PrimeShiftsPositiveDyadicCoefficient
@[expose] public section

/-!
# The signed-list upper coefficient

Choose a fixed margin on each of the limiting parameters. The same list
covers the required fraction of the actual block at every large real X.
-/

namespace PrimeShifts
open Filter Finset Real
open scoped Topology

/-- Theorem 1, signed in-block list with the two-branch coefficient. -/
theorem signed_inBlock_fraction_coefficient (θ c lam η : ℝ) (D : ℝ → ℝ)
    (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hc : 0 < c) (hc1 : c < 1)
    (hlam : 0 < lam) (hη : 0 < η)
    (hquant : ∀ lam₀ : ℝ, 0 < lam₀ → lam₀ < lam →
      ∀ᶠ X : ℝ in atTop, lam₀ * X ^ θ ≤
        ((primesInBlock X (X ^ θ)).card : ℝ) * Real.log X)
    (hupper : ∀ᶠ X : ℝ in atTop, D X ≤ X ^ θ)
    (hD : Tendsto (fun X : ℝ => D X / Real.log X) atTop atTop) :
    ∀ᶠ X : ℝ in atTop, ∃ H : Finset ℤ, AdmissibleShifts (D X) H ∧
      c * ((primesInBlock X (X ^ θ)).card : ℝ) ≤
        (coveredPrimesInBlock X (X ^ θ) H).card ∧
      (H.card : ℝ) ≤
        (Real.exp (-Real.eulerMascheroniConstant) * signedPhi c / lam + η) *
          Real.log X / Real.log (Real.log (D X / Real.log X)) := by
  obtain ⟨a,lam₀,δ,ha,hl,hl',hδ,hmiss,hB⟩ := signed_coefficient_slack c lam η hc hc1 hlam hη
  let B := exp (-eulerMascheroniConstant) * signedPhi c / lam + η
  have hBpos : 0 < B := lt_trans (by positivity) hB
  let S : ℝ → ℝ := fun X => ((Ico (sharpBlockStart X)
    (sharpBlockEnd X (X ^ θ) + (sharpReducedWidth D X : ℤ))).card : ℝ)
  let W : ℝ → ℝ := fun X => sharpReducedPrimorial D X
  let Phi : ℝ → ℝ := fun X => (sharpReducedPrimorial D X).totient
  let d : ℝ → ℝ := fun X => sharpReducedWidth D X
  let g : ℝ → ℝ := fun X => log (log (D X / log X))
  have hs := sharp_reduced_support_ratio_tendsto θ D hθ hupper hD
  have hw := sharp_reduced_totient_normalized_tendsto D hD
  have hr := sharp_budget_rounding_normalized_tendsto θ D hθ1 hupper hD
  have hprod : Tendsto (fun X : ℝ =>
      a * (S X / X ^ θ) * (Phi X / W X * g X) / lam₀ + g X / log X)
      atTop (𝓝 (a * exp (-eulerMascheroniConstant) / lam₀)) := by
    have h := (((hs.const_mul a).mul hw).div_const lam₀).add hr
    simpa [S,Phi,W,g] using h
  have hdiv : Tendsto (fun X : ℝ => d X / log X) atTop atTop :=
    floor_radius_ratio_tendsto _ (sharp_reduced_radius_ratio_tendsto D hD)
  have hL := tendsto_log_atTop.eventually (eventually_gt_atTop (0 : ℝ))
  have hsmall := square_bounded_modulus_eventually_small d log W hdiv
    (sharp_window_primorial_square_eventually d log hdiv hL) (δ / B) (by positivity)
  have hg : Tendsto g atTop atTop := tendsto_log_atTop.comp (tendsto_log_atTop.comp hD)
  filter_upwards [hprod.eventually (gt_mem_nhds hB), hquant lam₀ hl hl',
    sharp_reduced_parameters_eventually θ D hθ1 hupper hD,
    hs.eventually (lt_mem_nhds (by norm_num : (0:ℝ) < 1)), hsmall, hL,
    hg.eventually (eventually_ge_atTop 1), eventually_gt_atTop (0:ℝ)] with
    X hnear hsup hp hsX hsmallX hLX hgX hX
  have hY := rpow_pos_of_pos hX θ
  have hg0 : 0 < g X := lt_of_lt_of_le zero_lt_one hgX
  have hw0 : 0 < sharpReducedPrimorial D X := lt_of_lt_of_le (by decide : 0 < 2) hp.2.2.1
  have hd0 := hw0.trans hp.2.2.2.1
  have hW : 0 < W X := by dsimp [W]; exact_mod_cast hw0
  have hd : 0 < d X := by dsimp [d]; exact_mod_cast hd0
  have hφ : 0 < Phi X := by dsimp [Phi]; exact_mod_cast Nat.totient_pos.mpr hw0
  have hS : 0 < S X := by
    simpa only [zero_mul] using (lt_div_iff₀ hY).mp hsX
  have hN : 0 < ((primesInBlock X (X ^ θ)).card : ℝ) :=
    pos_of_mul_pos_left ((mul_pos hl hY).trans_le hsup) hLX.le
  let k := ⌊B * log X / g X⌋₊
  have hk : (k : ℝ) ≤ B * log X / g X := Nat.floor_le (by positivity)
  have hkL : (k : ℝ) ≤ B * log X :=
    hk.trans (div_le_self (by positivity) hgX)
  have hcorr : (k : ℝ) * W X / d X ≤ δ := by
    apply (div_le_iff₀ hd).mpr
    calc
      _ ≤ B * log X * W X := mul_le_mul_of_nonneg_right hkL hW.le
      _ = B * (log X * W X) := mul_assoc _ _ _
      _ ≤ B * (δ / B * d X) := mul_le_mul_of_nonneg_left hsmallX hBpos.le
      _ = _ := by field_simp
  have hm : 0 ≤ signedMiss a := by unfold signedMiss; split <;> positivity
  have herr := (mul_le_mul_of_nonneg_right (exp_le_exp.mpr hcorr) hm).trans hmiss.le
  have hbudget := signed_floor_allocation a (S X) (Phi X) (W X) _ _ _ (g X) lam₀ B
    hW hY hLX hg0 hl hsup hnear
  obtain ⟨H,hJ,hfrac,hcard⟩ := signed_prime_window_cover X (X ^ θ) (D X) c a
    (sharpReducedWidth D X) (sharpReducedPrimorial D X) k (by exact_mod_cast hN)
    hY.le hd0 hw0 hp.1 ha (prime_block_above_modulus X (X ^ θ) _ hp.2.2.2.2)
    (mul_pos hS hφ) hbudget herr
  exact ⟨H,hJ,hfrac,le_trans (by exact_mod_cast hcard) hk⟩

/-- Unconditional signed coefficient in Theorem 1 on the dyadic block. -/
theorem signed_dyadic_fraction_coefficient (c η : ℝ) (D : ℝ → ℝ)
    (hc : 0 < c) (hc1 : c < 1) (hη : 0 < η)
    (hupper : ∀ᶠ X : ℝ in atTop, D X ≤ X)
    (hD : Tendsto (fun X : ℝ => D X / Real.log X) atTop atTop) :
    ∀ᶠ X : ℝ in atTop, ∃ H : Finset ℤ, AdmissibleShifts (D X) H ∧
      c * ((primesInBlock X X).card : ℝ) ≤ (coveredPrimesInBlock X X H).card ∧
      (H.card : ℝ) ≤
        (Real.exp (-Real.eulerMascheroniConstant) * signedPhi c + η) *
          Real.log X / Real.log (Real.log (D X / Real.log X)) := by
  have hquant : ∀ a : ℝ, 0 < a → a < 1 →
      ∀ᶠ X : ℝ in atTop, a * X ^ (1 : ℝ) ≤
        ((primesInBlock X (X ^ (1 : ℝ))).card : ℝ) * Real.log X := by
    intro a _ ha
    filter_upwards [dyadic_block_normalized_count.eventually (lt_mem_nhds ha),
      eventually_gt_atTop (0 : ℝ)] with X hb hX
    simp only [Real.rpow_one]
    exact ((lt_div_iff₀ hX).mp hb).le
  simpa only [Real.rpow_one, div_one] using
    signed_inBlock_fraction_coefficient 1 c 1 η D (by norm_num) le_rfl hc hc1
      (by norm_num) hη hquant (by simpa only [Real.rpow_one] using hupper) hD

end PrimeShifts
