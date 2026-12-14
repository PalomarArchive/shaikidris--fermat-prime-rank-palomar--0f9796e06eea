module
public import FermatFirstStepRH

@[expose] public section

/-! # The small-rank excess moments from the first-step count -/

namespace FermatRank
open Filter Finset
open scoped Classical

/-- All fixed real moments. The bound counts actual starting primes and
permits the rank to vary arbitrarily across those starts. -/
theorem eventually_fermatRankExcessMean_first_step_rh (h : RiemannHypothesis)
    (r : ℝ) (hr : 1 ≤ r) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
      ∀ (K : ℕ) (rank : ℕ → ℕ), (K : ℝ) ≤ Real.sqrt X / (128*Real.log X) →
        (∀ i ∈ primeStartIndices X, 1 ≤ rank i ∧ rank i ≤ K) →
        fermatRankExcessMean X r rank ≤ C * K * X^(-1+ε) := by
  let δ := ε/3
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨C,hC,he⟩ := eventually_positive_excess_card_rh h hδ
  refine ⟨4*C,by positivity,?_⟩
  filter_upwards [he,eventually_first_step_excess_rpow_rh h hr hδ,
    eventually_log_le_mul_rpow hδ (show (0:ℝ) < 1 by norm_num),
    eventually_primeStartIndices_card_lower,eventually_ge_atTop (2:ℝ)]
    with X hc hp hL hcard hX K rank hK hcap
  have hx : 0 < X := by linarith
  have hlog : 0 < Real.log X := Real.log_pos (by linarith)
  have hr0 : 0 < r := by linarith
  let S := primeStartIndices X
  let E (i : ℕ) := (fermatRankExcess i (rank i) : ℝ)^r
  let B := S.filter (fun i => 0 < fermatRankExcess i (rank i))
  have heq : ∑ i ∈ B, E i = ∑ i ∈ S, E i := by
    apply sum_subset (filter_subset _ _)
    intro i hi hn
    have hz : fermatRankExcess i (rank i) = 0 := by
      by_contra hne
      exact hn (mem_filter.mpr ⟨hi,Nat.pos_of_ne_zero hne⟩)
    simp only [E,hz,Nat.cast_zero,Real.zero_rpow hr0.ne']
  have hsum : (∑ i ∈ S, E i) ≤ C*K*X^δ*X^δ := calc
    _ = ∑ i ∈ B, E i := heq.symm
    _ ≤ ∑ _i ∈ B, X^δ := by
      apply sum_le_sum
      intro i hi
      have hiS := (mem_filter.mp hi).1
      exact hp i hiS (rank i) (hcap i hiS).1
        ((Nat.cast_le.mpr (hcap i hiS).2).trans hK)
    _ = (B.card:ℝ)*X^δ := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (hc K rank hK hcap) (by positivity)
  have hS : 0 < (S.card:ℝ) := lt_of_lt_of_le (by positivity : 0 < X/(4*Real.log X)) hcard
  change (∑ i ∈ S, E i) / (S.card:ℝ) ≤ _
  calc
    _ ≤ C*K*X^δ*X^δ / (X/(4*Real.log X)) :=
      (div_le_div_of_nonneg_right hsum hS.le).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) hcard)
    _ = 4*C*K*X^δ*X^δ*Real.log X / X := by field_simp
    _ ≤ 4*C*K*X^δ*X^δ*X^δ / X := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by simpa using hL) (by positivity)) hx.le
    _ = _ := by
      have hpow : X^δ*X^δ*X^δ/X = X^(-1+ε) := by
        rw [← Real.rpow_add hx, ← Real.rpow_add hx, show X^(δ+δ+δ)/X = X^((δ+δ+δ)-1) by rw [Real.rpow_sub hx,Real.rpow_one]]
        congr 1; dsimp [δ]; ring
      rw [← hpow]
      ring

/-- The estimate (1.5a) with its two displayed terms. -/
theorem fermatRankExcessMean_le_two_gap_rates_rh (h : RiemannHypothesis)
    (r : ℝ) (hr : 1 ≤ r) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
      ∀ (K : ℕ) (rank : ℕ → ℕ), (K : ℝ) ≤ X ^ (1 / 20 : ℝ) →
        (∀ i ∈ primeStartIndices X, 1 ≤ rank i ∧ rank i ≤ K) →
        fermatRankExcessMean X r rank ≤ C *
          ((K : ℝ) ^ (2 * r) * X ^ (-87 / 100 + ε) +
            (K : ℝ) * X ^ (-93 / 100 + (2 * r - 1) / 15 + ε)) := by
  obtain ⟨C,hC,he⟩ := eventually_fermatRankExcessMean_first_step_rh h r hr ε hε
  refine ⟨C,hC,?_⟩
  filter_upwards [he, eventually_log_le_mul_rpow
    (show (0:ℝ) < 9/20 by norm_num) (show (0:ℝ) < 1/128 by norm_num),
    eventually_ge_atTop (2:ℝ)] with X hb hl hX K rank hK hcap
  have hx : 0 < X := by linarith
  have hL := Real.log_pos (by linarith : 1 < X)
  have hsmall : (K:ℝ) ≤ Real.sqrt X / (128*Real.log X) := by
    apply hK.trans
    apply (le_div_iff₀ (by positivity : 0 < 128 * Real.log X)).2
    calc
      _ ≤ X^(1/20:ℝ)*(128*(1/128*X^(9/20:ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hl (by norm_num)) (by positivity)
      _ = X^(1/20:ℝ)*X^(9/20:ℝ) := by ring
      _ = Real.sqrt X := by rw [← Real.rpow_add hx,Real.sqrt_eq_rpow]; norm_num
  refine (hb K rank hsmall hcap).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hC.le
  exact le_add_of_nonneg_of_le (by positivity) (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ X) (by linarith)) (Nat.cast_nonneg _))

end FermatRank
