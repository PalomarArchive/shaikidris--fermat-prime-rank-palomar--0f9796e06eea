module
public import FermatMainRH
public import FermatStepLadderMean

@[expose] public section

/-! # The step-ladder mean and its integer boundaries, equation (1.6) -/

namespace FermatRank
open Filter Finset
open scoped Classical

/-- Restrict the integer exceptions to prime starts. The map to starting
primes is injective, so this restriction costs no factor of log X. -/
theorem squareRootPrimeCountExceptions_of_restart {ν : ℝ} (hν : 0 < ν)
    (h : FermatRestartShortCount ν) : SquareRootPrimeCountExceptions := by
  intro H δ ε hH hδ hε
  obtain ⟨A, hA, hb⟩ := eventually_card_fixedShortDiscrepancyStarts_le_of_restartShortCount
    hν h (H := H) hδ hε
  refine ⟨A, hA, ?_⟩
  filter_upwards [hb, eventually_ge_atTop (0 : ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ))] with X hcard hx hlog
  let bad := (primeStartIndices X).filter fun i => nthPrime i ∈ fermatFixedShortDiscrepancyStarts X H δ
  refine ⟨bad, filter_subset _ _, ?_, ?_⟩
  · have hinj : Function.Injective nthPrime := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective
    have hs : bad.image nthPrime ⊆ fermatFixedShortDiscrepancyStarts X H δ := by
      intro p hp
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hp
      exact (mem_filter.mp hi).2
    rw [← card_image_of_injective bad hinj]
    exact (Nat.cast_le.mpr (card_le_card hs)).trans hcard
  · intro i hi y hy hy'
    obtain ⟨hi, hi'⟩ := mem_sdiff.mp hi
    obtain ⟨hp, hp'⟩ := (mem_primeStartIndices_iff hx i).mp hi
    by_contra! herr
    refine hi' (mem_filter.mpr ⟨hi, mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.ceil_le.mpr hp.le,
      (Nat.le_floor_iff (by positivity : (0:ℝ) ≤ 3*X)).mpr (by linarith)⟩, y, hy,
      hy'.trans (le_mul_of_one_le_right (by positivity) hlog), herr.le⟩⟩)

/-- Since Y ≥ √X, the endpoint-moment deficit bound dominates the linear one. -/
theorem longPrimeDeficitCount_of_endpoint (h : EndpointMomentPrimeDeficitCount) :
    LongPrimeDeficitCount := by
  intro δ ε hδ hε
  obtain ⟨C, hC, hb⟩ := h δ ε hδ hε
  refine ⟨C,hC,?_⟩
  filter_upwards [hb,eventually_ge_atTop (1:ℝ)] with X hx hX Y hY hY'
  have hpos : 0 < X := by linarith
  have hs : Real.sqrt X ≤ (Y:ℝ) := by
    rw [Real.sqrt_eq_rpow]
    exact (Real.rpow_le_rpow_of_exponent_le hX (by linarith : (1:ℝ)/2 ≤ 1/2+δ)).trans hY
  have hy : 0 < (Y:ℝ) := (Real.sqrt_pos.mpr hpos).trans_le hs
  refine (hx Y hY hY').trans ?_
  rw [mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Real.rpow_le_self_of_le_one (by positivity) ((div_le_one hy).mpr hs)
    (by unfold fermatEndpointMomentOrder; norm_num)

theorem eventually_fermatStepLadderMean_sub_le_rh (h : RiemannHypothesis)
    (c ε : ℝ) (hc : 0 < c) (hnoninteger : (⌊c ^ 2 / 16⌋₊ : ℝ) < c ^ 2 / 16) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
      |fermatRankMean X (fun i => fermatLogRank c 1 (nthPrime i)) -
        ((1 + ⌊c ^ 2 / 16⌋₊ : ℕ) : ℝ)| ≤ C * X ^ (-4167 / 14012 + ε) :=
  eventually_fermatStepLadderMean_sub_le
    (squareRootPrimeCountExceptions_of_restart (ν := 1/4) (by norm_num)
      (fermatRestartShortCount_of_RH (by norm_num) (by norm_num) h))
    (longPrimeDeficitCount_of_endpoint (endpointMomentPrimeDeficitCount_of_psi
      (endpointPsiDeficitMeasure_rh h))) (stepLadderPrimeSupply_rh h) c ε hc hnoninteger hε

theorem eventually_fermatStepLadderMean_boundary_rh (h : RiemannHypothesis)
    (c ε : ℝ) (hc : 0 < c) (hε : 0 < ε) (m : ℕ) (hm : 1 ≤ m) (hboundary : c ^ 2 / 16 = (m : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
      (m : ℝ) - C * X ^ (-4167 / 14012 + ε) ≤
        fermatRankMean X (fun i => fermatLogRank c 1 (nthPrime i)) ∧
      fermatRankMean X (fun i => fermatLogRank c 1 (nthPrime i)) ≤
        (m : ℝ) + 1 + C * X ^ (-4167 / 14012 + ε) :=
  eventually_fermatStepLadderMean_boundary
    (squareRootPrimeCountExceptions_of_restart (ν := 1/4) (by norm_num)
      (fermatRestartShortCount_of_RH (by norm_num) (by norm_num) h))
    (longPrimeDeficitCount_of_endpoint (endpointMomentPrimeDeficitCount_of_psi
      (endpointPsiDeficitMeasure_rh h))) (stepLadderPrimeSupply_rh h) c ε hc hε m hm hboundary

theorem eventually_fermatRankMean_subcritical_le_stepLadder_rate_rh (h : RiemannHypothesis)
    (κ ε : ℝ) (hκ : 0 < κ) (hκ' : κ < 4) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, ∀ rank : ℕ → ℕ,
      (∀ i ∈ primeStartIndices X, 1 ≤ rank i ∧ rank i ≤ fermatLogRank (4 - κ) 1 (nthPrime i)) →
      1 ≤ fermatRankMean X rank ∧ fermatRankMean X rank ≤ 1 + C * X ^ (-4167 / 14012 + ε) :=
  eventually_fermatRankMean_subcritical_le_stepLadder_rate
    (squareRootPrimeCountExceptions_of_restart (ν := 1/4) (by norm_num)
      (fermatRestartShortCount_of_RH (by norm_num) (by norm_num) h))
    (longPrimeDeficitCount_of_endpoint (endpointMomentPrimeDeficitCount_of_psi
      (endpointPsiDeficitMeasure_rh h))) (stepLadderPrimeSupply_rh h) κ ε hκ hκ' hε

end FermatRank
