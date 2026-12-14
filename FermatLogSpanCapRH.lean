module
public import FermatRHSupply
public import FermatSqrtDeficitRH

@[expose] public section

/-! # A logarithmic bound on the number of relevant dyadic scales -/

namespace FermatRank
open Filter Real Finset MeasureTheory
open scoped ENNReal

private theorem eventually_log_psi_endpoint_rh (h : RiemannHypothesis) :
    ∀ᶠ X : ℝ in atTop, ∀ u ∈ Set.Icc X (6*X),
      |Chebyshev.psi u-u| ≤ √X*(log X)^3/64 := by
  obtain ⟨A,hA,ha⟩ := psi_real_error_rh h
  obtain ⟨m,hm⟩ := eventually_atTop.1 ha
  filter_upwards [eventually_ge_atTop m,eventually_ge_atTop (6:ℝ),
    tendsto_log_atTop.eventually (eventually_ge_atTop (768*A))] with X hxm hx he u hu
  have hx0 : 0 < X := by linarith
  have hu0 : 0 < u := hx0.trans_le hu.1
  have hl : 0 ≤ log u := log_nonneg (by linarith [hu.1])
  have hlog : log u ≤ 2*log X := by
    have hi := log_le_log hu0 (hu.2.trans (show 6*X ≤ X^2 by nlinarith))
    rwa [log_pow,Nat.cast_ofNat] at hi
  have hroot : √u ≤ 3 * √X := by
    rw [← sqrt_sq (by positivity : 0 ≤ 3*√X),mul_pow,sq_sqrt hx0.le]
    exact Real.sqrt_le_sqrt (by linarith [hu.2])
  refine (hm u (hxm.trans hu.1)).trans ?_
  calc
    _ ≤ A * (3*√X) * (2*log X)^2 := by gcongr
    _ = 12*A*√X*log X^2 := by ring
    _ ≤ _ := by
      linarith only [mul_le_mul_of_nonneg_right he
        (show 0 ≤ √X*log X^2 by positivity)]

theorem eventually_empty_psi_deficit_log_rh (h : RiemannHypothesis)
    :
    ∀ᶠ X : ℝ in atTop, ∀ Y : ℕ, √X*(log X)^3 ≤ (Y:ℝ) → (Y:ℝ) ≤ X^(3/5:ℝ) →
      fermatPsiDeficitSet X Y = ∅ := by
  filter_upwards [eventually_ge_atTop (2:ℝ),
    eventually_log_psi_endpoint_rh h] with X hx hh Y hY hY'
  have h0 : 0 < X := by linarith
  have hyx : (Y:ℝ) ≤ X := hY'.trans ((Real.rpow_le_rpow_of_exponent_le
    (by linarith : 1 ≤ X) (by norm_num : (3/5:ℝ) ≤ 1)).trans_eq (Real.rpow_one _))
  let d := (Y:ℝ) / (16*X)
  have hd : 0 ≤ d := by unfold d; positivity
  have he : d*X = (Y:ℝ)/16 := by unfold d; field_simp
  apply Set.eq_empty_of_forall_notMem
  intro x hx'
  change x ∈ Set.Icc X (3*X) ∧ Chebyshev.psi ((1+d)*x)-Chebyshev.psi x < d*x/2 at hx'
  obtain ⟨⟨hx₁,hx₂⟩,hb⟩ := hx'
  have hd₁ := mul_le_mul_of_nonneg_left hx₁ hd
  have hd₂ := mul_le_mul_of_nonneg_left hx₂ hd
  have hl := (abs_le.mp (hh ((1+d)*x) ⟨by nlinarith,by nlinarith⟩)).1
  have hu := (abs_le.mp (hh x ⟨hx₁,by linarith⟩)).2
  linarith only [hl,hu,hd₁,he,hY,hb]

/-- Outside the first integer following the block boundary, no
deficient integer survives above the pointwise cutoff. -/
theorem eventually_deficit_card_le_one_log_rh (h : RiemannHypothesis) :
    ∀ᶠ X : ℝ in atTop, ∀ Y : ℕ,
      √X*(log X)^3 ≤ (Y:ℝ) → (Y:ℝ) ≤ X^(3/5:ℝ) →
      (fermatDeficitStarts X Y).card ≤ 1 := by
  filter_upwards [eventually_empty_psi_deficit_log_rh h,
    eventually_sqrt_deficit_unit_interval_subset,
    tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ))] with X he hu hl Y hy hy'
  have hlo : X^(1/2:ℝ) ≤ (Y:ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    exact (le_mul_of_one_le_right (sqrt_nonneg _) (one_le_pow₀ hl)).trans hy
  have hc := card_erase_deficits_le_volume (hu Y hlo hy')
  rw [he Y hy hy',measure_empty] at hc
  have hz : ((fermatDeficitStarts X Y).erase (⌊X⌋₊+1)).card = 0 := by
    exact_mod_cast (nonpos_iff_eq_zero.mp hc)
  have hp := pred_card_le_card_erase (s := fermatDeficitStarts X Y) (a := ⌊X⌋₊+1)
  omega

/-- A real uniform length cutoff, including starts with a partner above 2X. -/
theorem eventually_first_step_span_log_rh (h : RiemannHypothesis) :
    ∀ᶠ X : ℝ in atTop, ∀ (K : ℕ) (rank : ℕ → ℕ), (K:ℝ) ≤ 8*√X / log X →
      (∀ i ∈ primeStartIndices X, rank i ≤ K) →
      ∀ i ∈ primeStartIndices X, primeSpan i (rank i) ≤ 2*√X*(log X)^3 ∧
        primeSpan i (rank i) ≤ X^(3/5:ℝ) := by
  have ht := (isLittleO_log_rpow_rpow_atTop (3:ℝ)
    (show 0 < (1/10:ℝ) by norm_num)).bound (show (0:ℝ) < 1/2 by norm_num)
  filter_upwards [ht,eventually_deficit_card_le_one_log_rh h,
    eventually_ge_atTop (4:ℝ),tendsto_log_atTop.eventually (eventually_ge_atTop (16:ℝ))]
    with X hlog hc hX hL K rank hk hr i hi
  let L := log X
  let P := √X
  let Y := ⌈P*L^3⌉₊
  have hx : 0 < X := by linarith
  have hL₀ : 0 < L := by dsimp [L]; linarith
  have hp : 2 ≤ P := by
    have h := sqrt_le_sqrt hX
    norm_num at h
    exact h
  have hp₀ : 0 < P := by linarith
  have hl3 : 4096 ≤ L^3 := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 16) hL 3
    norm_num at h
    exact h
  have hsmall : L^3 ≤ 1/2*X^(1/10:ℝ) := by
    simpa only [L,show (3:ℝ) = ((3:ℕ):ℝ) by norm_num, Real.rpow_natCast,
      Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ log X ^ 3 by positivity),
      abs_of_nonneg (Real.rpow_nonneg hx.le (1/10:ℝ))] using hlog
  have hy : P*L^3 ≤ (Y:ℝ) := Nat.le_ceil _
  have hy0 : 4096*P ≤ (Y:ℝ) := by nlinarith only [hy, mul_le_mul_of_nonneg_left hl3 hp₀.le]
  have hy' : (Y:ℝ) ≤ 2*P*L^3 := by
    have ht : (Y:ℝ) < P*L^3+1 := Nat.ceil_lt_add_one (by positivity)
    nlinarith only [ht,mul_le_mul hp hl3 (by norm_num) hp₀.le]
  have hyx : (Y:ℝ) ≤ X^(3/5:ℝ) := by
    refine hy'.trans ((mul_le_mul_of_nonneg_left hsmall (by positivity : 0 ≤ 2*P)).trans_eq ?_)
    dsimp [P]
    rw [Real.sqrt_eq_rpow,show 2*X^(1/2:ℝ)*(1/2*X^(1/10:ℝ)) =
      X^(1/2:ℝ)*X^(1/10:ℝ) by ring, ← Real.rpow_add hx]
    norm_num
  have hyX : (Y:ℝ) ≤ X := hyx.trans (by
    simpa using Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ X)
      (by norm_num : (3/5:ℝ) ≤ 1))
  have hKL := (le_div_iff₀ hL₀).mp hk
  change (K:ℝ)*L ≤ 8*P at hKL
  have hbudget : (K:ℝ) ≤ (Y:ℝ)/(128*log X) := by
    apply (le_div_iff₀ (by positivity : 0 < 128*L)).2
    linarith only [hKL,hy0,hp]
  have hYK : 2*K+1 < Y := by
    have hL16 : 16 ≤ L := hL
    have hu := mul_le_mul_of_nonneg_left hL16 (Nat.cast_nonneg (α := ℝ) K)
    exact_mod_cast (show 2*(K:ℝ)+1 < (Y:ℝ) by linarith only [hu,hKL,hp,hy0])
  have hb := (card_longSpan_mul_half_le_deficitStarts (by linarith : 1 < X)
    Y K hyX hbudget rank hr).trans (Nat.mul_le_mul_left K (hc Y hy hyx))
  have hspan : primeSpan i (rank i) ≤ (Y:ℝ) := by
    by_contra! hgt
    have hne := card_pos.mpr (show ((primeStartIndices X).filter
      (fun j => (Y:ℝ) < primeSpan j (rank j))).Nonempty from ⟨i,mem_filter.mpr ⟨hi,hgt⟩⟩)
    have hh := (Nat.le_mul_of_pos_left (Y/2) hne).trans hb
    omega
  exact ⟨hspan.trans hy',hspan.trans hyx⟩

end FermatRank
