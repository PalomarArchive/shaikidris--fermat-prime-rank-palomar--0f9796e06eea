module
public import FermatSharedPrimeInputs
public import FermatSmallRankSources
public import PrimeShiftsRH

@[expose] public section

/-!
# Pointwise source estimates under the ordinary Riemann hypothesis

The count has both floor endpoints. On the longer windows used to
charge the restart moment the deficit set is eventually empty.
-/

namespace FermatRank
open Filter Real Asymptotics
open scoped ENNReal

theorem power_prime_supply_rh (h : RiemannHypothesis) {θ : ℝ}
    (hθ : 1/2 < θ) (hθ' : θ ≤ 1) :
    ∀ᶠ u : ℝ in atTop, u ^ θ / (2 * Real.log u) ≤
      ((Nat.primeCounting ⌊u + u ^ θ⌋₊ - Nat.primeCounting ⌊u⌋₊ : ℕ) : ℝ) := by
  filter_upwards [PrimeShifts.power_block_lower_count_rh h hθ hθ' (1/2) (by norm_num)
    (by norm_num), eventually_gt_atTop (1:ℝ)] with u hl hu
  have hu0 : 0 < u := by linarith
  have hL := log_pos hu
  rw [PrimeShifts.card_primesInBlock u _ (by positivity)] at hl
  rw [div_le_iff₀ (by positivity : 0 < 2 * log u)]
  linarith only [hl]

theorem stepLadderPrimeSupply_rh (h : RiemannHypothesis) : StepLadderPrimeSupply :=
  power_prime_supply_rh h (θ := 7/12) (by norm_num) (by norm_num)

theorem smallRankPrimeSupply_rh (h : RiemannHypothesis) :
    PointwisePrimeSupplyAboveSeventeenThirtieths :=
  fun θ ht ht' => power_prime_supply_rh h (by linarith) ht'.le

/-- Passing from integer to real endpoints costs at most one unit. -/
theorem psi_real_error_rh (h : RiemannHypothesis) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ x : ℝ in atTop,
      |Chebyshev.psi x-x| ≤ A * √x * log x ^ 2 := by
  obtain ⟨C,hC,hc⟩ := PrimeShifts.ordinaryChebyshevSqrtEstimate_rh h
  refine ⟨C+1,by positivity,?_⟩
  filter_upwards [tendsto_nat_floor_atTop.eventually hc, eventually_ge_atTop (2:ℝ),
    tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ))] with x hψ hx hl
  have hf := Nat.floor_le (by linarith : 0 ≤ x)
  have ht := Nat.lt_floor_add_one x
  have hfn : (1:ℝ) ≤ ⌊x⌋₊ := by linarith
  have hlog := log_nonneg hfn
  have hroot : 1 ≤ √x := Real.le_sqrt_of_sq_le (by linarith)
  have hlog2 : 1 ≤ log x ^ 2 := one_le_pow₀ hl
  have hg : |Chebyshev.psi x - (⌊x⌋₊:ℝ)| ≤ C * √x * log x ^ 2 := by
    rw [Chebyshev.psi_eq_psi_coe_floor x]
    refine hψ.trans ?_
    gcongr
  have h₁ := one_le_mul_of_one_le_of_one_le hroot hlog2
  obtain ⟨hg₁,hg₂⟩ := abs_le.mp hg
  apply abs_le.mpr
  constructor <;> linarith only [hg₁,hg₂,h₁,hf,ht]

/-- A uniform error smaller than the deficit threshold at both
endpoints of any window longer than a fixed power above √X. -/
theorem eventually_psi_endpoint_control_rh (h : RiemannHypothesis) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ X : ℝ in atTop, ∀ u ∈ Set.Icc X (6*X),
      |Chebyshev.psi u-u| ≤ X^(1/2+δ)/64 := by
  obtain ⟨A,hA,ha⟩ := psi_real_error_rh h
  obtain ⟨m,hm⟩ := eventually_atTop.1 ha
  have ht := (isLittleO_log_rpow_rpow_atTop (2:ℝ) hδ).bound
    (show 0 < 1/(768*A) by positivity)
  filter_upwards [eventually_ge_atTop m,eventually_ge_atTop (6:ℝ),ht] with X hxm hx he u hu
  have hx0 : 0 < X := by linarith
  have hu0 : 0 < u := hx0.trans_le hu.1
  have hl : 0 ≤ log u := log_nonneg (by linarith [hu.1])
  have hlog : log u ≤ 2*log X := by
    have hi := log_le_log hu0 (hu.2.trans (show 6*X ≤ X^2 by nlinarith))
    rwa [log_pow,Nat.cast_ofNat] at hi
  have hroot : √u ≤ 3 * √X := by
    rw [← sqrt_sq (by positivity : 0 ≤ 3*√X),mul_pow,sq_sqrt hx0.le]
    exact Real.sqrt_le_sqrt (by linarith [hu.2])
  have hlog' : log X ^ 2 ≤ 1/(768*A) * X^δ := by
    simpa only [Real.rpow_two,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (log X)),
      abs_of_nonneg (Real.rpow_nonneg hx0.le δ)] using he
  refine (hm u (hxm.trans hu.1)).trans ?_
  calc
    _ ≤ A * (3*√X) * (2*log X)^2 := by gcongr
    _ = 12*A*√X*log X^2 := by ring
    _ ≤ 12*A*√X*(1/(768*A)*X^δ) := by gcongr
    _ = _ := by rw [Real.rpow_add hx0,← Real.sqrt_eq_rpow]; field_simp; norm_num

theorem eventually_empty_psi_deficit_rh (h : RiemannHypothesis)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ X : ℝ in atTop, ∀ Y : ℕ, X^(1/2+δ) ≤ (Y:ℝ) → (Y:ℝ) ≤ X^(3/5:ℝ) →
      fermatPsiDeficitSet X Y = ∅ := by
  filter_upwards [eventually_ge_atTop (2:ℝ),
    eventually_psi_endpoint_control_rh h hδ] with X hx hh Y hY hY'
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

/-- The endpoint moment is unrestricted by the size of its exponent
once the deficient windows have disappeared. -/
theorem endpointPsiDeficitMeasure_rh (h : RiemannHypothesis) :
    EndpointPsiDeficitMeasure := by
  intro δ ε hδ _
  refine ⟨1,zero_lt_one,?_⟩
  filter_upwards [eventually_empty_psi_deficit_rh h hδ] with X he Y hY hY'
  rw [he Y hY hY',MeasureTheory.measure_empty]
  exact bot_le

end FermatRank
