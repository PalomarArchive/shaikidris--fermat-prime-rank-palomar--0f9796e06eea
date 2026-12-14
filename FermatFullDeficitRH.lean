module
public import FermatPsiLongLowStrip
public import FermatPsiShortCountRH

@[expose] public section

/-! # The zero sum over the entire critical strip on RH

The pair count includes the line itself. The Gaussian moment therefore
controls the full sum even when every zero has real part one half.
-/

namespace FermatRank
open Filter Finset MeasureTheory
open scoped Classical ENNReal Topology

/-- Weighted pair count for the actual zeros in the full strip. -/
noncomputable def fermatPsiFullPairCount (T : ℝ) : ℝ :=
  let s := fermatZetaZeros T
  ∑ ρ ∈ s, ∑ ρ' ∈ s,
    if |ρ.im-ρ'.im| ≤ 1 then (riemannZeta.order ρ : ℝ)*(riemannZeta.order ρ' : ℝ)
    else 0

/-- The Gaussian convolution gives the second moment on RH with the
same unit-scale pair count and with no loss in the power of `X`. -/
theorem exists_fermatPsiFullSecondMoment_le_pairCount (hRH : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ (T d X : ℝ), 1 ≤ X → 0 ≤ d →
      fermatPsiNormMoment X 2 (fermatPsiZeroSum (fermatZetaZeros T) d) ≤
        ENNReal.ofReal (C*d^2*X^2*fermatPsiFullPairCount T) := by
  obtain ⟨K,hK,hKernel⟩ := exists_fermat_gaussian_exponentialSum_sq_le_unit_energy
  refine ⟨3*Real.exp 4*K, by positivity, ?_⟩
  intro T d X hX hd
  let s := fermatZetaZeros T
  let a (ρ : ℂ) := fermatPsiZeroCoefficient d ρ*(X : ℂ)^ρ*(riemannZeta.order ρ : ℂ)
  let b (ρ : ℂ) := (riemannZeta.order ρ : ℝ)
  have hX₀ : 0 < X := zero_lt_one.trans_le hX
  have hs : s ⊆ fermatZetaZeros T := Subset.rfl
  have hρ (p : ℂ) (hp : p ∈ s) : 0 < p.re ∧ p.re ≤ 1/2 :=
    ⟨(fermatZetaZeros_realPart (hs hp)).1,(fermatZetaZeros_re_eq_half_of_RH hRH (hs hp)).le⟩
  have hb (p : ℂ) (hp : p ∈ s) : 0 ≤ b p := fermatZetaZeros_order_nonneg (hs hp)
  let A := d * Real.sqrt X
  have hA : 0 ≤ A := mul_nonneg hd (Real.sqrt_nonneg X)
  have ha (p : ℂ) (hp : p ∈ s) : ‖a p‖ ≤ A*b p := by
    have hpow : X^p.re ≤ Real.sqrt X := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le hX (hρ p hp).2
    rw [show ‖a p‖ = ‖fermatPsiZeroCoefficient d p‖*X^p.re*b p by
      simp only [a,b,norm_mul,Complex.norm_intCast,abs_of_nonneg (hb p hp),
        Complex.norm_cpow_eq_rpow_re_of_pos hX₀]]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (norm_fermatPsiZeroCoefficient_le hd (hρ p hp).1 (by linarith [(hρ p hp).2]))
        hpow (Real.rpow_nonneg hX₀.le _) hd) (hb p hp)
  have hG := hKernel s id a b A hA hb (fun p hp => by
    change |p.re| ≤ 2
    rw [abs_of_pos (hρ p hp).1]
    linarith [(hρ p hp).2]) ha
  refine (fermatPsiMoment_log_le 2 hs hX (integrable_gaussian_exponentialSum_sq s id a)).trans
    (ENNReal.ofReal_le_ofReal ?_)
  calc
    _ ≤ (3*X*Real.exp 4)*(K*A^2*fermatPsiFullPairCount T) :=
      mul_le_mul_of_nonneg_left hG (by positivity)
    _ = _ := by
      rw [show A^2 = d^2*X by simp only [A,mul_pow,Real.sq_sqrt hX₀.le]]
      ring

/-- A closed unit-radius mass bound and a total mass bound suffice to
control the ordered pairs in the full strip. -/
theorem fermatPsiFullPairCount_le_of_weightedCounts {T L M : ℝ} (hL : 0 ≤ L)
    (hlocal : ∀ ρ ∈ fermatZetaZeros T,
      (∑ ρ' ∈ (fermatZetaZeros T).filter (fun ρ' => |ρ.im-ρ'.im| ≤ 1),
        (riemannZeta.order ρ' : ℝ)) ≤ L)
    (htotal : (∑ ρ ∈ fermatZetaZeros T, (riemannZeta.order ρ : ℝ)) ≤ M) :
    fermatPsiFullPairCount T ≤ L*M := by
  unfold fermatPsiFullPairCount
  dsimp only
  calc
    _ = ∑ ρ ∈ fermatZetaZeros T, (riemannZeta.order ρ : ℝ) *
        (∑ ρ' ∈ (fermatZetaZeros T).filter (fun ρ' => |ρ.im-ρ'.im| ≤ 1),
          (riemannZeta.order ρ' : ℝ)) := by
      apply sum_congr rfl
      intro ρ _
      rw [mul_sum,sum_filter]
    _ ≤ ∑ ρ ∈ fermatZetaZeros T, L * (riemannZeta.order ρ : ℝ) := by
      apply sum_le_sum
      intro ρ hρ
      rw [mul_comm L]
      exact mul_le_mul_of_nonneg_left (hlocal ρ hρ)
        (fermatZetaZeros_order_nonneg hρ)
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left htotal hL

private theorem full_ordinate_abs_le {T : ℝ} {ρ : ℂ} (hρ : ρ ∈ fermatZetaZeros T) :
    |ρ.im| ≤ T := by
  have h : ρ ∈ riemannZeta.zeroes_rect (Set.Ioo 0 1) (Set.Icc (-T) T) := by
    simpa only [fermatZetaZeros,Set.Finite.mem_toFinset] using hρ
  exact abs_le.mpr h.2.1

theorem exists_fermatPsiFullPairCount_le_log_sq :
    ∃ B D : ℝ, 0 < B ∧ 0 < D ∧ ∀ T : ℝ, 1 ≤ T →
      fermatPsiFullPairCount T ≤ 6*T*(8*(B+D*Real.log (T+3)))^2 := by
  obtain ⟨B,D,hB,hD,h,htotal⟩ := exists_fermat_weighted_zeta_counts
  refine ⟨B,D,hB,hD,?_⟩
  intro T hT
  let s := fermatZetaZeros T
  let w (ρ : ℂ) := (riemannZeta.order ρ : ℝ)
  let A := 8*(B+D*Real.log (T+3))
  have hA : 0 ≤ A := by
    dsimp only [A]
    have hl : 0 ≤ Real.log (T+3) := Real.log_nonneg (by linarith)
    positivity
  have hs : s ⊆ fermatZetaZeros T := Subset.rfl
  have hmass (t : ℝ) (ht : |t| ≤ T+1) (u : Finset ℂ)
      (hu : u ⊆ s) (hl : ∀ ρ ∈ u, |t-ρ.im| < 1) :
      (∑ ρ ∈ u, w ρ) ≤ A :=
    (h T t u (hu.trans hs) hl).trans (by
      have hl' := Real.log_le_log (by positivity : 0 < |t|+2) (show |t|+2 ≤ T+3 by linarith)
      exact mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_mul_of_nonneg_left hl' hD.le) B)
        (by norm_num))
  have hlocal (ρ : ℂ) (hρ : ρ ∈ s) :
      (∑ ρ' ∈ s.filter (fun ρ' => |ρ.im-ρ'.im| ≤ 1), w ρ') ≤ 2*A := by
    let u := (s.filter (fun ρ' => |ρ.im-ρ'.im| ≤ 1))
    let a := u.filter (fun ρ' => ρ'.im ≤ ρ.im)
    let b := u.filter (fun ρ' => ¬ ρ'.im ≤ ρ.im)
    have hsum : (∑ ρ' ∈ a,w ρ') + ∑ ρ' ∈ b,w ρ' = ∑ ρ' ∈ u,w ρ' :=
      sum_filter_add_sum_filter_not _ _ _
    have hr := full_ordinate_abs_le (hs hρ)
    have ha : (∑ ρ' ∈ a, w ρ') ≤ A := by
      refine hmass (ρ.im-1/2) ?_ a ((filter_subset _ _).trans (filter_subset _ _)) ?_
      · rw [abs_le] at hr ⊢
        constructor <;> linarith
      · intro ρ' hρ'
        have ⟨hu,hh⟩ := mem_filter.mp hρ'
        have hk := abs_le.mp (mem_filter.mp hu).2
        apply abs_lt.mpr
        constructor <;> linarith
    have hb : (∑ ρ' ∈ b, w ρ') ≤ A := by
      refine hmass (ρ.im+1/2) ?_ b ((filter_subset _ _).trans (filter_subset _ _)) ?_
      · rw [abs_le] at hr ⊢
        constructor <;> linarith
      · intro ρ' hρ'
        have ⟨hu,hh⟩ := mem_filter.mp hρ'
        have hh' := lt_of_not_ge hh
        have hk := abs_le.mp (mem_filter.mp hu).2
        apply abs_lt.mpr
        constructor <;> linarith
    linarith only [hsum,ha,hb]
  exact (fermatPsiFullPairCount_le_of_weightedCounts
    (by positivity : 0 ≤ 2*A) hlocal (htotal T hT s hs)).trans_eq (by ring)

/-- The actual unit-scale pair count is `O(T^(1+δ))` for every positive
power margin. -/
theorem eventually_fermatPsiFullPairCount_le_rpow {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop,
      fermatPsiFullPairCount T ≤ C*T^(1+δ) := by
  obtain ⟨B,D,hB,hD,h⟩ := exists_fermatPsiFullPairCount_le_log_sq
  let E := 8*(B+D*(Real.log 4+1))
  have h4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hE : 0 < E := by dsimp only [E]; positivity
  refine ⟨6*E^2, by positivity, ?_⟩
  have hlog := (isLittleO_log_rpow_atTop (show 0 < δ/2 by positivity)).bound
    (show (0 : ℝ) < 1 by norm_num)
  filter_upwards [hlog,eventually_ge_atTop (1 : ℝ)] with T hTlog hT
  have hT₀ : 0 < T := zero_lt_one.trans_le hT
  have hT₁ : 1 ≤ T^(δ/2) := Real.one_le_rpow hT (by positivity)
  have hlogT : Real.log T ≤ T^(δ/2) := by
    simpa only [one_mul,Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg hT),
      abs_of_nonneg (Real.rpow_nonneg hT₀.le _)] using hTlog
  have hlogT3 : Real.log (T+3) ≤ Real.log 4+Real.log T := by
    rw [← Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) hT₀.ne']
    exact Real.log_le_log (by positivity) (by linarith)
  have haux : 8*(B+D*Real.log (T+3)) ≤ E*T^(δ/2) := by
    have h1 := mul_le_mul_of_nonneg_left hT₁ (by positivity : 0 ≤ B+D*Real.log 4)
    have h2 := mul_le_mul_of_nonneg_left hlogT hD.le
    dsimp only [E]
    nlinarith only [h1,h2,mul_le_mul_of_nonneg_left hlogT3 hD.le]
  have hbase : 0 ≤ 8*(B+D*Real.log (T+3)) := by
    have := Real.log_nonneg (show 1 ≤ T+3 by linarith)
    positivity
  refine (h T hT).trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hbase haux 2)
    (by positivity : 0 ≤ 6*T)).trans_eq ?_)
  have hp : (T^(δ/2))^2 = T^δ := by
    rw [← Real.rpow_natCast _ 2,← Real.rpow_mul hT₀.le]
    congr 1
    norm_num
  rw [mul_pow,hp,Real.rpow_add hT₀,Real.rpow_one]
  ring


theorem eventually_fermatPsiLongFullExceptional_le (hRH : RiemannHypothesis) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, ∀ Y : ℝ,
      X^(1/2 : ℝ) ≤ Y → Y ≤ X^(3/5 : ℝ) →
      volume (fermatPsiStripExceptional X (Y/64)
        (fermatPsiZeroSum (fermatZetaZeros (fermatPsiLongHeight X Y)) (Y/(16*X)))) ≤
        ENNReal.ofReal (C*X^ε*(X/Y)) := by
  let u := min (ε/2) (1/12 : ℝ)
  have hu : 0 < u := lt_min (by positivity : 0 < ε/2) (by norm_num)
  obtain ⟨A,hA,hM⟩ := exists_fermatPsiFullSecondMoment_le_pairCount hRH
  obtain ⟨B,hB,hE⟩ := eventually_fermatPsiFullPairCount_le_rpow (δ := u) hu
  obtain ⟨R,hR⟩ := eventually_atTop.mp hE
  refine ⟨16*A*B,by positivity,?_⟩
  filter_upwards [eventually_fermatPsiLongHeight_bounds hu (min_le_right _ _) R,
    eventually_ge_atTop (1 : ℝ)] with X hH hX Y hYlo hYhi
  let T := fermatPsiLongHeight X Y
  let d := Y/(16*X)
  obtain ⟨hY,hT,hTx,_,_,hLog⟩ := hH Y hYlo hYhi
  have hX₀ : 0 < X := zero_lt_one.trans_le hX
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hRT : R ≤ T := (le_max_right 2 R).trans hT
  have hTu : T^u ≤ X^u := by
    have hT₀ : 0 ≤ T := (zero_le_two.trans (le_max_left 2 R)).trans hT
    exact Real.rpow_le_rpow hT₀ (by linarith only [hTx]) hu.le
  have hp : X^u*X^u ≤ X^ε := by
    rw [← Real.rpow_add hX₀]
    exact Real.rpow_le_rpow_of_exponent_le hX (by linarith only [min_le_left (ε/2) (1/12 : ℝ)])
  have hTpos : 0 < T := (zero_lt_two.trans_le (le_max_left 2 R)).trans_le hT
  have hTp : T^(1+u) ≤ X^ε*(X/Y) := by
    rw [Real.rpow_add hTpos,Real.rpow_one]
    calc
      _ ≤ T*X^u := mul_le_mul_of_nonneg_left hTu hTpos.le
      _ = (X/Y)*((Real.log X)^4*X^u) := by dsimp [T,fermatPsiLongHeight]; ring
      _ ≤ (X/Y)*X^ε := mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_right hLog (Real.rpow_nonneg hX₀.le _)).trans hp)
        (div_nonneg hX₀.le hY.le)
      _ = _ := mul_comm _ _
  have H : fermatPsiNormMoment X 2 (fermatPsiZeroSum (fermatZetaZeros T) d) ≤
      ENNReal.ofReal (A*B*d^2*X^2*T^(1+u)) :=
    (hM T d X hX hd).trans (ENNReal.ofReal_le_ofReal
      ((mul_le_mul_of_nonneg_left (hR T hRT) (by positivity : 0 ≤ A*d^2*X^2)).trans_eq (by ring)))
  refine (fermatPsiStripExceptional_measure_le (by positivity : 0 < Y/64)
    (continuous_fermatPsiZeroSum (Subset.rfl : fermatZetaZeros T ⊆ fermatZetaZeros T) d) H).trans (ENNReal.ofReal_le_ofReal ?_)
  have he : (A*B*d^2*X^2*T^(1+u))/(Y/64)^2 = 16*A*B*T^(1+u) := by
    dsimp [d]
    field_simp
    ring
  rw [he]
  exact (mul_le_mul_of_nonneg_left hTp (by positivity : 0 ≤ 16*A*B)).trans_eq (by ring)

/-- For the actual continuous deficits, a square-root length gives a
square-root exceptional measure, up to arbitrary power slack. -/
theorem eventually_fullDeficitMeasure_rh (h : RiemannHypothesis) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, ∀ Y : ℝ,
      X^(1/2 : ℝ) ≤ Y → Y ≤ X^(3/5 : ℝ) →
      volume (fermatPsiDeficitSet X Y) ≤ ENNReal.ofReal (C*X^ε*(X/Y)) := by
  obtain ⟨C,hC,he⟩ := eventually_fermatPsiLongFullExceptional_le h hε
  refine ⟨C,hC,?_⟩
  filter_upwards [he,eventually_fermatPsiDeficit_subset_longZeroExceptional] with X hb hs Y hy hz
  exact (measure_mono (hs Y hy hz)).trans (hb Y hy hz)

end FermatRank
