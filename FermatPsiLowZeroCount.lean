module
public import FermatPsiSecondMoment
public import PrimeOrdinaryXiMultiplicity
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

/-! # The unconditional low-strip second moment from multiplicity counts -/

namespace FermatRank

open Filter Finset Complex.Hadamard
open scoped Classical ENNReal Topology

private theorem fermatZetaZeros_mem_ordinaryCriticalZeroValues {T : ℝ} {ρ : ℂ}
    (hρ : ρ ∈ fermatZetaZeros T) :
    ρ ∈ PrimeShifts.ordinaryCriticalZeroValues (T+1) := by
  have h : ρ ∈ riemannZeta.zeroes_rect (Set.Ioo 0 1) (Set.Icc (-T) T) := by
    simpa only [fermatZetaZeros,Set.Finite.mem_toFinset] using hρ
  refine PrimeShifts.mem_ordinaryCriticalZeroValues_iff.mpr ⟨h.2.2,h.1.1,h.1.2,?_⟩
  have hh : |ρ.im| ≤ T := abs_le.mpr h.2.1
  linarith

theorem fermat_order_eq_analyticOrderNatAt {ρ : ℂ} (hρ : ρ ≠ 1) :
    riemannZeta.order ρ = (analyticOrderNatAt riemannZeta ρ : ℤ) := by
  have ha := riemannZeta_analyticOn_compl_one ρ hρ
  have hf := PrimeShifts.riemann_zeta_analytic_order_finite hρ
  rw [riemannZeta.order,ha.meromorphicOrderAt_eq,← Nat.cast_analyticOrderNatAt hf]
  rfl

/-- The finite occurrence index counts each Fermat zero with its full
multiplicity. Enlarging the open cutoff by one includes the closed endpoints. -/
theorem fermat_sum_zeta_weights_eq_ordinary_indices {R : Type*} [Ring R]
    {T : ℝ} (s : Finset ℂ) (hs : s ⊆ fermatZetaZeros T) (f : ℂ → R) :
    (∑ ρ ∈ s, (riemannZeta.order ρ : R) * f ρ) =
      ∑ p ∈ (PrimeShifts.ordinaryCriticalZeroIndices (T+1)).filter
        (fun p => divisorZeroIndex₀_val p ∈ s), f (divisorZeroIndex₀_val p) := by
  let indices := PrimeShifts.ordinaryCriticalZeroIndices (T+1)
  let selected := indices.filter fun p => divisorZeroIndex₀_val p ∈ s
  have hmaps : ∀ p ∈ selected, divisorZeroIndex₀_val p ∈ s :=
    fun p hp => (mem_filter.mp hp).2
  change _ = ∑ p ∈ selected, f (divisorZeroIndex₀_val p)
  calc
    _ = ∑ ρ ∈ s, ∑ p ∈ selected with divisorZeroIndex₀_val p = ρ,
          f (divisorZeroIndex₀_val p) := by
      apply sum_congr rfl
      intro ρ hρ
      have hne : ρ ≠ 1 := by
        intro he
        have hh := (fermatZetaZeros_realPart (hs hρ)).2
        simp [he] at hh
      have hF : (selected.filter fun p => divisorZeroIndex₀_val p = ρ) =
          indices.filter (fun p => divisorZeroIndex₀_val p = ρ) := by
        ext p
        simp only [selected,mem_filter]
        constructor
        · exact fun h => ⟨h.1.1,h.2⟩
        · rintro ⟨hp,he⟩
          exact ⟨⟨hp,he.symm ▸ hρ⟩,he⟩
      have hc := PrimeShifts.ordinary_critical_zero_fiber_card
        (fermatZetaZeros_mem_ordinaryCriticalZeroValues (hs hρ))
      calc
        _ = ∑ _p ∈ selected with divisorZeroIndex₀_val _p = ρ, f ρ := by
          simp only [hF,sum_const,nsmul_eq_mul,indices,hc,fermat_order_eq_analyticOrderNatAt hne,
            Int.cast_natCast]
        _ = _ := sum_congr rfl (fun p hp => by rw [(mem_filter.mp hp).2])
    _ = _ := sum_fiberwise_of_maps_to hmaps (fun p => f (divisorZeroIndex₀_val p))

/-- The actual weighted cardinal equals the corresponding restricted
ordinary occurrence count. -/
theorem fermat_sum_zeta_orders_eq_ordinary_indices {T : ℝ} (s : Finset ℂ)
    (hs : s ⊆ fermatZetaZeros T) :
    (∑ ρ ∈ s, (riemannZeta.order ρ : ℝ)) =
      (((PrimeShifts.ordinaryCriticalZeroIndices (T+1)).filter fun p =>
        divisorZeroIndex₀_val p ∈ s).card : ℝ) := by
  simpa using fermat_sum_zeta_weights_eq_ordinary_indices s hs (fun _ => (1 : ℝ))

/-- The proved local zero count transfers to the actual weighted Fermat set. -/
theorem exists_fermat_zeta_local_order_sum_le :
    ∃ B D : ℝ, 0 < B ∧ 0 < D ∧ ∀ (T t : ℝ) (s : Finset ℂ),
      s ⊆ fermatZetaZeros T →
      (∀ ρ ∈ s, |t-ρ.im| < 1) →
      (∑ ρ ∈ s, (riemannZeta.order ρ : ℝ)) ≤ 8*(B+D*Real.log (|t|+2)) := by
  obtain ⟨B,D,hB,hD,h⟩ := PrimeShifts.ordinary_local_count
  refine ⟨B,D,hB,hD,?_⟩
  intro T t s hs ht
  rw [fermat_sum_zeta_orders_eq_ordinary_indices s hs]
  exact h (T+1) t _ (filter_subset _ _) (fun p hp => ht _ (mem_filter.mp hp).2)

private theorem fermat_ordinate_abs_le {T : ℝ} {ρ : ℂ} (hρ : ρ ∈ fermatZetaZeros T) :
    |ρ.im| ≤ T := by
  have h : ρ ∈ riemannZeta.zeroes_rect (Set.Ioo 0 1) (Set.Icc (-T) T) := by
    simpa only [fermatZetaZeros,Set.Finite.mem_toFinset] using hρ
  exact abs_le.mpr h.2.1

/-- The actual truncated primitive equals the ordinary occurrence sum
with the same inclusive height cutoff, for real base points. -/
theorem fermatZetaPrimitive_eq_ordinary_closed (T x : ℝ) :
    fermatZetaPrimitive T x =
      ∑ p ∈ (PrimeShifts.ordinaryCriticalZeroIndices (T+1)).filter
        (fun p => |(divisorZeroIndex₀_val p).im| ≤ T),
        (x : ℂ)^(divisorZeroIndex₀_val p) / divisorZeroIndex₀_val p := by
  let indices := PrimeShifts.ordinaryCriticalZeroIndices (T+1)
  have he : indices.filter (fun p => divisorZeroIndex₀_val p ∈ fermatZetaZeros T) =
      indices.filter (fun p => |(divisorZeroIndex₀_val p).im| ≤ T) := by
    ext p
    simp only [mem_filter]
    exact and_congr_right (fun hp => ⟨fermat_ordinate_abs_le,fun hT => by
      have h := PrimeShifts.mem_ordinaryCriticalZeroValues_iff.mp
        (mem_image_of_mem divisorZeroIndex₀_val hp)
      have h' : divisorZeroIndex₀_val p ∈ riemannZeta.zeroes_rect (Set.Ioo 0 1) (Set.Icc (-T) T) :=
        ⟨⟨h.2.1,h.2.2.1⟩,abs_le.mp hT,h.1⟩
      simpa only [fermatZetaZeros,Set.Finite.mem_toFinset] using h'⟩)
  unfold fermatZetaPrimitive
  simp_rw [show ∀ ρ : ℂ, (x : ℂ)^ρ/ρ*(riemannZeta.order ρ : ℂ) =
    (riemannZeta.order ρ : ℂ)*((x : ℂ)^ρ/ρ) from fun ρ => mul_comm _ _]
  rw [fermat_sum_zeta_weights_eq_ordinary_indices _ (Subset.rfl) _,he]

/-- Simultaneous local and total weighted zero counts. The unit-width
fibers of the ordinate floor partition the whole signed height interval. -/
theorem exists_fermat_weighted_zeta_counts :
    ∃ B D : ℝ, 0 < B ∧ 0 < D ∧
      (∀ (T t : ℝ) (s : Finset ℂ), s ⊆ fermatZetaZeros T →
        (∀ ρ ∈ s, |t-ρ.im| < 1) →
        (∑ ρ ∈ s, (riemannZeta.order ρ : ℝ)) ≤ 8*(B+D*Real.log (|t|+2))) ∧
      (∀ (T : ℝ), 1 ≤ T → ∀ s : Finset ℂ, s ⊆ fermatZetaZeros T →
        (∑ ρ ∈ s, (riemannZeta.order ρ : ℝ)) ≤ 3*T*(8*(B+D*Real.log (T+3)))) := by
  obtain ⟨B,D,hB,hD,h⟩ := exists_fermat_zeta_local_order_sum_le
  refine ⟨B,D,hB,hD,h,?_⟩
  intro T hT s hs
  let w (ρ : ℂ) := (riemannZeta.order ρ : ℝ)
  let A := 8*(B+D*Real.log (T+3))
  have hA : 0 ≤ A := by
    dsimp only [A]
    have hl : 0 ≤ Real.log (T+3) := Real.log_nonneg (by linarith)
    positivity
  have hmass (t : ℝ) (ht : |t| ≤ T+1) (u : Finset ℂ)
      (hu : u ⊆ s) (hl : ∀ ρ ∈ u, |t-ρ.im| < 1) :
      (∑ ρ ∈ u, w ρ) ≤ A :=
    (h T t u (hu.trans hs) hl).trans (by
      have hl' := Real.log_le_log (by positivity : 0 < |t|+2) (show |t|+2 ≤ T+3 by linarith)
      exact mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_mul_of_nonneg_left hl' hD.le) B)
        (by norm_num))
  let N := ⌊2*T⌋₊ + 1
  let label (ρ : ℂ) := ⌊ρ.im+T⌋₊
  have hmap : ∀ ρ ∈ s, label ρ ∈ range N := by
    intro ρ hρ
    have ht := abs_le.mp (fermat_ordinate_abs_le (hs hρ))
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono (by linarith only [ht.2])))
  have htotal : (∑ ρ ∈ s, w ρ) ≤ 3*T*A := by
    rw [← sum_fiberwise_of_maps_to hmap w]
    calc
      _ ≤ ∑ k ∈ range N, A := by
        apply sum_le_sum
        intro k hk
        have hk' : (k : ℝ) ≤ 2*T :=
          (Nat.cast_le.mpr (Nat.le_of_lt_succ (mem_range.mp hk))).trans
            (Nat.floor_le (by linarith))
        refine hmass ((k:ℝ)-T) ?_ (s.filter fun ρ => label ρ = k) (filter_subset _ _) ?_
        · apply abs_le.mpr
          constructor <;> linarith only [hk',Nat.cast_nonneg (α := ℝ) k]
        · intro ρ hρ
          have ⟨h₀, hk₀⟩ := mem_filter.mp hρ
          have hγ := abs_le.mp (fermat_ordinate_abs_le (hs h₀))
          have h₁ := Nat.floor_le (show 0 ≤ ρ.im+T by linarith only [hγ.1])
          have h₂ := Nat.lt_floor_add_one (ρ.im+T)
          change ⌊ρ.im+T⌋₊ = k at hk₀
          rw [hk₀] at h₁ h₂
          apply abs_lt.mpr
          constructor <;> linarith
      _ = (N:ℝ)*A := by simp
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ hA
        dsimp only [N]
        rw [Nat.cast_add,Nat.cast_one]
        linarith only [Nat.floor_le (show 0 ≤ 2*T by linarith),hT]
  exact htotal

/-- The signed weighted pair count is at most a constant times
`T(1+log(T+3))²`. Closed unit-radius neighborhoods use two strict
unit neighborhoods, including when a gap equals one. -/
theorem exists_fermatPsiLowPairCount_le_log_sq :
    ∃ B D : ℝ, 0 < B ∧ 0 < D ∧ ∀ T : ℝ, 1 ≤ T →
      fermatPsiLowPairCount T ≤ 6*T*(8*(B+D*Real.log (T+3)))^2 := by
  obtain ⟨B,D,hB,hD,h,htotal⟩ := exists_fermat_weighted_zeta_counts
  refine ⟨B,D,hB,hD,?_⟩
  intro T hT
  let s := fermatPsiLowZeros T
  let w (ρ : ℂ) := (riemannZeta.order ρ : ℝ)
  let A := 8*(B+D*Real.log (T+3))
  have hA : 0 ≤ A := by
    dsimp only [A]
    have hl : 0 ≤ Real.log (T+3) := Real.log_nonneg (by linarith)
    positivity
  have hs : s ⊆ fermatZetaZeros T := filter_subset _ _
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
    have hr := fermat_ordinate_abs_le (hs hρ)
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
  exact (fermatPsiLowPairCount_le_of_weightedCounts
    (by positivity : 0 ≤ 2*A) hlocal (htotal T hT s hs)).trans_eq (by ring)

/-- The actual unit-scale pair count is `O(T^(1+δ))` for every positive
power margin. -/
theorem eventually_fermatPsiLowPairCount_le_rpow {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop,
      fermatPsiLowPairCount T ≤ C*T^(1+δ) := by
  obtain ⟨B,D,hB,hD,h⟩ := exists_fermatPsiLowPairCount_le_log_sq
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
    norm_num <;> ring
  rw [mul_pow,hp,Real.rpow_add hT₀,Real.rpow_one]
  ring

/-- The low-strip second-moment input follows unconditionally from the
proved multiplicity bounds and the Gaussian square estimate. -/
theorem fermatPsiLowSecondMoment (ν : ℝ) : FermatPsiLowSecondMoment ν := by
  intro δ hδ
  obtain ⟨C,hC,hMoment⟩ := exists_fermatPsiLowSecondMoment_le_pairCount
  obtain ⟨D,hD,hPair⟩ := eventually_fermatPsiLowPairCount_le_rpow hδ
  obtain ⟨R,hR⟩ := eventually_atTop.mp hPair
  refine ⟨C*D, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (max 1 (R^2)),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ))] with X hX hLog T hT j _
  have hX₁ : 1 ≤ X := (le_max_left _ _).trans hX
  have hX₀ : 0 < X := zero_lt_one.trans_le hX₁
  have hS : 1 ≤ fermatPredictionCap ν X :=
    Real.one_le_exp_iff.mpr (Real.rpow_nonneg (zero_le_one.trans hLog) _)
  have hR₁ : R ≤ Real.sqrt X := (Real.le_sqrt_of_sq_le ((le_max_right _ _).trans hX))
  have hT₁ : R ≤ T := by
    calc
      R ≤ Real.sqrt X := hR₁
      _ ≤ Real.sqrt X*((fermatPredictionCap ν X)^4*(Real.log X)^4) :=
        le_mul_of_one_le_right (Real.sqrt_nonneg X)
          (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hS) (one_le_pow₀ hLog))
      _ ≤ T := by simpa only [fermatPsiTruncationHeight,mul_assoc] using hT.1
  let d := fermatShortPsiGridLength ν X j
  have hd : 0 ≤ d := by dsimp [d,fermatShortPsiGridLength,fermatShortPsiScale]; positivity
  refine (hMoment T d X hX₁ hd).trans (ENNReal.ofReal_le_ofReal ?_)
  exact (mul_le_mul_of_nonneg_left (hR T hT₁) (by positivity : 0 ≤ C*d^2*X^2)).trans_eq (by ring)

/-- Equation (3.3) after both raw moment convolutions and the low-strip
density loss have been discharged. -/
theorem fermatRestartShortCount_of_formula_high_tail_affine_energy {ν : ℝ}
    (hν : 0 < ν) (hν' : ν < 1/3)
    (hformula : FermatPsiTruncatedFormula ν) (hhigh : FermatPsiHighZeroTail ν)
    (henergy : FermatPsiAffineEnergyBound ν) :
    FermatRestartShortCount ν :=
  fermatRestartShortCount_of_affine_zeta_energy hν hν' hformula hhigh (fermatPsiLowSecondMoment ν) henergy

end FermatRank
