module
public import FermatRelativeLogRH
public import FermatSqrtDeficitRH

@[expose] public section

/-! # From a variable additive deficit to finitely many relative lengths -/

namespace FermatRank
open Filter Finset Real
open scoped Classical

/-- For fixed tolerance the grid is independent of the size of X. Use
the lower grid point because the deficit is one-sided. -/
private theorem relative_grid_of_psi_deficit {X δ y : ℝ} (hx : 0 < X) (hδ : 0 < δ)
    {n : ℕ} (hn : X ≤ (n:ℝ)) (hn' : (n:ℝ) ≤ 3*X)
    (hy : 0 ≤ y) (hy' : y ≤ 8*√X)
    (hψ : Chebyshev.psi ((n:ℝ)+y)-Chebyshev.psi n ≤ y-δ*√X/2) :
    ∃ j ∈ Icc 1 ⌊128/δ⌋₊, n ∈ fermatRelativePsiBadIntegers X
      ((j:ℝ)*(δ*√X/16)/X) (δ*√X/4) := by
  let U := δ*√X/16
  let s := (n:ℝ)*U/X
  let j := ⌊y/s⌋₊
  let d := (j:ℝ)*U/X
  have hU : 0 < U := by dsimp [U]; positivity
  have hn0 := hx.trans_le hn
  have hs : 0 < s := by dsimp [s]; positivity
  have hs1 : U ≤ s := (le_div_iff₀ hx).2 (by
    linarith only [mul_le_mul_of_nonneg_right hn hU.le])
  have hs3 : s ≤ 3*U := (div_le_iff₀ hx).2 (by
    linarith only [mul_le_mul_of_nonneg_right hn' hU.le])
  have hj : (j:ℝ)*s ≤ y := (le_div_iff₀ hs).mp (Nat.floor_le (div_nonneg hy hs.le))
  have hgap : y < ((j:ℝ)+1)*s := (div_lt_iff₀ hs).mp (Nat.lt_floor_add_one (y/s))
  have hzero : 0 ≤ Chebyshev.psi ((n:ℝ)+y)-Chebyshev.psi n :=
    sub_nonneg.mpr (Chebyshev.psi_mono (by linarith))
  have hj1 : 1 ≤ j := by
    by_contra! hz
    have he : j = 0 := by omega
    rw [he,Nat.cast_zero] at hgap
    dsimp only [U] at hs3 hU
    linarith only [hgap,hs3,hzero,hψ,hU]
  have hj' : j ≤ ⌊128/δ⌋₊ := by
    apply Nat.le_floor
    apply (le_div_iff₀ hδ).mpr
    apply le_of_mul_le_mul_right _ (by positivity : 0 < √X)
    have ht := mul_le_mul_of_nonneg_left hs1 (Nat.cast_nonneg (α := ℝ) j)
    dsimp only [U] at ht
    linarith only [ht,hj,hy']
  have he : d*(n:ℝ) = j*s := by dsimp [d,s]; ring
  refine ⟨j,mem_Icc.mpr ⟨hj1,hj'⟩,mem_filter.mpr ⟨mem_Icc.mpr
    ⟨Nat.ceil_le.mpr hn,Nat.le_floor hn'⟩,?_⟩⟩
  change δ*√X/4 < |Chebyshev.psi ((1+d)*n)-Chebyshev.psi n-d*n|
  have ht := Chebyshev.psi_mono (show (1+d)*(n:ℝ) ≤ (n:ℝ)+y by linarith only [he,hj])
  dsimp only [U] at hs3 hU
  exact lt_of_lt_of_le (by linarith only [he,ht,hψ,hgap,hs3,hU]) (neg_le_abs _)

theorem eventually_sqrt_short_deficit_log_rh (h : RiemannHypothesis)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
      ((fermatShortDeficitStarts X 8 δ).card:ℝ) ≤ C*√X*(log X)^2 := by
  obtain ⟨C,hC,hc⟩ := eventually_sqrt_relativePsi_card_rh h hδ
  let J := Icc 1 ⌊128/δ⌋₊
  refine ⟨((J.card:ℝ)+1)*C,by positivity,?_⟩
  filter_upwards [hc,eventually_ge_atTop (64:ℝ),
    tendsto_log_atTop.eventually (eventually_ge_atTop (3:ℝ)),
    (tendsto_rpow_atTop (show 0 < (1/10:ℝ) by norm_num)).eventually
      (eventually_ge_atTop (8:ℝ)),eventually_log_le_mul_rpow
        (show 0 < (1/6:ℝ) by norm_num) (show 0 < δ/64 by positivity)]
    with X hcX hX hL ht hlog
  have hx : 0 < X := by linarith
  have hL0 : 0 < log X := by linarith
  have hP : 8 ≤ √X := by have hh := sqrt_le_sqrt hX; norm_num at hh; exact hh
  have hP0 : 0 < √X := by linarith
  let d (j : ℕ) := (j:ℝ)*(δ*√X/16)/X
  let f (j : ℕ) := fermatRelativePsiBadIntegers X (d j) (δ*√X/4)
  have hsub : fermatShortDeficitStarts X 8 δ ⊆ J.biUnion f := by
    intro n hn
    obtain ⟨hn, y,hy,hy',hbad⟩ := mem_filter.mp hn
    have hnX := (Nat.lt_of_floor_lt (mem_Ioc.mp hn).1).le
    have hn3 := (Nat.le_floor_iff (by positivity : 0 ≤ 3*X)).mp (mem_Ioc.mp hn).2
    have hn1 : 1 ≤ n := by exact_mod_cast (show (1:ℝ) ≤ n by linarith)
    have hln := log_le_log hx hnX
    have hpos : 0 < log n := hL0.trans_le hln
    have hyx : y ≤ X^(3/5:ℝ) := calc
      _ ≤ 8*√X := hy'
      _ ≤ X^(1/10:ℝ)*√X := mul_le_mul_of_nonneg_right ht hP0.le
      _ = _ := by rw [sqrt_eq_rpow,← Real.rpow_add hx]; norm_num
    have hc' := shortPsi_weight_correction_le (by linarith : 4 ≤ X) hL hnX hn3 hy hyx
    have hco : 32*log X*X^(1/3:ℝ) ≤ δ*√X/2 := by
      have hb := mul_le_mul_of_nonneg_right hlog (Real.rpow_nonneg hx.le (1/3:ℝ))
      rw [mul_assoc,← Real.rpow_add hx,show (1/6:ℝ)+1/3=1/2 by norm_num,← sqrt_eq_rpow] at hb
      linarith only [hb]
    have hw : primeWindowCount n ⌊y⌋₊ * log n ≤ y-δ*√X := by
      have he : (primeSuccessorCount n y:ℝ) = primeWindowCount n ⌊y⌋₊ := by
        unfold primeSuccessorCount primeWindowCount
        rw [add_comm (n:ℝ), Nat.floor_add_natCast hy, add_comm ⌊y⌋₊ n]
      rw [← he]
      refine (mul_le_mul_of_nonneg_right hbad hpos.le).trans ?_
      rw [sub_mul,div_mul_cancel₀ _ hpos.ne']
      exact sub_le_sub_left ((div_mul_cancel₀ (δ*√X) hL0.ne').symm.le.trans
        (mul_le_mul_of_nonneg_left hln (by positivity))) _
    refine mem_biUnion.mpr (relative_grid_of_psi_deficit hx hδ hnX hn3 hy hy' ?_)
    rw [← mangoldtWindow_eq_psi_difference n hy,mangoldt_window_split]
    linarith only [hw,hco,hc',(weighted_prime_window_variation n ⌊y⌋₊ hn1).2]
  have bound (j : ℕ) (hj : j ∈ J) : ((f j).card : ℝ) ≤ C*√X*(log X)^2 := by
    have hj1 : (0:ℝ) < j := Nat.cast_pos.mpr (mem_Icc.mp hj).1
    have hu : (j:ℝ)*δ ≤ 128 := (le_div_iff₀ hδ).mp
      ((Nat.cast_le.mpr (mem_Icc.mp hj).2).trans (Nat.floor_le (by positivity)))
    have hdx : d j*X ≤ 8*√X := by
      dsimp [d]
      rw [div_mul_cancel₀ _ hx.ne']
      linarith only [mul_le_mul_of_nonneg_right hu hP0.le]
    have hd1 : d j ≤ 1 := by
      apply le_of_mul_le_mul_right _ hx
      nlinarith only [hdx,Real.sq_sqrt hx.le,mul_le_mul_of_nonneg_right hP hP0.le]
    exact hcX (d j) (by dsimp [d]; positivity) hd1 hdx
  calc
    _ ≤ ((∑ j ∈ J, (f j).card:ℕ):ℝ) :=
      Nat.cast_le.mpr ((card_le_card hsub).trans (card_biUnion_le))
    _ ≤ ∑ _j ∈ J, C*√X*(log X)^2 := by rw [Nat.cast_sum]; exact sum_le_sum bound
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      linarith only [show 0 ≤ C*√X*(log X)^2 by positivity]

end FermatRank
