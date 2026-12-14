module
public import FermatShortPsiGrid
public import FermatUniformPrimePower
@[expose] public section

/-! # Uniform removal of higher powers and logarithmic weights in (3.3) -/

namespace FermatRank

open Finset Filter
open scoped Classical

theorem mangoldtWindow_eq_psi_difference (n : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    mangoldtWindow n ⌊y⌋₊ = Chebyshev.psi ((n : ℝ)+y)-Chebyshev.psi n := by
  unfold Chebyshev.psi
  rw [add_comm (n : ℝ), Nat.floor_add_natCast hy, Nat.floor_natCast]
  have hsub : Ioc 0 n ⊆ Ioc 0 (⌊y⌋₊+n) := by
    intro a ha
    obtain ⟨hal,har⟩ := mem_Ioc.mp ha
    exact mem_Ioc.mpr ⟨hal, har.trans (Nat.le_add_left _ _)⟩
  have hset : sdiff (Ioc 0 (⌊y⌋₊+n)) (Ioc 0 n) = Ioc n (n+⌊y⌋₊) := by
    apply Finset.ext
    intro i
    constructor
    · intro hi
      obtain ⟨hin,hnot⟩ := Finset.mem_sdiff.mp hi
      obtain ⟨hi0,hiU⟩ := Finset.mem_Ioc.mp hin
      have hiL : n < i := lt_of_not_ge (fun h => hnot (Finset.mem_Ioc.mpr ⟨hi0,h⟩))
      exact Finset.mem_Ioc.mpr ⟨hiL,by omega⟩
    · intro hi
      obtain ⟨hiL,hiU⟩ := Finset.mem_Ioc.mp hi
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega,by omega⟩,
        fun hm => hiL.not_ge (Finset.mem_Ioc.mp hm).2⟩
  rw [← sum_sdiff_eq_sub hsub, hset]
  rfl

/-- The existing integer weighted-to-prime inequality also holds at
real lengths. Flooring both count endpoints contributes at most two
units of weighted error. -/
theorem shortCountError_mul_log_le_relative_to_psi (n : ℕ) (hn : 2 ≤ n) {y : ℝ} (hy : 0 ≤ y) :
    fermatShortCountError n y * Real.log n ≤
      |Chebyshev.psi ((n : ℝ)+y)-Chebyshev.psi n-y| +
      nonprimeWindowWeight n ⌊y⌋₊ + (⌊y⌋₊ : ℝ)^2/n + 2 := by
  let t := ⌊y⌋₊
  let L := Real.log (n : ℝ)
  let F : ℝ := primeSuccessorCount n y
  have hL : 0 < L := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hf : F = primeWindowCount n t := by
    unfold F primeSuccessorCount primeWindowCount
    rw [add_comm (n : ℝ), Nat.floor_add_natCast hy, add_comm ⌊y⌋₊ n]
  have ht : (t : ℝ) ≤ y := Nat.floor_le hy
  have ht' : y-(t : ℝ) ≤ 1 := by linarith [Nat.lt_floor_add_one y]
  have hfloor : |y-(t : ℝ)| ≤ 1 := by rwa [abs_of_nonneg (sub_nonneg.mpr ht)]
  have hb := prime_discrepancy_le_mangoldt n t hn
  rw [mangoldtWindow_eq_psi_difference n hy, ← hf] at hb
  have hweighted : |Chebyshev.psi ((n : ℝ)+y)-Chebyshev.psi n-(t : ℝ)| ≤
      |Chebyshev.psi ((n : ℝ)+y)-Chebyshev.psi n-y| + 1 := by
    rw [show Chebyshev.psi ((n : ℝ)+y)-Chebyshev.psi n-(t : ℝ) =
      (Chebyshev.psi ((n : ℝ)+y)-Chebyshev.psi n-y)+(y-(t : ℝ)) by ring]
    exact (abs_add_le _ _).trans (add_le_add le_rfl hfloor)
  have hchange : |F-y/L| *L ≤ |F-(t : ℝ)/L| *L+1 := by
    have heq : F-y/L = (F-(t : ℝ)/L)-(y-(t : ℝ))/L := by ring
    rw [heq]
    calc
      _ ≤ (|(F-(t : ℝ)/L)|+|(y-(t : ℝ))/L|)*L :=
        mul_le_mul_of_nonneg_right (abs_sub _ _) hL.le
      _ ≤ _ := by
        rw [add_mul,abs_of_nonneg (div_nonneg (sub_nonneg.mpr ht) hL.le),
          div_mul_cancel₀ _ hL.ne']
        linarith
  exact hchange.trans (by linarith only [hb,hweighted])

theorem shortPsi_weight_correction_le {X y : ℝ} (hX : 4 ≤ X) (hL : 3 ≤ Real.log X)
    {n : ℕ} (hn : X ≤ (n : ℝ)) (hn3 : (n : ℝ) ≤ 3*X)
    (hy : 0 ≤ y) (hy' : y ≤ X^(3/5 : ℝ)) :
    nonprimeWindowWeight n ⌊y⌋₊+(⌊y⌋₊ : ℝ)^2/n+2 ≤ 32*Real.log X*X^(1/3 : ℝ) := by
  let t := ⌊y⌋₊
  let b : ℝ := (n+t : ℕ)
  let P := Real.sqrt X
  let L := Real.log X
  let Q : ℝ := ((2*Nat.sqrt n : ℕ) : ℝ)
  let W := X^(1/3 : ℝ)
  have hx : 0 < X := by linarith
  have hx1 : 1 ≤ X := by linarith
  have hn0 := hx.trans_le hn
  have hn2 : 2 ≤ n := by exact_mod_cast (show (2 : ℝ) ≤ n by linarith)
  have hP2 : 2 ≤ P := by
    have h := Real.sqrt_le_sqrt hX
    norm_num at h
    exact h
  have hP : 0 < P := by linarith
  have hL0 : 0 < L := by dsimp [L]; linarith
  have hL1 : 1 ≤ L := by dsimp [L]; linarith
  have hW1 : 1 ≤ W := Real.one_le_rpow hx1 (by norm_num)
  have hW0 : 0 ≤ W := by linarith
  have ht : (t : ℝ) ≤ X^(3/5 : ℝ) := (Nat.floor_le hy).trans hy'
  have htX : (t : ℝ) ≤ X := ht.trans (by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (3/5 : ℝ) ≤ 1))
  have hb1 : 1 ≤ b := by dsimp [b]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) t]
  have hb4 : b ≤ 4*X := by dsimp [b]; push_cast; linarith
  have hlogb : Real.log b ≤ 2*L := by
    have hh := Real.log_le_log (show 0 < b by linarith) hb4
    rw [Real.log_mul (by norm_num) hx.ne'] at hh
    have h4 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)
    dsimp [L]
    linarith
  have hlogb0 : 0 ≤ Real.log b := Real.log_nonneg hb1
  have hQ : P ≤ Q := by
    have hns : (1 : ℝ) ≤ (Nat.sqrt n : ℝ) := by exact_mod_cast
      (show 1 ≤ Nat.sqrt n from Nat.sqrt_pos.mpr (show 0 < n by omega))
    have hf : (n : ℝ) ≤ ((Nat.sqrt n : ℝ)+1)^2 := by
      exact_mod_cast (Nat.lt_succ_sqrt' n).le
    have hroot : Real.sqrt (n : ℝ) ≤ (Nat.sqrt n : ℝ)+1 :=
      (Real.sqrt_le_iff).2 ⟨by positivity, hf⟩
    refine (Real.sqrt_le_sqrt hn).trans (hroot.trans ?_)
    dsimp [Q]
    push_cast
    linarith
  have htc : (t : ℝ)/Q ≤ W := calc
    _ ≤ X^(3/5 : ℝ)/P := (div_le_div_of_nonneg_right ht (hP.trans_le hQ).le).trans
      (div_le_div_of_nonneg_left (by positivity) hP hQ)
    _ = X^(1/10 : ℝ) := by dsimp [P]; rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hx]; congr 1; norm_num
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
  have hfirst : ((t : ℝ)/Q+1)*Real.log b ≤ 4*L*W := calc
    _ ≤ (W+1)*(2*L) := mul_le_mul (add_le_add htc le_rfl) hlogb hlogb0 (by positivity)
    _ ≤ (2*W)*(2*L) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = _ := by ring
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog4 : Real.log 4 = 2*Real.log 2 := by
    rw [show (4 : ℝ) = 2*2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    ring
  have hpow : b^(1/3 : ℝ) ≤ 4*W := calc
    _ ≤ (4*X)^(1/3 : ℝ) := Real.rpow_le_rpow (by linarith) hb4 (by norm_num)
    _ = (4 : ℝ)^(1/3 : ℝ)*W := by rw [Real.mul_rpow (by norm_num) hx.le]
    _ ≤ _ := by
      have hd : (4 : ℝ)^(1/3 : ℝ) ≤ 4 := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
          (by norm_num : (1 : ℝ) ≤ 4) (by norm_num : (1/3 : ℝ) ≤ 1)
      exact mul_le_mul_of_nonneg_right hd hW0
  have hsecond : (⌊Real.log b/Real.log 2⌋₊ : ℝ)*Real.log 4*b^(1/3 : ℝ) ≤ 16*L*W := calc
    _ ≤ ((2*L)/Real.log 2)*Real.log 4*(4*W) := by
      apply mul_le_mul _ hpow (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_right ((Nat.floor_le (div_nonneg hlogb0 hlog2.le)).trans
        (div_le_div_of_nonneg_right hlogb hlog2.le)) (Real.log_nonneg (by norm_num))
    _ = _ := by rw [hlog4]; field_simp; norm_num
  have hthird : (t : ℝ)^2/(n : ℝ) ≤ W := calc
    _ ≤ (X^(3/5 : ℝ))^2/X :=
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) ht 2) hn0.le).trans
        (div_le_div_of_nonneg_left (by positivity) hx hn)
    _ = X^(1/5 : ℝ) := calc
      _ = X^(3/5 * (2 : ℕ) : ℝ) / X^(1 : ℝ) := by
        rw [Real.rpow_mul_natCast hx.le, Real.rpow_one]
      _ = _ := by rw [← Real.rpow_sub hx]; congr 1; norm_num
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
  have hcor := nonprime_window_uniform_bound n t n (n+t) hn2 le_rfl le_rfl
  change nonprimeWindowWeight n t ≤ ((t : ℝ)/Q+1)*Real.log b +
    (⌊Real.log b/Real.log 2⌋₊ : ℝ)*Real.log 4*b^(1/3 : ℝ) at hcor
  refine (add_le_add (add_le_add (hcor.trans (add_le_add hfirst hsecond)) hthird) (le_rfl : (2 : ℝ) ≤ 2)).trans ?_
  nlinarith only [hL1,hW1,mul_nonneg (sub_nonneg.mpr hL1) hW0]

/-- The local higher-power, prime-log, and floor errors are bounded by one
weighted budget on the full range of lengths in (3.3). -/
theorem eventually_shortCountError_le_psi_budget {ν : ℝ} (hν : ν < 1) :
    ∀ᶠ X : ℝ in atTop, ∀ n : ℕ, X ≤ (n : ℝ) → (n : ℝ) ≤ 3*X → ∀ y : ℝ, 0 ≤ y →
      y ≤ 10*Real.sqrt X*fermatPredictionCap ν X*Real.log X →
      fermatShortCountError n y * Real.log n ≤
        |Chebyshev.psi ((n : ℝ)+y)-Chebyshev.psi n-y| + fermatShortPsiScale ν X := by
  have hy := eventually_fermatShortWindowLength_le (ν := ν) (κ := 3/5) (K := 10) hν
    (by norm_num) (by norm_num)
  have hlog := eventually_log_le_mul_rpow (t := 1/15) (c := 1/32) (by norm_num) (by norm_num)
  have hU := eventually_rpow_le_fermatShortPsiScale (ν := ν) (κ := 2/5) hν (by norm_num)
  filter_upwards [hy,hlog,hU, eventually_ge_atTop (4 : ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (3 : ℝ))] with X hlen hl hscale hx hL n hn hn3 y hy0 hyl
  have hx0 : 0 < X := by linarith
  have hn2 : 2 ≤ n := by exact_mod_cast (show (2 : ℝ) ≤ n by linarith)
  have hc := shortPsi_weight_correction_le hx hL hn hn3 hy0 (hyl.trans hlen)
  have hdom : 32*Real.log X*X^(1/3 : ℝ) ≤ fermatShortPsiScale ν X := calc
    _ ≤ 32*((1/32)*X^(1/15 : ℝ))*X^(1/3 : ℝ) := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hl (by norm_num)) (by positivity)
    _ = X^(2/5 : ℝ) := by rw [show (32 : ℝ) * (1 / 32 * X^(1/15 : ℝ)) = X^(1/15 : ℝ) by ring,
      ← Real.rpow_add hx0]; congr 1; norm_num
    _ ≤ _ := hscale
  have hb := shortCountError_mul_log_le_relative_to_psi n hn2 hy0
  linarith only [hb,hc.trans hdom]

/-- The fixed-relative-length Chebyshev measure bounds on the manuscript
grid supply the full all-length prime-count input (3.3). -/
theorem fermatRestartShortCount_of_shortPsiGridMeasure {ν : ℝ} (hν : ν < 1)
    (hsource : FermatShortPsiGridMeasure ν) : FermatRestartShortCount ν := by
  intro ε hε
  obtain ⟨C,hC,h⟩ := eventually_card_shortPsiBadAdditiveStarts_le_of_gridMeasure hν hε hsource
  refine ⟨C+1, by linarith, ?_⟩
  filter_upwards [h,eventually_shortCountError_le_psi_budget hν, eventually_ge_atTop (2 : ℝ)] with
    X hX hcor hX2
  let U := fermatShortPsiScale ν X
  have hx : 0 < X := by linarith
  have hL : 0 < Real.log X := Real.log_pos (by linarith)
  dsimp only
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_))
    (hX.trans (mul_le_mul_of_nonneg_right (by linarith : C ≤ C+1) (by positivity)))
  intro n hn
  obtain ⟨hnI,y,hy,hy',herr⟩ := mem_filter.mp hn
  obtain ⟨hnL,hnU⟩ := mem_Icc.mp hnI
  have hnX := Nat.ceil_le.mp hnL
  have hn3 := (Nat.le_floor_iff (show 0 ≤ 3*X by positivity)).1 hnU
  have hl := Real.log_le_log hx hnX
  have ht : (C+1)*U < fermatShortCountError n y*Real.log X := by
    apply (div_lt_iff₀ hL).1
    convert herr using 1
    dsimp [U,fermatShortPsiScale]
    ring
  have hnerr := ht.trans_le (mul_le_mul_of_nonneg_left hl (abs_nonneg _))
  exact mem_filter.mpr ⟨hnI,y,hy,hy',by linarith only [hnerr,hcor n hnX hn3 y hy hy']⟩

end FermatRank
