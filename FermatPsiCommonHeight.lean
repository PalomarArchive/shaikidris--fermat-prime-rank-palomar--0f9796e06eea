module
public import FermatPsiInterpolation
public import FermatPsiLowZeroCount
public import PrimeOrdinaryHeightBand

@[expose] public section

/-!
# A common-height explicit formula on the entire real endpoint interval

Within a unit cell the linear interpolant of the two integer formulas
controls the primitive. The total error from the chord is bounded by
a constant times T² log(T+3)/X, absorbed when T³ ≤ X².
-/

namespace FermatRank

open Filter Finset
open scoped Classical Topology

private theorem fermat_integer_psi_formula :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 2 < n → ∀ T : ℝ, 2 ≤ T → T+1 ≤ n →
      |Chebyshev.psi n-n+(fermatZetaPrimitive T n).re| ≤ C*((n:ℝ)/T*(Real.log n)^2) := by
  obtain ⟨C,hC,hc⟩ := PrimeShifts.ordinary_explicit_formula_common_height
  refine ⟨C,hC,?_⟩
  intro n hn T hT hTn
  have h := (Complex.abs_re_le_norm _).trans (hc n hn T hT hTn)
  rw [fermatZetaPrimitive_eq_ordinary_closed]
  simpa only [Complex.add_re,Complex.sub_re,Complex.ofReal_re,Complex.natCast_re,
    Complex.ofReal_natCast,PrimeShifts.ordinaryClosedZeroIndices,PrimeShifts.ordinaryZeroTerm]
    using h

private theorem log_le_twice {u X : ℝ} (hX : 7 ≤ X) (hu : 0 < u) (hub : u ≤ 7*X) :
    Real.log u ≤ 2*Real.log X := by
  have h := Real.log_le_log hu (hub.trans (show 7*X ≤ X^2 by nlinarith))
  rwa [Real.log_pow,Nat.cast_ofNat] at h

private theorem fermat_chord_error {T X n B D : ℝ} (hX : 10 ≤ X) (hL : 1 ≤ Real.log X)
    (hT : 2 ≤ T) (hTx : T+3 ≤ X) (hT' : T^3 ≤ X^2) (hn : X/2 ≤ n)
    (hB : 0 < B) (hD : 0 < D)
    (hc : (∑ ρ ∈ fermatZetaZeros T, (riemannZeta.order ρ : ℝ)) ≤
      3*T*(8*(B+D*Real.log (T+3)))) :
    2*(T+1)/n * (∑ ρ ∈ fermatZetaZeros T, (riemannZeta.order ρ : ℝ)) ≤
      192*(B+D)*X*(Real.log X)^2/T := by
  have h0 : 0 < X := by linarith
  have ht : 0 < T := by linarith
  have hn0 : 0 < n := by linarith
  have hL0 : 0 < Real.log X := by linarith
  have hl : 0 ≤ Real.log (T+3) := Real.log_nonneg (by linarith)
  have hb : B+D*Real.log (T+3) ≤ (B+D)*(Real.log X)^2 := by
    have h₁ := Real.log_le_log (by positivity : 0 < T+3) hTx
    rw [add_mul]
    exact add_le_add (le_mul_of_one_le_right hB.le (one_le_pow₀ hL))
      (mul_le_mul_of_nonneg_left (by nlinarith) hD.le)
  calc
    _ ≤ 2*(2*T)/(X/2) * (3*T*(8*((B+D)*(Real.log X)^2))) := by
      refine (mul_le_mul_of_nonneg_left hc (by positivity)).trans ?_
      gcongr
      linarith
    _ = 192*(B+D)*(T^3/X)*(Real.log X)^2/T := by field_simp; ring
    _ ≤ _ := by
      have he : T^3/X ≤ X := (div_le_iff₀ h0).mpr (by nlinarith)
      gcongr

/-- A uniform common-height error for the full real interval. Every
height satisfying the size conditions works, including zero ordinates. -/
theorem fermatPsi_uniform_common_height :
    ∃ A : ℝ, 0 < A ∧ ∀ X : ℝ, 10 ≤ X → 1 ≤ Real.log X →
      ∀ T : ℝ, 2 ≤ T → T+3 ≤ X → T^3 ≤ X^2 →
      ∀ x ∈ Set.Icc X (6*X), |Chebyshev.psi x-x+(fermatZetaPrimitive T x).re| ≤
        A*X*(Real.log X)^2/T := by
  obtain ⟨C,hC,hc⟩ := fermat_integer_psi_formula
  obtain ⟨B,D,hB,hD,_,ht⟩ := exists_fermat_weighted_zeta_counts
  refine ⟨28*C+2+192*(B+D),by positivity,?_⟩
  intro X hX hL T hT hTx hT' x hx
  have h0 : 0 < X := by linarith
  have h0T : 0 < T := by linarith
  have hL0 : 0 < Real.log X := by linarith
  let m := ⌊x⌋₊
  have hmx : x ∈ Set.Ico (m:ℝ) (m+1) :=
    ⟨Nat.floor_le (h0.le.trans hx.1), Nat.lt_floor_add_one x⟩
  have hm : X/2 ≤ m := by linarith [hx.1,hmx.2]
  have hr := fermat_chord_error hX hL hT hTx hT' hm hB hD
    (ht T (by linarith) (fermatZetaZeros T) (Subset.rfl))
  have endpoint (n : ℕ) (hl : (m:ℝ) ≤ n) (hu : (n:ℝ) ≤ 7*X) :
      |Chebyshev.psi n-n+(fermatZetaPrimitive T n).re| ≤ 28*C*X*(Real.log X)^2/T := by
    have h1 : 2 < (n:ℝ) := by linarith
    have hlog := log_le_twice (by linarith : 7 ≤ X) (by linarith) hu
    have hlog0 : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
    refine (hc n (by exact_mod_cast h1) T hT (by linarith [hmx.2,hx.1])).trans ?_
    calc
      _ ≤ C*(7*X/T*(2*Real.log X)^2) := by gcongr
      _ = _ := by ring
  have hsucc := endpoint (m+1) (by push_cast; linarith) (by push_cast; linarith [hmx.1,hx.2])
  push_cast at hsucc
  have he := fermatPsi_cell_bound (by linarith) hmx
    (endpoint m le_rfl (by linarith [hmx.1,hx.2])) hsucc hr
  have hlog : Real.log (m+1:ℝ) ≤ 2*X*(Real.log X)^2/T := by
    refine (log_le_twice (by linarith : 7 ≤ X) (by positivity)
      (by linarith [hmx.1,hx.2])).trans ?_
    rw [le_div_iff₀ h0T]
    calc
      _ ≤ 2*Real.log X*X := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ 2*(Real.log X)^2*X := by gcongr; nlinarith
      _ = _ := by ring
  exact he.trans ((add_le_add (add_le_add le_rfl hlog) le_rfl).trans_eq (by ring))

/-- The truncation premise of the grid proof holds unconditionally,
with the prescribed height itself as the common cutoff. -/
theorem fermatPsiTruncatedFormula {ν : ℝ} (hν : ν < 1) :
    FermatPsiTruncatedFormula ν := by
  obtain ⟨A,hA,h⟩ := fermatPsi_uniform_common_height
  refine ⟨A,hA,?_⟩
  filter_upwards [eventually_ge_atTop (10 : ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ)),
    eventually_fermatPsiStripScales (δ := 1/6) hν (by norm_num) (by norm_num)]
      with X hX hL hs
  let T := fermatPsiTruncationHeight ν X
  have hx : 0 < X := by linarith
  have hS := one_le_fermatPredictionCap ν (by linarith : 1 ≤ X)
  have ht : 2 ≤ T := by
    unfold T fermatPsiTruncationHeight
    rw [mul_assoc]
    exact (Real.le_sqrt_of_sq_le (by linarith : (2:ℝ)^2 ≤ X)).trans
      (le_mul_of_one_le_right (Real.sqrt_nonneg _)
        (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hS) (one_le_pow₀ hL)))
  have ha : T ∈ fermatPsiAdmissibleHeight ν X :=
    ⟨le_rfl,show T ≤ 2*T by linarith⟩
  have ht3 : T^3 ≤ X^2 := by
    refine (pow_le_pow_left₀ (by linarith : 0 ≤ T) (hs T ha).2.1 3).trans_eq ?_
    rw [← Real.rpow_mul_natCast hx.le,
      show (1/2+1/6:ℝ)*(3:ℕ) = (2:ℕ) by norm_num,Real.rpow_natCast]
  have htx : T+3 ≤ X := by
    by_contra! hn
    have hb := pow_le_pow_left₀ (by linarith : 0 ≤ X/2) (show X/2 ≤ T by linarith) 3
    nlinarith only [hb, ht3, mul_le_mul_of_nonneg_right hX (sq_nonneg X),
      show 0 < X^2 by positivity]
  exact ⟨T,ha,h X hX hL T ht htx ht3⟩

/-- Only the high-real-part bound and the middle-strip energy estimate
remain as analytic inputs to this form of (3.3). -/
theorem fermatRestartShortCount_of_high_tail_affine_energy {ν : ℝ}
    (hν : 0 < ν) (hν' : ν < 1/3)
    (hhigh : FermatPsiHighZeroTail ν) (henergy : FermatPsiAffineEnergyBound ν) :
    FermatRestartShortCount ν :=
  fermatRestartShortCount_of_formula_high_tail_affine_energy hν hν'
    (fermatPsiTruncatedFormula (by linarith)) hhigh henergy

end FermatRank
