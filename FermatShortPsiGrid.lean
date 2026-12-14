module
public import FermatShortPsiDiscretization
public import FermatRestartAsymptotic
@[expose] public section

/-! # The relative grid for the square-root Chebyshev discrepancy -/

namespace FermatRank

open Filter Finset MeasureTheory
open scoped Classical Topology ENNReal

/-- The weighted error budget `U = √X/S⁴` in the proof of (3.3). -/
noncomputable def fermatShortPsiScale (ν X : ℝ) : ℝ :=
  Real.sqrt X / (fermatPredictionCap ν X)^4

/-- The final grid index is the first one which reaches the full window
length at the left edge of the dyadic scale. -/
noncomputable def fermatShortPsiGridSize (ν X : ℝ) : ℕ :=
  ⌈10*(fermatPredictionCap ν X)^5*Real.log X⌉₊

/-- The grid contains the relative lengths `dⱼ = j U / X`. -/
noncomputable def fermatShortPsiGridLength (ν X : ℝ) (j : ℕ) : ℝ :=
  (j : ℝ)*fermatShortPsiScale ν X/X

/-- The fixed-relative-length consequence of the explicit-formula
estimates used for (3.3). The measure bound is for one grid index at a
time and is uniform in that index. -/
def FermatShortPsiGridMeasure (ν : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ A : ℝ, 0 < A ∧ ∀ᶠ X : ℝ in atTop, ∀ j : ℕ,
    j ≤ fermatShortPsiGridSize ν X →
    volume (fermatRelativePsiBadReals X (fermatShortPsiGridLength ν X j)
      (A*fermatShortPsiScale ν X)) ≤ ENNReal.ofReal (A*X^(9845/14012+ε))

/-- The integer starts with a weighted discrepancy at some real length
in the full range prescribed for (3.3). -/
noncomputable def fermatShortPsiBadAdditiveStarts (ν X C : ℝ) : Finset ℕ :=
  (Icc ⌈X⌉₊ ⌊3*X⌋₊).filter fun n : ℕ => ∃ y : ℝ, 0 ≤ y ∧
    y ≤ 10*Real.sqrt X*fermatPredictionCap ν X*Real.log X ∧
    C*fermatShortPsiScale ν X < |Chebyshev.psi ((n : ℝ)+y)-Chebyshev.psi n-y|

/-- The weighted budget eventually exceeds every power strictly below
the square-root scale. -/
theorem eventually_rpow_le_fermatShortPsiScale {ν κ : ℝ} (hν : ν < 1) (hκ : κ < 1/2) :
    ∀ᶠ X : ℝ in atTop, X^κ ≤ fermatShortPsiScale ν X := by
  let t := (1/2-κ)/4
  have ht : 0 < t := by dsimp [t]; linarith
  have hcap := eventually_fermatPredictionCap_mul_log_le (ν := ν) (δ := t) (A := 1) hν ht (by norm_num)
  filter_upwards [hcap, eventually_ge_atTop (2 : ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ))] with X hX hX2 hL
  have hx : 0 < X := by linarith
  let S := fermatPredictionCap ν X
  have hS : 0 < S := Real.exp_pos _
  have hXS : S ≤ X^t := (show S ≤ S*Real.log X by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hL hS.le).trans (by simpa only [one_mul] using hX)
  have hpower : S^4 ≤ X^(1/2-κ : ℝ) := calc
    _ ≤ (X^t)^4 := pow_le_pow_left₀ hS.le hXS 4
    _ = _ := by rw [← Real.rpow_mul_natCast hx.le]; congr 1; dsimp [t]; ring
  calc
    X^κ = X^(1/2 : ℝ) / X^(1/2-κ : ℝ) := by rw [← Real.rpow_sub hx]; congr 1; ring
    _ ≤ _ := by
      rw [← Real.sqrt_eq_rpow]
      exact div_le_div_of_nonneg_left (Real.sqrt_nonneg X) (by positivity) hpower

/-- A fixed multiple of `√X S log X` eventually lies below any fixed
power above the square-root scale. -/
theorem eventually_fermatShortWindowLength_le {ν κ K : ℝ} (hν : ν < 1)
    (hκ : 1/2 < κ) (hK : 0 < K) :
    ∀ᶠ X : ℝ in atTop, K*Real.sqrt X*fermatPredictionCap ν X*Real.log X ≤ X^κ := by
  have h := eventually_fermatPredictionCap_mul_log_le (ν := ν) (δ := κ-1/2) (A := K⁻¹)
    hν (by linarith) (by positivity)
  filter_upwards [h, eventually_ge_atTop (2 : ℝ)] with X hX hX2
  have hx : 0 < X := by linarith
  calc
    _ = (K*Real.sqrt X)*(fermatPredictionCap ν X*Real.log X) := by ring
    _ ≤ (K*Real.sqrt X)*(K⁻¹*X^(κ-1/2)) := mul_le_mul_of_nonneg_left hX (by positivity)
    _ = Real.sqrt X * X^(κ-1/2) := by field_simp
    _ = _ := by rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx]; congr 1; ring

private theorem eventual_shortPsiGridSize_le_power {ν t : ℝ} (hν : ν < 1) (ht : 0 < t) :
    ∀ᶠ X : ℝ in atTop, (fermatShortPsiGridSize ν X : ℝ)+1 ≤ 12*X^t := by
  have h := eventually_fermatPredictionCap_mul_log_le (ν := ν) (δ := t/5) (A := 1)
    hν (by positivity) (by norm_num)
  filter_upwards [h, eventually_ge_atTop (2 : ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ))] with X hX hX2 hL
  have hx : 0 < X := by linarith
  let S := fermatPredictionCap ν X
  let L := Real.log X
  have hS : 0 < S := Real.exp_pos _
  have hL0 : 0 < L := by dsimp [L]; linarith
  have hpow : S^5*L ≤ X^t := calc
    _ ≤ S^5*L^5 := mul_le_mul_of_nonneg_left (by
      simpa only [pow_one] using pow_le_pow_right₀ hL (show 1 ≤ (5 : ℕ) by norm_num)) (by positivity)
    _ = (S*L)^5 := by rw [mul_pow]
    _ ≤ (X^(t/5 : ℝ))^5 := pow_le_pow_left₀ (by positivity) (by simpa only [one_mul] using hX) 5
    _ = _ := by rw [← Real.rpow_mul_natCast hx.le]; congr 1; push_cast; ring
  have hceil := Nat.ceil_lt_add_one (show 0 ≤ 10*S^5*L by positivity)
  have hpow1 := Real.one_le_rpow (show 1 ≤ X by linarith) ht.le
  change (⌈10*S^5*L⌉₊ : ℝ)+1 ≤ _
  linarith only [hceil,hpow,hpow1]

private theorem psi_discrepancy_le_of_relative_grid {ν X : ℝ} (hX : 1 ≤ X)
    {n : ℕ} (hn : X ≤ (n : ℝ)) (hn3 : (n : ℝ) ≤ 3*X) {y A : ℝ} (hy : 0 ≤ y)
    (hy' : y ≤ 10*Real.sqrt X*fermatPredictionCap ν X*Real.log X)
    (hgrid : ∀ j : ℕ, j ≤ fermatShortPsiGridSize ν X →
      fermatRelativePsiError (fermatShortPsiGridLength ν X j) n ≤ A*fermatShortPsiScale ν X) :
    |Chebyshev.psi ((n : ℝ)+y)-Chebyshev.psi n-y| ≤ (A+3)*fermatShortPsiScale ν X := by
  let S := fermatPredictionCap ν X
  let U := fermatShortPsiScale ν X
  let J := fermatShortPsiGridSize ν X
  let s := (n : ℝ)*U/X
  have hx : 0 < X := by linarith
  have hS : 0 < S := Real.exp_pos _
  have hU : 0 < U := by dsimp [U,fermatShortPsiScale]; positivity
  have hn0 : 0 < (n : ℝ) := hx.trans_le hn
  have hs : 0 < s := by dsimp [s]; positivity
  have hs1 : U ≤ s := by
    apply (le_div_iff₀ hx).2
    nlinarith only [mul_le_mul_of_nonneg_right hn hU.le]
  have hs3 : s ≤ 3*U := by
    apply (div_le_iff₀ hx).2
    nlinarith only [mul_le_mul_of_nonneg_right hn3 hU.le]
  have hJ : y ≤ (J : ℝ)*s := calc
    _ ≤ 10*Real.sqrt X*S*Real.log X := hy'
    _ = (10*S^5*Real.log X)*U := by dsimp [U,fermatShortPsiScale,S]; field_simp
    _ ≤ (J : ℝ)*U := mul_le_mul_of_nonneg_right (Nat.le_ceil _) hU.le
    _ ≤ _ := mul_le_mul_of_nonneg_left hs1 (Nat.cast_nonneg _)
  let a := ⌊y/s⌋₊
  let b := ⌈y/s⌉₊
  have hyS : 0 ≤ y/s := div_nonneg hy hs.le
  have hab : (a : ℝ)*s ≤ y := (le_div_iff₀ hs).1 (Nat.floor_le hyS)
  have hby : y ≤ (b : ℝ)*s := (div_le_iff₀ hs).1 (Nat.le_ceil _)
  have hb : b ≤ J := Nat.ceil_le.mpr ((div_le_iff₀ hs).2 hJ)
  have ha : a ≤ J := Nat.cast_le.mp ((Nat.floor_le hyS).trans ((div_le_iff₀ hs).2 hJ))
  have hya : y-(a : ℝ)*s ≤ s := by
    have h := (div_lt_iff₀ hs).1 (Nat.lt_floor_add_one (y/s))
    linarith only [show y < ((a : ℝ)+1)*s from h]
  have hby' : (b : ℝ)*s-y ≤ s := by
    have h := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one hyS) hs
    change (b : ℝ)*s < (y/s+1)*s at h
    rw [add_mul, div_mul_cancel₀ _ hs.ne', one_mul] at h
    linarith
  have hval (j : ℕ) (hj : j ≤ J) :
      |Chebyshev.psi ((n : ℝ)+(j : ℝ)*s)-Chebyshev.psi n-(j : ℝ)*s| ≤ A*U := by
    have he : (1+fermatShortPsiGridLength ν X j) * (n : ℝ) = (n : ℝ)+(j : ℝ)*s := by
      dsimp [fermatShortPsiGridLength,s,U]
      ring
    have he' : fermatShortPsiGridLength ν X j * (n : ℝ) = (j : ℝ)*s := by
      dsimp [fermatShortPsiGridLength,s,U]
      ring
    have hh := hgrid j hj
    rwa [fermatRelativePsiError,he,he'] at hh
  have hlo := (abs_le.mp (hval a ha)).1
  have hhi := (abs_le.mp (hval b hb)).2
  have hPa := Chebyshev.psi_mono (add_le_add (show (n : ℝ) ≤ n from le_rfl) hab)
  have hPb := Chebyshev.psi_mono (add_le_add (show (n : ℝ) ≤ n from le_rfl) hby)
  change |Chebyshev.psi ((n : ℝ)+y)-Chebyshev.psi n-y| ≤ (A+3)*U
  rw [abs_le]
  constructor <;> nlinarith only [hlo,hhi,hPa,hPb,hya,hby',hs3]

/-- The fixed-relative-length measure estimates give the integer
exception bound for *all* real additive lengths, including zero.
The grid union pays a subpower factor and the integer sampling cost. -/
theorem eventually_card_shortPsiBadAdditiveStarts_le_of_gridMeasure {ν ε : ℝ}
    (hν : ν < 1) (hε : 0 < ε) (hsource : FermatShortPsiGridMeasure ν) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
      ((fermatShortPsiBadAdditiveStarts ν X C).card : ℝ) ≤ C*X^(9845/14012+ε) := by
  let δ := ε/3
  let θ : ℝ := 9845/14012
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨A,hA,hm⟩ := hsource δ hδ
  let C := 13*A+16
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  have hsize := eventual_shortPsiGridSize_le_power hν hδ
  have hw := eventually_fermatShortWindowLength_le (ν := ν) (κ := 1) (K := 11) hν (by norm_num) (by norm_num)
  have hUlower := eventually_rpow_le_fermatShortPsiScale (ν := ν) (κ := 1/4) hν (by norm_num)
  have hlog := eventually_log_le_mul_rpow (t := 1/4) (c := 1/5) (by norm_num) (by norm_num)
  filter_upwards [hm,hsize,hw,hUlower,hlog, eventually_ge_atTop (2 : ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (7 : ℝ))] with X hmX hsizeX hwX hUl hlogX hX hL
  let S := fermatPredictionCap ν X
  let U := fermatShortPsiScale ν X
  let J := fermatShortPsiGridSize ν X
  let bad (j : ℕ) := fermatRelativePsiBadIntegers X (fermatShortPsiGridLength ν X j) ((A+1)*U)
  let L := Real.log X
  have hx : 0 < X := by linarith
  have hx1 : 1 ≤ X := by linarith
  have hL0 : 0 < L := by dsimp [L]; linarith
  have hL1 : 1 ≤ L := by dsimp [L]; linarith
  have hS1 : 1 ≤ S := one_le_fermatPredictionCap ν hx1
  have hS : 0 < S := zero_lt_one.trans_le hS1
  have hU : 0 < U := by dsimp [U,fermatShortPsiScale]; positivity
  have hUp : U ≤ Real.sqrt X := by
    dsimp [U,fermatShortPsiScale]
    simpa only [div_one] using div_le_div_of_nonneg_left (Real.sqrt_nonneg X) zero_lt_one
      (one_le_pow₀ hS1 : 1 ≤ S^4)
  have hL8 : Real.log (8*X) ≤ 2*L := by
    rw [Real.log_mul (by norm_num) hx.ne']
    have hh := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 8 by norm_num)
    dsimp [L]
    linarith
  have hR : 2*Real.log (8*X)+1 ≤ U := by
    change L ≤ (1/5)*X^(1/4 : ℝ) at hlogX
    linarith only [hL8,hL1,hUl,hlogX]
  have hJ : (J : ℝ)*U ≤ X := calc
    _ ≤ (10*S^5*L+1)*U := mul_le_mul_of_nonneg_right
      (Nat.ceil_lt_add_one (by positivity)).le hU.le
    _ = (10*Real.sqrt X*S*L)+U := by dsimp [U,fermatShortPsiScale,S,L]; field_simp
    _ ≤ (10*Real.sqrt X*S*L)+Real.sqrt X := add_le_add le_rfl hUp
    _ ≤ 11*Real.sqrt X*S*L := by
      have hSL : 1 ≤ S*L := by simpa using mul_le_mul hS1 hL1 zero_le_one hS.le
      nlinarith only [mul_nonneg (Real.sqrt_nonneg X) (sub_nonneg.mpr hSL)]
    _ ≤ _ := by simpa only [Real.rpow_one] using hwX
  have hbad (j : ℕ) (hj : j ≤ J) : ((bad j).card : ℝ) ≤ A*X^(θ+δ)+1 := by
    have hd : 0 ≤ fermatShortPsiGridLength ν X j := by
      dsimp [fermatShortPsiGridLength]; positivity
    have hd1 : fermatShortPsiGridLength ν X j ≤ 1 := by
      apply (div_le_iff₀ hx).2
      simpa only [one_mul] using (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) hU.le).trans hJ
    have h := card_relativePsiBadIntegers_le_of_measure hx1 hd hd1 (by positivity) hR (hmX j hj)
    simpa only [bad,add_mul,one_mul] using h
  let G := range (J+1)
  have hsub : fermatShortPsiBadAdditiveStarts ν X C ⊆ G.biUnion bad := by
    intro n hn
    by_contra hnot
    obtain ⟨hi,y,hy,hy',herr⟩ := mem_filter.mp hn
    obtain ⟨hl,hu⟩ := mem_Icc.mp hi
    have hn0 := Nat.ceil_le.mp hl
    have hn3 := (Nat.le_floor_iff (show 0 ≤ 3*X by positivity)).1 hu
    have hnow := psi_discrepancy_le_of_relative_grid hx1 hn0 hn3 hy hy' (A := A+1) (by
      intro j hj
      exact le_of_not_gt (fun hh => hnot (mem_biUnion.mpr
        ⟨j, mem_range.mpr (Nat.lt_succ_of_le hj), mem_filter.mpr ⟨hi,hh⟩⟩)))
    exact (not_lt_of_ge (hnow.trans (mul_le_mul_of_nonneg_right
      (by dsimp [C]; linarith only [hA]) hU.le))) herr
  have hunion : ((G.biUnion bad).card : ℝ) ≤ ((J : ℝ)+1)*(A*X^(θ+δ)+1) := by
    calc
      _ ≤ (∑ j ∈ G, ((bad j).card : ℝ)) := by
        exact_mod_cast (card_biUnion_le (s := G) (t := bad))
      _ ≤ ∑ _j ∈ G, (A*X^(θ+δ)+1) :=
        sum_le_sum (fun j hj => hbad j (Nat.le_of_lt_succ (mem_range.mp hj)))
      _ = _ := by simp only [G, sum_const,nsmul_eq_mul,card_range,Nat.cast_add,Nat.cast_one]
  have hpow1 : 1 ≤ X^(θ+δ) := Real.one_le_rpow hx1 (by dsimp [θ]; linarith)
  calc
    _ ≤ _ := Nat.cast_le.mpr (card_le_card hsub)
    _ ≤ _ := hunion
    _ ≤ (12*X^δ)*((A+1)*X^(θ+δ)) := by
      apply mul_le_mul hsizeX _ (by positivity) (by positivity)
      rw [add_mul,one_mul]
      exact add_le_add le_rfl hpow1
    _ = (12*(A+1))*X^(θ+2*δ) := by
      have hp : X^(θ+2*δ) = X^δ*X^(θ+δ) := by rw [← Real.rpow_add hx]; congr 1; ring
      rw [hp]
      ring
    _ ≤ _ := mul_le_mul (by dsimp [C]; linarith only [hA])
      (Real.rpow_le_rpow_of_exponent_le hx1 (by dsimp [δ,θ]; linarith)) (by positivity) (by dsimp [C]; positivity)

end FermatRank
