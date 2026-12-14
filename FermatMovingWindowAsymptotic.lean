module
public import FermatMovingWindowCover
public import FermatMovingPrimeHit
public import FermatMovingBlockCharge
public import FermatMovingDiscrepancy
public import FermatRestartAsymptotic
@[expose] public section

/-! # The real and integer moving-window bound (1.16) from (3.3) -/

namespace FermatRank

open Filter Finset MeasureTheory
open scoped Classical Topology

private noncomputable def movingStrongDiscrepancyStarts (ν X : ℝ) : Finset ℕ :=
  let S := fermatPredictionCap ν X
  (Icc ⌈X⌉₊ ⌊3*X⌋₊).filter fun n : ℕ => ∃ y : ℝ, 0 ≤ y ∧
    y ≤ 10*Real.sqrt X*S*Real.log X ∧
    Real.sqrt X/(S^3*Real.log X) < fermatShortCountError n y

/-- A failing prime in any of the requested moving windows supplies a
strong discrepancy witness at its actual starting value. -/
private theorem eventually_movingBadPrimes_subset_strong {ν : ℝ} (hν : 0 < ν) (hν' : ν < 1) :
    ∀ᶠ X : ℝ in atTop,
      fermatMovingBadPrimeStarts X (fermatPredictionCap ν X) ⊆ movingStrongDiscrepancyStarts ν X := by
  filter_upwards [eventually_fermatPredictionHit_through_threeX_of_shortCount hν hν',
    eventually_ge_atTop (3 : ℝ)] with X hhit hX p hp
  have hx : 0 ≤ X := by linarith
  obtain ⟨hpRange, i, hi, c, hc, hmiss⟩ := mem_filter.mp hp
  obtain ⟨hpl, hpu⟩ := mem_Ioc.mp hpRange
  have hpX := (Nat.floor_lt hx).1 hpl
  have hp3 := (Nat.le_floor_iff (show 0 ≤ 3*X by positivity)).1 hpu
  apply mem_filter.mpr
  refine ⟨mem_Icc.mpr ⟨Nat.ceil_le.mpr hpX.le,hpu⟩, ?_⟩
  by_contra h
  apply hmiss
  apply hhit i (by simpa only [hi] using hpX) (by simpa only [hi] using hp3) _ c hc
  intro y hy hy'
  rw [hi]
  exact le_of_not_gt (fun hy'' => h ⟨y, hy, hy', hy''⟩)

/-- The number of marked blocks of width `⌊√X⌋` has the power saving
obtained by propagating each strong discrepancy inside its own block. -/
private theorem eventually_movingMarkedBlocks_card_le {ν ε : ℝ}
    (hν : 0 < ν) (hν' : ν < 1) (hε : 0 < ε) (hsource : FermatRestartShortCount ν) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
      (((movingStrongDiscrepancyStarts ν X).image fun n => n/⌊Real.sqrt X⌋₊).card : ℝ)
        ≤ C * X^(9845/14012-1/2+ε) := by
  let δ := ε/3
  let θ : ℝ := 9845/14012
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨A, hA, hweak⟩ := hsource δ hδ
  have hcap : Tendsto (fermatPredictionCap ν) atTop atTop :=
    Real.tendsto_exp_atTop.comp ((tendsto_rpow_atTop hν).comp Real.tendsto_log_atTop)
  have hs := eventually_fermatPredictionCap_mul_log_le (ν := ν) (δ := δ/3) (A := 1)
    hν' (by positivity) (by norm_num)
  have hs' := eventually_fermatPredictionCap_mul_log_le (ν := ν) (δ := 1/4) (A := 1/10)
    hν' (by norm_num) (by norm_num)
  refine ⟨4*A+2, by positivity, ?_⟩
  filter_upwards [hweak, hcap.eventually (eventually_ge_atTop (2*A)), hs, hs',
    eventually_ge_atTop (4 : ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ))] with X hweakX hcapX hsX hsX' hX hL
  let P := Real.sqrt X
  let L := Real.log X
  let S := fermatPredictionCap ν X
  let e := P/(S^3*L)
  let w := ⌊P⌋₊
  let t := ⌊e/4⌋₊
  let strong := movingStrongDiscrepancyStarts ν X
  let weak := (Icc ⌈X⌉₊ ⌊3*X⌋₊).filter fun n : ℕ => ∃ y : ℝ, 0 ≤ y ∧
    y ≤ 10*P*S*L ∧ A*P/(S^4*L) < fermatShortCountError n y
  let B := strong.image fun n => n/w
  have hx : 0 < X := by linarith
  have hx1 : 1 ≤ X := by linarith
  have hP2 : 2 ≤ P := by
    have hh := Real.sqrt_le_sqrt hX
    norm_num at hh
    exact hh
  have hP : 0 < P := by linarith
  have hL0 : 0 < L := by dsimp [L]; linarith
  have hS1 : 1 ≤ S := one_le_fermatPredictionCap ν hx1
  have hS : 0 < S := zero_lt_one.trans_le hS1
  have he : 0 < e := by dsimp [e]; positivity
  have heP : e ≤ P := by
    dsimp [e]
    have hden : 1 ≤ S^3 * L := by
      simpa using mul_le_mul (one_le_pow₀ hS1 : 1 ≤ S^3) hL zero_le_one (by positivity)
    simpa only [div_one] using div_le_div_of_nonneg_left hP.le zero_lt_one hden
  have hw : 0 < w := Nat.floor_pos.mpr (by linarith)
  have ht : 2*t+1 ≤ w := by
    apply Nat.le_floor
    push_cast
    linarith only [Nat.floor_le (show 0 ≤ e/4 by positivity), heP, hP2]
  have htLower : e/4 < (t : ℝ)+1 := Nat.lt_floor_add_one _
  have htol : A*P/(S^4*L) ≤ e/2 := calc
    _ ≤ (S/2)*P/(S^4*L) := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith only [show 2*A ≤ S from hcapX]) hP.le) (by positivity)
    _ = _ := by dsimp [e]; field_simp
  have hwidth : 10*P*S*L ≤ X*L := by
    have hSL : S*L ≤ (1/10)*X^(1/4 : ℝ) := hsX'
    have hP' : X^(1/4 : ℝ) ≤ P := by
      dsimp [P]
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
    have hS' : S ≤ S*L := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hL hS.le
    have h10 : 10*S ≤ P := by linarith only [hSL,hP',hS']
    calc
      _ = P*(10*S)*L := by ring
      _ ≤ P*P*L := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h10 hP.le) hL0.le
      _ = _ := by
        dsimp [P]
        rw [← pow_two, Real.sq_sqrt hx.le]
  have hcharge : (B.card-2)*(t+1) ≤ weak.card := by
    apply marked_divBlocks_card_sub_two_mul_le hw ht strong weak
    · exact filter_subset _ _
    intro n hn m hm hlo hhi
    obtain ⟨hnI,y,hy,hyr,herr⟩ := mem_filter.mp hn
    have hnX : X ≤ (n : ℝ) := Nat.ceil_le.mp (mem_Icc.mp hnI).1
    have hmX : X ≤ (m : ℝ) := Nat.ceil_le.mp (mem_Icc.mp hm).1
    have htU := Nat.floor_le (show 0 ≤ e/4 by positivity)
    have hlo' : (n : ℝ) ≤ (m : ℝ)+e/4 := (Nat.cast_le.mpr hlo).trans (by rw [Nat.cast_add]; linarith)
    have hhi' : (m : ℝ) ≤ (n : ℝ)+e/4 := (Nat.cast_le.mpr hhi).trans (by rw [Nat.cast_add]; linarith)
    refine mem_filter.mpr ⟨hm,y,hy,hyr,htol.trans_lt ?_⟩
    exact half_error_lt_of_nearby (by linarith) hL hy (hyr.trans hwidth) hnX hmX hlo' hhi' herr
  have hden : S^3*L ≤ X^δ := by
    have hSL : S*L ≤ X^(δ/3 : ℝ) := by simpa only [one_mul] using hsX
    have hl3 : L ≤ L^3 := by simpa only [pow_one] using pow_le_pow_right₀ hL (show 1 ≤ (3 : ℕ) by norm_num)
    calc
      _ ≤ S^3*L^3 := mul_le_mul_of_nonneg_left hl3 (by positivity)
      _ = (S*L)^3 := by rw [mul_pow]
      _ ≤ (X^(δ/3 : ℝ))^3 := pow_le_pow_left₀ (by positivity) hSL 3
      _ = _ := by rw [← Real.rpow_mul_natCast hx.le]; congr 1; push_cast; ring
  have hcast : ((B.card-2 : ℕ) : ℝ)*((t : ℝ)+1) ≤ (weak.card : ℝ) := by
    exact_mod_cast hcharge
  have h4 : ((B.card-2 : ℕ) : ℝ) ≤ (4*A) * X^(θ-1/2+2*δ) := by
    have htiny : ((B.card-2 : ℕ) : ℝ)*(e/4) ≤ A * X^(θ+δ) :=
      ((mul_le_mul_of_nonneg_left htLower.le (Nat.cast_nonneg _)).trans hcast).trans hweakX
    have hdiv := (le_div_iff₀ (show 0 < e/4 by positivity)).2 htiny
    calc
      _ ≤ (A*X^(θ+δ))/(e/4) := hdiv
      _ = (4*A*X^(θ+δ))*(S^3*L)/P := by dsimp [e]; field_simp
      _ ≤ (4*A*X^(θ+δ))*X^δ/P := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hden (by positivity)) hP.le
      _ = _ := by
        have hpow : X^(θ-1/2+2*δ) = X^(θ+δ)*X^δ/P := by
          dsimp [P]
          rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx, ← Real.rpow_sub hx]
          congr 1
          ring
        rw [hpow]
        ring
  have hcard : (B.card : ℝ) ≤ ((B.card-2 : ℕ) : ℝ)+2 := by
    exact_mod_cast (show B.card ≤ B.card-2+2 by omega)
  have hXpow : 1 ≤ X^(θ-1/2+2*δ) := Real.one_le_rpow hx1 (by dsimp [θ]; linarith)
  change (B.card : ℝ) ≤ _
  calc
    _ ≤ (4*A)*X^(θ-1/2+2*δ)+2 := hcard.trans (add_le_add h4 le_rfl)
    _ ≤ (4*A+2)*X^(θ-1/2+2*δ) := by
      rw [add_mul]
      exact add_le_add le_rfl (by linarith only [hXpow])
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1
      (by dsimp [δ,θ]; linarith)) (by positivity)

/-- Equation (1.16), counting actual bad windows at all real origins
and all integer origins. The only analytic premise is the integer
short prime-count estimate (3.3). -/
theorem eventually_fermatMovingBadWindows_measure_add_ncard_le {ν ε : ℝ}
    (hν : 0 < ν) (hν' : ν < 1/3) (hε : 0 < ε) (hsource : FermatRestartShortCount ν) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, ∀ H : ℝ, 0 ≤ H → H ≤ X →
      (volume (fermatMovingBadWindows X H (fermatPredictionCap ν X))).toReal +
        ({z : ℤ | (z : ℝ) ∈ fermatMovingBadWindows X H (fermatPredictionCap ν X)}).ncard
        ≤ C * X^(9845/14012-1/2+ε) * (H+Real.sqrt X) := by
  have hν1 : ν < 1 := by linarith
  obtain ⟨A,hA,hmarks⟩ := eventually_movingMarkedBlocks_card_le hν hν1 hε hsource
  refine ⟨3*A, by positivity, ?_⟩
  filter_upwards [hmarks, eventually_movingBadPrimes_subset_strong hν hν1,
    eventually_ge_atTop (4 : ℝ)] with X hmarksX hcover hX H hH _hHX
  let w := ⌊Real.sqrt X⌋₊
  let B := (movingStrongDiscrepancyStarts ν X).image fun n => n/w
  have hx : 0 ≤ X := by linarith
  have hp2 : 2 ≤ Real.sqrt X := by
    have hh := Real.sqrt_le_sqrt hX
    norm_num at hh
    exact hh
  have hw : 0 < w := Nat.floor_pos.mpr (by linarith)
  rw [ncard_int_fermatMovingBadWindows hx]
  refine (fermatMovingBadWindows_measure_add_card_le_cover hH w hw B
    (fun p hp => mem_image_of_mem _ (hcover hp))).trans ?_
  have hwidth : 2*H+2*(w : ℝ)+1 ≤ 3*(H+Real.sqrt X) := by
    linarith only [Nat.floor_le (Real.sqrt_nonneg X), hH, hp2]
  calc
    _ ≤ (A*X^(9845/14012-1/2+ε)) * (3*(H+Real.sqrt X)) :=
      mul_le_mul hmarksX hwidth (by positivity) (by positivity)
    _ = _ := by ring

end FermatRank
