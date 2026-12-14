module
public import FermatFullDeficitRH
public import FermatShortPsiUnweight

@[expose] public section

/-! # Integer starts at the square-root scale

Only the powers inside the short interval enter this transfer.
-/

namespace FermatRank
open Filter Finset MeasureTheory
open scoped ENNReal

/-- The unit intervals preceding deficient starts remain deficient in ψ,
even for lengths right at the square-root scale. -/
theorem eventually_sqrt_deficit_unit_interval_subset :
    ∀ᶠ X : ℝ in atTop, ∀ Y : ℕ, X^(1/2 : ℝ) ≤ (Y : ℝ) → (Y : ℝ) ≤ X^(3/5 : ℝ) →
      ∀ n ∈ (fermatDeficitStarts X Y).erase (⌊X⌋₊ + 1),
        Set.Ico ((n : ℝ)-1) n ⊆ fermatPsiDeficitSet X Y := by
  have hlog := eventually_log_le_mul_rpow (show (0 : ℝ) < 1/6 by norm_num) (show (0 : ℝ) < 1 / 8192 by norm_num)
  filter_upwards [hlog, eventually_ge_atTop (16 : ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (3 : ℝ))] with X hlogX hX hL Y hY hY' n hn x hx
  have hX0 : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  let L := Real.log X
  let d := (Y : ℝ)/(16*X)
  let b := (n : ℝ)+Y*(n : ℝ)/(16*X)
  have hd : 0 ≤ d := by positivity
  obtain ⟨hne, hmem⟩ := mem_erase.mp hn
  obtain ⟨hnRange, hnCount⟩ := mem_filter.mp hmem
  obtain ⟨hnL, hnU⟩ := mem_Ioc.mp hnRange
  have hnU' : (n : ℝ) ≤ 3*X := (Nat.le_floor_iff (by positivity)).1 hnU
  have hnL' : X ≤ (n : ℝ)-1 := by
    have hnat : ⌊X⌋₊ + 1 ≤ n-1 := by omega
    have ht : ((⌊X⌋₊ + 1 : ℕ) : ℝ) ≤ ((n-1 : ℕ) : ℝ) := Nat.cast_le.mpr hnat
    rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at ht
    exact (Nat.lt_floor_add_one X).le.trans ht
  have hYpos : 0 < (Y : ℝ) := (Real.rpow_pos_of_pos hX0 _).trans_le hY
  have hYX : (Y : ℝ) ≤ X := hY'.trans (by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num : (3/5 : ℝ) ≤ 1))
  have hb1 : 1 ≤ b := by
    have ht : 0 ≤ (Y : ℝ)*n/(16*X) := by positivity
    dsimp only [b]
    linarith
  have hb4 : b ≤ 4*X := by
    have ht : (Y : ℝ)*n/(16*X) ≤ X/4 := by
      apply (div_le_iff₀ (by positivity : 0 < 16*X)).2
      have hh := mul_le_mul hYX hnU' (Nat.cast_nonneg n) hX0.le
      nlinarith only [hh]
    dsimp only [b]
    linarith only [ht, hnU', hX]
  have hL0 : 0 < L := by dsimp [L]; linarith
  have hlogb : Real.log b ≤ 2*L := by
    have ht := Real.log_le_log (show 0 < b by linarith) hb4
    rw [Real.log_mul (by norm_num) hX0.ne'] at ht
    have h4 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)
    dsimp [L]
    linarith
  have hxL : (n : ℝ)-1 ≤ x := hx.1
  have hxU : x < (n : ℝ) := hx.2
  have hxb : (1+d)*x ≤ b := by
    have h := mul_le_mul_of_nonneg_left hxU.le (show 0 ≤ 1+d by positivity)
    dsimp [b,d] at *
    exact h.trans_eq (by ring)
  have hfloorN : ⌊(n : ℝ)-1⌋₊ = n-1 := by
    simpa only [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] using Nat.floor_natCast (R := ℝ) (n-1)
  have hπ : ((Nat.primeCounting ⌊b⌋₊ - Nat.primeCounting ⌊(n:ℝ)-1⌋₊ : ℕ) : ℝ) ≤
      Y/(128*L)+1 := by
    have hf := primeCounting_le_sub_one_add_one n
    have hnπ : Nat.primeCounting ⌊b⌋₊ - Nat.primeCounting (n-1) ≤
        (Nat.primeCounting ⌊b⌋₊ - Nat.primeCounting n) + 1 := by omega
    rw [hfloorN]
    change ((Nat.primeCounting ⌊b⌋₊ - Nat.primeCounting n : ℕ) : ℝ) ≤ Y/(128*L) at hnCount
    exact (Nat.cast_le.mpr hnπ).trans (by rw [Nat.cast_add,Nat.cast_one]; linarith)
  let a := n-1
  let y := b-(a : ℝ)
  have ha : (a : ℝ) = (n : ℝ)-1 := by
    dsimp [a]; rw [Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one]
  have haX : X ≤ (a : ℝ) := by rw [ha]; exact hnL'
  have ha3 : (a : ℝ) ≤ 3*X := by linarith
  have ha1 : 1 ≤ a := by exact_mod_cast (show (1:ℝ) ≤ a by linarith)
  have hy : 0 ≤ y := by
    dsimp [y,b]; linarith only [ha,show 0 ≤ (Y : ℝ)*n/(16*X) by positivity]
  have hY4 : 4 ≤ (Y : ℝ) := by
    rw [← Real.sqrt_eq_rpow] at hY
    exact (show (4:ℝ) = Real.sqrt 16 by norm_num).le.trans ((Real.sqrt_le_sqrt hX).trans hY)
  have hy' : y ≤ X^(3/5:ℝ) := by
    have ht : (Y : ℝ)*n/(16*X) ≤ Y/4 := by
      apply (div_le_iff₀ (by positivity : 0 < 16*X)).2
      nlinarith only [mul_le_mul_of_nonneg_left hnU' hYpos.le, mul_pos hYpos hX0]
    dsimp [y,b]
    linarith only [ht,ha,hY4,hY']
  have he : (a : ℝ)+y = b := by dsimp [y]; ring
  have hw : primeWindowCount a ⌊y⌋₊ ≤ Y/(128*L)+1 := by
    rw [← ha,Nat.floor_natCast,← he, add_comm (a:ℝ),Nat.floor_add_natCast hy,
      add_comm ⌊y⌋₊ a] at hπ
    exact hπ
  have hprime : primeWindowCount a ⌊y⌋₊ * Real.log a ≤ Y/64+2*L := by
    have hlog := (Real.log_le_log (by linarith : 0 < (a:ℝ))
      (show (a : ℝ) ≤ b by linarith only [he,hy])).trans hlogb
    calc
      _ ≤ (Y/(128*L)+1)*(2*L) := mul_le_mul hw hlog
        (Real.log_nonneg (by exact_mod_cast ha1)) (by positivity)
      _ = _ := by field_simp; ring
  have hpow : Chebyshev.psi b-Chebyshev.psi a ≤
      primeWindowCount a ⌊y⌋₊ * Real.log a + 32*Real.log X*X^(1/3 : ℝ) := by
    rw [← he, ← mangoldtWindow_eq_psi_difference a hy, mangoldt_window_split]
    linarith only [(weighted_prime_window_variation a ⌊y⌋₊ ha1).2,
      shortPsi_weight_correction_le (by linarith : 4 ≤ X) hL haX ha3 hy hy']
  have htiny : 2*L+32*Real.log X*X^(1/3 : ℝ) ≤ (Y:ℝ)/128 := by
    have hc := mul_le_mul_of_nonneg_right hlogX (Real.rpow_nonneg hX0.le (1/3:ℝ))
    rw [mul_assoc, ← Real.rpow_add hX0,show (1/6 : ℝ)+1/3=1/2 by norm_num] at hc
    have hw' := mul_le_mul_of_nonneg_left
      (Real.one_le_rpow hX1 (show (0:ℝ) ≤ 1/3 by norm_num)) hL0.le
    dsimp only [L] at hw' ⊢
    linarith only [hc,hw',hY,hYpos]
  have hψleft : Chebyshev.psi a ≤ Chebyshev.psi x :=
    Chebyshev.psi_mono (ha.le.trans hxL)
  have hψright := Chebyshev.psi_mono hxb
  have hthreshold : (Y : ℝ)/32 ≤ d*x/2 := by
    calc
      _ = d*X/2 := by dsimp [d]; field_simp; norm_num
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hnL'.trans hxL) hd) (by norm_num)
  refine ⟨⟨hnL'.trans hxL, hxU.le.trans hnU'⟩, ?_⟩
  linarith only [hψleft,hψright,hprime,hpow,htiny,hthreshold,hYpos]

/-- A square-root cardinality bound for all deficient integer starts. -/
theorem eventually_sqrt_deficit_card_rh (h : RiemannHypothesis) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, ∀ Y : ℕ,
      X^(1/2 : ℝ) ≤ (Y : ℝ) → (Y : ℝ) ≤ X^(3/5 : ℝ) →
      ((fermatDeficitStarts X Y).card : ℝ) ≤ C * X^ε * Real.sqrt X := by
  obtain ⟨C,hC,h⟩ := eventually_fullDeficitMeasure_rh h hε
  refine ⟨C+1, by linarith, ?_⟩
  filter_upwards [h,eventually_sqrt_deficit_unit_interval_subset,eventually_ge_atTop (2:ℝ)]
    with X hX hunit hX2 Y hY hY'
  have hx : 0 < X := by linarith
  have hx1 : 1 ≤ X := by linarith
  have hY0 : 0 < (Y : ℝ) := (Real.rpow_pos_of_pos hx _).trans_le hY
  have hvol := (card_erase_deficits_le_volume (hunit Y hY hY')).trans (hX Y hY hY')
  have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol
  rw [ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity)] at hr
  rw [← Real.sqrt_eq_rpow] at hY
  have hdiv : X/(Y : ℝ) ≤ Real.sqrt X :=
    (div_le_iff₀ hY0).2 (by nlinarith only [Real.sq_sqrt hx.le,
      mul_le_mul_of_nonneg_left hY (Real.sqrt_nonneg X)])
  let bad := fermatDeficitStarts X Y
  let b := ⌊X⌋₊+1
  have hcount : (bad.card : ℝ) ≤ ((bad.erase b).card : ℝ) + 1 := by
    have ht := pred_card_le_card_erase (s := bad) (a := b)
    exact_mod_cast (show bad.card ≤ (bad.erase b).card + 1 by omega)
  have hA : 1 ≤ X^ε*Real.sqrt X := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_add hx]
    exact Real.one_le_rpow hx1 (by positivity)
  exact hcount.trans ((add_le_add
    (hr.trans (mul_le_mul_of_nonneg_left hdiv (by positivity))) hA).trans_eq (by ring))

end FermatRank
