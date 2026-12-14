module
public import FermatRestartAsymptotic
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
@[expose] public section

/-! # From the manuscript's continuous Chebyshev deficit to integer starts -/

namespace FermatRank

open Filter Finset MeasureTheory
open scoped ENNReal

/-- The continuous exceptional set in (3.4). -/
def fermatPsiDeficitSet (X Y : ℝ) : Set ℝ :=
  let d := Y / (16*X)
  {x ∈ Set.Icc X (3*X) | Chebyshev.psi ((1+d)*x) - Chebyshev.psi x < d*x/2}

/-- The endpoint version of (3.5), at the integer lengths needed for
dyadic charging. Any fixed power margin above the square-root scale
puts these lengths inside the manuscript's admissible range. -/
def EndpointPsiDeficitMeasure : Prop :=
  ∀ δ ε : ℝ, 0 < δ → 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
    ∀ Y : ℕ, X^(1/2+δ) ≤ (Y : ℝ) → (Y : ℝ) ≤ X^(3/5 : ℝ) →
      volume (fermatPsiDeficitSet X Y) ≤ ENNReal.ofReal
        (C * X^(9845/14012+ε) * (Real.sqrt X / Y)^(2*fermatEndpointMomentOrder-1))

private theorem theta_sub_theta_le_count_log {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    Chebyshev.theta b - Chebyshev.theta a ≤
      (Nat.primeCounting ⌊b⌋₊ - Nat.primeCounting ⌊a⌋₊ : ℕ) * Real.log b := by
  let P := Nat.primesLE ⌊b⌋₊
  let Q := Nat.primesLE ⌊a⌋₊
  have hsub : Q ⊆ P := Nat.primesLE_mono (Nat.floor_mono hab)
  rw [Chebyshev.theta_eq_sum_primesLE, Chebyshev.theta_eq_sum_primesLE]
  change (∑ n ∈ P, Real.log (n : ℝ)) - (∑ n ∈ Q, Real.log (n : ℝ)) ≤ _
  rw [← sum_sdiff_eq_sub hsub]
  calc
    _ ≤ ∑ _n ∈ sdiff P Q, Real.log b := by
      apply sum_le_sum
      intro n hn
      obtain ⟨hnle, hnP⟩ := Nat.mem_primesLE.mp (mem_sdiff.mp hn).1
      exact Real.log_le_log (Nat.cast_pos.mpr hnP.pos) ((Nat.le_floor_iff (ha.trans hab)).1 hnle)
    _ = _ := by
      rw [sum_const, nsmul_eq_mul, card_sdiff_of_subset hsub]
      simp only [P,Q,Nat.primesLE_card_eq_primeCounting]

theorem primeCounting_le_sub_one_add_one (n : ℕ) :
    Nat.primeCounting n ≤ Nat.primeCounting (n-1)+1 := by
  rw [Nat.primeCounting_sub_one, Nat.primeCounting_eq_primeCounting'_succ]
  unfold Nat.primeCounting'
  rw [Nat.count_succ]
  split <;> omega

/-- Except for the first integer after the block edge, each deficient
integer contributes its entire preceding unit interval to the continuous
Chebyshev exceptional set. -/
theorem eventually_deficit_unit_interval_subset {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ X : ℝ in atTop, ∀ Y : ℕ, X^(1/2+δ) ≤ (Y : ℝ) → (Y : ℝ) ≤ X^(3/5 : ℝ) →
      ∀ n ∈ (fermatDeficitStarts X Y).erase (⌊X⌋₊ + 1),
        Set.Ico ((n : ℝ)-1) n ⊆ fermatPsiDeficitSet X Y := by
  have hlog := eventually_log_le_mul_rpow hδ (show (0 : ℝ) < 1 / 2560 by norm_num)
  filter_upwards [hlog, eventually_ge_atTop (4 : ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (3 : ℝ))] with X hlogX hX hL Y hY hY' n hn x hx
  have hX0 : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  let L := Real.log X
  let P := Real.sqrt X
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
  have hP1 : 1 ≤ P := by
    change 1 ≤ Real.sqrt X
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hX1
  have hP0 : 0 < P := zero_lt_one.trans_le hP1
  have hbsqrt : Real.sqrt b ≤ 2*P := by
    simpa only [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show Real.sqrt (4:ℝ) = 2 by norm_num]
      using Real.sqrt_le_sqrt hb4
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
  have htheta : Chebyshev.theta b - Chebyshev.theta ((n:ℝ)-1) ≤ (Y:ℝ)/64 + 2*L := by
    refine (theta_sub_theta_le_count_log (by linarith) (show (n : ℝ)-1 ≤ b by
      dsimp [b]; linarith only [show 0 ≤ (Y : ℝ)*n/(16*X) by positivity])).trans ?_
    calc
      _ ≤ (Y/(128*L)+1)*(2*L) := mul_le_mul hπ hlogb (Real.log_nonneg hb1) (by positivity)
      _ = _ := by field_simp; ring
  have hpower : Chebyshev.psi b - Chebyshev.theta b ≤ 8*P*L := by
    calc
      _ ≤ |Chebyshev.psi b - Chebyshev.theta b| := le_abs_self _
      _ ≤ 2*Real.sqrt b*Real.log b := Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log hb1
      _ ≤ 2*(2*P)*(2*L) := mul_le_mul (mul_le_mul_of_nonneg_left hbsqrt (by norm_num))
        hlogb (Real.log_nonneg hb1) (by positivity)
      _ = _ := by ring
  have htiny : 2*L + 8*P*L ≤ (Y:ℝ)/128 := by
    have hW : P * X^δ ≤ (Y : ℝ) := by
      dsimp [P]
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hX0]
      exact hY
    have h := mul_le_mul_of_nonneg_left hlogX hP0.le
    have h1 := mul_le_mul_of_nonneg_right hP1 hL0.le
    change P*L ≤ P*((1/2560)*X^δ) at h
    rw [show P*((1/2560)*X^δ) = (P*X^δ)/2560 by ring] at h
    linarith only [h,h1,hW,hYpos]
  have hψleft : Chebyshev.theta ((n:ℝ)-1) ≤ Chebyshev.psi x :=
    (Chebyshev.theta_mono hxL).trans (Chebyshev.theta_le_psi x)
  have hψright := Chebyshev.psi_mono hxb
  have hthreshold : (Y : ℝ)/32 ≤ d*x/2 := by
    calc
      _ = d*X/2 := by dsimp [d]; field_simp; norm_num
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hnL'.trans hxL) hd) (by norm_num)
  refine ⟨⟨hnL'.trans hxL, hxU.le.trans hnU'⟩, ?_⟩
  linarith only [hψleft,hψright,htheta,hpower,htiny,hthreshold,hYpos]

theorem card_erase_deficits_le_volume {X Y : ℝ}
    (h : ∀ n ∈ (fermatDeficitStarts X Y).erase (⌊X⌋₊+1),
      Set.Ico ((n : ℝ)-1) n ⊆ fermatPsiDeficitSet X Y) :
    ((fermatDeficitStarts X Y).erase (⌊X⌋₊+1)).card ≤ volume (fermatPsiDeficitSet X Y) := by
  let t := (fermatDeficitStarts X Y).erase (⌊X⌋₊+1)
  let cell (n : ℕ) := Set.Ico ((n : ℝ)-1) (n : ℝ)
  have hsub : (⋃ n ∈ t, cell n) ⊆ fermatPsiDeficitSet X Y := by
    intro x hx
    obtain ⟨n, ht, hcell⟩ := Set.mem_iUnion₂.mp hx
    exact h n ht hcell
  have hdis : Set.PairwiseDisjoint (↑t) cell := by
    intro i _ j _ hij
    apply Set.disjoint_left.mpr
    intro z zi zj
    have hz1 : (i : ℝ)-1 ≤ z ∧ z < i := zi
    have hz2 : (j : ℝ)-1 ≤ z ∧ z < j := zj
    rcases lt_or_gt_of_ne hij with hij' | hji
    · have ht : (i : ℝ)+1 ≤ j := by exact_mod_cast (Nat.succ_le_iff.mpr hij')
      linarith
    · have ht : (j : ℝ)+1 ≤ i := by exact_mod_cast (Nat.succ_le_iff.mpr hji)
      linarith
  have heq : volume (⋃ n ∈ t, cell n) = (t.card : ℝ≥0∞) := by
    rw [measure_biUnion_finset hdis (fun _ _ => measurableSet_Ico)]
    simp [cell, Real.volume_Ico, sub_sub_cancel, sum_const]
  rw [← heq]
  exact measure_mono hsub

/-- The continuous prime deficit supplies the finite integer deficit
used in both the subcritical and restart moment proofs. -/
theorem endpointMomentPrimeDeficitCount_of_psi (source : EndpointPsiDeficitMeasure) :
    EndpointMomentPrimeDeficitCount := by
  intro δ ε hδ hε
  obtain ⟨C, hC, h⟩ := source δ ε hδ hε
  refine ⟨C+1, by linarith, ?_⟩
  filter_upwards [h, eventually_deficit_unit_interval_subset hδ, eventually_ge_atTop (2 : ℝ)] with
    X hX hunit hX2 Y hY hY'
  have hx : 0 < X := by linarith
  have hx1 : 1 ≤ X := by linarith
  have hY0 : 0 < (Y : ℝ) := (Real.rpow_pos_of_pos hx _).trans_le hY
  let θ : ℝ := 9845/14012
  let f := 2*fermatEndpointMomentOrder-1
  let A := X^(θ+ε)*(Real.sqrt X/Y)^f
  have hf : 0 ≤ f := by norm_num [f,fermatEndpointMomentOrder]
  have hratio : X^(-(1/10) : ℝ) ≤ Real.sqrt X/Y := by
    rw [Real.sqrt_eq_rpow, show -(1/10:ℝ) = 1/2-3/5 by norm_num,
      Real.rpow_sub hx]
    exact div_le_div_of_nonneg_left (by positivity) hY0 hY'
  have hA : 1 ≤ A := by
    calc
      _ ≤ X^((θ+ε)+(-(1/10:ℝ))*f) := Real.one_le_rpow hx1 (by
        norm_num [θ,f,fermatEndpointMomentOrder]
        linarith)
      _ = X^(θ+ε)*(X^(-(1/10:ℝ)))^f := by rw [Real.rpow_add hx, Real.rpow_mul hx.le]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hratio hf) (by positivity)
  let bad := fermatDeficitStarts X Y
  let b := ⌊X⌋₊+1
  have hvol := (card_erase_deficits_le_volume (hunit Y hY hY')).trans (hX Y hY hY')
  have hc : ((bad.erase b).card : ℝ) ≤ C*A := by
    have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol
    rw [ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity)] at hr
    exact hr.trans_eq (by dsimp [A,θ,f]; ring)
  have hcount : (bad.card : ℝ) ≤ ((bad.erase b).card : ℝ) + 1 := by
    have ht := pred_card_le_card_erase (s := bad) (a := b)
    exact_mod_cast (show bad.card ≤ (bad.erase b).card + 1 by omega)
  change (bad.card : ℝ) ≤ (C+1) * X^(θ+ε)*(Real.sqrt X/Y)^f
  calc
    _ ≤ ((bad.erase b).card : ℝ)+1 := hcount
    _ ≤ C*A+A := add_le_add hc hA
    _ = _ := by dsimp [A]; ring

/-- Equation (1.17) with the manuscript's continuous long-window source. -/
theorem eventually_fermatRestartMoment_le_of_psi (ν ε : ℝ) (hν : 0 < ν) (hν' : ν < 1/3) (hε : 0 < ε)
    (hshort : FermatRestartShortCount ν) (hlong : EndpointPsiDeficitMeasure)
    (hsupply : StepLadderPrimeSupply) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, ∀ r : ℝ, 1 ≤ r → r ≤ fermatEndpointMomentOrder →
      fermatRestartMoment X (fermatPredictionCap ν X) r ≤ C * X ^ (-4167/14012 + ε) :=
  eventually_fermatRestartMoment_le ν ε hν hν' hε hshort
    (endpointMomentPrimeDeficitCount_of_psi hlong) hsupply

end FermatRank
