module
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
@[expose] public section

/-! # Sampling a fixed relative Chebyshev discrepancy at integer starts -/

namespace FermatRank

open ArithmeticFunction Finset MeasureTheory
open scoped ArithmeticFunction.vonMangoldt Classical ENNReal

/-- Absolute discrepancy at a fixed relative Chebyshev window length. -/
noncomputable def fermatRelativePsiError (d x : ℝ) : ℝ :=
  |Chebyshev.psi ((1+d)*x) - Chebyshev.psi x - d*x|

/-- Continuous exceptional starts for a fixed relative length. -/
def fermatRelativePsiBadReals (X d T : ℝ) : Set ℝ :=
  {x ∈ Set.Icc X (3*X) | T < fermatRelativePsiError d x}

/-- Exceptional integer starts for a fixed relative length. -/
noncomputable def fermatRelativePsiBadIntegers (X d T : ℝ) : Finset ℕ :=
  (Icc ⌈X⌉₊ ⌊3*X⌋₊).filter fun n : ℕ => T < fermatRelativePsiError d n

/-- A Chebyshev increment across a finite number of integers is at most
that number times the logarithm of the upper endpoint. -/
theorem psi_sub_le_floor_difference_mul_log {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    Chebyshev.psi b - Chebyshev.psi a ≤ ((⌊b⌋₊-⌊a⌋₊ : ℕ) : ℝ) * Real.log b := by
  have hsub : Ioc 0 ⌊a⌋₊ ⊆ Ioc 0 ⌊b⌋₊ := by
    intro n hn
    obtain ⟨hl,hr⟩ := mem_Ioc.mp hn
    exact mem_Ioc.mpr ⟨hl, hr.trans (Nat.floor_mono hab)⟩
  have hset : sdiff (Ioc 0 ⌊b⌋₊) (Ioc 0 ⌊a⌋₊) = Ioc ⌊a⌋₊ ⌊b⌋₊ := by
    ext n
    simp only [mem_sdiff,mem_Ioc]
    omega
  unfold Chebyshev.psi
  rw [← sum_sdiff_eq_sub hsub, hset]
  calc
    _ ≤ ∑ _n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, Real.log b := by
      apply sum_le_sum
      intro n hn
      obtain ⟨hn0, hnB⟩ := mem_Ioc.mp hn
      exact vonMangoldt_le_log.trans (Real.log_le_log (Nat.cast_pos.mpr (by omega))
        ((Nat.le_floor_iff (ha.trans hab)).1 hnB))
    _ = _ := by rw [sum_const,nsmul_eq_mul,Nat.card_Ioc]

/-- Moving through one integer cell changes the weighted discrepancy
by at most two endpoints' von Mangoldt weights and one unit of smooth mean.
The left count is constant on the entire half-open cell. -/
theorem abs_fermatRelativePsiError_sub_le_cell {X d : ℝ} (hX : 1 ≤ X)
    (hd : 0 ≤ d) (hd' : d ≤ 1) {n : ℕ} (hn : (n : ℝ) ≤ 3*X)
    {x : ℝ} (hx : x ∈ Set.Ico (n : ℝ) (n+1)) :
    |fermatRelativePsiError d x - fermatRelativePsiError d n| ≤ 2*Real.log (8*X)+1 := by
  let a := (1+d)*(n : ℝ)
  let b := (1+d)*x
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hb : a ≤ b := mul_le_mul_of_nonneg_left hx.1 (by positivity)
  have hb8 : b ≤ 8*X := by
    have hxu : x ≤ 4*X := by linarith only [hx.2,hn,hX]
    calc
      _ ≤ (1+d)*(4*X) := mul_le_mul_of_nonneg_left hxu (by positivity)
      _ ≤ 2*(4*X) := mul_le_mul_of_nonneg_right (by linarith only [hd']) (by positivity)
      _ = _ := by ring
  have hf : ⌊x⌋₊ = n := (Nat.floor_eq_iff (show 0 ≤ x from (Nat.cast_nonneg _).trans hx.1)).2 hx
  have hleft : Chebyshev.psi x = Chebyshev.psi n := by rw [Chebyshev.psi_eq_psi_coe_floor,hf]
  have hbA : b ≤ a+2 := by
    calc
      _ ≤ (1+d)*((n : ℝ)+1) := mul_le_mul_of_nonneg_left hx.2.le (by positivity)
      _ = a+(1+d) := by dsimp [a]; ring
      _ ≤ _ := by linarith only [hd']
  have hbf : ⌊b⌋₊-⌊a⌋₊ ≤ 2 := by
    have ht := Nat.floor_mono hbA
    rw [Nat.floor_add_ofNat ha (n := 2)] at ht
    change ⌊b⌋₊ ≤ ⌊a⌋₊+2 at ht
    omega
  have hright : Chebyshev.psi b - Chebyshev.psi a ≤ 2*Real.log (8*X) := by
    by_cases hb1 : 1 ≤ b
    · calc
        _ ≤ ((⌊b⌋₊-⌊a⌋₊ : ℕ) : ℝ)*Real.log b := psi_sub_le_floor_difference_mul_log ha hb
        _ ≤ _ := mul_le_mul (by exact_mod_cast hbf) (Real.log_le_log (by linarith) hb8)
          (Real.log_nonneg hb1) (by norm_num)
    · have hb2 : b < 2 := by linarith
      rw [Chebyshev.psi_eq_zero_of_lt_two hb2, Chebyshev.psi_eq_zero_of_lt_two (hb.trans_lt hb2), sub_zero]
      exact mul_nonneg (by norm_num) (Real.log_nonneg (by linarith))
  have hψnonneg : 0 ≤ Chebyshev.psi b - Chebyshev.psi a :=
    sub_nonneg.mpr (Chebyshev.psi_mono hb)
  have hd0 : 0 ≤ d*(x-n) := mul_nonneg hd (sub_nonneg.mpr hx.1)
  have hder : d*(x-n) ≤ 1 := by
    have ht := mul_le_mul hd' (show x-(n : ℝ) ≤ 1 by linarith only [hx.2])
      (sub_nonneg.mpr hx.1) (by norm_num : (0 : ℝ) ≤ 1)
    simpa only [one_mul] using ht
  unfold fermatRelativePsiError
  refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
  change |Chebyshev.psi b-Chebyshev.psi x-d*x -
    (Chebyshev.psi a-Chebyshev.psi n-d*(n : ℝ))| ≤ _
  rw [hleft,show Chebyshev.psi b-Chebyshev.psi n-d*x -
    (Chebyshev.psi a-Chebyshev.psi n-d*(n : ℝ)) =
      (Chebyshev.psi b-Chebyshev.psi a)-d*(x-n) by ring]
  exact (abs_sub _ _).trans (by
    rw [abs_of_nonneg hψnonneg,abs_of_nonneg hd0]
    linarith only [hright,hder])

/-- Fixed-length continuous exceptional measure bounds the exact integer
exception count after the cell-scale error and one possible final origin. -/
theorem card_relativePsiBadIntegers_le_of_measure {X d T R M : ℝ}
    (hX : 1 ≤ X) (hd : 0 ≤ d) (hd' : d ≤ 1) (hM : 0 ≤ M)
    (hR : 2*Real.log (8*X)+1 ≤ R)
    (hmeasure : volume (fermatRelativePsiBadReals X d T) ≤ ENNReal.ofReal M) :
    ((fermatRelativePsiBadIntegers X d (T+R)).card : ℝ) ≤ M+1 := by
  let bad := fermatRelativePsiBadIntegers X d (T+R)
  let good := bad.erase ⌊3*X⌋₊
  let cell (n : ℕ) := Set.Ico (n : ℝ) ((n : ℝ)+1)
  have hsubset : (⋃ n ∈ good, cell n) ⊆ fermatRelativePsiBadReals X d T := by
    intro x hx
    obtain ⟨n, hn, hxcell⟩ := Set.mem_iUnion₂.mp hx
    obtain ⟨hne, hnB⟩ := mem_erase.mp hn
    obtain ⟨hni, hbad⟩ := mem_filter.mp hnB
    obtain ⟨hnL, hnU⟩ := mem_Icc.mp hni
    have hnL' : X ≤ (n : ℝ) := Nat.ceil_le.mp hnL
    have h3 : 0 ≤ 3*X := by linarith
    have hnU' : (n : ℝ) ≤ 3*X := (Nat.le_floor_iff h3).1 hnU
    have hn1 : (n : ℝ)+1 ≤ 3*X := by
      have hh := (Nat.le_floor_iff h3).1 (show n+1 ≤ ⌊3*X⌋₊ by omega)
      simpa only [Nat.cast_add,Nat.cast_one] using hh
    refine ⟨⟨hnL'.trans hxcell.1, hxcell.2.le.trans hn1⟩, ?_⟩
    have herror := (abs_fermatRelativePsiError_sub_le_cell hX hd hd' hnU' hxcell).trans hR
    linarith only [(abs_le.mp herror).1, hbad]
  have hdj : Set.PairwiseDisjoint (↑good) cell := by
    intro i _ j _ hij
    apply Set.disjoint_left.mpr
    intro z zi zj
    have hi : (i : ℝ) ≤ z ∧ z < (i : ℝ)+1 := zi
    have hj : (j : ℝ) ≤ z ∧ z < (j : ℝ)+1 := zj
    rcases lt_or_gt_of_ne hij with ht | ht
    · have hj' : (i : ℝ)+1 ≤ j := by exact_mod_cast (Nat.succ_le_of_lt ht)
      linarith
    · have hi' : (j : ℝ)+1 ≤ i := by exact_mod_cast (Nat.succ_le_of_lt ht)
      linarith
  have hvol : volume (⋃ n ∈ good, cell n) = (good.card : ℝ≥0∞) := by
    rw [measure_biUnion_finset hdj (fun _ _ => measurableSet_Ico)]
    simp [cell, Real.volume_Ico, sum_const]
  have hc := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    ((measure_mono hsubset).trans hmeasure)
  rw [hvol, ENNReal.toReal_natCast, ENNReal.toReal_ofReal hM] at hc
  have hnat : bad.card ≤ good.card+1 := by
    have hh := pred_card_le_card_erase (s := bad) (a := ⌊3*X⌋₊)
    dsimp [good]
    omega
  change (bad.card : ℝ) ≤ M+1
  exact (show (bad.card : ℝ) ≤ (good.card : ℝ)+1 by exact_mod_cast hnat).trans
    (add_le_add hc le_rfl)

end FermatRank
