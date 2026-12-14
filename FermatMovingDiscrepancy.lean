module
public import FermatRestartSpanBrackets
@[expose] public section

/-! # Persistence of short-window prime discrepancies under translation -/

namespace FermatRank

private theorem primeCounting_le_add_distance {n m : ℕ} (h : n ≤ m) :
    Nat.primeCounting m ≤ Nat.primeCounting n + (m-n) := by
  unfold Nat.primeCounting Nat.primeCounting'
  have heq : m+1 = (n+1)+(m-n) := by omega
  rw [heq, Nat.count_add]
  exact Nat.add_le_add_left (Nat.count_le _) _

private theorem abs_primeSuccessorCount_sub_le {n m : ℕ} (hnm : n ≤ m) {y : ℝ} (hy : 0 ≤ y) :
    |(primeSuccessorCount m y : ℝ) - primeSuccessorCount n y| ≤ (m : ℝ)-n := by
  have hcount (j : ℕ) : (primeSuccessorCount j y : ℝ) =
      (Nat.primeCounting (⌊y⌋₊+j) : ℝ) - Nat.primeCounting j := by
    unfold primeSuccessorCount
    rw [add_comm (j : ℝ), Nat.floor_add_natCast hy,
      Nat.cast_sub (Nat.monotone_primeCounting (Nat.le_add_left _ _))]
  rw [hcount, hcount, abs_le]
  have hpc (a b : ℕ) (hab : a ≤ b) :
      (Nat.primeCounting b : ℝ) ≤ Nat.primeCounting a + ((b : ℝ)-a) := by
    have hh : (Nat.primeCounting b : ℝ) ≤ ((Nat.primeCounting a + (b-a) : ℕ) : ℝ) :=
      Nat.cast_le.mpr (primeCounting_le_add_distance hab)
    rwa [Nat.cast_add, Nat.cast_sub hab] at hh
  have h1 := hpc n m hnm
  have h2 := hpc (⌊y⌋₊+n) (⌊y⌋₊+m) (Nat.add_le_add_left hnm _)
  push_cast at h2
  have h3 : (Nat.primeCounting n : ℝ) ≤ Nat.primeCounting m :=
    Nat.cast_le.mpr (Nat.monotone_primeCounting hnm)
  have h4 : (Nat.primeCounting (⌊y⌋₊+n) : ℝ) ≤ Nat.primeCounting (⌊y⌋₊+m) :=
    Nat.cast_le.mpr (Nat.monotone_primeCounting (Nat.add_le_add_left hnm _))
  constructor <;> linarith [h1,h2,h3,h4]

private theorem abs_smoothShortCount_sub_le {X y : ℝ} (hX : 1 < X) (hL : 1 ≤ Real.log X)
    (hy : 0 ≤ y) (hyX : y ≤ X*Real.log X) {n m : ℕ} (hn : X ≤ (n : ℝ)) (hnm : n ≤ m) :
    |y / Real.log m - y / Real.log n| ≤ (m : ℝ)-n := by
  let a : ℝ := n
  let b : ℝ := m
  have hx : 0 < X := by linarith
  have ha : 0 < a := hx.trans_le hn
  have hab : a ≤ b := Nat.cast_le.mpr hnm
  have hb := ha.trans_le hab
  have hla := (Real.log_le_log hx hn)
  have hlab := Real.log_le_log ha hab
  have hla1 : 1 ≤ Real.log a := hL.trans hla
  have hla0 : 0 < Real.log a := by linarith
  have hlb0 : 0 < Real.log b := hla0.trans_le hlab
  have hdlog : Real.log b - Real.log a ≤ (b-a)/a := by
    have h := Real.log_le_sub_one_of_pos (div_pos hb ha)
    rw [Real.log_div hb.ne' ha.ne'] at h
    simpa only [sub_div, div_self ha.ne'] using h
  have hcoef : y / (Real.log b * Real.log a) ≤ X := by
    apply (div_le_iff₀ (mul_pos hlb0 hla0)).2
    refine hyX.trans (mul_le_mul_of_nonneg_left (hla.trans ?_) hx.le)
    have ht := mul_le_mul hlab hla1 zero_le_one hlb0.le
    simpa only [mul_one] using ht
  have ht : y / Real.log b ≤ y / Real.log a := div_le_div_of_nonneg_left hy hla0 hlab
  change |y / Real.log b - y / Real.log a| ≤ b-a
  rw [abs_of_nonpos (sub_nonpos.mpr ht)]
  calc
    _ = (y/(Real.log b*Real.log a))*(Real.log b-Real.log a) := by field_simp; ring
    _ ≤ X*((b-a)/a) := mul_le_mul hcoef hdlog (sub_nonneg.mpr hlab) hx.le
    _ ≤ a*((b-a)/a) := mul_le_mul_of_nonneg_right hn (by positivity)
    _ = _ := by field_simp

/-- At fixed window length, translating both endpoints by an integer
distance changes the absolute count discrepancy by at most twice that
distance. The prime part and the smooth part each cost at most the distance. -/
theorem abs_fermatShortCountError_sub_le {X y : ℝ} (hX : 1 < X) (hL : 1 ≤ Real.log X)
    (hy : 0 ≤ y) (hyX : y ≤ X*Real.log X) {n m : ℕ} (hn : X ≤ (n : ℝ)) (hnm : n ≤ m) :
    |fermatShortCountError m y - fermatShortCountError n y| ≤ 2*((m : ℝ)-n) := by
  unfold fermatShortCountError
  refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
  rw [show (primeSuccessorCount m y : ℝ) - y/Real.log m - (↑(primeSuccessorCount n y) - y/Real.log n) =
    (↑(primeSuccessorCount m y) - ↑(primeSuccessorCount n y)) - (y/Real.log m-y/Real.log n) by ring]
  exact (abs_sub _ _).trans ((add_le_add (abs_primeSuccessorCount_sub_le hnm hy)
    (abs_smoothShortCount_sub_le hX hL hy hyX hn hnm)).trans_eq (by ring))

/-- A discrepancy exceeding `e` persists above `e/2` at all integer
translations of size at most `e/4`. The witness length stays fixed. -/
theorem half_error_lt_of_nearby {X y e : ℝ} (hX : 1 < X) (hL : 1 ≤ Real.log X)
    (hy : 0 ≤ y) (hyX : y ≤ X*Real.log X) {n m : ℕ}
    (hn : X ≤ (n : ℝ)) (hm : X ≤ (m : ℝ))
    (hlo : (n : ℝ) ≤ (m : ℝ)+e/4) (hhi : (m : ℝ) ≤ (n : ℝ)+e/4)
    (hwitness : e < fermatShortCountError n y) : e/2 < fermatShortCountError m y := by
  by_cases hnm : n ≤ m
  · have hb := abs_fermatShortCountError_sub_le hX hL hy hyX hn hnm
    linarith only [(abs_le.mp hb).1, hhi, hwitness]
  · have hb := abs_fermatShortCountError_sub_le hX hL hy hyX hm (le_of_not_ge hnm)
    linarith only [(abs_le.mp hb).2, hlo, hwitness]

end FermatRank
