module
public import FermatPrimeBlockDiscrepancy
public import FermatPrimePowerSummation
public import FermatDyadicPrimeCount
@[expose] public section

/-!
# The dyadic power mean for the Fermat power-rank coefficient

The weighted mean uses quantitative prime-count normalization on the whole
real block. The error is one inverse logarithm for each fixed exponent.
-/

namespace FermatRank

open Filter Finset MeasureTheory
open scoped Interval

/-- The mean power of `p/X` over the actual prime starts on the dyadic block. -/
noncomputable def primeStartPowerMean (X s : ℝ) : ℝ :=
  (∑ i ∈ primeStartIndices X, (nthPrime i : ℝ) ^ s) / (X ^ s * (primeStartIndices X).card)

private theorem primePower_reference_integral {X s : ℝ} (hX : 1 < X) (hs : 0 ≤ s) :
    (2 * X) ^ s * (X / Real.log X) -
        (∫ t in X..(2 * X), (s * t ^ (s - 1)) * ((t - X) / Real.log X)) =
      ((2 : ℝ) ^ (s + 1) - 1) / (s + 1) * (X ^ (s + 1) / Real.log X) := by
  have hx : 0 < X := by linarith
  have hXX : X ≤ 2 * X := by linarith
  have hL : 0 < Real.log X := Real.log_pos hX
  have hs1 : 0 < s + 1 := by linarith
  let F (t : ℝ) := (s / (s + 1) * t ^ (s + 1) - X * t ^ s) / Real.log X
  have hd (t : ℝ) (ht : t ∈ Set.uIcc X (2 * X)) :
      HasDerivAt F ((s * t ^ (s - 1)) * ((t - X) / Real.log X)) t := by
    rw [Set.uIcc_of_le hXX] at ht
    have htpos : 0 < t := hx.trans_le ht.1
    have h₁ := Real.hasDerivAt_rpow_const (x := t) (p := s + 1) (Or.inl htpos.ne')
    have h₂ := Real.hasDerivAt_rpow_const (x := t) (p := s) (Or.inl htpos.ne')
    convert (((h₁.const_mul (s / (s + 1))).sub (h₂.const_mul X)).div_const (Real.log X)) using 1
    have htPow : t ^ (s - 1) * t = t ^ s := by
      calc
        _ = t ^ (s - 1) * t ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_add htpos]; congr 1; ring
    rw [show s + 1 - 1 = s by ring, ← htPow]
    field_simp
  have hInt : IntervalIntegrable (fun t : ℝ => (s * t ^ (s - 1)) * ((t - X) / Real.log X))
      volume X (2 * X) := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hXX]
    intro t ht
    have ht0 : t ≠ 0 := (hx.trans_le ht.1).ne'
    exact ((continuousAt_const.mul (continuousAt_id.rpow_const (Or.inl ht0))).mul
      ((continuousAt_id.sub continuousAt_const).div_const _)).continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hInt]
  dsimp [F]
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hx.le,
    Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hx.le,
    Real.rpow_add_one (by norm_num : (2 : ℝ) ≠ 0), Real.rpow_add_one hx.ne']
  field_simp
  ring

private theorem primePower_sum_discrepancy {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
      |(∑ i ∈ primeStartIndices X, (nthPrime i : ℝ) ^ s) -
        ((2 : ℝ) ^ (s + 1) - 1) / (s + 1) * (X ^ (s + 1) / Real.log X)| ≤
        C * (X ^ (s + 1) / Real.log X ^ 2) := by
  obtain ⟨C, hC, hdisc⟩ := eventually_primeCounting_dyadic_discrepancy
  refine ⟨C * ((2 : ℝ) ^ s + s), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℝ), hdisc] with X hX hdiscX
  have hx : 0 < X := by linarith
  have hXX : X ≤ 2 * X := by linarith
  have hL : 0 < Real.log X := Real.log_pos (by linarith)
  let P (t : ℝ) := (Nat.primeCounting ⌊t⌋₊ : ℝ) - Nat.primeCounting ⌊X⌋₊
  let L (t : ℝ) := (t - X) / Real.log X
  let g (t : ℝ) := s * t ^ (s - 1)
  let E (t : ℝ) := g t * (P t - L t)
  have hIntG : ContinuousOn g (Set.uIcc X (2 * X)) := by
    rw [Set.uIcc_of_le hXX]
    intro t ht
    exact (continuousAt_const.mul
      (continuousAt_id.rpow_const (Or.inl (hx.trans_le ht.1).ne'))).continuousWithinAt
  have hMono : Monotone P := by
    intro a b hab
    dsimp [P]
    exact sub_le_sub_right (Nat.cast_le.mpr (Nat.monotone_primeCounting (Nat.floor_mono hab))) _
  have hIntP : IntervalIntegrable (fun t => g t * P t) volume X (2 * X) := by
    simpa only [mul_comm] using hMono.intervalIntegrable.mul_continuousOn hIntG
  have hIntL : IntervalIntegrable (fun t => g t * L t) volume X (2 * X) :=
    (hIntG.mul (by dsimp [L]; fun_prop)).intervalIntegrable
  have hE : |∫ t in X..(2 * X), E t| ≤ (s * X ^ (s - 1)) * (C * (X / Real.log X ^ 2)) * X := by
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (f := E)
      (C := (s * X ^ (s - 1)) * (C * (X / Real.log X ^ 2))) (a := X) (b := 2 * X) (by
        intro t ht
        rw [Set.uIoc_of_le hXX] at ht
        have htpos := hx.trans_le ht.1.le
        have hg : 0 ≤ g t := mul_nonneg hs (by positivity)
        have hpow : t ^ (s - 1) ≤ X ^ (s - 1) :=
          Real.rpow_le_rpow_of_nonpos hx ht.1.le (by linarith)
        rw [Real.norm_eq_abs, show E t = g t * (P t - L t) from rfl, abs_mul, abs_of_nonneg hg]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hpow hs) (hdiscX t ht.1.le ht.2)
          (abs_nonneg _) (by positivity))
    simpa only [Real.norm_eq_abs, two_mul, add_sub_cancel_right, abs_of_pos hx] using hb
  rw [sum_primeStartIndices_rpow_eq_abel hx, ← primePower_reference_integral (by linarith : 1 < X) hs]
  change |((2 * X) ^ s * P (2 * X) - ∫ t in X..(2 * X), g t * P t) -
    ((2 * X) ^ s * (X / Real.log X) - ∫ t in X..(2 * X), g t * L t)| ≤ _
  have hexp : L (2 * X) = X / Real.log X := by dsimp [L]; ring
  rw [← hexp]
  have hsplit : ((2 * X) ^ s * P (2 * X) - ∫ t in X..(2 * X), g t * P t) -
      ((2 * X) ^ s * L (2 * X) - ∫ t in X..(2 * X), g t * L t) =
        (2 * X) ^ s * (P (2 * X) - L (2 * X)) - ∫ t in X..(2 * X), E t := by
    simp only [E, mul_sub, intervalIntegral.integral_sub hIntP hIntL]
    ring
  rw [hsplit]
  calc
    _ ≤ |(2 * X) ^ s * (P (2 * X) - L (2 * X))| + |∫ t in X..(2 * X), E t| := abs_sub _ _
    _ ≤ (2 * X) ^ s * (C * (X / Real.log X ^ 2)) +
        (s * X ^ (s - 1)) * (C * (X / Real.log X ^ 2)) * X := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (2 * X) ^ s)]
      exact add_le_add (mul_le_mul_of_nonneg_left (hdiscX (2 * X) hXX le_rfl) (by positivity)) hE
    _ = _ := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hx.le, Real.rpow_add_one hx.ne']
      have hp : X ^ (s - 1) * X = X ^ s := by
        calc
          _ = X ^ (s - 1) * X ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = _ := by rw [← Real.rpow_add hx]; congr 1; ring
      calc
        _ = C * ((2 : ℝ) ^ s * X ^ s + s * (X ^ (s - 1) * X)) * (X / Real.log X ^ 2) := by ring
        _ = _ := by rw [hp]; ring

/-- The weighted prime mean giving the power-rank coefficient has error
`O_s(1/log X)`. In the manuscript the exponent is `s = 2β - 1`. -/
theorem eventually_primeStartPowerMean_sub_le {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
      |primeStartPowerMean X s - (((2 : ℝ) ^ (s + 1) - 1) / (s + 1))| ≤ C / Real.log X := by
  obtain ⟨C₁, hC₁, hsum⟩ := primePower_sum_discrepancy hs hs'
  obtain ⟨C₂, hC₂, hcard⟩ := eventually_primeStartIndices_card_discrepancy
  let a := (((2 : ℝ) ^ (s + 1) - 1) / (s + 1))
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr (Real.one_le_rpow (by norm_num) (by linarith))) (by linarith)
  refine ⟨4 * (C₁ + a * C₂), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℝ), hsum, hcard, eventually_primeStartIndices_card_lower] with
    X hX hsumX hcardX hlower
  have hx : 0 < X := by linarith
  have hL : 0 < Real.log X := Real.log_pos (by linarith)
  let S := ∑ i ∈ primeStartIndices X, (nthPrime i : ℝ) ^ s
  let N : ℝ := (primeStartIndices X).card
  have hN : 0 < N := (div_pos hx (by positivity)).trans_le hlower
  have hdenom : 0 < X ^ s * N := by positivity
  have hnum : |S - a * (X ^ s * N)| ≤ (C₁ + a * C₂) * (X ^ (s + 1) / Real.log X ^ 2) := by
    change |S - a * (X ^ (s + 1) / Real.log X)| ≤ _ at hsumX
    rw [Real.rpow_add_one hx.ne'] at hsumX ⊢
    have heq : S - a * (X ^ s * N) =
        (S - a * (X ^ s * X / Real.log X)) - a * X ^ s * (N - X / Real.log X) := by ring
    rw [heq]
    calc
      _ ≤ |S - a * (X ^ s * X / Real.log X)| + |a * X ^ s * (N - X / Real.log X)| := abs_sub _ _
      _ ≤ C₁ * (X ^ s * X / Real.log X ^ 2) +
          a * X ^ s * (C₂ * (X / Real.log X ^ 2)) := by
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ a * X ^ s)]
        exact add_le_add hsumX (mul_le_mul_of_nonneg_left hcardX (by positivity))
      _ = _ := by ring
  unfold primeStartPowerMean
  change |S / (X ^ s * N) - a| ≤ _
  rw [show S / (X ^ s * N) - a = (S - a * (X ^ s * N)) / (X ^ s * N) by field_simp,
    abs_div, abs_of_pos hdenom]
  calc
    _ ≤ ((C₁ + a * C₂) * (X ^ (s + 1) / Real.log X ^ 2)) / (X ^ s * N) :=
      div_le_div_of_nonneg_right hnum hdenom.le
    _ ≤ ((C₁ + a * C₂) * (X ^ (s + 1) / Real.log X ^ 2)) / (X ^ s * (X / (4 * Real.log X))) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (mul_le_mul_of_nonneg_left hlower (by positivity))
    _ = _ := by rw [Real.rpow_add_one hx.ne']; field_simp

/-- The average of the normalized quadratic model has the exact coefficient
for the power-rank continuum, with relative scale error `O(1/log X)`. -/
theorem eventually_powerRank_quadraticModel_coefficient (c β : ℝ) (hβ : 1 / 2 ≤ β) (hβ' : β < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
      |c ^ 2 / 16 * primeStartPowerMean X (2 * β - 1) -
        c ^ 2 * ((2 : ℝ) ^ (2 * β) - 1) / (32 * β)| ≤ C / Real.log X := by
  obtain ⟨C, hC, h⟩ := eventually_primeStartPowerMean_sub_le
    (s := 2 * β - 1) (by linarith) (by linarith)
  refine ⟨(c ^ 2 / 16 + 1) * C, by positivity, ?_⟩
  filter_upwards [h, eventually_gt_atTop (1 : ℝ)] with X hX hXpos
  have hL := Real.log_pos hXpos
  have heq : c ^ 2 * ((2 : ℝ) ^ (2 * β) - 1) / (32 * β) = c ^ 2 / 16 *
      (((2 : ℝ) ^ (2 * β - 1 + 1) - 1) / (2 * β - 1 + 1)) := by
    rw [show 2 * β - 1 + 1 = 2 * β by ring]
    ring
  rw [heq, ← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ c ^ 2 / 16)]
  calc
    _ ≤ c ^ 2 / 16 * (C / Real.log X) := mul_le_mul_of_nonneg_left hX (by positivity)
    _ ≤ (c ^ 2 / 16 + 1) * (C / Real.log X) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = _ := by ring

end FermatRank
