module
public import FermatUnorderedPairs
public import FermatRank.BitCellCrossing
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
@[expose] public section

/-!
# Uniform size of the unordered-pair prefix cutoff

The continuous cutoff is strict and represents the integer cutoff exactly.
A uniform additive square-root error accounts for the bit-length rounding.
-/

namespace FermatRank

open Filter Asymptotics

/-- The continuous span endpoint at the pair's product bit length. -/
noncomputable def fermatPairReach (p q : ℕ) : ℝ :=
  let u : ℝ := (scanWidth (fermatPairBits p q) + 1 : ℕ)
  2 * u + Real.sqrt (8 * u * p)

/-- The real cutoff represents the exact hit condition, including the
strict inequality at an integer endpoint. -/
theorem fermatPairPrefixHit_iff_span_lt_reach {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp2 : 2 < p) (hpq : p < q) : fermatPairPrefixHit p q ↔ (q : ℝ) - p < fermatPairReach p q := by
  unfold fermatPairPrefixHit
  rw [prefix_contains_midpoint_iff hp hq hp2 hpq]
  let u := scanWidth (fermatPairBits p q) + 1
  have hu : 1 ≤ u := by dsimp [u]; omega
  have hpos : 1 ≤ 8 * u * p := Nat.mul_pos (Nat.mul_pos (by norm_num) hu) hp.pos
  change q ≤ p + 2 * u + Nat.sqrt (8 * u * p - 1) ↔ _
  rw [← nat_lt_add_sqrt_iff hpos, sub_lt_iff_lt_add']
  unfold fermatPairReach
  push_cast
  rw [add_assoc]
  simp [u]

/-- The two bit-cell inequalities for the actual product length. -/
theorem fermatPairBits_cell {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    2 ^ (fermatPairBits p q - 1) ≤ p * q ∧ p * q < 2 ^ fermatPairBits p q := by
  exact ⟨by simpa [fermatPairBits] using Nat.pow_log_le_self 2 (Nat.mul_pos hp hq).ne',
    Nat.lt_pow_succ_log_self (by norm_num) _⟩

private theorem fermatPairBits_log_bounds {p q : ℕ} (hp : 0 < p) (hpq : p ≤ q) (hqp : q ≤ 2 * p) :
    2 * Real.log (p : ℝ) / Real.log 2 ≤ (fermatPairBits p q : ℝ) ∧
      (fermatPairBits p q : ℝ) ≤ 2 * Real.log (p : ℝ) / Real.log 2 + 2 := by
  let ℓ := fermatPairBits p q
  have hℓ : 1 ≤ ℓ := by dsimp [ℓ, fermatPairBits]; omega
  have hpR : 0 < (p : ℝ) := by exact_mod_cast hp
  have hqR : 0 < (q : ℝ) := hpR.trans_le (Nat.cast_le.mpr hpq)
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨hlo, hhi⟩ := fermatPairBits_cell hp (hp.trans_le hpq)
  have hloR : (2 : ℝ) ^ (ℓ - 1) ≤ (p : ℝ) * q := by exact_mod_cast hlo
  have hhiR : (p : ℝ) * q < (2 : ℝ) ^ ℓ := by exact_mod_cast hhi
  have hlog := Real.log_le_log (by positivity : 0 < (2 : ℝ) ^ (ℓ - 1)) hloR
  have hlog' := Real.log_lt_log (mul_pos hpR hqR) hhiR
  rw [Real.log_pow, Real.log_mul hpR.ne' hqR.ne', Nat.cast_sub hℓ, Nat.cast_one] at hlog
  rw [Real.log_pow, Real.log_mul hpR.ne' hqR.ne'] at hlog'
  have hpqLog := Real.log_le_log hpR (show (p : ℝ) ≤ q by exact_mod_cast hpq)
  have hqpLog := Real.log_le_log hqR (show (q : ℝ) ≤ 2 * p by exact_mod_cast hqp)
  rw [Real.log_mul (by norm_num) hpR.ne'] at hqpLog
  refine ⟨(div_le_iff₀ hl).2 (by linarith), ?_⟩
  calc
    _ ≤ (2 * Real.log (p : ℝ) + 2 * Real.log 2) / Real.log 2 :=
      (le_div_iff₀ hl).2 (by nlinarith only [hlog, hqpLog])
    _ = _ := by field_simp

/-- For all pairs with comparable factors, the continuous reach is bounded
by `cStar √p log p` plus a uniform additive square-root error. -/
theorem eventually_fermatPairReach_between : ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop,
    ∀ (p q : ℕ), x ≤ (p : ℝ) → p ≤ q → q ≤ 2 * p →
      cStar * (Real.sqrt (p : ℝ) * Real.log (p : ℝ)) ≤ fermatPairReach p q ∧
      fermatPairReach p q ≤ cStar * (Real.sqrt (p : ℝ) * Real.log (p : ℝ)) + C * Real.sqrt (p : ℝ) := by
  let D := ((2 / Real.log 2) + 2) ^ 2 / 32 + 4
  refine ⟨D + 5, by dsimp [D]; positivity, ?_⟩
  have hpow := (isLittleO_iff.mp (isLittleO_log_rpow_rpow_atTop (2 : ℝ)
    (show (0 : ℝ) < 1 / 2 by norm_num))) (show (0 : ℝ) < 1 by norm_num)
  obtain ⟨L, hL⟩ := eventually_atTop.mp (hpow.and (Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ))))
  filter_upwards [eventually_ge_atTop (max (2 : ℝ) L)] with x hx p q hp hpq hqp
  have hpR : 0 < (p : ℝ) := by linarith [(le_max_left (2 : ℝ) L).trans (hx.trans hp)]
  have hp0 : 0 < p := by exact_mod_cast hpR
  obtain ⟨hsize, hl⟩ := hL (p : ℝ) ((le_max_right _ _).trans (hx.trans hp))
  let l := Real.log (p : ℝ)
  have hl0 : 0 < l := by change 1 ≤ l at hl; linarith
  have hsize' : l ^ (2 : ℕ) ≤ Real.sqrt (p : ℝ) := by
    change ‖l ^ (2 : ℝ)‖ ≤ 1 * ‖(p : ℝ) ^ (1 / 2 : ℝ)‖ at hsize
    simpa only [Real.rpow_two, ← Real.sqrt_eq_rpow, one_mul, Real.norm_of_nonneg (sq_nonneg l),
      Real.norm_of_nonneg (Real.sqrt_nonneg (p : ℝ))] using hsize
  let ℓ := fermatPairBits p q
  let u : ℝ := (scanWidth ℓ + 1 : ℕ)
  have hu : 0 ≤ u := Nat.cast_nonneg _
  have hdu := dEll_bounds ℓ
  have huEq : u = (ℓ : ℝ) ^ 2 / 64 + dEll ℓ := scanWidth_add_one_eq ℓ
  let b := (ℓ : ℝ) / (2 * Real.sqrt 2)
  have hs2 : (Real.sqrt 2) ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have hs2pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2large : 1 ≤ Real.sqrt 2 := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 2 by norm_num)
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hbSq : b ^ 2 = (ℓ : ℝ) ^ 2 / 8 := by
    dsimp [b]
    rw [div_pow, mul_pow, hs2]
    norm_num
  have hradlo : b ≤ Real.sqrt (8 * u) := calc
    _ = Real.sqrt (b ^ 2) := (Real.sqrt_sq hb).symm
    _ ≤ _ := Real.sqrt_le_sqrt (by nlinarith only [hbSq, huEq, hdu.1])
  have hradhi : Real.sqrt (8 * u) ≤ b + 4 := calc
    _ ≤ Real.sqrt ((b + 4) ^ 2) := Real.sqrt_le_sqrt (by nlinarith only [hbSq, huEq, hdu.2, hb])
    _ = _ := Real.sqrt_sq (by positivity)
  obtain ⟨hbitslo, hbitshi⟩ := fermatPairBits_log_bounds hp0 hpq hqp
  change 2 * l / Real.log 2 ≤ (ℓ : ℝ) at hbitslo
  change (ℓ : ℝ) ≤ 2 * l / Real.log 2 + 2 at hbitshi
  have hbLo : cStar * l ≤ b := calc
    _ = (2 * l / Real.log 2) / (2 * Real.sqrt 2) := by unfold cStar; ring
    _ ≤ _ := div_le_div_of_nonneg_right hbitslo (by positivity)
  have hbHi : b ≤ cStar * l + 1 := calc
    _ ≤ (2 * l / Real.log 2 + 2) / (2 * Real.sqrt 2) := div_le_div_of_nonneg_right hbitshi (by positivity)
    _ = cStar * l + 1 / Real.sqrt 2 := by unfold cStar; ring
    _ ≤ _ := add_le_add le_rfl ((div_le_iff₀ hs2pos).2 (by simp [hs2large]))
  have hℓbound : (ℓ : ℝ) ≤ ((2 / Real.log 2) + 2) * l := by
    refine hbitshi.trans ?_
    change 1 ≤ l at hl
    nlinarith only [hl, show 2 * l / Real.log 2 + 2 * l = ((2 / Real.log 2) + 2) * l by ring]
  have huBound : 2 * u ≤ D * l ^ 2 := by
    have hsq := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) ℓ) hℓbound 2
    have hlSq : 1 ≤ l ^ 2 := by
      change 1 ≤ l at hl
      simpa using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hl 2
    dsimp only [D]
    rw [mul_pow] at hsq
    nlinarith only [huEq, hdu.2, hsq, hlSq]
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have reach : fermatPairReach p q = 2 * u + Real.sqrt (p : ℝ) * Real.sqrt (8 * u) := by
    change 2 * u + Real.sqrt (8 * u * p) = _
    rw [Real.sqrt_mul (by positivity : 0 ≤ 8 * u), mul_comm (Real.sqrt (8 * u))]
  have hbaseHi : Real.sqrt (8 * u) ≤ cStar * l + 5 := hradhi.trans (by linarith)
  have hlow := mul_le_mul_of_nonneg_left (hbLo.trans hradlo) (Real.sqrt_nonneg (p : ℝ))
  have hhigh := mul_le_mul_of_nonneg_left hbaseHi (Real.sqrt_nonneg (p : ℝ))
  have hu2 := huBound.trans (mul_le_mul_of_nonneg_left hsize' hD)
  rw [reach]
  change cStar * (Real.sqrt (p : ℝ) * l) ≤ _ ∧ _ ≤ cStar * (Real.sqrt (p : ℝ) * l) + _
  constructor
  · nlinarith only [hu, hlow]
  · nlinarith only [hu2, hhigh]

/-- The strict real cutoff is trapped between multiplicative perturbations
of its leading span, uniformly over all prescribed pairs. -/
theorem eventually_fermatPairPrefixHit_bracket (η : ℝ) (hη : 0 < η) :
    ∀ᶠ X : ℝ in atTop, ∀ p q : ℕ, p ∈ dyadicPrimeValues X → q ∈ dyadicPrimeValues X → p < q →
      ((q : ℝ) - p ≤ (cStar - η) * (Real.sqrt (p : ℝ) * Real.log (p : ℝ)) → fermatPairPrefixHit p q) ∧
      (fermatPairPrefixHit p q → (q : ℝ) - p ≤ (cStar + η) * (Real.sqrt (p : ℝ) * Real.log (p : ℝ))) := by
  obtain ⟨C, hC, h⟩ := eventually_fermatPairReach_between
  have hlog : ∀ᶠ X : ℝ in atTop, C / η ≤ Real.log X :=
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [h, hlog, eventually_ge_atTop (3 : ℝ)] with X hX hlarge hX3 p q hp hq hpq
  have hx : 0 < X := by linarith
  obtain ⟨hpPrime, hpStart, _⟩ := (mem_dyadicPrimeValues_iff hx.le p).1 hp
  obtain ⟨hqPrime, _, hqEnd⟩ := (mem_dyadicPrimeValues_iff hx.le q).1 hq
  have hp2 : 2 < p := by exact_mod_cast (show (2 : ℝ) < (p : ℝ) by linarith)
  have hqp : q ≤ 2 * p := by exact_mod_cast (show (q : ℝ) ≤ 2 * (p : ℝ) by linarith)
  have hlp := Real.log_le_log hx hpStart.le
  have hP : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr (hx.trans hpStart)
  have hpl : 0 < Real.log (p : ℝ) := Real.log_pos (by linarith)
  obtain ⟨hlo, hhi⟩ := hX p q hpStart.le hpq.le hqp
  have hη' : C ≤ η * Real.log (p : ℝ) := by
    have := (div_le_iff₀ hη).1 (hlarge.trans hlp)
    nlinarith only [this]
  rw [fermatPairPrefixHit_iff_span_lt_reach hpPrime hqPrime hp2 hpq]
  constructor
  · intro hle
    nlinarith only [hle, hlo, mul_pos hη (mul_pos hP hpl)]
  · intro hlt
    nlinarith only [hlt, hhi, mul_le_mul_of_nonneg_right hη' hP.le]

end FermatRank
