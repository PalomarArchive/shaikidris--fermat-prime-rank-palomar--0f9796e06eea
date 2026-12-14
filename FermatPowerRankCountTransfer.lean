module
public import FermatPrimeSuccessorCount
public import FermatPowerRankMeanTransfer
@[expose] public section

/-!
# The power-rank mean from the pointwise prime-count brackets

The bracket is centred at the actual floored rank times `log p`. Inverting
both counts and absorbing the floor error supplies the prime-span estimate.
-/

namespace FermatRank

open Filter Asymptotics Finset
open scoped Topology

private theorem rpow_neg_three_eq_inv {x : ℝ} (hx : 0 ≤ x) :
    x ^ (-3 : ℝ) = (x ^ (3 : ℕ))⁻¹ := calc
  _ = (x ^ (3 : ℝ))⁻¹ := Real.rpow_neg hx 3
  _ = (x ^ ((3 : ℕ) : ℝ))⁻¹ := by norm_num
  _ = _ := by rw [Real.rpow_natCast]

/-- The two pointwise prime-count inequalities around the prescribed rank.
The radii are `k log p (1 ± (log X)⁻³)`. -/
def UniformPowerRankCountBrackets (c β : ℝ) : Prop :=
  ∀ᶠ X : ℝ in atTop, ∀ i ∈ primeStartIndices X,
    let p := nthPrime i
    let k := fermatPowerRank c β p
    let m := (k : ℝ) * Real.log p
    primeSuccessorCount p (m * (1 - (Real.log X) ^ (-3 : ℝ))) < k ∧
      k ≤ primeSuccessorCount p (m * (1 + (Real.log X) ^ (-3 : ℝ)))

/-- The exact count brackets yield the required uniform span estimate,
including the floor error in `⌊c p^β⌋`. -/
theorem uniformPowerRankSpanEstimate_of_countBrackets (c β : ℝ) (hc : 0 < c) (hβ : 0 < β)
    (hcount : UniformPowerRankCountBrackets c β) : UniformPowerRankSpanEstimate c β := by
  have hpow : ∀ᶠ p : ℝ in atTop, Real.log p ^ (3 : ℕ) ≤ p ^ β := by
    have h := (isLittleO_iff.mp (isLittleO_log_rpow_rpow_atTop (3 : ℝ) hβ)) (show (0 : ℝ) < 1 by norm_num)
    filter_upwards [h, eventually_ge_atTop (2 : ℝ)] with p hp hp2
    have hp0 : 0 ≤ p := by linarith
    have hlog : 0 ≤ Real.log p := Real.log_nonneg (by linarith)
    change ‖Real.log p ^ (3 : ℝ)‖ ≤ 1 * ‖p ^ β‖ at hp
    calc
      _ = Real.log p ^ ((3 : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
      _ = Real.log p ^ (3 : ℝ) := by norm_num
      _ ≤ _ := by simpa only [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg hlog 3),
        Real.norm_of_nonneg (Real.rpow_nonneg hp0 β)] using hp
  obtain ⟨P, hP⟩ := eventually_atTop.mp hpow
  refine ⟨c + 1, by positivity, ?_⟩
  filter_upwards [hcount, eventually_ge_atTop (max (2 : ℝ) P)] with X hX hlow i hi
  have hX2 := (le_max_left _ _).trans hlow
  have hXP := (le_max_right _ _).trans hlow
  have hx : 0 < X := by linarith
  obtain ⟨hpStart, _⟩ := (mem_primeStartIndices_iff hx.le i).1 hi
  let p := nthPrime i
  let k := fermatPowerRank c β p
  let L := Real.log X
  let u := (p : ℝ) ^ β * Real.log p
  let m := (k : ℝ) * Real.log p
  have hp0 : 0 < (p : ℝ) := hx.trans hpStart
  have hL : 0 < L := Real.log_pos (by linarith)
  have hlog : L ≤ Real.log (p : ℝ) := Real.log_le_log hx hpStart.le
  have hplog : 0 < Real.log (p : ℝ) := hL.trans_le hlog
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hm : 0 ≤ m := by dsimp [m]; positivity
  have hpowX : L ^ (3 : ℕ) ≤ (p : ℝ) ^ β :=
    (pow_le_pow_left₀ hL.le hlog 3).trans (hP (p : ℝ) (hXP.trans hpStart.le))
  have hfloor : (k : ℝ) ≤ c * (p : ℝ) ^ β := Nat.floor_le (by positivity)
  have hfloor' : c * (p : ℝ) ^ β < (k : ℝ) + 1 := by
    simpa only [k, fermatPowerRank] using Nat.lt_floor_add_one (c * (p : ℝ) ^ β)
  have hmCap : m ≤ c * u := by dsimp [m, u]; nlinarith only [mul_le_mul_of_nonneg_right hfloor hplog.le]
  have hdiff : |m - c * u| ≤ u / L ^ 3 := by
    have hplus := mul_le_mul_of_nonneg_right hfloor'.le hplog.le
    have hdiff' : |m - c * u| ≤ Real.log (p : ℝ) := by
      rw [abs_of_nonpos (sub_nonpos.mpr hmCap), neg_sub]
      dsimp [m, u]
      nlinarith only [hplus]
    refine hdiff'.trans ((le_div_iff₀ (by positivity : 0 < L ^ 3)).2 ?_)
    dsimp [u]
    exact (mul_le_mul_of_nonneg_left hpowX hplog.le).trans_eq (by ring)
  obtain ⟨hleft, hright⟩ := hX i hi
  change primeSuccessorCount p (m * (1 - L ^ (-3 : ℝ))) < k at hleft
  change k ≤ primeSuccessorCount p (m * (1 + L ^ (-3 : ℝ))) at hright
  have hneg := rpow_neg_three_eq_inv hL.le
  rw [hneg, show m * (1 - (L ^ (3 : ℕ))⁻¹) = m - m / L ^ 3 by ring] at hleft
  rw [hneg, show m * (1 + (L ^ (3 : ℕ))⁻¹) = m + m / L ^ 3 by ring] at hright
  have hspan := abs_primeSpan_sub_le_of_count_bracket i k m (m / L ^ 3) hm (by positivity)
    (fun _ => hleft) hright
  change |primeSpan i k - c * u| ≤ (c + 1) * u / L ^ 3
  calc
    _ ≤ |primeSpan i k - m| + |m - c * u| := abs_sub_le _ _ _
    _ ≤ m / L ^ 3 + u / L ^ 3 := add_le_add hspan hdiff
    _ ≤ c * u / L ^ 3 + u / L ^ 3 := add_le_add
      (div_le_div_of_nonneg_right hmCap (by positivity : 0 ≤ L ^ (3 : ℕ))) le_rfl
    _ = _ := by ring

/-- The exact power-rank mean in the uniform regime from the two actual
prime-count tests at the manuscript's comparison lengths. -/
theorem eventually_normalizedFermatPowerRankMean_sub_le_of_countBrackets (c β : ℝ) (hc : 0 < c)
    (hβ : 1 / 2 ≤ β) (hβ' : β < 1) (hcount : UniformPowerRankCountBrackets c β) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
      |normalizedFermatPowerRankMean X c β - c ^ 2 * ((2 : ℝ) ^ (2 * β) - 1) / (32 * β)| ≤
        C / Real.log X :=
  eventually_normalizedFermatPowerRankMean_sub_le_of_uniform c β hc hβ hβ'
    (uniformPowerRankSpanEstimate_of_countBrackets c β hc (by linarith) hcount)

/-- At the prescribed power rank the actual normalized step count tends to
`c²/16` along every prime, given the uniform count brackets. -/
theorem tendsto_fermatPowerRankStepCount_of_countBrackets (c β : ℝ) (hc : 0 < c)
    (hβ : 1 / 2 ≤ β) (hβ' : β < 1) (hcount : UniformPowerRankCountBrackets c β) :
    Tendsto (fun i : ℕ => (fermatStepCount (nthPrime i)
      (nthPrime (i + fermatPowerRank c β (nthPrime i))) : ℝ) /
        ((nthPrime i : ℝ) ^ (2 * β - 1) * Real.log (nthPrime i) ^ 2)) atTop (𝓝 (c ^ 2 / 16)) := by
  obtain ⟨A, hA, h⟩ := uniformPowerRankSpanEstimate_of_countBrackets c β hc (by linarith) hcount
  let X (i : ℕ) := (nthPrime i : ℝ) / 2
  let q (i : ℕ) := nthPrime (i + fermatPowerRank c β (nthPrime i))
  have hpInf : Tendsto (fun i => (nthPrime i : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp ((Nat.nth_strictMono Nat.infinite_setOfPred_prime).tendsto_atTop)
  have hXInf : Tendsto X atTop atTop := hpInf.atTop_div_const (by norm_num)
  have hLInf : Tendsto (fun i => Real.log (X i)) atTop atTop := Real.tendsto_log_atTop.comp hXInf
  have hrankInf : Tendsto (fun i => c * (nthPrime i : ℝ) ^ β) atTop atTop :=
    ((tendsto_rpow_atTop (by linarith : 0 < β)).const_mul_atTop hc).comp hpInf
  have hprime : ∀ᶠ i in atTop, (nthPrime i).Prime ∧ (q i).Prime ∧ 2 < nthPrime i ∧ nthPrime i < q i := by
    filter_upwards [hpInf.eventually_gt_atTop (2 : ℝ), hrankInf.eventually_ge_atTop (1 : ℝ)] with i hp hk
    have hk' : 1 ≤ fermatPowerRank c β (nthPrime i) := Nat.le_floor (by simpa using hk)
    exact ⟨Nat.prime_nth_prime _, Nat.prime_nth_prime _, by exact_mod_cast hp,
      Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega : i < i + fermatPowerRank c β (nthPrime i))⟩
  have hpoint : ∀ᶠ i : ℕ in atTop,
      |((q i : ℝ) - nthPrime i) / ((nthPrime i : ℝ) ^ β * Real.log (nthPrime i)) - c| ≤
        A / Real.log (X i) ^ 3 := by
    filter_upwards [hXInf.eventually h, hpInf.eventually_gt_atTop (2 : ℝ)] with i hi hp
    have hmem : i ∈ primeStartIndices (X i) := (mem_primeStartIndices_iff (by dsimp [X]; positivity) i).2
      ⟨by dsimp [X]; linarith, by dsimp [X]; linarith⟩
    let u := (nthPrime i : ℝ) ^ β * Real.log (nthPrime i)
    have hu : 0 < u := mul_pos (Real.rpow_pos_of_pos (by linarith) β) (Real.log_pos (by linarith))
    change |((q i : ℝ) - nthPrime i) / u - c| ≤ _
    rw [show ((q i : ℝ) - nthPrime i) / u - c = ((q i : ℝ) - nthPrime i - c * u) / u by
      field_simp,
      abs_div, abs_of_pos hu]
    calc
      _ ≤ (A * u / Real.log (X i) ^ 3) / u := div_le_div_of_nonneg_right (hi i hmem) hu.le
      _ = _ := by field_simp
  have hδ : Tendsto (fun i => A / Real.log (X i) ^ 3) atTop (𝓝 0) := by
    have hinv := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3)).comp hLInf
    have hinv' : Tendsto (fun i => (Real.log (X i) ^ (3 : ℕ))⁻¹) atTop (𝓝 0) := by
      refine hinv.congr' ?_
      filter_upwards [hLInf.eventually_ge_atTop (0 : ℝ)] with i hi
      change Real.log (X i) ^ (-3 : ℝ) = (Real.log (X i) ^ (3 : ℕ))⁻¹
      exact rpow_neg_three_eq_inv hi
    simpa [div_eq_mul_inv] using hinv'.const_mul A
  apply tendsto_fermatStepCount_power_rank_of_span nthPrime q c β hβ hβ' hpInf hprime
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun i => c - A / Real.log (X i) ^ 3) (h := fun i => c + A / Real.log (X i) ^ 3)
  · simpa using tendsto_const_nhds.sub hδ
  · simpa using tendsto_const_nhds.add hδ
  · filter_upwards [hpoint] with i hi
    have := (abs_le.mp hi).1
    linarith
  · filter_upwards [hpoint] with i hi
    have := (abs_le.mp hi).2
    linarith

end FermatRank
