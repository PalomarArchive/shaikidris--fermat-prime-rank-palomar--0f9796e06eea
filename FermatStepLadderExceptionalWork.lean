module
public import FermatStepLadderSources
public import FermatLongSpanWork
public import FermatDyadicPrimeCount
@[expose] public section

/-!
# Exceptional work at the step-ladder ranks

The only long-span source estimate concerns prime-deficient integer starts.
The finite overlap and dyadic summation turn it into a work estimate.
-/

namespace FermatRank

open Filter Asymptotics Finset

/-- A weak form of the long-window prime deficit count. The length decay
power one suffices for the first moment. The source estimate is on counts
in prime-deficient windows, independently of the Fermat work. -/
def LongPrimeDeficitCount : Prop :=
  ∀ δ ε : ℝ, 0 < δ → 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
    ∀ Y : ℕ, X ^ (1 / 2 + δ) ≤ (Y : ℝ) → (Y : ℝ) ≤ X ^ (3 / 5 : ℝ) →
      ((fermatDeficitStarts X Y).card : ℝ) ≤ C * X ^ (9845 / 14012 + ε) * Real.sqrt X / Y

/-- The single pointwise prime-count estimate needed for the span cap. -/
def StepLadderPrimeSupply : Prop :=
  ∀ᶠ p : ℝ in atTop, p ^ (7 / 12 : ℝ) / (2 * Real.log p) ≤
    ((Nat.primeCounting ⌊p + p ^ (7 / 12 : ℝ)⌋₊ - Nat.primeCounting ⌊p⌋₊ : ℕ) : ℝ)

/-- Every positive power eventually dominates a fixed multiple of the logarithm. -/
theorem eventually_log_le_mul_rpow {t c : ℝ} (ht : 0 < t) (hc : 0 < c) :
    ∀ᶠ x : ℝ in atTop, Real.log x ≤ c * x ^ t := by
  have h := (isLittleO_iff.mp (isLittleO_log_rpow_atTop ht)) hc
  filter_upwards [h, eventually_ge_atTop (2 : ℝ)] with x hx hx2
  simpa only [Real.norm_of_nonneg (Real.log_nonneg (by linarith : 1 ≤ x)),
    Real.norm_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ x) t)] using hx

/-- Fixed square-root rank bounds give spans at most `X^(3/5)` from the
pointwise prime-count supply. Use the strictly smaller length exponent
`7/12` before converting from the prime start to the dyadic scale. -/
theorem eventually_squareRootRank_span_cap (hsupply : StepLadderPrimeSupply)
    (C : ℝ) (hC : 0 < C) : ∀ᶠ X : ℝ in atTop, ∀ i ∈ primeStartIndices X, ∀ k : ℕ,
      (k : ℝ) ≤ C * Real.sqrt X → primeSpan i k ≤ X ^ (3 / 5 : ℝ) := by
  let b : ℝ := 7 / 12
  have hb' : b < 1 := by dsimp [b]; norm_num
  have hlog := eventually_log_le_mul_rpow (t := b - 1 / 2)
    (c := (2 * C)⁻¹) (by dsimp [b]; norm_num) (by positivity)
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hsupply.and hlog)
  have hf : ∀ᶠ X : ℝ in atTop, (2 : ℝ) ≤ X ^ (3 / 5 - b) :=
    (tendsto_rpow_atTop (show 0 < 3 / 5 - b by dsimp [b]; norm_num)).eventually (eventually_ge_atTop 2)
  filter_upwards [eventually_ge_atTop (max M (3 : ℝ)), hf] with X hX hf i hi k hk
  have hX3 : 3 ≤ X := (le_max_right _ _).trans hX
  have hx : 0 < X := by linarith
  obtain ⟨hp, hpEnd⟩ := (mem_primeStartIndices_iff hx.le i).1 hi
  let p : ℝ := nthPrime i
  have hp0 : 0 < p := hx.trans hp
  have hl : 0 < Real.log p := Real.log_pos (by change 1 < (nthPrime i : ℝ); linarith)
  obtain ⟨hcount, hlogp⟩ := hM p ((le_max_left _ _).trans (hX.trans hp.le))
  have hk' : (k : ℝ) ≤ C * Real.sqrt p := hk.trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hp.le) hC.le)
  have hk'' : (k : ℝ) ≤ p ^ b / (2 * Real.log p) := by
    apply (le_div_iff₀ (by positivity : 0 < 2 * Real.log p)).2
    calc
      _ ≤ (C * Real.sqrt p) * (2 * Real.log p) := mul_le_mul_of_nonneg_right hk' (by positivity)
      _ ≤ (C * Real.sqrt p) * (2 * ((2 * C)⁻¹ * p ^ (b - 1 / 2))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlogp (by norm_num)) (by positivity)
      _ = p ^ b := by
        rw [Real.sqrt_eq_rpow]
        calc
          _ = p ^ (1 / 2 : ℝ) * p ^ (b - 1 / 2) := by field_simp
          _ = _ := by rw [← Real.rpow_add hp0]; congr 1; ring
  have hcount' : k ≤ primeSuccessorCount (nthPrime i) (p ^ b) := by
    have h' : k ≤ Nat.primeCounting ⌊p + p ^ b⌋₊ - Nat.primeCounting ⌊p⌋₊ := by
      exact_mod_cast hk''.trans hcount
    simpa only [primeSuccessorCount, p, Nat.floor_natCast] using h'
  calc
    _ ≤ p ^ b := (primeSpan_le_iff_le_primeSuccessorCount i k (by positivity)).2 hcount'
    _ ≤ (2 * X) ^ b := Real.rpow_le_rpow hp0.le hpEnd (by dsimp [b]; norm_num)
    _ ≤ 2 * X ^ b := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hx.le]
      exact mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le (by norm_num) hb'.le).trans_eq
        (Real.rpow_one 2)) (by positivity)
    _ ≤ X ^ (3 / 5 : ℝ) := calc
      _ ≤ X ^ (3 / 5 - b) * X ^ b := mul_le_mul_of_nonneg_right hf (by positivity)
      _ = _ := by rw [← Real.rpow_add hx]; congr 1; ring

/-- Every positive power eventually bounds the number of dyadic bins. -/
theorem eventually_dyadic_bin_count_le {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ X : ℝ in atTop, ((Nat.log 2 ⌊X⌋₊ + 1 : ℕ) : ℝ) ≤ X ^ δ := by
  let d := 1 + 1 / Real.log 2
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hd : 0 < d := by dsimp [d]; positivity
  filter_upwards [eventually_ge_atTop (2 : ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ)),
    eventually_log_le_mul_rpow hδ (show 0 < d⁻¹ by positivity)] with X hX hlog hpow
  let j := Nat.log 2 ⌊X⌋₊
  have hx : 0 < X := by linarith
  have hfloor' : 1 ≤ ⌊X⌋₊ := Nat.le_floor (by norm_num; linarith)
  have hfloor : ⌊X⌋₊ ≠ 0 := by omega
  have hpow' : (2 : ℝ) ^ j ≤ X :=
    (show (2 : ℝ) ^ j ≤ (⌊X⌋₊ : ℝ) by exact_mod_cast Nat.pow_log_le_self 2 hfloor).trans
      (Nat.floor_le hx.le)
  have hlog' := Real.log_le_log (by positivity : 0 < (2 : ℝ) ^ j) hpow'
  rw [Real.log_pow] at hlog'
  have hj : (j : ℝ) ≤ Real.log X / Real.log 2 := (le_div_iff₀ hlog2).2 (by linarith)
  change ((j + 1 : ℕ) : ℝ) ≤ _
  rw [Nat.cast_add, Nat.cast_one]
  calc
    _ ≤ Real.log X / Real.log 2 + 1 := add_le_add hj le_rfl
    _ ≤ Real.log X / Real.log 2 + Real.log X := add_le_add le_rfl hlog
    _ = d * Real.log X := by dsimp [d]; ring
    _ ≤ d * (d⁻¹ * X ^ δ) := mul_le_mul_of_nonneg_left hpow hd.le
    _ = _ := by rw [← mul_assoc, mul_inv_cancel₀ hd.ne', one_mul]

/-- The same exceptional set that controls the typical spans contributes
only `O(X^(-4167/14012+ε))` to the mean work. Its fraction satisfies the
same bound. The long-window deficit count is used only above `X^(1/2+δ)`. -/
theorem eventually_stepLadder_exceptional_work
    (hcount : SquareRootPrimeCountExceptions) (hdef : LongPrimeDeficitCount)
    (hsupply : StepLadderPrimeSupply)
    (c η ε : ℝ) (hc : 0 < c) (hη : 0 < η) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
      ∃ bad : Finset ℕ, bad ⊆ primeStartIndices X ∧
        (bad.card : ℝ) ≤ C * X ^ (-4167 / 14012 + ε) * (primeStartIndices X).card ∧
        (∑ i ∈ bad, (fermatStepsAtRank i (fermatLogRank c 1 (nthPrime i)) : ℝ)) ≤
          C * X ^ (-4167 / 14012 + ε) * (primeStartIndices X).card ∧
        ∀ i ∈ primeStartIndices X \ bad,
          |primeSpan i (fermatLogRank c 1 (nthPrime i)) - c * Real.sqrt (nthPrime i : ℝ)| ≤
            η * Real.sqrt (nthPrime i : ℝ) := by
  let δ := ε / 4
  let θ : ℝ := 9845 / 14012
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨A, hA, htypical⟩ := eventually_stepLadder_typical_spans hcount c η δ hc hη hδ
  obtain ⟨B, hB, hlong⟩ := hdef δ δ hδ hδ
  let D := 2 * A + 12 * c * B
  have hD : 0 < D := by dsimp [D]; positivity
  have hlogOne := Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ))
  have hlogSmall := eventually_log_le_mul_rpow (c := (256 * c)⁻¹) hδ (by positivity)
  have hlogNorm := eventually_log_le_mul_rpow (c := 1) hδ (by norm_num)
  refine ⟨4 * D, by positivity, ?_⟩
  filter_upwards [htypical, hlong, eventually_squareRootRank_span_cap hsupply (2 * c) (by positivity),
    eventually_primeStartIndices_card_lower, eventually_one_le_fermatLogRank c 1 hc,
    eventually_dyadic_bin_count_le hδ, eventually_ge_atTop (4 : ℝ), hlogOne, hlogSmall, hlogNorm] with
    X htypX hlongX hspanX hmassX hminRank hbinX hX hlOne hlSmall hlNorm
  obtain ⟨bad, hbad, hbadSize, hgood⟩ := htypX
  let rank (i : ℕ) := fermatLogRank c 1 (nthPrime i)
  let K : ℕ := ⌊2 * c * Real.sqrt X⌋₊
  let W := X ^ (1 / 2 + δ)
  let H : ℕ := ⌈W⌉₊
  have hx : 0 < X := by linarith
  have hL : 0 < Real.log X := by linarith
  have hW : 0 < W := Real.rpow_pos_of_pos hx _
  have hWH : W ≤ (H : ℝ) := Nat.le_ceil _
  have hKH : (K : ℝ) ≤ 2 * c * Real.sqrt X := Nat.floor_le (by positivity)
  have hWsqrt : Real.sqrt X ≤ W := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hH2 : 2 ≤ H := by
    have hs := Real.sqrt_le_sqrt hX
    have h2 : (2 : ℝ) ≤ Real.sqrt X := by norm_num at hs; exact hs
    exact_mod_cast (h2.trans (hWsqrt.trans hWH))
  have hCap : ∀ i ∈ primeStartIndices X, 1 ≤ rank i ∧ rank i ≤ K := by
    intro i hi
    obtain ⟨hp, hpEnd⟩ := (mem_primeStartIndices_iff hx.le i).1 hi
    have hlp : 1 ≤ Real.log (nthPrime i : ℝ) := hlOne.trans (Real.log_le_log hx hp.le)
    refine ⟨hminRank (nthPrime i) hp.le, Nat.le_floor ?_⟩
    have hfloor : (rank i : ℝ) ≤ c * Real.sqrt (nthPrime i : ℝ) / Real.log (nthPrime i : ℝ) := by
      dsimp [rank, fermatLogRank]
      rw [Real.rpow_neg (show 0 ≤ Real.log (nthPrime i : ℝ) by linarith), Real.rpow_one, ← div_eq_mul_inv]
      exact Nat.floor_le (by positivity)
    have hhalf : Real.sqrt (nthPrime i : ℝ) ≤ 2 * Real.sqrt X := by
      apply (Real.sqrt_le_sqrt hpEnd).trans
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      exact mul_le_mul_of_nonneg_right
        (by nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg (2 : ℝ)])
        (Real.sqrt_nonneg X)
    have hlogp : c * Real.sqrt (nthPrime i : ℝ) / Real.log (nthPrime i : ℝ) ≤
        c * Real.sqrt (nthPrime i : ℝ) := by
      simpa using div_le_div_of_nonneg_left
        (show 0 ≤ c * Real.sqrt (nthPrime i : ℝ) by positivity) zero_lt_one hlp
    exact hfloor.trans (hlogp.trans ((mul_le_mul_of_nonneg_left hhalf hc.le).trans_eq (by ring)))
  have hBudget : (K : ℝ) ≤ (H : ℝ) / (128 * Real.log X) := by
    apply (le_div_iff₀ (by positivity : 0 < 128 * Real.log X)).2
    calc
      _ ≤ (2 * c * Real.sqrt X) * (128 * Real.log X) := mul_le_mul_of_nonneg_right hKH (by positivity)
      _ ≤ (2 * c * Real.sqrt X) * (128 * ((256 * c)⁻¹ * X ^ δ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlSmall (by norm_num)) (by positivity)
      _ = W := by
        dsimp only [W]
        rw [Real.sqrt_eq_rpow, Real.rpow_add hx]
        field_simp
        ring
      _ ≤ _ := hWH
  have hShort : 1 + (H : ℝ) ^ 2 / (16 * X) ≤ 2 * X ^ (2 * δ) := by
    have hW1 : 1 ≤ W := Real.one_le_rpow (by linarith) (by linarith)
    have hHle : (H : ℝ) ≤ 2 * W := (Nat.ceil_lt_add_one hW.le).le.trans (by linarith)
    have hpow := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) H) hHle 2
    have hAlgebra : (2 * W) ^ 2 / (16 * X) = X ^ (2 * δ) / 4 := by
      dsimp only [W]
      rw [mul_pow, ← Real.rpow_two (X ^ (1 / 2 + δ)), ← Real.rpow_mul hx.le,
        show (1 / 2 + δ) * 2 = 1 + 2 * δ by ring, Real.rpow_add hx, Real.rpow_one]
      field_simp
      norm_num
    have hRatio := div_le_div_of_nonneg_right hpow (show 0 ≤ 16 * X by positivity)
    rw [hAlgebra] at hRatio
    linarith only [hRatio, Real.one_le_rpow (by linarith : 1 ≤ X) (show 0 ≤ 2 * δ by positivity)]
  let U := B * X ^ (θ + δ)
  have hu : 0 ≤ U := by dsimp [U]; positivity
  have hraw := sum_exceptional_fermatSteps_le_of_deficitCounts (by linarith : 2 < X)
    (show 0 ≤ 2 * c by positivity) hu K H hH2 (hWsqrt.trans hWH) hKH hBudget rank bad hbad hCap
    (fun i hi => hspanX i hi (rank i) ((show (rank i : ℝ) ≤ K by exact_mod_cast (hCap i hi).2).trans hKH))
    (fun Y hHY hY => hlongX Y (hWH.trans (Nat.cast_le.mpr hHY)) hY)
  have hSize : (bad.card : ℝ) ≤ D * X ^ (θ + 3 * δ) := calc
    _ ≤ A * X ^ (θ + δ) := hbadSize
    _ ≤ A * X ^ (θ + 3 * δ) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)) hA.le
    _ ≤ _ := mul_le_mul_of_nonneg_right (by dsimp [D]; nlinarith only [hA.le, mul_nonneg hc.le hB.le]) (by positivity)
  have hWork : ∑ i ∈ bad, (fermatStepsAtRank i (rank i) : ℝ) ≤ D * X ^ (θ + 3 * δ) := by
    refine hraw.trans ?_
    have hShortBound : (bad.card : ℝ) * (1 + (H : ℝ) ^ 2 / (16 * X)) ≤ 2 * A * X ^ (θ + 3 * δ) := calc
      _ ≤ (A * X ^ (θ + δ)) * (2 * X ^ (2 * δ)) :=
        mul_le_mul hbadSize hShort (by positivity) (by positivity)
      _ = _ := by
        rw [show θ + 3 * δ = (θ + δ) + 2 * δ by ring, Real.rpow_add hx (θ + δ) (2 * δ)]
        ring
    have hLongBound : ((Nat.log 2 ⌊X⌋₊ + 1 : ℕ) : ℝ) * (6 * (2 * c) * U) ≤
        (12 * c * B) * X ^ (θ + 3 * δ) := calc
      _ ≤ X ^ δ * (6 * (2 * c) * U) := mul_le_mul_of_nonneg_right hbinX (by positivity)
      _ = (12 * c * B) * X ^ (θ + 2 * δ) := by
        dsimp only [U]
        rw [show θ + 2 * δ = δ + (θ + δ) by ring, Real.rpow_add hx δ (θ + δ)]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
        (by positivity)
    exact (add_le_add hShortBound hLongBound).trans_eq (by dsimp [D]; ring)
  have hNorm : D * X ^ (θ + 3 * δ) ≤ 4 * D * X ^ (-4167 / 14012 + ε) * (primeStartIndices X).card := by
    have hexp : (-4167 / 14012 : ℝ) + ε = (θ + 3 * δ) + δ - 1 := by dsimp [θ, δ]; ring
    have hh : Real.log X ≤ X ^ δ := by simpa using hlNorm
    have hE : X ^ (-4167 / 14012 + ε) = X ^ (θ + 3 * δ) * X ^ δ / X := by
      rw [hexp, Real.rpow_sub hx, Real.rpow_one, Real.rpow_add hx (θ + 3 * δ) δ]
    calc
      _ = (4 * D * X ^ (-4167 / 14012 + ε)) * (X / (4 * X ^ δ)) := by
        rw [hE]
        field_simp
      _ ≤ (4 * D * X ^ (-4167 / 14012 + ε)) * (X / (4 * Real.log X)) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hx.le (by positivity)
          (mul_le_mul_of_nonneg_left hh (by norm_num))) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left hmassX (by positivity)
  exact ⟨bad, hbad, hSize.trans hNorm, hWork.trans hNorm, hgood⟩

end FermatRank
