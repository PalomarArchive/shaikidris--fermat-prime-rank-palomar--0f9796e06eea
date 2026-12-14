module
public import FermatMovingWindowAsymptotic
public import FermatDyadicPrimeCount
@[expose] public section

/-! # Vanishing fractions of bad real, integer, and prime window origins -/

namespace FermatRank

open Filter Finset MeasureTheory
open scoped Classical Topology


/-- Prime origins inject into the integer origins of the same bad windows. -/
theorem card_fermatMovingBadPrimeOrigins_le_integer {X H S : ℝ} (hX : 0 ≤ X) :
    (fermatMovingBadPrimeOrigins X H S).card ≤ (fermatMovingBadIntegerWindows X H S).card := by
  apply card_le_card_of_injOn nthPrime
  · intro i hi
    obtain ⟨his, hbad⟩ := mem_filter.mp hi
    obtain ⟨hleft, hright⟩ := (mem_primeStartIndices_iff hX i).1 his
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.ceil_le.mpr hleft.le,Nat.le_floor hright⟩, hbad⟩
  · exact (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective.injOn

private theorem half_le_movingIntegerOrigins {X : ℝ} (hX : 2 ≤ X) :
    X/2 ≤ ((Icc ⌈X⌉₊ ⌊2*X⌋₊).card : ℝ) := by
  have hfl := Nat.lt_floor_add_one (2*X)
  have hce := Nat.ceil_lt_add_one (show 0 ≤ X by linarith)
  have hsub : ⌈X⌉₊ ≤ ⌊2*X⌋₊+1 := Nat.ceil_le.mpr (by push_cast; linarith)
  rw [Nat.card_Icc, Nat.cast_sub hsub, Nat.cast_add, Nat.cast_one]
  linarith

private theorem moving_fraction_le_common {X L n d B : ℝ} (hX : 0 < X) (hL : 0 < L)
    (hn : n ≤ B) (hB : 0 ≤ B) (hd : X/(4*L) ≤ d) :
    n/d ≤ (4*L)*(B/X) := by
  have hh := div_pos hX (show 0 < 4*L by positivity)
  calc
    _ ≤ B/d := div_le_div_of_nonneg_right hn (hh.trans_le hd).le
    _ ≤ B/(X/(4*L)) := div_le_div_of_nonneg_left hB hh hd
    _ = _ := by field_simp

/-- For every `0 ≤ γ < 3/2 − 9845/14012`, the bad-origin fraction tends
to zero for real origins, integer origins, and actual prime origins in the
specified block. All three conclusions use the same short-count input. -/
theorem tendsto_fermatMovingBadWindowFractions {ν γ : ℝ}
    (hν : 0 < ν) (hν' : ν < 1/3) (hγ : 0 ≤ γ)
    (hγ' : γ < 3/2-9845/14012) (hsource : FermatRestartShortCount ν) :
    Tendsto (fun X : ℝ => (volume (fermatMovingBadWindows X (X^γ) (fermatPredictionCap ν X))).toReal / X)
      atTop (𝓝 0) ∧
    Tendsto (fun X : ℝ => ((fermatMovingBadIntegerWindows X (X^γ) (fermatPredictionCap ν X)).card : ℝ) /
      (Icc ⌈X⌉₊ ⌊2*X⌋₊).card) atTop (𝓝 0) ∧
    Tendsto (fun X : ℝ => ((fermatMovingBadPrimeOrigins X (X^γ) (fermatPredictionCap ν X)).card : ℝ) /
      (primeStartIndices X).card) atTop (𝓝 0) := by
  let θ : ℝ := 9845/14012
  let ε := min ((3/2-θ-γ)/3) ((1-θ)/3)
  let u := θ-3/2+γ+2*ε
  let v := θ-1+2*ε
  have hmargin : 0 < 3/2-θ-γ := by dsimp [θ]; linarith
  have hmargin' : 0 < 1-θ := by dsimp [θ]; norm_num
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  have hεu : ε ≤ (3/2-θ-γ)/3 := min_le_left _ _
  have hεv : ε ≤ (1-θ)/3 := min_le_right _ _
  have hu : u < 0 := by dsimp only [u]; linarith only [hmargin,hεu]
  have hv : v < 0 := calc
    _ ≤ θ-1+2*((1-θ)/3) := add_le_add le_rfl (mul_le_mul_of_nonneg_left hεv (by norm_num))
    _ = -(1-θ)/3 := by ring
    _ < 0 := div_neg_of_neg_of_pos (neg_neg_of_pos hmargin') (by norm_num)
  obtain ⟨C, hC, hbound⟩ := eventually_fermatMovingBadWindows_measure_add_ncard_le hν hν' hε hsource
  have huLim : Tendsto (fun X : ℝ => X^u) atTop (𝓝 0) := by
    simpa only [neg_neg] using tendsto_rpow_neg_atTop (neg_pos.mpr hu)
  have hvLim : Tendsto (fun X : ℝ => X^v) atTop (𝓝 0) := by
    simpa only [neg_neg] using tendsto_rpow_neg_atTop (neg_pos.mpr hv)
  have hdom : Tendsto (fun X : ℝ => (4*C)*(X^u+X^v)) atTop (𝓝 0) := by
    simpa only [add_zero, mul_zero] using (huLim.add hvLim).const_mul (4*C)
  have hcommon : ∀ᶠ X : ℝ in atTop,
      let H := X^γ
      let S := fermatPredictionCap ν X
      (volume (fermatMovingBadWindows X H S)).toReal / X ≤ (4*C)*(X^u+X^v) ∧
      ((fermatMovingBadIntegerWindows X H S).card : ℝ)/(Icc ⌈X⌉₊ ⌊2*X⌋₊).card ≤ (4*C)*(X^u+X^v) ∧
      ((fermatMovingBadPrimeOrigins X H S).card : ℝ)/(primeStartIndices X).card ≤ (4*C)*(X^u+X^v) := by
    filter_upwards [hbound, eventually_ge_atTop (2 : ℝ),
      Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ)),
      eventually_primeStartIndices_card_lower, eventually_log_le_mul_rpow hε (show (0 : ℝ) < 1 by norm_num)]
      with X hX hX2 hL hcard hlog
    dsimp only
    let H := X^γ
    let S := fermatPredictionCap ν X
    let A := (volume (fermatMovingBadWindows X H S)).toReal +
        ((fermatMovingBadIntegerWindows X H S).card : ℝ)
    let L := Real.log X
    have hx : 0 < X := by linarith
    have hl0 : 0 < L := by dsimp [L]; linarith
    have hH : 0 ≤ H := zero_le_one.trans (Real.one_le_rpow (by linarith) hγ)
    have hXH : H ≤ X := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
        (show 1 ≤ X by linarith) (show γ ≤ 1 by linarith only [hγ'])
    have hB := hX H hH hXH
    rw [ncard_int_fermatMovingBadWindows hx.le] at hB
    change A ≤ C * X^(θ-1/2+ε) * (H+Real.sqrt X) at hB
    have hA0 : 0 ≤ A := by dsimp [A]; positivity
    have hupper : (4*L)*(A/X) ≤ (4*C)*(X^u+X^v) := calc
      _ ≤ (4*L) * (C * X^(θ-1/2+ε) * (H+Real.sqrt X)/X) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hB hx.le) (by positivity)
      _ ≤ (4*X^ε) * (C * X^(θ-1/2+ε) * (H+Real.sqrt X)/X) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by simpa only [one_mul] using hlog)
          (by norm_num : (0 : ℝ) ≤ 4)) (by positivity)
      _ = _ := by
        have huEq : X^u = X^ε * X^(θ-1/2+ε) * H / X := calc
          _ = X^(ε+(θ-1/2+ε)+γ-1) := by unfold u; congr 1; ring
          _ = _ := by rw [Real.rpow_sub hx, Real.rpow_one, Real.rpow_add hx, Real.rpow_add hx]
        have hvEq : X^v = X^ε * X^(θ-1/2+ε) * Real.sqrt X / X := calc
          _ = X^(ε+(θ-1/2+ε)+1/2-1) := by unfold v; congr 1; ring
          _ = _ := by
            have hp : ε+(θ-1/2+ε)+1/2-1 = (ε+(θ-1/2+ε)+(1/2 : ℝ))-1 := by ring
            rw [hp, Real.rpow_sub hx, Real.rpow_one, Real.rpow_add hx, Real.rpow_add hx, Real.sqrt_eq_rpow]
        rw [huEq,hvEq]
        ring
    have hden : X/(4*L) ≤ X/2 := div_le_div_of_nonneg_left hx.le (by norm_num)
      (by dsimp [L]; linarith)
    refine ⟨?_, ?_, ?_⟩
    · exact (moving_fraction_le_common hx hl0 (le_add_of_nonneg_right (Nat.cast_nonneg _))
        hA0 (hden.trans (by linarith))).trans hupper
    · exact (moving_fraction_le_common hx hl0 (le_add_of_nonneg_left ENNReal.toReal_nonneg)
        hA0 (hden.trans (half_le_movingIntegerOrigins hX2))).trans hupper
    · exact (moving_fraction_le_common hx hl0 ((Nat.cast_le.mpr (card_fermatMovingBadPrimeOrigins_le_integer hx.le)).trans
        (le_add_of_nonneg_left ENNReal.toReal_nonneg)) hA0 hcard).trans hupper
  have hgX : ∀ᶠ X : ℝ in atTop, 0 ≤ X := eventually_ge_atTop _
  exact ⟨squeeze_zero' (hgX.mono (fun X hx => by positivity)) (hcommon.mono (fun _ h => h.1)) hdom,
    squeeze_zero' (Eventually.of_forall fun _ => by positivity) (hcommon.mono (fun _ h => h.2.1)) hdom,
    squeeze_zero' (Eventually.of_forall fun _ => by positivity) (hcommon.mono (fun _ h => h.2.2)) hdom⟩

end FermatRank
