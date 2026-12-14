module
public import FermatRestartSpanBrackets
@[expose] public section

/-! # A uniform error bound for the unrounded midpoint prediction -/

namespace FermatRank

/-- The midpoint error splits into the quadratic approximation, the
span error, and the change from `2 log p` to `log (p q)`. -/
private theorem abs_midpoint_prediction_le {p q c : ℝ} (hp : 1 ≤ p) (hpq : p ≤ q)
    (hc : 0 ≤ c) :
    let d := q - p
    let m := c * Real.sqrt p * Real.log p
    |(p + q) / 2 - (Real.sqrt (p * q) + c ^ 2 * Real.log (p * q) ^ 2 / 32)| ≤
      d ^ 3 / (16 * p ^ 2) + |d - m| * (d + m) / (8 * p) +
        c ^ 2 * (d / p) * (4 * Real.log p + d / p) / 32 := by
  dsimp only
  let d := q - p
  let m := c * Real.sqrt p * Real.log p
  let A := (p + q) / 2 - Real.sqrt (p * q)
  let B := 2 * (Real.sqrt p + Real.sqrt q) ^ 2
  let L := Real.log p
  let t := Real.log q - L
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := hp0.trans_le hpq
  have hd : 0 ≤ d := sub_nonneg.mpr hpq
  have hm : 0 ≤ m := by dsimp [m]; exact mul_nonneg (by positivity) (Real.log_nonneg hp)
  have hL : 0 ≤ L := Real.log_nonneg hp
  have ht0 : 0 ≤ t := sub_nonneg.mpr (Real.log_le_log hp0 hpq)
  have ht : t ≤ d / p := by
    have h := Real.log_le_sub_one_of_pos (div_pos hq0 hp0)
    rw [Real.log_div hq0.ne' hp0.ne'] at h
    dsimp only [d, t, L]
    rw [sub_div, div_self hp0.ne']
    exact h
  have hlog : Real.log (p * q) = 2 * L + t := by
    rw [Real.log_mul hp0.ne' hq0.ne']
    dsimp [L,t]
    ring
  have hB0 : 8 * p ≤ B := by
    have hsq := pow_le_pow_left₀ (show 0 ≤ 2 * Real.sqrt p by positivity)
      (show 2 * Real.sqrt p ≤ Real.sqrt p + Real.sqrt q by linarith [Real.sqrt_le_sqrt hpq]) 2
    dsimp [B]
    nlinarith only [hsq, Real.sq_sqrt hp0.le]
  have hB1 : B ≤ 8 * p + 4 * d := by
    dsimp [B,d]
    nlinarith only [Real.sq_sqrt hp0.le, Real.sq_sqrt hq0.le,
      sq_nonneg (Real.sqrt p - Real.sqrt q)]
  have hAeq : A = (Real.sqrt q - Real.sqrt p) ^ 2 / 2 := by
    dsimp [A]
    rw [Real.sqrt_mul hp0.le]
    nlinarith only [Real.sq_sqrt hp0.le, Real.sq_sqrt hq0.le]
  have hAb : A * B = d ^ 2 := by
    have hfactor : (Real.sqrt q - Real.sqrt p) * (Real.sqrt p + Real.sqrt q) = d := by
      dsimp [d]
      nlinarith only [Real.sq_sqrt hp0.le, Real.sq_sqrt hq0.le]
    rw [hAeq, ← hfactor, mul_pow]
    dsimp [B]
    ring
  have hA0 : 0 ≤ A := by rw [hAeq]; positivity
  have hAupper : A ≤ d ^ 2 / (8 * p) := by
    apply (le_div_iff₀ (by positivity : 0 < 8 * p)).2
    exact (mul_le_mul_of_nonneg_left hB0 hA0).trans_eq hAb
  have hAerr : |A - d ^ 2 / (8*p)| ≤ d ^ 3 / (16*p^2) := by
    rw [abs_of_nonpos (sub_nonpos.mpr hAupper)]
    have hfrac : -(A - d ^ 2 / (8*p)) = A * (B - 8*p) / (8*p) := by
      field_simp
      linarith only [hAb]
    rw [hfrac]
    calc
      _ ≤ A * (4*d) / (8*p) := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (by linarith only [hB1]) hA0) (by positivity)
      _ ≤ (d ^ 2 / (8*p)) * (4*d) / (8*p) := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hAupper (by positivity)) (by positivity)
      _ = _ := by field_simp; ring
  have hmSq : m ^ 2 / (8*p) = c ^ 2 * (2 * L) ^ 2 / 32 := by
    dsimp [m,L]
    rw [mul_pow, mul_pow, Real.sq_sqrt hp0.le]
    field_simp
    ring
  have hdM : |d ^ 2 / (8*p) - m ^ 2 / (8*p)| = |d - m| * (d + m) / (8*p) := by
    rw [← sub_div, show d ^ 2 - m ^ 2 = (d - m) * (d + m) by ring, abs_div, abs_mul,
      abs_of_nonneg (add_nonneg hd hm), abs_of_pos (by positivity : 0 < 8*p)]
  have hrest : |m ^ 2 / (8*p) - c ^ 2 * Real.log (p*q) ^ 2 / 32| ≤
      c ^ 2 * (d/p) * (4*L + d/p) / 32 := by
    rw [hmSq, hlog, show c ^ 2 * (2 * L) ^ 2 / 32 - c ^ 2 * (2 * L + t) ^ 2 / 32 =
      -(c ^ 2 * t * (4 * L + t) / 32) by ring, abs_neg, abs_of_nonneg (by positivity)]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact mul_le_mul (mul_le_mul_of_nonneg_left ht (sq_nonneg c))
      (add_le_add le_rfl ht) (by positivity) (by positivity)
  rw [show (p + q) / 2 - (Real.sqrt (p*q) + c^2 * Real.log (p*q)^2/32) =
    A - c^2 * Real.log (p*q)^2/32 by dsimp [A]; ring]
  have heq : A - c ^ 2 * Real.log (p * q) ^ 2 / 32 =
      ((A - d ^ 2 / (8*p)) + (d ^ 2 / (8*p) - m ^ 2 / (8*p))) +
        (m ^ 2 / (8*p) - c ^ 2 * Real.log (p*q) ^ 2 / 32) := by ring
  rw [heq]
  exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hAerr hdM.le)) hrest)

/-- The actual prediction error is controlled uniformly by the two small
quantities used in (5.4). The rank is the floor of the supplied real
coefficient, and both factors are the actual indexed primes. -/
theorem abs_fermatPrediction_error_le {X S : ℝ} (hX : 2 < X)
    (hL : 2 ≤ Real.log X) (hS : 1 ≤ S) {i : ℕ} (hi : i ∈ primeStartIndices X) {c : ℝ}
    (hc : fermatRestartAdmissible S i c)
    (hspan : |primeSpan i (fermatPredictionRank i c) -
      (fermatPredictionRank i c : ℝ) * Real.log (nthPrime i : ℝ)| ≤ 4 * Real.sqrt X / S ^ 3)
    (hsmall : S * Real.log X ≤ Real.sqrt X) :
    let p := nthPrime i
    let q := nthPrime (i + fermatPredictionRank i c)
    |((p + q : ℕ) : ℝ) / 2 - fermatPredictedCenter (p*q) c| ≤
      8 * Real.log X / S ^ 2 + 100 * S ^ 3 * Real.log X ^ 3 / Real.sqrt X := by
  dsimp only
  let k := fermatPredictionRank i c
  let p : ℝ := nthPrime i
  let q : ℝ := nthPrime (i+k)
  let P := Real.sqrt X
  let L := Real.log X
  let l := Real.log p
  let d := q - p
  let m := c * Real.sqrt p * l
  have hx : 0 < X := by linarith
  obtain ⟨hp, hpEnd⟩ := (mem_primeStartIndices_iff hx.le i).1 hi
  change X < p at hp
  change p ≤ 2*X at hpEnd
  have hp0 := hx.trans hp
  have hp1 : 1 ≤ p := by linarith
  have hpq : p ≤ q := by
    change (nthPrime i : ℝ) ≤ (nthPrime (i+k) : ℝ)
    exact Nat.cast_le.mpr ((Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (Nat.le_add_right i k))
  have hP : 0 < P := Real.sqrt_pos.2 hx
  have hPp : P ≤ Real.sqrt p := Real.sqrt_le_sqrt hp.le
  have hP2 : P ^ 2 = X := Real.sq_sqrt hx.le
  have hL0 : 0 < L := by dsimp [L]; linarith
  have hL1 : 1 ≤ L := by dsimp [L]; linarith
  have hS0 : 0 < S := by linarith
  have hl0 : 0 ≤ l := Real.log_nonneg hp1
  have hl : l ≤ 2 * L := by
    have ht := Real.log_le_log hp0 hpEnd
    rw [Real.log_mul (by norm_num) hx.ne'] at ht
    have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    change l ≤ Real.log 2 + L at ht
    linarith
  have hps : Real.sqrt p ≤ 2 * P := by
    apply (Real.sqrt_le_iff).2
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, hP2]
    linarith
  have hfloor : (k : ℝ) ≤ c * Real.sqrt p := Nat.floor_le (mul_nonneg hc.1.le (Real.sqrt_nonneg _))
  have hfloor' : c * Real.sqrt p - (k : ℝ) ≤ 1 := by
    have h := Nat.lt_floor_add_one (c * Real.sqrt p)
    change _ < (k : ℝ) + 1 at h
    linarith
  have hm0 : 0 ≤ m := mul_nonneg (mul_nonneg hc.1.le (Real.sqrt_nonneg _)) hl0
  have hm : m ≤ 4 * P * S * L := by
    calc
      _ ≤ (S * (2*P)) * (2*L) :=
        mul_le_mul (mul_le_mul hc.2.1 hps (Real.sqrt_nonneg _) hS0.le) hl hl0 (by positivity)
      _ = _ := by ring
  have hd0 : 0 ≤ d := sub_nonneg.mpr hpq
  have he : |d - m| ≤ 4 * P / S ^ 3 + 2 * L := by
    change |d - (k : ℝ) * l| ≤ 4 * P / S ^ 3 at hspan
    have heq : d - m = (d - (k : ℝ) * l) - (c * Real.sqrt p - k) * l := by
      dsimp [m]
      ring
    rw [heq]
    refine (abs_sub _ _).trans (add_le_add hspan ?_)
    rw [abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hfloor) hl0)]
    calc
      _ ≤ 1 * (2 * L) := mul_le_mul hfloor' hl hl0 zero_le_one
      _ = _ := one_mul _
  have heL : 4 * P / S ^ 3 ≤ 4 * P * S * L := by
    have hS3 : 1 ≤ S ^ 3 := one_le_pow₀ hS
    have hSL : 1 ≤ S * L := by simpa using mul_le_mul hS hL1 zero_le_one hS0.le
    calc
      _ ≤ (4 * P) / 1 := div_le_div_of_nonneg_left (by positivity) zero_lt_one hS3
      _ ≤ _ := by rw [div_one]; nlinarith only [mul_nonneg (show 0 ≤ 4*P by positivity) (sub_nonneg.mpr hSL)]
  have hd : d ≤ 8 * P * S * L := by
    change |d - (k : ℝ) * l| ≤ 4 * P / S ^ 3 at hspan
    have hk : (k : ℝ) * l ≤ m := mul_le_mul_of_nonneg_right hfloor hl0
    linarith only [(abs_le.mp hspan).2, heL, hk, hm]
  have hdm : d + m ≤ 12 * P * S * L := by linarith only [hd,hm]
  have hdRatio : d / p ≤ 8 * S * L / P := calc
    _ ≤ (8*P*S*L) / X := div_le_div_of_nonneg_left (by positivity) hx hp.le |>.trans'
      (div_le_div_of_nonneg_right hd hp0.le)
    _ = _ := by rw [← hP2]; field_simp
  have hD1 : d ^ 3 / (16*p^2) ≤ 32 * S ^ 3 * L ^ 3 / P := calc
    _ ≤ (8 * P * S * L) ^ 3 / (16 * X ^ 2) :=
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ hd0 hd 3) (by positivity)).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.le hp.le 2) (by norm_num)))
    _ = _ := by rw [← hP2]; field_simp; ring
  have hD2 : |d-m| * (d+m) / (8*p) ≤ 6 * L / S ^ 2 + 3 * S * L ^ 2 / P := calc
    _ ≤ (4*P/S^3 + 2*L) * (12*P*S*L) / (8*X) :=
      (div_le_div_of_nonneg_right (mul_le_mul he hdm (add_nonneg hd0 hm0) (by positivity))
        (by positivity)).trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul_of_nonneg_left hp.le (by norm_num)))
    _ = _ := by rw [← hP2]; field_simp; ring
  have hD3 : c^2 * (d/p) * (4*l+d/p) / 32 ≤ 4 * S^3 * L^3 / P := by
    have hratio8 : d/p ≤ 8 := hdRatio.trans (by
      apply (div_le_iff₀ hP).2
      nlinarith only [show S * L ≤ P from hsmall])
    have hlast : 4*l+d/p ≤ 16*L := by linarith only [hl, hratio8, hL1]
    calc
      _ ≤ S^2 * (8*S*L/P) * (16*L) / 32 := div_le_div_of_nonneg_right
        (mul_le_mul (mul_le_mul (pow_le_pow_left₀ hc.1.le hc.2.1 2) hdRatio (by positivity)
          (sq_nonneg S)) hlast (by positivity) (by positivity)) (by norm_num)
      _ = 4 * S^3 * L^2 / P := by ring
      _ ≤ _ := by
        apply div_le_div_of_nonneg_right _ hP.le
        nlinarith only [mul_nonneg (show 0 ≤ 4*S^3*L^2 by positivity) (sub_nonneg.mpr hL1)]
  have hD4 : 3 * S * L ^ 2 / P ≤ 3 * S^3 * L^3 / P := by
    apply div_le_div_of_nonneg_right _ hP.le
    have hfac : 1 ≤ S^2 * L := by simpa using mul_le_mul (one_le_pow₀ hS : 1 ≤ S^2) hL1 zero_le_one (sq_nonneg S)
    nlinarith only [mul_nonneg (show 0 ≤ 3*S*L^2 by positivity) (sub_nonneg.mpr hfac)]
  have hmodel := abs_midpoint_prediction_le hp1 hpq hc.1.le
  change |(p + q) / 2 - (Real.sqrt (p*q) + c^2 * Real.log (p*q)^2/32)| ≤
    d^3/(16*p^2) + |d-m| *(d+m)/(8*p) + c^2*(d/p)*(4*l+d/p)/32 at hmodel
  unfold fermatPredictedCenter
  push_cast
  change |(p + q) / 2 - (Real.sqrt (p*q) + c^2 * Real.log (p*q)^2/32)| ≤
    8*L/S^2 + 100*S^3*L^3/P
  refine hmodel.trans ?_
  calc
    _ ≤ 32 * S^3 * L^3/P + (6*L/S^2 + 3*S*L^2/P) + 4*S^3*L^3/P :=
      add_le_add (add_le_add hD1 hD2) hD3
    _ ≤ 32 * S^3 * L^3/P + (6*L/S^2 + 3*S^3*L^3/P) + 4*S^3*L^3/P :=
      add_le_add (add_le_add le_rfl (add_le_add le_rfl hD4)) le_rfl
    _ = 6*(L/S^2) + 39*(S^3*L^3/P) := by ring
    _ ≤ 8*(L/S^2) + 100*(S^3*L^3/P) :=
      add_le_add (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
        (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
    _ = _ := by ring

end FermatRank
