module
public import FermatMainRH
public import FermatPowerRankCountTransfer

@[expose] public section

/-! # Uniform count brackets at ranks strictly above the square root -/

namespace FermatRank
open Filter Finset Real Asymptotics
open scoped Topology

private theorem theta_successor_bounds (p : ℕ) (hp : 1 < (p:ℝ)) {y : ℝ} (hy : 0 ≤ y) :
    (primeSuccessorCount p y:ℝ)*log p ≤ Chebyshev.theta (p+y)-Chebyshev.theta p ∧
    Chebyshev.theta (p+y)-Chebyshev.theta p ≤
      (primeSuccessorCount p y:ℝ)*(log p+y/p) := by
  let P := Nat.primesLE ⌊(p:ℝ)+y⌋₊
  let Q := Nat.primesLE p
  have hp0 : 0 < (p:ℝ) := by linarith
  have hsub : Q ⊆ P := Nat.primesLE_mono (Nat.le_floor (by linarith))
  have hid : Chebyshev.theta (p+y)-Chebyshev.theta p =
      ∑ n ∈ sdiff P Q, log (n:ℝ) := by
    rw [Chebyshev.theta_eq_sum_primesLE,Chebyshev.theta_eq_sum_primesLE,
      Nat.floor_natCast,sum_sdiff_eq_sub hsub]
  have hb (n : ℕ) (hn : n ∈ sdiff P Q) :
      log p ≤ log n ∧ log n ≤ log p + y/p := by
    obtain ⟨hnum,hprime⟩ := Nat.mem_primesLE.mp (mem_sdiff.mp hn).1
    have hless : p < n := lt_of_not_ge fun hle =>
      (mem_sdiff.mp hn).2 (Nat.mem_primesLE.mpr ⟨hle,hprime⟩)
    refine ⟨log_le_log hp0 (by exact_mod_cast hless.le),?_⟩
    have h₁ := log_le_log (Nat.cast_pos.mpr hprime.pos)
      ((Nat.le_floor_iff (by positivity : 0 ≤ (p:ℝ)+y)).mp hnum)
    have h₂ := Real.log_le_sub_one_of_pos (by positivity : 0 < ((p:ℝ)+y)/p)
    rw [Real.log_div (by positivity) hp0.ne',add_div,div_self hp0.ne'] at h₂
    linarith only [h₁,h₂]
  rw [hid]
  constructor
  · simpa only [sum_const,nsmul_eq_mul,card_sdiff_of_subset hsub,P,Q,
      Nat.primesLE_card_eq_primeCounting,primeSuccessorCount] using
      sum_le_sum (s := sdiff P Q) fun n hn => (hb n hn).1
  · simpa only [sum_const,nsmul_eq_mul,card_sdiff_of_subset hsub,P,Q,
      Nat.primesLE_card_eq_primeCounting,primeSuccessorCount] using
      sum_le_sum (s := sdiff P Q) fun n hn => (hb n hn).2

private theorem power_count_bracket {p k : ℕ} {e E : ℝ}
    (hp : 1 < (p:ℝ)) (hk : 0 < (k:ℝ)) (he : 0 < e) (he' : e ≤ 1)
    (hsize : 8*(k:ℝ) ≤ p*e)
    (hwidth : 2*(k:ℝ)*log p ≤ p)
    (herr : 4*E ≤ (k:ℝ)*log p*e)
    (hθ : ∀ y : ℝ, 0 ≤ y → y ≤ p →
      |Chebyshev.theta (p+y)-Chebyshev.theta p-y| ≤ E) :
    primeSuccessorCount p ((k:ℝ)*log p*(1-e)) < k ∧
      k ≤ primeSuccessorCount p ((k:ℝ)*log p*(1+e)) := by
  have hl := log_pos hp
  have hp0 : 0 < (p:ℝ) := by linarith
  let m := (k:ℝ)*log p
  have hm : 0 < m := by unfold m; positivity
  change 4*E ≤ m*e at herr
  have hwide : 2*m ≤ p := by unfold m; linarith
  constructor
  · have hy : 0 ≤ m*(1-e) := mul_nonneg hm.le (by linarith)
    have hu : m*(1-e) ≤ p := by nlinarith
    have he₁ := (abs_le.mp (hθ _ hy hu)).2
    have he₂ := (theta_successor_bounds p hp hy).1
    by_contra! ha
    have ha' : k ≤ primeSuccessorCount p (m*(1-e)) := ha
    have ht : m ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ha' : (k:ℝ) ≤ _) hl.le
    linarith only [he₁,he₂,ht,herr,mul_pos hm he]
  · let y := m*(1+e)
    have hy : 0 ≤ y := by unfold y; positivity
    have hyy : y ≤ 2*m := by unfold y; nlinarith
    have he₁ := (abs_le.mp (hθ _ hy (hyy.trans hwide))).1
    have he₂ := (theta_successor_bounds p hp hy).2
    by_contra! ha
    have ha' : primeSuccessorCount p y < k := ha
    have ht := mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr ha'.le : (primeSuccessorCount p y:ℝ) ≤ k)
      (by positivity : 0 ≤ log p+y/p)
    have ht' : 4*((k:ℝ)*(y/p)) ≤ m*e := by
      rw [← mul_div_assoc,← mul_div_assoc,div_le_iff₀ hp0]
      calc
        _ ≤ 4*((k:ℝ)*(2*m)) := by gcongr
        _ = 8*(k:ℝ)*m := by ring
        _ ≤ p*e*m := mul_le_mul_of_nonneg_right hsize hm.le
        _ = _ := by ring
    have hprod : (k:ℝ)*log p = m := rfl
    have hy' : y = m + m*e := by unfold y; ring
    linarith only [ht,ht',he₁,he₂,herr,hprod,hy',mul_pos hm he]

/-- The Chebyshev error and the change of logarithmic weight both fit
strictly inside the bracket for any fixed power above one half. -/
theorem uniformPowerRankCountBrackets_rh (h : RiemannHypothesis)
    (c β : ℝ) (hc : 0 < c) (hβ : 1/2 < β) (hβ' : β < 1) :
    UniformPowerRankCountBrackets c β := by
  obtain ⟨B,hB,hθ⟩ := PrimeShifts.block_theta_error_of_ordinary
    (PrimeShifts.ordinaryChebyshevSqrtEstimate_rh h)
  have hsmall := (isLittleO_log_rpow_rpow_atTop ((3:ℕ):ℝ)
    (show 0 < 1-β by linarith)).bound (show 0 < (8*c)⁻¹ by positivity)
  have hlarge := (isLittleO_log_rpow_rpow_atTop ((4:ℕ):ℝ)
    (show 0 < β-1/2 by linarith)).bound (show 0 < c/(8*B) by positivity)
  have hc2 := ((tendsto_rpow_atTop (by linarith : 0 < β)).const_mul_atTop hc).eventually
    (eventually_ge_atTop (2:ℝ))
  obtain ⟨M,hM⟩ := eventually_atTop.mp (hθ.and (hsmall.and (hlarge.and hc2)))
  filter_upwards [eventually_ge_atTop M,eventually_gt_atTop (1:ℝ),
    tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ))] with X hM' hX hL i hi
  let p : ℝ := nthPrime i
  let k := fermatPowerRank c β (nthPrime i)
  have hx : 0 < X := by linarith
  have hp : X < p := ((mem_primeStartIndices_iff hx.le i).mp hi).1
  have hp0 : 0 < p := hx.trans hp
  have hL0 : 0 < log X := by linarith
  have hlog := log_le_log hx hp.le
  have hpl := hL.trans hlog
  have hl := hL0.trans_le hlog
  obtain ⟨herr,hlo,hhi,hc'⟩ := hM p (hM'.trans hp.le)
  have hs : log p ^ 3 ≤ (8*c)⁻¹ * p^(1-β) := by
    simpa only [Real.rpow_natCast,Real.norm_of_nonneg (pow_nonneg hl.le 3),
      Real.norm_of_nonneg (Real.rpow_nonneg hp0.le _)] using hlo
  have hb : log p ^ 4 ≤ c/(8*B) * p^(β-1/2) := by
    simpa only [Real.rpow_natCast,Real.norm_of_nonneg (pow_nonneg hl.le 4),
      Real.norm_of_nonneg (Real.rpow_nonneg hp0.le _)] using hhi
  have hku : (k:ℝ) ≤ c*p^β := Nat.floor_le (by positivity)
  have hkl : c*p^β ≤ 2*(k:ℝ) := by
    have hh : c*p^β < (k:ℝ)+1 := Nat.lt_floor_add_one _
    change (2:ℝ) ≤ c*p^β at hc'
    linarith
  have hk : 0 < (k:ℝ) := by
    have : 0 < c*p^β := by positivity
    linarith
  have h₁ : 8*(k:ℝ)*log p ^ 3 ≤ p := by
    calc
      _ ≤ 8*(c*p^β)*((8*c)⁻¹ * p^(1-β)) := by gcongr
      _ = p^β * p^(1-β) := by field_simp
      _ = _ := by rw [← Real.rpow_add hp0,show β+(1-β) = 1 by ring,Real.rpow_one]
  have h₂ : 4*B*√p*log p^4 ≤ (k:ℝ) := by
    calc
      _ ≤ 4*B*√p*(c/(8*B) * p^(β-1/2)) := by gcongr
      _ = c * (p^(1/2:ℝ) * p^(β-1/2)) / 2 := by rw [Real.sqrt_eq_rpow]; field_simp; norm_num
      _ ≤ _ := by
        rw [← Real.rpow_add hp0,show 1/2+(β-1/2) = β by ring]
        linarith
  have heq : log X ^ (-3:ℝ) = (log X ^ (3:ℕ))⁻¹ := by
    rw [Real.rpow_neg hL0.le]
    exact congrArg Inv.inv (by simp)
  refine power_count_bracket (hX.trans hp) hk (by positivity) ?_ ?_ ?_ ?_ herr
  · rw [heq]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ hL)
  · rw [heq,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
    refine le_trans ?_ h₁
    gcongr
  · have hpw : log p ≤ log p ^ 3 := by
      simpa only [pow_one] using pow_le_pow_right₀ hpl (by decide : 1 ≤ (3:ℕ))
    calc
      _ ≤ 8*(k:ℝ)*log p^3 := by gcongr; norm_num
      _ ≤ _ := h₁
  · rw [heq,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
    calc
      _ ≤ 4*(B*√p*log p^2)*log p^3 := by gcongr
      _ = (4*B*√p*log p^4)*log p := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h₂ hl.le

end FermatRank
