module
public import FermatWeightedMeanGlobal
@[expose] public section
namespace FermatRank
open Finset Real ArithmeticFunction
open scoped ArithmeticFunction.vonMangoldt BigOperators

/-- Uniform non-prime von Mangoldt correction for all starts above `N`
and all window endpoints below `U`. -/
theorem nonprime_window_uniform_bound (a h N U : ℕ)
    (hN : 2 ≤ N) (hNa : N ≤ a) (hU : a+h ≤ U) :
    nonprimeWindowWeight a h ≤
      ((h:ℝ)/((2*Nat.sqrt N:ℕ):ℝ)+1)*Real.log U +
      (⌊Real.log U/Real.log 2⌋₊:ℝ)*Real.log 4*(U:ℝ)^((1:ℝ)/3) := by
  let Q : ℝ := ((2*Nat.sqrt a:ℕ):ℝ)
  let QN : ℝ := ((2*Nat.sqrt N:ℕ):ℝ)
  let T : ℝ := (a+h:ℕ)
  let V : ℝ := U
  let K : ℝ := (⌊Real.log T/Real.log 2⌋₊:ℝ)*Real.log 4*T^((1:ℝ)/3)
  let KV : ℝ := (⌊Real.log V/Real.log 2⌋₊:ℝ)*Real.log 4*V^((1:ℝ)/3)
  have hNa0 : 0 < N := by omega
  have hsqrtN : 0 < Nat.sqrt N := Nat.sqrt_pos.mpr hNa0
  have hQN : 0 < QN := by dsimp [QN]; exact_mod_cast (Nat.mul_pos (by decide : 0<2) hsqrtN)
  have hQQ : QN ≤ Q := by
    dsimp [QN,Q]
    exact_mod_cast Nat.mul_le_mul_left 2 (Nat.sqrt_le_sqrt hNa)
  have hQ : 0 < Q := lt_of_lt_of_le hQN hQQ
  have hT : 1 ≤ T := by dsimp [T]; exact_mod_cast (show 1 ≤ a+h by omega)
  have hTV : T ≤ V := by dsimp [T,V]; exact_mod_cast hU
  have hT0 : 0 < T := by linarith
  have hlog : Real.log T ≤ Real.log V := Real.log_le_log hT0 hTV
  have hlog0 : 0 ≤ Real.log T := Real.log_nonneg hT
  have hlogV : 0 ≤ Real.log V := hlog0.trans hlog
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hfloor : (⌊Real.log T/Real.log 2⌋₊:ℝ) ≤ (⌊Real.log V/Real.log 2⌋₊:ℝ) := by
    exact_mod_cast Nat.floor_mono (div_le_div_of_nonneg_right hlog hlog2.le)
  have hpow : T^((1:ℝ)/3) ≤ V^((1:ℝ)/3) := Real.rpow_le_rpow (by linarith) hTV (by norm_num)
  have hK : K ≤ KV := by
    dsimp [K,KV]
    gcongr
  have hlocal := nonprime_window_weight_bound a h (by omega)
  have hlocal' : nonprimeWindowWeight a h * Q ≤ ((h:ℝ)+Q)*Real.log T + K*Q := by
    simpa only [Q,T,K,Nat.cast_add] using hlocal
  have hnorm : ((h:ℝ)+Q)*Real.log T + K*Q =
      (((h:ℝ)/Q+1)*Real.log T + K)*Q := by field_simp
  rw [hnorm] at hlocal'
  have hsingle : nonprimeWindowWeight a h ≤ ((h:ℝ)/Q+1)*Real.log T+K :=
    le_of_mul_le_mul_right hlocal' hQ
  have hratio : (h:ℝ)/Q ≤ (h:ℝ)/QN :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg h) hQN hQQ
  have hfac : 0 ≤ (h:ℝ)/Q+1 := by positivity
  have hfac2 : (h:ℝ)/Q+1 ≤ (h:ℝ)/QN+1 := by linarith
  have hm := mul_le_mul hfac2 hlog hlog0 (by positivity : 0 ≤ (h:ℝ)/QN+1)
  change nonprimeWindowWeight a h ≤ ((h:ℝ)/QN+1)*Real.log V+KV
  linarith

#print axioms nonprime_window_uniform_bound
end FermatRank
