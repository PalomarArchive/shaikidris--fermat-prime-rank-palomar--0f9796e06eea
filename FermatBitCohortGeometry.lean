module
public import FermatBitShortGrid
public import FermatRHSupply

@[expose] public section

/-! # Actual bit-cell starts and the pointwise span cap -/

namespace FermatRank

open Filter Finset Real
open scoped Classical Topology

theorem fermatBitScale_sq (ℓ : ℕ) : (fermatBitScale ℓ)^2 = (2^ℓ : ℕ) := by
  unfold fermatBitScale
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
  rw [show ((ℓ:ℝ)/2)*((2:ℕ):ℝ) = (ℓ:ℝ) by push_cast; ring,Real.rpow_natCast,Nat.cast_pow]
  norm_num

theorem fermatBitScale_half_sq {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    (fermatBitScale ℓ)^2/2 = (2^(ℓ-1) : ℕ) := by
  rw [fermatBitScale_sq]
  have hpow : (2^ℓ : ℕ) = 2^(ℓ-1)*2 := by
    conv_lhs => rw [← Nat.sub_add_cancel hℓ,pow_succ]
  rw [hpow]
  push_cast
  ring

/-- Uniform pointwise supply at a power above one half bounds the span
of every rank below a fixed multiple of the square root. -/
theorem eventually_span_at_prime_le {b : ℝ} (hb : 1/2 < b)
    (hsupply : ∀ᶠ p : ℝ in atTop, p^b / (2*Real.log p) ≤
      ((Nat.primeCounting ⌊p+p^b⌋₊-Nat.primeCounting ⌊p⌋₊:ℕ):ℝ))
    (C : ℝ) (hC : 0 < C) :
    ∀ᶠ p : ℝ in atTop, ∀ i k : ℕ, (nthPrime i:ℝ) = p → (k:ℝ) ≤ C*Real.sqrt p →
      primeSpan i k ≤ p^b := by
  have hlog := eventually_log_le_mul_rpow (t := b-1/2)
    (c := (2*C)⁻¹) (by linarith) (by positivity)
  filter_upwards [hsupply,hlog,eventually_ge_atTop (2:ℝ)] with p hp hL hp2 i k hi hk
  have hp₀ : 0 < p := by linarith
  have hL₀ : 0 < Real.log p := Real.log_pos (by linarith)
  have hK : (k:ℝ) ≤ p^b/(2*Real.log p) := by
    apply (le_div_iff₀ (by positivity)).mpr
    calc
      _ ≤ (C*Real.sqrt p)*(2*((2*C)⁻¹*p^(b-1/2))) :=
        mul_le_mul hk (mul_le_mul_of_nonneg_left hL (by norm_num)) (by positivity) (by positivity)
      _ = _ := by
        rw [Real.sqrt_eq_rpow]
        calc
          _ = p^(1/2 : ℝ)*p^(b-1/2) := by field_simp
          _ = _ := by rw [← Real.rpow_add hp₀]; congr 1; ring
  have hc := hK.trans hp
  rw [← hi,Nat.floor_natCast] at hc
  rw [← hi]
  exact (primeSpan_le_iff_le_primeSuccessorCount i k
    (Real.rpow_nonneg (Nat.cast_nonneg _ : (0:ℝ) ≤ nthPrime i) _)).2 (by
      unfold primeSuccessorCount
      exact_mod_cast hc)

/-- For a bounded coefficient, every actual bit-cell start eventually
lies in the dyadic range `(Y/2,Y]`. The span is bounded at the prime
itself. The parameter need not belong to the scaling window. -/
theorem eventually_fermatBitCohort_geometry (hsupply : StepLadderPrimeSupply)
    (C : ℝ) (hC : 0 < C) :
    ∀ᶠ ℓ : ℕ in atTop, ∀ α : ℝ, 0 ≤ cStar*(1+α/(ℓ:ℝ)) → cStar*(1+α/(ℓ:ℝ)) ≤ C →
      ∀ i ∈ bitCellCohort ℓ α,
        i ∈ primeStartIndices (fermatBitScale ℓ/2) ∧
        (nthPrime i:ℝ) < fermatBitScale ℓ ∧
        primeSpan i (rankRule ℓ α (nthPrime i)) ≤ (nthPrime i:ℝ)^(7/12 : ℝ) := by
  obtain ⟨R,hR⟩ := eventually_atTop.mp (eventually_span_at_prime_le (b := 7/12) (by norm_num) hsupply C hC)
  let N := ⌈max R 3⌉₊
  let K := ⌈C*Real.sqrt N⌉₊
  let M := nthPrime (N+K)
  have ht := tendsto_fermatBitScale_atTop
  have hPow := (tendsto_rpow_atTop (show (0:ℝ)<5/12 by norm_num)).comp ht
  filter_upwards [ht.eventually_ge_atTop (2*((N:ℝ)*(M:ℝ)+1)),
    hPow.eventually_ge_atTop 4,
    ht.eventually_ge_atTop 4,eventually_ge_atTop (1:ℕ)]
    with ℓ hYM hdom hY4 hℓ α hα hα' i hi
  let Y := fermatBitScale ℓ
  let p : ℕ := nthPrime i
  let k := rankRule ℓ α p
  let q : ℕ := nthPrime (i+k)
  have hY₀ : 0 < Y := by linarith
  have hY₁ : 1 ≤ Y := by linarith
  have hmem := (mem_filter.mp hi).2
  change 2 < p ∧ 2^(ℓ-1) ≤ p*q ∧ p*q < 2^ℓ at hmem
  obtain ⟨hp,hlo,hhi⟩ := hmem
  have hqr : p ≤ q := Nat.nth_monotone Nat.infinite_setOfPred_prime (Nat.le_add_right i k)
  have hp₀ : 0 < (p:ℝ) := by exact_mod_cast (show 0 < p by omega)
  have hk : (k:ℝ) ≤ C*Real.sqrt p := by
    unfold k rankRule
    exact (Nat.floor_le (mul_nonneg hα (Real.sqrt_nonneg _))).trans
      (mul_le_mul_of_nonneg_right hα' (Real.sqrt_nonneg _))
  have hhi' : (p:ℝ)*(q:ℝ) < Y^2 := by rw [fermatBitScale_sq]; exact_mod_cast hhi
  have hlo' : Y^2/2 ≤ (p:ℝ)*(q:ℝ) := by rw [fermatBitScale_half_sq hℓ]; exact_mod_cast hlo
  have hpY : (p:ℝ) < Y := by
    by_contra! hpY
    have hqY : Y ≤ (q:ℝ) := hpY.trans (by exact_mod_cast hqr)
    exact (not_le_of_gt hhi') (by simpa only [pow_two] using
      (mul_le_mul hpY hqY hY₀.le hp₀.le))
  have hpR : R ≤ (p:ℝ) := by
    by_contra! hpR
    have hpN : p ≤ N := by
      exact_mod_cast hpR.le.trans ((le_max_left R 3).trans (Nat.le_ceil _))
    have hiN : i ≤ N := (Nat.le_nth (fun hf => (Nat.infinite_setOfPred_prime hf).elim)).trans hpN
    have hkK : k ≤ K := by
      exact_mod_cast (hk.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by exact_mod_cast hpN))
        hC.le)).trans (Nat.le_ceil _)
    have hqM : q ≤ M := Nat.nth_monotone Nat.infinite_setOfPred_prime (Nat.add_le_add hiN hkK)
    have hbound : (p:ℝ)*(q:ℝ) ≤ (N:ℝ)*M := mul_le_mul (by exact_mod_cast hpN)
      (by exact_mod_cast hqM) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hExtra : (N:ℝ)*M+1 ≤ Y/2 := by linarith only [hYM]
    nlinarith only [hbound,hlo',hExtra,mul_nonneg hY₀.le (sub_nonneg.mpr hY₁)]
  have hspan := hR p hpR i k rfl hk
  have hspan' : (q:ℝ)-(p:ℝ) ≤ Y^(7/12 : ℝ) :=
    hspan.trans (Real.rpow_le_rpow hp₀.le hpY.le (by norm_num))
  have hsmall : Y^(7/12 : ℝ) ≤ Y/4 := by
    change 4 ≤ Y^(5/12 : ℝ) at hdom
    have h := mul_le_mul_of_nonneg_right hdom (Real.rpow_nonneg hY₀.le (7/12))
    rw [← Real.rpow_add hY₀,show (5/12+7/12 : ℝ) = 1 by norm_num,Real.rpow_one] at h
    linarith
  have hpLo : Y/2 < (p:ℝ) := by
    by_contra! hpLo
    have hqLo : (q:ℝ) ≤ 3*Y/4 := by linarith only [hpLo,hspan',hsmall]
    have hprod := mul_le_mul hpLo hqLo (Nat.cast_nonneg (α := ℝ) q) (by positivity : 0 ≤ Y/2)
    nlinarith only [hprod,hlo',sq_pos_of_pos hY₀]
  refine ⟨(mem_primeStartIndices_iff (by positivity : 0 ≤ Y/2) i).2 ⟨hpLo,?_⟩,hpY,hspan⟩
  linarith only [hpY]

/-- For every bounded scaling-window parameter the actual rank is
positive and bounded by `2 cStar √p`. -/
theorem eventually_fermatBitRank_window_bounds (h : RiemannHypothesis) :
    ∀ᶠ ℓ : ℕ in atTop, ∀ α : ℝ, 0 ≤ α → α ≤ 1 → ∀ i ∈ bitCellCohort ℓ α,
      i ∈ primeStartIndices (fermatBitScale ℓ/2) ∧
      (nthPrime i:ℝ) < fermatBitScale ℓ ∧
      1 ≤ rankRule ℓ α (nthPrime i) ∧
      (rankRule ℓ α (nthPrime i):ℝ) ≤ 2*cStar*Real.sqrt (nthPrime i:ℝ) ∧
      primeSpan i (rankRule ℓ α (nthPrime i)) ≤ (nthPrime i:ℝ)^(7/12 : ℝ) := by
  filter_upwards [eventually_fermatBitCohort_geometry (stepLadderPrimeSupply_rh h)
    (2*cStar) (by have := cStar_pos; positivity),
    tendsto_fermatBitScale_atTop.eventually_ge_atTop (2*(1/cStar)^2),
    eventually_ge_atTop (1:ℕ)] with ℓ hg hY hℓ α hα hα' i hi
  have hℓ' : (1:ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hC : 0 ≤ cStar*(1+α/(ℓ:ℝ)) := by have := cStar_pos; positivity
  have hC' : cStar*(1+α/(ℓ:ℝ)) ≤ 2*cStar := by
    have h := (div_le_one (by linarith : (0:ℝ)<ℓ)).2 (hα'.trans hℓ')
    nlinarith only [mul_le_mul_of_nonneg_left h cStar_pos.le]
  obtain ⟨hP,hpY,hspan⟩ := hg α hC hC' i hi
  have hY₀ : 0 ≤ fermatBitScale ℓ := Real.rpow_nonneg (by norm_num) _
  have hp := ((mem_primeStartIndices_iff (by positivity : 0 ≤ fermatBitScale ℓ/2) i).1 hP).1
  have hs : 1/cStar ≤ Real.sqrt (nthPrime i:ℝ) := by
    apply Real.le_sqrt_of_sq_le
    linarith only [hY,hp]
  have hc : 1 ≤ cStar*Real.sqrt (nthPrime i:ℝ) := by
    have hh := mul_le_mul_of_nonneg_left hs cStar_pos.le
    rwa [mul_one_div,div_self cStar_pos.ne'] at hh
  have hck : cStar*Real.sqrt (nthPrime i:ℝ) ≤ cStar*(1+α/(ℓ:ℝ))*Real.sqrt (nthPrime i:ℝ) :=
    mul_le_mul_of_nonneg_right (by
      have hh := mul_nonneg cStar_pos.le (div_nonneg hα (by linarith : (0:ℝ)≤ℓ))
      nlinarith only [hh]) (Real.sqrt_nonneg _)
  refine ⟨hP,hpY,Nat.le_floor (by exact_mod_cast hc.trans hck),?_,hspan⟩
  unfold rankRule
  exact (Nat.floor_le (mul_nonneg hC (Real.sqrt_nonneg _))).trans
    (mul_le_mul_of_nonneg_right hC' (Real.sqrt_nonneg _))

end FermatRank
