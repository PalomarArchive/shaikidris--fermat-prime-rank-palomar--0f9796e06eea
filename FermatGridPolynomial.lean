module
public import FermatGridRealEndpoint
@[expose] public section
namespace FermatRank
open Finset Real Filter
open scoped Classical Topology

/-- Endpoint and spacing estimates give the explicit polynomial-scale
quotient bound used to count the fixed grid lengths. -/
theorem grid_quotient_polynomial_scale (lo hi : ℕ) (D : ℕ)
    (a r z J C : ℝ) (ha : 0 ≤ a) (hr : 0 < r) (hz : 0 < z)
    (hJ : 1 ≤ J) (hC : 0 < C)
    (hhi : (hi:ℝ) ≤ 11*a^2*r)
    (hlarge : 4 ≤ (C*r/z^D)*J) :
    (((hi-lo)/⌊(C*r/z^D)*J/2⌋₊+2:ℕ):ℝ) ≤
      (44/C)*a^2*z^D+2 := by
  have hzD : 0 < z^D := pow_pos hz _
  have hT : 0 < C*r/z^D := div_pos (mul_pos hC hr) hzD
  have hden : 0 < (C*r/z^D)*J/4 := by positivity
  have hbase : 0 < C*r/(4*z^D) := by positivity
  have hspan : ((hi-lo:ℕ):ℝ) ≤ 11*a^2*r := by
    have h := Nat.sub_le hi lo
    have h' : ((hi-lo:ℕ):ℝ) ≤ (hi:ℝ) := by exact_mod_cast h
    exact h'.trans hhi
  have hdenle : C*r/(4*z^D) ≤ (C*r/z^D)*J/4 := by
    have hj := mul_le_mul_of_nonneg_left hJ hT.le
    have he : C*r/(4*z^D) = (C*r/z^D)/4 := by ring
    rw [he]
    linarith
  have hquot := chosen_grid_quotient_le lo hi (C*r/z^D) J hlarge
  have hfrac : ((hi-lo:ℕ):ℝ)/((C*r/z^D)*J/4) ≤
      (11*a^2*r)/(C*r/(4*z^D)) := by
    calc
      _ ≤ (11*a^2*r)/((C*r/z^D)*J/4) := div_le_div_of_nonneg_right hspan hden.le
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hbase hdenle
  have heq : (11*a^2*r)/(C*r/(4*z^D)) = (44/C)*a^2*z^D := by
    field_simp
    <;> ring
  rw [heq] at hfrac
  exact hquot.trans (by linarith)

/-- The quotient paid by the reference grid is polynomial in bit length,
with the paper's fixed precision exponent. -/
theorem chosen_reference_grid_quotient_polynomial (D : ℕ) (C : ℝ) (hC : 0 < C) :
    ∀ᶠ ℓ : ℕ in atTop,
      let Y : ℝ := (2:ℝ)^((ℓ:ℝ)/2)
      let T := C*Real.sqrt Y/(Real.log Y)^D
      let J := Real.log (Y/Real.sqrt 2)
      let lo := prefixCutoff ℓ ⌈Y/Real.sqrt 2⌉₊ - ⌈Y/Real.sqrt 2⌉₊
      let hi := prefixCutoff ℓ ⌈Y⌉₊ - ⌈Y⌉₊
      (((hi-lo)/⌊T*J/2⌋₊+2:ℕ):ℝ) ≤ (44/C)*((ℓ:ℝ)+8)^(D+2)+2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2le : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)
    linarith
  have hcast : Tendsto (fun ℓ : ℕ => (ℓ:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [reference_grid_spacing_growth D (C/2) (by positivity),
    hcast.eventually_ge_atTop (1+2/Real.log 2),eventually_ge_atTop (2:ℕ)] with ℓ hg hc hℓ
  let Y : ℝ := (2:ℝ)^((ℓ:ℝ)/2)
  let r : ℝ := Real.sqrt Y
  let z : ℝ := Real.log Y
  let J : ℝ := Real.log (Y/Real.sqrt 2)
  let a : ℝ := (ℓ:ℝ)+8
  let lo := prefixCutoff ℓ ⌈Y/Real.sqrt 2⌉₊ - ⌈Y/Real.sqrt 2⌉₊
  let hi := prefixCutoff ℓ ⌈Y⌉₊ - ⌈Y⌉₊
  have hY : 0 < Y := by dsimp [Y]; positivity
  have hr : 0 < r := Real.sqrt_pos.mpr hY
  have hlogY : z = ((ℓ:ℝ)/2)*Real.log 2 := by dsimp [z,Y]; rw [Real.log_rpow (by norm_num)]
  have hℓpos : (0:ℝ) < ℓ := by exact_mod_cast (show 0 < ℓ by omega)
  have hz : 0 < z := by rw [hlogY]; positivity
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hza : z ≤ a := by
    have hh := mul_le_mul_of_nonneg_left hlog2le hℓpos.le
    dsimp [a]
    rw [hlogY]
    nlinarith
  have hJ : 1 ≤ J := by
    dsimp [J]
    rw [Real.log_div (ne_of_gt hY) (ne_of_gt (show (0:ℝ)<Real.sqrt 2 by positivity)),
      Real.log_sqrt (by norm_num)]
    change 1 ≤ z-Real.log 2/2
    rw [hlogY]
    have hc' := (div_le_iff₀ hlog2).mp (show 2/Real.log 2 ≤ (ℓ:ℝ)-1 by linarith)
    nlinarith
  have hlarge : 4 ≤ (C*r/z^D)*J := by
    have hh := hg.2.2
    change 2 ≤ (C/2)*r/z^D*J at hh
    have he : (C/2)*r/z^D*J = (C*r/z^D)*J/2 := by ring
    rw [he] at hh
    linarith
  have hhi : (hi:ℝ) ≤ 11*a^2*r := by
    simpa [hi,a,r,Y] using reference_grid_upper_sqrt_scale ℓ
  have hbound := grid_quotient_polynomial_scale lo hi D a r z J C ha hr hz hJ hC hhi hlarge
  have hpow : z^D ≤ a^D := pow_le_pow_left₀ hz.le hza _
  have hcoef : 0 ≤ (44/C)*a^2 := by positivity
  have hm := mul_le_mul_of_nonneg_left hpow hcoef
  have he : (44/C)*a^2*a^D = (44/C)*a^(D+2) := by rw [pow_add]; ring
  rw [he] at hm
  exact hbound.trans (by linarith)

/-- The total exceptional reference-prime count is bounded by the
polynomial grid factor times the fixed-grid exceptional bound. -/
theorem eventually_grid_bad_primes_polynomial_budget
    (D : ℕ) (C : ℝ) (hC : 0 < C) (B : ℕ → ℕ)
    (hsource : ∀ᶠ ℓ : ℕ in atTop, let T := C*Real.sqrt ((2:ℝ)^((ℓ:ℝ)/2))/(Real.log ((2:ℝ)^((ℓ:ℝ)/2)))^D
      let step := ⌊T*Real.log (((2:ℝ)^((ℓ:ℝ)/2))/Real.sqrt 2)/2⌋₊
      ∀ t ∈ shiftedLengthGrid
        (prefixCutoff ℓ ⌈((2:ℝ)^((ℓ:ℝ)/2))/Real.sqrt 2⌉₊ - ⌈((2:ℝ)^((ℓ:ℝ)/2))/Real.sqrt 2⌉₊)
        (prefixCutoff ℓ ⌈((2:ℝ)^((ℓ:ℝ)/2))⌉₊ - ⌈((2:ℝ)^((ℓ:ℝ)/2))⌉₊) step,
      ((refPrimeIndices ℓ).filter fun i => T/2 < |primeWindowCount (nthPrime i) t -
        (t:ℝ)/Real.log (nthPrime i)|).card ≤ B ℓ) :
    ∀ᶠ ℓ : ℕ in atTop,
      ((gridBadPrimes D C ℓ).card:ℝ) ≤
        ((44/C)*((ℓ:ℝ)+8)^(D+2)+2)*(B ℓ:ℝ) := by
  filter_upwards [eventually_grid_bad_primes_le_chosen_reference_grid D C hC B hsource,
    chosen_reference_grid_quotient_polynomial D C hC] with ℓ hs hq
  let Y : ℝ := (2:ℝ)^((ℓ:ℝ)/2)
  let T := C*Real.sqrt Y/(Real.log Y)^D
  let J := Real.log (Y/Real.sqrt 2)
  let lo := prefixCutoff ℓ ⌈Y/Real.sqrt 2⌉₊ - ⌈Y/Real.sqrt 2⌉₊
  let hi := prefixCutoff ℓ ⌈Y⌉₊ - ⌈Y⌉₊
  let q : ℕ := (hi-lo)/⌊T*J/2⌋₊+2
  have hs' : ((gridBadPrimes D C ℓ).card:ℝ) ≤ (q:ℝ)*(B ℓ:ℝ) := by exact_mod_cast hs
  have hq' : (q:ℝ) ≤ (44/C)*((ℓ:ℝ)+8)^(D+2)+2 := hq
  exact hs'.trans (mul_le_mul_of_nonneg_right hq' (by positivity))

#print axioms eventually_grid_bad_primes_polynomial_budget
#print axioms chosen_reference_grid_quotient_polynomial
#print axioms grid_quotient_polynomial_scale
end FermatRank
