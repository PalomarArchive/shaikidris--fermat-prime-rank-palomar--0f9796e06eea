module
public import FermatRank.Definitions
public import Mathlib.Tactic
@[expose] public section

/-!
# Exact Fermat Parity-Step Identity and Budget Equivalence (P3-T2)

Proves non-squareness of odd semiprimes `p * q`, the exact parity-compatible step formula
(1.1), and the budget criterion (1.2).
-/

namespace FermatRank

/-- A product of two distinct primes is not a perfect square. -/
theorem mul_prime_ne_sq {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (m : ℕ) :
    p * q ≠ m * m := by
  intro h
  have hdvd : p ∣ m * m := ⟨q, h.symm⟩
  have hpm : p ∣ m := hp.dvd_mul.mp hdvd |>.elim id id
  rcases hpm with ⟨k, rfl⟩
  have hqeq : q = p * (k * k) := by
    have : p * q = p * (p * (k * k)) := by linarith
    exact Nat.eq_of_mul_eq_mul_left hp.pos this
  have hpdvdq : p ∣ q := ⟨k * k, hqeq⟩
  have hpeq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq).mp hpdvdq
  omega

/-- Strict integer bracketing of `√(pq)` between `Nat.sqrt (p * q)` and `Nat.sqrt (p * q) + 1`. -/
theorem sqrt_mul_prime_bounds {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q) :
    (Nat.sqrt (p * q) : ℝ) < Real.sqrt ((p * q : ℕ) : ℝ) ∧
    Real.sqrt ((p * q : ℕ) : ℝ) < (Nat.sqrt (p * q) + 1 : ℝ) := by
  have hle : Nat.sqrt (p * q) * Nat.sqrt (p * q) ≤ p * q := Nat.sqrt_le (p * q)
  have hne : p * q ≠ Nat.sqrt (p * q) * Nat.sqrt (p * q) :=
    mul_prime_ne_sq hp hq hpq (Nat.sqrt (p * q))
  have hlt1 : Nat.sqrt (p * q) * Nat.sqrt (p * q) < p * q := lt_of_le_of_ne hle hne.symm
  have hlt2 : p * q < (Nat.sqrt (p * q) + 1) * (Nat.sqrt (p * q) + 1) := Nat.lt_succ_sqrt (p * q)
  have hlt1R : ((Nat.sqrt (p * q) : ℝ)) ^ 2 < ((p * q : ℕ) : ℝ) := by
    have : (Nat.sqrt (p * q) * Nat.sqrt (p * q) : ℝ) < ((p * q : ℕ) : ℝ) := by exact_mod_cast hlt1
    linarith [sq (Nat.sqrt (p * q) : ℝ)]
  have hlt2R : ((p * q : ℕ) : ℝ) < ((Nat.sqrt (p * q) + 1 : ℝ)) ^ 2 := by
    have hsq : p * q < (Nat.sqrt (p * q) + 1) ^ 2 := by simpa [sq] using hlt2
    exact_mod_cast hsq
  constructor
  · have hnn : (0 : ℝ) ≤ (Nat.sqrt (p * q) : ℝ) := Nat.cast_nonneg _
    rw [← Real.sqrt_sq hnn]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hlt1R
  · have hnn : (0 : ℝ) ≤ (Nat.sqrt (p * q) : ℝ) + 1 := by positivity
    rw [← Real.sqrt_sq hnn]
    exact Real.sqrt_lt_sqrt (Nat.cast_nonneg _) hlt2R

/-- For distinct primes `p < q`, `⌈√(pq)⌉ = Nat.sqrt (p * q) + 1`. -/
theorem ceil_sqrt_mul_prime {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q) :
    Nat.ceil (Real.sqrt ((p * q : ℕ) : ℝ)) = Nat.sqrt (p * q) + 1 := by
  obtain ⟨h1, h2⟩ := sqrt_mul_prime_bounds hp hq hpq
  rw [Nat.ceil_eq_iff (Nat.succ_ne_zero _)]
  exact ⟨by simpa using h1, by simpa using le_of_lt h2⟩

/-- For odd primes `2 < p < q`, `p + q` is even. -/
theorem even_add_odd_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hp2 : 2 < p) (hpq : p < q) :
    2 ∣ p + q := by
  have hp_odd : p % 2 = 1 := by
    have := hp.eq_two_or_odd
    omega
  have hq_odd : q % 2 = 1 := by
    have := hq.eq_two_or_odd
    omega
  omega

/-- Algebraic midpoint identity `(p + q) / 2 - √(pq) = (√q - √p)² / 2` for odd primes `2 < p < q`. -/
theorem midpoint_sub_sqrt_eq {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hp2 : 2 < p) (hpq : p < q) :
    (((p + q) / 2 : ℕ) : ℝ) - Real.sqrt ((p * q : ℕ) : ℝ) =
      (Real.sqrt (q : ℝ) - Real.sqrt (p : ℝ)) ^ 2 / 2 := by
  have heven := even_add_odd_primes hp hq hp2 hpq
  have hhalf : (((p + q) / 2 : ℕ) : ℝ) = ((p : ℝ) + (q : ℝ)) / 2 := by
    have : 2 * ((p + q) / 2) = p + q := Nat.mul_div_cancel' heven
    have hR : (2 : ℝ) * (((p + q) / 2 : ℕ) : ℝ) = (p : ℝ) + (q : ℝ) := by exact_mod_cast this
    linarith
  have hmul : Real.sqrt ((p * q : ℕ) : ℝ) = Real.sqrt (p : ℝ) * Real.sqrt (q : ℝ) := by
    rw [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg p)]
  rw [hhalf, hmul]
  have hp_sq : Real.sqrt (p : ℝ) ^ 2 = (p : ℝ) := Real.sq_sqrt (Nat.cast_nonneg p)
  have hq_sq : Real.sqrt (q : ℝ) ^ 2 = (q : ℝ) := Real.sq_sqrt (Nat.cast_nonneg q)
  nlinarith

/-- For odd primes `2 < p < q`, `⌈√(pq)⌉ ≤ (p + q) / 2`. -/
theorem ceil_sqrt_le_midpoint {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hp2 : 2 < p) (hpq : p < q) :
    Nat.ceil (Real.sqrt ((p * q : ℕ) : ℝ)) ≤ (p + q) / 2 := by
  rw [ceil_sqrt_mul_prime hp hq hpq]
  have hsub := midpoint_sub_sqrt_eq hp hq hp2 hpq
  have hsq : (0 : ℝ) < (Real.sqrt (q : ℝ) - Real.sqrt (p : ℝ)) ^ 2 := by
    have hlt : Real.sqrt (p : ℝ) < Real.sqrt (q : ℝ) :=
      Real.sqrt_lt_sqrt (Nat.cast_nonneg p) (by exact_mod_cast hpq)
    nlinarith
  have hgt : Real.sqrt ((p * q : ℕ) : ℝ) < (((p + q) / 2 : ℕ) : ℝ) := by linarith
  have h1 := (sqrt_mul_prime_bounds hp hq hpq).1
  have hltN : (Nat.sqrt (p * q) : ℝ) < (((p + q) / 2 : ℕ) : ℝ) := lt_trans h1 hgt
  have hltNat : Nat.sqrt (p * q) < (p + q) / 2 := by exact_mod_cast hltN
  omega

/-- Floor-parity lemma: for any `d : ℕ` and `0 < δ < 1`, `d / 2 = ⌊(d + δ) / 2⌋₊`. -/
theorem nat_div_two_eq_floor_add_frac (d : ℕ) {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1) :
    d / 2 = ⌊((d : ℝ) + δ) / 2⌋₊ := by
  symm
  rw [Nat.floor_eq_iff (by positivity)]
  have hmod : d = 2 * (d / 2) + d % 2 := (Nat.div_add_mod d 2).symm
  have hrem : d % 2 = 0 ∨ d % 2 = 1 := by omega
  rcases hrem with h0m | h1m
  · have hd : (d : ℝ) = 2 * ((d / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : d = 2 * (d / 2))
    constructor <;> linarith
  · have hd : (d : ℝ) = 2 * ((d / 2 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (by omega : d = 2 * (d / 2) + 1)
    constructor <;> linarith

/-- **Equation (1.1):** Exact parity-compatible Fermat step formula for odd primes `2 < p < q`. -/
theorem fermatStepCount_eq {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hp2 : 2 < p) (hpq : p < q) :
    fermatStepCount p q = 1 + ⌊(Real.sqrt (q : ℝ) - Real.sqrt (p : ℝ)) ^ 2 / 4⌋₊ := by
  unfold fermatStepCount
  congr 1
  have hceil := ceil_sqrt_mul_prime hp hq hpq
  have hle := ceil_sqrt_le_midpoint hp hq hp2 hpq
  obtain ⟨h1, h2⟩ := sqrt_mul_prime_bounds hp hq hpq
  set s := Nat.sqrt (p * q)
  set a := (p + q) / 2
  set d := a - (s + 1)
  have hsub_nat : (d : ℝ) = (a : ℝ) - ((s : ℝ) + 1) := by
    have : d + (s + 1) = a := Nat.sub_add_cancel (by rw [← hceil]; exact hle)
    have hR : (d : ℝ) + ((s : ℝ) + 1) = (a : ℝ) := by exact_mod_cast this
    linarith
  set δ : ℝ := (s : ℝ) + 1 - Real.sqrt ((p * q : ℕ) : ℝ)
  have hδ0 : 0 < δ := by linarith
  have hδ1 : δ < 1 := by linarith
  have hcomb : ((d : ℝ) + δ) / 2 = (Real.sqrt (q : ℝ) - Real.sqrt (p : ℝ)) ^ 2 / 4 := by
    have hmid := midpoint_sub_sqrt_eq hp hq hp2 hpq
    linarith
  rw [hceil, ← hcomb]
  exact nat_div_two_eq_floor_add_frac d hδ0 hδ1

/-- **Equation (1.2):** Exact budget criterion `fermatStepCount p q ≤ t ↔ q < (√p + 2√t)²`. -/
theorem fermatStepCount_le_iff {p q t : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp2 : 2 < p) (hpq : p < q) (ht : 1 ≤ t) :
    fermatStepCount p q ≤ t ↔ (q : ℝ) < (Real.sqrt (p : ℝ) + 2 * Real.sqrt (t : ℝ)) ^ 2 := by
  rw [fermatStepCount_eq hp hq hp2 hpq]
  have hstep : 1 + ⌊(Real.sqrt (q : ℝ) - Real.sqrt (p : ℝ)) ^ 2 / 4⌋₊ ≤ t ↔
      ⌊(Real.sqrt (q : ℝ) - Real.sqrt (p : ℝ)) ^ 2 / 4⌋₊ < t := by omega
  rw [hstep, Nat.floor_lt (by positivity)]
  have hsqrt_le : Real.sqrt (p : ℝ) ≤ Real.sqrt (q : ℝ) :=
    Real.sqrt_le_sqrt (by exact_mod_cast le_of_lt hpq)
  have hdiff_nn : 0 ≤ Real.sqrt (q : ℝ) - Real.sqrt (p : ℝ) := sub_nonneg.mpr hsqrt_le
  have h2t_nn : 0 ≤ 2 * Real.sqrt (t : ℝ) := by positivity
  have hq_sq : Real.sqrt (q : ℝ) ^ 2 = (q : ℝ) := Real.sq_sqrt (Nat.cast_nonneg q)
  have ht_sq : Real.sqrt (t : ℝ) ^ 2 = (t : ℝ) := Real.sq_sqrt (Nat.cast_nonneg t)
  constructor
  · intro h
    have hsq : (Real.sqrt (q : ℝ) - Real.sqrt (p : ℝ)) ^ 2 < (2 * Real.sqrt (t : ℝ)) ^ 2 := by
      nlinarith
    have hlt : Real.sqrt (q : ℝ) - Real.sqrt (p : ℝ) < 2 * Real.sqrt (t : ℝ) := by
      nlinarith
    have hqlt : Real.sqrt (q : ℝ) < Real.sqrt (p : ℝ) + 2 * Real.sqrt (t : ℝ) := by linarith
    have hrhs_nn : 0 ≤ Real.sqrt (p : ℝ) + 2 * Real.sqrt (t : ℝ) := by positivity
    nlinarith [Real.sqrt_nonneg (q : ℝ)]
  · intro h
    have hrhs_nn : 0 ≤ Real.sqrt (p : ℝ) + 2 * Real.sqrt (t : ℝ) := by positivity
    have hqlt : Real.sqrt (q : ℝ) < Real.sqrt (p : ℝ) + 2 * Real.sqrt (t : ℝ) := by
      nlinarith [Real.sqrt_nonneg (q : ℝ)]
    have hlt : Real.sqrt (q : ℝ) - Real.sqrt (p : ℝ) < 2 * Real.sqrt (t : ℝ) := by linarith
    nlinarith

end FermatRank
