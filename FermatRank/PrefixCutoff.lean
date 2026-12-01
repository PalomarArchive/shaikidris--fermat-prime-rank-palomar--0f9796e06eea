module
public import FermatRank.ExactStep
@[expose] public section

/-!
# Exact Bit-Cell Prefix Cutoff and Ordinal Form (P3-T3)

Proves equation (1.11) (exact integer prefix cutoff `q ≤ prefixCutoff ℓ p`, including
exact-square radicands `8 u_ℓ p = s²`) and equation (5.1) (ordinal prime-count form),
completing Release-1 Root 1 (`fermatStep_and_prefixCutoff_iff`) unconditionally.
-/

namespace FermatRank

/-- Integer radicand equivalence: for `B, q, K : ℕ` with `1 ≤ K`,
`(q : ℝ) < (B : ℝ) + √K ↔ q ≤ B + Nat.sqrt (K - 1)`. -/
theorem nat_lt_add_sqrt_iff {B q K : ℕ} (hK : 1 ≤ K) :
    (q : ℝ) < (B : ℝ) + Real.sqrt (K : ℝ) ↔ q ≤ B + Nat.sqrt (K - 1) := by
  by_cases hqB : q ≤ B
  · constructor
    · intro _; omega
    · intro _
      have hpos : (0 : ℝ) < Real.sqrt (K : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hK)
      have hle : (q : ℝ) ≤ (B : ℝ) := by exact_mod_cast hqB
      linarith
  · push Not at hqB
    set r := q - B
    have hr_pos : 1 ≤ r := by omega
    have hq_eq : q = B + r := by omega
    have hqR : (q : ℝ) = (B : ℝ) + (r : ℝ) := by exact_mod_cast hq_eq
    rw [hqR]
    have hlt_iff : (B : ℝ) + (r : ℝ) < (B : ℝ) + Real.sqrt (K : ℝ) ↔
        (r : ℝ) < Real.sqrt (K : ℝ) := by constructor <;> intro h <;> linarith
    rw [hlt_iff]
    have hsq_iff : (r : ℝ) < Real.sqrt (K : ℝ) ↔ r * r < K := by
      have hr_nn : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
      have hK_sq : Real.sqrt (K : ℝ) ^ 2 = (K : ℝ) := Real.sq_sqrt (Nat.cast_nonneg K)
      constructor
      · intro h
        have hR : ((r * r : ℕ) : ℝ) < (K : ℝ) := by
          push_cast; nlinarith [Real.sqrt_nonneg (K : ℝ)]
        exact_mod_cast hR
      · intro h
        have hR : ((r : ℝ)) ^ 2 < (K : ℝ) := by
          have : ((r * r : ℕ) : ℝ) < (K : ℝ) := by exact_mod_cast h
          push_cast at this; linarith
        nlinarith [Real.sqrt_nonneg (K : ℝ)]
    rw [hsq_iff]
    have hnat : r * r < K ↔ r * r ≤ K - 1 := by omega
    rw [hnat, ← Nat.le_sqrt]
    omega

/-- **Equation (1.11):** Exact bit-cell prefix containment `q ≤ prefixCutoff ℓ p`. -/
theorem prefix_contains_midpoint_iff {ℓ p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp2 : 2 < p) (hpq : p < q) :
    (Nat.ceil (Real.sqrt ((p * q : ℕ) : ℝ)) ≤ (p + q) / 2 ∧
      (p + q) / 2 ≤ Nat.ceil (Real.sqrt ((p * q : ℕ) : ℝ)) + scanWidth ℓ) ↔
      q ≤ prefixCutoff ℓ p := by
  have hlo := ceil_sqrt_le_midpoint hp hq hp2 hpq
  have hceil := ceil_sqrt_mul_prime hp hq hpq
  obtain ⟨h1, h2⟩ := sqrt_mul_prime_bounds hp hq hpq
  set s := Nat.sqrt (p * q)
  set a := (p + q) / 2
  set u := scanWidth ℓ + 1
  have hlhs : (Nat.ceil (Real.sqrt ((p * q : ℕ) : ℝ)) ≤ a ∧
      a ≤ Nat.ceil (Real.sqrt ((p * q : ℕ) : ℝ)) + scanWidth ℓ) ↔ a ≤ s + u := by
    constructor
    · intro ⟨_, hle⟩; rw [hceil] at hle; omega
    · intro hle; exact ⟨hlo, by rw [hceil]; omega⟩
  rw [hlhs]
  have hreal_iff : a ≤ s + u ↔ (a : ℝ) - Real.sqrt ((p * q : ℕ) : ℝ) < (u : ℝ) := by
    constructor
    · intro hle
      have hleR : (a : ℝ) ≤ (s : ℝ) + (u : ℝ) := by exact_mod_cast hle
      linarith
    · intro hlt
      have hltR : (a : ℝ) < ((s + u + 1 : ℕ) : ℝ) := by push_cast; linarith
      have hltN : a < s + u + 1 := by exact_mod_cast hltR
      omega
  rw [hreal_iff, midpoint_sub_sqrt_eq hp hq hp2 hpq]
  have hsqrt_le : Real.sqrt (p : ℝ) ≤ Real.sqrt (q : ℝ) :=
    Real.sqrt_le_sqrt (by exact_mod_cast le_of_lt hpq)
  have hdiff_nn : 0 ≤ Real.sqrt (q : ℝ) - Real.sqrt (p : ℝ) := sub_nonneg.mpr hsqrt_le
  have h2u_nn : (0 : ℝ) ≤ (2 * u : ℝ) := by positivity
  have hq_iff : (Real.sqrt (q : ℝ) - Real.sqrt (p : ℝ)) ^ 2 / 2 < (u : ℝ) ↔
      (q : ℝ) < ((p + 2 * u : ℕ) : ℝ) + Real.sqrt (((8 * u * p : ℕ) : ℝ)) := by
    have hq_sq : Real.sqrt (q : ℝ) ^ 2 = (q : ℝ) := Real.sq_sqrt (Nat.cast_nonneg q)
    have hp_sq : Real.sqrt (p : ℝ) ^ 2 = (p : ℝ) := Real.sq_sqrt (Nat.cast_nonneg p)
    have h2u_sq : Real.sqrt (2 * (u : ℝ)) ^ 2 = 2 * (u : ℝ) := Real.sq_sqrt (by positivity)
    have h8up : Real.sqrt ((8 * u * p : ℕ) : ℝ) =
        2 * Real.sqrt (p : ℝ) * Real.sqrt (2 * (u : ℝ)) := by
      have hcast : ((8 * u * p : ℕ) : ℝ) = (2 * Real.sqrt (p : ℝ) * Real.sqrt (2 * (u : ℝ))) ^ 2 := by
        push_cast; nlinarith
      rw [hcast, Real.sqrt_sq (by positivity)]
    rw [h8up]
    push_cast
    constructor
    · intro h
      have h1' : Real.sqrt (q : ℝ) - Real.sqrt (p : ℝ) < Real.sqrt (2 * (u : ℝ)) := by
        nlinarith [Real.sqrt_nonneg (2 * (u : ℝ))]
      have h2' : Real.sqrt (q : ℝ) < Real.sqrt (p : ℝ) + Real.sqrt (2 * (u : ℝ)) := by linarith
      nlinarith [Real.sqrt_nonneg (q : ℝ), Real.sqrt_nonneg (p : ℝ), Real.sqrt_nonneg (2 * (u : ℝ))]
    · intro h
      have hsum_sq : (Real.sqrt (p : ℝ) + Real.sqrt (2 * (u : ℝ))) ^ 2 =
          (p : ℝ) + 2 * (u : ℝ) + 2 * Real.sqrt (p : ℝ) * Real.sqrt (2 * (u : ℝ)) := by
        nlinarith
      have h2' : Real.sqrt (q : ℝ) < Real.sqrt (p : ℝ) + Real.sqrt (2 * (u : ℝ)) := by
        nlinarith [Real.sqrt_nonneg (q : ℝ), Real.sqrt_nonneg (p : ℝ), Real.sqrt_nonneg (2 * (u : ℝ))]
      have h1' : Real.sqrt (q : ℝ) - Real.sqrt (p : ℝ) < Real.sqrt (2 * (u : ℝ)) := by linarith
      nlinarith [Real.sqrt_nonneg (2 * (u : ℝ))]
  rw [hq_iff]
  have h8up_pos : 1 ≤ 8 * u * p := by
    have : 1 ≤ u := Nat.succ_pos _
    have : 1 ≤ p := hp.one_le
    nlinarith
  rw [nat_lt_add_sqrt_iff h8up_pos]
  rfl

/-- **Equation (5.1):** Ordinal prime-count characterization of `nthPrime (i + k) ≤ Q` for `1 ≤ k`. -/
theorem nthPrime_le_iff_primeCounting (i k Q : ℕ) (hk : 1 ≤ k) :
    nthPrime (i + k) ≤ Q ↔ k ≤ Nat.primeCounting Q - Nat.primeCounting (nthPrime i) := by
  unfold nthPrime
  have hinf := Nat.infinite_setOfPred_prime
  have hpi : Nat.primeCounting (Nat.nth Nat.Prime i) = i + 1 := by
    rw [Nat.primeCounting, Nat.primeCounting', Nat.count_succ,
      Nat.count_nth_of_infinite hinf i]
    simp [Nat.nth_mem_of_infinite hinf i]
  rw [hpi, Nat.primeCounting, Nat.primeCounting']
  have hiff : ∀ m N : ℕ, Nat.nth Nat.Prime m < N ↔ m < Nat.count Nat.Prime N := by
    intro m N
    constructor
    · intro hlt
      have hsucc : Nat.count Nat.Prime (Nat.nth Nat.Prime m + 1) ≤ Nat.count Nat.Prime N :=
        Nat.count_monotone Nat.Prime hlt
      rw [Nat.count_succ, Nat.count_nth_of_infinite hinf m] at hsucc
      simp only [Nat.nth_mem_of_infinite hinf m, ↓reduceIte] at hsucc
      omega
    · intro hlt
      by_contra hge
      push Not at hge
      have hle : Nat.count Nat.Prime N ≤ Nat.count Nat.Prime (Nat.nth Nat.Prime m) :=
        Nat.count_monotone Nat.Prime hge
      rw [Nat.count_nth_of_infinite hinf m] at hle
      omega
  have h1 : Nat.nth Nat.Prime (i + k) ≤ Q ↔ Nat.nth Nat.Prime (i + k) < Q + 1 := by omega
  rw [h1, hiff (i + k) (Q + 1)]
  omega

/-- **Complete unconditional proof of Release-1 Root 1 (`fermatStep_and_prefixCutoff_iff`).** -/
theorem fermatStep_and_prefixCutoff_iff_proved
    (ℓ p q : ℕ) (_hℓ : 4 ≤ ℓ) (hp : p.Prime) (hq : q.Prime)
    (hp2 : 2 < p) (hpq : p < q)
    (_hlo : 2 ^ (ℓ - 1) ≤ p * q) (_hhi : p * q < 2 ^ ℓ) :
    fermatStepCount p q = 1 + ⌊(Real.sqrt (q : ℝ) - Real.sqrt (p : ℝ)) ^ 2 / 4⌋₊ ∧
    (∀ t : ℕ, 1 ≤ t →
      (fermatStepCount p q ≤ t ↔ (q : ℝ) < (Real.sqrt (p : ℝ) + 2 * Real.sqrt (t : ℝ)) ^ 2)) ∧
    ((Nat.ceil (Real.sqrt ((p * q : ℕ) : ℝ)) ≤ (p + q) / 2 ∧
      (p + q) / 2 ≤ Nat.ceil (Real.sqrt ((p * q : ℕ) : ℝ)) + scanWidth ℓ) ↔
      q ≤ prefixCutoff ℓ p) ∧
    (∀ i k : ℕ, 1 ≤ k → p = nthPrime i → q = nthPrime (i + k) →
      (q ≤ prefixCutoff ℓ p ↔ k ≤ Nat.primeCounting (prefixCutoff ℓ p) - Nat.primeCounting p)) := by
  refine ⟨fermatStepCount_eq hp hq hp2 hpq, ?_, prefix_contains_midpoint_iff hp hq hp2 hpq, ?_⟩
  · intro t ht
    exact fermatStepCount_le_iff hp hq hp2 hpq ht
  · intro i k hk hp_eq hq_eq
    rw [hq_eq, hp_eq]
    exact nthPrime_le_iff_primeCounting i k (prefixCutoff ℓ (nthPrime i)) hk

end FermatRank
