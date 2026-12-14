module
public import FermatPrimeSuccessorCount
@[expose] public section

/-!
# Charging long successor spans to prime-deficient starts

Integer starts in the first half of a long span use short forward intervals
inside that span. The rank cap bounds the overlap even for a variable rank.
-/

namespace FermatRank

open Finset

/-- The prime-deficient integer starts for the multiplicative window of
length `Y*n/(16*X)` on `(X,3X]`. -/
noncomputable def fermatDeficitStarts (X Y : ℝ) : Finset ℕ :=
  (Ioc ⌊X⌋₊ ⌊3 * X⌋₊).filter fun n =>
    (primeSuccessorCount n (Y * n / (16 * X)) : ℝ) ≤ Y / (128 * Real.log X)

private theorem nthPrime_le_iff_lt_primeCounting (i n : ℕ) :
    nthPrime i ≤ n ↔ i < Nat.primeCounting n := by
  have h : Nat.primeCounting n ≤ i ↔ n < nthPrime i := by
    unfold Nat.primeCounting Nat.primeCounting' nthPrime
    rw [Nat.count_le_iff_le_nth Nat.infinite_setOfPred_prime]
    exact Nat.lt_iff_add_one_le.symm
  simpa only [not_lt, not_le] using (not_congr h).symm

/-- Moving the left endpoint to the right and keeping the right endpoint
within the original interval can only decrease the prime count. -/
theorem primeSuccessorCount_le_of_window {p n : ℕ} {y z : ℝ}
    (hpn : p ≤ n) (hr : (n : ℝ) + z ≤ (p : ℝ) + y) :
    primeSuccessorCount n z ≤ primeSuccessorCount p y := by
  unfold primeSuccessorCount
  have hleft := Nat.monotone_primeCounting hpn
  have hright := Nat.monotone_primeCounting (Nat.floor_mono hr)
  omega

private theorem card_span_covering_le (starts : Finset ℕ) (rank : ℕ → ℕ) (K n : ℕ)
    (hcap : ∀ i ∈ starts, rank i ≤ K) :
    (starts.filter fun i => nthPrime i ≤ n ∧ n < nthPrime (i + rank i)).card ≤ K := by
  let R := Nat.primeCounting n
  have hsub : (starts.filter fun i => nthPrime i ≤ n ∧ n < nthPrime (i + rank i)) ⊆
      Ico (R - K) R := by
    intro i hi
    obtain ⟨his, hl, hr⟩ := mem_filter.mp hi
    have hlo : i < R := (nthPrime_le_iff_lt_primeCounting i n).1 hl
    have hhi : R ≤ i + rank i := not_lt.mp (fun h => hr.not_ge
      ((nthPrime_le_iff_lt_primeCounting (i + rank i) n).2 h))
    exact mem_Ico.mpr ⟨by have := hcap i his; omega, hlo⟩
  exact (card_le_card hsub).trans (by simp only [Nat.card_Ico]; omega)

/-- Charge an equal width of integer starts inside each chosen prime span.
Every charged integer start belongs to at most `K` of the spans. -/
theorem card_mul_width_le_of_span_charge (starts deficient : Finset ℕ)
    (rank : ℕ → ℕ) (K w : ℕ) (hcap : ∀ i ∈ starts, rank i ≤ K)
    (hcharge : ∀ i ∈ starts, ∀ n ∈ Ico (nthPrime i) (nthPrime i + w),
      n ∈ deficient ∧ n < nthPrime (i + rank i)) :
    starts.card * w ≤ K * deficient.card := by
  let window (i : ℕ) := Ico (nthPrime i) (nthPrime i + w)
  have count (n : ℕ) : (starts.filter fun i => n ∈ window i).card ≤ K := by
    have hsub : (starts.filter fun i => n ∈ window i) ⊆
        starts.filter fun i => nthPrime i ≤ n ∧ n < nthPrime (i + rank i) := by
      intro i hi
      obtain ⟨histart, hn⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨histart, (mem_Ico.mp hn).1, (hcharge i histart n hn).2⟩
    exact (card_le_card hsub).trans (card_span_covering_le starts rank K n hcap)
  calc
    starts.card * w = ∑ i ∈ starts, (window i).card := by simp [window, Nat.card_Ico]
    _ = ∑ i ∈ starts, ∑ n ∈ deficient, if n ∈ window i then (1 : ℕ) else 0 := by
      apply sum_congr rfl
      intro i hi
      rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
      congr 1
      ext n
      simp only [mem_filter]
      exact ⟨fun hn => ⟨(hcharge i hi n hn).1, hn⟩, And.right⟩
    _ = ∑ n ∈ deficient, (starts.filter fun i => n ∈ window i).card := by
      rw [sum_comm]
      apply sum_congr rfl
      intro n _
      rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
    _ ≤ ∑ _n ∈ deficient, K := sum_le_sum (fun n _ => count n)
    _ = _ := by rw [sum_const, smul_eq_mul, mul_comm]

/-- Each prime start with span longer than `Y` supplies `Y/2` deficient
integer starts, counted with multiplicity at most the rank cap. -/
theorem card_longSpan_mul_half_le_deficitStarts {X : ℝ} (hX : 1 < X) (Y K : ℕ)
    (hY : (Y : ℝ) ≤ X) (hK : (K : ℝ) ≤ (Y : ℝ) / (128 * Real.log X))
    (rank : ℕ → ℕ) (hcap : ∀ i ∈ primeStartIndices X, rank i ≤ K) :
    (((primeStartIndices X).filter fun i => (Y : ℝ) < primeSpan i (rank i)).card) * (Y / 2) ≤
      K * (fermatDeficitStarts X Y).card := by
  let starts := (primeStartIndices X).filter fun i => (Y : ℝ) < primeSpan i (rank i)
  let window (i : ℕ) := Ico (nthPrime i) (nthPrime i + Y / 2)
  let deficient := fermatDeficitStarts X Y
  have hx : 0 < X := by linarith
  have hs (i : ℕ) (hi : i ∈ starts) (n : ℕ) (hn : n ∈ window i) :
      n ∈ deficient ∧ nthPrime i ≤ n ∧ n < nthPrime (i + rank i) := by
    obtain ⟨hiS, hlong⟩ := mem_filter.mp hi
    obtain ⟨hp, hp2⟩ := (mem_primeStartIndices_iff hx.le i).1 hiS
    obtain ⟨hpn, hnEnd⟩ := mem_Ico.mp hn
    have hhalf : ((Y / 2 : ℕ) : ℝ) ≤ (Y : ℝ) / 2 := by
      apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).2
      exact_mod_cast (show Y / 2 * 2 ≤ Y by omega)
    have hnlo : X < (n : ℝ) := hp.trans_le (Nat.cast_le.mpr hpn)
    have hnhi : (n : ℝ) ≤ 3 * X := by
      have hnR : (n : ℝ) ≤ (nthPrime i : ℝ) + ((Y / 2 : ℕ) : ℝ) := by exact_mod_cast hnEnd.le
      linarith
    have hrad : (Y : ℝ) * n / (16 * X) ≤ Y / 2 := by
      apply (div_le_iff₀ (by positivity : (0 : ℝ) < 16 * X)).2
      nlinarith only [mul_le_mul_of_nonneg_left hnhi (Nat.cast_nonneg (α := ℝ) Y),
        mul_nonneg (Nat.cast_nonneg (α := ℝ) Y) hx.le]
    have hr : (n : ℝ) + (Y : ℝ) * n / (16 * X) ≤ (nthPrime i : ℝ) + Y := by
      have hnR : (n : ℝ) ≤ (nthPrime i : ℝ) + ((Y / 2 : ℕ) : ℝ) := by exact_mod_cast hnEnd.le
      linarith
    have hdef := primeSuccessorCount_le_of_window hpn hr
    have hcount : primeSuccessorCount (nthPrime i) Y < rank i := not_le.mp
      (fun h => hlong.not_ge ((primeSpan_le_iff_le_primeSuccessorCount i (rank i) (Nat.cast_nonneg Y)).2 h))
    have hbound : (primeSuccessorCount n ((Y : ℝ) * n / (16 * X)) : ℝ) ≤ (K : ℝ) :=
      Nat.cast_le.mpr ((hdef.trans hcount.le).trans (hcap i hiS))
    have hnext : n < nthPrime (i + rank i) := by
      have hnR : (n : ℝ) ≤ (nthPrime i : ℝ) + ((Y / 2 : ℕ) : ℝ) := by exact_mod_cast hnEnd.le
      change (Y : ℝ) < (nthPrime (i + rank i) : ℝ) - nthPrime i at hlong
      exact_mod_cast (show (n : ℝ) < (nthPrime (i + rank i) : ℝ) by linarith)
    refine ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨(Nat.floor_lt hx.le).2 hnlo, Nat.le_floor hnhi⟩,
      hbound.trans hK⟩, hpn, hnext⟩
  exact card_mul_width_le_of_span_charge starts deficient rank K (Y / 2)
    (fun i hi => hcap i (mem_filter.mp hi).1) (fun i hi n hn =>
      ⟨(hs i hi n hn).1, (hs i hi n hn).2.2⟩)

end FermatRank
