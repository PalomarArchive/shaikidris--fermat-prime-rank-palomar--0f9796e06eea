module
public import FermatRank.ExactStep
public import Mathlib.Data.Finset.Prod
@[expose] public section

/-!
# The finite Fermat tail at prescribed prime rank

Long starts inject into rank classes and slots in the square-root coordinate.
The partner of a start may be outside the prescribed block.
-/

namespace FermatRank

open Finset


/-- The prime-count endpoints select exactly the actual prime starts. -/
theorem mem_primeStartIndices_iff {X : ℝ} (hX : 0 ≤ X) (i : ℕ) :
    i ∈ primeStartIndices X ↔ X < (nthPrime i : ℝ) ∧ (nthPrime i : ℝ) ≤ 2 * X := by
  have hbefore (x : ℝ) (hx : 0 ≤ x) :
      Nat.primeCounting ⌊x⌋₊ ≤ i ↔ x < (nthPrime i : ℝ) := by
    unfold Nat.primeCounting Nat.primeCounting' nthPrime
    rw [Nat.count_le_iff_le_nth Nat.infinite_setOfPred_prime]
    exact Nat.lt_iff_add_one_le.symm.trans (Nat.floor_lt hx)
  have hupper : i < Nat.primeCounting ⌊2 * X⌋₊ ↔ (nthPrime i : ℝ) ≤ 2 * X := calc
    _ ↔ ¬ Nat.primeCounting ⌊2 * X⌋₊ ≤ i := not_le.symm
    _ ↔ ¬ 2 * X < (nthPrime i : ℝ) := not_congr (hbefore (2 * X) (by positivity))
    _ ↔ _ := not_lt
  simp only [primeStartIndices, mem_Ico, hbefore X hX, hupper]

/-- The actual prime starts whose exact Fermat step count exceeds the budget. -/
noncomputable def fermatTailStarts (X : ℝ) (k t : ℕ) : Finset ℕ :=
  (primeStartIndices X).filter (fun i => t < fermatStepCount (nthPrime i) (nthPrime (i + k)))

/-- Fermat Proposition 1 at positive prime-rank separation and positive
integer budget, including starts whose partner exceeds `2X`. -/
theorem card_fermatTailStarts_le (X : ℝ) (k t : ℕ) (hX : 2 < X) (hk : 1 ≤ k) (ht : 1 ≤ t) :
    (fermatTailStarts X k t).card ≤
      min (Nat.primeCounting ⌊2 * X⌋₊ - Nat.primeCounting ⌊X⌋₊)
        (k * ⌈(Real.sqrt (2 * X) - Real.sqrt X) / (2 * Real.sqrt (t : ℝ))⌉₊) := by
  let tail := fermatTailStarts X k t
  let step := 2 * Real.sqrt (t : ℝ)
  let z := (Real.sqrt (2 * X) - Real.sqrt X) / step
  let coord := fun i : ℕ => (Real.sqrt (2 * X) - Real.sqrt (nthPrime i : ℝ)) / step
  let slot := fun i : ℕ => (i % k, ⌊coord i⌋₊)
  have hX0 : 0 ≤ X := by linarith
  have htpos : 0 < (t : ℝ) := Nat.cast_pos.mpr (by omega)
  have hstep : 0 < step := mul_pos (by norm_num) (Real.sqrt_pos.mpr htpos)
  have hmono : StrictMono nthPrime := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hstart {i : ℕ} (hi : i ∈ tail) :
      X < (nthPrime i : ℝ) ∧ (nthPrime i : ℝ) ≤ 2 * X :=
    (mem_primeStartIndices_iff hX0 i).mp (mem_filter.mp hi).1
  have hcoord {i : ℕ} (hi : i ∈ tail) : 0 ≤ coord i ∧ coord i < z := by
    obtain ⟨hleft, hright⟩ := hstart hi
    have hl := Real.sqrt_lt_sqrt hX0 hleft
    have hr := Real.sqrt_le_sqrt hright
    exact ⟨div_nonneg (sub_nonneg.mpr hr) hstep.le,
      div_lt_div_of_pos_right (by linarith) hstep⟩
  have hspan {i : ℕ} (hi : i ∈ tail) :
      Real.sqrt (nthPrime i : ℝ) + step ≤ Real.sqrt (nthPrime (i + k) : ℝ) := by
    have hnt : t < fermatStepCount (nthPrime i) (nthPrime (i + k)) := (mem_filter.mp hi).2
    have hpi : (nthPrime i).Prime := Nat.prime_nth_prime _
    have hqi : (nthPrime (i + k)).Prime := Nat.prime_nth_prime _
    have hiTwo : 2 < nthPrime i := by
      exact_mod_cast hX.trans (hstart hi).1
    have hlt : nthPrime i < nthPrime (i + k) := hmono (by omega)
    have hsq : (Real.sqrt (nthPrime i : ℝ) + step)^2 ≤ (nthPrime (i + k) : ℝ) := by
      exact le_of_not_gt (fun hfalse =>
        hnt.not_ge ((fermatStepCount_le_iff hpi hqi hiTwo hlt ht).2 hfalse))
    calc
      _ = Real.sqrt ((Real.sqrt (nthPrime i : ℝ) + step)^2) := by
        rw [Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) hstep.le)]
      _ ≤ _ := Real.sqrt_le_sqrt hsq
  have hdistinct {i j : ℕ} (hi : i ∈ tail) (hj : j ∈ tail) (hij : i < j) : slot i ≠ slot j := by
    intro heq
    have hm : i % k = j % k := congrArg Prod.fst heq
    have hiMod := Nat.mod_add_div i k
    have hjMod := Nat.mod_add_div j k
    have hquot : i / k < j / k := by
      by_contra! hquot
      have hprod := Nat.mul_le_mul_left k hquot
      omega
    have hgap : i + k ≤ j := by
      have hprod := Nat.mul_le_mul_left k (Nat.succ_le_of_lt hquot)
      rw [Nat.mul_succ] at hprod
      omega
    have hprime : (nthPrime (i + k) : ℝ) ≤ nthPrime j := by exact_mod_cast hmono.monotone hgap
    have hsep := (hspan hi).trans (Real.sqrt_le_sqrt hprime)
    have hslots : coord j + 1 ≤ coord i := by
      apply (le_div_iff₀ hstep).2
      change ((Real.sqrt (2 * X) - Real.sqrt (nthPrime j : ℝ)) / step + 1) * step ≤
        Real.sqrt (2 * X) - Real.sqrt (nthPrime i : ℝ)
      rw [add_mul, div_mul_cancel₀ _ hstep.ne', one_mul]
      linarith
    have hfst : ⌊coord i⌋₊ = ⌊coord j⌋₊ := congrArg Prod.snd heq
    have hiFloor := Nat.lt_floor_add_one (coord i)
    have hjFloor := Nat.floor_le (hcoord hj).1
    rw [hfst] at hiFloor
    linarith
  have hinj : tail.card ≤ ((range k) ×ˢ (range ⌈z⌉₊)).card := by
    apply card_le_card_of_injOn slot
    · intro i hi
      change slot i ∈ (range k) ×ˢ (range ⌈z⌉₊)
      exact mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by omega)),
        mem_range.mpr ((Nat.floor_lt (hcoord hi).1).mpr ((hcoord hi).2.trans_le (Nat.le_ceil z)))⟩
    · intro i hi j hj heq
      rcases lt_trichotomy i j with hij | he | hji
      · exact False.elim (hdistinct hi hj hij heq)
      · exact he
      · exact False.elim (hdistinct hj hi hji heq.symm)
  apply le_min
  · simpa only [fermatTailStarts, primeStartIndices, Nat.card_Ico] using
      card_filter_le (primeStartIndices X) (fun i => t < fermatStepCount (nthPrime i) (nthPrime (i + k)))
  · simpa only [card_product, card_range, tail, z, step] using hinj

end FermatRank
