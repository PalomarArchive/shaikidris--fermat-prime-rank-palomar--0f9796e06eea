module
public import FermatRestartSpanBrackets
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
@[expose] public section

/-! # The actual moving bad windows and their finite covering bound -/

namespace FermatRank

open Finset MeasureTheory
open scoped Classical ENNReal




/-- Membership is the literal failed prediction, at a prime in the
specified window and a single admissible coefficient. -/
theorem mem_fermatMovingBadWindows_iff {X H S x : ℝ} (hX : 0 ≤ X) (hH : H ≤ X) :
    x ∈ fermatMovingBadWindows X H S ↔ x ∈ Set.Icc X (2*X) ∧
      ∃ i : ℕ, ∃ c : ℝ, x < (nthPrime i : ℝ) ∧ (nthPrime i : ℝ) ≤ x+H ∧
        fermatRestartAdmissible S i c ∧ ¬fermatPredictionHit i c := by
  constructor
  · rintro ⟨hx, p, hp, hl, hr⟩
    obtain ⟨_, i, hi, c, hc, hm⟩ := mem_filter.mp hp
    exact ⟨hx, i, c, by rw [hi]; exact hl, by rw [hi]; exact hr, hc, hm⟩
  · rintro ⟨hx, i, c, hl, hr, hc, hm⟩
    refine ⟨hx, nthPrime i, mem_filter.mpr ⟨mem_Ioc.mpr ⟨?_, ?_⟩, i, rfl, c, hc, hm⟩, hl, hr⟩
    · exact (Nat.floor_lt hX).2 (hx.1.trans_lt hl)
    · exact Nat.le_floor (hr.trans (by linarith [hx.2]))

/-- The finite prime-start description makes the real bad-window set a
measurable union of the exact intervals `[p-H,p)` clipped at the origin block. -/
theorem measurableSet_fermatMovingBadWindows (X H S : ℝ) :
    MeasurableSet (fermatMovingBadWindows X H S) := by
  have heq : fermatMovingBadWindows X H S =
      Set.Icc X (2*X) ∩ ⋃ p ∈ fermatMovingBadPrimeStarts X S, Set.Ico ((p : ℝ)-H) p := by
    ext x
    constructor
    · rintro ⟨hx, p, hp, hl, hr⟩
      exact ⟨hx, Set.mem_iUnion₂.mpr ⟨p, hp, by constructor <;> linarith⟩⟩
    · rintro ⟨hx, hu⟩
      obtain ⟨p, hp, hi⟩ := Set.mem_iUnion₂.mp hu
      exact ⟨hx, p, hp, hi.2, by linarith [hi.1]⟩
  rw [heq]
  exact measurableSet_Icc.inter (MeasurableSet.biUnion
    (fermatMovingBadPrimeStarts X S).countable_toSet (fun _ _ => measurableSet_Ico))

/-- At a nonnegative origin block the natural finite count is exactly the
number of integer points of the real bad-window set. -/
theorem ncard_int_fermatMovingBadWindows {X H S : ℝ} (hX : 0 ≤ X) :
    ({z : ℤ | (z : ℝ) ∈ fermatMovingBadWindows X H S}).ncard =
      (fermatMovingBadIntegerWindows X H S).card := by
  let T := fermatMovingBadIntegerWindows X H S
  have heq : {z : ℤ | (z : ℝ) ∈ fermatMovingBadWindows X H S} =
      ((T.map Nat.castEmbedding : Finset ℤ) : Set ℤ) := by
    ext z
    constructor
    · intro hz
      have hz0 : (0 : ℤ) ≤ z := by
        exact_mod_cast hX.trans (show X ≤ (z : ℝ) from hz.1.1)
      have hzN : (z.toNat : ℤ) = z := Int.toNat_of_nonneg hz0
      have hzR : (z.toNat : ℝ) = (z : ℝ) := by exact_mod_cast hzN
      change z ∈ T.map Nat.castEmbedding
      refine mem_map.mpr ⟨z.toNat, mem_filter.mpr ⟨mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩, hzN⟩
      · exact Nat.ceil_le.mpr (by rw [hzR]; exact hz.1.1)
      · exact Nat.le_floor (by rw [hzR]; exact hz.1.2)
      · change (z : ℝ) ∈ fermatMovingBadWindows X H S at hz
        simpa only [hzR] using hz
    · intro hz
      change z ∈ T.map Nat.castEmbedding at hz
      obtain ⟨n, hn, rfl⟩ := mem_map.mp hz
      simpa using (mem_filter.mp hn).2
  rw [heq, Set.ncard_coe_finset, card_map]

/-- If every actual failing prime belongs to one of a finite collection
of integer blocks of width `w`, each such block covers at most `H+w`
real origins and at most `ceil H+w` integer origins. -/
theorem fermatMovingBadWindows_measure_add_card_le_cover {X H S : ℝ} (hH : 0 ≤ H)
    (w : ℕ) (hw : 0 < w) (B : Finset ℕ)
    (cover : ∀ p ∈ fermatMovingBadPrimeStarts X S, p/w ∈ B) :
    (volume (fermatMovingBadWindows X H S)).toReal +
      (fermatMovingBadIntegerWindows X H S).card ≤ (B.card : ℝ) * (2*H+2*w+1) := by
  let intervals (b : ℕ) : Set ℝ := Set.Ico ((b*w : ℕ)-H) ((b+1)*w : ℕ)
  let integers (b : ℕ) := Ico (b*w - ⌈H⌉₊) ((b+1)*w)
  have hV : volume (fermatMovingBadWindows X H S) ≤ ENNReal.ofReal ((B.card : ℝ)*(H+w)) := by
    have hsub : fermatMovingBadWindows X H S ⊆ ⋃ b ∈ B, intervals b := by
      rintro x ⟨_, p, hp, hl, hr⟩
      have hpl : p/w*w ≤ p := Nat.div_mul_le_self p w
      have hpr : p < (p/w+1)*w := (Nat.div_lt_iff_lt_mul hw).1 (Nat.lt_succ_self _)
      have hplR : (p/w*w : ℕ) ≤ (p : ℝ) := by exact_mod_cast hpl
      have hprR : (p : ℝ) < ((p/w+1)*w : ℕ) := by exact_mod_cast hpr
      exact Set.mem_iUnion₂.mpr ⟨p/w, cover p hp, ⟨by linarith, hl.trans hprR⟩⟩
    refine (measure_mono hsub).trans ((measure_biUnion_finset_le B _).trans_eq ?_)
    have heq (b : ℕ) : volume (intervals b) = ENNReal.ofReal (H+w) := by
      dsimp only [intervals]
      rw [Real.volume_Ico]
      push_cast
      congr 1
      ring
    simp only [heq, sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  have hVr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hV
  rw [ENNReal.toReal_ofReal (by positivity)] at hVr
  have hI : ((fermatMovingBadIntegerWindows X H S).card : ℝ) ≤ (B.card : ℝ)*(H+w+1) := by
    have hsub : fermatMovingBadIntegerWindows X H S ⊆ B.biUnion integers := by
      intro n hn
      obtain ⟨_, _, p, hp, hl, hr⟩ := mem_filter.mp hn
      have hpl : p/w*w ≤ p := Nat.div_mul_le_self p w
      have hpr : p < (p/w+1)*w := (Nat.div_lt_iff_lt_mul hw).1 (Nat.lt_succ_self _)
      refine mem_biUnion.mpr ⟨p/w, cover p hp, mem_Ico.mpr ⟨?_, ?_⟩⟩
      · have hr' : (p : ℝ) ≤ ((n+⌈H⌉₊ : ℕ) : ℝ) := hr.trans (by
          rw [Nat.cast_add]
          exact add_le_add le_rfl (Nat.le_ceil H))
        have hnat : p ≤ n+⌈H⌉₊ := by exact_mod_cast hr'
        exact Nat.sub_le_iff_le_add.mpr (hpl.trans hnat)
      · exact (Nat.cast_lt.mp hl).trans hpr
    have hnat : (fermatMovingBadIntegerWindows X H S).card ≤ B.card * (w+⌈H⌉₊) := calc
      _ ≤ (B.biUnion integers).card := card_le_card hsub
      _ ≤ ∑ b ∈ B, (integers b).card := card_biUnion_le
      _ ≤ ∑ _b ∈ B, (w+⌈H⌉₊) := by
        apply sum_le_sum
        intro b _
        dsimp only [integers]
        rw [Nat.card_Ico, Nat.add_mul, Nat.one_mul]
        omega
      _ = _ := by simp only [sum_const, smul_eq_mul]
    calc
      _ ≤ (B.card : ℝ) * ((w : ℝ)+⌈H⌉₊) := by exact_mod_cast hnat
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [Nat.ceil_lt_add_one hH]) (Nat.cast_nonneg _)
  exact (add_le_add hVr hI).trans_eq (by ring)

end FermatRank
