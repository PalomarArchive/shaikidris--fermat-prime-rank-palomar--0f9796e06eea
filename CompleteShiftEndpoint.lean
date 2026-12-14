module
public import CompleteShiftGeometry
@[expose] public section

/-!
# From a progression endpoint estimate to a complete signed list

Use the same absolute error E at both endpoints, including the source
class at the very edge of the block. A unit of mass pays for excluding
the source prime itself.
-/

namespace PrimeShifts
open Finset Real

/-- Number of primes at most t congruent to n modulo w. -/
def primeClassPrefix (w n t : ℕ) : ℕ :=
  ((Iic t).filter (fun q : ℕ => q.Prime ∧ (w:ℤ) ∣ (q:ℤ) - n)).card

private theorem primeClassPrefix_split (w n u v : ℕ) (huv : u ≤ v) :
    primeClassPrefix w n u +
      ((Ioc u v).filter (fun q : ℕ => q.Prime ∧ (w:ℤ) ∣ (q:ℤ) - n)).card =
        primeClassPrefix w n v := by
  let f (q : ℕ) := q.Prime ∧ (w:ℤ) ∣ (q:ℤ) - n
  have hd : Disjoint ((Iic u).filter f) ((Ioc u v).filter f) := by
    rw [disjoint_left]
    intro q hq hq'
    exact (not_lt_of_ge (mem_Iic.mp (mem_filter.mp hq).1))
      (mem_Ioc.mp (mem_filter.mp hq').1).1
  unfold primeClassPrefix
  rw [← card_union_of_disjoint hd, ← filter_union, Iic_union_Ioc_eq_Iic huv]

/-- Difference two endpoint estimates as in (2.5). For a main term with
slope at least t, the admissible lower density is any positive ρ with
(t-ρ)R ≥ 2E+1. The budget is independent of the chosen block length. -/
theorem complete_cover_of_endpoint_error (l r m w : ℕ) (ρ t E : ℝ) (F : ℕ → ℝ)
    (hm : 0 < m) (hw : 0 < w) (hρ : 0 < ρ) (hE : 0 ≤ E)
    (hwidth : m*w ≤ r-l) (hsize : r-l ≤ 4*(m*w)^2)
    (hslope : ∀ u v : ℕ, l ≤ u → u ≤ v → v ≤ r → t * ((v-u:ℕ):ℝ) ≤ F v - F u)
    (herr : ∀ n ∈ Ioc l r, n.Coprime w → ∀ x ∈ Icc l r,
      |(primeClassPrefix w n x:ℝ) - F x| ≤ E)
    (habsorb : 2*E + 1 ≤ (t-ρ) * ((m*w:ℕ):ℝ)) :
    ∃ H : Finset ℤ, AdmissibleShifts ((m*w:ℕ):ℝ) H ∧
      H.card ≤ ⌈2 * log (4*((m*w:ℕ)+1:ℝ)) / (ρ*w)⌉₊ ∧
      ∀ n ∈ Ioc l r, n.Coprime w →
        ∃ h ∈ H, ∃ q ∈ (Ioc l r).filter Nat.Prime, (n:ℤ)+h = q := by
  apply complete_cover_of_truncated_counts l r m w _ ρ hm hw hρ hwidth hsize
    (Nat.le_ceil _)
  intro n hn hnw
  let u := max l (n-m*w)
  let v := min r (n+m*w)
  have hn' := mem_Ioc.mp hn
  have hu : l ≤ u := le_max_left _ _
  have hv : v ≤ r := min_le_left _ _
  have huv : u ≤ v := by unfold u v; omega
  have hspan : m*w ≤ v-u := by unfold u v; omega
  have ht : 0 ≤ t-ρ := (pos_of_mul_pos_left
    (lt_of_lt_of_le (show 0 < 2*E + 1 by positivity) habsorb) (by positivity)).le
  have hloss := habsorb.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hspan) ht)
  have hl := (abs_le.mp (herr n hn hnw u (mem_Icc.mpr ⟨hu,huv.trans hv⟩))).2
  have hr := (abs_le.mp (herr n hn hnw v (mem_Icc.mpr ⟨hu.trans huv,hv⟩))).1
  have he : (primeClassPrefix w n u:ℝ) + (completeTargets l r (m*w) w n).card =
      primeClassPrefix w n v := by
    rw [← Nat.cast_add]
    exact congrArg (Nat.cast : ℕ → ℝ) (primeClassPrefix_split w n u v huv)
  change 1 + ρ * ((v-u:ℕ):ℝ) ≤ _
  linarith only [he,hl,hr,hloss,hslope u v hu huv hv]

end PrimeShifts
