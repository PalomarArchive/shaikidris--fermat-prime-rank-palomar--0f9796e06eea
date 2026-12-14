module
public import CompleteShiftProgression
@[expose] public section

/-!
# Two complete-cover conclusions with a common radius and budget
-/

namespace PrimeShifts
open Finset Real

/-- The finite input from (2.5) concerns all reduced classes at real
endpoints in [X,2X]. The error E must work for the chosen modulus w.
The same budget works for every Y in [mw,X]. -/
theorem complete_real_block_from_progression (X Y B E ρ : ℝ) (m w : ℕ)
    (hX : 2 ≤ X) (hm : 0 < m) (hw : 0 < w) (hwX : w ≤ ⌊X⌋₊)
    (hR : X ≤ ((m*w:ℕ):ℝ)^2)
    (hY : ((m*w:ℕ):ℝ) ≤ Y) (hYX : Y ≤ X)
    (hE : 0 ≤ E) (hρ : 0 < ρ)
    (herr : ∀ n : ℕ, n.Coprime w → ∀ z : ℝ, X ≤ z → z ≤ 2*X →
      |(primeClassPrefix w n ⌊z⌋₊:ℝ) - progressionMain w B z| ≤ E)
    (habsorb : 2*(E + 1/log 2/w.totient)+1 ≤
      (1/log (2*X)/w.totient - ρ) * ((m*w:ℕ):ℝ)) :
    ∃ H : Finset ℤ, AdmissibleShifts ((m*w:ℕ):ℝ) H ∧
      H.card ≤ ⌈2 * log (4*((m*w:ℕ)+1:ℝ)) / (ρ*w)⌉₊ ∧
      (∀ n ∈ Ioc ⌊X⌋₊ ⌊X+Y⌋₊, n.Coprime w →
        ∃ h ∈ H, ∃ q ∈ primesInBlock X Y, (n:ℤ)+h = q) ∧
      coveredPrimesInBlock X Y H = primesInBlock X Y := by
  let l := ⌊X⌋₊
  let r := ⌊X+Y⌋₊
  have hX0 : 0 ≤ X := by linarith
  have hY0 : 0 ≤ Y := (Nat.cast_nonneg _).trans hY
  have hl : (2:ℝ) ≤ l := by exact_mod_cast (Nat.le_floor (by simpa using hX) : 2 ≤ l)
  have hr : (r:ℝ) ≤ 2*X := (Nat.floor_le (add_nonneg hX0 hY0)).trans (by linarith)
  have hwidth : m*w ≤ r-l := by
    have h : l + m*w ≤ r := by
      apply Nat.le_floor
      rw [Nat.cast_add]
      exact add_le_add (Nat.floor_le hX0) hY
    omega
  have hsize : r-l ≤ 4*(m*w)^2 := by
    have h : (r:ℝ) ≤ 4 * ((m*w:ℕ):ℝ)^2 := by linarith
    exact (Nat.sub_le _ _).trans (by exact_mod_cast h)
  have hslope (u v : ℕ) (hu : l ≤ u) (huv : u ≤ v) (hv : v ≤ r) :
      1 / log (2*X) / w.totient * ((v-u:ℕ):ℝ) ≤
        progressionMain w B v - progressionMain w B u := by
    have he := (progressionMain_bounds w B X u v
      (hl.trans (Nat.cast_le.mpr hu)) (Nat.cast_le.mpr huv)
      ((Nat.cast_le.mpr hv).trans hr)).1
    rw [Nat.cast_sub huv]
    convert he using 1
    ring
  have hlog : 0 < log 2 := log_pos (by norm_num)
  obtain ⟨H,hH,hk,hcov⟩ := complete_cover_of_endpoint_error l r m w ρ
    (1/log (2*X)/w.totient) (E+1/log 2/w.totient) (fun u => progressionMain w B u)
    hm hw hρ (by positivity) hwidth hsize hslope
    (fun n _ hn x hx => progressionMain_floor_endpoint X B E w n x hX
      (mem_Icc.mp hx).1 ((Nat.cast_le.mpr (mem_Icc.mp hx).2).trans hr) (herr n hn))
    habsorb
  refine ⟨H,hH,hk,hcov,Subset.antisymm (filter_subset _ _) ?_⟩
  intro p hp
  obtain ⟨hi,hprime⟩ := mem_filter.mp hp
  have hwp : w < p := hwX.trans_lt (mem_Ioc.mp hi).1
  have hcop := hprime.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hw hwp)
  exact mem_filter.mpr ⟨hp,hcov p hi hcop⟩

end PrimeShifts
