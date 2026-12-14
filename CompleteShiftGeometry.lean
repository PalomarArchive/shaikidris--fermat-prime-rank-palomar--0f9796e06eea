module
public import CompleteTwoRates
@[expose] public section

/-!
# Signed shifts for coprime sources

All endpoint counts use half-open intervals. The two edge sets may overlap.
The only prime-count premise is a lower bound on the number of targets
congruent to the given source within the truncated radius.
-/

namespace PrimeShifts
open Finset Real

/-- The allowed positive and negative multiples of the modulus. -/
def completeShiftPool (m w : ℕ) : Finset ℤ :=
  ((Icc (-(m : ℤ)) m).erase 0).image (fun j => j*(w:ℤ))

private theorem completePool_properties (m w : ℕ) (hm : 0 < m) (hw : 0 < w) :
    0 < (completeShiftPool m w).card ∧ (completeShiftPool m w).card ≤ 2*m ∧
    AdmissibleShifts ((m*w:ℕ):ℝ) (completeShiftPool m w) := by
  have h0 : (0:ℤ) ∈ Icc (-(m:ℤ)) m := mem_Icc.mpr ⟨by omega,by omega⟩
  refine ⟨card_pos.mpr ?_, card_image_le.trans ?_, ?_⟩
  · exact ⟨_,mem_image_of_mem _ (mem_erase.mpr
      ⟨one_ne_zero,mem_Icc.mpr ⟨by omega,by omega⟩⟩)⟩
  · rw [card_erase_of_mem h0, Int.card_Icc]
    omega
  · intro h hh
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hh
    obtain ⟨hj0,hj⟩ := mem_erase.mp hj
    have he : |j| ≤ (m:ℤ) := abs_le.mpr (mem_Icc.mp hj)
    refine ⟨mul_ne_zero hj0 (by positivity),?_⟩
    have hb := mul_le_mul_of_nonneg_right he (show 0 ≤ (w:ℤ) by positivity)
    have hb' : |j*(w:ℤ)| ≤ (m:ℤ)*w := by
      rw [abs_mul, abs_of_nonneg (show 0 ≤ (w:ℤ) by positivity)]
      exact hb
    simpa only [Int.cast_abs,Int.cast_mul,Int.cast_natCast,Nat.cast_mul] using
      (Int.cast_le (R := ℝ)).mpr hb'

/-- All prime targets in the truncated window in the source class.
The source itself has yet to be removed. -/
def completeTargets (l r R w n : ℕ) : Finset ℕ :=
  (Ioc (max l (n-R)) (min r (n+R))).filter
    (fun q => q.Prime ∧ (w:ℤ) ∣ (q:ℤ) - n)

/-- Sources sent to another prime of the same block by a given shift. -/
def completeHits (A : Finset ℕ) (l r : ℕ) (h : ℤ) : Finset ℕ :=
  A.filter fun n => ∃ q ∈ (Ioc l r).filter Nat.Prime, (n:ℤ)+h = q

private theorem completeTargets_inject (A : Finset ℕ) (l r m w n : ℕ)
    (hw : 0 < w) (hn : n ∈ A) :
    (completeTargets l r (m*w) w n).card ≤
      ((completeShiftPool m w).filter (fun h => n ∈ completeHits A l r h)).card + 1 := by
  let T := completeTargets l r (m*w) w n
  have hle : (T.erase n).card ≤
      ((completeShiftPool m w).filter (fun h => n ∈ completeHits A l r h)).card := by
    apply card_le_card_of_injOn (fun q : ℕ => (q:ℤ) - n)
    · intro q hq
      obtain ⟨hne,hq⟩ := mem_erase.mp hq
      obtain ⟨hi,hp,hmod⟩ := mem_filter.mp hq
      obtain ⟨hl,hr⟩ := mem_Ioc.mp hi
      refine mem_filter.mpr ⟨?_,mem_filter.mpr
        ⟨hn,q,mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,hp⟩,by dsimp; omega⟩⟩
      obtain ⟨j,hj⟩ := hmod
      have he : j * (w:ℤ) = (q:ℤ)-n := by rw [mul_comm]; exact hj.symm
      have hh : |(q:ℤ)-n| ≤ (m:ℤ)*w := by
        rw [← Nat.cast_mul, abs_le]
        constructor <;> omega
      rw [← he,abs_mul,abs_of_nonneg (show 0 ≤ (w:ℤ) by positivity)] at hh
      have hm := le_of_mul_le_mul_right hh (show 0 < (w:ℤ) by positivity)
      have hj0 : j ≠ 0 := by intro h; rw [h,zero_mul] at he; omega
      exact mem_image.mpr ⟨j,mem_erase.mpr ⟨hj0,mem_Icc.mpr (abs_le.mp hm)⟩,he⟩
    · intro a _ b _ he
      dsimp at he
      omega
  have hT : T.card ≤ (T.erase n).card + 1 := by
    by_cases ht : n ∈ T
    · rw [card_erase_of_mem ht]; omega
    · rw [erase_eq_of_notMem ht]; omega
  exact hT.trans (Nat.add_le_add_right hle _)

/-- Both boundaries together use at most 2R integer positions. -/
theorem complete_edge_card (l r R : ℕ) :
    (Ioc l (l+R) ∪ Ioc (r-R) r).card ≤ 2*R := by
  refine (card_union_le _ _).trans ?_
  rw [Nat.card_Ioc, Nat.card_Ioc]
  omega


/-- Uniform in the endpoint r, including the shortest block r-l = R.
The slope ρ is a per-integer lower density in the source class. -/
theorem complete_cover_of_truncated_counts (l r m w k : ℕ) (ρ : ℝ)
    (hm : 0 < m) (hw : 0 < w) (hρ : 0 < ρ)
    (hwidth : m*w ≤ r-l) (hsize : r-l ≤ 4*(m*w)^2)
    (hk : 2 * log (4*((m*w:ℕ)+1:ℝ)) / (ρ*w) ≤ (k:ℝ))
    (hsupply : ∀ n ∈ Ioc l r, n.Coprime w →
      1 + ρ * ((min r (n+m*w) - max l (n-m*w) : ℕ) : ℝ) ≤
        (completeTargets l r (m*w) w n).card) :
    ∃ H : Finset ℤ, AdmissibleShifts ((m*w:ℕ):ℝ) H ∧ H.card ≤ k ∧
      ∀ n ∈ Ioc l r, n.Coprime w →
        ∃ h ∈ H, ∃ q ∈ (Ioc l r).filter Nat.Prime, (n:ℤ)+h = q := by
  let R := m*w
  let J := completeShiftPool m w
  let A := (Ioc l r).filter (fun n => n.Coprime w)
  let B := Ioc l (l+R) ∪ Ioc (r-R) r
  obtain ⟨hJ,hcard,hpool⟩ := completePool_properties m w hm hw
  have hmass (n : ℕ) (hn : n ∈ A) (d : ℕ)
      (hd : d ≤ min r (n+R) - max l (n-R)) :
      ρ * d ≤ ((J.filter fun h => n ∈ completeHits A l r h).card : ℝ) := by
    have h := hsupply n (mem_filter.mp hn).1 (mem_filter.mp hn).2
    have hi := (Nat.cast_le (α := ℝ)).mpr (completeTargets_inject A l r m w n hw hn)
    rw [Nat.cast_add,Nat.cast_one] at hi
    apply le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hd) hρ.le)
    unfold J R
    linarith only [hi,h]
  have hmJ : (J.card:ℝ) ≤ 2 * (m:ℝ) := by exact_mod_cast hcard
  have hall (n : ℕ) (hn : n ∈ A) : (J.card:ℝ) * (ρ*w/2) ≤
      ((J.filter fun h => n ∈ completeHits A l r h).card : ℝ) := by
    have hi := mem_Ioc.mp (mem_filter.mp hn).1
    have hd : R ≤ min r (n+R) - max l (n-R) := by unfold R; omega
    refine le_trans ?_ (hmass n hn R hd)
    unfold R
    rw [Nat.cast_mul]
    linarith only [mul_le_mul_of_nonneg_right hmJ (show 0 ≤ ρ*w by positivity)]
  have hinner (n : ℕ) (hn : n ∈ A) (hb : n ∉ B) :
      (J.card:ℝ) * (ρ*w) ≤ ((J.filter fun h => n ∈ completeHits A l r h).card : ℝ) := by
    have hi := mem_Ioc.mp (mem_filter.mp hn).1
    simp only [B,mem_union,mem_Ioc] at hb
    have hd : 2*R ≤ min r (n+R) - max l (n-R) := by omega
    refine le_trans ?_ (hmass n hn (2*R) hd)
    unfold R
    push_cast
    linarith only [mul_le_mul_of_nonneg_right hmJ (show 0 ≤ ρ*w by positivity)]
  have hAc : A.card ≤ 4*R^2 := (card_filter_le _ _).trans (by rw [Nat.card_Ioc]; exact hsize)
  have hb := two_rate_budget A.card B.card R (ρ*w) k (by positivity) (by positivity)
    (by positivity) (by positivity) (by exact_mod_cast hAc)
    (by exact_mod_cast complete_edge_card l r R) hk
  obtain ⟨H,hH,hk',hcover⟩ := exists_full_list_two_rates A B J (completeHits A l r)
    k (ρ*w) hJ hall hinner hb
  refine ⟨H,fun h hh => hpool h (hH hh),hk',?_⟩
  intro n hn hnw
  obtain ⟨h,hh,hq⟩ := hcover n (mem_filter.mpr ⟨hn,hnw⟩)
  exact ⟨h,hh,(mem_filter.mp hq).2⟩

end PrimeShifts
