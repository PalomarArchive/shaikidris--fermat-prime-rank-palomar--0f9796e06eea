module
public import FermatSquareWindow
@[expose] public section
namespace FermatRank
open Finset

/-- Natural squares in the half-open integer window. -/
noncomputable def squareWindow (a h : ℕ) : Finset ℕ :=
  by classical exact (Finset.Ioc a (a+h)).filter (fun n => ∃ k : ℕ, k*k=n)

/-- The number of squares in a window is bounded by the change of integer
square root across the endpoints. -/
theorem square_window_card_le (a h : ℕ) :
    (squareWindow a h).card ≤ Nat.sqrt (a+h)-Nat.sqrt a := by
  classical
  apply le_trans (Finset.card_le_card_of_injOn Nat.sqrt (t := Finset.Ioc (Nat.sqrt a) (Nat.sqrt (a+h))) ?_ ?_) (by simp)
  · intro n hn
    have hn0 : n ∈ squareWindow a h := hn
    obtain ⟨hn, ⟨k,hk⟩⟩ := Finset.mem_filter.mp (by simpa only [squareWindow] using hn0)
    have hnsq : Nat.sqrt n * Nat.sqrt n = n := by
      rw [← hk, Nat.sqrt_eq]
    have hnrange := Finset.mem_Ioc.mp hn
    apply Finset.mem_Ioc.mpr
    constructor
    · by_contra hnle
      have hs := Nat.sqrt_le a
      have hle : Nat.sqrt n ≤ Nat.sqrt a := Nat.le_of_not_gt hnle
      have hm := Nat.mul_self_le_mul_self hle
      omega
    · exact Nat.sqrt_le_sqrt hnrange.2
  · intro n hn m hm heq
    have hn0 : n ∈ squareWindow a h := hn
    have hm0 : m ∈ squareWindow a h := hm
    obtain ⟨_, ⟨k,hk⟩⟩ := Finset.mem_filter.mp (by simpa only [squareWindow] using hn0)
    obtain ⟨_, ⟨j,hj⟩⟩ := Finset.mem_filter.mp (by simpa only [squareWindow] using hm0)
    have hn' : Nat.sqrt n * Nat.sqrt n = n := by rw [← hk, Nat.sqrt_eq]
    have hm' : Nat.sqrt m * Nat.sqrt m = m := by rw [← hj, Nat.sqrt_eq]
    rw [← hn', ← hm', heq]

/-- The number of square terms times `2*sqrt a` is bounded by the window
length plus a single endpoint contribution. -/
theorem square_window_count_bound (a h : ℕ) :
    (squareWindow a h).card*(2*Nat.sqrt a) ≤ h+2*Nat.sqrt a := by
  exact (Nat.mul_le_mul_right _ (square_window_card_le a h)).trans (square_root_window_bound a h)

#print axioms square_window_card_le
#print axioms square_window_count_bound
end FermatRank
