module
public import FermatContinuousSourceRoot
@[expose] public section
namespace FermatRank

/-- The integer square roots lying above a short interval occupy a short
range: each new square costs at least `2*sqrt a` in interval length. -/
theorem square_root_window_bound (a h : ℕ) :
    (Nat.sqrt (a+h)-Nat.sqrt a)*(2*Nat.sqrt a) ≤ h+2*Nat.sqrt a := by
  have hs := Nat.sqrt_le_add a
  have hk := Nat.sqrt_le' (a+h)
  have hle : Nat.sqrt a ≤ Nat.sqrt (a+h) := Nat.sqrt_le_sqrt (Nat.le_add_right a h)
  have hd : Nat.sqrt (a+h)-Nat.sqrt a + Nat.sqrt a = Nat.sqrt (a+h) := Nat.sub_add_cancel hle
  nlinarith [sq_nonneg (Nat.sqrt (a+h)-Nat.sqrt a)]

#print axioms square_root_window_bound
end FermatRank
