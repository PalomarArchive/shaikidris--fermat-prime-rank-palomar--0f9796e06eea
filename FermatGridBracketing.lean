module
public import FermatRank.Definitions
public import Mathlib.Tactic
@[expose] public section
namespace FermatRank
open Filter Real
open scoped Topology

/-- Monotonicity transports a linear-model error bound from the endpoints
of a grid interval to every integer length between them. -/
theorem monotone_grid_bracket (F : ℕ → ℝ) (hF : Monotone F)
    (κ δ s : ℝ) (hκ : 0 ≤ κ) (a t b : ℕ) (hat : a ≤ t) (htb : t ≤ b)
    (hspan : ((b:ℝ)-(a:ℝ)) ≤ s)
    (ha : |F a - κ*(a:ℝ)| ≤ δ) (hb : |F b - κ*(b:ℝ)| ≤ δ) :
    |F t - κ*(t:ℝ)| ≤ δ + κ*s := by
  have ha' : (a:ℝ) ≤ t := by exact_mod_cast hat
  have hb' : (t:ℝ) ≤ b := by exact_mod_cast htb
  have hleft : (t:ℝ)-(a:ℝ) ≤ s := by linarith
  have hright : (b:ℝ)-(t:ℝ) ≤ s := by linarith
  have hl := mul_le_mul_of_nonneg_left hleft hκ
  have hr := mul_le_mul_of_nonneg_left hright hκ
  have hlow := (abs_le.mp ha).1
  have hhigh := (abs_le.mp hb).2
  have hFa := hF hat
  have hFb := hF htb
  apply abs_le.mpr
  constructor <;> nlinarith

/-- The number of primes after p in an integer-length window. -/
def primeWindowCount (p t : ℕ) : ℝ :=
  ((Nat.primeCounting (p+t) - Nat.primeCounting p : ℕ):ℝ)

theorem prime_window_count_monotone (p : ℕ) : Monotone (primeWindowCount p) := by
  intro a b hab
  unfold primeWindowCount
  exact_mod_cast Nat.sub_le_sub_right (Nat.monotone_primeCounting (Nat.add_le_add_left hab p)) _

/-- Prime counts at adjacent grid lengths control the count at every length
between them, with the explicit grid-spacing loss. -/
theorem prime_window_grid_bracket (p a t b : ℕ) (δ s : ℝ)
    (hlog : 0 < Real.log p) (hat : a ≤ t) (htb : t ≤ b)
    (hspan : (b:ℝ)-(a:ℝ) ≤ s)
    (ha : |primeWindowCount p a - (a:ℝ)/Real.log p| ≤ δ)
    (hb : |primeWindowCount p b - (b:ℝ)/Real.log p| ≤ δ) :
    |primeWindowCount p t - (t:ℝ)/Real.log p| ≤ δ+s/Real.log p := by
  have hh := monotone_grid_bracket (primeWindowCount p) (prime_window_count_monotone p)
    (Real.log p)⁻¹ δ s (inv_nonneg.mpr hlog.le) a t b hat htb hspan
    (by simpa only [div_eq_mul_inv,mul_comm] using ha)
    (by simpa only [div_eq_mul_inv,mul_comm] using hb)
  simpa only [div_eq_mul_inv,mul_comm] using hh

#print axioms monotone_grid_bracket
#print axioms prime_window_count_monotone
#print axioms prime_window_grid_bracket
end FermatRank
