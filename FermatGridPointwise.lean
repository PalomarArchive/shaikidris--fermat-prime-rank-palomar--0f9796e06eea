module
public import FermatReciprocalLog
@[expose] public section
namespace FermatRank

/-- A window count constant within a unit interval transfers a bound at any
point to the integer start, with the normalizer's variation counted. -/
theorem unit_interval_window_error (n x count t : ℝ)
    (hn : Real.exp 1 ≤ n) (hnx : n ≤ x) (hxn : x ≤ n+1) :
    |count - t / Real.log n| ≤ |count - t / Real.log x| + |t| / n := by
  have hnpos : 0 < n := lt_of_lt_of_le (Real.exp_pos _) hn
  have h := reciprocal_log_unit_interval n x hn hnx hxn
  have hmul : |t * ((Real.log x)⁻¹ - (Real.log n)⁻¹)| ≤ |t| / n := by
    rw [abs_mul, abs_sub_comm]
    calc
      _ ≤ |t| * (1/n) := mul_le_mul_of_nonneg_left h (abs_nonneg t)
      _ = |t| / n := by ring
  calc
    |count - t / Real.log n| =
        |(count - t / Real.log x) + t * ((Real.log x)⁻¹ - (Real.log n)⁻¹)| := by
          congr 1 <;> simp only [div_eq_mul_inv] <;> ring
    _ ≤ |count - t / Real.log x| + |t * ((Real.log x)⁻¹ - (Real.log n)⁻¹)| := abs_add_le _ _
    _ ≤ |count - t / Real.log x| + |t| / n := add_le_add (le_refl _) hmul

#print axioms unit_interval_window_error
end FermatRank
