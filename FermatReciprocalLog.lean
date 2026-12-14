module
public import FermatGridMeanSquare
@[expose] public section
namespace FermatRank
open Real

/-- The normalizing reciprocal logarithm varies by at most `1/n` on
`[n,n+1]`, once `n ≥ e`. This supports integer-to-continuous source
comparisons without discarding endpoint effects. -/
theorem reciprocal_log_unit_interval (n x : ℝ)
    (hn : Real.exp 1 ≤ n) (hnx : n ≤ x) (hxn : x ≤ n+1) :
    |(Real.log n)⁻¹ - (Real.log x)⁻¹| ≤ 1/n := by
  have hnpos : 0 < n := lt_of_lt_of_le (Real.exp_pos _) hn
  have hxpos : 0 < x := lt_of_lt_of_le hnpos hnx
  have hlogn : 1 ≤ Real.log n := by
    have h := Real.log_le_log (Real.exp_pos 1) hn
    simpa only [Real.log_exp] using h
  have hlognx : Real.log n ≤ Real.log x := Real.log_le_log hnpos hnx
  have hlogx : 1 ≤ Real.log x := hlogn.trans hlognx
  have hlognpos : 0 < Real.log n := by linarith
  have hlogxpos : 0 < Real.log x := by linarith
  have hdif : 0 ≤ Real.log x - Real.log n := sub_nonneg.mpr hlognx
  have hdiv := Real.log_le_sub_one_of_pos (div_pos hxpos hnpos)
  rw [Real.log_div (ne_of_gt hxpos) (ne_of_gt hnpos)] at hdiv
  have hxn' : x/n ≤ (n+1)/n := div_le_div_of_nonneg_right hxn hnpos.le
  have hunit : (n+1)/n = 1+1/n := by field_simp
  rw [hunit] at hxn'
  have hloggap : Real.log x - Real.log n ≤ 1/n := by linarith
  have hden : 1 ≤ Real.log n * Real.log x := by
    nlinarith [mul_nonneg (show 0 ≤ Real.log n-1 by linarith)
      (show 0 ≤ Real.log x-1 by linarith)]
  have hnorm : (Real.log n)⁻¹ - (Real.log x)⁻¹ =
      (Real.log x - Real.log n)/(Real.log n * Real.log x) := by
    field_simp
  rw [hnorm, abs_of_nonneg (div_nonneg hdif (by positivity))]
  exact (div_le_self hdif hden).trans hloggap

#print axioms reciprocal_log_unit_interval
end FermatRank
