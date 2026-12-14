module
public import FermatStepQuadratic
@[expose] public section

/-!
# Fermat step error for a prescribed comparison span
-/

namespace FermatRank

/-- Compare the actual Fermat step with the quadratic model evaluated at a
nonnegative reference span `m`, keeping the three sources of error explicit. -/
theorem abs_fermatStepCount_sub_quadratic_of_span {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp2 : 2 < p) (hpq : p < q) (m : ℝ) (hm : 0 ≤ m) :
    let d : ℝ := (q : ℝ) - p
    |(fermatStepCount p q : ℝ) - m ^ 2 / (16 * p)| ≤
      1 + d ^ 3 / (32 * (p : ℝ) ^ 2) + |d - m| * (d + m) / (16 * p) := by
  let d : ℝ := (q : ℝ) - p
  change |(fermatStepCount p q : ℝ) - m ^ 2 / (16 * p)| ≤
    1 + d ^ 3 / (32 * (p : ℝ) ^ 2) + |d - m| * (d + m) / (16 * p)
  have hpR : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have hd : 0 ≤ d := sub_nonneg.mpr (by exact_mod_cast hpq.le)
  obtain ⟨hlo, hhi⟩ := fermatStepCount_quadratic_bounds hp hq hp2 hpq
  change d ^ 2 / (16 * p) - d ^ 3 / (32 * (p : ℝ) ^ 2) ≤ _ at hlo
  change (_ : ℝ) ≤ 1 + d ^ 2 / (16 * p) at hhi
  have hbase : |(fermatStepCount p q : ℝ) - d ^ 2 / (16 * p)| ≤
      1 + d ^ 3 / (32 * (p : ℝ) ^ 2) := by
    exact abs_le.mpr ⟨by linarith, by linarith [show 0 ≤ d ^ 3 / (32 * (p : ℝ) ^ 2) by positivity]⟩
  have hdiff : |d ^ 2 / (16 * p) - m ^ 2 / (16 * p)| = |d - m| * (d + m) / (16 * p) := by
    rw [← sub_div, show d ^ 2 - m ^ 2 = (d - m) * (d + m) by ring,
      abs_div, abs_mul, abs_of_nonneg (add_nonneg hd hm), abs_of_pos (show 0 < 16 * (p : ℝ) by positivity)]
  calc
    _ ≤ |(fermatStepCount p q : ℝ) - d ^ 2 / (16 * p)| +
        |d ^ 2 / (16 * p) - m ^ 2 / (16 * p)| := abs_sub_le _ _ _
    _ ≤ _ := by rw [hdiff]; exact add_le_add hbase le_rfl

end FermatRank
