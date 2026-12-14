module
public import FermatGridSourceIndex
@[expose] public section
namespace FermatRank
open Finset Real Filter Asymptotics
open scoped Classical Topology

/-- The source's stretched-exponential error dominates any fixed power of
logarithm. -/
theorem log_power_mul_source_decay_tendsto (N : ℕ) :
    Tendsto (fun x : ℝ => (Real.log x)^N *
      Real.exp (-((Real.log x)^((1:ℝ)/4)))) atTop (𝓝 0) := by
  have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (4*N)).comp
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/4)).comp Real.tendsto_log_atTop)
  refine h.congr' ?_
  filter_upwards [Real.tendsto_log_atTop.eventually_gt_atTop 1] with x hx
  simp only [Function.comp_apply]
  congr 1
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith : (0:ℝ) ≤ Real.log x)]
  have he : ((1:ℝ)/4)*((4*N:ℕ):ℝ) = (N:ℝ) := by push_cast; ring
  rw [he, Real.rpow_natCast]

/-- A fixed multiplier of the source error is eventually below any positive
inverse logarithmic power. -/
theorem source_decay_absorbs_log_powers (N : ℕ) (A ε : ℝ) (hA : 0 ≤ A) (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop,
      A*(Real.log x)^N*Real.exp (-((Real.log x)^((1:ℝ)/4))) ≤ ε := by
  have h := (log_power_mul_source_decay_tendsto N).const_mul A
  simp only [mul_zero] at h
  filter_upwards [h.eventually (Metric.ball_mem_nhds 0 hε)] with x hx
  simp only [Metric.mem_ball, Real.dist_eq, sub_zero] at hx
  have := (abs_lt.mp hx).2
  nlinarith

#print axioms log_power_mul_source_decay_tendsto
#print axioms source_decay_absorbs_log_powers
end FermatRank
