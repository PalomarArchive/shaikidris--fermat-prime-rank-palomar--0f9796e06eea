module
public import PrimeOrdinaryXiNearWindow
public import BombieriVinogradov.Proof.SiegelWalfisz.ZeroFree.RiemannXiDivisorStrip

@[expose] public section

namespace PrimeShifts
open BombieriVinogradov.SiegelWalfisz
open scoped Classical

/-- The nearby reciprocal terms at the reference point `2+iT` are bounded
by the logarithmic xi-zero window count. -/
theorem exists_xi_near_reference_sum_le_log :
    ∃ B D : ℝ, 0 < B ∧ 0 < D ∧ ∀ T : ℝ,
      (∑' p : RiemannXiDivisorZeroIndex,
        if |T - (riemannXiDivisorZeroValue p).im| < 1 then
          ‖1 / ((2 : ℂ) + (T : ℂ) * Complex.I - riemannXiDivisorZeroValue p)‖
        else 0) ≤ 8 * (B + D * Real.log (|T| + 2)) := by
  obtain ⟨B,D,hB,hD,hcount⟩ := exists_xi_near_window_card_le_log
  refine ⟨B,D,hB,hD,?_⟩
  intro T
  obtain ⟨hfinite,hcard⟩ := hcount T
  let f : RiemannXiDivisorZeroIndex → ℝ := fun p =>
    if |T - (riemannXiDivisorZeroValue p).im| < 1 then
      ‖1 / ((2 : ℂ) + (T : ℂ) * Complex.I - riemannXiDivisorZeroValue p)‖ else 0
  change (∑' p, f p) ≤ _
  rw [tsum_eq_sum (fun p hp => by
    have hn : ¬ |T - (riemannXiDivisorZeroValue p).im| < 1 := by
      intro hh
      exact hp (hfinite.mem_toFinset.mpr hh)
    simp [f,hn])]
  calc
    ∑ p ∈ hfinite.toFinset, f p ≤ ∑ _p ∈ hfinite.toFinset, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro p hp
      have hnear := hfinite.mem_toFinset.mp hp
      change |T - (riemannXiDivisorZeroValue p).im| < 1 at hnear
      have hupper := (riemannXiDivisorZeroValue_re_mem_Ioo p).2
      let z : ℂ := (2 : ℂ) + (T : ℂ) * Complex.I - riemannXiDivisorZeroValue p
      have hre : 1 < z.re := by dsimp [z]; simp [Complex.sub_re,Complex.add_re,Complex.mul_re]; linarith
      have hnorm : 1 ≤ ‖z‖ := by
        have hh : 1 ≤ |z.re| := by rw [abs_of_pos (by linarith)]; linarith
        exact hh.trans (Complex.abs_re_le_norm z)
      have hrec : ‖1 / z‖ ≤ 1 := by
        rw [norm_div, norm_one]
        simpa using (one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1) hnorm)
      simpa [f,hnear,z] using hrec
    _ = ((xiNearWindow T).ncard : ℝ) := by simp [Set.ncard_eq_toFinset_card _ hfinite]
    _ ≤ 8 * (B + D * Real.log (|T| + 2)) := hcard

#print axioms exists_xi_near_reference_sum_le_log
end PrimeShifts
