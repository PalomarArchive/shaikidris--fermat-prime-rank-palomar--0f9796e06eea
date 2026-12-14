module
public import PrimeOrdinaryXiNearSumBound
public import PrimeOrdinaryLogSeparatedHeight
public import BombieriVinogradov.Proof.SiegelWalfisz.ZeroFree.RiemannXiDivisorStrip

@[expose] public section

namespace PrimeShifts
open BombieriVinogradov.SiegelWalfisz
open scoped Classical

/-- One pole-free selected contour simultaneously controls the near-zero
reciprocal sums on both horizontal sides. -/
theorem exists_selected_contour_near_zero_bound :
    ∃ B D B' D' : ℝ, 0 < B ∧ 0 < D ∧ 0 < B' ∧ 0 < D' ∧
      ∀ (x : ℕ), 0 < x → ∀ (H : ℝ), 1 ≤ H → ∀ (c : ℝ), 1 < c →
      ∃ T : ℝ, H ≤ T ∧ T ≤ H + 1 ∧
        Disjoint (RectangleBorder (explicitFormulaContourLowerLeft ((1 : ℝ)/2) T)
          (explicitFormulaContourUpperRight c T))
          {ρ | meromorphicOrderAt
            (fun s : ℂ => logDeriv riemannZeta s * (-((x : ℂ)^s / s))) ρ < 0} ∧
        ∀ (s : ℂ) (t : ℝ), (t = T ∨ t = -T) → s.im = t →
          ‖∑' p : RiemannXiDivisorZeroIndex,
            if |t - (riemannXiDivisorZeroValue p).im| < 1 then
              1 / (s - riemannXiDivisorZeroValue p) else 0‖ ≤
          8 * (B' + D' * Real.log (|t| + 2)) /
            (1 / (2 * (32 * (B + D * Real.log (H + 3)) + 2))) := by
  obtain ⟨B,D,hB,hD,hselect⟩ := exists_ordinary_log_separated_contour
  obtain ⟨B',D',hB',hD',hnear⟩ := exists_xi_near_zero_sum_le_log_div_gap
  refine ⟨B,D,B',D',hB,hD,hB',hD',?_⟩
  intro x hx H hH c hc
  obtain ⟨T,hlo,hhi,hgap,hborder⟩ := hselect x hx H hH c hc
  refine ⟨T,hlo,hhi,hborder,?_⟩
  intro s t ht hs
  let δ : ℝ := 1 / (2 * (32 * (B + D * Real.log (H + 3)) + 2))
  have hlog : 0 ≤ Real.log (H+3) := Real.log_nonneg (by linarith)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hxi : ∀ p : RiemannXiDivisorZeroIndex,
      δ ≤ |t - (riemannXiDivisorZeroValue p).im| := by
    intro p
    let ρ := riemannXiDivisorZeroValue p
    have hstrip := riemannXiDivisorZeroValue_re_mem_Ioo p
    have hρ0 : ρ ≠ 0 := riemannXiDivisorZeroValue_ne_zero p
    have hρ1 : ρ ≠ 1 := by
      intro hh
      have h := hstrip.2
      change ρ.re < 1 at h
      rw [hh] at h
      norm_num at h
    have hz : riemannZeta ρ = 0 :=
      Robin1984.riemannZeta_eq_zero_of_riemannXi_eq_zero hρ0 hρ1 (riemannXiDivisorZeroValue_eq_zero p)
    have hg := hgap ρ hz hstrip.1 hstrip.2
    rcases ht with ht | ht
    · rw [ht]
      exact hg.1
    · rw [ht]
      exact hg.2
  exact (hnear t δ s hδ hs hxi).2

#print axioms exists_selected_contour_near_zero_bound
end PrimeShifts
