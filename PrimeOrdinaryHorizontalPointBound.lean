module
public import PrimeOrdinaryContourTermBounds
public import PrimeOrdinaryXiNearSumBound

@[expose] public section

namespace PrimeShifts
open scoped Classical

/-- The two-point logarithmic derivative estimate with geometric separation
from the pole and the multiplicity-indexed xi zeros. -/
theorem exists_zeta_contour_point_bound_of_distance :
    ∃ B D B' D' E F Z C : ℝ,
      0 < B ∧ 0 < D ∧ 0 < B' ∧ 0 < D' ∧ 0 < E ∧ 0 < F ∧ 0 ≤ Z ∧ 0 < C ∧
      ∀ (T δ : ℝ) (s : ℂ), 0 < δ → s.im = T → -(1:ℝ)/2 ≤ s.re → s.re ≤ 2 →
        1 ≤ ‖s-1‖ → s ≠ 0 → s ≠ 1 → riemannZeta s ≠ 0 →
        (∀ p : RiemannXiDivisorZeroIndex, δ ≤ ‖s - riemannXiDivisorZeroValue p‖) →
        ‖logDeriv riemannZeta s‖ ≤
          8*(B+D*Real.log (|T|+2)) + 24*(B'+D'*Real.log (|T|+2)) +
          8*(E+F*Real.log (|T|+2))/δ + Z + 2 + 2*C*Real.log (|T|+2) := by
  obtain ⟨B,D,B',D',hB,hD,hB',hD',hrem⟩ := exists_zeta_logDeriv_near_zero_remainder_le_log
  obtain ⟨E,F,hE,hF,hnear⟩ := exists_xi_near_zero_sum_le_log_div_distance
  obtain ⟨Z,C,hZ,hC,hterms⟩ := exists_ordinary_contour_terms_away_from_pole
  refine ⟨B,D,B',D',E,F,Z,C,hB,hD,hB',hD',hE,hF,hZ,hC,?_⟩
  intro T δ s hδ hs hlo hhi hT hs0 hs1 hz hgap
  let w : ℂ := 2 + (T : ℂ) * Complex.I
  let n : ℂ := ∑' p : RiemannXiDivisorZeroIndex,
    if |T-(riemannXiDivisorZeroValue p).im| < 1 then
      1/(s-riemannXiDivisorZeroValue p) else 0
  let a : ℂ := logDeriv riemannZeta s - logDeriv riemannZeta w +
    1/(s-1) - 1/(w-1) + (1/2:ℂ)*Complex.digamma (s/2+1) -
    (1/2:ℂ)*Complex.digamma (w/2+1) - n
  have hA : ‖a‖ ≤ 8*(B+D*Real.log (|T|+2)) + 24*(B'+D'*Real.log (|T|+2)) := by
    simpa [a,n,w] using hrem hs hlo hhi hs0 hs1 hz
  have hN : ‖n‖ ≤ 8*(E+F*Real.log (|T|+2))/δ := by
    simpa [n] using (hnear T δ s hδ hs hgap).2
  have ht := hterms hs hlo hhi hT
  have href : ‖logDeriv riemannZeta w‖ ≤ Z := by simpa [w] using ht.1
  have hps : ‖1/(s-1)‖ ≤ 1 := ht.2.1
  have hpw : ‖1/(w-1)‖ ≤ 1 := by simpa [w] using ht.2.2.1
  have hgs : ‖(1/2:ℂ)*Complex.digamma (s/2+1)‖ ≤ C*Real.log (|T|+2) := ht.2.2.2.1
  have hgw : ‖(1/2:ℂ)*Complex.digamma (w/2+1)‖ ≤ C*Real.log (|T|+2) := by simpa [w] using ht.2.2.2.2
  have heq : logDeriv riemannZeta s = a + logDeriv riemannZeta w - 1/(s-1) + 1/(w-1) -
      (1/2:ℂ)*Complex.digamma (s/2+1) + (1/2:ℂ)*Complex.digamma (w/2+1) + n := by
    dsimp [a]; ring
  rw [heq]
  have t1 := norm_add_le a (logDeriv riemannZeta w)
  have t2 := norm_sub_le (a + logDeriv riemannZeta w) (1/(s-1))
  have t3 := norm_add_le (a + logDeriv riemannZeta w - 1/(s-1)) (1/(w-1))
  have t4 := norm_sub_le (a + logDeriv riemannZeta w - 1/(s-1) + 1/(w-1)) ((1/2:ℂ)*Complex.digamma (s/2+1))
  have t5 := norm_add_le (a + logDeriv riemannZeta w - 1/(s-1) + 1/(w-1) - (1/2:ℂ)*Complex.digamma (s/2+1)) ((1/2:ℂ)*Complex.digamma (w/2+1))
  have t6 := norm_add_le (a + logDeriv riemannZeta w - 1/(s-1) + 1/(w-1) - (1/2:ℂ)*Complex.digamma (s/2+1) + (1/2:ℂ)*Complex.digamma (w/2+1)) n
  linarith

/-- A horizontal zeta logarithmic-derivative bound at any height separated
from all xi-zero ordinates by δ. This does not yet select a contour height. -/
theorem exists_zeta_horizontal_point_bound_of_gap :
    ∃ B D B' D' E F Z C : ℝ,
      0 < B ∧ 0 < D ∧ 0 < B' ∧ 0 < D' ∧ 0 < E ∧ 0 < F ∧ 0 ≤ Z ∧ 0 < C ∧
      ∀ (T δ : ℝ) (s : ℂ), 0 < δ → s.im = T → -(1:ℝ)/2 ≤ s.re → s.re ≤ 2 →
        1 ≤ |T| → s ≠ 0 → s ≠ 1 → riemannZeta s ≠ 0 →
        (∀ p : RiemannXiDivisorZeroIndex, δ ≤ |T - (riemannXiDivisorZeroValue p).im|) →
        ‖logDeriv riemannZeta s‖ ≤
          8*(B+D*Real.log (|T|+2)) + 24*(B'+D'*Real.log (|T|+2)) +
          8*(E+F*Real.log (|T|+2))/δ + Z + 2 + 2*C*Real.log (|T|+2) := by
  obtain ⟨B,D,B',D',E,F,Z,C,hB,hD,hB',hD',hE,hF,hZ,hC,h⟩ :=
    exists_zeta_contour_point_bound_of_distance
  refine ⟨B,D,B',D',E,F,Z,C,hB,hD,hB',hD',hE,hF,hZ,hC,?_⟩
  intro T δ s hδ hs hlo hhi hT hs0 hs1 hz hgap
  apply h T δ s hδ hs hlo hhi _ hs0 hs1 hz
  · intro p
    apply (hgap p).trans
    simpa [Complex.sub_im,hs] using Complex.abs_im_le_norm (s - riemannXiDivisorZeroValue p)
  · apply hT.trans
    simpa [Complex.sub_im,hs] using Complex.abs_im_le_norm (s-1)

#print axioms exists_zeta_horizontal_point_bound_of_gap
end PrimeShifts
