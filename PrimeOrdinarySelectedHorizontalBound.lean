module
public import PrimeOrdinaryHorizontalPointBound
public import PrimeOrdinaryLogSeparatedHeight
public import PrimeOrdinaryPoleClass
public import BombieriVinogradov.Proof.SiegelWalfisz.ZeroFree.RiemannXiDivisorStrip

@[expose] public section

set_option maxHeartbeats 2000000

namespace PrimeShifts
open BombieriVinogradov.SiegelWalfisz
open scoped Classical

/-- At a single pole-free height in `[H,H+1]`, both horizontal sides have
a uniform logarithmic-square bound for the ordinary zeta log derivative. -/
theorem exists_ordinary_selected_horizontal_log_square_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : ℕ), 0 < x → ∀ H : ℝ, 2 ≤ H →
      ∀ c : ℝ, 1 < c → ∃ T : ℝ, H ≤ T ∧ T ≤ H+1 ∧
      Disjoint (RectangleBorder (explicitFormulaContourLowerLeft ((1:ℝ)/2) T)
        (explicitFormulaContourUpperRight c T))
        {ρ | meromorphicOrderAt
          (fun s : ℂ => logDeriv riemannZeta s * (-((x:ℂ)^s/s))) ρ < 0} ∧
      ∀ (s : ℂ) (t : ℝ), (t = T ∨ t = -T) → s.im = t →
        -(1:ℝ)/2 ≤ s.re → s.re ≤ 2 →
        ‖logDeriv riemannZeta s‖ ≤ C * (1 + Real.log (H+3))^2 := by
  obtain ⟨U,V,hU,hV,hselect⟩ := exists_ordinary_log_separated_contour
  obtain ⟨B,D,B',D',E,F,Z,G,hB,hD,hB',hD',hE,hF,hZ,hG,hpoint⟩ :=
    exists_zeta_horizontal_point_bound_of_gap
  let Q : ℝ := 2 * (32 * (U+V) + 2)
  let C : ℝ := 8*(B+D) + 24*(B'+D') + 8*(E+F)*Q + Z + 2 + 2*G + 1
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro x hx H hH c hc
  obtain ⟨T,hlo,hhi,hgap,hborder⟩ := hselect x hx H (by linarith) c hc
  refine ⟨T,hlo,hhi,hborder,?_⟩
  intro s t ht hs hslo hshi
  have hT : 0 < T := by linarith
  have htAbs : |t| = T := by rcases ht with ht | ht <;> simp [ht, abs_of_pos hT]
  have htLarge : 1 ≤ |t| := by rw [htAbs]; linarith
  have hs0 : s ≠ 0 := by intro he; rw [he] at hs; simp at hs; rw [← hs] at htLarge; norm_num at htLarge
  have hs1 : s ≠ 1 := by intro he; rw [he] at hs; simp at hs; rw [← hs] at htLarge; norm_num at htLarge
  let L : ℝ := 1 + Real.log (H+3)
  let δ : ℝ := 1 / (2*(32*(U+V*Real.log (H+3))+2))
  have hlog : 0 ≤ Real.log (H+3) := Real.log_nonneg (by linarith)
  have hL : 1 ≤ L := by dsimp [L]; linarith
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hz : riemannZeta s ≠ 0 := by
    intro hz0
    have hspos := zeta_zero_re_pos_of_neg_one_lt (ρ := s) (by linarith) hs0 hz0
    have hslt : s.re < 1 := lt_of_not_ge (fun h => (riemannZeta_ne_zero_of_one_le_re h) hz0)
    have hh := hgap s hz0 hspos hslt
    rcases ht with ht | ht
    · have hh' := hh.1
      rw [← ht, ← hs, sub_self, abs_zero] at hh'
      exact (not_le_of_gt hδ) hh'
    · have hh' := hh.2
      rw [← ht, ← hs, sub_self, abs_zero] at hh'
      exact (not_le_of_gt hδ) hh'
  have hxi : ∀ p : RiemannXiDivisorZeroIndex,
      δ ≤ |t - (riemannXiDivisorZeroValue p).im| := by
    intro p
    let ρ := riemannXiDivisorZeroValue p
    have hstrip := riemannXiDivisorZeroValue_re_mem_Ioo p
    have hr0 : ρ ≠ 0 := riemannXiDivisorZeroValue_ne_zero p
    have hr1 : ρ ≠ 1 := by
      intro hh
      have hr := hstrip.2
      change ρ.re < 1 at hr
      rw [hh] at hr
      norm_num at hr
    have hzero : riemannZeta ρ = 0 :=
      Robin1984.riemannZeta_eq_zero_of_riemannXi_eq_zero hr0 hr1 (riemannXiDivisorZeroValue_eq_zero p)
    have hh := hgap ρ hzero hstrip.1 hstrip.2
    rcases ht with ht | ht
    · rw [ht]; exact hh.1
    · rw [ht]; exact hh.2
  have hlogt : Real.log (|t|+2) ≤ L := by
    have hb : Real.log (|t|+2) ≤ Real.log (H+3) := by
      apply Real.log_le_log (by positivity)
      rw [htAbs]
      linarith
    dsimp [L]
    linarith
  have hlogt0 : 0 ≤ Real.log (|t|+2) := Real.log_nonneg (by linarith [abs_nonneg t])
  have hpoint' := hpoint t δ s hδ hs hslo hshi htLarge hs0 hs1 hz hxi
  let q : ℝ := 2*(32*(U+V*Real.log (H+3))+2)
  have hq : 0 < q := by dsimp [q]; positivity
  have hqBound : q ≤ Q*L := by dsimp [q,Q,L]; nlinarith [mul_nonneg hU.le hlog, mul_nonneg hV.le hlog]
  have hq0 : q ≠ 0 := ne_of_gt hq
  have hnearRewrite : 8*(E+F*Real.log (|t|+2))/δ =
      8*(E+F*Real.log (|t|+2))*q := by
    dsimp [δ,q]
    field_simp
  rw [hnearRewrite] at hpoint'
  have hLinear1 : 8*(B+D*Real.log (|t|+2)) ≤ 8*(B+D)*L := by nlinarith [mul_nonneg hB.le (show 0 ≤ L-1 by linarith), mul_nonneg hD.le (show 0 ≤ L-Real.log (|t|+2) by linarith)]
  have hLinear2 : 24*(B'+D'*Real.log (|t|+2)) ≤ 24*(B'+D')*L := by nlinarith [mul_nonneg hB'.le (show 0 ≤ L-1 by linarith), mul_nonneg hD'.le (show 0 ≤ L-Real.log (|t|+2) by linarith)]
  have hNearBase : 0 ≤ 8*(E+F*Real.log (|t|+2)) := by positivity
  have hNear1 : 8*(E+F*Real.log (|t|+2)) ≤ 8*(E+F)*L := by nlinarith [mul_nonneg hE.le (show 0 ≤ L-1 by linarith), mul_nonneg hF.le (show 0 ≤ L-Real.log (|t|+2) by linarith)]
  have hNear : 8*(E+F*Real.log (|t|+2))*q ≤ 8*(E+F)*Q*L^2 := by
    calc
      _ ≤ 8*(E+F)*L*(Q*L) := mul_le_mul hNear1 hqBound hq.le (by positivity)
      _ = _ := by ring
  have hsq : L ≤ L^2 := by nlinarith
  have hR : 0 ≤ Real.log (|t|+2) := hlogt0
  dsimp [C]
  nlinarith [mul_nonneg (show 0 ≤ 8*(B+D) by positivity) (sub_nonneg.mpr hsq),
    mul_nonneg (show 0 ≤ 24*(B'+D') by positivity) (sub_nonneg.mpr hsq),
    mul_nonneg hG.le (show 0 ≤ L^2-Real.log (|t|+2) by linarith),
    mul_nonneg hZ (show 0 ≤ L^2-1 by nlinarith)]

#print axioms exists_ordinary_selected_horizontal_log_square_bound
end PrimeShifts
