module
public import PrimeOrdinaryBandCount
public import PrimeOrdinaryAllZeroSeparation

@[expose] public section

namespace PrimeShifts
open BombieriVinogradov.SiegelWalfisz
open scoped Classical

/-- A single pole-free ordinary Perron contour has both horizontal sides
separated from every critical-strip zero by an explicit logarithmic gap. -/
theorem exists_ordinary_log_separated_contour :
    ∃ B D : ℝ, 0 < B ∧ 0 < D ∧ ∀ (x : ℕ), 0 < x → ∀ (H : ℝ), 1 ≤ H →
      ∀ (c : ℝ), 1 < c → ∃ T : ℝ, H ≤ T ∧ T ≤ H + 1 ∧
      (∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 →
        1 / (2 * (32 * (B + D * Real.log (H + 3)) + 2)) ≤ abs (T - ρ.im) ∧
        1 / (2 * (32 * (B + D * Real.log (H + 3)) + 2)) ≤ abs (-T - ρ.im)) ∧
      Disjoint (RectangleBorder (explicitFormulaContourLowerLeft ((1 : ℝ) / 2) T)
        (explicitFormulaContourUpperRight c T))
        {ρ | meromorphicOrderAt
          (fun s : ℂ => logDeriv riemannZeta s * (-((x : ℂ)^s / s))) ρ < 0} := by
  obtain ⟨B,D,hB,hD,hcount⟩ := exists_ordinary_zero_ordinate_band_log_bound
  refine ⟨B,D,hB,hD,?_⟩
  intro x hx H hH c hc
  obtain ⟨T,hlo,hhi,hgap,hborder⟩ :=
    exists_ordinary_two_sided_separated_height x hx H (by linarith) c hc
  have hcard := hcount H hH
  have hdenpos : 0 < 2 * (((((ordinaryCriticalZeroValues (H + 2)).filter
          (fun z : ℂ => H - 1 < |z.im|)).image
          (fun z : ℂ => |z.im|)).card : ℝ) + 2) := by positivity
  have hdenle : 2 * (((((ordinaryCriticalZeroValues (H + 2)).filter
          (fun z : ℂ => H - 1 < |z.im|)).image
          (fun z : ℂ => |z.im|)).card : ℝ) + 2) ≤
      2 * (32 * (B + D * Real.log (H + 3)) + 2) := by linarith
  have hmono : 1 / (2 * (32 * (B + D * Real.log (H + 3)) + 2)) ≤
      1 / (2 * (((((ordinaryCriticalZeroValues (H + 2)).filter
          (fun z : ℂ => H - 1 < |z.im|)).image
          (fun z : ℂ => |z.im|)).card : ℝ) + 2)) :=
    one_div_le_one_div_of_le hdenpos hdenle
  refine ⟨T,hlo,hhi,?_,hborder⟩
  intro ρ hz hr0 hr1
  have hh := hgap ρ hz hr0 hr1
  exact ⟨hmono.trans hh.1,hmono.trans hh.2⟩

#print axioms exists_ordinary_log_separated_contour
end PrimeShifts
