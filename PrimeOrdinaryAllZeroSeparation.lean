module
public import PrimeOrdinarySeparatedHeight

@[expose] public section

namespace PrimeShifts
open Finset
open BombieriVinogradov.SiegelWalfisz
open scoped Classical

/-- Local ordinate separation automatically covers every critical-strip zeta
zero: ordinates outside the selection window are at least one unit away. -/
theorem ordinary_local_separation_extends_to_all
    (H T : ℝ) (hTH : H ≤ T) (hTH1 : T ≤ H + 1)
    (hgap : ∀ ρ ∈ (ordinaryCriticalZeroValues (H + 2)).filter
      (fun z : ℂ => H - 1 < |z.im|),
      1 / (2 * ((((ordinaryCriticalZeroValues (H + 2)).filter
        (fun z : ℂ => H - 1 < |z.im|)).image
        (fun z : ℂ => |z.im|)).card + 2 : ℝ)) ≤ abs (T - abs ρ.im)) :
    ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 →
      1 / (2 * ((((ordinaryCriticalZeroValues (H + 2)).filter
        (fun z : ℂ => H - 1 < |z.im|)).image
        (fun z : ℂ => |z.im|)).card + 2 : ℝ)) ≤ abs (T - abs ρ.im) := by
  intro ρ hz hlo hhi
  let k := (((ordinaryCriticalZeroValues (H + 2)).filter
    (fun z : ℂ => H - 1 < |z.im|)).image (fun z : ℂ => |z.im|)).card
  have hhalf : 1 / (2 * ((k : ℝ) + 2)) ≤ 1 / 2 := by
    apply one_div_le_one_div_of_le (by norm_num)
    have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg _
    linarith
  by_cases hnear : H - 1 < |ρ.im| ∧ |ρ.im| < H + 2
  · have hm : ρ ∈ (ordinaryCriticalZeroValues (H + 2)).filter
        (fun z : ℂ => H - 1 < |z.im|) := by
      apply Finset.mem_filter.mpr
      exact ⟨mem_ordinaryCriticalZeroValues_iff.mpr ⟨hz,hlo,hhi,hnear.2⟩,hnear.1⟩
    exact hgap ρ hm
  · have hfar : (1 : ℝ) ≤ abs (T - abs ρ.im) := by
      push Not at hnear
      by_cases hl : H - 1 < |ρ.im|
      · have hright := hnear hl
        have := neg_le_abs (T - abs ρ.im)
        linarith
      · have hleft := le_of_not_gt hl
        have := le_abs_self (T - abs ρ.im)
        linarith
    exact hhalf.trans (by linarith)

/-- The local count gives the same gap from both signed horizontal heights
for every critical-strip zero. -/
theorem ordinary_two_sided_zero_separation
    (H T : ℝ) (hH : 0 ≤ H) (hTH : H ≤ T) (hTH1 : T ≤ H + 1)
    (hgap : ∀ ρ ∈ (ordinaryCriticalZeroValues (H + 2)).filter
      (fun z : ℂ => H - 1 < |z.im|),
      1 / (2 * ((((ordinaryCriticalZeroValues (H + 2)).filter
        (fun z : ℂ => H - 1 < |z.im|)).image
        (fun z : ℂ => |z.im|)).card + 2 : ℝ)) ≤ abs (T - abs ρ.im)) :
    ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 →
      let δ : ℝ := 1 / (2 * ((((ordinaryCriticalZeroValues (H + 2)).filter
        (fun z : ℂ => H - 1 < |z.im|)).image
        (fun z : ℂ => |z.im|)).card + 2 : ℝ))
      δ ≤ abs (T - ρ.im) ∧ δ ≤ abs ((-T) - ρ.im) := by
  intro ρ hz hlo hhi
  have h := ordinary_local_separation_extends_to_all H T hTH hTH1 hgap ρ hz hlo hhi
  have ht : 0 ≤ T := le_trans hH hTH
  have hp := abs_abs_sub_abs_le_abs_sub T ρ.im
  have hn := abs_abs_sub_abs_le_abs_sub (-T) ρ.im
  rw [abs_of_nonneg ht] at hp
  rw [abs_neg, abs_of_nonneg ht] at hn
  exact ⟨h.trans hp,h.trans hn⟩

/-- A single pole-free contour height has a two-sided gap from every
critical-strip zero, with radius determined by the local ordinate count. -/
theorem exists_ordinary_two_sided_separated_height
    (x : ℕ) (hx : 0 < x) (H : ℝ) (hH : 0 < H) (c : ℝ) (hc : 1 < c) :
    ∃ T : ℝ, H ≤ T ∧ T ≤ H + 1 ∧
      (∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 →
        let δ : ℝ := 1 / (2 * ((((ordinaryCriticalZeroValues (H + 2)).filter
          (fun z : ℂ => H - 1 < |z.im|)).image
          (fun z : ℂ => |z.im|)).card + 2 : ℝ))
        δ ≤ abs (T - ρ.im) ∧ δ ≤ abs ((-T) - ρ.im)) ∧
      Disjoint (RectangleBorder (explicitFormulaContourLowerLeft ((1 : ℝ) / 2) T)
        (explicitFormulaContourUpperRight c T))
        {ρ | meromorphicOrderAt
          (fun s : ℂ => logDeriv riemannZeta s * (-((x : ℂ)^s / s))) ρ < 0} := by
  obtain ⟨T,hlo,hhi,hgap,hborder⟩ :=
    exists_ordinary_perron_separated_height x hx H hH c hc
  exact ⟨T,hlo,hhi,ordinary_two_sided_zero_separation H T hH.le hlo hhi hgap,hborder⟩

#print axioms exists_ordinary_two_sided_separated_height

#print axioms ordinary_two_sided_zero_separation

#print axioms ordinary_local_separation_extends_to_all
end PrimeShifts
