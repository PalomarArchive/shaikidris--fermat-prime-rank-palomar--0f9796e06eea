module
public import FermatRank.BitCellCrossing
@[expose] public section

/-! # The exact first correction to the bit-cell crossing -/

namespace FermatRank

/-- The residue correction in (1.13), uniformly on the full transition
window. The bound follows from the exact quadratic identity for the
square-root increment. -/
theorem abs_tEll_sub_mod64_expansion_le {ℓ : ℕ} {α : ℝ}
    (hℓ : 1 ≤ ℓ) (hα : 0 ≤ α) (hα' : α ≤ 1) :
    |tEll ℓ α - (α-(α^2+32+(mod64Residue ℓ:ℝ)/2)/(ℓ:ℝ))| ≤ 2113/(ℓ:ℝ)^2 := by
  let L : ℝ := ℓ
  let d := dEll ℓ
  let b := 64*d/L^2
  let h := Real.sqrt (1+b)-1
  let E := tEll ℓ α - (α-(α^2+32*d)/L)
  let U := ((α^2+32*d)*α/L)+(L*h)^2/2
  have hL : 1 ≤ L := by dsimp [L]; exact_mod_cast hℓ
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hd := dEll_bounds ℓ
  change 1 ≤ d ∧ d < 2 at hd
  have hb : 0 ≤ b := by dsimp [b]; have := hd.1; positivity
  have hh : 0 ≤ h := sub_nonneg.mpr (Real.one_le_sqrt.mpr (by linarith))
  have hs : Real.sqrt (1+b)^2 = 1+b := Real.sq_sqrt (by linarith)
  have hident : 2*h+h^2 = b := by dsimp only [h]; nlinarith only [hs]
  have hLh : 0 ≤ L*h := mul_nonneg hL₀.le hh
  have hLh' : L*h ≤ 64/L := by
    have hh' : h ≤ b/2 := by nlinarith only [hident,sq_nonneg h]
    dsimp only [b] at hh'
    apply (le_div_iff₀ hL₀).2
    have hpow : 0 < L^2 := by positivity
    have h₁ := (le_div_iff₀ hpow).1 (show h ≤ 32*d/L^2 by convert hh' using 1 <;> ring)
    nlinarith only [h₁,hd.2]
  have hx : 0 ≤ α^2+32*d := by have := hd.1; positivity
  have hx' : α^2+32*d ≤ 65 := by nlinarith only [hd.2,mul_nonneg hα (sub_nonneg.mpr hα')]
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hterm : (α^2+32*d)*α/L ≤ 65/L :=
    div_le_div_of_nonneg_right (by
      have hh' := mul_le_mul hx' hα' hα (by norm_num : (0:ℝ) ≤ 65)
      linarith) hL₀.le
  have hsquare : (L*h)^2/2 ≤ 2048/L := by
    have hs' := pow_le_pow_left₀ hLh hLh' 2
    rw [div_pow] at hs'
    have haux : 2048/L^2 ≤ 2048/L :=
      div_le_div_of_nonneg_left (by norm_num) hL₀ (by nlinarith)
    have hh' : (L*h)^2/2 ≤ 2048/L^2 := by
      convert div_le_div_of_nonneg_right hs' (by norm_num : (0:ℝ) ≤ 2) using 1
      ring
    exact hh'.trans haux
  have hU' : U ≤ 2113/L := by
    calc
      U ≤ 65/L+2048/L := add_le_add hterm hsquare
      _ = _ := by ring
  have heq : L*E = U/(1+α/L) := by
    have hs' : L^2 * h = 32*d-(L*h)^2/2 := by
      have he' := congrArg (fun y : ℝ => L^2*y) hident
      dsimp [b] at he'
      field_simp at he'
      nlinarith only [he']
    have he' : tEll ℓ α = L*(α/L-h)/(1+α/L) := by
      change L*(1-Real.sqrt (1+b)/(1+α/L)) = _
      simp only [h]
      field_simp
      ring
    dsimp [E,U]
    rw [he']
    field_simp
    nlinarith only [congrArg (fun y : ℝ => L*y) hs']
  have h1 : 1 ≤ 1+α/L := by have := div_nonneg hα hL₀.le; linarith
  have h0 : 0 ≤ E := (mul_nonneg_iff_of_pos_left hL₀).mp (by rw [heq]; positivity)
  have hfinal : E ≤ 2113/L^2 := by
    have hLE : L*E ≤ 2113/L := by rw [heq]; exact (div_le_self hU h1).trans hU'
    apply (le_div_iff₀ (pow_pos hL₀ _)).mpr
    have hh' := (le_div_iff₀ hL₀).1 hLE
    nlinarith only [hh']
  have hdEq : 32*d = 32+(mod64Residue ℓ:ℝ)/2 := by dsimp [d,dEll]; ring
  change |tEll ℓ α - (α-(α^2+32+(mod64Residue ℓ:ℝ)/2)/L)| ≤ _
  rw [show α^2+32+(mod64Residue ℓ:ℝ)/2 = α^2+32*d by rw [hdEq]; ring]
  change |E| ≤ 2113/L^2
  rwa [abs_of_nonneg h0]

end FermatRank
