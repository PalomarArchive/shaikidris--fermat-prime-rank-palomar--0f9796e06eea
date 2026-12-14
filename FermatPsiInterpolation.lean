module
public import FermatPsiFourthMoment

@[expose] public section

/-!
# Interpolation of the truncated zeta primitive

On a unit interval, subtract the tangent before comparing with the
chord. The cost per zero is of order (T+1)/n even without a zero-free
region. A direct Lipschitz estimate would lose the factor 1/n.
-/

namespace FermatRank

open Finset
open scoped Classical

private theorem cpow_tangent_remainder {ρ : ℂ} {n x : ℝ}
    (hn : 1 ≤ n) (hx : x ∈ Set.Icc n (n+1)) (hp : 0 < ρ.re) (hq : ρ.re < 1) :
    ‖((x:ℂ)^ρ/ρ - (x:ℂ)*(n:ℂ)^(ρ-1)) -
      ((n:ℂ)^ρ/ρ - (n:ℂ)*(n:ℂ)^(ρ-1))‖ ≤ ‖ρ-1‖/n := by
  have hn0 : 0 < n := by linarith
  have hz : ρ ≠ 0 := by intro h; simp [h] at hp
  have hz' : ρ-1 ≠ 0 := sub_ne_zero.mpr (by intro h; simp [h] at hq)
  have hb (t : ℝ) (ht : t ∈ Set.Icc n (n+1)) :
      ‖(ρ-1)*(t:ℂ)^(ρ-1-1)‖ ≤ ‖ρ-1‖ / n := by
    have ht0 := hn0.trans_le ht.1
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0, div_eq_mul_inv]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    calc
      _ ≤ t^(-1:ℝ) := Real.rpow_le_rpow_of_exponent_le (hn.trans ht.1) (by
        simp only [Complex.sub_re,Complex.one_re]; linarith)
      _ ≤ _ := by rw [Real.rpow_neg_one]; exact inv_anti₀ hn0 ht.1
  have hd (t : ℝ) (ht : t ∈ Set.Icc n (n+1)) :
      HasDerivWithinAt (fun u : ℝ => (u:ℂ)^(ρ-1)) ((ρ-1)*(t:ℂ)^(ρ-1-1))
        (Set.Icc n (n+1)) t :=
    (hasDerivAt_ofReal_cpow_const (hn0.trans_le ht.1).ne' hz').hasDerivWithinAt
  have he (t : ℝ) (ht : t ∈ Set.Icc n (n+1)) :
      ‖(t:ℂ)^(ρ-1) - (n:ℂ)^(ρ-1)‖ ≤ ‖ρ-1‖/n := by
    have hh := (convex_Icc n (n+1)).norm_image_sub_le_of_norm_hasDerivWithin_le
      hd hb (Set.left_mem_Icc.mpr (by linarith : n ≤ n+1)) ht
    apply hh.trans
    exact mul_le_of_le_one_right (by positivity) (by
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht.1)]; linarith [ht.2])
  have hf (t : ℝ) (ht : t ∈ Set.Icc n (n+1)) :
      HasDerivWithinAt (fun u : ℝ => (u:ℂ)^ρ/ρ - (u:ℂ)*(n:ℂ)^(ρ-1))
        ((t:ℂ)^(ρ-1) - (n:ℂ)^(ρ-1)) (Set.Icc n (n+1)) t := by
    have h := (hasDerivAt_ofReal_cpow_const (hn0.trans_le ht.1).ne' hz).div_const ρ
    rw [mul_comm ρ, mul_div_cancel_right₀ _ hz] at h
    have hr : HasDerivAt (fun u : ℝ => (u:ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
    have hd' := hr.mul_const ((n:ℂ)^(ρ-1))
    rw [one_mul] at hd'
    exact (h.sub hd').hasDerivWithinAt
  have H := (convex_Icc n (n+1)).norm_image_sub_le_of_norm_hasDerivWithin_le
    hf he (Set.left_mem_Icc.mpr (by linarith : n ≤ n+1)) hx
  exact H.trans (mul_le_of_le_one_right (by positivity) (by
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hx.1)]; linarith [hx.2]))

private theorem cpow_chord_remainder {ρ : ℂ} {n x T : ℝ}
    (hn : 1 ≤ n) (hx : x ∈ Set.Icc n (n+1)) (hp : 0 < ρ.re) (hq : ρ.re < 1)
    (hi : |ρ.im| ≤ T) :
    ‖(x:ℂ)^ρ/ρ - (n:ℂ)^ρ/ρ -
      ((x-n:ℝ):ℂ)*((((n+1:ℝ):ℂ)^ρ)/ρ - (n:ℂ)^ρ/ρ)‖ ≤ 2*(T+1)/n := by
  let f (u : ℝ) := (u:ℂ)^ρ/ρ
  let g (u : ℝ) := f u - (u:ℂ)*(n:ℂ)^(ρ-1)
  have h₁ : ‖g x - g n‖ ≤ ‖ρ-1‖/n := cpow_tangent_remainder hn hx hp hq
  have h₂ : ‖g (n+1) - g n‖ ≤ ‖ρ-1‖/n :=
    cpow_tangent_remainder hn (Set.right_mem_Icc.mpr (by linarith)) hp hq
  have h₃ : ‖((x-n:ℝ):ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hx.1)]
    linarith [hx.2]
  have h₄ : ‖ρ-1‖ ≤ T+1 := by
    apply (Complex.norm_le_abs_re_add_abs_im _).trans
    simp only [Complex.sub_re,Complex.one_re, Complex.sub_im, Complex.one_im,sub_zero,
      abs_of_neg (sub_neg.mpr hq)]
    linarith
  change ‖f x - f n - ((x-n:ℝ):ℂ)*(f (n+1)-f n)‖ ≤ _
  rw [show f x - f n - ((x-n:ℝ):ℂ)*(f (n+1)-f n) =
    (g x - g n) - ((x-n:ℝ):ℂ)*(g (n+1)-g n) by dsimp [g]; push_cast; ring]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul]
  have H := add_le_add h₁ (mul_le_mul h₃ h₂ (norm_nonneg _) (by positivity))
  rw [one_mul,← two_mul,← mul_div_assoc] at H
  exact H.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left h₄ (by norm_num)) (by linarith))

/-- With multiplicities, the interpolation error is bounded by the
weighted number of zeros times the uniform per-zero bound. -/
theorem fermatZetaPrimitive_chord_bound {T n x : ℝ}
    (hn : 1 ≤ n) (hx : x ∈ Set.Icc n (n+1)) :
    ‖fermatZetaPrimitive T x - fermatZetaPrimitive T n -
      ((x-n:ℝ):ℂ)*(fermatZetaPrimitive T (n+1)-fermatZetaPrimitive T n)‖ ≤
      2*(T+1)/n * ∑ ρ ∈ fermatZetaZeros T, (riemannZeta.order ρ : ℝ) := by
  unfold fermatZetaPrimitive
  rw [← sum_sub_distrib, ← sum_sub_distrib, mul_sum, ← sum_sub_distrib, mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum ?_)
  intro ρ hρ
  have h : ρ ∈ riemannZeta.zeroes_rect (Set.Ioo 0 1) (Set.Icc (-T) T) := by
    simpa only [fermatZetaZeros,Set.Finite.mem_toFinset] using hρ
  have ho := fermatZetaZeros_order_nonneg hρ
  rw [← sub_mul,← sub_mul,← mul_assoc,← sub_mul,norm_mul,Complex.norm_intCast,
    abs_of_nonneg ho]
  exact mul_le_mul_of_nonneg_right
    (cpow_chord_remainder hn hx h.1.1 h.1.2 (abs_le.mpr h.2.1)) ho

/-- Interpolate the two endpoint errors, allowing the full jump of
the Chebyshev function at the next integer. -/
theorem fermatPsi_cell_bound {T x E R : ℝ} {m : ℕ} (hm : 1 ≤ (m:ℝ))
    (hx : x ∈ Set.Ico (m:ℝ) (m+1))
    (h₀ : |Chebyshev.psi (m:ℝ)-m+(fermatZetaPrimitive T m).re| ≤ E)
    (h₁ : |Chebyshev.psi ((m:ℝ)+1)-(m+1:ℝ)+(fermatZetaPrimitive T (m+1)).re| ≤ E)
    (hr : 2*(T+1)/(m:ℝ) * (∑ ρ ∈ fermatZetaZeros T, (riemannZeta.order ρ : ℝ)) ≤ R) :
    |Chebyshev.psi x-x+(fermatZetaPrimitive T x).re| ≤ E+Real.log (m+1:ℝ)+R := by
  have hpsi : Chebyshev.psi x = Chebyshev.psi (m:ℝ) := by
    rw [Chebyshev.psi_eq_psi_coe_floor x,(Nat.floor_eq_iff ((Nat.cast_nonneg m).trans hx.1)).mpr hx]
  have hstep := psi_sub_le_floor_difference_mul_log (Nat.cast_nonneg m)
    (by linarith : (m:ℝ) ≤ m+1)
  rw [show (m:ℝ)+1 = ((m+1 : ℕ):ℝ) by simp, Nat.floor_natCast,
      Nat.floor_natCast, Nat.add_sub_cancel_left,Nat.cast_one,one_mul,Nat.cast_add,
      Nat.cast_one] at hstep
  have hinc := Chebyshev.psi_mono (by linarith : (m:ℝ) ≤ m+1)
  have hr' := (Complex.abs_re_le_norm _).trans
    ((fermatZetaPrimitive_chord_bound (T := T) hm ⟨hx.1,hx.2.le⟩).trans hr)
  simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero] at hr'
  have hd := sub_nonneg.mpr hx.1
  have hd' : 0 ≤ 1-(x-m) := by linarith [hx.2]
  have hinc' := mul_le_of_le_one_left (sub_nonneg.mpr hinc)
    (show x-(m:ℝ) ≤ 1 by linarith [hx.2])
  rw [hpsi]
  obtain ⟨h0l,h0r⟩ := abs_le.mp h₀
  obtain ⟨h1l,h1r⟩ := abs_le.mp h₁
  apply abs_le.mpr
  constructor
  · linarith only [mul_le_mul_of_nonneg_left h0l hd',mul_le_mul_of_nonneg_left h1l hd,
      hinc', hstep, (abs_le.mp hr').1]
  · linarith only [mul_le_mul_of_nonneg_left h0r hd',mul_le_mul_of_nonneg_left h1r hd,
      mul_nonneg hd (sub_nonneg.mpr hinc), hstep,hinc, (abs_le.mp hr').2]

end FermatRank
