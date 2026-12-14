module
public import PrimeOrdinaryHorizontalPointBound
public import PrimeOrdinaryPoleClass
public import BombieriVinogradov.Proof.SiegelWalfisz.ZeroFree.RiemannXiDivisorStrip
public import BombieriVinogradov.Helpers.RealAnalysis.LogOverOnePlusAbsContinuity
public import BombieriVinogradov.Helpers.RealAnalysis.LogOverOnePlusAbsIntegral
public import BombieriVinogradov.Proof.SiegelWalfisz.ExplicitFormula.PerronSeries.Definitions

@[expose] public section

namespace PrimeShifts
open BombieriVinogradov.SiegelWalfisz
open Real

/-- On the fixed left side the real parts alone separate the contour from
every xi zero. No height selection or critical-line hypothesis is needed. -/
theorem ordinary_left_logDeriv :
    ∃ A C : ℝ, 0 < A ∧ 0 < C ∧ ∀ s : ℂ, s.re = -1/2 →
      ‖logDeriv riemannZeta s‖ ≤ A + C * log (|s.im| + 2) := by
  obtain ⟨B,D,B',D',E,F,Z,C,hB,hD,hB',hD',hE,hF,hZ,hC,h⟩ :=
    exists_zeta_contour_point_bound_of_distance
  refine ⟨8*B+24*B'+16*E+Z+2,8*D+24*D'+16*F+2*C,by positivity,by positivity,?_⟩
  intro s hs
  have hs0 : s ≠ 0 := by intro he; rw [he] at hs; norm_num at hs
  have hs1 : s ≠ 1 := by intro he; rw [he] at hs; norm_num at hs
  have hz : riemannZeta s ≠ 0 := by
    intro hzero
    linarith [zeta_zero_re_pos_of_neg_one_lt (by linarith : -1 < s.re) hs0 hzero]
  have hp : 1 ≤ ‖s-1‖ := by
    have hi := (abs_le.mp (Complex.abs_re_le_norm (s-1))).1
    rw [Complex.sub_re,Complex.one_re] at hi
    linarith
  have hsep (p : RiemannXiDivisorZeroIndex) : 1/2 ≤ ‖s - riemannXiDivisorZeroValue p‖ := by
    have hi := (abs_le.mp (Complex.abs_re_le_norm (s - riemannXiDivisorZeroValue p))).1
    rw [Complex.sub_re] at hi
    linarith [(riemannXiDivisorZeroValue_re_mem_Ioo p).1]
  refine (h s.im (1/2) s (by norm_num) rfl (by linarith) (by linarith)
    hp hs0 hs1 hz hsep).trans ?_
  exact le_of_eq (by ring)

/-- An absolute bound for the left-side integral, uniform in x ≥ 1.
The integral of the logarithmic weight costs two powers of log T. -/
theorem ordinary_left_integral :
    ∃ A C : ℝ, 0 < A ∧ 0 < C ∧ ∀ x : ℕ, 0 < x → ∀ T : ℝ, 0 ≤ T →
      ‖VIntegral' (fun s : ℂ => logDeriv riemannZeta s * (-((x:ℂ)^s/s)))
        (-(1:ℝ)/2) (-T) T‖ ≤ 12 * (A + C * log (T + 2)) * log (T + 1) := by
  obtain ⟨A,C,hA,hC,h⟩ := ordinary_left_logDeriv
  refine ⟨A,C,hA,hC,?_⟩
  intro x hx T hT
  have hx1 : (1:ℝ) ≤ x := by exact_mod_cast (show 1 ≤ x by omega)
  let path : ℝ → ℂ := fun t => ((-(1:ℝ)/2 : ℝ) : ℂ) + (t:ℂ)*Complex.I
  let g : ℝ → ℂ := fun t => logDeriv riemannZeta (path t) * (-((x:ℂ)^(path t)/path t))
  let W : ℝ → ℝ := fun t => (A + C * log (|t| + 2)) * (6 / (|t| + 1))
  have hpoint (t : ℝ) : ‖g t‖ ≤ W t := by
    have hs : (path t).re = -1/2 := by simp [path]
    have hi : (path t).im = t := by simp [path]
    have hl := h (path t) hs
    rw [hi] at hl
    have hre := Complex.abs_re_le_norm (path t)
    have him := Complex.abs_im_le_norm (path t)
    rw [hs,abs_of_neg (by norm_num : -(1:ℝ)/2 < 0)] at hre
    rw [hi] at him
    have h0 : 0 < ‖path t‖ := by linarith
    have hxpow : ‖(x:ℂ)^(path t)‖ ≤ 1 := by
      rw [Complex.norm_natCast_cpow_of_pos hx,hs]
      exact Real.rpow_le_one_of_one_le_of_nonpos hx1 (by norm_num)
    unfold g W
    rw [norm_mul, norm_neg, norm_div]
    refine mul_le_mul hl ?_ (by positivity) ((norm_nonneg _).trans hl)
    refine (div_le_div_of_nonneg_right hxpow h0.le).trans ?_
    exact (div_le_div_iff₀ h0 (by positivity)).mpr (by linarith)
  have hInt : ‖∫ t in -T..T, g t‖ ≤ ∫ t in -T..T, W t :=
    intervalIntegral.norm_integral_le_of_norm_le (by linarith)
      (Filter.Eventually.of_forall fun t _ => hpoint t)
      (BombieriVinogradov.RealAnalysis.intervalIntegrable_log_weight_div_abs_add_one A C T)
  have hmain := hInt.trans
    (BombieriVinogradov.RealAnalysis.intervalIntegral_log_weight_div_abs_add_one_le A C T hC.le hT)
  have heq : VIntegral' (fun s : ℂ => logDeriv riemannZeta s * (-((x:ℂ)^s/s)))
      (-(1:ℝ)/2) (-T) T =
      (1 / (2 * (π : ℂ) * Complex.I)) * Complex.I * (∫ t in -T..T, g t) := by
    simp only [VIntegral', VIntegral, smul_eq_mul]
    dsimp [g,path]
    ring_nf
  rw [heq,norm_mul,norm_mul,norm_div,norm_mul,norm_mul,Complex.norm_I,
    Complex.norm_real,Real.norm_of_nonneg Real.pi_pos.le,norm_one]
  refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans hmain
  have ht : ‖(2:ℂ)‖ = 2 := by norm_num
  rw [ht, mul_one, mul_one]
  exact (div_le_iff₀ (by positivity)).mpr (by linarith [Real.pi_gt_three])

end PrimeShifts
