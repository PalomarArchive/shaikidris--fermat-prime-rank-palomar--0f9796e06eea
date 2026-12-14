module
public import FermatZeroEnergyConvolution
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
@[expose] public section

/-! # Gaussian estimates for finite sums of complex exponentials -/

namespace FermatRank

open Finset MeasureTheory Complex
open scoped Classical

/-- An absolute Gaussian kernel constant on the real-part range needed for the fourth moment. -/
noncomputable def fermatGaussianConstant : ℝ :=
  8 * Real.exp 4 * (1 + ‖(Real.pi : ℂ) ^ (1 / 2 : ℂ)‖)

theorem fermatGaussianConstant_pos : 0 < fermatGaussianConstant := by
  unfold fermatGaussianConstant
  positivity

private noncomputable def gaussianExponential (z : ℂ) (v : ℝ) : ℂ :=
  Complex.exp (-(v : ℂ)^2+z*v)

private theorem gaussianExponential_integrable (z : ℂ) :
    Integrable (gaussianExponential z) := by
  change Integrable (fun v : ℝ => Complex.exp (-(v : ℂ)^2+z*v))
  simpa only [neg_one_mul,add_zero] using
    (integrable_cexp_quadratic' (b := (-1 : ℂ)) (by norm_num) z 0)

private theorem norm_integral_gaussianExponential_le (z : ℂ) (hz : |z.re| ≤ 4) :
    ‖∫ v : ℝ, gaussianExponential z v‖ ≤
      fermatGaussianConstant * fermatFrequencyKernel z.im := by
  have hFormula : (∫ v : ℝ, gaussianExponential z v) =
      (Real.pi : ℂ)^(1/2 : ℂ) * Complex.exp (z^2/4) := by
    convert integral_cexp_quadratic (b := (-1 : ℂ)) (by norm_num) z 0 using 1
    · simp only [gaussianExponential,neg_one_mul,add_zero]
    · simp [div_neg]
  have hRe : (z^2/4).re = (z.re^2-z.im^2)/4 := by
    rw [Complex.div_ofNat_re,pow_two,Complex.mul_re]
    ring
  have hReLe : (z^2/4).re ≤ 4-z.im^2/4 := by
    rw [hRe]
    have hp := pow_le_pow_left₀ (abs_nonneg z.re) hz 2
    rw [sq_abs] at hp
    linarith
  have hSquare : (1+|z.im|)^2 ≤ 8*Real.exp (z.im^2/4) := by
    have h := sq_nonneg (|z.im|-1)
    have h' := Real.add_one_le_exp (z.im^2/4)
    nlinarith only [h,h',sq_abs z.im]
  have hDecay : Real.exp (-(z.im^2/4)) ≤ 8*fermatFrequencyKernel z.im := by
    unfold fermatFrequencyKernel
    rw [← mul_div_assoc,mul_one]
    apply (le_div_iff₀ (by positivity)).2
    calc
      _ ≤ Real.exp (-(z.im^2/4))*(8*Real.exp (z.im^2/4)) :=
        mul_le_mul_of_nonneg_left hSquare (Real.exp_pos _).le
      _ = 8 := by
        rw [← mul_left_comm,← Real.exp_add,neg_add_cancel,Real.exp_zero,mul_one]
  rw [hFormula,norm_mul,Complex.norm_exp]
  calc
    _ ≤ ‖(Real.pi : ℂ) ^ (1 / 2 : ℂ)‖ * Real.exp (4-z.im^2/4) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hReLe) (norm_nonneg _)
    _ ≤ _ := by
      rw [sub_eq_add_neg,Real.exp_add]
      apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hDecay
        (Real.exp_pos _).le) (norm_nonneg _))
      change _ ≤ (8 * Real.exp 4 * (1 + ‖(Real.pi : ℂ) ^ (1 / 2 : ℂ)‖)) * _
      ring_nf
      have hk : 0 ≤ fermatFrequencyKernel z.im := by unfold fermatFrequencyKernel; positivity
      linarith only [mul_nonneg (mul_nonneg hk (Real.exp_pos 4).le) (show (0 : ℝ) ≤ 8 by norm_num)]

/-- Finite sum of complex exponentials, with an arbitrary real argument. -/
noncomputable def fermatExponentialSum {ι : Type} (s : Finset ι) (z a : ι → ℂ) (v : ℝ) : ℂ :=
  ∑ i ∈ s, a i * Complex.exp (z i * v)

private theorem gaussian_exponentialSum_expansion {ι : Type}
    (s : Finset ι) (z a : ι → ℂ) (v : ℝ) :
    ((Real.exp (-v^2) * ‖fermatExponentialSum s z a v‖^2 : ℝ) : ℂ) =
      ∑ i ∈ s, ∑ j ∈ s, a i * star (a j) * gaussianExponential (z i + star (z j)) v := by
  simp only [Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_exp,Complex.ofReal_neg,
    ← Complex.mul_conj',fermatExponentialSum,map_sum,map_mul,← Complex.exp_conj,Complex.conj_ofReal,
    mul_sum,sum_mul]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [gaussianExponential,add_mul,← add_assoc,Complex.exp_add,Complex.exp_add]
  simp only [show ∀ w : ℂ, star w = (starRingEnd ℂ) w from fun _ => rfl]
  ring

/-- The Gaussian square density is integrable for every finite complex exponential sum. -/
theorem integrable_gaussian_exponentialSum_sq {ι : Type}
    (s : Finset ι) (z a : ι → ℂ) :
    Integrable (fun v : ℝ => Real.exp (-v^2) * ‖fermatExponentialSum s z a v‖^2) := by
  have h : Integrable (fun v : ℝ =>
      ∑ i ∈ s, ∑ j ∈ s, a i * star (a j) * gaussianExponential (z i + star (z j)) v) :=
    integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ =>
      (gaussianExponential_integrable _).const_mul _))
  convert h.re using 1
  funext v
  rw [← gaussian_exponentialSum_expansion]
  rfl

/-- The Gaussian square integral is controlled by the unit energy of the imaginary parts. -/
theorem exists_fermat_gaussian_exponentialSum_sq_le_unit_energy :
    ∃ K : ℝ, 0 < K ∧ ∀ {ι : Type} (s : Finset ι) (z a : ι → ℂ)
        (weight : ι → ℝ) (A : ℝ),
      0 ≤ A → (∀ i ∈ s, 0 ≤ weight i) →
      (∀ i ∈ s, |(z i).re| ≤ 2) → (∀ i ∈ s, ‖a i‖ ≤ A * weight i) →
      (∫ v : ℝ, Real.exp (-v^2) * ‖fermatExponentialSum s z a v‖^2) ≤
        K*A^2 * ∑ i ∈ s, ∑ j ∈ s,
          if |(z i).im-(z j).im| ≤ 1 then weight i*weight j else 0 := by
  obtain ⟨K, hK, hDiscrete⟩ := exists_fermat_frequency_convolution_le_unit_energy
  refine ⟨fermatGaussianConstant*K, mul_pos fermatGaussianConstant_pos hK, ?_⟩
  intro ι s z a weight A hA hw hz ha
  let f (i j : ι) (v : ℝ) := a i * star (a j) * gaussianExponential (z i + star (z j)) v
  have hf (i j : ι) : Integrable (f i j) := (gaussianExponential_integrable _).const_mul _
  calc
    _ = (∑ i ∈ s, ∑ j ∈ s, ∫ v : ℝ, f i j v).re := by
      simp_rw [← integral_finsetSum s (fun j _ => hf _ j)]
      rw [← integral_finsetSum s (fun i _ => integrable_finsetSum s (fun j _ => hf i j))]
      change _ = @RCLike.re ℂ _ _
      rw [← integral_re (integrable_finsetSum s (fun i _ => integrable_finsetSum s (fun j _ => hf i j)))]
      apply integral_congr_ae
      filter_upwards with v
      change _ = Complex.re _
      conv_lhs => rw [← Complex.ofReal_re (Real.exp (-v^2)*‖fermatExponentialSum s z a v‖^2)]
      rw [gaussian_exponentialSum_expansion]
    _ ≤ ‖∑ i ∈ s, ∑ j ∈ s, ∫ v : ℝ, f i j v‖ := Complex.re_le_norm _
    _ ≤ ∑ i ∈ s, ∑ j ∈ s, ‖∫ v : ℝ, f i j v‖ :=
      (norm_sum_le _ _).trans (sum_le_sum (fun i _ => norm_sum_le _ _))
    _ ≤ fermatGaussianConstant*A^2 *
        ∑ i ∈ s, ∑ j ∈ s, weight i*weight j*fermatFrequencyKernel ((z i).im-(z j).im) := by
      simp only [mul_sum]
      apply sum_le_sum
      intro i hi
      apply sum_le_sum
      intro j hj
      have hRe : |(z i + star (z j)).re| ≤ 4 := by
        simp only [Complex.add_re,show ∀ w : ℂ, star w = (starRingEnd ℂ) w from fun _ => rfl,Complex.conj_re]
        exact (abs_add_le ..).trans (by linarith only [hz i hi,hz j hj])
      have hG := norm_integral_gaussianExponential_le _ hRe
      simp only [Complex.add_im,show ∀ w : ℂ, star w = (starRingEnd ℂ) w from fun _ => rfl,Complex.conj_im,← sub_eq_add_neg] at hG
      dsimp only [f]
      rw [integral_const_mul,norm_mul,norm_mul,norm_star]
      have hij : ‖a i‖*‖a j‖ ≤ A*weight i*(A*weight j) :=
        mul_le_mul (ha i hi) (ha j hj) (norm_nonneg _) (mul_nonneg hA (hw i hi))
      exact (mul_le_mul hij hG (norm_nonneg _) (mul_nonneg (mul_nonneg hA (hw i hi)) (mul_nonneg hA (hw j hj)))).trans_eq
        (by ring)
    _ ≤ _ := by
      simpa only [mul_assoc,mul_left_comm] using mul_le_mul_of_nonneg_left
        (hDiscrete s (fun i => (z i).im) weight hw)
        (mul_nonneg fermatGaussianConstant_pos.le (sq_nonneg A))

end FermatRank
