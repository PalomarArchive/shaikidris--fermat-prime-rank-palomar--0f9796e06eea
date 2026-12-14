module
public import FermatHeightEnergy

@[expose] public section

/-! # Second moment retaining the logarithmic loss on RH -/

namespace FermatRank
open Filter Finset MeasureTheory
open scoped Classical ENNReal Topology

/-- Combine the integral bound for low ordinates with the denominator
in the exact coefficient for high ordinates. -/
theorem norm_fermatPsiZeroCoefficient_weight_le {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1)
    {p : ℂ} (hp : 0 < p.re) (hp' : p.re ≤ 1) :
    ‖fermatPsiZeroCoefficient d p‖ ≤ 4*d*fermatHeightWeight d p.im := by
  have hp0 : p ≠ 0 := by intro h; simp [h] at hp
  have hh := norm_fermatPsiZeroCoefficient_le hd.le hp hp'
  have hhigh : ‖fermatPsiZeroCoefficient d p‖ * |p.im| ≤ 3 := by
    refine (mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm p) (norm_nonneg _)).trans ?_
    rw [fermatPsiZeroCoefficient,norm_div,div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hp0)]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one,Complex.norm_cpow_eq_rpow_re_of_pos (by positivity : 0 < 1+d)]
    have hpow := Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ 1+d) hp'
    rw [Real.rpow_one] at hpow
    linarith
  rw [fermatHeightWeight, ← mul_div_assoc, mul_one]
  apply (le_div_iff₀ (by positivity : 0 < 1+d*|p.im|)).2
  linarith only [hh,mul_le_mul_of_nonneg_left hhigh hd.le]

/-- The second moment depends only logarithmically on the truncation height. -/
theorem exists_fermatPsiSecondMoment_log_rh (hRH : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ (T d X : ℝ), 1 ≤ T → 1 ≤ X → 0 < d → d ≤ 1 →
      fermatPsiNormMoment X 2 (fermatPsiZeroSum (fermatZetaZeros T) d) ≤
        ENNReal.ofReal (C*d*X^2*(Real.log (T+3)+1)^2) := by
  obtain ⟨K,hK,hKernel⟩ := exists_fermat_gaussian_exponentialSum_sq_le_unit_energy
  obtain ⟨B,D,hB,hD,hE⟩ := exists_fermat_height_energy_le_log_sq
  refine ⟨3*Real.exp 4*K*16*8*(8*(B+D))^2,by positivity,?_⟩
  intro T d X hT hX hd hd'
  have hL : 0 ≤ Real.log (T+3) := Real.log_nonneg (by linarith)
  have hlog : 8*(B+D*Real.log (T+3)) ≤ 8*(B+D)*(Real.log (T+3)+1) := by
    nlinarith only [hD, mul_nonneg hB.le hL]
  let s := fermatZetaZeros T
  let a (ρ : ℂ) := fermatPsiZeroCoefficient d ρ*(X : ℂ)^ρ*(riemannZeta.order ρ : ℂ)
  let m (ρ : ℂ) := (riemannZeta.order ρ : ℝ)
  let b (ρ : ℂ) := fermatHeightWeight d ρ.im * m ρ
  have hX₀ : 0 < X := zero_lt_one.trans_le hX
  have hs : s ⊆ fermatZetaZeros T := Subset.rfl
  have hρ (p : ℂ) (hp : p ∈ s) : 0 < p.re ∧ p.re ≤ 1/2 :=
    ⟨(fermatZetaZeros_realPart (hs hp)).1,(fermatZetaZeros_re_eq_half_of_RH hRH (hs hp)).le⟩
  have hm (p : ℂ) (hp : p ∈ s) : 0 ≤ m p := fermatZetaZeros_order_nonneg (hs hp)
  have hb (p : ℂ) (hp : p ∈ s) : 0 ≤ b p := mul_nonneg (fermatHeightWeight_nonneg hd.le _) (hm p hp)
  let A := 4*d * Real.sqrt X
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have ha (p : ℂ) (hp : p ∈ s) : ‖a p‖ ≤ A*b p := by
    have hpow : X^p.re ≤ Real.sqrt X := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le hX (hρ p hp).2
    rw [show ‖a p‖ = ‖fermatPsiZeroCoefficient d p‖*X^p.re*m p by
      simp only [a,m,norm_mul,Complex.norm_intCast,abs_of_nonneg (hm p hp),
        Complex.norm_cpow_eq_rpow_re_of_pos hX₀]]
    refine (mul_le_mul_of_nonneg_right
      (mul_le_mul (norm_fermatPsiZeroCoefficient_weight_le hd hd' (hρ p hp).1
        (by linarith [(hρ p hp).2])) hpow (Real.rpow_nonneg hX₀.le _)
        (mul_nonneg (by positivity) (fermatHeightWeight_nonneg hd.le _))) (hm p hp)).trans_eq ?_
    dsimp only [A,b]
    ring
  have hG := hKernel s id a b A hA hb (fun p hp => by
    change |p.re| ≤ 2
    rw [abs_of_pos (hρ p hp).1]
    linarith [(hρ p hp).2]) ha
  refine (fermatPsiMoment_log_le 2 hs hX (integrable_gaussian_exponentialSum_sq s id a)).trans
    (ENNReal.ofReal_le_ofReal ?_)
  let E := ∑ p ∈ s, ∑ q ∈ s, if |p.im-q.im| ≤ 1 then b p*b q else 0
  have hE' : d*E ≤ 8*(8*(B+D)*(Real.log (T+3)+1))^2 :=
    (hE T d hT hd hd').trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hlog 2) (by norm_num))
  calc
    _ ≤ (3*X*Real.exp 4)*(K*A^2*E) := mul_le_mul_of_nonneg_left hG (by positivity)
    _ = (3*Real.exp 4*K*16*d*X^2)*(d*E) := by
      rw [show A^2 = (4*d)^2*X by simp only [A,mul_pow,Real.sq_sqrt hX₀.le]]
      ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hE' (by positivity :
      0 ≤ 3*Real.exp 4*K*16*d*X^2)).trans_eq (by ring)

end FermatRank
