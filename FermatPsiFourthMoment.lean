module
public import FermatGaussianFrequency
public import FermatPsiZeroEnergy
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
@[expose] public section

/-! # The fourth-moment convolution for the actual relative zeta sums -/

namespace FermatRank

open Finset MeasureTheory Filter
open scoped Classical ENNReal Topology

/-- The relative explicit-formula coefficient is bounded by the relative length
throughout the strip `0 < Re ρ ≤ 1`, uniformly in the imaginary part. -/
theorem norm_fermatPsiZeroCoefficient_le {d : ℝ} {ρ : ℂ}
    (hd : 0 ≤ d) (hρ₀ : 0 < ρ.re) (hρ₁ : ρ.re ≤ 1) :
    ‖fermatPsiZeroCoefficient d ρ‖ ≤ d := by
  have hρ : ρ ≠ 0 := by
    intro h
    simp [h] at hρ₀
  have hder (t : ℝ) (ht : t ∈ Set.Icc 1 (1+d)) :
      HasDerivWithinAt (fun u : ℝ => (u : ℂ)^ρ/ρ) ((t : ℂ)^(ρ-1))
        (Set.Icc 1 (1+d)) t := by
    have ht₀ : 0 < t := zero_lt_one.trans_le ht.1
    have he := (hasDerivAt_ofReal_cpow_const ht₀.ne' hρ).div_const ρ
    rw [mul_comm ρ, mul_div_cancel_right₀ _ hρ] at he
    exact he.hasDerivWithinAt
  have hb (t : ℝ) (ht : t ∈ Set.Icc 1 (1+d)) : ‖(t : ℂ)^(ρ-1)‖ ≤ 1 := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans_le ht.1),
      Complex.sub_re,Complex.one_re]
    calc
      _ ≤ t^(0 : ℝ) := Real.rpow_le_rpow_of_exponent_le ht.1 (by linarith)
      _ = 1 := Real.rpow_zero t
  have H := (convex_Icc (1 : ℝ) (1+d)).norm_image_sub_le_of_norm_hasDerivWithin_le
    hder hb (Set.left_mem_Icc.mpr (by linarith : 1 ≤ 1+d))
      (Set.right_mem_Icc.mpr (by linarith : 1 ≤ 1+d))
  simpa [fermatPsiZeroCoefficient,sub_div,Real.norm_eq_abs,abs_of_nonneg hd] using H

theorem fermatZetaZeros_realPart {T : ℝ} {ρ : ℂ} (hρ : ρ ∈ fermatZetaZeros T) :
    0 < ρ.re ∧ ρ.re < 1 := by
  have h : ρ ∈ riemannZeta.zeroes_rect (Set.Ioo 0 1) (Set.Icc (-T) T) := by
    simpa only [fermatZetaZeros,Set.Finite.mem_toFinset] using hρ
  exact h.1

theorem fermatZetaZeros_order_nonneg {T : ℝ} {ρ : ℂ} (hρ : ρ ∈ fermatZetaZeros T) :
    0 ≤ (riemannZeta.order ρ : ℝ) := by
  have hn : ρ ≠ 1 := by
    intro he
    have hr := (fermatZetaZeros_realPart hρ).2
    simp [he] at hr
  have h := (riemannZeta_analyticOn_compl_one ρ hn).meromorphicOrderAt_nonneg
  have hint : 0 ≤ riemannZeta.order ρ := by
    unfold riemannZeta.order
    exact (WithTop.le_untopD_iff (a := 0) (fun _ => le_rfl)).2 h
  exact_mod_cast hint

private theorem fermatExponentialSum_prod_square (s : Finset ℂ) (a : ℂ → ℂ) (v : ℝ) :
    fermatExponentialSum (s ×ˢ s) (fun p => p.1+p.2) (fun p => a p.1*a p.2) v =
      (fermatExponentialSum s id a v)^2 := by
  unfold fermatExponentialSum
  rw [Finset.sum_product,pow_two,sum_mul]
  simp only [Finset.mul_sum,id_eq,add_mul,Complex.exp_add]
  apply sum_congr rfl
  intro ρ _
  apply sum_congr rfl
  intro ρ' _
  ring

private theorem fermatPsiZeroSum_mul_exp (s : Finset ℂ) {X : ℝ} (hX : 0 < X) (d v : ℝ) :
    fermatPsiZeroSum s d (X*Real.exp v) =
      fermatExponentialSum s id (fun ρ =>
        fermatPsiZeroCoefficient d ρ*(X : ℂ)^ρ*(riemannZeta.order ρ : ℂ)) v := by
  unfold fermatPsiZeroSum fermatExponentialSum
  apply sum_congr rfl
  intro ρ _
  have he : ((Real.exp v : ℝ) : ℂ)^ρ = Complex.exp (ρ*v) := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos v).ne'),
      ← Complex.ofReal_log (Real.exp_pos v).le,Real.log_exp,mul_comm]
  rw [Complex.ofReal_mul,Complex.mul_cpow_ofReal_nonneg hX.le (Real.exp_pos v).le,he,id_eq]
  ring

private theorem fermatPsiStripEnergy_le {T σ w : ℝ} :
    (∑ p ∈ fermatPsiStripZeros T σ w ×ˢ fermatPsiStripZeros T σ w,
      ∑ q ∈ fermatPsiStripZeros T σ w ×ˢ fermatPsiStripZeros T σ w,
        if |(p.1+p.2).im-(q.1+q.2).im| ≤ 1 then
          ((riemannZeta.order p.1 : ℝ)*(riemannZeta.order p.2 : ℝ)) *
            ((riemannZeta.order q.1 : ℝ)*(riemannZeta.order q.2 : ℝ)) else 0) ≤
        fermatPsiZeroEnergy σ T := by
  let s := fermatPsiStripZeros T σ w
  let t := (fermatZetaZeros T).filter (fun ρ => σ ≤ ρ.re)
  have hs : s ⊆ t := fun ρ hρ =>
    mem_filter.mpr ⟨(mem_filter.mp hρ).1,(mem_filter.mp hρ).2.1⟩
  have ht : t ⊆ fermatZetaZeros T := filter_subset _ _
  have hp : s ×ˢ s ⊆ t ×ˢ t := fun p hp =>
    mem_product.mpr ⟨hs (mem_product.mp hp).1,hs (mem_product.mp hp).2⟩
  let term (p q : ℂ × ℂ) :=
    if |(p.1+p.2).im-(q.1+q.2).im| ≤ 1 then
      ((riemannZeta.order p.1 : ℝ)*(riemannZeta.order p.2 : ℝ)) *
        ((riemannZeta.order q.1 : ℝ)*(riemannZeta.order q.2 : ℝ)) else 0
  have hterm (p q : ℂ × ℂ) (h₁ : p ∈ t ×ˢ t) (h₂ : q ∈ t ×ˢ t) : 0 ≤ term p q := by
    have h₁a := fermatZetaZeros_order_nonneg (ht (mem_product.mp h₁).1)
    have h₁b := fermatZetaZeros_order_nonneg (ht (mem_product.mp h₁).2)
    have h₂a := fermatZetaZeros_order_nonneg (ht (mem_product.mp h₂).1)
    have h₂b := fermatZetaZeros_order_nonneg (ht (mem_product.mp h₂).2)
    dsimp only [term]
    split_ifs <;> positivity
  change (∑ p ∈ s ×ˢ s, ∑ q ∈ s ×ˢ s,term p q) ≤ _
  calc
    _ ≤ ∑ p ∈ t ×ˢ t, ∑ q ∈ t ×ˢ t,term p q := by
      exact (sum_le_sum (fun p hp' =>
        sum_le_sum_of_subset_of_nonneg hp (fun q hq _ => hterm p q (hp hp') hq))).trans
          (sum_le_sum_of_subset_of_nonneg hp (fun p hp' _ => sum_nonneg (fun q hq => hterm p q hp' hq)))
    _ = _ := by
      rw [Finset.sum_product]
      simp_rw [Finset.sum_product]
      simp only [fermatPsiZeroEnergy,term,Complex.add_im,sub_sub,mul_assoc,t]

/-- The real logarithmic change of variables turns an integrable Gaussian
moment of the finite exponential sum into a bound on `[X,3X]`. -/
theorem fermatPsiMoment_log_le {T d X : ℝ} {s : Finset ℂ} (k : ℕ)
    (hs : s ⊆ fermatZetaZeros T) (hX : 1 ≤ X)
    (hG : Integrable (fun v : ℝ => Real.exp (-v^2) *
      ‖fermatExponentialSum s id (fun ρ =>
        fermatPsiZeroCoefficient d ρ*(X : ℂ)^ρ*(riemannZeta.order ρ : ℂ)) v‖^k)) :
    fermatPsiNormMoment X k (fermatPsiZeroSum s d) ≤
      ENNReal.ofReal ((3*X*Real.exp 4) *
        ∫ v : ℝ, Real.exp (-v^2) *
          ‖fermatExponentialSum s id (fun ρ =>
            fermatPsiZeroCoefficient d ρ*(X : ℂ)^ρ*(riemannZeta.order ρ : ℂ)) v‖^k) := by
  let a (ρ : ℂ) := fermatPsiZeroCoefficient d ρ*(X : ℂ)^ρ*(riemannZeta.order ρ : ℂ)
  let g (x : ℝ) := ‖fermatPsiZeroSum s d x‖^k
  let G (v : ℝ) := Real.exp (-v^2)*‖fermatExponentialSum s id a v‖^k
  have hX₀ : 0 < X := zero_lt_one.trans_le hX
  have hlog : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hlog₂ : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
    linarith
  have hgc : Continuous g := (continuous_fermatPsiZeroSum hs d).norm.pow k
  change Integrable G at hG
  have hsubstitution :
      (∫ x in X..3*X, g x) = ∫ v in 0..Real.log 3, g (X*Real.exp v)*(X*Real.exp v) := by
    simpa [Function.comp_def,Real.exp_log (by norm_num : (0 : ℝ) < 3),mul_comm X 3] using
      (intervalIntegral.integral_comp_mul_deriv (a := 0) (b := Real.log 3)
        (f := fun v => X*Real.exp v) (f' := fun v => X*Real.exp v) (g := g)
        (fun v _ => (Real.hasDerivAt_exp v).const_mul X)
        (continuous_const.mul Real.continuous_exp).continuousOn hgc).symm
  have hbound : (∫ v in 0..Real.log 3, g (X*Real.exp v)*(X*Real.exp v)) ≤
      ∫ v in 0..Real.log 3, (3*X*Real.exp 4)*G v := by
    have hc : Continuous (fun v : ℝ => X*Real.exp v) :=
      continuous_const.mul Real.continuous_exp
    have hc' : Continuous (fun v : ℝ => g (X*Real.exp v)*(X*Real.exp v)) :=
      (hgc.comp hc).mul hc
    refine intervalIntegral.integral_mono_on hlog (hc'.intervalIntegrable _ _)
      (hG.const_mul _).intervalIntegrable ?_
    intro v hv
    have hv₀ : 0 ≤ v := hv.1
    have hv₂ : v ≤ 2 := hv.2.trans hlog₂
    have hev : Real.exp v ≤ 3 := by
      calc
        _ ≤ Real.exp (Real.log 3) := Real.exp_le_exp.mpr hv.2
        _ = 3 := Real.exp_log (by norm_num)
    have hvSq : v^2 ≤ 4 := by nlinarith
    have hgauss : 1 ≤ Real.exp 4 * Real.exp (-v^2) := by
      rw [← Real.exp_add,← Real.exp_zero]
      exact Real.exp_le_exp.mpr (by linarith)
    let N := ‖fermatExponentialSum s id a v‖^k
    have hN : 0 ≤ N := by dsimp [N]; positivity
    have heq : g (X*Real.exp v) = N := by
      simp only [g,N,a,fermatPsiZeroSum_mul_exp s hX₀]
    rw [heq]
    change N*(X*Real.exp v) ≤ (3*X*Real.exp 4)*(Real.exp (-v^2)*N)
    calc
      _ ≤ N*(3*X) := mul_le_mul_of_nonneg_left
        (by linarith only [mul_le_mul_of_nonneg_left hev hX₀.le]) hN
      _ ≤ (N*(3*X))*(Real.exp 4*Real.exp (-v^2)) :=
        le_mul_of_one_le_right (by positivity) hgauss
      _ = _ := by ring
  have hgi : IntegrableOn g (Set.Icc X (3*X)) := hgc.continuousOn.integrableOn_compact isCompact_Icc
  have hg₀ : 0 ≤ᵐ[volume.restrict (Set.Icc X (3*X))] g :=
    Eventually.of_forall (fun x => by dsimp [g]; positivity)
  change (∫⁻ x in Set.Icc X (3*X), ENNReal.ofReal (g x)) ≤ _
  rw [← ofReal_integral_eq_lintegral_ofReal hgi hg₀]
  apply ENNReal.ofReal_le_ofReal
  change (∫ x in Set.Icc X (3*X), g x) ≤ (3*X*Real.exp 4)*(∫ v : ℝ, G v)
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by linarith : X ≤ 3*X),
    hsubstitution]
  refine hbound.trans ?_
  rw [intervalIntegral.integral_of_le hlog,integral_const_mul]
  exact mul_le_mul_of_nonneg_left
    (setIntegral_le_integral hG (Eventually.of_forall (fun v => by dsimp [G]; positivity)))
    (by positivity)

set_option maxHeartbeats 800000 in
/-- Actual signed zeta-zero fourth moment, including multiplicities and
the unit-tolerance energy. The constant is independent of the strip and height. -/
theorem exists_fermatPsiStripFourthMoment_le_zeroEnergy :
    ∃ C : ℝ, 0 < C ∧ ∀ (T σ w d X : ℝ),
      1 ≤ X → 0 ≤ d →
      fermatPsiNormMoment X 4 (fermatPsiZeroSum (fermatPsiStripZeros T σ w) d) ≤
        ENNReal.ofReal (C*d^4*X^(1+4*(σ+w))*fermatPsiZeroEnergy σ T) := by
  obtain ⟨K,hK,hKernel⟩ := exists_fermat_gaussian_exponentialSum_sq_le_unit_energy
  refine ⟨3*Real.exp 4*K, by positivity, ?_⟩
  intro T σ w d X hX hd
  let s := fermatPsiStripZeros T σ w
  let a (ρ : ℂ) := fermatPsiZeroCoefficient d ρ*(X : ℂ)^ρ*(riemannZeta.order ρ : ℂ)
  let b (ρ : ℂ) := (riemannZeta.order ρ : ℝ)
  let A := d*X^(σ+w)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hX₀ : 0 < X := zero_lt_one.trans_le hX
  have hs : s ⊆ fermatZetaZeros T := filter_subset _ _
  have hb {p : ℂ} (hp : p ∈ s) : 0 ≤ b p := fermatZetaZeros_order_nonneg (hs hp)
  have ha {p : ℂ} (hp : p ∈ s) : ‖a p‖ ≤ A*b p := by
    have hr := fermatZetaZeros_realPart (hs hp)
    have hpow : X^p.re ≤ X^(σ+w) :=
      Real.rpow_le_rpow_of_exponent_le hX (mem_filter.mp hp).2.2.le
    rw [show ‖a p‖ = ‖fermatPsiZeroCoefficient d p‖*X^p.re*b p by
      simp only [a,b,norm_mul,Complex.norm_intCast,abs_of_nonneg (hb hp),
        Complex.norm_cpow_eq_rpow_re_of_pos hX₀]]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (norm_fermatPsiZeroCoefficient_le hd hr.1 hr.2.le) hpow
        (Real.rpow_nonneg hX₀.le _) hd) (hb hp)
  have hGaussian := hKernel (s ×ˢ s) (fun p => p.1+p.2) (fun p => a p.1*a p.2)
    (fun p => b p.1*b p.2) (A^2) (sq_nonneg A)
    (fun p hp => mul_nonneg (hb (mem_product.mp hp).1) (hb (mem_product.mp hp).2))
    (fun p hp => by
      have h₁ := fermatZetaZeros_realPart (hs (mem_product.mp hp).1)
      have h₂ := fermatZetaZeros_realPart (hs (mem_product.mp hp).2)
      rw [Complex.add_re,abs_of_nonneg (by linarith)]
      linarith)
    (fun p hp => by
      rw [norm_mul]
      refine (mul_le_mul (ha (mem_product.mp hp).1) (ha (mem_product.mp hp).2)
        (norm_nonneg _) (mul_nonneg hA (hb (mem_product.mp hp).1))).trans_eq ?_
      ring)
  simp only [fermatExponentialSum_prod_square,norm_pow,← pow_mul,show 2*2 = (4 : ℕ) by decide] at hGaussian
  have hG := hGaussian.trans (mul_le_mul_of_nonneg_left
    (fermatPsiStripEnergy_le (T := T) (σ := σ) (w := w)) (by positivity))
  have hIntegrable : Integrable (fun v : ℝ =>
      Real.exp (-v^2)*‖fermatExponentialSum s id a v‖^4) := by
    convert integrable_gaussian_exponentialSum_sq (s ×ˢ s)
      (fun p : ℂ × ℂ => p.1+p.2) (fun p => a p.1*a p.2) using 1
    funext v
    simp only [fermatExponentialSum_prod_square,norm_pow,← pow_mul]
  refine (fermatPsiMoment_log_le 4 hs hX hIntegrable).trans (ENNReal.ofReal_le_ofReal ?_)
  calc
    _ ≤ (3*X*Real.exp 4)*(K*A^4*fermatPsiZeroEnergy σ T) :=
      mul_le_mul_of_nonneg_left hG (by positivity)
    _ = _ := by
      have hpow : (X^(σ+w))^4 = X^(4*(σ+w)) := by
        rw [mul_comm (4 : ℝ),Real.rpow_mul hX₀.le]
        exact (Real.rpow_natCast _ 4).symm
      have hA₄ : A^4 = d^4 * X^(4*(σ+w)) := by
        simp only [A,mul_pow,hpow]
      rw [hA₄,Real.rpow_add hX₀,Real.rpow_one]
      ring

/-- The actual fourth-moment convolution input is unconditional. -/
theorem fermatPsiFourthMomentEnergyBound (ν : ℝ) : FermatPsiFourthMomentEnergyBound ν := by
  obtain ⟨C,hC,h⟩ := exists_fermatPsiStripFourthMoment_le_zeroEnergy
  intro m _
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with X hX T _ j _ i _
  apply h _ _ _ _ _ hX
  unfold fermatShortPsiGridLength fermatShortPsiScale
  positivity

/-- Equation (3.3) after the middle-strip fourth moment has been discharged. -/
theorem fermatRestartShortCount_of_affine_zeta_energy {ν : ℝ} (hν : 0 < ν) (hν' : ν < 1/3)
    (hformula : FermatPsiTruncatedFormula ν) (hhigh : FermatPsiHighZeroTail ν)
    (hlo : FermatPsiLowSecondMoment ν) (henergy : FermatPsiAffineEnergyBound ν) :
    FermatRestartShortCount ν :=
  fermatRestartShortCount_of_zeta_energy hν hν' hformula hhigh hlo (fermatPsiFourthMomentEnergyBound ν) henergy

end FermatRank
