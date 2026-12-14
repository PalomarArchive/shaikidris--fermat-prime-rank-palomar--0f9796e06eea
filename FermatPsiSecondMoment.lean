module
public import FermatPsiFourthMoment
@[expose] public section

/-! # From unit-scale zero counts to the low-strip second moment -/

namespace FermatRank

open Filter Finset MeasureTheory
open scoped Classical ENNReal Topology

/-- Weighted pair count for the actual zeros below the critical line. -/
noncomputable def fermatPsiLowPairCount (T : ℝ) : ℝ :=
  let s := fermatPsiLowZeros T
  ∑ ρ ∈ s, ∑ ρ' ∈ s,
    if |ρ.im-ρ'.im| ≤ 1 then (riemannZeta.order ρ : ℝ)*(riemannZeta.order ρ' : ℝ)
    else 0

/-- The Gaussian convolution gives the low-strip second moment with the
same unit-scale pair count and with no loss in the power of `X`. -/
theorem exists_fermatPsiLowSecondMoment_le_pairCount :
    ∃ C : ℝ, 0 < C ∧ ∀ (T d X : ℝ), 1 ≤ X → 0 ≤ d →
      fermatPsiNormMoment X 2 (fermatPsiZeroSum (fermatPsiLowZeros T) d) ≤
        ENNReal.ofReal (C*d^2*X^2*fermatPsiLowPairCount T) := by
  obtain ⟨K,hK,hKernel⟩ := exists_fermat_gaussian_exponentialSum_sq_le_unit_energy
  refine ⟨3*Real.exp 4*K, by positivity, ?_⟩
  intro T d X hX hd
  let s := fermatPsiLowZeros T
  let a (ρ : ℂ) := fermatPsiZeroCoefficient d ρ*(X : ℂ)^ρ*(riemannZeta.order ρ : ℂ)
  let b (ρ : ℂ) := (riemannZeta.order ρ : ℝ)
  have hX₀ : 0 < X := zero_lt_one.trans_le hX
  have hs : s ⊆ fermatZetaZeros T := filter_subset _ _
  have hρ (p : ℂ) (hp : p ∈ s) : 0 < p.re ∧ p.re < 1/2 :=
    ⟨(fermatZetaZeros_realPart (hs hp)).1,(mem_filter.mp hp).2⟩
  have hb (p : ℂ) (hp : p ∈ s) : 0 ≤ b p := fermatZetaZeros_order_nonneg (hs hp)
  let A := d * Real.sqrt X
  have hA : 0 ≤ A := mul_nonneg hd (Real.sqrt_nonneg X)
  have ha (p : ℂ) (hp : p ∈ s) : ‖a p‖ ≤ A*b p := by
    have hpow : X^p.re ≤ Real.sqrt X := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le hX (hρ p hp).2.le
    rw [show ‖a p‖ = ‖fermatPsiZeroCoefficient d p‖*X^p.re*b p by
      simp only [a,b,norm_mul,Complex.norm_intCast,abs_of_nonneg (hb p hp),
        Complex.norm_cpow_eq_rpow_re_of_pos hX₀]]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (norm_fermatPsiZeroCoefficient_le hd (hρ p hp).1 (by linarith [(hρ p hp).2]))
        hpow (Real.rpow_nonneg hX₀.le _) hd) (hb p hp)
  have hG := hKernel s id a b A hA hb (fun p hp => by
    change |p.re| ≤ 2
    rw [abs_of_pos (hρ p hp).1]
    linarith [(hρ p hp).2]) ha
  refine (fermatPsiMoment_log_le 2 hs hX (integrable_gaussian_exponentialSum_sq s id a)).trans
    (ENNReal.ofReal_le_ofReal ?_)
  calc
    _ ≤ (3*X*Real.exp 4)*(K*A^2*fermatPsiLowPairCount T) :=
      mul_le_mul_of_nonneg_left hG (by positivity)
    _ = _ := by
      rw [show A^2 = d^2*X by simp only [A,mul_pow,Real.sq_sqrt hX₀.le]]
      ring

/-- A closed unit-radius mass bound and a total mass bound suffice to
control the ordered pairs below the critical line. -/
theorem fermatPsiLowPairCount_le_of_weightedCounts {T L M : ℝ} (hL : 0 ≤ L)
    (hlocal : ∀ ρ ∈ fermatPsiLowZeros T,
      (∑ ρ' ∈ (fermatPsiLowZeros T).filter (fun ρ' => |ρ.im-ρ'.im| ≤ 1),
        (riemannZeta.order ρ' : ℝ)) ≤ L)
    (htotal : (∑ ρ ∈ fermatPsiLowZeros T, (riemannZeta.order ρ : ℝ)) ≤ M) :
    fermatPsiLowPairCount T ≤ L*M := by
  unfold fermatPsiLowPairCount
  dsimp only
  calc
    _ = ∑ ρ ∈ fermatPsiLowZeros T, (riemannZeta.order ρ : ℝ) *
        (∑ ρ' ∈ (fermatPsiLowZeros T).filter (fun ρ' => |ρ.im-ρ'.im| ≤ 1),
          (riemannZeta.order ρ' : ℝ)) := by
      apply sum_congr rfl
      intro ρ _
      rw [mul_sum,sum_filter]
    _ ≤ ∑ ρ ∈ fermatPsiLowZeros T, L * (riemannZeta.order ρ : ℝ) := by
      apply sum_le_sum
      intro ρ hρ
      rw [mul_comm L]
      exact mul_le_mul_of_nonneg_left (hlocal ρ hρ)
        (fermatZetaZeros_order_nonneg ((mem_filter.mp hρ).1))
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left htotal hL

end FermatRank
