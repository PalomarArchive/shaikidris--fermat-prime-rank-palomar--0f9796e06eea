module
public import FermatPsiLowZeroCount
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

/-! # An unconditional range of the additive-energy envelope -/

namespace FermatRank

open Finset Filter
open scoped Classical Topology

private theorem ordinate_abs_le {T : ℝ} {ρ : ℂ} (hρ : ρ ∈ fermatZetaZeros T) :
    |ρ.im| ≤ T := by
  have h : ρ ∈ riemannZeta.zeroes_rect (Set.Ioo 0 1) (Set.Icc (-T) T) := by
    simpa only [fermatZetaZeros,Set.Finite.mem_toFinset] using hρ
  exact abs_le.mpr h.2.1

/-- Fixing the first three zeros reduces the last sum to a unit
neighborhood. The unconditional local count works at the possibly
signed shifted center, whose magnitude is at most `3T`. -/
theorem exists_fermatPsiZeroEnergy_le_cubic_log_four :
    ∃ B D : ℝ, 0 < B ∧ 0 < D ∧ ∀ (σ T : ℝ), 1 ≤ T →
      fermatPsiZeroEnergy σ T ≤ 54*T^3*(8*(B+D*Real.log (3*T+3)))^4 := by
  obtain ⟨B,D,hB,hD,hlocal,htotal⟩ := exists_fermat_weighted_zeta_counts
  refine ⟨B,D,hB,hD,?_⟩
  intro σ T hT
  let s := (fermatZetaZeros T).filter (fun ρ => σ ≤ ρ.re)
  let w (ρ : ℂ) := (riemannZeta.order ρ : ℝ)
  let A := 8*(B+D*Real.log (3*T+3))
  let W := ∑ ρ ∈ s, w ρ
  have hs : s ⊆ fermatZetaZeros T := filter_subset _ _
  have hA : 0 ≤ A := by
    dsimp only [A]
    have hlog := Real.log_nonneg (show 1 ≤ 3*T+3 by linarith)
    positivity
  have hw (ρ : ℂ) (hρ : ρ ∈ s) : 0 ≤ w ρ := fermatZetaZeros_order_nonneg (hs hρ)
  have hW : 0 ≤ W := sum_nonneg hw
  have hW' : W ≤ 3*T*A := by
    have hlog : Real.log (T+3) ≤ Real.log (3*T+3) :=
      Real.log_le_log (by linarith) (by linarith)
    exact (htotal T hT s hs).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_mul_of_nonneg_left hlog hD.le) _)
        (by norm_num)) (by positivity))
  have hball (t : ℝ) (ht : |t| ≤ 3*T) :
      (∑ ρ ∈ s.filter (fun ρ => |t-ρ.im| ≤ 1), w ρ) ≤ 2*A := by
    let u := s.filter (fun ρ => |t-ρ.im| ≤ 1)
    let a := u.filter (fun ρ => ρ.im ≤ t)
    let b := u.filter (fun ρ => ¬ ρ.im ≤ t)
    have hsum : (∑ ρ ∈ a,w ρ) + ∑ ρ ∈ b,w ρ = ∑ ρ ∈ u,w ρ :=
      sum_filter_add_sum_filter_not _ _ _
    have hLocal (v : ℝ) (hv : |v| ≤ 3*T+1) (f : Finset ℂ) (hf : f ⊆ s)
        (hwin : ∀ ρ ∈ f, |v-ρ.im| < 1) : (∑ ρ ∈ f, w ρ) ≤ A :=
      (hlocal T v f (hf.trans hs) hwin).trans (by
        have hlog := Real.log_le_log (by positivity : 0 < |v|+2)
          (show |v|+2 ≤ 3*T+3 by linarith)
        exact mul_le_mul_of_nonneg_left
          (add_le_add_right (mul_le_mul_of_nonneg_left hlog hD.le) _) (by norm_num))
    have ha : (∑ ρ ∈ a, w ρ) ≤ A := by
      refine hLocal (t-1/2) ?_ a ((filter_subset _ _).trans (filter_subset _ _)) ?_
      · rw [abs_le] at ht ⊢
        constructor <;> linarith
      · intro ρ hρ
        have ⟨hu,hh⟩ := mem_filter.mp hρ
        have hk := abs_le.mp (mem_filter.mp hu).2
        apply abs_lt.mpr
        constructor <;> linarith
    have hb : (∑ ρ ∈ b, w ρ) ≤ A := by
      refine hLocal (t+1/2) ?_ b ((filter_subset _ _).trans (filter_subset _ _)) ?_
      · rw [abs_le] at ht ⊢
        constructor <;> linarith
      · intro ρ hρ
        have ⟨hu,hh⟩ := mem_filter.mp hρ
        have hh' := lt_of_not_ge hh
        have hk := abs_le.mp (mem_filter.mp hu).2
        apply abs_lt.mpr
        constructor <;> linarith
    linarith only [hsum,ha,hb]
  have hinner (a b c : ℂ) (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) :
      (∑ p ∈ s, if |a.im+b.im-c.im-p.im| ≤ 1 then w a*w b*w c*w p else 0) ≤
          (w a*w b*w c)*(2*A) := by
    let t := a.im+b.im-c.im
    have ht : |t| ≤ 3*T := by
      have h₁ := abs_le.mp (ordinate_abs_le (hs ha))
      have h₂ := abs_le.mp (ordinate_abs_le (hs hb))
      have h₃ := abs_le.mp (ordinate_abs_le (hs hc))
      dsimp only [t]
      apply abs_le.mpr
      constructor <;> linarith
    have hsum :
        (∑ p ∈ s, if |t-p.im| ≤ 1 then w a*w b*w c*w p else 0) =
          (w a*w b*w c)*(∑ p ∈ s.filter (fun p => |t-p.im| ≤ 1), w p) := by
      rw [mul_sum]
      exact (sum_filter (s := s) (p := fun p => |t-p.im| ≤ 1)
        (f := fun p => w a*w b*w c*w p)).symm
    rw [← show t = a.im+b.im-c.im from rfl,hsum]
    exact mul_le_mul_of_nonneg_left (hball t ht) (mul_nonneg (mul_nonneg (hw a ha) (hw b hb)) (hw c hc))
  calc
    fermatPsiZeroEnergy σ T ≤ ∑ a ∈ s, ∑ b ∈ s, ∑ c ∈ s, (w a*w b*w c)*(2*A) := by
      exact sum_le_sum (fun a ha => sum_le_sum (fun b hb => sum_le_sum (fun c hc => hinner a b c ha hb hc)))
    _ = (2*A)*W^3 := by
      simp only [W,pow_succ,pow_zero,one_mul,Finset.sum_mul,Finset.mul_sum]
      apply sum_congr rfl
      intro a _
      apply sum_congr rfl
      intro b _
      apply sum_congr rfl
      intro c _
      ring
    _ ≤ (2*A)*(3*T*A)^3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hW hW' 3) (by positivity)
    _ = _ := by dsimp only [A]; ring

/-- The actual quartets satisfy `O(T^(3+δ))` uniformly in the lower
real-part cutoff. -/
theorem eventually_fermatPsiZeroEnergy_le_cubic_rpow {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ σ : ℝ,
      fermatPsiZeroEnergy σ T ≤ C*T^(3+δ) := by
  obtain ⟨B,D,hB,hD,h⟩ := exists_fermatPsiZeroEnergy_le_cubic_log_four
  let A := 8*(B+D*(Real.log 6+1))
  have h6 : 0 < Real.log 6 := Real.log_pos (by norm_num)
  have hA : 0 < A := by dsimp only [A]; positivity
  refine ⟨54*A^4,by positivity,?_⟩
  have hLittle := (isLittleO_log_rpow_atTop (show 0 < δ/4 by positivity)).bound
    (show (0 : ℝ) < 1 by norm_num)
  filter_upwards [hLittle,eventually_ge_atTop (1 : ℝ)] with T hTlog hT σ
  have hT₀ : 0 < T := zero_lt_one.trans_le hT
  have hTpow : 1 ≤ T^(δ/4) := Real.one_le_rpow hT (by positivity)
  have hlogT : Real.log T ≤ T^(δ/4) := by
    simpa only [one_mul,Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg hT),
      abs_of_nonneg (Real.rpow_nonneg hT₀.le _)] using hTlog
  have hlogT3 : Real.log (3*T+3) ≤ Real.log 6+Real.log T := by
    rw [← Real.log_mul (by norm_num : (6 : ℝ) ≠ 0) hT₀.ne']
    exact Real.log_le_log (by positivity) (by linarith)
  have hbase : 0 ≤ 8*(B+D*Real.log (3*T+3)) := by
    have hlog := Real.log_nonneg (show 1 ≤ 3*T+3 by linarith)
    positivity
  have haux : 8*(B+D*Real.log (3*T+3)) ≤ A*T^(δ/4) := by
    have h1 := mul_le_mul_of_nonneg_left hTpow (by positivity : 0 ≤ B+D*Real.log 6)
    have h2 := mul_le_mul_of_nonneg_left hlogT hD.le
    dsimp only [A]
    nlinarith only [h1,h2,mul_le_mul_of_nonneg_left hlogT3 hD.le]
  refine (h σ T hT).trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hbase haux 4)
    (by positivity : 0 ≤ 54*T^3)).trans_eq ?_)
  have hp : (T^(δ/4))^4 = T^δ := by
    rw [← Real.rpow_natCast _ 4,← Real.rpow_mul hT₀.le]
    congr 1
    norm_num
  rw [mul_pow,hp,Real.rpow_add hT₀,show T^(3 : ℝ) = T^3 by exact_mod_cast (Real.rpow_natCast T 3)]
  ring

/-- The cubic energy estimate already supplies the affine exponent on
the bottom of the middle strip. -/
theorem eventually_fermatPsiZeroEnergy_le_affine_low {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ σ : ℝ,
      σ ≤ (fermatShortPsiExponent+3/2)/4 →
      fermatPsiZeroEnergy σ T ≤ C*T^(fermatShortPsiEnergyExponent σ+δ) := by
  obtain ⟨C,hC,h⟩ := eventually_fermatPsiZeroEnergy_le_cubic_rpow hδ
  refine ⟨C,hC,?_⟩
  filter_upwards [h,eventually_ge_atTop (1 : ℝ)] with T hT hT₁ σ hσ
  exact (hT σ).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hT₁
    (by unfold fermatShortPsiEnergyExponent; linarith)) hC.le)

end FermatRank
