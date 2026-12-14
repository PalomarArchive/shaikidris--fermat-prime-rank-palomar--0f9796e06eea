module
public import FermatGridSourceRangeBridge
public import FermatGridCorollary
@[expose] public section
namespace FermatRank
open Finset Real Filter
open scoped Classical Topology

/-- A source-form dyadic exceptional estimate supplies the absolute grid
exception bound. The dyadic estimate remains an explicit hypothesis. -/
theorem absolute_grid_of_dyadic_source (A : ℝ) (hA : 1 ≤ A)
    (hsource : DyadicFixedLengthSourceEstimate A) : AbsoluteGridExceptionBounds := by
  intro D
  let N : ℕ := 2*D+3
  let Q : ℝ := 4/Real.log 2
  let K : ℝ := 44*(9:ℝ)^(D+2)+2
  let H : ℝ := K*A*Q^N
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have hK : 0 < K := by dsimp [K]; positivity
  have hA0 : 0 ≤ A := by linarith
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hY : Tendsto (fun ℓ : ℕ => (2:ℝ)^((ℓ:ℝ)/2)) atTop atTop := by
    have h : Tendsto (fun x : ℝ => (2:ℝ)^(x/2)) atTop atTop :=
      (tendsto_rpow_atTop_of_base_gt_one (2:ℝ) (by norm_num)).comp
        (tendsto_id.atTop_div_const (by norm_num : (0:ℝ)<2))
    exact h.comp tendsto_natCast_atTop_atTop
  have hX : Tendsto (fun ℓ : ℕ => (2:ℝ)^((ℓ:ℝ)/2)/2) atTop atTop := hY.atTop_div_const (by norm_num)
  have hsmall := hX.eventually (source_decay_absorbs_log_powers N H 1 hH (by norm_num))
  refine ⟨1,by norm_num,?_⟩
  filter_upwards [dyadic_source_controls_reference_grid D 1 A (by norm_num) hA0 hsource,
    hsmall,hX.eventually_ge_atTop (Real.exp 1),eventually_ge_atTop (4:ℕ)] with ℓ hb hs hx hℓ
  dsimp only at hb ⊢
  let Y : ℝ := (2:ℝ)^((ℓ:ℝ)/2)
  let X : ℝ := Y/2
  let z := Real.log X
  let E := Real.exp (-(z^((1:ℝ)/4)))
  let e : ℝ := ℓ
  let P : ℝ := 44*(e+8)^(D+2)+2
  have he : 0 < e := by dsimp [e]; exact_mod_cast (show 0 < ℓ by omega)
  have he4 : 4 ≤ e := by dsimp [e]; exact_mod_cast hℓ
  have hXpos : 0 < X := by
    have hh : 0 < Real.exp 1 := Real.exp_pos _
    change Real.exp 1 ≤ X at hx
    linarith
  have hz1 : 1 ≤ z := by
    have hh := Real.log_le_log (Real.exp_pos 1) hx
    simpa only [Real.log_exp] using hh
  have hlogform : z = (e/2-1)*Real.log 2 := by
    dsimp [z,X,Y,e]
    rw [Real.log_div (ne_of_gt (by positivity)) (by norm_num), Real.log_rpow (by norm_num)]
    ring
  have hez : e ≤ Q*z := by
    dsimp [Q]
    rw [hlogform]
    have hn : Real.log 2 ≠ 0 := ne_of_gt hlog2
    field_simp
    nlinarith
  have hE : 0 < E := Real.exp_pos _
  have hpow : z^((1:ℝ)/4) ≤ z := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hz1 (show (1:ℝ)/4 ≤ 1 by norm_num)
  have hExp : Real.exp (-z) ≤ E := Real.exp_le_exp.mpr (by linarith)
  have hExpEq : Real.exp (-z) = 1/X := by
    dsimp [z]
    rw [Real.exp_neg, Real.exp_log hXpos]
    ring
  have hXE : 1 ≤ X*E := by
    have hh := mul_le_mul_of_nonneg_left hExp hXpos.le
    rw [hExpEq] at hh
    have heq : X*(1/X)=1 := by field_simp
    linarith
  have hq : 1 ≤ A*X*E := by nlinarith
  have hceil : (⌈A*X*E⌉₊:ℝ) ≤ 2*A*X*E := by
    have hh := Nat.ceil_lt_add_one (show 0 ≤ A*X*E by positivity)
    linarith
  have he1 : 1 ≤ e := by linarith
  have ha : e+8 ≤ 9*e := by linarith
  have hpowcomp : (e+8)^(D+2) ≤ (9:ℝ)^(D+2)*e^(D+2) := by
    have hh := pow_le_pow_left₀ (show 0 ≤ e+8 by linarith) ha (D+2)
    simpa only [mul_pow] using hh
  have hepow : 1 ≤ e^(D+2) := one_le_pow₀ he1
  have hP : P ≤ K*e^(D+2) := by dsimp [P,K]; nlinarith
  have heN : e^N ≤ Q^N*z^N := by
    have hh := pow_le_pow_left₀ he.le hez N
    simpa only [mul_pow] using hh
  have hsmall' : H*z^N*E ≤ 1 := by simpa [X,z,E] using hs
  have hweight : K*A*e^N*E ≤ 1 := by
    have hh := mul_le_mul_of_nonneg_left heN (show 0 ≤ K*A by positivity)
    have hh' := mul_le_mul_of_nonneg_right hh hE.le
    have heq : K*A*(Q^N*z^N)*E = H*z^N*E := by dsimp [H]; ring
    rw [heq] at hh'
    exact hh'.trans hsmall'
  have hbudget : P*(⌈A*X*E⌉₊:ℝ) ≤ Y/e^(D+1) := by
    have hPE : 0 ≤ P := by dsimp [P]; positivity
    have h1 := mul_le_mul hP hceil (by positivity : 0 ≤ (⌈A*X*E⌉₊:ℝ)) (by positivity : 0 ≤ K*e^(D+2))
    have hprod : e^(D+2)*e^(D+1)=e^N := by dsimp [N]; rw [← pow_add]; congr 1; omega
    apply (le_div_iff₀ (pow_pos he _)).2
    calc
      P*(⌈A*X*E⌉₊:ℝ)*e^(D+1) ≤ (K*e^(D+2))*(2*A*X*E)*e^(D+1) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (K*A*e^N*E)*Y := by dsimp [X]; rw [← hprod]; ring
      _ ≤ Y := by nlinarith [mul_le_mul_of_nonneg_right hweight (show 0 ≤ Y by positivity)]
  have hb' : ((gridBadPrimes D 1 ℓ).card:ℝ) ≤ P*(⌈A*X*E⌉₊:ℝ) := by
    simpa [P,e,X,Y,E,z] using hb
  simpa [Y,e] using hb'.trans hbudget

theorem moving_cohort_probability_of_dyadic_source (A : ℝ) (hA : 1 ≤ A) (hsource : DyadicFixedLengthSourceEstimate A) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ ℓ : ℕ in atTop,
      0 < (bitCellCohort ℓ (movingAlpha ℓ)).card ∧
      |(cohortMissCount ℓ (movingAlpha ℓ):ℝ) / ((bitCellCohort ℓ (movingAlpha ℓ)).card:ℝ) -
        (256*Real.log 2/(1-(2:ℝ)^(-(1:ℝ)/2))) * ((dEll ℓ)^2/(ℓ:ℝ)^3)| ≤ C/(ℓ:ℝ)^4 :=
  moving_cohort_probability_of_absolute_grid (absolute_grid_of_dyadic_source A hA hsource)

theorem exact_critical_probability_of_dyadic_source (A : ℝ) (hA : 1 ≤ A) (hsource : DyadicFixedLengthSourceEstimate A) (order : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ ℓ : ℕ in atTop,
      let α := exactCriticalAlpha ℓ
      0 < (bitCellCohort ℓ α).card ∧
      (cohortMissCount ℓ α : ℝ) / ((bitCellCohort ℓ α).card : ℝ) ≤ C/((ℓ:ℝ)^order) :=
  exact_critical_probability_of_absolute_grid (absolute_grid_of_dyadic_source A hA hsource) order

#print axioms moving_cohort_probability_of_dyadic_source
#print axioms exact_critical_probability_of_dyadic_source
#print axioms absolute_grid_of_dyadic_source
end FermatRank
