module
public import FermatPsiHighTail
@[expose] public section

/-! # Separating the near-one and compact-strip inputs -/

namespace FermatRank

open Filter Finset
open scoped Classical Topology

/-- The near-one density estimate is uniform in the distance from one. -/
def FermatPsiNearOneDensity : Prop :=
  ∃ a B C : ℝ, 0 < a ∧ 0 < B ∧ 0 < C ∧ ∃ k : ℕ, ∀ᶠ T : ℝ in atTop,
    ∀ η : ℝ, 0 ≤ η → η ≤ a →
      fermatPsiHighDensityCount T η ≤ C*T^(B*η^(3/2 : ℝ))*(Real.log T)^k

/-- On a fixed line in the high strip, the density exponent has the
manuscript's `39/20` coefficient, with a fixed positive power tolerance. -/
def FermatPsiFixedHighDensity : Prop :=
  ∀ η : ℝ, 0 < η → η ≤ 21/100 → ∀ ε : ℝ, 0 < ε →
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop,
      fermatPsiHighDensityCount T η ≤ C*T^((39/20)*η+ε)

/-- The height-dependent zero-free estimate at each zero's own ordinate,
stated only for sufficiently large ordinates. -/
def FermatPsiVinogradovKorobovAtOrdinate : Prop :=
  ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ t : ℝ in atTop,
    ∀ ρ ∈ fermatZetaZeros t, |ρ.im| = t →
      κ / ((Real.log t)^(2/3 : ℝ)*(Real.log (Real.log t))^(1/3 : ℝ)) ≤ 1-ρ.re

private theorem fermatPsiHighDensityCount_mono (T : ℝ) :
    Monotone (fermatPsiHighDensityCount T) := by
  intro a b hab
  unfold fermatPsiHighDensityCount
  exact sum_le_sum_of_subset_of_nonneg
    (fun p hp => mem_filter.mpr ⟨(mem_filter.mp hp).1,(mem_filter.mp hp).2.trans hab⟩)
    (fun p hp _ => fermatZetaZeros_order_nonneg ((mem_filter.mp (mem_filter.mp hp).1).1))

set_option maxHeartbeats 600000 in
/-- The near-one uniform estimate and fixed compact-strip estimates imply
a uniform strict density margin. Only finitely many fixed lines are used. -/
theorem fermatPsiHighDensityBound_of_near_one_fixed
    (hnear : FermatPsiNearOneDensity) (hfixed : FermatPsiFixedHighDensity) :
    FermatPsiHighDensityBound := by
  obtain ⟨a,B,C,ha,hB,hC,k,hsmall⟩ := hnear
  let a₀ := min a (min (21/100 : ℝ) ((1/B)^2))
  let δ := a₀/1000
  have hB₀ : 0 < 1/B := one_div_pos.mpr hB
  have ha₀ : 0 < a₀ := lt_min ha
    (lt_min (by norm_num : (0 : ℝ) < 21/100) (pow_pos hB₀ 2))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let I := Set.Icc a₀ (21/100 : ℝ)
  let τ (ξ : ↥I) := min (21/100 : ℝ) ((ξ:ℝ)+δ)
  let U (ξ : ↥I) := Set.Ioo ((ξ:ℝ)-δ) ((ξ:ℝ)+δ)
  have hτ (ξ : ↥I) : 0 < τ ξ := by
    have hξ : a₀ ≤ (ξ:ℝ) := ξ.property.1
    exact lt_min (by norm_num) (by linarith)
  have hcover : I ⊆ ⋃ ξ : ↥I, U ξ := fun ξ hξ =>
    Set.mem_iUnion.mpr ⟨⟨ξ,hξ⟩,by constructor <;> dsimp [U] <;> linarith⟩
  obtain ⟨F,hF⟩ := isCompact_Icc.elim_finite_subcover U (fun _ => isOpen_Ioo) hcover
  choose D hD hbig using fun ξ : ↥I => hfixed (τ ξ) (hτ ξ) (min_le_left _ _) δ hδ
  let A := C+∑ ξ ∈ F, D ξ
  have hA : 0 < A := add_pos_of_pos_of_nonneg hC (sum_nonneg (fun i _ => (hD i).le))
  refine ⟨A,hA,k,?_⟩
  filter_upwards [hsmall,(eventually_all_finset F).mpr (fun ξ _ => hbig ξ),
    eventually_ge_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ))]
    with T hs hbigT hT hlog η hη hη₁
  have hT₀ : 0 < T := zero_lt_one.trans_le hT
  have hL : 1 ≤ (Real.log T)^k := one_le_pow₀ hlog
  by_cases hη₀ : η ≤ a₀
  · have hsqrt : Real.sqrt η ≤ 1/B := by
      have hη' := hη₀.trans ((min_le_right a _).trans (min_le_right (21/100 : ℝ) _))
      simpa only [Real.sqrt_sq hB₀.le] using Real.sqrt_le_sqrt hη'
    have hB' : B*Real.sqrt η ≤ 1 := by
      have h := mul_le_mul_of_nonneg_left hsqrt hB.le
      rwa [mul_one_div,div_self hB.ne'] at h
    have heq : η^(3/2 : ℝ) = η*Real.sqrt η := by
      rw [show (3/2 : ℝ) = 1+1/2 by norm_num,
        Real.rpow_add_of_nonneg hη zero_le_one (by norm_num),Real.rpow_one,Real.sqrt_eq_rpow]
    have hpower : B*η^(3/2 : ℝ) ≤ (49/25)*η := by
      rw [heq]
      nlinarith only [mul_le_mul_of_nonneg_right hB' hη,hη]
    exact (hs η hη (hη₀.trans (min_le_left _ _))).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul (le_add_of_nonneg_right (sum_nonneg (fun ξ _ => (hD ξ).le)))
          (Real.rpow_le_rpow_of_exponent_le hT hpower) (Real.rpow_nonneg hT₀.le _) hA.le)
        (zero_le_one.trans hL))
  · have hη₂ : a₀ ≤ η := le_of_not_ge hη₀
    obtain ⟨ξ,hξ,hηU⟩ := Set.mem_iUnion₂.mp (hF ⟨hη₂,hη₁⟩)
    have hητ : η ≤ τ ξ := le_min hη₁ hηU.2.le
    have hτ' : τ ξ ≤ η+2*δ := (min_le_right _ _).trans (by linarith only [hηU.1])
    have hpower : (39/20)*τ ξ+δ ≤ (49/25)*η := by
      dsimp only [δ] at hτ' ⊢
      linarith only [hτ',hη₂,ha₀]
    have hDξ : D ξ ≤ A := by
      refine (single_le_sum (fun i _ => (hD i).le) hξ).trans ?_
      dsimp only [A]
      linarith
    calc
      _ ≤ fermatPsiHighDensityCount T (τ ξ) := fermatPsiHighDensityCount_mono T hητ
      _ ≤ D ξ*T^((39/20)*τ ξ+δ) := hbigT ξ hξ
      _ ≤ A*T^((49/25)*η) := mul_le_mul hDξ
        (Real.rpow_le_rpow_of_exponent_le hT hpower) (Real.rpow_nonneg hT₀.le _) hA.le
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hL

private theorem mem_fermatZetaZeros_iff {T : ℝ} {ρ : ℂ} :
    ρ ∈ fermatZetaZeros T ↔
      0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T ∧ riemannZeta ρ = 0 := by
  simp only [fermatZetaZeros,Set.Finite.mem_toFinset,riemannZeta.zeroes_rect,Set.mem_ofPred_eq,
    Set.mem_Ioo,Set.mem_Icc,← abs_le,riemannZeta.zeroes,and_assoc]

private theorem exists_pos_lowerBound_zeta_gap (T : ℝ) :
    ∃ b : ℝ, 0 < b ∧ ∀ ρ ∈ fermatZetaZeros T, b ≤ 1-ρ.re := by
  let s := (fermatZetaZeros T).image (fun ρ => 1-ρ.re)
  rcases s.eq_empty_or_nonempty with h | h
  · refine ⟨1,zero_lt_one,?_⟩
    intro ρ hρ
    have hm : 1-ρ.re ∈ s := mem_image_of_mem _ hρ
    simp [h] at hm
  · have hpos : 0 < s.min' h := by
      obtain ⟨ρ,hρ,hval⟩ := mem_image.mp (min'_mem s h)
      rw [← hval]
      linarith only [(fermatZetaZeros_realPart hρ).2]
    exact ⟨s.min' h,hpos,fun ρ hρ => min'_le s _ (mem_image_of_mem _ hρ)⟩

/-- The bounded-height zeros contribute a fixed positive gap, so the
ordinate-wise estimate suffices uniformly over the actual truncation. -/
theorem fermatPsiVinogradovKorobovGap_of_ordinate
    (hvk : FermatPsiVinogradovKorobovAtOrdinate) : FermatPsiVinogradovKorobovGap := by
  obtain ⟨κ,hκ,h⟩ := hvk
  obtain ⟨R₀,hR₀⟩ := eventually_atTop.mp h
  let R := max (Real.exp (Real.exp 1)) R₀
  obtain ⟨b,hb,hb'⟩ := exists_pos_lowerBound_zeta_gap R
  refine ⟨min κ b,lt_min hκ hb,?_⟩
  filter_upwards [eventually_ge_atTop R] with T hT ρ hρ
  let denom (t : ℝ) := (Real.log t)^(2/3 : ℝ)*(Real.log (Real.log t))^(1/3 : ℝ)
  have hmin : 0 ≤ min κ b := (lt_min hκ hb).le
  have hq (t : ℝ) (ht : R ≤ t) : Real.exp 1 ≤ Real.log t := by
    have ht' := (le_max_left (Real.exp (Real.exp 1)) R₀).trans ht
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) ht'
  have he : 1 ≤ Real.exp 1 := Real.one_le_exp_iff.mpr (by norm_num)
  have hq' (t : ℝ) (ht : R ≤ t) : 1 ≤ Real.log (Real.log t) := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) (hq t ht)
  have hden₁ : 1 ≤ denom T :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_rpow (he.trans (hq T hT)) (by norm_num))
      (Real.one_le_rpow (hq' T hT) (by norm_num))
  change min κ b / denom T ≤ 1-ρ.re
  have hmem := mem_fermatZetaZeros_iff.mp hρ
  by_cases hlow : |ρ.im| ≤ R
  · calc
      _ ≤ min κ b := div_le_self hmin hden₁
      _ ≤ b := min_le_right _ _
      _ ≤ _ := hb' _ (mem_fermatZetaZeros_iff.mpr ⟨hmem.1,hmem.2.1,hlow,hmem.2.2.2⟩)
  · let t := |ρ.im|
    have ht : R ≤ t := le_of_not_ge hlow
    have ht₀ : 0 < t := (Real.exp_pos _).trans_le ((le_max_left _ _).trans ht)
    have hlog := Real.log_le_log ht₀ hmem.2.2.1
    have hlog' := Real.log_le_log ((Real.exp_pos _).trans_le (hq t ht)) hlog
    have htD : 0 < denom t := by
      dsimp only [denom]
      exact mul_pos (Real.rpow_pos_of_pos ((Real.exp_pos _).trans_le (hq t ht)) _)
        (Real.rpow_pos_of_pos (zero_lt_one.trans_le (hq' t ht)) _)
    have hden : denom t ≤ denom T := by
      have h₀ : 0 ≤ Real.log t := by linarith only [hq t ht,he]
      have h₁ : 0 ≤ Real.log (Real.log t) := zero_le_one.trans (hq' t ht)
      dsimp only [denom]
      exact mul_le_mul (Real.rpow_le_rpow h₀ hlog (by norm_num))
        (Real.rpow_le_rpow h₁ hlog' (by norm_num)) (Real.rpow_nonneg h₁ _)
        (Real.rpow_nonneg (h₀.trans hlog) _)
    exact (div_le_div_of_nonneg_left hmin htD hden).trans
      ((div_le_div_of_nonneg_right (min_le_left _ _) htD.le).trans
        (hR₀ t ((le_max_right _ _).trans ht) ρ
          (mem_fermatZetaZeros_iff.mpr ⟨hmem.1,hmem.2.1,le_rfl,hmem.2.2.2⟩) rfl))

/-- The manuscript's three actual high-zero inputs suffice, with no
Riemann-hypothesis premise and no uniformity needed on the compact lines. -/
theorem fermatPsiHighZeroTail_of_ordinate_near_one_fixed {ν : ℝ}
    (hν : 0 < ν) (hν' : ν < 1/3) (hvk : FermatPsiVinogradovKorobovAtOrdinate)
    (hnear : FermatPsiNearOneDensity) (hfixed : FermatPsiFixedHighDensity) :
    FermatPsiHighZeroTail ν :=
  fermatPsiHighZeroTail_of_vinogradovKorobov_density hν hν'
    (fermatPsiVinogradovKorobovGap_of_ordinate hvk)
    (fermatPsiHighDensityBound_of_near_one_fixed hnear hfixed)

end FermatRank
