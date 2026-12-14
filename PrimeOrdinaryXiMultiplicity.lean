module
public import PrimeOrdinaryZeroSum
public import PrimeOrdinaryXiLocalCount
public import BombieriVinogradov.Proof.SiegelWalfisz.ZeroFree.GammaFactorRegularity

@[expose] public section

namespace PrimeShifts
open Complex Filter Finset
open scoped Topology Classical

/-- The completion factor is analytic and invertible in the open strip.
In particular the equality preserves multiplicities, including repeated zeros. -/
theorem ordinary_xi_order {ρ : ℂ} (hlo : 0 < ρ.re) (hhi : ρ.re < 1) :
    analyticOrderNatAt riemannXi ρ =
      analyticOrderNatAt zetaTimesSMinusOne_entire ρ := by
  have hρ0 : ρ ≠ 0 := by intro h; rw [h] at hlo; norm_num at hlo
  have hρ1 : ρ ≠ 1 := by intro h; rw [h] at hhi; norm_num at hhi
  have hpos : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const continuous_re
  have hdiff : DifferentiableOn ℂ Gammaℝ {s : ℂ | 0 < s.re} := by
    intro s hs
    exact (BombieriVinogradov.SiegelWalfisz.Complex.differentiableAt_Gammaℝ_of_re_pos hs).differentiableWithinAt
  have hg := hdiff.analyticOnNhd hpos ρ hlo
  let F : ℂ → ℂ := fun s => s * Gammaℝ s / 2
  have hf : AnalyticAt ℂ F ρ := by
    exact (analyticAt_id.mul hg).div_const (c := (2:ℂ))
  have hu : F ρ ≠ 0 := div_ne_zero (mul_ne_zero hρ0 (Gammaℝ_ne_zero_of_re_pos hlo)) two_ne_zero
  have hlocal : riemannXi =ᶠ[𝓝 ρ] F * zetaTimesSMinusOne_entire := by
    filter_upwards [hpos.mem_nhds hlo, eventually_ne_nhds hρ1] with s hs hs1
    have hs0 : s ≠ 0 := by
      change 0 < s.re at hs
      intro h
      rw [h] at hs
      norm_num at hs
    have hG := Gammaℝ_ne_zero_of_re_pos hs
    rw [riemannXi_eq_mul_completedRiemannZeta hs0 hs1, Pi.mul_apply,
      zetaTimesSMinusOne_entire_eq_mul_riemannZeta hs1, riemannZeta_def_of_ne_zero hs0]
    dsimp [F]
    field_simp
  have ha := analyticOrderAt_congr hlocal
  rw [analyticOrderAt_mul hf (zetaTimesSMinusOne_entire_differentiable.analyticAt ρ),
      hf.analyticOrderAt_eq_zero.mpr hu, zero_add] at ha
  exact congrArg ENat.toNat ha

theorem ordinary_xi_mult {ρ : ℂ} (hlo : 0 < ρ.re) (hhi : ρ.re < 1) :
    (MeromorphicOn.divisor zetaTimesSMinusOne_entire Set.univ ρ).toNat =
      (MeromorphicOn.divisor riemannXi Set.univ ρ).toNat := by
  rw [Hadamard.divisor_univ_eq_analyticOrderNatAt_int zetaTimesSMinusOne_entire_differentiable,
    Hadamard.divisor_univ_eq_analyticOrderNatAt_int differentiable_riemannXi,
    ordinary_xi_order hlo hhi]

/-- Map the occurrence number of a zero to the same occurrence for xi. -/
noncomputable def ordinaryXiIndex {T : ℝ} (p : ↥(ordinaryCriticalZeroIndices T)) :
    RiemannXiDivisorZeroIndex :=
  let h := mem_ordinaryCriticalZeroIndices.mp p.property
  ⟨⟨p.val.val.1, Fin.cast (ordinary_xi_mult h.1 h.2.1) p.val.val.2⟩, p.val.property⟩

theorem ordinaryXiIndex_injective {T : ℝ} :
    Function.Injective (ordinaryXiIndex (T := T)) := by
  rintro ⟨⟨⟨a,i⟩,ha⟩,h⟩ ⟨⟨⟨b,j⟩,hb⟩,k⟩ he
  have h1 : a = b := congrArg (fun p : RiemannXiDivisorZeroIndex => p.val.1) he
  subst b
  have h2 : i.val = j.val := congrArg (fun p : RiemannXiDivisorZeroIndex => p.val.2.val) he
  have hij := Fin.ext h2
  subst j
  rfl

theorem ordinary_local_count :
    ∃ B D : ℝ, 0 < B ∧ 0 < D ∧ ∀ (T t : ℝ) (F : Finset OrdinaryZeroIndex),
      F ⊆ ordinaryCriticalZeroIndices T →
      (∀ p ∈ F, |t - (Hadamard.divisorZeroIndex₀_val p).im| < 1) →
      (F.card : ℝ) ≤ 8 * (B + D * Real.log (|t|+2)) := by
  obtain ⟨B,D,hB,hD,h⟩ := exists_xi_zero_local_finset_card_le_log
  refine ⟨B,D,hB,hD,?_⟩
  intro T t F hF ht
  let pick : ↥F → RiemannXiDivisorZeroIndex :=
    fun p => ordinaryXiIndex (T := T) ⟨p.val,hF p.property⟩
  have hi : Function.Injective pick :=
    fun _ _ he => Subtype.ext (congrArg
      (fun p : ↥(ordinaryCriticalZeroIndices T) => p.val)
      (ordinaryXiIndex_injective (T := T) he))
  have hc := h t (F.attach.image pick) (by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    exact ht q.val q.property)
  rwa [card_image_of_injective _ hi,card_attach] at hc

end PrimeShifts
