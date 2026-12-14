module
public import FermatPsiAffineEnergy

@[expose] public section

/-! # The ordinary Riemann-hypothesis route to (3.3) -/

namespace FermatRank

open Filter Finset
open scoped Classical Topology

/-- Every zero appearing in the actual finite cutoff is on the critical
line under Mathlib's ordinary Riemann hypothesis. -/
theorem fermatZetaZeros_re_eq_half_of_RH (hRH : RiemannHypothesis)
    {T : ℝ} {ρ : ℂ} (hρ : ρ ∈ fermatZetaZeros T) :
    ρ.re = 1/2 := by
  have h : ρ ∈ riemannZeta.zeroes_rect (Set.Ioo 0 1) (Set.Icc (-T) T) := by
    simpa only [fermatZetaZeros,Set.Finite.mem_toFinset] using hρ
  apply hRH ρ h.2.2
  · rintro ⟨n,hn⟩
    have hpos := h.1.1
    rw [hn] at hpos
    norm_num at hpos
    have h₀ : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
    linarith
  · intro hn
    have hlt := h.1.2
    simp [hn] at hlt

/-- The high strip is empty at every cutoff under the ordinary Riemann
hypothesis. -/
theorem fermatPsiHighZeros_eq_empty_of_RH (hRH : RiemannHypothesis) (T : ℝ) :
    fermatPsiHighZeros T = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro ρ hρ
  have hp : 79/100 ≤ ρ.re := (mem_filter.mp hρ).2
  rw [fermatZetaZeros_re_eq_half_of_RH hRH (mem_filter.mp hρ).1] at hp
  norm_num at hp

/-- The unit-tolerance energy is zero strictly to the right of the
critical line under the ordinary Riemann hypothesis. -/
theorem fermatPsiZeroEnergy_eq_zero_of_RH (hRH : RiemannHypothesis) {σ : ℝ}
    (hσ : 1/2 < σ) (T : ℝ) : fermatPsiZeroEnergy σ T = 0 := by
  have hfilter : (fermatZetaZeros T).filter (fun ρ => σ ≤ ρ.re) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro ρ hρ
    have ⟨hzero,hre⟩ := mem_filter.mp hρ
    rw [fermatZetaZeros_re_eq_half_of_RH hRH hzero] at hre
    exact (not_le_of_gt hσ) hre
  simp [fermatPsiZeroEnergy,hfilter]

/-- Ordinary RH supplies the pointwise high-zero bound, using the
empty sum at every height. -/
theorem fermatPsiHighZeroTail_of_RH {ν : ℝ} (hν' : ν < 1/3) (hRH : RiemannHypothesis) :
    FermatPsiHighZeroTail ν := by
  refine ⟨(ν+1/3)/2,1,1,by linarith,by linarith,by norm_num,by norm_num,?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with X hX T _ j _ x _
  rw [fermatPsiHighZeros_eq_empty_of_RH hRH T]
  simp only [fermatPsiZeroSum,sum_empty,norm_zero]
  unfold fermatShortPsiGridLength fermatShortPsiScale
  have hX₀ : 0 ≤ X := zero_le_one.trans hX
  positivity

/-- The cubic energy bound suffices at `σ = 1/2`. Every strip beginning
strictly to the right has zero energy under ordinary RH. -/
theorem fermatPsiAffineEnergyBound_of_RH (ν : ℝ) (hRH : RiemannHypothesis) :
    FermatPsiAffineEnergyBound ν := by
  intro m δ hm hδ
  obtain ⟨C,hC,h⟩ := eventually_fermatPsiZeroEnergy_le_affine_low hδ
  obtain ⟨R,hR⟩ := eventually_atTop.mp (h.and (eventually_ge_atTop (1 : ℝ)))
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_fermatPsiAdmissibleHeight_ge ν R] with X hX T hT i hi
  let σ := fermatPsiStripStart m i
  have hσ : 1/2 ≤ σ := (fermatPsiStripStart_bounds hm hi).1
  have hBound := hR T (hX T hT)
  change fermatPsiZeroEnergy σ T ≤ C*T^(fermatShortPsiEnergyExponent σ+δ)
  rcases lt_or_eq_of_le hσ with hgt | heq
  · rw [fermatPsiZeroEnergy_eq_zero_of_RH hRH hgt]
    have hT₀ : 0 ≤ T := zero_le_one.trans hBound.2
    positivity
  · apply hBound.1
    rw [← heq]
    norm_num [fermatShortPsiExponent]

/-- The exact short prime-count conclusion (3.3) under Mathlib's
ordinary Riemann hypothesis, with the explicit formula and moment
estimates supplied by the verified finite-zero analysis. -/
theorem fermatRestartShortCount_of_RH {ν : ℝ}
    (hν : 0 < ν) (hν' : ν < 1/3) (hRH : RiemannHypothesis) :
    FermatRestartShortCount ν :=
  fermatRestartShortCount_of_high_tail_affine_energy hν hν'
    (fermatPsiHighZeroTail_of_RH hν' hRH) (fermatPsiAffineEnergyBound_of_RH ν hRH)

end FermatRank
