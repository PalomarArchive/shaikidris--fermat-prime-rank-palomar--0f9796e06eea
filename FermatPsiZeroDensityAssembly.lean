module
public import FermatPsiCommonHeight
public import FermatPsiHighSources

@[expose] public section

/-! # Equation (3.3) from zero-free, density, and additive-energy bounds -/

namespace FermatRank

/-- The actual short prime-count estimate uses the high-zero source
estimates and the middle-strip affine energy bound. Both moments and
the common-height explicit formula are supplied by the checked proofs. -/
theorem fermatRestartShortCount_of_zero_free_density_energy {ν : ℝ}
    (hν : 0 < ν) (hν' : ν < 1/3)
    (hvk : FermatPsiVinogradovKorobovAtOrdinate)
    (hnear : FermatPsiNearOneDensity) (hfixed : FermatPsiFixedHighDensity)
    (henergy : FermatPsiAffineEnergyBound ν) :
    FermatRestartShortCount ν :=
  fermatRestartShortCount_of_high_tail_affine_energy hν hν'
    (fermatPsiHighZeroTail_of_ordinate_near_one_fixed hν hν' hvk hnear hfixed) henergy

end FermatRank
