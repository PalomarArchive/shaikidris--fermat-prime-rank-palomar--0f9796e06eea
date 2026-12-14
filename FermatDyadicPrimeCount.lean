module
public import FermatFiniteTail
public import PrimeNumberTheoremAnd.Consequences
@[expose] public section

/-!
# A lower bound on the number of dyadic Fermat starts

The normalization of a mean over starts follows from the prime number theorem
at the two real endpoints.
-/

namespace FermatRank

open Filter Asymptotics

/-- The cardinality of the actual prime start set is eventually at least
`X / (4 * log X)`. -/
theorem eventually_primeStartIndices_card_lower :
    ∀ᶠ X : ℝ in atTop, X / (4 * Real.log X) ≤ ((primeStartIndices X).card : ℝ) := by
  obtain ⟨err, herr, hPNT⟩ := pi_alt
  have herrBound : ∀ᶠ X : ℝ in atTop, |err X| ≤ 1 / 16 := by
    simpa [Real.norm_eq_abs] using (isLittleO_iff.mp herr) (show (0 : ℝ) < 1 / 16 by norm_num)
  have hscale : Tendsto (fun X : ℝ => 2 * X) atTop atTop :=
    tendsto_id.const_mul_atTop (show (0 : ℝ) < 2 by norm_num)
  have hBoth : ∀ᶠ X : ℝ in atTop, |err (2 * X)| ≤ 1 / 16 := hscale.eventually herrBound
  filter_upwards [eventually_ge_atTop (8 : ℝ), herrBound, hBoth] with X hX he h2e
  have hx : 0 < X := by linarith
  have hl : 0 < Real.log X := Real.log_pos (by linarith)
  have hl2 : 0 < Real.log (2 * X) := Real.log_pos (by linarith)
  have hpow : Real.log 2 * 3 ≤ Real.log X := calc
    _ = Real.log ((2 : ℝ) ^ (3 : ℕ)) := by rw [Real.log_pow]; norm_num; ring
    _ ≤ _ := Real.log_le_log (by norm_num) (by norm_num; exact hX)
  have hlogs : Real.log (2 * X) ≤ (4 / 3) * Real.log X := by
    rw [Real.log_mul (by norm_num) hx.ne']
    linarith
  have hleft : (Nat.primeCounting ⌊X⌋₊ : ℝ) ≤ (17 / 16) * (X / Real.log X) := by
    rw [hPNT]
    have h := (abs_le.mp he).2
    calc
      _ = (1 + err X) * (X / Real.log X) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hright : (45 / 32) * (X / Real.log X) ≤ (Nat.primeCounting ⌊2 * X⌋₊ : ℝ) := by
    rw [hPNT]
    have h := (abs_le.mp h2e).1
    calc
      _ = (15 / 16) * ((2 * X) / ((4 / 3) * Real.log X)) := by ring
      _ ≤ (15 / 16) * ((2 * X) / Real.log (2 * X)) := mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left (by positivity) hl2 hlogs) (by norm_num)
      _ ≤ (1 + err (2 * X)) * ((2 * X) / Real.log (2 * X)) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by ring
  unfold primeStartIndices
  rw [Nat.card_Ico, Nat.cast_sub (Nat.monotone_primeCounting (Nat.floor_mono (by linarith)))]
  calc
    _ = (1 / 4) * (X / Real.log X) := by ring
    _ ≤ _ := by linarith [show 0 ≤ X / Real.log X by positivity]

end FermatRank
