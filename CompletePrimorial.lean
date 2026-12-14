module
public import PNTSharpPrimorial
@[expose] public section

/-!
# The totient ratio of the largest admissible primorial

For the upper bound on the budget we need only an upper bound on
φ(W)/W. Compare with a smaller primorial via its Euler product.
-/

namespace PrimeShifts
open Real Nat Finset Filter Asymptotics
open scoped Topology

/-- This definition does not choose between cutoffs on the same plateau. -/
def LargestCoverPrimorial (X : ℝ) (w : ℕ) : Prop :=
  (∃ n : ℕ, w = primorial n) ∧
  (w:ℝ) ≤ exp (log X / log (log X)) ∧
  ∀ n : ℕ, (primorial n:ℝ) ≤ exp (log X / log (log X)) → primorial n ≤ w

theorem largestCoverPrimorial_exists (X : ℝ) (hX : 1 < log X) :
    ∃ w : ℕ, LargestCoverPrimorial X w := by
  let T := exp (log X / log (log X))
  let S := (Iic ⌊T⌋₊).filter (fun n => (primorial n:ℝ) ≤ T)
  have hT : 1 ≤ T := one_le_exp (by exact div_nonneg (by linarith) (log_pos hX).le)
  have hS : S.Nonempty := ⟨0,mem_filter.mpr ⟨mem_Iic.mpr (Nat.zero_le _),by simpa using hT⟩⟩
  refine ⟨primorial (S.max' hS), ⟨_,rfl⟩,(mem_filter.mp (S.max'_mem hS)).2,?_⟩
  intro n hn
  have hle : n ≤ ⌊T⌋₊ := Nat.le_floor
    (le_trans (Nat.cast_le.mpr le_primorial_self) hn)
  exact primorial_mono (S.le_max' n (mem_filter.mpr ⟨mem_Iic.mpr hle, hn⟩))

private theorem primorial_ratio_antitone (a b : ℕ) (hab : primorial a ≤ primorial b) :
    ((primorial b).totient:ℝ) / primorial b ≤ ((primorial a).totient:ℝ) / primorial a := by
  rcases le_total a b with h | h
  · rw [primorial_totient_div,primorial_totient_div]
    apply prod_le_prod_of_subset_of_le_one₀
    · intro p hp
      obtain ⟨hp, hprime⟩ := Nat.mem_primesLE.mp hp
      exact Nat.mem_primesLE.mpr ⟨hp.trans h,hprime⟩
    · intro p hp
      have hp' : (1:ℝ) ≤ p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_le
      exact sub_nonneg.mpr (div_le_self (by norm_num) hp')
    · intro p _ _
      exact sub_le_self _ (by positivity)
  · rw [le_antisymm hab (primorial_mono h)]

/-- Mertens' constant for the normalized upper estimate. -/
theorem largestCoverPrimorial_totient_upper (b : ℝ)
    (hb : exp (-eulerMascheroniConstant) < b) :
    ∀ᶠ X : ℝ in atTop, ∀ w, LargestCoverPrimorial X w →
      (w.totient:ℝ)/w * log (log X) ≤ b := by
  let u (X : ℝ) := exp (log X / log (log X))
  let w₀ (X : ℝ) := primorial ⌊log (u X) / (4 * Real.log 4)⌋₊
  let k := exp (-eulerMascheroniConstant)
  have hl : Tendsto (fun X : ℝ => log X / log (log X)) atTop atTop :=
    reduced_window_ratio_tendsto.comp tendsto_log_atTop
  have hu : Tendsto u atTop atTop := tendsto_exp_atTop.comp hl
  have hA := tendsto_log_atTop.comp tendsto_log_atTop
  have ht : (fun X : ℝ => log (log (u X))) ~[atTop] (fun X => log (log X)) := by
    have hsmall : (fun t : ℝ => log (log t)) =o[atTop] (fun t => log t) := by
      simpa only [Function.comp_def,id_eq] using isLittleO_log_id_atTop.comp_tendsto tendsto_log_atTop
    have hr : (fun t : ℝ => log t - log (log t)) ~[atTop] (fun t => log t) :=
      IsEquivalent.refl.sub_isLittleO hsmall
    apply (hr.comp_tendsto tendsto_log_atTop).congr_left
    filter_upwards [tendsto_log_atTop.eventually (eventually_gt_atTop (1:ℝ))] with X hX
    simp only [u, Function.comp_apply, log_exp, log_div (by linarith : log X ≠ 0)
      (log_pos hX).ne']
  have hconst : (fun _ : ℝ => k) ~[atTop] (fun _ => k) := IsEquivalent.refl
  have hratio : (fun X : ℝ => ((w₀ X).totient:ℝ) / w₀ X) ~[atTop]
      (fun X => k/log (log X)) :=
    (primorial_cutoff_totient_ratio_asymptotic.comp_tendsto hu).trans (hconst.div ht)
  have hden : ∀ᶠ X : ℝ in atTop, k/log (log X) ≠ 0 := by
    filter_upwards [hA.eventually (eventually_ne_atTop 0)] with X hx
    exact div_ne_zero (exp_pos _).ne' hx
  have hlim := ((isEquivalent_iff_tendsto_one hden).mp hratio).mul_const k
  rw [one_mul] at hlim
  filter_upwards [hlim.eventually (gt_mem_nhds hb),
    hA.eventually (eventually_gt_atTop 0), hu.eventually (eventually_ge_atTop 1)]
      with X hnear hAX huX
  intro w hw
  obtain ⟨⟨n,rfl⟩,_,hmax⟩ := hw
  have hsq : (w₀ X:ℝ)^2 ≤ u X := primorial_log_cutoff_sq_le (u X) huX
  have hle : (w₀ X:ℝ) ≤ u X := by nlinarith [sq_nonneg ((w₀ X:ℝ)-1)]
  have ha := primorial_ratio_antitone _ n (hmax _ hle)
  refine (mul_le_mul_of_nonneg_right ha (show 0 ≤ log (log X) from hAX.le)).trans ?_
  have hk : 0 < k := exp_pos _
  change ((w₀ X).totient:ℝ) / w₀ X / (k / log (log X)) * k < b at hnear
  have he : ((w₀ X).totient:ℝ) / w₀ X / (k / log (log X)) * k =
      ((w₀ X).totient:ℝ) / w₀ X * log (log X) := by
    have hne : 0 < log (log X) := hAX
    rw [div_div_eq_mul_div,div_mul_cancel₀ _ hk.ne']
  exact (he ▸ hnear).le

end PrimeShifts
