module
public import CompleteMangoldtTwist
@[expose] public section

/-!
# Partial summation for twisted prime counts

The logarithmic integral has normalization zero at two. Subtracting the
weighted error divided by log n leaves increments controlled by the
decrease of 1 / log n. Their bounds telescope on each integer interval.
-/

namespace PrimeShifts
open Real MeasureTheory
open scoped Classical

noncomputable def liTwo (x : ℝ) := ∫ t in (2:ℝ)..x, 1 / log t

private theorem li_integrable {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun t => 1 / log t) volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le hab]
  apply continuousOn_const.div
  · exact continuousOn_id.log (fun x hx => ne_of_gt (by change 0 < x; linarith [hx.1]))
  · intro x hx
    exact (log_pos (by linarith [hx.1] : 1 < x)).ne'

theorem liTwo_increments {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    (b-a) * (1 / log b) ≤ liTwo b - liTwo a ∧
    liTwo b - liTwo a ≤ (b-a) * (1 / log a) := by
  have h := li_integrable ha hab
  have he : liTwo b - liTwo a = ∫ t in a..b, 1 / log t := by
    unfold liTwo
    rw [← intervalIntegral.integral_add_adjacent_intervals (li_integrable le_rfl ha) h]
    ring
  rw [he]
  constructor
  · have h1 : (∫ _t in a..b, 1 / log b) ≤ ∫ t in a..b, 1 / log t := by
      apply intervalIntegral.integral_mono_on hab intervalIntegrable_const h
      intro t ht
      exact one_div_le_one_div_of_le (log_pos (by linarith [ht.1]))
        (log_le_log (by linarith [ht.1]) ht.2)
    simpa only [intervalIntegral.integral_const, smul_eq_mul] using h1
  · have h1 : (∫ t in a..b, 1 / log t) ≤ ∫ _t in a..b, 1 / log a := by
      apply intervalIntegral.integral_mono_on hab h intervalIntegrable_const
      intro t ht
      exact one_div_le_one_div_of_le (log_pos (by linarith))
        (log_le_log (by linarith) ht.1)
    simpa only [intervalIntegral.integral_const, smul_eq_mul] using h1

noncomputable def thetaTwistError {d : ℕ} (χ : DirichletCharacter ℂ d) (n : ℕ) : ℂ :=
  thetaTwist χ n - if χ = 1 then (n : ℂ) else 0

noncomputable def abelError {d : ℕ} (χ : DirichletCharacter ℂ d) (n : ℕ) : ℂ :=
  primeTwistError χ n (liTwo n) - ((1 / log (n:ℝ) : ℝ) : ℂ) * thetaTwistError χ n

private theorem abel_increment {d : ℕ} (χ : DirichletCharacter ℂ d)
    {n : ℕ} (hn : 2 ≤ n) :
    abelError χ (n+1) - abelError χ n =
      ((1 / log (n:ℝ) - 1 / log ((n:ℝ)+1) : ℝ) : ℂ) * thetaTwistError χ n +
      if χ = 1 then ((1 / log ((n:ℝ)+1) - (liTwo ((n:ℝ)+1) - liTwo n) : ℝ) : ℂ) else 0 := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hlog : (log ((n:ℝ)+1) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (log_pos (by linarith)).ne'
  unfold abelError thetaTwistError primeTwistError
  rw [thetaTwist_succ]
  split_ifs <;> push_cast <;> field_simp <;> ring

theorem norm_abel_increment {d : ℕ} (χ : DirichletCharacter ℂ d)
    {n : ℕ} (hn : 2 ≤ n) {E : ℝ} (hE : ‖thetaTwistError χ n‖ ≤ E) :
    ‖abelError χ (n+1) - abelError χ n‖ ≤
      (1 / log (n:ℝ) - 1 / log ((n:ℝ)+1)) * (E+1) := by
  have h := liTwo_increments (show (2:ℝ) ≤ n by exact_mod_cast hn)
    (show (n:ℝ) ≤ (n:ℝ)+1 by linarith)
  rw [add_sub_cancel_left, one_mul, one_mul] at h
  have hp := sub_nonneg.mpr (h.1.trans h.2)
  rw [abel_increment χ hn, mul_add, mul_one]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hp]
    exact mul_le_mul_of_nonneg_left hE hp
  · split
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr h.1)]
      linarith [h.2]
    · simpa using hp

theorem norm_abel_interval {d : ℕ} (χ : DirichletCharacter ℂ d)
    {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) {E : ℝ}
    (hE : ∀ n : ℕ, a ≤ n → n ≤ b → ‖thetaTwistError χ n‖ ≤ E) :
    ‖abelError χ b - abelError χ a‖ ≤
      (1 / log (a:ℝ) - 1 / log (b:ℝ)) * (E+1) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    have hb := norm_abel_increment χ (ha.trans hab) (hE b hab (Nat.le_succ b))
    have hi := ih (fun n h hn => hE n h (hn.trans (Nat.le_succ b)))
    refine (norm_sub_le_norm_sub_add_norm_sub _ (abelError χ b) _).trans ?_
    rw [Nat.cast_succ]
    linarith only [hb,hi]

theorem norm_liTwo_diff {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    ‖liTwo b - liTwo a‖ ≤ (b-a) * 2 := by
  obtain ⟨hl,hu⟩ := liTwo_increments ha hab
  have hb : 0 < log b := log_pos (by linarith)
  have ha' : 1/2 < log a := by
    have hlog := log_le_log (by norm_num : (0:ℝ) < 2) ha
    linarith [log_two_gt_d9]
  have hh : 1 / log a ≤ 2 := (div_le_iff₀ (by linarith : 0 < log a)).mpr (by linarith)
  rw [Real.norm_of_nonneg ((mul_nonneg (sub_nonneg.mpr hab) (by positivity)).trans hl)]
  exact hu.trans (mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr hab))

theorem primeTwistError_initial {d : ℕ} (χ : DirichletCharacter ℂ d)
    {a : ℕ} (ha : 2 ≤ a) :
    ‖primeTwistError χ a (liTwo a)‖ ≤ 3 * (a:ℝ) := by
  have ha' : (2:ℝ) ≤ a := by exact_mod_cast ha
  have hl := norm_liTwo_diff le_rfl ha'
  have hz : liTwo 2 = 0 := by simp [liTwo]
  rw [hz, sub_zero] at hl
  unfold primeTwistError
  refine (norm_sub_le _ _).trans (le_trans (add_le_add (norm_primeTwist_le χ a)
    (show ‖if χ = 1 then (liTwo a : ℂ) else 0‖ ≤ 2 * (a:ℝ) from ?_)) (by linarith))
  split
  · rw [Complex.norm_real]
    linarith
  · rw [norm_zero]
    positivity

theorem primeTwistError_interval {d : ℕ} (χ : DirichletCharacter ℂ d)
    {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) {E : ℝ}
    (hE : ∀ n : ℕ, a ≤ n → n ≤ b → ‖thetaTwistError χ n‖ ≤ E) :
    ‖primeTwistError χ b (liTwo b)‖ ≤ 3 * (a:ℝ) + 2 * (1 / log (a:ℝ)) * (E+1) := by
  have hl (n : ℕ) (hn : a ≤ n) (hn' : n ≤ b) :
      ‖((1 / log (n:ℝ) : ℝ) : ℂ) * thetaTwistError χ n‖ ≤ 1 / log (n:ℝ) * E := by
    have hlog : 0 < log (n:ℝ) := log_pos (by exact_mod_cast (show 1 < n by omega))
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (hE n hn hn') (by positivity)
  have ha0 : 0 < log (a:ℝ) := log_pos (by exact_mod_cast (show 1 < a by omega))
  have hb0 : 0 < log (b:ℝ) := log_pos (by exact_mod_cast (show 1 < b by omega))
  have h0 : ‖abelError χ a‖ ≤ 3 * (a:ℝ) + 1 / log (a:ℝ) * E :=
    (norm_sub_le _ _).trans (add_le_add (primeTwistError_initial χ ha) (hl a le_rfl hab))
  have h1 := (norm_le_norm_sub_add (abelError χ b) (abelError χ a)).trans
    (add_le_add (norm_abel_interval χ ha hab hE) h0)
  refine (norm_le_norm_sub_add (primeTwistError χ b (liTwo b))
    (((1 / log (b:ℝ) : ℝ) : ℂ) * thetaTwistError χ b)).trans ?_
  refine (add_le_add h1 (hl b hab le_rfl)).trans ?_
  linarith only [show (0:ℝ) ≤ 1 / log (a:ℝ) by positivity,
    show (0:ℝ) ≤ 1 / log (b:ℝ) by positivity]

theorem primeTwistError_real_endpoint {d : ℕ} (χ : DirichletCharacter ℂ d)
    {a : ℕ} {z : ℝ} (ha : 2 ≤ a) (haz : (a:ℝ) ≤ z) {E : ℝ}
    (hE : ∀ n : ℕ, a ≤ n → (n:ℝ) ≤ z → ‖thetaTwistError χ n‖ ≤ E) :
    ‖primeTwistError χ ⌊z⌋₊ (liTwo z)‖ ≤
      3 * (a:ℝ) + 2 * (1 / log (a:ℝ)) * (E+1) + 2 := by
  have hab := Nat.le_floor haz
  have hb := Nat.floor_le ((Nat.cast_nonneg a).trans haz)
  have hm := primeTwistError_interval χ ha hab
    (fun n h hn => hE n h ((Nat.cast_le.mpr hn).trans hb))
  refine (norm_le_norm_sub_add (primeTwistError χ ⌊z⌋₊ (liTwo z))
    (primeTwistError χ ⌊z⌋₊ (liTwo ⌊z⌋₊))).trans ?_
  rw [add_comm]
  refine add_le_add hm ?_
  have hi := norm_liTwo_diff (show (2:ℝ) ≤ ⌊z⌋₊ by exact_mod_cast ha.trans hab) hb
  unfold primeTwistError
  split
  · rw [sub_sub_sub_cancel_left, norm_sub_rev, ← Complex.ofReal_sub, Complex.norm_real]
    linarith [Nat.lt_floor_add_one z]
  · simp

end PrimeShifts
