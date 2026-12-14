module
public import CompleteAbel
@[expose] public section

/-!
# Uniform weighted estimate sufficient for complete coverage

It suffices to bound a twisted Mangoldt sum at integer n for primitive
characters of conductor at most n. The principal character at conductor
one requires the ordinary Chebyshev estimate. The modulus may grow with n.
-/

namespace PrimeShifts
open Finset Real Filter
open scoped Topology Classical

def CompletePrimitiveMangoldtEstimate : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
    ∀ d : ℕ, 0 < d → d ≤ n → ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive →
      ‖mangoldtTwist χ n - if χ = 1 then (n : ℂ) else 0‖ ≤
        C * √(n:ℝ) * log (n:ℝ)^2

private theorem thetaTwist_scale {d n : ℕ} (χ : DirichletCharacter ℂ d)
    {C X : ℝ} (hC : 0 ≤ C) (hX : 4 ≤ X) (hL : 1 ≤ log X) (hn : 1 ≤ n)
    (hn' : (n:ℝ) ≤ 2*X)
    (hψ : ‖mangoldtTwist χ n - if χ = 1 then (n : ℂ) else 0‖ ≤
        C * √(n:ℝ) * log (n:ℝ)^2) :
    ‖thetaTwistError χ n‖ ≤ (8*C+8) * √X * log X ^ 2 := by
  have hx : 0 < X := by linarith
  have hS : √(n:ℝ) ≤ 2*√X := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity, by rw [mul_pow, Real.sq_sqrt hx.le]; linarith⟩
  have hl : log (n:ℝ) ≤ 2 * log X := by
    rw [← show log (X^2) = 2 * log X by rw [Real.log_pow]; norm_num]
    exact log_le_log (by exact_mod_cast (show 0 < n by omega) : (0:ℝ) < n) (by nlinarith)
  have hl' := Real.log_nonneg (by exact_mod_cast hn : (1:ℝ) ≤ n)
  have he : ‖thetaTwist χ n - mangoldtTwist χ n‖ ≤ 2 * √(n:ℝ) * log n := by
    rw [norm_sub_rev]
    exact mangoldtTwist_sub_theta_le χ hn
  unfold thetaTwistError
  refine (norm_sub_le_norm_sub_add_norm_sub _ (mangoldtTwist χ n) _).trans
    ((add_le_add he hψ).trans ?_)
  calc
    _ ≤ 2 * (2*√X) * (2*log X) + C * (2*√X) * (2*log X)^2 := by gcongr
    _ ≤ 2 * (2*√X) * (2*log X^2) + C * (2*√X) * (2*log X)^2 := by
      gcongr
      nlinarith
    _ = _ := by ring

private theorem abel_scale {C X : ℝ} (hC : 0 ≤ C) (hx : 4 ≤ X) (hL : 1 ≤ log X) :
    3 * (⌈√X⌉₊:ℝ) + 2 * (1 / log (⌈√X⌉₊:ℝ)) *
      ((8*C+8) * √X * log X ^ 2 + 1) + 2 ≤ (32*C+44) * √X * log X := by
  have hX : 0 < X := by linarith
  have hS : 2 ≤ √X := (le_sqrt (by norm_num) hX.le).mpr (by linarith)
  have ha := Nat.ceil_lt_add_one (sqrt_nonneg X)
  have hlog := log_le_log (show 0 < √X by positivity) (Nat.le_ceil (√X))
  rw [Real.log_sqrt hX.le] at hlog
  have hL' : 0 < log X := by linarith
  have hA : 1 / log (⌈√X⌉₊:ℝ) ≤ 2 / log X :=
    (div_le_div_iff₀ (by linarith) hL').mpr (by linarith)
  have hV : 1 ≤ √X * log X ^ 2 := one_le_mul_of_one_le_of_one_le
    (by linarith) (one_le_pow₀ hL)
  have hW : √X ≤ √X * log X := le_mul_of_one_le_right (sqrt_nonneg _) hL
  calc
    _ ≤ 3 * (⌈√X⌉₊:ℝ) + 2 * (2 / log X) *
        ((8*C+8) * √X * log X ^ 2 + √X * log X ^ 2) + 2 := by gcongr
    _ = 3 * (⌈√X⌉₊:ℝ) + (32*C+36)*√X*log X + 2 := by field_simp; ring
    _ ≤ _ := by linarith

theorem completePrimitivePrimeEstimate_of_mangoldt
    (hp : CompletePrimitiveMangoldtEstimate) : CompletePrimitivePrimeEstimate := by
  obtain ⟨C,hC,he⟩ := hp
  have hA : Tendsto (fun X : ℝ => log (log X)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_log_atTop
  obtain ⟨n₀,hn₀⟩ := eventually_atTop.1 he
  refine ⟨0,32*C+44,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (4:ℝ), hA.eventually (eventually_ge_atTop 2),
    tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    tendsto_sqrt_atTop.eventually (eventually_ge_atTop (n₀:ℝ))] with X hx hA' hL hN
  intro w hw d hd χ hχ z hz hz'
  have hx0 : 0 < X := by linarith
  have hS : 2 ≤ √X := (le_sqrt (by norm_num) hx0.le).mpr (by linarith)
  have hw0 : 0 < w := by
    obtain ⟨k,hk⟩ := hw.1
    rw [hk]
    exact primorial_pos _
  have hsize : (w:ℝ) ≤ √X := by
    refine hw.2.1.trans ?_
    rw [← Real.exp_log (show 0 < √X by positivity), Real.log_sqrt hx0.le]
    exact exp_le_exp.mpr (div_le_div_of_nonneg_left (by linarith) (by norm_num) hA')
  have ha : 2 ≤ ⌈√X⌉₊ := by exact_mod_cast hS.trans (Nat.le_ceil _)
  have haz : (⌈√X⌉₊:ℝ) ≤ z := by
    have h := Nat.ceil_lt_add_one (sqrt_nonneg X)
    nlinarith [sq_sqrt hx0.le]
  rw [zero_add]
  refine (primeTwistError_real_endpoint χ ha haz ?_).trans (abel_scale hC hx hL)
  intro n hn hn'
  have hs : √X ≤ (n:ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hn)
  have hd' : d ≤ n := (Nat.le_of_dvd hw0 hd).trans (Nat.cast_le.mp (hsize.trans hs))
  exact thetaTwist_scale χ hC hx hL ((by omega : 1 ≤ ⌈√X⌉₊).trans hn) (hn'.trans hz')
    (hn₀ n (Nat.cast_le.mp (hN.trans hs)) d (Nat.pos_of_dvd_of_pos hd hw0) hd' χ hχ)

theorem completeProgressionEstimate_of_mangoldt
    (hp : CompletePrimitiveMangoldtEstimate) : CompleteProgressionEstimate :=
  completeProgressionEstimate_of_primitive (completePrimitivePrimeEstimate_of_mangoldt hp)

end PrimeShifts
