module
public import PrimeOrdinaryLeftIntegral
public import PrimeOrdinaryHorizontalIntegral
public import PrimeOrdinaryExplicitFormulaBridge

@[expose] public section

namespace PrimeShifts
open Real Finset
open BombieriVinogradov.SiegelWalfisz
open scoped Classical

theorem ordinary_log_scale {x : ℕ} (_hx : 2 < x) {t : ℝ}
    (h1 : 1 ≤ t) (ht : t ≤ (x:ℝ)^2) : 0 ≤ log t ∧ log t ≤ 2 * log x := by
  refine ⟨log_nonneg h1,?_⟩
  have he : log ((x:ℝ)^2) = 2 * log x := by rw [log_pow]; norm_num
  rw [← he]
  exact log_le_log (by linarith) ht

private theorem hnorm (f : ℂ → ℂ) (a b t : ℝ) :
    ‖HIntegral' f a b t‖ ≤ ‖HIntegral f a b t‖ := by
  rw [HIntegral',smul_eq_mul,norm_mul]
  refine mul_le_of_le_one_left (norm_nonneg _) ?_
  rw [norm_div,norm_one,norm_mul,norm_mul,Complex.norm_I,
    Complex.norm_real,Real.norm_of_nonneg Real.pi_pos.le,
    show ‖(2:ℂ)‖ = 2 by norm_num, mul_one]
  exact (div_le_iff₀ (by positivity)).mpr (by linarith [Real.pi_gt_three])

/-- A pole-free height in [H,H+1] controls all three sides at once.
The bound uses the same H at each summation endpoint. -/
theorem ordinary_broken_boundary_bound :
    ∃ K : ℝ, 0 < K ∧ ∀ (x : ℕ), 2 < x → ∀ H : ℝ, 2 ≤ H → H ≤ x →
      ∃ T : ℝ, H ≤ T ∧ T ≤ H+1 ∧
      Disjoint (RectangleBorder (explicitFormulaContourLowerLeft ((1:ℝ)/2) T)
        (explicitFormulaContourUpperRight (optimizedPerronLine x) T))
        {ρ | meromorphicOrderAt
          (fun s : ℂ => logDeriv riemannZeta s * (-((x:ℂ)^s/s))) ρ < 0} ∧
      ‖explicitFormulaBrokenBoundaryIntegral
        (fun s : ℂ => logDeriv riemannZeta s * (-((x:ℂ)^s/s)))
        (1/2) (optimizedPerronLine x) T‖ ≤ K * ((x:ℝ) / H * log x ^ 2) := by
  obtain ⟨A,C,hA,hC,hV⟩ := ordinary_left_integral
  obtain ⟨B,hB,hH⟩ := exists_ordinary_horizontal_integral_bound
  refine ⟨2 * (81*B) + 24*(A+2*C),by positivity,?_⟩
  intro x hx H hH0 hHx
  obtain ⟨T,hT,hT',hdis,hhor⟩ := hH x hx H hH0
  refine ⟨T,hT,hT',hdis,?_⟩
  have h0 : 0 < H := by linarith
  have ht : 0 < T := by linarith
  have hx' : (3:ℝ) ≤ x := by exact_mod_cast (show 3 ≤ x by omega)
  have hL := one_le_log_natCast hx
  have hL0 : 0 < log x := by linarith
  have hq : 1 ≤ (x:ℝ)/H := (one_le_div h0).mpr hHx
  let f : ℂ → ℂ := fun s => logDeriv riemannZeta s * (-((x:ℂ)^s/s))
  let M : ℝ := (x:ℝ) / H * log x ^ 2
  have hhor' (t : ℝ) (h : t = T ∨ t = -T) :
      ‖HIntegral f (-(1:ℝ)/2) (optimizedPerronLine x) t‖ ≤ 81 * B * M := by
    have hl := ordinary_log_scale hx (t := H+3) (by linarith) (by nlinarith)
    have hw : |optimizedPerronLine x - (-(1:ℝ)/2)| ≤ 3 := by
      rw [abs_le]
      constructor <;> linarith [optimizedPerronLine_gt_one hx, optimizedPerronLine_le_two hx]
    have hl' : 1 + log (H+3) ≤ 3 * log x := by linarith [hl.2]
    have hl0 := hl.1
    refine (hhor t h).trans ?_
    calc
      _ ≤ (B*(3*log x)^2 * (3*(x:ℝ)/H)) * 3 := by gcongr
      _ = 81*B*M := by dsimp [M]; ring
  have hv : ‖VIntegral' f (-(1:ℝ)/2) (-T) T‖ ≤ 24*(A+2*C) * M := by
    refine (hV x (by omega) T ht.le).trans ?_
    have hl1 := ordinary_log_scale hx (t := T+1) (by linarith) (by nlinarith)
    have hl2 := ordinary_log_scale hx (t := T+2) (by linarith) (by nlinarith)
    have ha := le_mul_of_one_le_right hA.le hL
    have hl0 := hl2.1
    calc
      _ ≤ 12 * (A * log x + C * (2 * log x)) * (2 * log x) := by
        gcongr <;> first | exact hl1.1 | exact hl1.2 | exact hl2.2
      _ = 24*(A+2*C) * log x ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (sq_nonneg _) hq) (by positivity)
  have hbot : ‖HIntegral' f (optimizedPerronLine x) (-(1:ℝ)/2) (-T)‖ ≤ 81 * B * M := by
    refine (hnorm _ _ _ _).trans ?_
    rw [HIntegral_symm, norm_neg]
    exact hhor' (-T) (Or.inr rfl)
  have htop := (hnorm f (-(1:ℝ)/2) (optimizedPerronLine x) T).trans (hhor' T (Or.inl rfl))
  unfold explicitFormulaBrokenBoundaryIntegral
  rw [show -((1:ℝ)/2) = -(1:ℝ)/2 by ring]
  refine (norm_add_le _ _).trans (le_trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add hbot hv)) htop) ?_)
  exact le_of_eq (by dsimp [M]; ring)

end PrimeShifts
