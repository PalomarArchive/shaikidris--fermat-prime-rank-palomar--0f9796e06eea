module
public import PrimeOrdinaryXiMultiplicity
public import CompleteCharacterZeros
public import BombieriVinogradov.Helpers.RealAnalysis.HarmonicIcc

@[expose] public section

namespace PrimeShifts
open Complex.Hadamard Finset Real
open scoped Classical

private noncomputable def band (p : OrdinaryZeroIndex) : ℕ :=
  ⌊|(divisorZeroIndex₀_val p).im|⌋₊ + 1

private theorem band_bounds (p : OrdinaryZeroIndex) :
    (band p:ℝ)-1 ≤ |(divisorZeroIndex₀_val p).im| ∧
    |(divisorZeroIndex₀_val p).im| < (band p:ℝ) := by
  simp only [band, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
  exact ⟨Nat.floor_le (abs_nonneg _), Nat.lt_floor_add_one _⟩

private theorem band_card :
    ∃ B D : ℝ, 0 < B ∧ 0 < D ∧ ∀ (T : ℝ) (k : ℕ),
      (((ordinaryCriticalZeroIndices T).filter fun p => band p = k).card : ℝ) ≤
        16 * (B + D * log ((k:ℝ)+2)) := by
  obtain ⟨B,D,hB,hD,h⟩ := ordinary_local_count
  refine ⟨B,D,hB,hD,?_⟩
  intro T k
  let F := (ordinaryCriticalZeroIndices T).filter fun p => band p = k
  let G (t : ℝ) := F.filter fun p => |t - (divisorZeroIndex₀_val p).im| < 1
  have hk (t : ℝ) (ht : |t| ≤ k) : ((G t).card:ℝ) ≤ 8 * (B + D * log ((k:ℝ)+2)) := by
    have hh := h T t (G t) (fun p hp => (mem_filter.mp (mem_filter.mp hp).1).1)
      (fun p hp => (mem_filter.mp hp).2)
    refine hh.trans ?_
    gcongr
  by_cases hz : k = 0
  · subst k
    have he : F = ∅ := by ext; simp [F,band]
    change (F.card:ℝ) ≤ _
    rw [he,card_empty,Nat.cast_zero]
    have hlog : 0 < log ((0:ℕ)+2:ℝ) := log_pos (by norm_num)
    positivity
  have hk1 : 1 ≤ (k:ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
  let u := (k:ℝ)-1
  have hu : |u| ≤ (k:ℝ) := abs_le.mpr (by dsimp [u]; constructor <;> linarith)
  have hsub : F ⊆ G u ∪ G (-u) := by
    intro p hp
    have ht := band_bounds p
    rw [(mem_filter.mp hp).2] at ht
    have hu' : u = (k:ℝ)-1 := rfl
    by_cases hs : 0 ≤ (divisorZeroIndex₀_val p).im
    · rw [abs_of_nonneg hs] at ht
      exact mem_union_left _ (mem_filter.mpr ⟨hp,abs_lt.mpr (by constructor <;> linarith)⟩)
    · rw [abs_of_neg (lt_of_not_ge hs)] at ht
      exact mem_union_right _ (mem_filter.mpr ⟨hp,abs_lt.mpr (by constructor <;> linarith)⟩)
  have hc := (card_le_card hsub).trans (card_union_le _ _)
  have hc' : (F.card:ℝ) ≤ ((G u).card:ℝ) + ((G (-u)).card:ℝ) := by exact_mod_cast hc
  change (F.card:ℝ) ≤ _
  linarith only [hc',hk u hu,hk (-u) (by rwa [abs_neg])]

/-- Only the open-strip conclusion for the ordinary zeta function
is used to bound the conductor-one zero sum. -/
def OrdinaryCriticalLine : Prop :=
  ∀ s : ℂ, 0 < s.re → s.re < 1 → riemannZeta s = 0 → s.re = 1/2

theorem ordinaryCriticalLine_of_rh (h : RiemannHypothesis) : OrdinaryCriticalLine := by
  intro s hl hu hz
  refine h s hz ?_ (by intro he; simp [he] at hu)
  rintro ⟨n,rfl⟩
  rw [show (-2 * ((n:ℂ)+1)) = ((-2 * ((n:ℝ)+1) : ℝ):ℂ) by push_cast; rfl,
      Complex.ofReal_re] at hl
  linarith [Nat.cast_nonneg (α := ℝ) n]

theorem ordinaryCriticalLine_of_grh (h : DirichletGRH) : OrdinaryCriticalLine := by
  intro s hl hu hz
  exact h 1 1 s hl hu (by rwa [DirichletCharacter.LFunction_modOne_eq])

private theorem zero_term_bound (hg : OrdinaryCriticalLine) {x : ℕ} (hx : 0 < x)
    {T : ℝ} {p : OrdinaryZeroIndex} (hp : p ∈ ordinaryCriticalZeroIndices T) :
    ‖(x:ℂ)^(divisorZeroIndex₀_val p) / divisorZeroIndex₀_val p‖ ≤
      4 * √(x:ℝ) * (1 / (band p:ℝ)) := by
  let s := divisorZeroIndex₀_val p
  have hm : s ∈ ordinaryCriticalZeroValues T := mem_image_of_mem _ hp
  obtain ⟨hz,hl,hu,_⟩ := mem_ordinaryCriticalZeroValues_iff.mp hm
  have hσ : s.re = 1/2 := hg s hl hu hz
  have hr := Complex.re_le_norm s
  have hi := Complex.abs_im_le_norm s
  have hb : (band p:ℝ) ≤ 4 * ‖s‖ := by
    have h : (band p:ℝ)-1 ≤ |s.im| := (band_bounds p).1
    linarith
  have hpos : 0 < (band p:ℝ) := by unfold band; positivity
  have hrec : 1 / ‖s‖ ≤ 4 * (1 / (band p:ℝ)) := by
    rw [mul_one_div]
    exact (div_le_div_iff₀ (by linarith) hpos).mpr (by linarith)
  rw [norm_grh_zero_term hx hσ,norm_div,norm_one]
  exact (mul_le_mul_of_nonneg_left hrec (sqrt_nonneg _)).trans (le_of_eq (by ring))

/-- The truncation may be at any height up to x+1, independently
of the choice of the pole-free horizontal sides. -/
theorem ordinary_zero_sum_of_critical_line (hg : OrdinaryCriticalLine) :
    ∃ B D : ℝ, 0 < B ∧ 0 < D ∧ ∀ (x : ℕ), 0 < x → ∀ T : ℝ, T ≤ (x:ℝ)+1 →
      ‖∑ p ∈ ordinaryCriticalZeroIndices T,
        (x:ℂ)^(divisorZeroIndex₀_val p) / divisorZeroIndex₀_val p‖ ≤
      64 * (B + D * log ((x:ℝ)+3)) * √(x:ℝ) * (1 + log ((x:ℝ)+1)) := by
  obtain ⟨B,D,hB,hD,h⟩ := band_card
  refine ⟨B,D,hB,hD,?_⟩
  intro x hx T hT
  have hmap : ∀ p ∈ ordinaryCriticalZeroIndices T, band p ∈ Icc 1 (x+1) := by
    intro p hp
    refine mem_Icc.mpr ⟨Nat.succ_pos _,Nat.succ_le_succ ?_⟩
    have hlt := (mem_ordinaryCriticalZeroIndices.mp hp).2.2.trans_le hT
    have hh := (Nat.floor_le (abs_nonneg _)).trans_lt hlt
    rw [← Nat.cast_succ] at hh
    exact Nat.le_of_lt_succ (Nat.cast_lt.mp hh)
  let f : OrdinaryZeroIndex → ℝ :=
    fun p => ‖(x:ℂ)^(divisorZeroIndex₀_val p) / divisorZeroIndex₀_val p‖
  have hg0 : 0 ≤ log ((x:ℝ)+3) := log_nonneg (by linarith [(Nat.cast_nonneg (α:=ℝ) x)])
  refine (norm_sum_le _ _).trans ?_
  rw [← sum_fiberwise_of_maps_to hmap f]
  refine le_trans (b := ∑ k ∈ Icc 1 (x+1),
    64 * (B + D * log ((x:ℝ)+3)) * √(x:ℝ) * (1 / (k:ℝ))) ?_ ?_
  · refine sum_le_sum fun k hk => ?_
    let F := (ordinaryCriticalZeroIndices T).filter fun p => band p = k
    have hk' : (k:ℝ) ≤ (x:ℝ)+1 := by exact_mod_cast (mem_Icc.mp hk).2
    have hc : (F.card:ℝ) ≤ 16 * (B + D * log ((x:ℝ)+3)) := by
      refine (h T k).trans ?_
      have hh : log ((k:ℝ)+2) ≤ log ((x:ℝ)+3) := log_le_log (by positivity) (by linarith)
      exact mul_le_mul_of_nonneg_left (add_le_add_right
        (mul_le_mul_of_nonneg_left hh hD.le) _) (by norm_num)
    calc
      _ ≤ ∑ _p ∈ F, 4 * √(x:ℝ) * (1 / (k:ℝ)) := by
        refine sum_le_sum fun p hp => ?_
        have hz := zero_term_bound hg hx (mem_filter.mp hp).1
        rw [(mem_filter.mp hp).2] at hz
        exact hz
      _ = (F.card:ℝ) * (4 * √(x:ℝ) * (1 / (k:ℝ))) := by rw [sum_const,nsmul_eq_mul]
      _ ≤ _ := (mul_le_mul_of_nonneg_right hc (by positivity)).trans (le_of_eq (by ring))
  · rw [← mul_sum]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simpa only [Nat.cast_succ] using
      BombieriVinogradov.RealAnalysis.sum_one_div_Icc_le_one_add_log (x+1)

theorem ordinary_zero_sum_grh (hg : DirichletGRH) :
    ∃ B D : ℝ, 0 < B ∧ 0 < D ∧ ∀ (x : ℕ), 0 < x → ∀ T : ℝ, T ≤ (x:ℝ)+1 →
      ‖∑ p ∈ ordinaryCriticalZeroIndices T,
        (x:ℂ)^(divisorZeroIndex₀_val p) / divisorZeroIndex₀_val p‖ ≤
      64 * (B + D * log ((x:ℝ)+3)) * √(x:ℝ) * (1 + log ((x:ℝ)+1)) :=
  ordinary_zero_sum_of_critical_line (ordinaryCriticalLine_of_grh hg)

end PrimeShifts
