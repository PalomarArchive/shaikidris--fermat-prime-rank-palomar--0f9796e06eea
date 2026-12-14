module
public import FermatHeightWeight

@[expose] public section

/-! # Local pairs with height decay

The quadratic inequality is applied to the two height weights only.
Both zero multiplicities remain linear in the pair sum.
-/

namespace FermatRank
open Filter Finset
open scoped Classical

/-- Energy of nearby zeros controlled by the weighted diagonal. -/
theorem fermat_height_energy_le (s : Finset ℂ) (m v : ℂ → ℝ)
    (hm : ∀ p ∈ s, 0 ≤ m p) {A : ℝ}
    (hl : ∀ p ∈ s, (∑ q ∈ s.filter (fun q => |p.im-q.im| ≤ 1), m q) ≤ A) :
    (∑ p ∈ s, ∑ q ∈ s, if |p.im-q.im| ≤ 1 then
      (v p*m p)*(v q*m q) else 0) ≤ A*(∑ p ∈ s, (v p)^2*m p) := by
  let f (p q : ℂ) := if |p.im-q.im| ≤ 1 then (v p)^2*m p*m q else 0
  have hf : (∑ p ∈ s, ∑ q ∈ s, f p q) ≤ A*∑ p ∈ s, (v p)^2*m p := by
    rw [mul_sum]
    apply sum_le_sum
    intro p hp
    rw [mul_comm A]
    have hw : 0 ≤ (v p)^2*m p := mul_nonneg (sq_nonneg _) (hm p hp)
    have hx := mul_le_mul_of_nonneg_left (hl p hp) hw
    rw [mul_sum,sum_filter] at hx
    exact hx
  have hsymm : (∑ p ∈ s, ∑ q ∈ s, f q p) = (∑ p ∈ s, ∑ q ∈ s, f p q) := sum_comm
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 2)
  calc
    _ ≤ ∑ p ∈ s, ∑ q ∈ s, (f p q + f q p) := by
      rw [mul_sum]
      apply sum_le_sum
      intro p hp
      rw [mul_sum]
      apply sum_le_sum
      intro q hq
      dsimp only [f]
      rw [abs_sub_comm q.im p.im]
      split
      · nlinarith only [mul_nonneg (sq_nonneg (v p-v q)) (mul_nonneg (hm p hp) (hm q hq))]
      · norm_num
    _ ≤ _ := by simp only [sum_add_distrib,hsymm]; linarith only [hf]

private theorem weighted_ordinate_abs_le {T : ℝ} {ρ : ℂ} (hρ : ρ ∈ fermatZetaZeros T) :
    |ρ.im| ≤ T := by
  have h : ρ ∈ riemannZeta.zeroes_rect (Set.Ioo 0 1) (Set.Icc (-T) T) := by
    simpa only [fermatZetaZeros,Set.Finite.mem_toFinset] using hρ
  exact abs_le.mpr h.2.1

theorem exists_fermat_height_energy_le_log_sq :
    ∃ B D : ℝ, 0 < B ∧ 0 < D ∧ ∀ T d : ℝ, 1 ≤ T → 0 < d → d ≤ 1 →
      let s := fermatZetaZeros T
      let b := fun p : ℂ => fermatHeightWeight d p.im * (riemannZeta.order p : ℝ)
      d * (∑ p ∈ s, ∑ q ∈ s, if |p.im-q.im| ≤ 1 then b p*b q else 0) ≤
        8*(8*(B+D*Real.log (T+3)))^2 := by
  obtain ⟨B,D,hB,hD,h,_htotal⟩ := exists_fermat_weighted_zeta_counts
  refine ⟨B,D,hB,hD,?_⟩
  intro T d hT hd hd'
  let s := fermatZetaZeros T
  let w (ρ : ℂ) := (riemannZeta.order ρ : ℝ)
  let A := 8*(B+D*Real.log (T+3))
  have hA : 0 ≤ A := by
    dsimp only [A]
    have hl : 0 ≤ Real.log (T+3) := Real.log_nonneg (by linarith)
    positivity
  have hs : s ⊆ fermatZetaZeros T := Subset.rfl
  have hmass (t : ℝ) (ht : |t| ≤ T+1) (u : Finset ℂ)
      (hu : u ⊆ s) (hl : ∀ ρ ∈ u, |t-ρ.im| < 1) :
      (∑ ρ ∈ u, w ρ) ≤ A :=
    (h T t u (hu.trans hs) hl).trans (by
      have hl' := Real.log_le_log (by positivity : 0 < |t|+2) (show |t|+2 ≤ T+3 by linarith)
      exact mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_mul_of_nonneg_left hl' hD.le) B)
        (by norm_num))
  have hlocal (ρ : ℂ) (hρ : ρ ∈ s) :
      (∑ ρ' ∈ s.filter (fun ρ' => |ρ.im-ρ'.im| ≤ 1), w ρ') ≤ 2*A := by
    let u := (s.filter (fun ρ' => |ρ.im-ρ'.im| ≤ 1))
    let a := u.filter (fun ρ' => ρ'.im ≤ ρ.im)
    let b := u.filter (fun ρ' => ¬ ρ'.im ≤ ρ.im)
    have hsum : (∑ ρ' ∈ a,w ρ') + ∑ ρ' ∈ b,w ρ' = ∑ ρ' ∈ u,w ρ' :=
      sum_filter_add_sum_filter_not _ _ _
    have hr := weighted_ordinate_abs_le (hs hρ)
    have ha : (∑ ρ' ∈ a, w ρ') ≤ A := by
      refine hmass (ρ.im-1/2) ?_ a ((filter_subset _ _).trans (filter_subset _ _)) ?_
      · rw [abs_le] at hr ⊢
        constructor <;> linarith
      · intro ρ' hρ'
        have ⟨hu,hh⟩ := mem_filter.mp hρ'
        have hk := abs_le.mp (mem_filter.mp hu).2
        apply abs_lt.mpr
        constructor <;> linarith
    have hb : (∑ ρ' ∈ b, w ρ') ≤ A := by
      refine hmass (ρ.im+1/2) ?_ b ((filter_subset _ _).trans (filter_subset _ _)) ?_
      · rw [abs_le] at hr ⊢
        constructor <;> linarith
      · intro ρ' hρ'
        have ⟨hu,hh⟩ := mem_filter.mp hρ'
        have hh' := lt_of_not_ge hh
        have hk := abs_le.mp (mem_filter.mp hu).2
        apply abs_lt.mpr
        constructor <;> linarith
    linarith only [hsum,ha,hb]
  have hw (p : ℂ) (hp : p ∈ s) : 0 ≤ w p := fermatZetaZeros_order_nonneg hp
  have hdiag := fermatHeightWeight_sq_sum_le s w hd hd' hA hw
    (fun _ hp => weighted_ordinate_abs_le hp) hmass
  have he := fermat_height_energy_le s w (fun p => fermatHeightWeight d p.im) hw hlocal
  refine (mul_le_mul_of_nonneg_left he hd.le).trans ?_
  rw [mul_left_comm d (2*A)]
  exact (mul_le_mul_of_nonneg_left hdiag (by positivity : 0 ≤ 2*A)).trans_eq
    (by dsimp [A]; ring)

end FermatRank
