module
public import FermatPowerRankLogWeight
public import FermatStepModelError
@[expose] public section

/-!
# The actual power-rank Fermat mean from prime-span estimates

The typical, moderate, and extreme start sets supply different estimates.
The mean on the whole prime block follows after bounding the contribution
of each set and evaluating the quadratic model.
-/

namespace FermatRank

open Filter Asymptotics Finset


/-- The forward span at the prescribed power rank. -/
noncomputable def fermatPowerRankSpan (c β : ℝ) (i : ℕ) : ℝ :=
  (nthPrime (i + fermatPowerRank c β (nthPrime i)) : ℝ) - nthPrime i

/-- The prime-span estimates for the three sets in the power-rank argument.
The fixed positive power loss `1/100` leaves decay in the extreme term. -/
structure PowerRankSpanDecomposition (X c β A : ℝ) where
  extreme : Finset ℕ
  moderate : Finset ℕ
  extreme_subset : extreme ⊆ primeStartIndices X
  moderate_subset : moderate ⊆ primeStartIndices X
  disjoint : Disjoint extreme moderate
  extreme_count : (extreme.card : ℝ) ≤ A * X ^ (-77 / 260 + 1 / 100 : ℝ) * (primeStartIndices X).card
  moderate_count : (moderate.card : ℝ) ≤ A / Real.log X ^ 4 * (primeStartIndices X).card
  extreme_span : ∀ i ∈ extreme, fermatPowerRankSpan c β i ≤ A * X ^ (17 / 30 + 1 / 100 : ℝ)
  moderate_span : ∀ i ∈ moderate,
    fermatPowerRankSpan c β i ≤ A * ((nthPrime i : ℝ) ^ β * Real.log (nthPrime i))
  typical_span : ∀ i ∈ primeStartIndices X \ (extreme ∪ moderate),
    |fermatPowerRankSpan c β i - c * ((nthPrime i : ℝ) ^ β * Real.log (nthPrime i))| ≤
      A * ((nthPrime i : ℝ) ^ β * Real.log (nthPrime i)) / Real.log X ^ 3

/-- The uniform prime-span estimate used above the pointwise threshold. -/
def UniformPowerRankSpanEstimate (c β : ℝ) : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∀ᶠ X : ℝ in atTop, ∀ i ∈ primeStartIndices X,
    |fermatPowerRankSpan c β i - c * ((nthPrime i : ℝ) ^ β * Real.log (nthPrime i))| ≤
      A * ((nthPrime i : ℝ) ^ β * Real.log (nthPrime i)) / Real.log X ^ 3


private theorem eventually_powerLogSpan_local {β : ℝ} (hβ : β < 1) :
    ∀ᶠ x : ℝ in atTop, x ^ β * Real.log x / x ≤ 1 / Real.log x := by
  have h := (isLittleO_iff.mp (isLittleO_log_rpow_rpow_atTop (2 : ℝ) (sub_pos.mpr hβ)))
    (show (0 : ℝ) < 1 by norm_num)
  filter_upwards [h, eventually_ge_atTop (2 : ℝ)] with x hlog hx
  have hx0 : 0 < x := by linarith
  have hl : 0 < Real.log x := Real.log_pos (by linarith)
  have hpower : Real.log x ^ (2 : ℕ) ≤ x ^ (1 - β) := by
    change ‖Real.log x ^ (2 : ℝ)‖ ≤ 1 * ‖x ^ (1 - β)‖ at hlog
    simpa only [Real.rpow_two, Real.norm_of_nonneg (sq_nonneg (Real.log x)),
      Real.norm_of_nonneg (by positivity : 0 ≤ x ^ (1 - β)), one_mul] using hlog
  apply (le_div_iff₀ hl).2
  calc
    _ = x ^ β * (Real.log x ^ 2) / x := by ring
    _ ≤ x ^ β * x ^ (1 - β) / x :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpower (by positivity)) hx0.le
    _ = _ := by
      rw [← Real.rpow_add hx0, show β + (1 - β) = 1 by ring, Real.rpow_one, div_self hx0.ne']

private theorem abs_step_power_model_le {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp2 : 2 < p) (hpq : p < q) {c A u L : ℝ} (hc : 0 ≤ c) (hA : 0 ≤ A)
    (hu : 0 ≤ u) (hL : 1 ≤ L) (hlocal : u / (p : ℝ) ≤ 1 / L)
    (hspan : |((q : ℝ) - p) - c * u| ≤ A * u / L) :
    |(fermatStepCount p q : ℝ) - (c * u) ^ 2 / (16 * p)| ≤
      1 + (((c + A) ^ 3 / 32) + A * (2 * c + A) / 16) * (u ^ 2 / p) / L := by
  let d : ℝ := (q : ℝ) - p
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have hd : 0 ≤ d := sub_nonneg.mpr (by exact_mod_cast hpq.le)
  have hL0 : 0 < L := by linarith
  have hcap : d ≤ (c + A) * u := by
    have h := (abs_le.mp hspan).2
    have hAu : A * u / L ≤ A * u := by
      simpa using div_le_div_of_nonneg_left (mul_nonneg hA hu) zero_lt_one hL
    change d - c * u ≤ A * u / L at h
    nlinarith only [h, hAu]
  have hcube : d ^ 3 / (32 * (p : ℝ) ^ 2) ≤ ((c + A) ^ 3 / 32) * (u ^ 2 / p) / L := calc
    _ ≤ ((c + A) * u) ^ 3 / (32 * (p : ℝ) ^ 2) :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ hd hcap 3) (by positivity)
    _ = ((c + A) ^ 3 / 32) * (u ^ 2 / p) * (u / p) := by ring
    _ ≤ ((c + A) ^ 3 / 32) * (u ^ 2 / p) * (1 / L) :=
      mul_le_mul_of_nonneg_left hlocal (by positivity)
    _ = _ := by ring
  have hdiff : |d - c * u| * (d + c * u) / (16 * p) ≤
      (A * (2 * c + A) / 16) * (u ^ 2 / p) / L := calc
    _ ≤ (A * u / L) * ((2 * c + A) * u) / (16 * p) :=
      div_le_div_of_nonneg_right
        (mul_le_mul hspan (by nlinarith only [hcap]) (by positivity) (by positivity)) (by positivity)
    _ = _ := by ring
  calc
    _ ≤ 1 + d ^ 3 / (32 * (p : ℝ) ^ 2) + |d - c * u| * (d + c * u) / (16 * p) :=
      abs_fermatStepCount_sub_quadratic_of_span hp hq hp2 hpq (c * u) (mul_nonneg hc hu)
    _ ≤ 1 + ((c + A) ^ 3 / 32) * (u ^ 2 / p) / L + (A * (2 * c + A) / 16) * (u ^ 2 / p) / L :=
      add_le_add (add_le_add le_rfl hcube) hdiff
    _ = _ := by ring

private theorem scaledSpan_square {p β : ℝ} (hp : 0 < p) :
    (p ^ β * Real.log p) ^ 2 / p = p ^ (2 * β - 1) * Real.log p ^ 2 := by
  rw [mul_pow, ← Real.rpow_two (p ^ β), ← Real.rpow_mul hp.le,
    Real.rpow_sub hp, Real.rpow_one, mul_comm β 2]
  ring

/-- The exact (1.8) coefficient and error for the actual mean, from the
separate prime-span estimates for typical, moderate, and extreme starts. -/
theorem eventually_normalizedFermatPowerRankMean_sub_le (c β : ℝ) (hc : 0 < c)
    (hβ : 1 / 2 ≤ β) (hβ' : β < 1)
    (hspan : ∃ A : ℝ, 0 < A ∧ ∀ᶠ X : ℝ in atTop, Nonempty (PowerRankSpanDecomposition X c β A)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
      |normalizedFermatPowerRankMean X c β - c ^ 2 * ((2 : ℝ) ^ (2 * β) - 1) / (32 * β)| ≤
        C / Real.log X := by
  obtain ⟨A, hA, hsource⟩ := hspan
  obtain ⟨C, hC, hmean⟩ := eventually_powerRank_quadraticModel_log_weight_coefficient c β hβ hβ'
  let α := 2 * β - 1
  let B := (c + A) ^ 3 / 32 + A * (2 * c + A) / 16
  let R := 4 * (2 : ℝ) ^ α
  let Dt := 1 + B * R
  let Dm := 1 + (A ^ 2 + c ^ 2) / 16 * R
  let Dx := 1 + A ^ 2 / 16 + c ^ 2 / 16 * R
  let D := Dt + A * Dm + A * Dx
  let a : ℝ := 77 / 260 - 1 / 100
  let g : ℝ := 2 * (17 / 30 + 1 / 100) - 1
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hα : 0 ≤ α := by dsimp [α]; linarith
  have hcβ : Tendsto (fun x : ℝ => c * x ^ β) atTop atTop :=
    (tendsto_rpow_atTop (by linarith : 0 < β)).const_mul_atTop hc
  obtain ⟨M, hM⟩ := eventually_atTop.mp ((eventually_powerLogSpan_local hβ').and
    (hcβ.eventually (eventually_ge_atTop (1 : ℝ))))
  have hlogs : ∀ᶠ X : ℝ in atTop, 1 ≤ Real.log X :=
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ))
  have hdecay : ∀ᶠ X : ℝ in atTop, X ^ (g - a) ≤ 1 / Real.log X := by
    have h := (isLittleO_iff.mp (isLittleO_log_rpow_atTop (show 0 < a - g by dsimp [a, g]; norm_num)))
      (show (0 : ℝ) < 1 by norm_num)
    filter_upwards [h, eventually_ge_atTop (2 : ℝ)] with x hlog hx
    have hx0 : 0 < x := by linarith
    have hl : 0 < Real.log x := Real.log_pos (by linarith)
    have hpower : Real.log x ≤ x ^ (a - g) := by
      simpa only [Real.norm_of_nonneg hl.le, Real.norm_of_nonneg (show 0 ≤ x ^ (a - g) by positivity),
        one_mul] using hlog
    rw [show g - a = -(a - g) by ring, Real.rpow_neg hx0.le, one_div]
    exact inv_anti₀ hl hpower
  refine ⟨C + D, by dsimp [D, Dt, Dm, Dx, R]; positivity, ?_⟩
  filter_upwards [hsource, hmean, eventually_primeStartIndices_card_lower, hdecay,
    eventually_ge_atTop (max (3 : ℝ) M), hlogs] with X hsourceX hmeanX hcX hdecayX hX hlogX
  obtain ⟨S⟩ := hsourceX
  have hX3 : 3 ≤ X := (le_max_left _ _).trans hX
  have hXM : M ≤ X := (le_max_right _ _).trans hX
  have hx : 0 < X := by linarith
  let L := Real.log X
  have hL : 0 < L := by change 0 < Real.log X; linarith
  let N : ℝ := (primeStartIndices X).card
  have hN : 0 < N := (div_pos hx (by positivity)).trans_le hcX
  let E := X ^ α * L ^ 2
  have hE : 0 < E := by dsimp [E]; positivity
  have hLpow : L ≤ L ^ (3 : ℕ) := by
    nlinarith only [mul_nonneg (sq_nonneg L) (sub_nonneg.mpr hlogX),
      mul_nonneg hL.le (sub_nonneg.mpr hlogX)]
  have hEL : L ≤ E := calc
    _ ≤ L ^ (2 : ℕ) := by nlinarith only [mul_nonneg hL.le (sub_nonneg.mpr hlogX)]
    _ ≤ E := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right
        (Real.one_le_rpow (by linarith : 1 ≤ X) hα) (sq_nonneg L)
  have hE1 : 1 ≤ E := hlogX.trans hEL
  have hg : 0 ≤ g := by dsimp [g]; norm_num
  have hXg : 1 ≤ X ^ g := Real.one_le_rpow (by linarith) hg
  let T (i : ℕ) : ℝ := fermatStepCount (nthPrime i) (nthPrime (i + fermatPowerRank c β (nthPrime i)))
  let Q (i : ℕ) : ℝ := c ^ 2 / 16 * (nthPrime i : ℝ) ^ α * Real.log (nthPrime i) ^ 2
  let d (i : ℕ) := fermatPowerRankSpan c β i
  let u (i : ℕ) := (nthPrime i : ℝ) ^ β * Real.log (nthPrime i)
  have common (i : ℕ) (hi : i ∈ primeStartIndices X) :
      0 < (nthPrime i : ℝ) ∧ 2 < nthPrime i ∧
      nthPrime i < nthPrime (i + fermatPowerRank c β (nthPrime i)) ∧
      0 ≤ u i ∧ u i / (nthPrime i : ℝ) ≤ 1 / L ∧
      u i ^ 2 / (nthPrime i : ℝ) ≤ R * E := by
    obtain ⟨hstart, hend⟩ := (mem_primeStartIndices_iff hx.le i).1 hi
    let p := nthPrime i
    have hpR : 0 < (p : ℝ) := hx.trans hstart
    have hlp : L ≤ Real.log (p : ℝ) := Real.log_le_log hx hstart.le
    have hlp0 : 0 < Real.log (p : ℝ) := hL.trans_le hlp
    have hlp2 : Real.log (p : ℝ) ≤ 2 * L := by
      have h := Real.log_le_log hpR hend
      rw [Real.log_mul (by norm_num) hx.ne'] at h
      have h2 := Real.log_le_log (by norm_num : (0 : ℝ) < 2) (show 2 ≤ X by linarith)
      change Real.log 2 ≤ L at h2
      change Real.log (p : ℝ) ≤ Real.log 2 + L at h
      linarith
    obtain ⟨hlocal, hposrank⟩ := hM (p : ℝ) (hXM.trans hstart.le)
    have hk : 1 ≤ fermatPowerRank c β p := Nat.le_floor (by simpa using hposrank)
    refine ⟨hpR, by exact_mod_cast (show 2 < (p : ℝ) by linarith [hstart]),
      Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega : i < i + fermatPowerRank c β p),
      by dsimp [u]; positivity, hlocal.trans (div_le_div_of_nonneg_left (by norm_num) hL hlp), ?_⟩
    change ((p : ℝ) ^ β * Real.log p) ^ 2 / (p : ℝ) ≤ R * E
    rw [scaledSpan_square hpR]
    have hpPow : (p : ℝ) ^ α ≤ (2 : ℝ) ^ α * X ^ α :=
      (Real.rpow_le_rpow hpR.le hend hα).trans_eq (Real.mul_rpow (by norm_num) hx.le)
    exact (mul_le_mul hpPow (pow_le_pow_left₀ hlp0.le hlp2 2) (by positivity) (by positivity)).trans_eq
      (by dsimp [R, E]; ring)
  have hQmodel (i : ℕ) (hi : i ∈ primeStartIndices X) :
      (c * u i) ^ 2 / (16 * (nthPrime i : ℝ)) = Q i := by
    have ht := scaledSpan_square (β := β) (common i hi).1
    change (u i) ^ 2 / (nthPrime i : ℝ) = (nthPrime i : ℝ) ^ α * Real.log (nthPrime i) ^ 2 at ht
    dsimp only [Q]
    rw [mul_assoc (c ^ 2 / 16), ← ht]
    ring
  have hQbound (i : ℕ) (hi : i ∈ primeStartIndices X) : Q i ≤ (c ^ 2 / 16 * R) * E := by
    rw [← hQmodel i hi]
    calc
      _ = c ^ 2 / 16 * (u i ^ 2 / (nthPrime i : ℝ)) := by ring
      _ ≤ c ^ 2 / 16 * (R * E) := mul_le_mul_of_nonneg_left (common i hi).2.2.2.2.2 (by positivity)
      _ = _ := by ring
  have Tupper (i : ℕ) (hi : i ∈ primeStartIndices X) : T i ≤ 1 + d i ^ 2 / (16 * (nthPrime i : ℝ)) :=
    (fermatStepCount_quadratic_bounds (p := nthPrime i) (Nat.prime_nth_prime _) (Nat.prime_nth_prime _)
      (common i hi).2.1 (common i hi).2.2.1).2
  have dpos (i : ℕ) (hi : i ∈ primeStartIndices X) : 0 ≤ d i :=
    sub_nonneg.mpr (by exact_mod_cast (common i hi).2.2.1.le)
  have TQ (i : ℕ) : |T i - Q i| ≤ T i + Q i := by
    exact (abs_sub (T i) (Q i)).trans_eq (by rw [abs_of_nonneg (by dsimp [T]; positivity),
      abs_of_nonneg (by dsimp [Q]; positivity)])
  let typical := primeStartIndices X \ (S.extreme ∪ S.moderate)
  have htyp (i : ℕ) (hi : i ∈ typical) : |T i - Q i| ≤ Dt * E / L := by
    have hiS := (mem_sdiff.mp hi).1
    obtain ⟨_, hp2, hpq, hu, hsmall, hscale⟩ := common i hiS
    have hsSpan := (S.typical_span i hi).trans
      (div_le_div_of_nonneg_left (mul_nonneg hA.le hu) hL hLpow)
    have he := abs_step_power_model_le (p := nthPrime i) (Nat.prime_nth_prime _) (Nat.prime_nth_prime _)
      hp2 hpq hc.le hA.le hu hlogX hsmall hsSpan
    change |T i - (c * u i) ^ 2 / (16 * (nthPrime i : ℝ))| ≤
      1 + B * (u i ^ 2 / (nthPrime i : ℝ)) / L at he
    rw [hQmodel i hiS] at he
    calc
      _ ≤ 1 + B * (u i ^ 2 / (nthPrime i : ℝ)) / L := he
      _ ≤ E / L + B * (R * E) / L := add_le_add
        ((le_div_iff₀ hL).2 (by simpa using hEL))
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hscale hB) hL.le)
      _ = _ := by dsimp [Dt]; ring
  have hmod (i : ℕ) (hi : i ∈ S.moderate) : |T i - Q i| ≤ Dm * E := by
    have hiS := S.moderate_subset hi
    have hT : T i ≤ 1 + A ^ 2 / 16 * (R * E) := calc
      _ ≤ _ := Tupper i hiS
      _ ≤ 1 + (A * u i) ^ 2 / (16 * (nthPrime i : ℝ)) := add_le_add_right
        (div_le_div_of_nonneg_right (pow_le_pow_left₀ (dpos i hiS) (S.moderate_span i hi) 2)
          (by positivity)) 1
      _ = 1 + A ^ 2 / 16 * (u i ^ 2 / (nthPrime i : ℝ)) := by ring
      _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_left (common i hiS).2.2.2.2.2 (by positivity)) 1
    have h := add_le_add hT (hQbound i hiS)
    exact (TQ i).trans (by dsimp [Dm]; nlinarith only [h, hE1])
  have hext (i : ℕ) (hi : i ∈ S.extreme) : |T i - Q i| ≤ (Dx * E) * X ^ g := by
    have hiS := S.extreme_subset hi
    have hpR := (common i hiS).1
    have hstart := ((mem_primeStartIndices_iff hx.le i).1 hiS).1
    have hT : T i ≤ 1 + A ^ 2 / 16 * X ^ g := calc
      _ ≤ _ := Tupper i hiS
      _ ≤ 1 + (A * X ^ (17 / 30 + 1 / 100 : ℝ)) ^ 2 / (16 * X) := by
        apply add_le_add_right
        exact (div_le_div_of_nonneg_right
          (pow_le_pow_left₀ (dpos i hiS) (S.extreme_span i hi) 2) (by positivity)).trans
          (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
            (mul_le_mul_of_nonneg_left hstart.le (by norm_num)))
      _ = _ := by
        rw [mul_pow, ← Real.rpow_two (X ^ (17 / 30 + 1 / 100 : ℝ)), ← Real.rpow_mul hx.le]
        have hp : X ^ ((17 / 30 + 1 / 100) * 2 : ℝ) / X = X ^ g := by
          dsimp [g]
          rw [Real.rpow_sub hx, Real.rpow_one]
          rw [mul_comm (17 / 30 + 1 / 100 : ℝ) 2]
        rw [← hp]
        ring
    have hEX : 1 ≤ E * X ^ g :=
      (by simpa using mul_le_mul hE1 hXg (show (0 : ℝ) ≤ 1 by norm_num) hE.le : 1 ≤ E * X ^ g)
    have hXg' : X ^ g ≤ E * X ^ g := by
      simpa using mul_le_mul_of_nonneg_right hE1 (show 0 ≤ X ^ g by positivity)
    have hE' : E ≤ E * X ^ g := by simpa using mul_le_mul_of_nonneg_left hXg hE.le
    have hsum := add_le_add hT (hQbound i hiS)
    have hadd := add_le_add (add_le_add hEX (mul_le_mul_of_nonneg_left hXg' (show 0 ≤ A ^ 2 / 16 by positivity)))
      (mul_le_mul_of_nonneg_left hE' (show 0 ≤ c ^ 2 / 16 * R by positivity))
    exact (TQ i).trans (hsum.trans (hadd.trans_eq (by dsimp [Dx]; ring)))
  have htSum : ∑ i ∈ typical, |T i - Q i| ≤ Dt * (E * N) / L := calc
    _ ≤ ∑ _i ∈ typical, Dt * E / L := sum_le_sum htyp
    _ = (typical.card : ℝ) * (Dt * E / L) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ N * (Dt * E / L) := mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (card_le_card sdiff_subset)) (by dsimp [Dt]; positivity)
    _ = _ := by ring
  have hmSum : ∑ i ∈ S.moderate, |T i - Q i| ≤ (A * Dm) * (E * N) / L := calc
    _ ≤ ∑ _i ∈ S.moderate, Dm * E := sum_le_sum hmod
    _ = (S.moderate.card : ℝ) * (Dm * E) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (A / L ^ 4 * N) * (Dm * E) := mul_le_mul_of_nonneg_right S.moderate_count (by dsimp [Dm]; positivity)
    _ ≤ (A / L * N) * (Dm * E) := by
      have hl4 : L ≤ L ^ (4 : ℕ) := by nlinarith only [mul_nonneg (by positivity : 0 ≤ L ^ 3) (sub_nonneg.mpr hlogX), hLpow]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left hA.le hL hl4) hN.le) (by dsimp [Dm]; positivity)
    _ = _ := by ring
  have hxSum : ∑ i ∈ S.extreme, |T i - Q i| ≤ (A * Dx) * (E * N) / L := calc
    _ ≤ ∑ _i ∈ S.extreme, (Dx * E) * X ^ g := sum_le_sum hext
    _ = (S.extreme.card : ℝ) * ((Dx * E) * X ^ g) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (A * X ^ (-a) * N) * ((Dx * E) * X ^ g) := by
      apply mul_le_mul_of_nonneg_right _ (by dsimp [Dx]; positivity)
      rw [show -a = (-77 / 260 + 1 / 100 : ℝ) by dsimp [a]; ring]
      exact S.extreme_count
    _ = ((A * Dx) * (E * N)) * X ^ (g - a) := by
      rw [show g - a = (-a) + g by ring, Real.rpow_add hx]; ring
    _ ≤ _ := by
      rw [div_eq_mul_inv]
      apply mul_le_mul_of_nonneg_left _ (by dsimp [Dx]; positivity)
      simpa [one_div] using hdecayX
  have hpart : ∑ i ∈ primeStartIndices X, |T i - Q i| =
      (∑ i ∈ typical, |T i - Q i|) + (∑ i ∈ S.extreme, |T i - Q i|) +
        (∑ i ∈ S.moderate, |T i - Q i|) := by
    have hsub := union_subset S.extreme_subset S.moderate_subset
    rw [← sum_sdiff hsub, sum_union S.disjoint]
    change _ = _
    ring
  have hsum : ∑ i ∈ primeStartIndices X, |T i - Q i| ≤ D * (E * N) / L := by
    rw [hpart]
    exact (add_le_add (add_le_add htSum hxSum) hmSum).trans_eq (by dsimp [D]; ring)
  have hmeanErr : |(∑ i ∈ primeStartIndices X, T i) / (E * N) -
      (∑ i ∈ primeStartIndices X, Q i) / (E * N)| ≤ D / L := by
    rw [← sub_div, ← sum_sub_distrib, abs_div, abs_of_pos (mul_pos hE hN)]
    apply (div_le_iff₀ (mul_pos hE hN)).2
    exact (abs_sum_le_sum_abs _ _).trans (hsum.trans_eq (by ring))
  have hQsum : (∑ i ∈ primeStartIndices X, Q i) =
      c ^ 2 / 16 * ∑ i ∈ primeStartIndices X, (nthPrime i : ℝ) ^ α * Real.log (nthPrime i) ^ 2 := by
    rw [Finset.mul_sum]
    exact sum_congr rfl (fun i _ => by dsimp [Q]; ring)
  change |(∑ i ∈ primeStartIndices X, T i) / (E * N) -
    c ^ 2 * ((2 : ℝ) ^ (2 * β) - 1) / (32 * β)| ≤ _
  calc
    _ ≤ |(∑ i ∈ primeStartIndices X, T i) / (E * N) -
        (∑ i ∈ primeStartIndices X, Q i) / (E * N)| +
      |(∑ i ∈ primeStartIndices X, Q i) / (E * N) - c ^ 2 * ((2 : ℝ) ^ (2 * β) - 1) / (32 * β)| :=
      abs_sub_le _ _ _
    _ ≤ D / L + C / L := add_le_add hmeanErr (by rw [hQsum]; exact hmeanX)
    _ = _ := by dsimp [L]; ring

/-- Uniform control supplies the same mean estimate with empty exceptional sets. -/
theorem eventually_normalizedFermatPowerRankMean_sub_le_of_uniform (c β : ℝ) (hc : 0 < c)
    (hβ : 1 / 2 ≤ β) (hβ' : β < 1) (hspan : UniformPowerRankSpanEstimate c β) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
      |normalizedFermatPowerRankMean X c β - c ^ 2 * ((2 : ℝ) ^ (2 * β) - 1) / (32 * β)| ≤
        C / Real.log X := by
  obtain ⟨A, hA, h⟩ := hspan
  apply eventually_normalizedFermatPowerRankMean_sub_le c β hc hβ hβ'
  refine ⟨A, hA, ?_⟩
  filter_upwards [h, eventually_ge_atTop (2 : ℝ)] with X hX hx
  refine ⟨⟨∅, ∅, empty_subset _, empty_subset _, disjoint_empty_left _, ?_, ?_, ?_, ?_, ?_⟩⟩
  · simp only [card_empty, Nat.cast_zero]
    positivity
  · simp only [card_empty, Nat.cast_zero]
    positivity
  · simp
  · simp
  · simpa using hX

end FermatRank
