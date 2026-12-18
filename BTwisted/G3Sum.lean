import BTwisted.G3Count2

/-!
# Section 5: summing the quadratic case over fields and contents
-/

open Polynomial NumberField

namespace BTwisted

variable {K : IntermediateField ℚ ℂ}

lemma qsk_rbox {n : ℕ} {b : ℤ} {σ : K ≃ₐ[ℚ] K} {T : ℝ} :
    QSK n b σ T ⊆ rbox (2 * n + 1) T := by
  rintro f₀ ⟨-, hT, h, c', q₀, H⟩
  refine ⟨fun i hi => coeff_eq_zero_of_natDegree_lt ?_, hT⟩
  have h1 : f₀.natDegree = ((toQ f₀).map (algebraMap ℚ K)).natDegree := by
    rw [natDegree_map_eq_of_injective (algebraMap ℚ K).injective,
      natDegree_map_eq_of_injective (RingHom.injective_int _)]
  have h2 : (C (algebraMap ℚ K q₀) * (h * h.map (σ : K →+* K))).natDegree ≤ 2 * n := by
    refine (natDegree_C_mul_le _ _).trans ((natDegree_mul_le).trans ?_)
    rw [natDegree_map_eq_of_injective σ.injective, H.1]; omega
  rw [h1, H.2.2.2]; omega

lemma qsk_finite {n : ℕ} {b : ℤ} {σ : K ≃ₐ[ℚ] K} {T : ℝ} : (QSK n b σ T).Finite :=
  (rbox_finite _ _).subset qsk_rbox

/-- The data produce a radicand of size `≪ T²`. -/
lemma qsk_radicand (hK : Module.finrank ℚ K = 2) (σ : K ≃ₐ[ℚ] K)
    (hfix : ∀ x : K, σ x = x → ∃ q : ℚ, x = algebraMap ℚ K q) (hσσ : ∀ x : K, σ (σ x) = x)
    {n : ℕ} {b : ℤ} {T : ℝ} {f₀ : ℤ[X]} (hf : f₀ ∈ QSK n b σ T) :
    ∃ t : ℤ, IsRadicand K t ∧ (t.natAbs : ℝ) ≤ 4 * gelC n ^ 2 * T ^ 2 := by
  obtain ⟨hp, hT, h, c', q₀, hdeg, hc', hnc, hfq⟩ := hf
  have hq₀ : q₀ ≠ 0 := by
    rintro rfl; apply hp.ne_zero
    have : (toQ f₀).map (algebraMap ℚ K) = 0 := by rw [hfq]; simp
    have h2 : toQ f₀ = 0 := by
      rwa [Polynomial.map_eq_zero_iff (algebraMap ℚ K).injective] at this
    exact (Polynomial.map_eq_zero_iff (RingHom.injective_int _)).1 h2
  have hq : 0 < |(q₀ : ℝ)| := abs_pos.2 (by exact_mod_cast hq₀)
  push_neg at hnc
  obtain ⟨i, j, hij⟩ := hnc
  have hδij : h.coeff i * σ (h.coeff j) - h.coeff j * σ (h.coeff i) ≠ 0 := by
    intro h0; apply hij; rw [sub_eq_zero] at h0; rw [h0, mul_comm]
  have hint' : IsIntegral ℤ (algebraMap ℚ K q₀ *
      (h.coeff i * σ (h.coeff j) - h.coeff j * σ (h.coeff i))) := by
    have := (prague_coeff hK σ hfq i j).sub (prague_coeff hK σ hfq j i)
    convert this using 1; ring
  obtain ⟨t', ht', htn'⟩ := radicand_of_covol σ hσσ hfix _ _ hδij q₀ hq₀ hint'
  refine ⟨t', ht', ?_⟩
  have g1 := gelfond_pair σ hdeg hfq hT i j
  have g2 := gelfond_pair σ hdeg hfq hT j i
  have hnorm : ‖(((h.coeff i * σ (h.coeff j) - h.coeff j * σ (h.coeff i) : K)) : ℂ)‖ ≤
      ‖((h.coeff i : K) : ℂ)‖ * ‖((σ (h.coeff j) : K) : ℂ)‖ +
        ‖((h.coeff j : K) : ℂ)‖ * ‖((σ (h.coeff i) : K) : ℂ)‖ := by
    push_cast
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul]
  set D := ‖(((h.coeff i * σ (h.coeff j) - h.coeff j * σ (h.coeff i) : K)) : ℂ)‖
  have hD : |(q₀ : ℝ)| * D ≤ 2 * gelC n * T := by
    have := mul_le_mul_of_nonneg_left hnorm hq.le
    unfold gelC; nlinarith
  rw [htn']
  have : (q₀ : ℝ) ^ 2 * D ^ 2 = (|(q₀ : ℝ)| * D) ^ 2 := by rw [mul_pow, sq_abs]
  rw [this]
  have h0 : 0 ≤ |(q₀ : ℝ)| * D := by positivity
  nlinarith

lemma sum_inv_sqrt_le (N : ℕ) :
    ∑ r ∈ Finset.Icc 1 N, 1 / Real.sqrt r ≤ 2 * Real.sqrt N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    set a := Real.sqrt N
    set c := Real.sqrt ((N + 1 : ℕ) : ℝ)
    have ha : 0 ≤ a := Real.sqrt_nonneg _
    have hc : 0 < c := Real.sqrt_pos.2 (by positivity)
    have hac : c ^ 2 = a ^ 2 + 1 := by
      simp only [a, c, Real.sq_sqrt (Nat.cast_nonneg _)]; push_cast; ring
    have : 1 / c ≤ 2 * c - a * 2 := by
      rw [div_le_iff₀ hc]
      nlinarith [sq_nonneg (a - c)]
    linarith

lemma ncard_biUnion_le {ι α : Type*} (s : Finset ι) (U : ι → Set α) :
    (⋃ i ∈ s, U i).ncard ≤ ∑ i ∈ s, (U i).ncard := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (Set.ncard_union_le _ _).trans (by omega)

lemma sqrt_mul_log_le {r : ℝ} (hr : 1 ≤ r) : Real.sqrt r * (1 + Real.log r) ≤ 2 * r := by
  have hs : 1 ≤ Real.sqrt r := by rw [Real.one_le_sqrt]; exact hr
  have hlog : Real.log r ≤ 2 * (Real.sqrt r - 1) := by
    have := Real.log_le_sub_one_of_pos (by linarith : 0 < Real.sqrt r)
    have e : Real.log r = 2 * Real.log (Real.sqrt r) := by
      have hr' : r = Real.sqrt r ^ 2 := (Real.sq_sqrt (by linarith)).symm
      conv_lhs => rw [hr']
      rw [Real.log_pow]; push_cast; ring
    linarith
  have hsq : Real.sqrt r ^ 2 = r := Real.sq_sqrt (by linarith)
  nlinarith

/-- Primitive polynomials of quadratic type. -/
def PrimSet (n : ℕ) (b : ℤ) (T : ℝ) : Set ℤ[X] :=
  {f₀ | ∃ K : IntermediateField ℚ ℂ, Module.finrank ℚ K = 2 ∧
    ∃ σ : K ≃ₐ[ℚ] K, σ ≠ 1 ∧ f₀ ∈ QSK n b σ T}

/-- Those whose field has minimal radicand `t`. -/
def URad (n : ℕ) (b : ℤ) (T : ℝ) (t : ℤ) : Set ℤ[X] :=
  {f₀ | ∃ K : IntermediateField ℚ ℂ, Module.finrank ℚ K = 2 ∧ IsRadicand K t ∧
    t.natAbs = rK K ∧ ∃ σ : K ≃ₐ[ℚ] K, σ ≠ 1 ∧ f₀ ∈ QSK n b σ T}

lemma uRad_rbox {n : ℕ} {b : ℤ} {T : ℝ} {t : ℤ} : URad n b T t ⊆ rbox (2 * n + 1) T := by
  rintro f ⟨K, -, -, -, σ, -, hf⟩; exact qsk_rbox hf

/-- The per-radicand bound. -/
lemma card_URad_le {n m : ℕ} (hnm : n = 2 * m + 1) (hm : 2 ≤ m) {b : ℤ} (hb : b ≠ 0)
    {T : ℝ} (hT : 0 ≤ T) {Ccl : ℝ}
    (hCcl : ∀ (K : IntermediateField ℚ ℂ) (hK : Module.finrank ℚ K = 2) (s : ℤ) (y : K),
      y ^ 2 = (s : K) → y ∉ Set.range (algebraMap ℚ K) →
      haveI : FiniteDimensional ℚ K := Module.finite_of_finrank_eq_succ hK
      haveI : NumberField K := ⟨⟩
      (NumberField.classNumber K : ℝ) ≤ Ccl * Real.sqrt |(s : ℝ)| * (1 + Real.log |(s : ℝ)|))
    (t : ℤ) :
    ((URad n b T t).ncard : ℝ) ≤ 2 * |Ccl| * (2 ^ ((b ^ n).natAbs ^ 2) * 24 * 4 * 2) *
      (24 * Real.sqrt (|(b : ℝ)| ^ n) * gelC n * T) ^ (m + 1) / Real.sqrt |(t : ℝ)| := by
  set W : ℝ := 2 ^ ((b ^ n).natAbs ^ 2) * 24 * 4 * 2
  set α : ℝ := 24 * Real.sqrt (|(b : ℝ)| ^ n) * gelC n
  have hα : 0 ≤ α := by have := gelC_pos n; positivity
  have hW : 0 ≤ W := by positivity
  by_cases hne : (URad n b T t).Nonempty
  swap
  · rw [Set.not_nonempty_iff_eq_empty.1 hne, Set.ncard_empty, Nat.cast_zero]; positivity
  obtain ⟨f₁, K₁, hK₁, ht₁, hr₁, σ₁, hσ₁, -⟩ := hne
  have ht0 : t ≠ 0 := ht₁.ne_zero
  haveI : FiniteDimensional ℚ K₁ := Module.finite_of_finrank_eq_succ hK₁
  haveI : NumberField K₁ := ⟨⟩
  obtain ⟨σ₀, -, hfix, hσσ, huniq⟩ := exists_conj hK₁
  obtain rfl : σ₁ = σ₀ := (huniq σ₁).resolve_left hσ₁
  have hsub : URad n b T t ⊆ QSK n b σ₁ T := by
    rintro f ⟨K, hK, ht, -, σ, hσ, hf⟩
    obtain rfl := eq_of_radicand hK hK₁ ht ht₁
    obtain rfl : σ = σ₁ := (huniq σ).resolve_left hσ
    exact hf
  have h1 : ((URad n b T t).ncard : ℝ) ≤ (QSK n b σ₁ T).ncard := by
    exact_mod_cast Set.ncard_le_ncard hsub qsk_finite
  have h2 := perK_count hK₁ σ₁ hfix hσσ huniq hnm hb hT
  obtain ⟨y, hy, hyq⟩ := ht₁
  have h3 := hCcl K₁ hK₁ t y hy hyq
  set r : ℝ := |(t : ℝ)|
  have hr : (rK K₁ : ℝ) = r := by rw [← hr₁, Nat.cast_natAbs, Int.cast_abs]
  have hr1 : 1 ≤ r := by
    simp only [r]; rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs ht0
  set ρ := Real.sqrt r
  have hρ1 : 1 ≤ ρ := by rw [Real.one_le_sqrt]; exact hr1
  have hρ0 : 0 < ρ := by linarith
  have hρr : ρ ^ 2 = r := Real.sq_sqrt (by linarith)
  have hlog : 0 ≤ Real.log r := Real.log_nonneg hr1
  have hcl : (classNumber K₁ : ℝ) ≤ |Ccl| * (2 * r) := by
    refine h3.trans ?_
    rw [mul_assoc]
    refine (mul_le_mul_of_nonneg_right (le_abs_self Ccl) (by positivity)).trans ?_
    exact mul_le_mul_of_nonneg_left (sqrt_mul_log_le hr1) (abs_nonneg _)
  rw [hr] at h2
  have hP : 0 ≤ (24 * Real.sqrt (|(b : ℝ)| ^ n) * gelC n * T / ρ) ^ (m + 1) := by
    have := gelC_pos n; positivity
  calc ((URad n b T t).ncard : ℝ) ≤ (QSK n b σ₁ T).ncard := h1
    _ ≤ _ := h2
    _ ≤ |Ccl| * (2 * r) * W * (α * T / ρ) ^ (m + 1) := by
        gcongr
    _ = 2 * |Ccl| * W * (α * T) ^ (m + 1) * (ρ ^ 2 / ρ ^ (m + 1)) := by
        rw [div_pow, hρr]; ring
    _ ≤ 2 * |Ccl| * W * (α * T) ^ (m + 1) * (1 / ρ) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [div_le_div_iff₀ (by positivity) hρ0, one_mul, ← pow_succ]
        exact pow_le_pow_right₀ hρ1 (by omega)
    _ = _ := by ring

/-- **Count of primitive polynomials of quadratic type**: `≪ T^{m+2}`. -/
theorem prim_count {n m : ℕ} (hnm : n = 2 * m + 1) (hm : 2 ≤ m) {b : ℤ} (hb : b ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ, 0 ≤ T → ((PrimSet n b T).ncard : ℝ) ≤ C * T ^ (m + 2) := by
  classical
  obtain ⟨Ccl, hCcl⟩ := classNumber_quadratic_le
  set W : ℝ := 2 ^ ((b ^ n).natAbs ^ 2) * 24 * 4 * 2
  set α : ℝ := 24 * Real.sqrt (|(b : ℝ)| ^ n) * gelC n
  have hα : 0 ≤ α := by have := gelC_pos n; positivity
  set C₅ : ℝ := 2 * |Ccl| * W * α ^ (m + 1)
  have hC₅ : 0 ≤ C₅ := by positivity
  have hG := gelC_pos n
  refine ⟨8 * gelC n * C₅, by positivity, fun T hT => ?_⟩
  set N : ℕ := ⌊4 * gelC n ^ 2 * T ^ 2⌋₊
  have hsub : PrimSet n b T ⊆ ⋃ r ∈ Finset.Icc 1 N, (URad n b T r ∪ URad n b T (-(r : ℤ))) := by
    rintro f₀ ⟨K, hK, σ, hσ, hf⟩
    obtain ⟨σ₀, -, hfix, hσσ, huniq⟩ := exists_conj hK
    obtain rfl : σ = σ₀ := (huniq σ).resolve_left hσ
    obtain ⟨t₀, ht₀, hbd⟩ := qsk_radicand hK σ hfix hσσ hf
    obtain ⟨t, ht, htr⟩ := exists_radicand_rK ht₀
    have hle : (t.natAbs : ℝ) ≤ 4 * gelC n ^ 2 * T ^ 2 := by
      rw [htr]; exact le_trans (by exact_mod_cast rK_le ht₀) hbd
    have hN : t.natAbs ≤ N := Nat.le_floor hle
    have h1 : 1 ≤ t.natAbs := Int.natAbs_pos.2 ht.ne_zero
    simp only [Set.mem_iUnion, Finset.mem_Icc]
    refine ⟨t.natAbs, ⟨h1, hN⟩, ?_⟩
    rcases Int.natAbs_eq t with e | e
    · left; rw [← e]; exact ⟨K, hK, ht, htr, σ, hσ, hf⟩
    · right; rw [← e]; exact ⟨K, hK, ht, htr, σ, hσ, hf⟩
  have hfin : (⋃ r ∈ Finset.Icc 1 N, (URad n b T r ∪ URad n b T (-(r : ℤ)))).Finite :=
    (rbox_finite (2 * n + 1) T).subset (by
      simp only [Set.iUnion_subset_iff]
      intro r _
      exact Set.union_subset uRad_rbox uRad_rbox)
  have hper : ∀ r ∈ Finset.Icc 1 N,
      (((URad n b T r ∪ URad n b T (-(r : ℤ))).ncard : ℕ) : ℝ) ≤
        2 * (C₅ * T ^ (m + 1)) * (1 / Real.sqrt r) := by
    intro r _
    have e1 := card_URad_le hnm hm hb hT hCcl r
    have e2 := card_URad_le hnm hm hb hT hCcl (-(r : ℤ))
    have habs1 : |((r : ℤ) : ℝ)| = r := by push_cast; exact abs_of_nonneg (Nat.cast_nonneg _)
    have habs2 : |((-(r : ℤ) : ℤ) : ℝ)| = r := by
      push_cast; rw [abs_neg]; exact abs_of_nonneg (Nat.cast_nonneg _)
    rw [habs1] at e1; rw [habs2] at e2
    have hu : (((URad n b T r ∪ URad n b T (-(r : ℤ))).ncard : ℕ) : ℝ) ≤
        (URad n b T r).ncard + (URad n b T (-(r : ℤ))).ncard := by
      exact_mod_cast Set.ncard_union_le _ _
    have : C₅ * T ^ (m + 1) * (1 / Real.sqrt r) =
        2 * |Ccl| * W * (α * T) ^ (m + 1) / Real.sqrt r := by
      simp only [C₅]; rw [mul_pow]; ring
    linarith
  have hsqrtN : Real.sqrt N ≤ 2 * gelC n * T := by
    have : (N : ℝ) ≤ (2 * gelC n * T) ^ 2 := by
      have := Nat.floor_le (show 0 ≤ 4 * gelC n ^ 2 * T ^ 2 by positivity)
      nlinarith
    calc Real.sqrt N ≤ Real.sqrt ((2 * gelC n * T) ^ 2) := Real.sqrt_le_sqrt this
      _ = _ := Real.sqrt_sq (by positivity)
  calc ((PrimSet n b T).ncard : ℝ)
      ≤ ((⋃ r ∈ Finset.Icc 1 N, (URad n b T r ∪ URad n b T (-(r : ℤ)))).ncard : ℝ) := by
        exact_mod_cast Set.ncard_le_ncard hsub hfin
    _ ≤ ∑ r ∈ Finset.Icc 1 N, (((URad n b T r ∪ URad n b T (-(r : ℤ))).ncard : ℕ) : ℝ) := by
        exact_mod_cast ncard_biUnion_le _ _
    _ ≤ ∑ r ∈ Finset.Icc 1 N, 2 * (C₅ * T ^ (m + 1)) * (1 / Real.sqrt r) :=
        Finset.sum_le_sum hper
    _ = 2 * (C₅ * T ^ (m + 1)) * ∑ r ∈ Finset.Icc 1 N, 1 / Real.sqrt r := by
        rw [Finset.mul_sum]
    _ ≤ 2 * (C₅ * T ^ (m + 1)) * (2 * (2 * gelC n * T)) := by
        gcongr
        exact (sum_inv_sqrt_le N).trans (by linarith)
    _ = _ := by ring

end BTwisted
