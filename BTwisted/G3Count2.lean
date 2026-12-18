import BTwisted.G3Count
import BTwisted.G3Aux

/-!
# Section 5: the per-field count in the quadratic case
-/

open Polynomial NumberField

namespace BTwisted

variable {K : IntermediateField ℚ ℂ}

lemma latPt_det (σ : K ≃ₐ[ℚ] K) (e₁ e₂ : K) (v w : Fin 2 → ℤ) :
    latPt e₁ e₂ v * σ (latPt e₁ e₂ w) - latPt e₁ e₂ w * σ (latPt e₁ e₂ v) =
      ((v 0 * w 1 - v 1 * w 0 : ℤ) : K) * (e₁ * σ e₂ - e₂ * σ e₁) := by
  simp only [latPt, map_add, map_mul, map_intCast]; push_cast; ring

/-- The constant of Gelfond's lemma. -/
noncomputable def gelC (n : ℕ) : ℝ := 2 ^ (2 * n) * ((2 * n : ℕ) + 1)

lemma gelC_pos (n : ℕ) : 0 < gelC n := by unfold gelC; positivity

variable [NumberField K]

/-- The facts used for counting, for normalized data. -/
theorem frame_facts (hK : Module.finrank ℚ K = 2) (σ : K ≃ₐ[ℚ] K)
    (hfix : ∀ x : K, σ x = x → ∃ q : ℚ, x = algebraMap ℚ K q) (hσσ : ∀ x : K, σ (σ x) = x)
    {n : ℕ} {b : ℤ} (hb : b ≠ 0) {T : ℝ} {f₀ : ℤ[X]} (hf0 : f₀ ≠ 0)
    (hT : ∀ i, |(f₀.coeff i : ℝ)| ≤ T) {X : ClassGroup (𝓞 K)} {h : K[X]} {c' : K} {q₀ : ℚ}
    (H : QRel n b σ f₀ h c' q₀)
    (hspan : Submodule.span (𝓞 K) (coeffSet n h) = Lat (classRep X : Ideal (𝓞 K))) :
    let e := gens hK σ hfix X
    let δ : ℝ := ‖((e.1 * σ e.2 - e.2 * σ e.1 : K) : ℂ)‖
    let ρ : ℝ := Real.sqrt (rK K)
    let R₁ := Real.sqrt (‖((c' : K) : ℂ)‖ * (gelC n * T * δ / ρ))
    let R₂ := Real.sqrt (‖((σ c' : K) : ℂ)‖ * (gelC n * T * δ / ρ))
    (∀ i, ∃ z ∈ regionSet σ e.1 e.2 R₁ R₂, h.coeff i = latPt e.1 e.2 z) ∧
      c' * σ c' = (b : K) ^ n ∧
      (∃ v ∈ regionSet σ e.1 e.2 R₁ R₂, ∃ w ∈ regionSet σ e.1 e.2 R₁ R₂,
        v 0 * w 1 - v 1 * w 0 ≠ 0) ∧
      (rK K : ℝ) ≤ 4 * gelC n ^ 2 * T ^ 2 := by
  intro e δ ρ R₁ R₂
  obtain ⟨hdeg, hc', hnc, hf⟩ := H
  obtain ⟨hgen, hδ⟩ := (exists_gens hK σ hfix X).choose_spec
  change ∀ x, x ∈ Lat _ ↔ ∃ z, x = latPt e.1 e.2 z at hgen
  change e.1 * σ e.2 - e.2 * σ e.1 ≠ 0 at hδ
  have hh0 : h ≠ 0 := by
    rintro rfl; apply hf0
    have : (toQ f₀).map (algebraMap ℚ K) = 0 := by rw [hf]; simp
    have h2 : toQ f₀ = 0 := by
      rwa [Polynomial.map_eq_zero_iff (algebraMap ℚ K).injective] at this
    exact (Polynomial.map_eq_zero_iff (RingHom.injective_int _)).1 h2
  have hq₀ : q₀ ≠ 0 := by
    rintro rfl; apply hf0
    have : (toQ f₀).map (algebraMap ℚ K) = 0 := by rw [hf]; simp
    have h2 : toQ f₀ = 0 := by
      rwa [Polynomial.map_eq_zero_iff (algebraMap ℚ K).injective] at this
    exact (Polynomial.map_eq_zero_iff (RingHom.injective_int _)).1 h2
  have hT0 : 0 ≤ T := (abs_nonneg _).trans (hT 0)
  -- Prague on the lattice
  have hpr : ∀ x ∈ Lat (classRep X : Ideal (𝓞 K)), ∀ y ∈ Lat (classRep X : Ideal (𝓞 K)),
      IsIntegral ℤ (algebraMap ℚ K q₀ * x * σ y) := by
    intro x hx y hy
    rw [← hspan] at hx hy
    refine prague_span σ _ _ (fun s hs t ht => ?_) hx hy
    obtain ⟨i, -, rfl⟩ := mem_coeffSet.1 hs
    obtain ⟨j, -, rfl⟩ := mem_coeffSet.1 ht
    exact prague_coeff hK σ hf i j
  have he₁ : e.1 ∈ Lat (classRep X : Ideal (𝓞 K)) := (hgen _).2 ⟨![1, 0], by simp [latPt]⟩
  have he₂ : e.2 ∈ Lat (classRep X : Ideal (𝓞 K)) := (hgen _).2 ⟨![0, 1], by simp [latPt]⟩
  -- covolume
  have hint : IsIntegral ℤ (algebraMap ℚ K q₀ * (e.1 * σ e.2 - e.2 * σ e.1)) := by
    have := (hpr _ he₁ _ he₂).sub (hpr _ he₂ _ he₁)
    convert this using 1; ring
  obtain ⟨t, ht, htn⟩ := radicand_of_covol σ hσσ hfix e.1 e.2 hδ q₀ hq₀ hint
  have hcov : (rK K : ℝ) ≤ (q₀ : ℝ) ^ 2 * δ ^ 2 := by
    rw [← htn]; exact_mod_cast rK_le ht
  have hδpos : 0 < δ := norm_pos_iff.2 (by
    intro h0; apply hδ; exact Subtype.ext h0)
  have hρ : 0 < ρ := Real.sqrt_pos.2 (by exact_mod_cast one_le_rK ht)
  have hq : 0 < |(q₀ : ℝ)| := abs_pos.2 (by exact_mod_cast hq₀)
  have hρq : ρ ≤ |(q₀ : ℝ)| * δ := by
    have : (q₀ : ℝ) ^ 2 * δ ^ 2 = (|(q₀ : ℝ)| * δ) ^ 2 := by rw [mul_pow, sq_abs]
    rw [this] at hcov
    calc ρ ≤ Real.sqrt ((|(q₀ : ℝ)| * δ) ^ 2) := Real.sqrt_le_sqrt hcov
      _ = _ := Real.sqrt_sq (by positivity)
  have hGq : gelC n * T / |(q₀ : ℝ)| ≤ gelC n * T * δ / ρ := by
    rw [div_le_div_iff₀ hq hρ]
    have := gelC_pos n
    nlinarith [mul_nonneg this.le hT0]
  -- all coefficients lie in the lattice and the region
  have hθL : ∀ i, h.coeff i ∈ Lat (classRep X : Ideal (𝓞 K)) := by
    intro i
    by_cases hi : i ≤ n
    · exact hspan ▸ Submodule.subset_span (coeff_mem_coeffSet h hi)
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]; exact zero_mem _
  have hreg : ∀ i z, h.coeff i = latPt e.1 e.2 z → z ∈ regionSet σ e.1 e.2 R₁ R₂ := by
    intro i z hz
    obtain ⟨r1, r2⟩ := region_bound hb σ hσσ hdeg hq₀ hf hT hc' i
    show ‖((latPt e.1 e.2 z : K) : ℂ)‖ ≤ R₁ ∧ ‖((σ (latPt e.1 e.2 z) : K) : ℂ)‖ ≤ R₂
    rw [← hz]
    have hGq' : (2 : ℝ) ^ (2 * n) * (((2 * n : ℕ) : ℝ) + 1) * T / |(q₀ : ℝ)| ≤
        gelC n * T * δ / ρ := hGq
    constructor
    · have := Real.abs_le_sqrt (le_trans r1 (mul_le_mul_of_nonneg_left
        hGq' (norm_nonneg _)))
      rwa [abs_norm] at this
    · have := Real.abs_le_sqrt (le_trans r2 (mul_le_mul_of_nonneg_left
        hGq' (norm_nonneg _)))
      rwa [abs_norm] at this
  have hcoord : ∀ i, ∃ z, h.coeff i = latPt e.1 e.2 z := fun i => (hgen _).1 (hθL i)
  refine ⟨fun i => ?_, norm_c' hσσ hdeg hh0 hc', ?_, ?_⟩
  · obtain ⟨z, hz⟩ := hcoord i
    exact ⟨z, hreg i z hz, hz⟩
  · push_neg at hnc
    obtain ⟨i, j, hij⟩ := hnc
    obtain ⟨v, hv⟩ := hcoord i
    obtain ⟨w, hw⟩ := hcoord j
    refine ⟨v, hreg i v hv, w, hreg j w hw, fun h0 => hij ?_⟩
    have := latPt_det σ e.1 e.2 v w
    rw [h0, Int.cast_zero, zero_mul, ← hv, ← hw, sub_eq_zero] at this
    rw [this, mul_comm]
  · push_neg at hnc
    obtain ⟨i, j, hij⟩ := hnc
    have hδij : h.coeff i * σ (h.coeff j) - h.coeff j * σ (h.coeff i) ≠ 0 := by
      intro h0; apply hij; rw [sub_eq_zero] at h0; rw [h0, mul_comm]
    have hint' : IsIntegral ℤ (algebraMap ℚ K q₀ *
        (h.coeff i * σ (h.coeff j) - h.coeff j * σ (h.coeff i))) := by
      have := (prague_coeff hK σ hf i j).sub (prague_coeff hK σ hf j i)
      convert this using 1; ring
    obtain ⟨t', ht', htn'⟩ := radicand_of_covol σ hσσ hfix _ _ hδij q₀ hq₀ hint'
    have g1 := gelfond_pair σ hdeg hf hT i j
    have g2 := gelfond_pair σ hdeg hf hT j i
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
    have hrK : (rK K : ℝ) ≤ (q₀ : ℝ) ^ 2 * D ^ 2 := by rw [← htn']; exact_mod_cast rK_le ht'
    have : (q₀ : ℝ) ^ 2 * D ^ 2 = (|(q₀ : ℝ)| * D) ^ 2 := by rw [mul_pow, sq_abs]
    rw [this] at hrK
    have h0 : 0 ≤ |(q₀ : ℝ)| * D := by positivity
    nlinarith

/-- `h` is determined by its first `m + 1` coefficients and `c'`. -/
lemma h_eq_of_low {n m : ℕ} (hnm : n = 2 * m + 1) {b : ℤ} (hb : b ≠ 0) (σ : K ≃ₐ[ℚ] K)
    {h h' : K[X]} {c' : K} (hd : h.natDegree = n) (hd' : h'.natDegree = n)
    (hc : hstar n (b : K) h = C c' * h.map (σ : K →+* K))
    (hc' : hstar n (b : K) h' = C c' * h'.map (σ : K →+* K))
    (hlow : ∀ i ≤ m, h.coeff i = h'.coeff i) : h = h' := by
  refine Polynomial.ext fun i => ?_
  by_cases him : i ≤ m
  · exact hlow i him
  by_cases hin : i ≤ n
  · have r1 := coeff_rel (σ := σ) hc hin
    have r2 := coeff_rel (σ := σ) hc' hin
    rw [hlow (n - i) (by omega)] at r1
    have hbi : (b : K) ^ i ≠ 0 := pow_ne_zero _ (by exact_mod_cast hb)
    exact mul_right_cancel₀ hbi (r1.trans r2.symm)
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), coeff_eq_zero_of_natDegree_lt (by omega)]

/-- The primitive polynomials attached to a quadratic field. -/
def QSK (n : ℕ) (b : ℤ) (σ : K ≃ₐ[ℚ] K) (T : ℝ) : Set ℤ[X] :=
  {f₀ | f₀.IsPrimitive ∧ (∀ i, |(f₀.coeff i : ℝ)| ≤ T) ∧ ∃ h c' q₀, QRel n b σ f₀ h c' q₀}

/-- `f₀` is determined by `h` and the sign of its leading coefficient. -/
lemma f₀_unique {n : ℕ} {b : ℤ} {σ : K ≃ₐ[ℚ] K} {f₀ f₀' : ℤ[X]} (hp : f₀.IsPrimitive)
    (hp' : f₀'.IsPrimitive) {h : K[X]} {c' c'' : K} {q₀ q₀' : ℚ}
    (H : QRel n b σ f₀ h c' q₀) (H' : QRel n b σ f₀' h c'' q₀')
    (hs : decide (0 < f₀.leadingCoeff) = decide (0 < f₀'.leadingCoeff)) : f₀ = f₀' := by
  have hq₀ : q₀ ≠ 0 := by
    rintro rfl; apply hp.ne_zero
    have : (toQ f₀).map (algebraMap ℚ K) = 0 := by rw [H.2.2.2]; simp
    have h2 : toQ f₀ = 0 := by
      rwa [Polynomial.map_eq_zero_iff (algebraMap ℚ K).injective] at this
    exact (Polynomial.map_eq_zero_iff (RingHom.injective_int _)).1 h2
  have key : toQ f₀' = C (q₀' / q₀) * toQ f₀ := by
    apply Polynomial.map_injective _ (algebraMap ℚ K).injective
    rw [Polynomial.map_mul, map_C, H'.2.2.2, H.2.2.2, map_div₀]
    rw [← mul_assoc (C _) (C _), ← C_mul, div_mul_cancel₀ _ (by simpa using hq₀)]
  rcases prim_eq_of_rat hp hp' key with e | e
  · exact e.symm
  · exfalso
    rw [e, leadingCoeff_neg] at hs
    have h0 : f₀.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hp.ne_zero
    have hiff := decide_eq_decide.1 hs
    rcases lt_or_gt_of_ne h0 with h1 | h1
    · have := hiff.2 (by omega); omega
    · have := hiff.1 h1; omega

section Frame

variable (hK : Module.finrank ℚ K = 2) (σ : K ≃ₐ[ℚ] K)
  (hfix : ∀ x : K, σ x = x → ∃ q : ℚ, x = algebraMap ℚ K q)

/-- The region attached to a frame `(X, c')`. -/
noncomputable def fReg (n : ℕ) (T : ℝ) (X : ClassGroup (𝓞 K)) (c' : K) : Set (Fin 2 → ℤ) :=
  regionSet σ (gens hK σ hfix X).1 (gens hK σ hfix X).2
    (Real.sqrt (‖((c' : K) : ℂ)‖ * (gelC n * T *
      ‖(((gens hK σ hfix X).1 * σ (gens hK σ hfix X).2 -
        (gens hK σ hfix X).2 * σ (gens hK σ hfix X).1 : K) : ℂ)‖ / Real.sqrt (rK K))))
    (Real.sqrt (‖((σ c' : K) : ℂ)‖ * (gelC n * T *
      ‖(((gens hK σ hfix X).1 * σ (gens hK σ hfix X).2 -
        (gens hK σ hfix X).2 * σ (gens hK σ hfix X).1 : K) : ℂ)‖ / Real.sqrt (rK K))))

lemma fReg_finite (n : ℕ) (T : ℝ) (X : ClassGroup (𝓞 K)) (c' : K) :
    (fReg hK σ hfix n T X c').Finite :=
  finite_regionSet σ _ _ (exists_gens hK σ hfix X).choose_spec.2 _ _

open Classical in
/-- The region, if it is realized. -/
noncomputable def RF (n : ℕ) (b : ℤ) (T : ℝ) (X : ClassGroup (𝓞 K)) (c' : K) :
    Finset (Fin 2 → ℤ) :=
  if (∃ v ∈ fReg hK σ hfix n T X c', ∃ w ∈ fReg hK σ hfix n T X c', v 0 * w 1 - v 1 * w 0 ≠ 0) ∧
      c' * σ c' = (b : K) ^ n then (fReg_finite hK σ hfix n T X c').toFinset else ∅

lemma card_RF_le (huniq : ∀ τ : K ≃ₐ[ℚ] K, τ = 1 ∨ τ = σ) (n : ℕ) (b : ℤ) {T : ℝ} (hT : 0 ≤ T)
    (X : ClassGroup (𝓞 K)) (c' : K) :
    ((RF hK σ hfix n b T X c').card : ℝ) ≤
      24 * Real.sqrt (|(b : ℝ)| ^ n) * gelC n * T / Real.sqrt (rK K) := by
  classical
  have hA : 0 ≤ 24 * Real.sqrt (|(b : ℝ)| ^ n) * gelC n * T / Real.sqrt (rK K) := by
    have := gelC_pos n; positivity
  unfold RF
  split_ifs with hc
  swap
  · simpa using hA
  obtain ⟨⟨v, hv, w, hw, hind⟩, hnorm⟩ := hc
  rw [← Set.ncard_eq_toFinset_card _ (fReg_finite hK σ hfix n T X c')]
  set e := gens hK σ hfix X
  have hδ := (exists_gens hK σ hfix X).choose_spec.2
  have h1 := card_region_le hK σ huniq e.1 e.2 hδ _ _ v w hv hw hind
  refine h1.trans (le_of_eq ?_)
  set δ := ‖((e.1 * σ e.2 - e.2 * σ e.1 : K) : ℂ)‖
  have hδp : 0 < δ := norm_pos_iff.2 (fun h0 => hδ (Subtype.ext h0))
  set Q := gelC n * T * δ / Real.sqrt (rK K)
  have hQ : 0 ≤ Q := by have := gelC_pos n; positivity
  have hab : ‖((c' : K) : ℂ)‖ * ‖((σ c' : K) : ℂ)‖ = |(b : ℝ)| ^ n := by
    rw [← norm_mul]
    have := congrArg (fun x : K => (x : ℂ)) hnorm
    simp only [IntermediateField.coe_mul, IntermediateField.coe_pow] at this
    rw [this, norm_pow]
    congr 1
    have : (((b : K)) : ℂ) = (b : ℂ) := by simp
    rw [this, Complex.norm_intCast]
  have hRR : Real.sqrt (‖((c' : K) : ℂ)‖ * Q) * Real.sqrt (‖((σ c' : K) : ℂ)‖ * Q) =
      Real.sqrt (|(b : ℝ)| ^ n) * Q := by
    rw [← Real.sqrt_mul (by positivity), show ‖((c' : K) : ℂ)‖ * Q * (‖((σ c' : K) : ℂ)‖ * Q) =
      (‖((c' : K) : ℂ)‖ * ‖((σ c' : K) : ℂ)‖) * Q ^ 2 by ring, hab,
      Real.sqrt_mul (by positivity), Real.sqrt_sq hQ]
  rw [mul_assoc 24, hRR]
  simp only [Q]
  field_simp

include hK hfix in
/-- **Per-field count.** -/
theorem perK_count (hσσ : ∀ x : K, σ (σ x) = x) (huniq : ∀ τ : K ≃ₐ[ℚ] K, τ = 1 ∨ τ = σ)
    {n m : ℕ} (hnm : n = 2 * m + 1) {b : ℤ} (hb : b ≠ 0) {T : ℝ} (hT : 0 ≤ T) :
    ((QSK n b σ T).ncard : ℝ) ≤ classNumber K * (2 ^ ((b ^ n).natAbs ^ 2) * 24 * 4 * 2) *
      (24 * Real.sqrt (|(b : ℝ)| ^ n) * gelC n * T / Real.sqrt (rK K)) ^ (m + 1) := by
  classical
  obtain ⟨η, hη⟩ := unit_decomp (K := K) hK
  set B := (b ^ n).natAbs
  let gX := fun X : ClassGroup (𝓞 K) => gens hK σ hfix X
  let D : Finset (ClassGroup (𝓞 K) × K × Bool × (Fin (m + 1) → Fin 2 → ℤ)) :=
    Finset.univ.biUnion fun X => (cands σ (gX X).1 (gX X).2 B η).biUnion fun c' =>
      Finset.univ.biUnion fun s : Bool =>
        (Fintype.piFinset fun _ : Fin (m + 1) => RF hK σ hfix n b T X c').image
          fun Z => (X, c', s, Z)
  let R : ℤ[X] → ClassGroup (𝓞 K) × K × Bool × (Fin (m + 1) → Fin 2 → ℤ) → Prop :=
    fun f₀ d => ∃ (h : K[X]) (q₀ : ℚ), QRel n b σ f₀ h d.2.1 q₀ ∧
      (∀ i : Fin (m + 1), h.coeff i = latPt (gX d.1).1 (gX d.1).2 (d.2.2.2 i)) ∧
      d.2.2.1 = decide (0 < f₀.leadingCoeff)
  have hcount : (QSK n b σ T).ncard ≤ D.card := by
    refine ncard_le_card_of_rel _ D R ?_ ?_
    · rintro f₀ ⟨hp, hT', h, c', q₀, H⟩
      obtain ⟨X, h', c'', q₀', H', hspan, hc⟩ := normalize_data hK σ hfix hσσ hb (by omega) hη H
      obtain ⟨hcoords, hnorm, hind, -⟩ :=
        frame_facts hK σ hfix hσσ hb hp.ne_zero hT' H' hspan
      choose Z hZ hZe using hcoords
      refine ⟨(X, c'', decide (0 < f₀.leadingCoeff), fun i => Z i), ?_,
        ⟨h', q₀', H', fun i => hZe i, rfl⟩⟩
      have hRF : RF hK σ hfix n b T X c'' = (fReg_finite hK σ hfix n T X c'').toFinset := by
        unfold RF; rw [if_pos ⟨hind, hnorm⟩]
      simp only [D, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
        Fintype.mem_piFinset]
      refine ⟨X, c'', hc, _, (fun i => Z i), fun i => ?_, rfl⟩
      rw [hRF, Set.Finite.mem_toFinset]
      exact hZ i
    · rintro f₀ ⟨hp, -, -⟩ f₀' ⟨hp', -, -⟩ ⟨X, c', s, Z⟩ ⟨h, q₀, H, hZ, hs⟩ ⟨h', q₀', H', hZ', hs'⟩
      have hhh : h = h' := h_eq_of_low hnm hb σ H.1 H'.1 H.2.1 H'.2.1 (fun i hi => by
        have := hZ ⟨i, by omega⟩; have := hZ' ⟨i, by omega⟩; simp_all)
      subst hhh
      exact f₀_unique hp hp' H H' (hs.symm.trans hs')
  -- bounding `D`
  set A := 24 * Real.sqrt (|(b : ℝ)| ^ n) * gelC n * T / Real.sqrt (rK K)
  have hA0 : 0 ≤ A := by have := gelC_pos n; positivity
  have hDc : (D.card : ℝ) ≤ ∑ X : ClassGroup (𝓞 K), ∑ c' ∈ cands σ (gX X).1 (gX X).2 B η,
      ∑ _s : Bool, ((RF hK σ hfix n b T X c').card : ℝ) ^ (m + 1) := by
    have : D.card ≤ ∑ X : ClassGroup (𝓞 K), ∑ c' ∈ cands σ (gX X).1 (gX X).2 B η,
        ∑ _s : Bool, (RF hK σ hfix n b T X c').card ^ (m + 1) := by
      refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun X _ => ?_)
      refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun c' _ => ?_)
      refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun s _ => ?_)
      refine Finset.card_image_le.trans (le_of_eq ?_)
      rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact_mod_cast this
  have htors : Fintype.card (Units.torsion K) ≤ 24 := by
    rw [← Nat.card_eq_fintype_card]
    obtain ⟨σ', -, hfix', hσσ', huniq'⟩ := exists_conj hK
    exact card_torsion_le hK σ hfix hσσ huniq
  have hcand : ∀ X, ((cands σ (gX X).1 (gX X).2 B η).card : ℝ) ≤ 2 ^ (B ^ 2) * 24 * 4 := by
    intro X
    have := card_cands_le σ (gX X).1 (gX X).2 B η
    have h2 : 2 ^ (B ^ 2) * Fintype.card (Units.torsion K) * 4 ≤ 2 ^ (B ^ 2) * 24 * 4 := by
      gcongr
    exact_mod_cast this.trans h2
  calc ((QSK n b σ T).ncard : ℝ) ≤ D.card := by exact_mod_cast hcount
    _ ≤ ∑ X : ClassGroup (𝓞 K), ∑ c' ∈ cands σ (gX X).1 (gX X).2 B η, ∑ _s : Bool, A ^ (m + 1) := by
        refine hDc.trans (Finset.sum_le_sum fun X _ => Finset.sum_le_sum fun c' _ =>
          Finset.sum_le_sum fun s _ => ?_)
        exact pow_le_pow_left₀ (by positivity) (card_RF_le hK σ hfix huniq n b hT X c') _
    _ ≤ ∑ X : ClassGroup (𝓞 K), (2 ^ (B ^ 2) * 24 * 4 * 2) * A ^ (m + 1) := by
        refine Finset.sum_le_sum fun X _ => ?_
        rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul,
          nsmul_eq_mul]
        have := hcand X
        have hp : 0 ≤ A ^ (m + 1) := by positivity
        push_cast
        nlinarith
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        simp only [classNumber]
        ring

end Frame

end BTwisted
