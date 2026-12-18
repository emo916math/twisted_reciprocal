import BTwisted.G3Alg
import BTwisted.G3Geom

/-!
# Section 5: lattice points of a quadratic field in a box

`card_region_le`: the points `θ = z₀ e₁ + z₁ e₂` (`z ∈ ℤ²`) with `|θ| ≤ R₁` and `|σθ| ≤ R₂` number
at most `24 R₁ R₂ / |δ|`, `δ = e₁ σe₂ − e₂ σe₁`, provided two independent such points exist.
-/

open Polynomial

namespace BTwisted

variable {K : IntermediateField ℚ ℂ}

/-- The point `z₀ e₁ + z₁ e₂`. -/
noncomputable def latPt (e₁ e₂ : K) (z : Fin 2 → ℤ) : K := (z 0 : K) * e₁ + (z 1 : K) * e₂

/-- The region `|θ| ≤ R₁`, `|σθ| ≤ R₂`, in lattice coordinates. -/
def regionSet (σ : K ≃ₐ[ℚ] K) (e₁ e₂ : K) (R₁ R₂ : ℝ) : Set (Fin 2 → ℤ) :=
  {z | ‖((latPt e₁ e₂ z : K) : ℂ)‖ ≤ R₁ ∧ ‖((σ (latPt e₁ e₂ z) : K) : ℂ)‖ ≤ R₂}

lemma norm_of_im_zero {w : ℂ} (hw : w.im = 0) : ‖w‖ = |w.re| := by
  have : w = (w.re : ℂ) := Complex.ext rfl (by simp [hw])
  rw [this, Complex.norm_real, Real.norm_eq_abs]; simp

lemma coe_latPt (e₁ e₂ : K) (z : Fin 2 → ℤ) :
    ((latPt e₁ e₂ z : K) : ℂ) = (z 0 : ℂ) * (e₁ : ℂ) + (z 1 : ℂ) * (e₂ : ℂ) := by
  simp [latPt]

lemma coe_σ_latPt (σ : K ≃ₐ[ℚ] K) (e₁ e₂ : K) (z : Fin 2 → ℤ) :
    ((σ (latPt e₁ e₂ z) : K) : ℂ) = (z 0 : ℂ) * ((σ e₁ : K) : ℂ) + (z 1 : ℂ) * ((σ e₂ : K) : ℂ) := by
  simp [latPt, map_add, map_mul, map_intCast]

/-- **Lattice points of `K` in a box.** -/
theorem card_region_le (hK : Module.finrank ℚ K = 2) (σ : K ≃ₐ[ℚ] K)
    (huniq : ∀ τ : K ≃ₐ[ℚ] K, τ = 1 ∨ τ = σ) (e₁ e₂ : K)
    (hδ : e₁ * σ e₂ - e₂ * σ e₁ ≠ 0) (R₁ R₂ : ℝ) (v w : Fin 2 → ℤ)
    (hv : v ∈ regionSet σ e₁ e₂ R₁ R₂) (hw : w ∈ regionSet σ e₁ e₂ R₁ R₂)
    (hind : v 0 * w 1 - v 1 * w 0 ≠ 0) :
    ((regionSet σ e₁ e₂ R₁ R₂).ncard : ℝ) ≤
      24 * R₁ * R₂ / ‖((e₁ * σ e₂ - e₂ * σ e₁ : K) : ℂ)‖ := by
  set x₁ : ℂ := (e₁ : ℂ)
  set x₂ : ℂ := (e₂ : ℂ)
  set y₁ : ℂ := ((σ e₁ : K) : ℂ)
  set y₂ : ℂ := ((σ e₂ : K) : ℂ)
  have hδc : ((e₁ * σ e₂ - e₂ * σ e₁ : K) : ℂ) = x₁ * y₂ - x₂ * y₁ := by
    simp [x₁, x₂, y₁, y₂]
  have hδc0 : x₁ * y₂ - x₂ * y₁ ≠ 0 := by
    rw [← hδc]; exact_mod_cast hδ
  rw [hδc]
  rcases real_or_conj hK σ huniq with hre | hcj
  · -- real case
    have him : ∀ x : K, ((x : ℂ)).im = 0 := hre
    set a := x₁.re; set b := x₂.re; set c := y₁.re; set d := y₂.re
    have hx₁ : x₁ = (a : ℂ) := Complex.ext rfl (by simp [him e₁, x₁])
    have hx₂ : x₂ = (b : ℂ) := Complex.ext rfl (by simp [him e₂, x₂])
    have hy₁ : y₁ = (c : ℂ) := Complex.ext rfl (by simp [him (σ e₁), y₁])
    have hy₂ : y₂ = (d : ℂ) := Complex.ext rfl (by simp [him (σ e₂), y₂])
    have hdetc : x₁ * y₂ - x₂ * y₁ = ((a * d - b * c : ℝ) : ℂ) := by
      rw [hx₁, hx₂, hy₁, hy₂]; push_cast; ring
    have hdet : a * d - b * c ≠ 0 := by
      intro h0; apply hδc0; rw [hdetc, h0]; simp
    have hset : regionSet σ e₁ e₂ R₁ R₂ =
        {z : Fin 2 → ℤ | (fun i => (z i : ℝ)) ∈ para a b c d R₁ R₂} := by
      ext z
      simp only [regionSet, para, Set.mem_setOf_eq, coe_latPt, coe_σ_latPt]
      change ‖(z 0 : ℂ) * x₁ + (z 1 : ℂ) * x₂‖ ≤ R₁ ∧ ‖(z 0 : ℂ) * y₁ + (z 1 : ℂ) * y₂‖ ≤ R₂ ↔ _
      rw [hx₁, hx₂, hy₁, hy₂]
      have e1 : ((z 0 : ℂ) * (a : ℂ) + (z 1 : ℂ) * (b : ℂ)) = ((a * z 0 + b * z 1 : ℝ) : ℂ) := by
        push_cast; ring
      have e2 : ((z 0 : ℂ) * (c : ℂ) + (z 1 : ℂ) * (d : ℂ)) = ((c * z 0 + d * z 1 : ℝ) : ℂ) := by
        push_cast; ring
      rw [e1, e2, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    rw [hset] at hv hw ⊢
    have := card_para_le a b c d R₁ R₂ hdet v w hv hw hind
    rw [hdetc, Complex.norm_real, Real.norm_eq_abs]
    have hpos : 0 < |a * d - b * c| := abs_pos.2 hdet
    have hR : 0 ≤ R₁ * R₂ := by
      obtain ⟨h1, h2⟩ := hv
      exact mul_nonneg ((abs_nonneg _).trans h1) ((abs_nonneg _).trans h2)
    calc _ ≤ 12 * R₁ * R₂ / |a * d - b * c| := this
      _ ≤ 24 * R₁ * R₂ / |a * d - b * c| := by
        apply div_le_div_of_nonneg_right _ hpos.le; nlinarith
  · -- imaginary case
    have hy₁ : y₁ = (starRingEnd ℂ) x₁ := hcj e₁
    have hy₂ : y₂ = (starRingEnd ℂ) x₂ := hcj e₂
    set a := x₁.re; set b := x₂.re; set c := x₁.im; set d := x₂.im
    have hdetc : x₁ * y₂ - x₂ * y₁ = ((-(2 * (a * d - b * c)) : ℝ) : ℂ) * Complex.I := by
      rw [hy₁, hy₂]
      apply Complex.ext <;> simp [a, b, c, d] <;> ring
    have hdet : a * d - b * c ≠ 0 := by
      intro h0; apply hδc0; rw [hdetc, h0]; simp
    have hsub : regionSet σ e₁ e₂ R₁ R₂ ⊆
        {z : Fin 2 → ℤ | (fun i => (z i : ℝ)) ∈ para a b c d R₁ R₂} := by
      intro z ⟨h1, h2⟩
      rw [coe_latPt] at h1
      change ‖(z 0 : ℂ) * x₁ + (z 1 : ℂ) * x₂‖ ≤ R₁ at h1
      rw [coe_σ_latPt] at h2
      change ‖(z 0 : ℂ) * y₁ + (z 1 : ℂ) * y₂‖ ≤ R₂ at h2
      rw [hy₁, hy₂] at h2
      set W := (z 0 : ℂ) * x₁ + (z 1 : ℂ) * x₂
      have hW : (z 0 : ℂ) * (starRingEnd ℂ) x₁ + (z 1 : ℂ) * (starRingEnd ℂ) x₂ =
          (starRingEnd ℂ) W := by simp [W]
      rw [hW, Complex.norm_conj] at h2
      have hre : W.re = a * z 0 + b * z 1 := by simp [W, a, b]; ring
      have him : W.im = c * z 0 + d * z 1 := by simp [W, c, d]; ring
      refine ⟨?_, ?_⟩
      · show |a * (z 0 : ℝ) + b * z 1| ≤ R₁
        rw [← hre]; exact (Complex.abs_re_le_norm W).trans h1
      · show |c * (z 0 : ℝ) + d * z 1| ≤ R₂
        rw [← him]; exact (Complex.abs_im_le_norm W).trans h2
    have hfin := finite_para a b c d R₁ R₂ hdet
    have hc := card_para_le a b c d R₁ R₂ hdet v w (hsub hv) (hsub hw) hind
    have hle : ((regionSet σ e₁ e₂ R₁ R₂).ncard : ℝ) ≤
        (({z : Fin 2 → ℤ | (fun i => (z i : ℝ)) ∈ para a b c d R₁ R₂}.ncard : ℕ) : ℝ) := by
      exact_mod_cast Set.ncard_le_ncard hsub hfin
    have hnorm : ‖x₁ * y₂ - x₂ * y₁‖ = 2 * |a * d - b * c| := by
      rw [hdetc, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_neg, abs_mul]; norm_num
    rw [hnorm]
    calc _ ≤ _ := hle
      _ ≤ 12 * R₁ * R₂ / |a * d - b * c| := hc
      _ = 24 * R₁ * R₂ / (2 * |a * d - b * c|) := by
        field_simp; ring

/-- Lattice points in the region are finite. -/
lemma finite_regionSet (σ : K ≃ₐ[ℚ] K) (e₁ e₂ : K) (hδ : e₁ * σ e₂ - e₂ * σ e₁ ≠ 0)
    (R₁ R₂ : ℝ) : (regionSet σ e₁ e₂ R₁ R₂).Finite := by
  set δ : ℂ := ((e₁ * σ e₂ - e₂ * σ e₁ : K) : ℂ)
  have hδ0 : δ ≠ 0 := by
    intro h0; apply hδ; exact Subtype.ext h0
  set B : ℝ := (R₁ * ‖((σ e₂ : K) : ℂ)‖ + R₂ * ‖((e₂ : K) : ℂ)‖ +
    R₁ * ‖((σ e₁ : K) : ℂ)‖ + R₂ * ‖((e₁ : K) : ℂ)‖) / ‖δ‖
  set N : ℕ := ⌈B⌉₊
  apply (Set.Finite.pi (t := fun _ : Fin 2 => (Set.Icc (-(N : ℤ)) N))
    (fun _ => Set.finite_Icc _ _)).subset
  intro z ⟨h1, h2⟩
  set x : ℂ := ((latPt e₁ e₂ z : K) : ℂ)
  set y : ℂ := ((σ (latPt e₁ e₂ z) : K) : ℂ)
  have hx : x = (z 0 : ℂ) * (e₁ : ℂ) + (z 1 : ℂ) * (e₂ : ℂ) := coe_latPt e₁ e₂ z
  have hy : y = (z 0 : ℂ) * ((σ e₁ : K) : ℂ) + (z 1 : ℂ) * ((σ e₂ : K) : ℂ) :=
    coe_σ_latPt σ e₁ e₂ z
  have hδc : δ = (e₁ : ℂ) * ((σ e₂ : K) : ℂ) - (e₂ : ℂ) * ((σ e₁ : K) : ℂ) := by simp [δ]
  have k0 : (z 0 : ℂ) * δ = x * ((σ e₂ : K) : ℂ) - y * (e₂ : ℂ) := by rw [hx, hy, hδc]; ring
  have k1 : (z 1 : ℂ) * δ = -(x * ((σ e₁ : K) : ℂ) - y * (e₁ : ℂ)) := by rw [hx, hy, hδc]; ring
  have hR₁ : 0 ≤ R₁ := (norm_nonneg _).trans h1
  have hR₂ : 0 ≤ R₂ := (norm_nonneg _).trans h2
  have hδp : 0 < ‖δ‖ := norm_pos_iff.2 hδ0
  have hBN : B ≤ (N : ℝ) := Nat.le_ceil B
  have bnd : ∀ i : Fin 2, |(z i : ℝ)| ≤ B := by
    intro i
    rw [le_div_iff₀ hδp]
    have e : |(z i : ℝ)| * ‖δ‖ = ‖(z i : ℂ) * δ‖ := by
      rw [norm_mul, Complex.norm_intCast]
    rw [e]
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue]
      rw [k0]
      calc ‖x * ((σ e₂ : K) : ℂ) - y * (e₂ : ℂ)‖ ≤ ‖x‖ * ‖((σ e₂ : K) : ℂ)‖ + ‖y‖ * ‖(e₂ : ℂ)‖ := by
            refine (norm_sub_le _ _).trans ?_; rw [norm_mul, norm_mul]
        _ ≤ R₁ * ‖((σ e₂ : K) : ℂ)‖ + R₂ * ‖(e₂ : ℂ)‖ := by gcongr
        _ ≤ _ := by
          have := mul_nonneg hR₁ (norm_nonneg ((σ e₁ : K) : ℂ))
          have := mul_nonneg hR₂ (norm_nonneg ((e₁ : K) : ℂ))
          linarith
    · simp only [Fin.mk_one, Fin.isValue]
      rw [k1, norm_neg]
      calc ‖x * ((σ e₁ : K) : ℂ) - y * (e₁ : ℂ)‖ ≤ ‖x‖ * ‖((σ e₁ : K) : ℂ)‖ + ‖y‖ * ‖(e₁ : ℂ)‖ := by
            refine (norm_sub_le _ _).trans ?_; rw [norm_mul, norm_mul]
        _ ≤ R₁ * ‖((σ e₁ : K) : ℂ)‖ + R₂ * ‖(e₁ : ℂ)‖ := by gcongr
        _ ≤ _ := by
          have := mul_nonneg hR₁ (norm_nonneg ((σ e₂ : K) : ℂ))
          have := mul_nonneg hR₂ (norm_nonneg ((e₂ : K) : ℂ))
          linarith
  simp only [Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Icc]
  intro i
  have := bnd i
  rw [abs_le] at this
  constructor
  · have : (-(N : ℝ)) ≤ z i := by linarith
    exact_mod_cast this
  · have : (z i : ℝ) ≤ N := by linarith
    exact_mod_cast this

/-! ### The invariant `r_K` -/

/-- `t` is a *radicand* of `K`: `t = y²` for some `y ∈ K ∖ ℚ`. -/
def IsRadicand (K : IntermediateField ℚ ℂ) (t : ℤ) : Prop :=
  ∃ y : K, y ^ 2 = (t : K) ∧ y ∉ Set.range (algebraMap ℚ K)

/-- `r_K = min |t|` over radicands. -/
noncomputable def rK (K : IntermediateField ℚ ℂ) : ℕ :=
  sInf {r : ℕ | ∃ t : ℤ, IsRadicand K t ∧ t.natAbs = r}

lemma IsRadicand.ne_zero {t : ℤ} (ht : IsRadicand K t) : t ≠ 0 := by
  rintro rfl
  obtain ⟨y, hy, hyQ⟩ := ht
  simp at hy
  exact hyQ ⟨0, by rw [hy]; simp⟩

lemma rK_le {t : ℤ} (ht : IsRadicand K t) : rK K ≤ t.natAbs :=
  Nat.sInf_le ⟨t, ht, rfl⟩

lemma exists_radicand_rK {t : ℤ} (ht : IsRadicand K t) :
    ∃ t' : ℤ, IsRadicand K t' ∧ t'.natAbs = rK K :=
  Nat.sInf_mem (s := {r : ℕ | ∃ t : ℤ, IsRadicand K t ∧ t.natAbs = r}) ⟨_, t, ht, rfl⟩

lemma one_le_rK {t : ℤ} (ht : IsRadicand K t) : 1 ≤ rK K := by
  obtain ⟨t', ht', he⟩ := exists_radicand_rK ht
  rw [← he]; exact Int.natAbs_pos.2 ht'.ne_zero

/-- Two quadratic subfields of `ℂ` sharing an irrational element are equal. -/
lemma eq_of_common {K₁ K₂ : IntermediateField ℚ ℂ} (h₁ : Module.finrank ℚ K₁ = 2)
    (h₂ : Module.finrank ℚ K₂ = 2) {y : ℂ} (hy₁ : y ∈ K₁) (hy₂ : y ∈ K₂)
    (hyQ : y ∉ Set.range (algebraMap ℚ ℂ)) : K₁ = K₂ := by
  haveI : FiniteDimensional ℚ K₁ := Module.finite_of_finrank_eq_succ h₁
  haveI : FiniteDimensional ℚ K₂ := Module.finite_of_finrank_eq_succ h₂
  have hyint : IsIntegral ℚ y := IsIntegral.of_finite ℚ (⟨y, hy₁⟩ : K₁) |>.map K₁.val
  have hadj : ∀ {L : IntermediateField ℚ ℂ}, Module.finrank ℚ L = 2 → y ∈ L →
      IntermediateField.adjoin ℚ {y} = L := by
    intro L hL hyL
    haveI : FiniteDimensional ℚ L := Module.finite_of_finrank_eq_succ hL
    have hle : IntermediateField.adjoin ℚ {y} ≤ L := IntermediateField.adjoin_simple_le_iff.2 hyL
    apply IntermediateField.eq_of_le_of_finrank_eq hle
    rw [hL]
    have h1 := IntermediateField.finrank_dvd_of_le_right hle
    rw [hL] at h1
    have h2 : Module.finrank ℚ (IntermediateField.adjoin ℚ {y}) ≠ 1 := by
      intro h
      rw [IntermediateField.finrank_eq_one_iff, IntermediateField.adjoin_simple_eq_bot_iff,
        IntermediateField.mem_bot] at h
      exact hyQ h
    have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {y}) :=
      IntermediateField.adjoin.finiteDimensional hyint
    have h3 : 0 < Module.finrank ℚ (IntermediateField.adjoin ℚ {y}) :=
      Module.finrank_pos
    have := Nat.le_of_dvd (by norm_num) h1
    interval_cases h : Module.finrank ℚ (IntermediateField.adjoin ℚ {y}) <;> simp_all
  rw [← hadj h₁ hy₁, hadj h₂ hy₂]

lemma coe_not_rat {y : K} (hy : y ∉ Set.range (algebraMap ℚ K)) :
    (y : ℂ) ∉ Set.range (algebraMap ℚ ℂ) := by
  rintro ⟨q, hq⟩
  apply hy
  refine ⟨q, Subtype.ext ?_⟩
  rw [← hq]; rfl

/-- Fields with a common radicand coincide. -/
lemma eq_of_radicand {K₁ K₂ : IntermediateField ℚ ℂ} (h₁ : Module.finrank ℚ K₁ = 2)
    (h₂ : Module.finrank ℚ K₂ = 2) {t : ℤ} (ht₁ : IsRadicand K₁ t) (ht₂ : IsRadicand K₂ t) :
    K₁ = K₂ := by
  obtain ⟨y₁, hy₁, hq₁⟩ := ht₁
  obtain ⟨y₂, hy₂, hq₂⟩ := ht₂
  have e : ((y₁ : ℂ)) ^ 2 = ((y₂ : ℂ)) ^ 2 := by
    have a1 := congrArg (fun x : K₁ => (x : ℂ)) hy₁
    have a2 := congrArg (fun x : K₂ => (x : ℂ)) hy₂
    simp only [IntermediateField.coe_pow] at a1 a2
    push_cast at a1 a2
    rw [a1, a2]
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 e with h | h
  · exact eq_of_common h₁ h₂ y₁.2 (h ▸ y₂.2) (coe_not_rat hq₁)
  · have : (y₁ : ℂ) ∈ K₂ := by rw [h]; exact neg_mem y₂.2
    exact eq_of_common h₁ h₂ y₁.2 this (coe_not_rat hq₁)

/-- **Covolume bound.** If `q₀ ∈ ℚ` and `q₀ δ` is an algebraic integer, `δ = e₁σe₂ − e₂σe₁ ≠ 0`,
then `(q₀δ)²` is a radicand `t` with `|t| = q₀² |δ|²`. -/
lemma radicand_of_covol (σ : K ≃ₐ[ℚ] K) (hσσ : ∀ x : K, σ (σ x) = x)
    (hfix : ∀ x : K, σ x = x → ∃ q : ℚ, x = algebraMap ℚ K q) (e₁ e₂ : K)
    (hδ : e₁ * σ e₂ - e₂ * σ e₁ ≠ 0) (q₀ : ℚ) (hq : q₀ ≠ 0)
    (hint : IsIntegral ℤ (algebraMap ℚ K q₀ * (e₁ * σ e₂ - e₂ * σ e₁))) :
    ∃ t : ℤ, IsRadicand K t ∧
      (t.natAbs : ℝ) = (q₀ : ℝ) ^ 2 * ‖((e₁ * σ e₂ - e₂ * σ e₁ : K) : ℂ)‖ ^ 2 := by
  set δ := e₁ * σ e₂ - e₂ * σ e₁
  set z := algebraMap ℚ K q₀ * δ
  have hσδ : σ δ = -δ := by
    simp only [δ, map_sub, map_mul, hσσ]; ring
  have hσz : σ z = -z := by
    simp only [z, map_mul, AlgEquiv.commutes, hσδ]; ring
  have hz0 : z ≠ 0 := mul_ne_zero (by simpa using hq) hδ
  obtain ⟨w, hw⟩ := hfix (z ^ 2) (by rw [map_pow, hσz, neg_sq])
  have hwint : IsIntegral ℤ w := by
    have : IsIntegral ℤ (algebraMap ℚ K w) := hw ▸ hint.pow 2
    exact isIntegral_algebraMap_iff.1 this
  obtain ⟨t, ht⟩ := IsIntegrallyClosed.isIntegral_iff.1 hwint
  have hzt : z ^ 2 = (t : K) := by rw [hw, ← ht]; simp
  refine ⟨t, ⟨z, hzt, ?_⟩, ?_⟩
  · rintro ⟨v, hv⟩
    have h1 : σ z = z := by rw [← hv, AlgEquiv.commutes]
    rw [hσz] at h1
    exact hz0 (by linear_combination -h1 / 2)
  · have h1 : ((z : K) : ℂ) ^ 2 = (t : ℂ) := by
      have := congrArg (fun x : K => (x : ℂ)) hzt
      simpa using this
    have h2 : (t.natAbs : ℝ) = ‖((z : K) : ℂ)‖ ^ 2 := by
      rw [← norm_pow, h1, Complex.norm_intCast]; simp
    rw [h2]
    simp only [z, IntermediateField.coe_mul, norm_mul, mul_pow]
    congr 1
    simp

end BTwisted
