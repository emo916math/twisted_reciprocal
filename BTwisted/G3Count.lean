import BTwisted.G3CPrime

/-!
# Section 5: normalized data for the quadratic case
-/

open Polynomial NumberField

namespace BTwisted

variable {K : IntermediateField ℚ ℂ}

/-- The coefficients `θ₀, …, θₙ`. -/
noncomputable def coeffSet (n : ℕ) (h : K[X]) : Set K :=
  ↑((Finset.range (n + 1)).image h.coeff)

/-- The relations between a primitive `f₀` and `(h, c', q₀)`. -/
def QRel (n : ℕ) (b : ℤ) (σ : K ≃ₐ[ℚ] K) (f₀ : ℤ[X]) (h : K[X]) (c' : K) (q₀ : ℚ) : Prop :=
  h.natDegree = n ∧ hstar n (b : K) h = C c' * h.map (σ : K →+* K) ∧
    (¬ ∀ i j, h.coeff i * σ (h.coeff j) = σ (h.coeff i) * h.coeff j) ∧
    (toQ f₀).map (algebraMap ℚ K) = C (algebraMap ℚ K q₀) * (h * h.map (σ : K →+* K))

lemma QRel.rescale {n : ℕ} {b : ℤ} {σ : K ≃ₐ[ℚ] K} {f₀ : ℤ[X]} {h : K[X]} {c' : K} {q₀ : ℚ}
    (H : QRel n b σ f₀ h c' q₀) {l : K} (hl : l ≠ 0) {r : ℚ}
    (hr : l * σ l = algebraMap ℚ K r) :
    QRel n b σ f₀ (C l * h) (c' * l / σ l) (q₀ / r) := by
  obtain ⟨hdeg, hc', hnc, hf⟩ := H
  have hσl : σ l ≠ 0 := by rwa [_root_.map_ne_zero]
  have hr0 : (algebraMap ℚ K r) ≠ 0 := by rw [← hr]; exact mul_ne_zero hl hσl
  refine ⟨by rw [natDegree_C_mul hl, hdeg], ?_, ?_, ?_⟩
  · rw [hstar_C_mul, hc', Polynomial.map_mul, map_C]
    simp only [← mul_assoc, ← C_mul]
    congr 2
    field_simp
    rfl
  · intro hall
    apply hnc
    intro i j
    have := hall i j
    simp only [coeff_C_mul, map_mul] at this
    have h2 : (l * σ l) * (h.coeff i * σ (h.coeff j)) = (l * σ l) * (σ (h.coeff i) * h.coeff j) := by
      linear_combination this
    exact mul_left_cancel₀ (mul_ne_zero hl hσl) h2
  · rw [hf, Polynomial.map_mul, map_C, map_div₀, ← hr]
    have : C (algebraMap ℚ K q₀) = C (algebraMap ℚ K q₀ / (l * σ l)) * (C l * C (σ l)) := by
      rw [← C_mul, ← C_mul]; congr 1; field_simp
    rw [this]
    have e : (σ : K →+* K) l = σ l := rfl
    rw [e]; ring

lemma coeffSet_C_mul (n : ℕ) (l : K) (h : K[X]) :
    coeffSet n (C l * h) = (l * ·) '' coeffSet n h := by
  simp [coeffSet, Finset.coe_image, Set.image_image, coeff_C_mul]

lemma coeff_mem_coeffSet {n : ℕ} (h : K[X]) {i : ℕ} (hi : i ≤ n) : h.coeff i ∈ coeffSet n h := by
  simp only [coeffSet, Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio]
  exact ⟨i, by omega, rfl⟩

lemma mem_coeffSet {n : ℕ} {h : K[X]} {x : K} : x ∈ coeffSet n h ↔ ∃ i ≤ n, h.coeff i = x := by
  simp only [coeffSet, Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio]
  constructor
  · rintro ⟨i, hi, rfl⟩; exact ⟨i, by omega, rfl⟩
  · rintro ⟨i, hi, rfl⟩; exact ⟨i, by omega, rfl⟩

variable [NumberField K]

/-- `σ` on `𝓞 K`. -/
noncomputable def σO (σ : K ≃ₐ[ℚ] K) (a : 𝓞 K) : 𝓞 K :=
  ⟨σ (a : K), (a.2).map ((σ : K →ₐ[ℚ] K).restrictScalars ℤ)⟩

lemma coe_σO (σ : K ≃ₐ[ℚ] K) (a : 𝓞 K) : ((σO σ a : 𝓞 K) : K) = σ (a : K) := rfl

lemma intpow_mul_mem {L : Submodule (𝓞 K) K} {x : K} (hx : x ∈ L) (b : ℤ) (k : ℕ) :
    (b : K) ^ k * x ∈ L := by
  have := L.smul_mem ((b : 𝓞 K) ^ k) hx
  rwa [Algebra.smul_def, map_pow, map_intCast] at this

lemma ring_smul_mem {L : Submodule (𝓞 K) K} {x : K} (hx : x ∈ L) (a : 𝓞 K) : (a : K) * x ∈ L := by
  have := L.smul_mem a hx
  rwa [Algebra.smul_def] at this

/-- `c'` is valid for the lattice `Λ = 𝓞-span(θ)`. -/
lemma valid_of_span (σ : K ≃ₐ[ℚ] K) (hσσ : ∀ x : K, σ (σ x) = x) {n : ℕ} {b : ℤ} {h : K[X]}
    {c' : K} (hc' : hstar n (b : K) h = C c' * h.map (σ : K →+* K)) {J : Ideal (𝓞 K)}
    {e₁ e₂ : K} (hgen : ∀ x, x ∈ Lat J ↔ ∃ z : Fin 2 → ℤ, x = latPt e₁ e₂ z)
    (hspan : Submodule.span (𝓞 K) (coeffSet n h) = Lat J) :
    Valid σ e₁ e₂ (b ^ n).natAbs c' := by
  have hθ : ∀ i ≤ n, h.coeff i ∈ Lat J := fun i hi =>
    hspan ▸ Submodule.subset_span (coeff_mem_coeffSet h hi)
  have hσb : σ (b : K) = b := map_intCast _ _
  constructor
  · intro z
    have hx : latPt e₁ e₂ z ∈ Submodule.span (𝓞 K) (coeffSet n h) := by
      rw [hspan, hgen]; exact ⟨z, rfl⟩
    have key : ∀ x ∈ Submodule.span (𝓞 K) (coeffSet n h), c' * σ x ∈ Lat J := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨i, hi, rfl⟩ := mem_coeffSet.1 hx
        have := coeff_rel (σ := σ) hc' (i := n - i) (by omega)
        rw [Nat.sub_sub_self hi] at this
        rw [← this, mul_comm]
        exact intpow_mul_mem (hθ _ (by omega)) b _
      | zero => simp
      | add x y _ _ hx hy => rw [map_add, mul_add]; exact add_mem hx hy
      | smul a x _ hx =>
        rw [Algebra.smul_def, map_mul]
        have e : c' * (σ (algebraMap (𝓞 K) K a) * σ x) = ((σO σ a : 𝓞 K) : K) * (c' * σ x) := by
          rw [coe_σO]; ring
        rw [e]; exact ring_smul_mem hx _
    obtain ⟨w, hw⟩ := (hgen _).1 (key _ hx)
    exact ⟨w, hw⟩
  · intro z
    have hx : latPt e₁ e₂ z ∈ Submodule.span (𝓞 K) (coeffSet n h) := by
      rw [hspan, hgen]; exact ⟨z, rfl⟩
    have key : ∀ x ∈ Submodule.span (𝓞 K) (coeffSet n h), ∃ y ∈ Lat J, (b : K) ^ n * x = c' * σ y := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨i, hi, rfl⟩ := mem_coeffSet.1 hx
        refine ⟨(b : K) ^ (n - i) * h.coeff (n - i), intpow_mul_mem (hθ _ (by omega)) b _, ?_⟩
        rw [map_mul, map_pow, hσb]
        have := coeff_rel (σ := σ) hc' hi
        rw [← pow_sub_mul_pow (b : K) hi]
        linear_combination ((b : K) ^ (n - i)) * this
      | zero => exact ⟨0, zero_mem _, by simp⟩
      | add x y _ _ hx hy =>
        obtain ⟨y₁, hy₁, e₁⟩ := hx
        obtain ⟨y₂, hy₂, e₂⟩ := hy
        exact ⟨y₁ + y₂, add_mem hy₁ hy₂, by rw [map_add, mul_add, mul_add, e₁, e₂]⟩
      | smul a x _ hx =>
        obtain ⟨y, hy, e⟩ := hx
        refine ⟨((σO σ a : 𝓞 K) : K) * y, ring_smul_mem hy _, ?_⟩
        rw [Algebra.smul_def, map_mul, coe_σO, hσσ]
        linear_combination (algebraMap (𝓞 K) K a) * e
    obtain ⟨y, hy, hye⟩ := key _ hx
    obtain ⟨w, rfl⟩ := (hgen y).1 hy
    rcases Int.natAbs_eq (b ^ n) with hB | hB
    · refine ⟨w, ?_⟩
      have : ((b ^ n).natAbs : K) = (b : K) ^ n := by
        rw [← Int.cast_natCast, ← hB]; push_cast; ring
      rw [this, hye]
    · refine ⟨-w, ?_⟩
      have : ((b ^ n).natAbs : K) = -(b : K) ^ n := by
        rw [← Int.cast_natCast, show ((b ^ n).natAbs : ℤ) = -(b ^ n) by omega]; push_cast; ring
      have hneg : latPt e₁ e₂ (-w) = -latPt e₁ e₂ w := by simp [latPt]; ring
      rw [this, hneg, map_neg, neg_mul, hye]; ring
  
lemma classRep_ne_bot (X : ClassGroup (𝓞 K)) : (classRep X : Ideal (𝓞 K)) ≠ ⊥ := by
  rw [← Submodule.zero_eq_bot]; exact nonZeroDivisors.ne_zero (classRep X).2

lemma exists_gens (hK : Module.finrank ℚ K = 2) (σ : K ≃ₐ[ℚ] K)
    (hfix : ∀ x : K, σ x = x → ∃ q : ℚ, x = algebraMap ℚ K q) (X : ClassGroup (𝓞 K)) :
    ∃ p : K × K, (∀ x, x ∈ Lat (classRep X : Ideal (𝓞 K)) ↔ ∃ z : Fin 2 → ℤ, x = latPt p.1 p.2 z) ∧
      p.1 * σ p.2 - p.2 * σ p.1 ≠ 0 := by
  obtain ⟨e₁, e₂, h1, h2⟩ := lat_gens hK σ hfix (classRep_ne_bot X)
  exact ⟨(e₁, e₂), h1, h2⟩

/-- Chosen `ℤ`-generators of the class representatives. -/
noncomputable def gens (hK : Module.finrank ℚ K = 2) (σ : K ≃ₐ[ℚ] K)
    (hfix : ∀ x : K, σ x = x → ∃ q : ℚ, x = algebraMap ℚ K q) (X : ClassGroup (𝓞 K)) : K × K :=
  (exists_gens hK σ hfix X).choose

lemma unit_mul_inv (ε : (𝓞 K)ˣ) : ((ε : 𝓞 K) : K) * (((ε⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) = 1 := by
  rw [← map_mul]; simp

lemma unit_map_eq (ε : (𝓞 K)ˣ) (L : Submodule (𝓞 K) K) :
    Submodule.map (LinearMap.mulLeft (𝓞 K) ((ε : 𝓞 K) : K)) L = L := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩; exact ring_smul_mem hy _
  · intro hx
    refine ⟨(((ε⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) * x, ring_smul_mem hx _, ?_⟩
    simp only [LinearMap.mulLeft_apply, ← mul_assoc, unit_mul_inv, one_mul]

/-- **Normalization** of `(h, c', q₀)`. -/
theorem normalize_data (hK : Module.finrank ℚ K = 2) (σ : K ≃ₐ[ℚ] K)
    (hfix : ∀ x : K, σ x = x → ∃ q : ℚ, x = algebraMap ℚ K q) (hσσ : ∀ x : K, σ (σ x) = x)
    {n : ℕ} {b : ℤ} (hb : b ≠ 0) (hn : 1 ≤ n) {η : (𝓞 K)ˣ}
    (hη : ∀ u : (𝓞 K)ˣ, ∃ ζ ∈ Units.torsion K, ∃ k : ℤ, u = ζ * η ^ k)
    {f₀ : ℤ[X]} {h : K[X]} {c' : K} {q₀ : ℚ} (H : QRel n b σ f₀ h c' q₀) :
    ∃ (X : ClassGroup (𝓞 K)) (h' : K[X]) (c'' : K) (q₀' : ℚ), QRel n b σ f₀ h' c'' q₀' ∧
      Submodule.span (𝓞 K) (coeffSet n h') = Lat (classRep X : Ideal (𝓞 K)) ∧
      c'' ∈ cands σ (gens hK σ hfix X).1 (gens hK σ hfix X).2 (b ^ n).natAbs η := by
  have hh0 : h ≠ 0 := by rintro rfl; have := H.1; simp at this; omega
  have hθn : h.coeff n ≠ 0 := by
    rw [← H.1]; exact leadingCoeff_ne_zero.2 hh0
  obtain ⟨X, μ, hμ, hspan⟩ := class_normalize (coeffSet n h) (Finset.finite_toSet _)
    (coeff_mem_coeffSet h le_rfl) hθn
  obtain ⟨r, hr⟩ := hfix (μ * σ μ) (by rw [map_mul, hσσ, mul_comm])
  have H1 := H.rescale hμ hr
  have hspan1 : Submodule.span (𝓞 K) (coeffSet n (C μ * h)) = Lat (classRep X : Ideal (𝓞 K)) := by
    rw [coeffSet_C_mul]; exact hspan
  obtain ⟨hgen, hδ⟩ := (exists_gens hK σ hfix X).choose_spec
  have hV := valid_of_span σ hσσ H1.2.1 hgen hspan1
  have he₁ : (gens hK σ hfix X).1 ≠ 0 := by
    intro h0; apply hδ; simp only [gens] at h0; rw [h0]; simp
  have hB : 0 < (b ^ n).natAbs := Int.natAbs_pos.2 (pow_ne_zero _ hb)
  obtain ⟨ε, hε⟩ := normalize_unit σ _ _ _ hfix hσσ hB he₁ hη hV
  set ē : K := ((ε : 𝓞 K) : K)
  have hē : ē ≠ 0 := by
    intro h0; have := unit_mul_inv ε; rw [show ((ε : 𝓞 K) : K) = ē from rfl, h0, zero_mul] at this
    exact zero_ne_one this
  have hr2 : ∃ r2 : ℚ, ē * σ ē = algebraMap ℚ K r2 := by
    rcases norm_unit σ hfix hσσ ε with h1 | h1
    · exact ⟨1, by rw [h1, map_one]⟩
    · exact ⟨-1, by rw [h1, map_neg, map_one]⟩
  obtain ⟨r2, hr2⟩ := hr2
  have H2 := H1.rescale hē hr2
  refine ⟨X, _, _, _, H2, ?_, hε⟩
  rw [coeffSet_C_mul, span_mul_image, hspan1, unit_map_eq]

end BTwisted
