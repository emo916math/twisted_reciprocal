import BTwisted.G3Units

/-!
# Section 5: normalizing the content of `h` (class group)
-/

open Polynomial NumberField
open scoped nonZeroDivisors

namespace BTwisted

variable {K : IntermediateField ℚ ℂ} [NumberField K]

/-- The lattice of an ideal of `𝓞 K`, inside `K`. -/
noncomputable def Lat (J : Ideal (𝓞 K)) : Submodule (𝓞 K) K :=
  Submodule.map (Algebra.linearMap (𝓞 K) K) J

lemma mem_Lat {J : Ideal (𝓞 K)} {x : K} : x ∈ Lat J ↔ ∃ j ∈ J, (j : K) = x := by
  simp [Lat, Submodule.mem_map]

/-- A fixed representative of an ideal class. -/
noncomputable def classRep (X : ClassGroup (𝓞 K)) : (Ideal (𝓞 K))⁰ :=
  (ClassGroup.mk0_surjective X).choose

lemma mk0_classRep (X : ClassGroup (𝓞 K)) : ClassGroup.mk0 (classRep X) = X :=
  (ClassGroup.mk0_surjective X).choose_spec

lemma span_mul_image (c : K) (S : Set K) :
    Submodule.span (𝓞 K) ((c * ·) '' S) =
      Submodule.map (LinearMap.mulLeft (𝓞 K) c) (Submodule.span (𝓞 K) S) := by
  rw [← Submodule.span_image]; rfl

/-- **Class normalization**: a nonzero finitely generated `𝓞`-submodule of `K` is, after
rescaling, the lattice of a fixed class representative. -/
theorem class_normalize (S : Set K) (hS : S.Finite) {s₀ : K} (hs₀ : s₀ ∈ S) (hs₀' : s₀ ≠ 0) :
    ∃ (X : ClassGroup (𝓞 K)) (μ : K), μ ≠ 0 ∧
      Submodule.span (𝓞 K) ((μ * ·) '' S) = Lat (classRep X : Ideal (𝓞 K)) := by
  classical
  obtain ⟨⟨d, hd⟩, hdS⟩ := IsLocalization.exist_integer_multiples_of_finset (𝓞 K)⁰ hS.toFinset
  have hd0 : (d : K) ≠ 0 := by
    have : d ≠ 0 := nonZeroDivisors.ne_zero hd
    exact_mod_cast this
  set U : Set K := ((d : K) * ·) '' S
  have hU : ∀ u ∈ U, ∃ a : 𝓞 K, (a : K) = u := by
    rintro _ ⟨s, hs, rfl⟩
    obtain ⟨a, ha⟩ := hdS s (hS.mem_toFinset.2 hs)
    refine ⟨a, ?_⟩
    change algebraMap (𝓞 K) K a = _
    rw [ha, Algebra.smul_def]
  set 𝔞 : Ideal (𝓞 K) := Ideal.span {a | (a : K) ∈ U}
  have hLat𝔞 : Lat 𝔞 = Submodule.span (𝓞 K) U := by
    rw [Lat, Submodule.map_span]
    congr 1
    ext u
    constructor
    · rintro ⟨a, ha, rfl⟩; exact ha
    · intro hu
      obtain ⟨a, rfl⟩ := hU u hu
      exact ⟨a, hu, rfl⟩
  have h𝔞0 : 𝔞 ≠ ⊥ := by
    obtain ⟨a, ha⟩ := hU _ ⟨s₀, hs₀, rfl⟩
    intro h
    have : a ∈ 𝔞 := Ideal.subset_span (by simp only [Set.mem_setOf_eq, ha]; exact ⟨s₀, hs₀, rfl⟩)
    rw [h, Ideal.mem_bot] at this
    subst this
    simp only [map_zero] at ha
    exact mul_ne_zero hd0 hs₀' ha.symm
  have h𝔞mem : 𝔞 ∈ (Ideal (𝓞 K))⁰ := mem_nonZeroDivisors_of_ne_zero h𝔞0
  set X := ClassGroup.mk0 ⟨𝔞, h𝔞mem⟩
  obtain ⟨x, y, hx, hy, hxy⟩ := ClassGroup.mk0_eq_mk0_iff.1
    ((mk0_classRep X).trans rfl : ClassGroup.mk0 (classRep X) = ClassGroup.mk0 ⟨𝔞, h𝔞mem⟩)
  set J : Ideal (𝓞 K) := (classRep X : Ideal (𝓞 K))
  have hxK : (x : K) ≠ 0 := by exact_mod_cast hx
  have hyK : (y : K) ≠ 0 := by exact_mod_cast hy
  refine ⟨X, (y : K) / x * d, by positivity, ?_⟩
  have himg : ((((y : K) / x * d) * ·) '' S) = (((y : K) / x) * ·) '' U := by
    rw [Set.image_image]; congr 1; funext s; ring
  rw [himg, span_mul_image, ← hLat𝔞]
  ext z
  rw [Submodule.mem_map, mem_Lat]
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨a, ha, rfl⟩ := mem_Lat.1 hw
    have : y * a ∈ Ideal.span {x} * J := by
      rw [hxy]; exact Ideal.mem_span_singleton_mul.2 ⟨a, ha, rfl⟩
    obtain ⟨j, hj, hj'⟩ := Ideal.mem_span_singleton_mul.1 this
    refine ⟨j, hj, ?_⟩
    have := congrArg (fun t : 𝓞 K => (t : K)) hj'
    simp only [map_mul] at this
    simp only [LinearMap.mulLeft_apply]
    field_simp
    push_cast at this ⊢
    linear_combination this
  · rintro ⟨j, hj, rfl⟩
    have : x * j ∈ Ideal.span {y} * 𝔞 := by
      rw [← hxy]; exact Ideal.mem_span_singleton_mul.2 ⟨j, hj, rfl⟩
    obtain ⟨a, ha, ha'⟩ := Ideal.mem_span_singleton_mul.1 this
    refine ⟨a, mem_Lat.2 ⟨a, ha, rfl⟩, ?_⟩
    have := congrArg (fun t : 𝓞 K => (t : K)) ha'
    simp only [map_mul] at this
    simp only [LinearMap.mulLeft_apply]
    field_simp
    push_cast at this ⊢
    linear_combination this

/-- `ℤ`-generators of the lattice of a nonzero ideal. -/
lemma lat_gens (hK : Module.finrank ℚ K = 2) (σ : K ≃ₐ[ℚ] K)
    (hfix : ∀ x : K, σ x = x → ∃ q : ℚ, x = algebraMap ℚ K q) {J : Ideal (𝓞 K)} (hJ : J ≠ ⊥) :
    ∃ e₁ e₂ : K, (∀ x, x ∈ Lat J ↔ ∃ z : Fin 2 → ℤ, x = latPt e₁ e₂ z) ∧
      e₁ * σ e₂ - e₂ * σ e₁ ≠ 0 := by
  classical
  have hJ0 : (J : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 := by
    rwa [Ne, FractionalIdeal.coeIdeal_eq_zero]
  set I := Units.mk0 _ hJ0
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex ℤ (I : FractionalIdeal (𝓞 K)⁰ K)) = 2 := by
    rw [← hK, Module.finrank_eq_card_basis (basisOfFractionalIdeal K I)]
  obtain ⟨e₁, e₂, he, hδ⟩ := two_gens hcard (basisOfFractionalIdeal K I) σ hfix
  refine ⟨e₁, e₂, fun x => ?_, hδ⟩
  rw [← he, mem_span_basisOfFractionalIdeal, mem_Lat]
  simp only [I, Units.val_mk0, SetLike.mem_coe, FractionalIdeal.mem_coeIdeal]

end BTwisted
