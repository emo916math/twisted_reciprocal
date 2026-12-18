import BTwisted.GalAux

/-!
# `Sₙ`-fields are primitive

If `K = ℚ(α)` with `α` a root of an irreducible `q` of degree `n` whose Galois group has order
`n!`, then every `γ ∈ K \ ℚ` generates `K`. (The point stabilizer `S_{n-1}` is maximal in `Sₙ`.)
-/

open Polynomial

namespace BTwisted

section Prim

variable {q : ℚ[X]}

/-- The action of `Gal(q)` on the complex roots, read through the embedding of the splitting
field. -/
lemma gal_smul_mapRoots [Fact ((q.map (algebraMap ℚ ℂ)).Splits)] (g : q.Gal)
    (x : q.rootSet q.SplittingField) :
    ((g • Gal.mapRoots q ℂ x : q.rootSet ℂ) : ℂ) =
      IsScalarTower.toAlgHom ℚ q.SplittingField ℂ (g x) := by
  rw [show Gal.mapRoots q ℂ x = Gal.rootsEquivRootsAux q ℂ x from rfl, Gal.smul_def,
    Equiv.symm_apply_apply]
  rfl

/-- With full Galois group, any two roots `b, b'` different from a root `a` can be exchanged
by an automorphism fixing `a`. -/
lemma exists_gal_fix_move (hq : q.Separable) (hS : Nat.card q.Gal = q.natDegree.factorial)
    {a b b' : q.SplittingField} (ha : a ∈ q.rootSet q.SplittingField)
    (hb : b ∈ q.rootSet q.SplittingField) (hb' : b' ∈ q.rootSet q.SplittingField)
    (hab : a ≠ b) (hab' : a ≠ b') :
    ∃ τ : q.SplittingField ≃ₐ[ℚ] q.SplittingField, τ a = a ∧ τ b = b' := by
  classical
  haveI : Fact ((q.map (algebraMap ℚ ℂ)).Splits) := ⟨IsAlgClosed.splits _⟩
  have hcard : Nat.card (q.rootSet ℂ) = q.natDegree := by
    rw [Nat.card_eq_fintype_card]
    exact card_rootSet_eq_natDegree hq (IsAlgClosed.splits _)
  have hbij : Function.Bijective (Gal.galActionHom q ℂ) := by
    refine (Nat.bijective_iff_injective_and_card _).2 ⟨Gal.galActionHom_injective q ℂ, ?_⟩
    rw [hS, Nat.card_perm, hcard]
  set ψ := IsScalarTower.toAlgHom ℚ q.SplittingField ℂ
  let A := Gal.mapRoots q ℂ ⟨a, ha⟩
  let B := Gal.mapRoots q ℂ ⟨b, hb⟩
  let B' := Gal.mapRoots q ℂ ⟨b', hb'⟩
  have hinj := (Gal.mapRoots_bijective q ℂ).1
  have hAB : A ≠ B := fun h => hab (congrArg Subtype.val (hinj h))
  have hAB' : A ≠ B' := fun h => hab' (congrArg Subtype.val (hinj h))
  obtain ⟨τ, hτ⟩ := hbij.2 (Equiv.swap B B')
  refine ⟨τ, ?_, ?_⟩
  · have h1 : τ • A = A := by
      change Gal.galActionHom q ℂ τ A = A
      rw [hτ, Equiv.swap_apply_of_ne_of_ne hAB hAB']
    have h2 := congrArg Subtype.val h1
    rw [gal_smul_mapRoots] at h2
    exact ψ.injective h2
  · have h1 : τ • B = B' := by
      change Gal.galActionHom q ℂ τ B = B'
      rw [hτ, Equiv.swap_apply_left]
    have h2 := congrArg Subtype.val h1
    rw [gal_smul_mapRoots] at h2
    exact ψ.injective h2

/-- An automorphism fixing `a` fixes `ℚ(a)` pointwise. -/
lemma gal_fix_adjoin {E : Type*} [Field E] [Algebra ℚ E] (τ : E ≃ₐ[ℚ] E) {a c : E}
    (ha : IsIntegral ℚ a) (hτ : τ a = a) (hc : c ∈ IntermediateField.adjoin ℚ {a}) : τ c = c := by
  have hc' : c ∈ (IntermediateField.adjoin ℚ {a}).toSubalgebra := hc
  rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic ha.isAlgebraic] at hc'
  have hle : Algebra.adjoin ℚ {a} ≤ AlgHom.equalizer (τ : E →ₐ[ℚ] E) (AlgHom.id ℚ E) := by
    rw [Algebra.adjoin_le_iff, Set.singleton_subset_iff]
    exact hτ
  exact hle hc'

/-- **Primitivity in the splitting field.** -/
lemma mem_adjoin_of_full_gal (hq : q.Separable) (hS : Nat.card q.Gal = q.natDegree.factorial)
    {a c : q.SplittingField} (ha : a ∈ q.rootSet q.SplittingField)
    (hc : c ∈ IntermediateField.adjoin ℚ {a}) (hcQ : c ∉ (⊥ : IntermediateField ℚ q.SplittingField)) :
    a ∈ IntermediateField.adjoin ℚ {c} := by
  classical
  have : IsGalois ℚ q.SplittingField := IsGalois.of_separable_splitting_field hq
  have haI : IsIntegral ℚ a := .of_finite ℚ a
  rw [← IsGalois.fixedField_fixingSubgroup (IntermediateField.adjoin ℚ {c}),
    IntermediateField.mem_fixedField_iff]
  intro σ hσ
  have hσc : σ c = c := hσ ⟨c, IntermediateField.mem_adjoin_simple_self ℚ c⟩
  by_contra hne
  -- every automorphism fixes `c`, contradiction
  apply hcQ
  rw [← IsGalois.fixedField_top (F := ℚ) (E := q.SplittingField), IntermediateField.mem_fixedField_iff]
  intro h _
  have hroot : ∀ g : q.SplittingField ≃ₐ[ℚ] q.SplittingField, g a ∈ q.rootSet q.SplittingField := fun g => by
    rw [mem_rootSet] at ha ⊢
    refine ⟨ha.1, ?_⟩
    rw [show g a = (g : q.SplittingField →ₐ[ℚ] q.SplittingField) a from rfl,
      Polynomial.aeval_algHom_apply, ha.2, map_zero]
  by_cases hha : h a = a
  · exact gal_fix_adjoin h haI hha hc
  · obtain ⟨τ, hτa, hτb⟩ := exists_gal_fix_move hq hS ha (hroot σ) (hroot h) (Ne.symm hne)
      (Ne.symm hha)
    -- `ρ = τσ` sends `a ↦ h a` and fixes `c`
    have hρc : (τ * σ) c = c := by
      change τ (σ c) = c
      rw [hσc]; exact gal_fix_adjoin τ haI hτa hc
    have hfix : (h⁻¹ * (τ * σ)) a = a := by
      simp only [AlgEquiv.mul_apply, hτb, AlgEquiv.aut_inv, AlgEquiv.symm_apply_apply]
    have := gal_fix_adjoin _ haI hfix hc
    simp only [AlgEquiv.mul_apply, AlgEquiv.aut_inv] at this hρc
    rw [hρc] at this
    calc h c = h (h.symm c) := by rw [this]
      _ = c := h.apply_symm_apply c

end Prim

/-- **`Sₙ`-fields are primitive**: every element of `K \ ℚ` generates `K`. -/
theorem IsSnField.adjoin_eq {n : ℕ} {K : IntermediateField ℚ ℂ} (hK : IsSnField n K) {γ : ℂ}
    (hγ : γ ∈ K) (hγQ : γ ∉ (⊥ : IntermediateField ℚ ℂ)) : IntermediateField.adjoin ℚ {γ} = K := by
  obtain ⟨α, q, rfl, hirr, hroot, hdeg, hcard⟩ := hK
  have hq : q.Separable := hirr.separable
  haveI : Fact ((q.map (algebraMap ℚ ℂ)).Splits) := ⟨IsAlgClosed.splits _⟩
  set ψ := IsScalarTower.toAlgHom ℚ q.SplittingField ℂ
  have hαR : α ∈ q.rootSet ℂ := (mem_rootSet).2 ⟨hirr.ne_zero, hroot⟩
  obtain ⟨⟨aL, haL⟩, haLe⟩ := (Gal.mapRoots_bijective q ℂ).2 ⟨α, hαR⟩
  have hα : ψ aL = α := congrArg Subtype.val haLe
  have hmap : ∀ x : q.SplittingField, IntermediateField.adjoin ℚ {ψ x} =
      (IntermediateField.adjoin ℚ {x}).map ψ := fun x => by
    rw [IntermediateField.adjoin_map, Set.image_singleton]
  rw [← hα, hmap] at hγ
  obtain ⟨cL, hcL, rfl⟩ := hγ
  have hcQ : cL ∉ (⊥ : IntermediateField ℚ q.SplittingField) := by
    intro h
    apply hγQ
    rw [IntermediateField.mem_bot] at h ⊢
    obtain ⟨r, rfl⟩ := h
    exact ⟨r, (ψ.commutes r).symm⟩
  have key := mem_adjoin_of_full_gal hq (by rw [hcard, hdeg]) haL hcL hcQ
  have e1 := hmap cL
  have e2 := hmap aL
  rw [hα] at e2
  apply le_antisymm
  · rw [IntermediateField.adjoin_simple_le_iff, e2]
    exact ⟨cL, hcL, rfl⟩
  · rw [IntermediateField.adjoin_simple_le_iff]
    convert (show ψ aL ∈ IntermediateField.adjoin ℚ {ψ cL} from e1 ▸ ⟨aL, key, rfl⟩) using 1 <;> first | rfl | exact hα.symm

end BTwisted
