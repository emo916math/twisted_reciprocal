import Mathlib

/-!
# Characters of symmetric groups, seen through a surjection

Let `π : G →* Perm α` be surjective.

* `char_dichotomy`: a character `χ : G →* ℤˣ` trivial on `ker π` is either trivial or `sign ∘ π`.
* `stab_char_dichotomy`: the same for a character of the stabilizer of a point `a`
  (in function form), with `Perm {x // x ≠ a}` in place of `Perm α`.

Both rest on `Equiv.Perm.eq_sign_of_surjective_hom`.
-/

open Equiv

namespace BTwisted

variable {G : Type*} [Group G] {α : Type*} [DecidableEq α] [Fintype α]

/-- A surjective-or-trivial dichotomy for characters with values in `ℤˣ`. -/
lemma units_hom_dichotomy {P : Type*} [Group P] (χ : P →* ℤˣ) :
    (∀ p, χ p = 1) ∨ Function.Surjective χ := by
  by_cases h : ∀ p, χ p = 1
  · exact Or.inl h
  · push Not at h
    obtain ⟨p, hp⟩ := h
    right
    intro u
    rcases Int.units_eq_one_or u with rfl | rfl
    · exact ⟨1, map_one χ⟩
    · exact ⟨p, (Int.units_eq_one_or (χ p)).resolve_left hp⟩

lemma char_dichotomy (π : G →* Perm α) (hπ : Function.Surjective π) (χ : G →* ℤˣ)
    (hker : ∀ σ, π σ = 1 → χ σ = 1) :
    (∀ σ, χ σ = 1) ∨ (∀ σ, χ σ = Perm.sign (π σ)) := by
  have hle : π.ker ≤ χ.ker := fun σ hσ => hker σ hσ
  set χ' : Perm α →* ℤˣ :=
    (QuotientGroup.lift π.ker χ hle).comp
      (QuotientGroup.quotientKerEquivOfSurjective π hπ).symm.toMonoidHom with hχ'
  have hfac : ∀ σ, χ σ = χ' (π σ) := by
    intro σ
    have : (QuotientGroup.quotientKerEquivOfSurjective π hπ).symm (π σ) =
        (QuotientGroup.mk σ : G ⧸ π.ker) := by
      rw [MulEquiv.symm_apply_eq]; rfl
    simp only [hχ', MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom, Function.comp_apply, this,
      QuotientGroup.lift_mk]
  rcases units_hom_dichotomy χ' with h | h
  · exact Or.inl fun σ => by rw [hfac, h]
  · have := Perm.eq_sign_of_surjective_hom h
    exact Or.inr fun σ => by rw [hfac, this]

/-- The stabilizer version: `ψ` is multiplicative on the stabilizer of `a` and trivial on
`ker π`. -/
lemma stab_char_dichotomy (π : G →* Perm α) (hπ : Function.Surjective π) (a : α)
    (ψ : G → ℤˣ) (hmul : ∀ σ τ, π σ a = a → π τ a = a → ψ (σ * τ) = ψ σ * ψ τ)
    (hker : ∀ σ, π σ = 1 → ψ σ = 1) :
    (∀ σ, π σ a = a → ψ σ = 1) ∨ (∀ σ, π σ a = a → ψ σ = Perm.sign (π σ)) := by
  classical
  -- `ψ` only depends on `π σ`
  have hdep : ∀ σ σ', π σ a = a → π σ' a = a → π σ = π σ' → ψ σ = ψ σ' := by
    intro σ σ' hσ hσ' he
    have h1 : π (σ'⁻¹ * σ) = 1 := by rw [map_mul, map_inv, he, inv_mul_cancel]
    have h2 : π σ'⁻¹ a = a := by
      rw [map_inv, Perm.inv_eq_iff_eq]; exact hσ'.symm
    have h3 : π (σ'⁻¹ * σ) a = a := by rw [h1]; rfl
    have h4 : σ = σ' * (σ'⁻¹ * σ) := by group
    rw [h4, hmul _ _ hσ' h3, hker _ h1, mul_one]
  -- the lift of `p : Perm {x // x ≠ a}`
  have hlift : ∀ p : Perm {x // x ≠ a}, ∃ σ : G, π σ = Perm.ofSubtype p :=
    fun p => hπ _
  choose L hL using hlift
  have hLa : ∀ p, π (L p) a = a := by
    intro p
    rw [hL]
    exact Perm.ofSubtype_apply_of_not_mem p (by simp)
  set ψ' : Perm {x // x ≠ a} →* ℤˣ :=
    { toFun := fun p => ψ (L p)
      map_one' := by
        apply hker
        rw [hL, map_one]
      map_mul' := by
        intro p q
        show ψ (L (p * q)) = ψ (L p) * ψ (L q)
        rw [← hmul _ _ (hLa p) (hLa q)]
        apply hdep _ _ (hLa _) (by rw [map_mul, Perm.mul_apply, hLa, hLa])
        rw [hL, map_mul, map_mul, hL, hL] } with hψ'
  -- every `σ` in the stabilizer is a lift
  have hσ : ∀ σ, (hσ : π σ a = a) →
      ψ σ = ψ' (Perm.subtypePerm (π σ) (p := fun x => x ≠ a) (fun x => by
        constructor
        · intro hx hxa; apply hx; rw [hxa, hσ]
        · intro hx hxa; apply hx; rw [← hσ] at hxa; exact (π σ).injective hxa)) := by
    intro σ hσ
    apply hdep _ _ hσ (hLa _)
    rw [hL, Perm.ofSubtype_subtypePerm]
    intro x hx hxa
    apply hx; rw [hxa, hσ]
  rcases units_hom_dichotomy ψ' with h | h
  · exact Or.inl fun σ hs => by rw [hσ σ hs, h]
  · have hs := Perm.eq_sign_of_surjective_hom h
    refine Or.inr fun σ hs' => ?_
    rw [hσ σ hs', hs, Perm.sign_subtypePerm]
    intro x hx hxa
    apply hx; rw [hxa, hs']

end BTwisted
