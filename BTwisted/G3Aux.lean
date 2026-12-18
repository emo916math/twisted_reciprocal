import BTwisted.G3

/-!
# Small auxiliary lemmas for the quadratic case
-/

open Polynomial

namespace BTwisted

/-- Two primitive integer polynomials that are `ℚ`-proportional agree up to sign. -/
lemma prim_eq_of_rat {f g : ℤ[X]} (hf : f.IsPrimitive) (hg : g.IsPrimitive) {r : ℚ}
    (h : toQ g = C r * toQ f) : g = f ∨ g = -f := by
  have hinj : Function.Injective (Polynomial.map (Int.castRingHom ℚ)) :=
    Polynomial.map_injective _ (RingHom.injective_int _)
  have key : C (r.den : ℤ) * g = C r.num * f := by
    apply hinj
    rw [Polynomial.map_mul, Polynomial.map_mul, map_C, map_C]
    change C _ * toQ g = C _ * toQ f
    rw [h, ← mul_assoc, ← C_mul]
    congr 2
    simp only [eq_intCast, Int.cast_natCast]
    exact Rat.den_mul_eq_num r
  have hcop : IsCoprime (r.den : ℤ) r.num :=
    Int.isCoprime_iff_gcd_eq_one.2 (by
      rw [Int.gcd_eq_natAbs, Int.natAbs_natCast]; exact r.reduced.symm)
  have hd : C (r.den : ℤ) ∣ f :=
    (hcop.map (C : ℤ →+* ℤ[X])).dvd_of_dvd_mul_left ⟨g, key.symm⟩
  have hd1 : IsUnit (r.den : ℤ) := hf _ hd
  have hden : (r.den : ℤ) = 1 := by
    rcases Int.isUnit_iff.1 hd1 with h1 | h1
    · exact h1
    · have := r.den_pos; omega
  rw [hden, C_1, one_mul] at key
  have hn1 : IsUnit r.num := hg _ ⟨f, key⟩
  rcases Int.isUnit_iff.1 hn1 with h1 | h1
  · left; rw [key, h1, C_1, one_mul]
  · right; rw [key, h1]; simp

/-- Counting through a relation with unique preimages. -/
lemma ncard_le_card_of_rel {α β : Type*} (S : Set α) (D : Finset β) (R : α → β → Prop)
    (hex : ∀ a ∈ S, ∃ d ∈ D, R a d)
    (huniq : ∀ a ∈ S, ∀ a' ∈ S, ∀ d, R a d → R a' d → a = a') : S.ncard ≤ D.card := by
  classical
  let g : S → (D : Set β) := fun a => ⟨(hex a.1 a.2).choose, (hex a.1 a.2).choose_spec.1⟩
  have hg : Function.Injective g := by
    intro a a' haa
    have e : (hex a.1 a.2).choose = (hex a'.1 a'.2).choose := congrArg Subtype.val haa
    have h1 := (hex a.1 a.2).choose_spec.2
    have h2 := (hex a'.1 a'.2).choose_spec.2
    rw [← e] at h2
    exact Subtype.ext (huniq _ a.2 _ a'.2 _ h1 h2)
  have := Nat.card_le_card_of_injective g hg
  rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq, Set.ncard_coe_finset] at this
  exact this

end BTwisted
