import BTwisted.Basic

/-!
# Polynomials with full Galois group are irreducible
-/

open Polynomial

namespace BTwisted

/-- `|Gal(p)| ≤ (deg p)!`. -/
lemma card_gal_le_factorial (p : ℚ[X]) : Nat.card p.Gal ≤ p.natDegree.factorial := by
  haveI : Fact ((p.map (algebraMap ℚ ℂ)).Splits) := ⟨IsAlgClosed.splits _⟩
  calc Nat.card p.Gal ≤ Nat.card (Equiv.Perm (p.rootSet ℂ)) :=
        Nat.card_le_card_of_injective _ (Gal.galActionHom_injective p ℂ)
    _ = (Nat.card (p.rootSet ℂ)).factorial := Nat.card_perm
    _ ≤ _ := Nat.factorial_le (by rw [Nat.card_coe_set_eq]; exact ncard_rootSet_le p ℂ)

lemma factorial_mul_factorial_lt {a c : ℕ} (ha : 1 ≤ a) (hc : 1 ≤ c) :
    a.factorial * c.factorial < (a + c).factorial := by
  have h := Nat.add_choose_mul_factorial_mul_factorial a c
  have h2 : 2 ≤ (a + c).choose a := by
    obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
    obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
    rw [show a' + 1 + (c' + 1) = (a' + c' + 1) + 1 by omega, Nat.choose_succ_succ]
    have := Nat.choose_pos (show a' ≤ a' + c' + 1 by omega)
    have := Nat.choose_pos (show a'.succ ≤ a' + c' + 1 by omega)
    omega
  have hpos : 0 < a.factorial * c.factorial := by positivity
  rw [Nat.choose_symm_add] at h2
  rw [← h, mul_assoc]
  calc a.factorial * c.factorial < 2 * (a.factorial * c.factorial) := by omega
    _ ≤ _ := Nat.mul_le_mul_right _ h2

/-- A polynomial over `ℚ` whose Galois group has order `(deg p)!` is irreducible. -/
lemma irreducible_of_card_gal {p : ℚ[X]} (hn : 1 ≤ p.natDegree)
    (hS : Nat.card p.Gal = p.natDegree.factorial) : Irreducible p := by
  have hp0 : p ≠ 0 := by rintro rfl; simp at hn
  refine ⟨fun hu => by rw [natDegree_eq_zero_of_isUnit hu] at hn; omega, ?_⟩
  intro a c hac
  by_contra hcon
  push_neg at hcon
  obtain ⟨ha, hc⟩ := hcon
  have ha0 : a ≠ 0 := by rintro rfl; rw [zero_mul] at hac; exact hp0 hac
  have hc0 : c ≠ 0 := by rintro rfl; rw [mul_zero] at hac; exact hp0 hac
  have hda : 1 ≤ a.natDegree := by
    by_contra h; apply ha
    rw [isUnit_iff_degree_eq_zero, degree_eq_natDegree ha0]; norm_cast; omega
  have hdc : 1 ≤ c.natDegree := by
    by_contra h; apply hc
    rw [isUnit_iff_degree_eq_zero, degree_eq_natDegree hc0]; norm_cast; omega
  have hdeg : p.natDegree = a.natDegree + c.natDegree := by rw [hac, natDegree_mul ha0 hc0]
  have h1 : Nat.card p.Gal ≤ Nat.card a.Gal * Nat.card c.Gal := by
    subst hac
    rw [← Nat.card_prod]
    exact Nat.card_le_card_of_injective _ (Gal.restrictProd_injective a c)
  have h2 := Nat.mul_le_mul (card_gal_le_factorial a) (card_gal_le_factorial c)
  have h3 := factorial_mul_factorial_lt hda hdc
  rw [hS, hdeg] at h1
  omega

end BTwisted
