import Mathlib

/-!
# Multiquadratic Kummer theory (elementary form)

Let `L/K` be a field extension and `sᵢ ∈ L` (`i ∈ ι`) nonzero elements with `sᵢ² ∈ K`.

* `kummer_mem`: if `y² ∈ K` and `y ∈ K(sᵢ : i ∈ T)`, then `y · ∏_{i ∈ U} sᵢ ∈ K` for some
  `U ⊆ T`.
* `kummer_finrank`: if no product `∏_{i ∈ U} sᵢ` over a nonempty `U ⊆ T` lies in `K`, then
  `[K(sᵢ : i ∈ T) : K] = 2^{#T}`.
-/

open Polynomial IntermediateField Module

namespace BTwisted

variable {K L : Type*} [Field K] [Field L] [CharZero L] [Algebra K L]

omit [CharZero L] in
/-- Every element of `F(x)` with `x² ∈ F` has the form `u + v x` with `u, v ∈ F`. -/
lemma exists_lin_of_mem_adjoin_sq (F : IntermediateField K L) {x : L} (hx : x ^ 2 ∈ F) {y : L}
    (hy : y ∈ adjoin F {x}) : ∃ u ∈ F, ∃ v ∈ F, y = u + v * x := by
  have hint : IsIntegral F x := by
    refine ⟨X ^ 2 - C ⟨x ^ 2, hx⟩, monic_X_pow_sub_C _ two_ne_zero, ?_⟩
    simp
  rw [← mem_toSubalgebra, adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic,
    Algebra.adjoin_singleton_eq_range_aeval] at hy
  obtain ⟨r, rfl⟩ := hy
  induction r using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨u₁, hu₁, v₁, hv₁, e₁⟩ := hp
    obtain ⟨u₂, hu₂, v₂, hv₂, e₂⟩ := hq
    refine ⟨u₁ + u₂, add_mem hu₁ hu₂, v₁ + v₂, add_mem hv₁ hv₂, ?_⟩
    rw [map_add, e₁, e₂]; ring
  | monomial k c =>
    induction k with
    | zero => exact ⟨(c : L), c.2, 0, zero_mem _, by simp⟩
    | succ k ih =>
      obtain ⟨u, hu, v, hv, e⟩ := ih
      refine ⟨v * x ^ 2, mul_mem hv hx, u, hu, ?_⟩
      have : (aeval x).toRingHom (monomial (k + 1) c) =
          (aeval x).toRingHom (monomial k c) * x := by
        simp [pow_succ, mul_assoc]
      rw [this, e]; ring

variable {ι : Type*} [DecidableEq ι]

lemma kummer_mem (s : ι → L) (hs : ∀ i, s i ^ 2 ∈ (⊥ : IntermediateField K L))
    (hs0 : ∀ i, s i ≠ 0) (T : Finset ι) :
    ∀ y : L, y ^ 2 ∈ (⊥ : IntermediateField K L) → y ∈ adjoin K (s '' T) →
      ∃ U ⊆ T, y * ∏ i ∈ U, s i ∈ (⊥ : IntermediateField K L) := by
  induction T using Finset.induction_on with
  | empty =>
    intro y _ hy
    refine ⟨∅, subset_rfl, ?_⟩
    simpa using hy
  | insert a T haT ih =>
    intro y hy2 hy
    set F := adjoin K (s '' T)
    have hKF : ∀ z, z ∈ (⊥ : IntermediateField K L) → z ∈ F := fun z hz => by
      obtain ⟨c, rfl⟩ := hz; exact IntermediateField.algebraMap_mem F c
    have hset : s '' ↑(insert a T) = s '' ↑T ∪ {s a} := by
      rw [Finset.coe_insert, Set.image_insert_eq, Set.union_singleton]
    rw [hset, ← adjoin_adjoin_left] at hy
    have hy' : y ∈ adjoin F {s a} := hy
    obtain ⟨u, hu, v, hv, rfl⟩ := exists_lin_of_mem_adjoin_sq F (hKF _ (hs a)) hy'
    -- in `F`, the case analysis
    by_cases haF : s a ∈ F
    · obtain ⟨U, hU, h⟩ := ih (u + v * s a) hy2 (add_mem hu (mul_mem hv haF))
      exact ⟨U, hU.trans (Finset.subset_insert _ _), h⟩
    have huv : u * v = 0 := by
      by_contra h0
      apply haF
      have h2 : 2 * (u * v) * s a = (u + v * s a) ^ 2 - u ^ 2 - v ^ 2 * s a ^ 2 := by ring
      have hmem : 2 * (u * v) * s a ∈ F := by
        rw [h2]
        exact sub_mem (sub_mem (hKF _ hy2) (pow_mem hu 2)) (mul_mem (pow_mem hv 2) (hKF _ (hs a)))
      have h2uv : 2 * (u * v) ≠ 0 := mul_ne_zero two_ne_zero h0
      have : s a = (2 * (u * v))⁻¹ * (2 * (u * v) * s a) := by rw [← mul_assoc, inv_mul_cancel₀ h2uv, one_mul]
      rw [this]
      exact mul_mem (inv_mem (mul_mem (ofNat_mem F 2) (mul_mem hu hv))) hmem
    rcases mul_eq_zero.1 huv with hu0 | hv0
    · -- `y = v sₐ`
      subst hu0
      have hδ : s a ^ 2 ≠ 0 := pow_ne_zero 2 (hs0 a)
      have hv2 : v ^ 2 ∈ (⊥ : IntermediateField K L) := by
        have : v ^ 2 = (0 + v * s a) ^ 2 / s a ^ 2 := by rw [zero_add, mul_pow, mul_div_assoc, div_self hδ, mul_one]
        rw [this]; exact div_mem hy2 (hs a)
      obtain ⟨U, hU, h⟩ := ih v hv2 hv
      refine ⟨insert a U, Finset.insert_subset_insert a hU, ?_⟩
      have haU : a ∉ U := fun h => haT (hU h)
      rw [Finset.prod_insert haU]
      have : (0 + v * s a) * (s a * ∏ i ∈ U, s i) = s a ^ 2 * (v * ∏ i ∈ U, s i) := by ring
      rw [this]
      exact mul_mem (hs a) h
    · subst hv0
      obtain ⟨U, hU, h⟩ := ih u (by simpa using hy2) hu
      exact ⟨U, hU.trans (Finset.subset_insert _ _), by simpa using h⟩

lemma kummer_finrank (s : ι → L) (hs : ∀ i, s i ^ 2 ∈ (⊥ : IntermediateField K L))
    (hs0 : ∀ i, s i ≠ 0) (T : Finset ι)
    (hind : ∀ U ⊆ T, U.Nonempty → ∏ i ∈ U, s i ∉ (⊥ : IntermediateField K L)) :
    finrank K (adjoin K (s '' T)) = 2 ^ T.card := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert a T haT ih =>
    set F := adjoin K (s '' T)
    have hKF : ∀ z, z ∈ (⊥ : IntermediateField K L) → z ∈ F := fun z hz => by
      obtain ⟨c, rfl⟩ := hz; exact IntermediateField.algebraMap_mem F c
    have hset : s '' ↑(insert a T) = s '' ↑T ∪ {s a} := by
      rw [Finset.coe_insert, Set.image_insert_eq, Set.union_singleton]
    have ih' := ih fun U hU hne => hind U (hU.trans (Finset.subset_insert _ _)) hne
    -- `sₐ ∉ F`
    have haF : s a ∉ F := by
      intro h
      obtain ⟨U, hU, hmem⟩ := kummer_mem s hs hs0 T (s a) (hs a) h
      have haU : a ∉ U := fun h => haT (hU h)
      apply hind (insert a U) (Finset.insert_subset_insert a hU) (Finset.insert_nonempty _ _)
      rw [Finset.prod_insert haU]; exact hmem
    have hint : IsIntegral F (s a) := by
      refine ⟨X ^ 2 - C ⟨s a ^ 2, hKF _ (hs a)⟩, monic_X_pow_sub_C _ two_ne_zero, ?_⟩
      simp
    have hdeg : finrank F (adjoin F {s a}) = 2 := by
      have hle : finrank F (adjoin F {s a}) ≤ 2 := by
        rw [adjoin.finrank hint]
        have hd := minpoly.dvd F (s a) (p := X ^ 2 - C ⟨s a ^ 2, hKF _ (hs a)⟩) (by simp)
        exact (natDegree_le_of_dvd hd (X_pow_sub_C_ne_zero two_pos _)).trans
          (natDegree_X_pow_sub_C (n := 2) (a := (⟨s a ^ 2, hKF _ (hs a)⟩ : F))).le
      have hne1 : finrank F (adjoin F {s a}) ≠ 1 := by
        rw [Ne, IntermediateField.finrank_eq_one_iff, adjoin_simple_eq_bot_iff, mem_bot]
        rintro ⟨c, hc⟩
        exact haF (hc ▸ c.2)
      have hpos : 0 < finrank F (adjoin F {s a}) := by
        have := adjoin.finiteDimensional hint
        exact finrank_pos
      omega
    rw [hset, ← adjoin_adjoin_left, Finset.card_insert_of_notMem haT, pow_succ, ← ih', ← hdeg]
    have := adjoin.finiteDimensional hint
    have hFree1 : Module.Free F (adjoin F {s a}) := Module.Free.of_divisionRing F _
    have hFree2 : Module.Free K F := Module.Free.of_divisionRing K F
    rw [Module.finrank_mul_finrank]; rfl

end BTwisted
