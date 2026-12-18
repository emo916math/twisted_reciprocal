import BTwisted.ABOAbstract
import BTwisted.Literature
import BTwisted.Galois

/-!
# Producing the `G₃` factorization

From coherent square roots `tᵢ` of `δᵢ = βᵢ² - 4b` (output of `caseB`), the roots
`yᵢ = (βᵢ + tᵢ)/2` of `X² - βᵢX + b` form a set permuted by an index-`≤ 2` subgroup, so
`h = ∏ (X - yᵢ)` has coefficients in a field `K` of degree `≤ 2`, and
`f = c · h(x) · xⁿ h(b/x)`. We transport the result to a subfield of `ℂ` (`G3Factorization`).
-/

open Polynomial IntermediateField Module Finset

namespace BTwisted

set_option linter.unusedSectionVars false

/-- `∑_{i ≤ n} hᵢ bⁱ X^{n-i} = ∏ⱼ (b - yⱼ X)` for `h = ∏ⱼ (X - yⱼ)`. -/
lemma sum_reverse_eq_prod {L : Type*} [Field L] [Infinite L] {n : ℕ} (y : Fin n → L) (b : L) :
    ∑ i ∈ range (n + 1), C ((∏ j, (X - C (y j))).coeff i * b ^ i) * X ^ (n - i) =
      ∏ j, (C b - C (y j) * X) := by
  set h := ∏ j, (X - C (y j)) with hh
  have hdeg : h.natDegree < n + 1 := by
    rw [hh, natDegree_prod _ _ (fun j _ => X_sub_C_ne_zero (y j))]
    simp
  apply eq_of_infinite_eval_eq
  apply Set.Infinite.mono (s := {x : L | x ≠ 0})
  · intro x hx
    simp only [Set.mem_ofPred_eq] at hx ⊢
    rw [eval_finsetSum, eval_prod]
    simp only [eval_mul, eval_C, eval_pow, eval_X, eval_sub]
    have e1 : ∑ i ∈ range (n + 1), h.coeff i * b ^ i * x ^ (n - i) =
        x ^ n * ∑ i ∈ range (n + 1), h.coeff i * (b / x) ^ i := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      have hin : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      rw [div_pow, ← pow_sub_mul_pow x hin]
      field_simp
    rw [e1, ← eval_eq_sum_range' hdeg, hh, eval_prod]
    simp only [eval_sub, eval_X, eval_C]
    have hxn : x ^ n = ∏ _j : Fin n, x := by simp
    rw [hxn, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro j _
    field_simp
  · exact (Set.finite_singleton (0 : L)).infinite_compl

/-- Transport of a factorization over a subfield of `L` to a subfield of `ℂ`. -/
lemma g3Fact_of_field {L : Type*} [Field L] [Algebra ℚ L] (φ : L →ₐ[ℚ] ℂ) {n : ℕ} {b : ℤ}
    {f : ℤ[X]} (K : IntermediateField ℚ L) (hK0 : 0 < finrank ℚ K) (hK2 : finrank ℚ K ≤ 2)
    (c : K) (h : K[X]) (hh : h.natDegree = n)
    (heq : (toQ f).map (algebraMap ℚ K) =
      C c * h * ∑ i ∈ range (n + 1), C (h.coeff i * (b : K) ^ i) * X ^ (n - i)) :
    G3Factorization n b f := by
  set K' := K.map φ
  let f0 : K →+* K' :=
    { toFun := fun x => ⟨φ x, (IntermediateField.mem_map _).2 ⟨x, x.2, rfl⟩⟩
      map_one' := by ext; simp
      map_mul' := by intro x y; ext; simp
      map_zero' := by ext; simp
      map_add' := by intro x y; ext; simp }
  have hbij : Function.Bijective f0 := by
    constructor
    · intro x y h
      apply Subtype.ext
      exact φ.injective (congrArg Subtype.val h)
    · rintro ⟨y, hy⟩
      obtain ⟨x, hx, rfl⟩ := (IntermediateField.mem_map _).1 hy
      exact ⟨⟨x, hx⟩, rfl⟩
  set e : K ≃+* K' := RingEquiv.ofBijective f0 hbij
  let e' : K ≃ₗ[ℚ] K' :=
    { e.toAddEquiv with
      map_smul' := fun q x => by
        simp only [RingHom.id_apply]
        exact map_rat_smul e.toAddEquiv q x }
  have hfin : finrank ℚ K' = finrank ℚ K := e'.finrank_eq.symm
  refine ⟨K', by rwa [hfin], by rwa [hfin], e c, h.map (e : K →+* K'), ?_, ?_⟩
  · rw [natDegree_map_eq_of_injective e.injective, hh]
  · have hcomp : (e : K →+* K').comp (algebraMap ℚ K) = algebraMap ℚ K' :=
      RingHom.ext_rat _ _
    have := congrArg (Polynomial.map (e : K →+* K')) heq
    rw [Polynomial.map_map, hcomp] at this
    rw [this, Polynomial.map_mul, Polynomial.map_mul, map_C, Polynomial.map_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [Polynomial.map_mul, Polynomial.map_pow, map_C, map_X, map_mul, map_pow, map_intCast,
      coeff_map]

section InL

variable {L : Type*} [Field L] [CharZero L] [Algebra ℚ L] [FiniteDimensional ℚ L] [IsGalois ℚ L]

/-- The degree of `ℚ(z)` is at most `2` when `z²` is rational. -/
lemma finrank_adjoin_sq_le {z : L} (hz : z ^ 2 ∈ (⊥ : IntermediateField ℚ L)) :
    0 < finrank ℚ ℚ⟮z⟯ ∧ finrank ℚ ℚ⟮z⟯ ≤ 2 := by
  obtain ⟨r, hr⟩ := hz
  have hr' : algebraMap ℚ L r = z ^ 2 := hr
  have hroot : aeval z (X ^ 2 - C r) = 0 := by simp [hr']
  have hint : IsIntegral ℚ z := ⟨X ^ 2 - C r, monic_X_pow_sub_C r two_ne_zero, by simpa using hroot⟩
  have := adjoin.finiteDimensional hint
  refine ⟨finrank_pos, ?_⟩
  rw [adjoin.finrank hint]
  exact (natDegree_le_of_dvd (minpoly.dvd ℚ z hroot) (X_pow_sub_C_ne_zero two_pos r)).trans
    (natDegree_X_pow_sub_C (n := 2) (a := r)).le

variable {n : ℕ} {π : (L ≃ₐ[ℚ] L) →* Equiv.Perm (Fin n)} {β : Fin n → L}

lemma g3_in_L (hβ : ∀ σ i, σ (β i) = β (π σ i)) {b : ℤ} (hb : (b : L) ≠ 0) {t : Fin n → L}
    (ht : ∀ i, t i ^ 2 = dl β b i) {z : L} (hz : z ^ 2 ∈ (⊥ : IntermediateField ℚ L))
    (hzt : ∀ σ : L ≃ₐ[ℚ] L, σ z = z → ∀ i, σ (t i) = t (π σ i)) {f : ℤ[X]} (lc : ℚ)
    (hf : (toQ f).map (algebraMap ℚ L) = C (algebraMap ℚ L lc) * ∏ i, quadF (b : L) (β i)) :
    ∃ K : IntermediateField ℚ L, 0 < finrank ℚ K ∧ finrank ℚ K ≤ 2 ∧
      ∃ (c : K) (h : K[X]), h.natDegree = n ∧ (toQ f).map (algebraMap ℚ K) =
        C c * h * ∑ i ∈ range (n + 1), C (h.coeff i * (b : K) ^ i) * X ^ (n - i) := by
  classical
  set y : Fin n → L := fun i => (β i + t i) / 2 with hydef
  have hy : ∀ i, y i * (β i - y i) = b := by
    intro i
    have := ht i
    simp only [dl] at this
    simp only [hydef]
    linear_combination (-1 / 4 : L) * this
  have hy0 : ∀ i, y i ≠ 0 := fun i h0 => hb (by rw [← hy i, h0, zero_mul])
  have hσy : ∀ σ : L ≃ₐ[ℚ] L, σ z = z → ∀ i, σ (y i) = y (π σ i) := by
    intro σ hσ i
    simp only [hydef, map_div₀, map_add, map_ofNat, hβ, hzt σ hσ]
  set hL : L[X] := ∏ i, (X - C (y i)) with hhL
  set K := ℚ⟮z⟯
  obtain ⟨hK0, hK2⟩ := finrank_adjoin_sq_le hz
  -- the coefficients of `hL` lie in `K`
  have hcoeff : ∀ k, hL.coeff k ∈ K := by
    intro k
    rw [← IsGalois.fixedField_fixingSubgroup K, mem_fixedField_iff]
    intro σ hσ
    have hσz : σ z = z := (mem_fixingSubgroup_iff K σ).1 hσ z (mem_adjoin_simple_self ℚ z)
    have hmap : hL.map (σ : L →+* L) = hL := by
      rw [hhL, Polynomial.map_prod]
      simp only [Polynomial.map_sub, map_X, map_C, RingHom.coe_coe, hσy σ hσz]
      exact Equiv.prod_comp (π σ) (fun i => X - C (y i))
    calc σ (hL.coeff k) = (hL.map (σ : L →+* L)).coeff k := by rw [coeff_map]; rfl
      _ = hL.coeff k := by rw [hmap]
  have hlift : hL ∈ lifts (algebraMap K L) := by
    rw [lifts_iff_coeff_lifts]
    intro k
    exact ⟨⟨hL.coeff k, hcoeff k⟩, rfl⟩
  obtain ⟨hK, hKmap⟩ := hlift
  replace hKmap : hK.map (algebraMap K L) = hL := hKmap
  have hinj : Function.Injective (algebraMap K L) := (algebraMap K L).injective
  have hdegL : hL.natDegree = n := by
    rw [hhL, natDegree_prod _ _ (fun j _ => X_sub_C_ne_zero (y j))]
    simp
  have hdegK : hK.natDegree = n := by
    rw [← natDegree_map_eq_of_injective hinj, hKmap, hdegL]
  have h0L : hL.coeff 0 = ∏ i, (-y i) := by
    rw [coeff_zero_eq_eval_zero, hhL, eval_prod]
    simp
  have h0ne : hL.coeff 0 ≠ 0 := by
    rw [h0L]; exact Finset.prod_ne_zero_iff.2 fun i _ => neg_ne_zero.2 (hy0 i)
  refine ⟨K, hK0, hK2, algebraMap ℚ K lc / hK.coeff 0, hK, hdegK, ?_⟩
  apply map_injective (algebraMap K L) hinj
  rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq, hf]
  have hsum : (∑ i ∈ range (n + 1), C (hK.coeff i * (b : K) ^ i) * X ^ (n - i)).map
      (algebraMap K L) = ∑ i ∈ range (n + 1), C (hL.coeff i * (b : L) ^ i) * X ^ (n - i) := by
    rw [Polynomial.map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Polynomial.map_mul, Polynomial.map_pow, map_C, map_X, map_mul, map_pow, map_intCast,
      ← coeff_map, hKmap]
  have hc : algebraMap K L (algebraMap ℚ K lc / hK.coeff 0) = algebraMap ℚ L lc / hL.coeff 0 := by
    rw [map_div₀, ← IsScalarTower.algebraMap_apply, ← coeff_map, hKmap]
  rw [Polynomial.map_mul, Polynomial.map_mul, hsum, map_C, hc, hKmap]
  rw [hhL, sum_reverse_eq_prod, ← hhL]
  have hfac : ∀ i, C (b : L) - C (y i) * X = C (-y i) * (X - C (β i - y i)) := by
    intro i
    rw [← hy i, C_mul, C_neg, C_sub]; ring
  have hquad : ∀ i, quadF (b : L) (β i) = (X - C (y i)) * (X - C (β i - y i)) := by
    intro i
    rw [quadF, ← hy i, C_mul, C_sub]; ring
  simp_rw [hfac, hquad]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, ← map_prod, ← h0L, ← hhL]
  have : C (algebraMap ℚ L lc / hL.coeff 0) * C (hL.coeff 0) = C (algebraMap ℚ L lc) := by
    rw [← C_mul, div_mul_cancel₀ _ h0ne]
  rw [← this]; ring

end InL

end BTwisted
