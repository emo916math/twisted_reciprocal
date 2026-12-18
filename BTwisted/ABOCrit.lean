import BTwisted.ABOG3
import BTwisted.ABOKummer
import BTwisted.GalAux

/-!
# The Galois criterion of Anderson–Bertelli–O'Dorney (formerly an axiom)

[ABO_RecipPolys, Theorem 3.4, Lemma 3.8, §6.2], in the twisted form of Proposition 2.2 and
Lemma 2.4 of the paper: if `G_g = Sₙ` and the separable `b`-reciprocal polynomial
`f = xⁿ g(x + b/x)` has Galois group smaller than `S₂ ≀ Sₙ`, then `ν_b(g)` is a square, or
`ν_b(g) disc g` is a square, or `n` is odd and `f` factors as in `G3Factorization`.

Proof. Work in the splitting field `L` of `f`. The roots `βᵢ` of `g` lie in `L` and are permuted
by `Gal(L/ℚ)` through a surjection `π` onto `Sₙ`; let `E = ℚ(β)` and `sᵢ = √(βᵢ² - 4b) ∈ L`, so
`L = E(s₁, …, sₙ)`. Since `[L : E] < 2ⁿ`, Kummer theory (`kummer_finrank`) gives a nonempty
product `∏_{i ∈ S} sᵢ ∈ E`; by `step_pairs`, `D = ∏ sᵢ ∈ E` or every `sᵢ sⱼ ∈ E`. In the first
case `(lc(g) D)² = ν_b(g)` and `caseA` concludes with the discriminant formula
`disc g = lc(g)^{2n-2} V²`. In the second case (`n` odd, otherwise `D ∈ E`), `caseB` and
`g3_in_L` produce the factorization.
-/

open Polynomial IntermediateField Module Finset

namespace BTwisted

set_option linter.unusedSectionVars false

lemma toQ_map_eq {L : Type*} [Field L] [Algebra ℚ L] (f : ℤ[X]) :
    (toQ f).map (algebraMap ℚ L) = f.map (Int.castRingHom L) := by
  rw [toQ, Polynomial.map_map]
  congr 1
  exact RingHom.ext_int _ _

lemma eval_tau_of_ne_zero {F : Type*} [Field F] {n : ℕ} (b : F) {g : F[X]} (hg : g.natDegree ≤ n)
    {x : F} (hx : x ≠ 0) : (tau n b g).eval x = x ^ n * g.eval (x + b / x) := by
  rw [tau, eval_finsetSum, eval_eq_sum_range' (Nat.lt_succ_of_le hg), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hin : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  simp only [eval_mul, eval_C, eval_pow, eval_X, eval_add]
  have : x + b / x = (x ^ 2 + b) / x := by field_simp
  rw [this, div_pow, ← pow_sub_mul_pow x hin]
  field_simp

lemma eval_tau_zero {F : Type*} [Field F] (n : ℕ) (b : F) (g : F[X]) :
    (tau n b g).eval 0 = g.coeff n * b ^ n := by
  rw [tau, eval_finsetSum, Finset.sum_eq_single n]
  · simp
  · intro i hi hin
    have : n - i ≠ 0 := by
      have := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi); omega
    simp [zero_pow this]
  · intro h; exact absurd (Finset.mem_range.2 (Nat.lt_succ_self n)) h

/-- **The Galois criterion** ([ABO, Theorem 3.4, Lemma 3.8, §6.2]; Proposition 2.2 and
Lemma 2.4 of the paper). -/
theorem abo_criterion (n : ℕ) (hn : 2 ≤ n) (b : ℤ) (hb : b ≠ 0) (g : ℤ[X]) (hg : g.natDegree = n)
    (hS : Nat.card (toQ g).Gal = n.factorial) (hsep : (toQ (tau n b g)).Separable)
    (hexc : Nat.card (toQ (tau n b g)).Gal ≠ 2 ^ n * n.factorial) :
    IsSquare (nu n b g) ∨ IsSquare (nu n b g * g.discr) ∨
      (Odd n ∧ G3Factorization n b (tau n b g)) := by
  classical
  have hn1 : 1 ≤ n := by omega
  set p := toQ (tau n b g) with hp
  set L := p.SplittingField
  have hGal : IsGalois ℚ L := IsGalois.of_separable_splitting_field hsep
  have : Algebra.IsAlgebraic ℚ L := Algebra.IsAlgebraic.of_finite ℚ L
  have hgQdeg : (toQ g).natDegree = n := by
    rw [toQ, natDegree_map_eq_of_injective (RingHom.injective_int _), hg]
  have hg0 : g ≠ 0 := by rintro rfl; simp at hg; omega
  have hgQ0 : toQ g ≠ 0 := by intro h; rw [h] at hgQdeg; simp at hgQdeg; omega
  have hirr : Irreducible (toQ g) :=
    irreducible_of_card_gal (by omega) (by rw [hgQdeg]; exact hS)
  have hsepg : (toQ g).Separable := separable_of_card_gal hn1 hgQdeg hS
  have hlcZ : g.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hg0
  set lcL : L := (g.leadingCoeff : L) with hlcL
  have hlcL0 : lcL ≠ 0 := by rw [hlcL]; exact_mod_cast hlcZ
  set gL := g.map (Int.castRingHom L) with hgL
  have hgLq : (toQ g).map (algebraMap ℚ L) = gL := toQ_map_eq g
  have hpL : p.map (algebraMap ℚ L) = tau n (b : L) gL := by
    change (toQ (tau n b g)).map (algebraMap ℚ L) = _
    rw [toQ_map_eq, tau_map, eq_intCast]
  have hpsplit : (p.map (algebraMap ℚ L)).Splits := SplittingField.splits p
  have hgLdeg : gL.natDegree = n := by
    rw [hgL, natDegree_map_eq_of_injective (RingHom.injective_int _), hg]
  have hgL0 : gL ≠ 0 := by intro h; rw [h] at hgLdeg; simp at hgLdeg; omega
  have hpLdeg : (tau n (b : L) gL).natDegree = 2 * n := by
    rw [natDegree_tau _ hgLdeg.le hgL0, hgLdeg]; ring
  have hpL0 : p.map (algebraMap ℚ L) ≠ 0 := by
    rw [hpL]; intro h; rw [h] at hpLdeg; simp at hpLdeg; omega
  have hgLlc : gL.coeff n = lcL := by
    rw [hgL, coeff_map, ← hg, eq_intCast, hlcL]; rfl
  -- a root of `f` in `L`, and a root of `g`
  obtain ⟨x, hx⟩ := hpsplit.exists_eval_eq_zero (by
    rw [degree_eq_natDegree hpL0, hpL, hpLdeg]; norm_cast; omega)
  rw [hpL] at hx
  have hx0 : x ≠ 0 := by
    intro h
    rw [h, eval_tau_zero, hgLlc] at hx
    exact mul_ne_zero hlcL0 (pow_ne_zero _ (by exact_mod_cast hb)) hx
  have hβ0 : gL.eval (x + b / x) = 0 := by
    rw [eval_tau_of_ne_zero _ hgLdeg.le hx0] at hx
    exact (mul_eq_zero.1 hx).resolve_left (pow_ne_zero _ hx0)
  -- `g` splits in `L`
  have hgsplit : ((toQ g).map (algebraMap ℚ L)).Splits := by
    have haev : aeval (x + b / x) (toQ g) = 0 := by
      rw [aeval_def, eval₂_eq_eval_map, hgLq]; exact hβ0
    have hint : IsIntegral ℚ (x + b / x) := Algebra.IsIntegral.isIntegral _
    have hdvd : toQ g ∣ minpoly ℚ (x + b / x) :=
      (minpoly.irreducible hint).dvd_symm hirr (minpoly.dvd ℚ _ haev)
    exact (Normal.splits inferInstance (x + b / x)).of_dvd
      (Polynomial.map_ne_zero (minpoly.ne_zero hint)) (Polynomial.map_dvd _ hdvd)
  -- the roots `β`
  set T : Finset L := ((toQ g).aroots L).toFinset with hT
  have hmemT : ∀ y, y ∈ T ↔ aeval y (toQ g) = 0 := by
    intro y; simp [hT, hgQ0]
  have hnodup : ((toQ g).aroots L).Nodup := nodup_roots hsepg.map
  have hTcard : T.card = n := by
    rw [hT, Multiset.toFinset_card_of_nodup hnodup, aroots, ← hgsplit.natDegree_eq_card_roots,
      natDegree_map, hgQdeg]
  set eT : T ≃ Fin n := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hTcard])
  set β : Fin n → L := fun i => (eT.symm i : L) with hβdef
  have hβinj : Function.Injective β := fun i j h => eT.symm.injective (Subtype.ext h)
  have hβT : ∀ i, β i ∈ T := fun i => (eT.symm i).2
  have hTβ : ∀ y ∈ T, ∃ i, β i = y := fun y hy => ⟨eT ⟨y, hy⟩, by simp [hβdef]⟩
  have hgfac : gL = C lcL * ∏ i, (X - C (β i)) := by
    have h1 := hgsplit.eq_prod_roots
    rw [hgLq] at h1
    rw [h1]
    congr 1
    · congr 1
      rw [hgL, leadingCoeff_map_of_injective (RingHom.injective_int _)]; rfl
    · have hr : gL.roots = T.val := by
        rw [hT, Multiset.toFinset_val, hnodup.dedup, aroots, hgLq]
      rw [hr, ← Finset.prod_eq_multiset_prod, ← Finset.prod_coe_sort T]
      exact (Equiv.prod_comp eT.symm (fun y : T => X - C (y : L))).symm
  -- the action of `Gal(L/ℚ)` on the `βᵢ`
  have hσT : ∀ (σ : L ≃ₐ[ℚ] L) i, σ (β i) ∈ T := by
    intro σ i
    rw [hmemT, show σ (β i) = (σ : L →ₐ[ℚ] L) (β i) from rfl, aeval_algHom_apply,
      (hmemT _).1 (hβT i), map_zero]
  set πf : (L ≃ₐ[ℚ] L) → Fin n → Fin n := fun σ i => eT ⟨σ (β i), hσT σ i⟩ with hπfdef
  have hπf : ∀ σ i, β (πf σ i) = σ (β i) := by intro σ i; simp [hπfdef, hβdef]
  let π : (L ≃ₐ[ℚ] L) →* Equiv.Perm (Fin n) :=
    { toFun := fun σ =>
        { toFun := πf σ
          invFun := πf σ⁻¹
          left_inv := fun i => hβinj (by
            rw [hπf, hπf, AlgEquiv.aut_inv, AlgEquiv.symm_apply_apply])
          right_inv := fun i => hβinj (by
            rw [hπf, hπf, AlgEquiv.aut_inv, AlgEquiv.apply_symm_apply]) }
      map_one' := Equiv.ext fun i => hβinj (by
        show β (πf 1 i) = β i
        rw [hπf]; rfl)
      map_mul' := fun σ τ => Equiv.ext fun i => hβinj (by
        show β (πf (σ * τ) i) = β (πf σ (πf τ i))
        rw [hπf, hπf, hπf, AlgEquiv.mul_apply]) }
  have hβ : ∀ σ i, σ (β i) = β (π σ i) := fun σ i => (hπf σ i).symm
  -- `E = ℚ(β)` and the surjectivity of `π`
  set E : IntermediateField ℚ L := adjoin ℚ (Set.range β) with hEdef
  have hrange : Set.range β = (toQ g).rootSet L := by
    ext y
    rw [rootSet_def, Finset.mem_coe, ← hT]
    constructor
    · rintro ⟨i, rfl⟩; exact hβT i
    · intro hy; exact hTβ y hy
  have hEfin : finrank ℚ E = n.factorial := by
    have := adjoin_rootSet_isSplittingField hgsplit
    rw [hEdef, hrange, (IsSplittingField.algEquiv _ (toQ g)).toLinearEquiv.finrank_eq,
      ← Gal.card_of_separable hsepg, hS]
  have hker : ∀ σ, π σ = 1 ↔ σ ∈ E.fixingSubgroup := by
    intro σ
    constructor
    · intro h1
      rw [IntermediateField.mem_fixingSubgroup_iff]
      have hle : E ≤ fixedField (Subgroup.zpowers σ) := by
        rw [hEdef, adjoin_le_iff]
        rintro _ ⟨i, rfl⟩
        rw [SetLike.mem_coe, mem_fixedField_iff]
        intro m hm
        obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hm
        rw [hβ, map_zpow, h1, one_zpow]; rfl
      intro y hy
      exact (mem_fixedField_iff _ _).1 (hle hy) σ (Subgroup.mem_zpowers σ)
    · intro h1
      refine Equiv.ext fun i => hβinj ?_
      have := (IntermediateField.mem_fixingSubgroup_iff E σ).1 h1 (β i) (subset_adjoin ℚ _ ⟨i, rfl⟩)
      rw [← hβ, this]; rfl
  have hkerEq : π.ker = E.fixingSubgroup := by
    ext σ; rw [MonoidHom.mem_ker]; exact hker σ
  have hFree1 : Module.Free ℚ E := Module.Free.of_divisionRing ℚ E
  have hFree2 : Module.Free E L := Module.Free.of_divisionRing E L
  have htower : finrank ℚ E * finrank E L = finrank ℚ L := Module.finrank_mul_finrank ℚ E L
  have hπsurj : Function.Surjective π := by
    have h1 : Nat.card (L ≃ₐ[ℚ] L) = finrank ℚ L := IsGalois.card_aut_eq_finrank ℚ L
    have h2 : Nat.card E.fixingSubgroup = finrank E L := IsGalois.card_fixingSubgroup_eq_finrank E
    have h4 := Subgroup.card_eq_card_quotient_mul_card_subgroup π.ker
    have h5 : Nat.card ((L ≃ₐ[ℚ] L) ⧸ π.ker) = Nat.card π.range :=
      Nat.card_congr (QuotientGroup.quotientKerEquivRange π).toEquiv
    rw [h5, hkerEq, h2, h1, ← htower, hEfin] at h4
    have hpos : 0 < finrank E L := finrank_pos
    have h6 : Nat.card π.range = n.factorial := (Nat.eq_of_mul_eq_mul_right hpos h4).symm
    have h7 : π.range = ⊤ := (Subgroup.card_eq_iff_eq_top _).1 (by
      rw [h6, Nat.card_perm, Nat.card_eq_fintype_card, Fintype.card_fin])
    exact MonoidHom.range_eq_top.1 h7
  -- `f` over `L`
  have hpfac : p.map (algebraMap ℚ L) = C lcL * ∏ i, quadF (b : L) (β i) := by
    rw [hpL, hgfac, tau_C_mul]
    congr 1
    have := tau_prod_X_sub_C (b : L) ((univ : Finset (Fin n)).val.map β)
    rw [Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin,
      Multiset.map_map, Multiset.map_map] at this
    exact this
  -- the square roots `sᵢ`
  have hquadroot : ∀ i, ∃ y : L, y ^ 2 - β i * y + b = 0 := by
    intro i
    have hdvd : quadF (b : L) (β i) ∣ p.map (algebraMap ℚ L) := by
      rw [hpfac]
      exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) _
    have hsp := hpsplit.of_dvd hpL0 hdvd
    obtain ⟨y, hy⟩ := hsp.exists_eval_eq_zero (by
      rw [degree_eq_natDegree (quadF_monic _ _).ne_zero, quadF_natDegree]; decide)
    exact ⟨y, by simpa [quadF] using hy⟩
  choose yq hyq using hquadroot
  set s : Fin n → L := fun i => 2 * yq i - β i with hsdef
  have hs : ∀ i, s i ^ 2 = dl β b i := fun i => by
    simp only [hsdef, dl]; linear_combination 4 * hyq i
  -- `ν = lc² ∏ δᵢ`
  have hnu : (nu n b g : L) = lcL ^ 2 * ∏ i, dl β b i := by
    let φ : L →ₐ[ℚ] ℂ := IsAlgClosed.lift
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (b : ℂ) two_pos
    have hG : g.map (Int.castRingHom ℂ) = C (g.leadingCoeff : ℂ) * ∏ i, (X - C (φ (β i))) := by
      have := congrArg (Polynomial.map (φ : L →+* ℂ)) hgfac
      rw [hgL, Polynomial.map_map, RingHom.ext_int ((φ : L →+* ℂ).comp (Int.castRingHom L))
        (Int.castRingHom ℂ)] at this
      rw [this, Polynomial.map_mul, map_C, Polynomial.map_prod]
      simp [hlcL]
    have key := nu_eq_eval_mul_eval hg.le hr
    rw [hG] at key
    simp only [eval_mul, eval_C, eval_prod, eval_sub, eval_X] at key
    apply φ.injective
    rw [map_intCast, key, map_mul, map_pow, map_prod, hlcL, map_intCast]
    simp only [dl, map_sub, map_pow, map_mul, map_ofNat, map_intCast]
    rw [← hr]
    have : ∀ i, (2 * r - φ (β i)) * (2 * -r - φ (β i)) = φ (β i) ^ 2 - 4 * r ^ 2 := fun i => by
      ring
    calc _ = (g.leadingCoeff : ℂ) ^ 2 *
          ∏ i, ((2 * r - φ (β i)) * (2 * -r - φ (β i))) := by
          rw [Finset.prod_mul_distrib]; ring
      _ = _ := by simp_rw [this]; rfl
  have hnu0 : nu n b g ≠ 0 := nu_ne_zero_of_separable hb hg hsep
  have hdl0 : ∀ i, dl β b i ≠ 0 := by
    intro i h0
    apply hnu0
    have : (nu n b g : L) = 0 := by
      rw [hnu, Finset.prod_eq_zero (Finset.mem_univ i) h0, mul_zero]
    exact_mod_cast this
  have hs0 : ∀ i, s i ≠ 0 := fun i h0 => hdl0 i (by rw [← hs, h0]; ring)
  -- Kummer theory over `E`
  have hkum : ∃ U : Finset (Fin n), U.Nonempty ∧ InE π (∏ i ∈ U, s i) := by
    by_contra hcon
    push Not at hcon
    have hβE : ∀ i, β i ∈ E := fun i => subset_adjoin ℚ _ ⟨i, rfl⟩
    have hsE : ∀ i, s i ^ 2 ∈ (⊥ : IntermediateField E L) := by
      intro i
      rw [hs, mem_bot]
      have hmem : dl β b i ∈ E := by
        simp only [dl]
        exact sub_mem (pow_mem (hβE i) 2) (mul_mem (ofNat_mem E 4) (intCast_mem E b))
      exact ⟨⟨_, hmem⟩, rfl⟩
    have hind : ∀ U ⊆ (univ : Finset (Fin n)), U.Nonempty →
        ∏ i ∈ U, s i ∉ (⊥ : IntermediateField E L) := by
      intro U _ hU hmem
      apply hcon U hU
      rw [mem_bot] at hmem
      obtain ⟨e, he⟩ := hmem
      intro κ hκ
      rw [← he]
      exact (IntermediateField.mem_fixingSubgroup_iff E κ).1 ((hker κ).1 hκ) _ e.2
    have hdeg := kummer_finrank (K := E) s hsE hs0 univ hind
    have hβS : ∀ i, β i ∈ adjoin E (s '' ↑(univ : Finset (Fin n))) := fun i =>
      IntermediateField.algebraMap_mem (adjoin E _) (⟨β i, hβE i⟩ : E)
    have hsS : ∀ i, s i ∈ adjoin E (s '' ↑(univ : Finset (Fin n))) := fun i =>
      subset_adjoin E _ ⟨i, Finset.mem_coe.2 (Finset.mem_univ i), rfl⟩
    have htop : adjoin E (s '' ↑(univ : Finset (Fin n))) = ⊤ := by
      rw [eq_top_iff]
      intro z _
      have hgen : Algebra.adjoin ℚ (p.rootSet L) = ⊤ := IsSplittingField.adjoin_rootSet L p
      have hle : Algebra.adjoin ℚ (p.rootSet L) ≤
          ((adjoin E (s '' ↑(univ : Finset (Fin n)))).restrictScalars ℚ).toSubalgebra := by
        rw [Algebra.adjoin_le_iff]
        intro w hw
        rw [mem_rootSet] at hw
        have h0 : eval w (p.map (algebraMap ℚ L)) = 0 := by
          rw [eval_map_algebraMap]; exact hw.2
        rw [hpfac, eval_mul, eval_C, eval_prod, mul_eq_zero, Finset.prod_eq_zero_iff] at h0
        rcases h0 with h0 | ⟨i, _, hi⟩
        · exact absurd h0 hlcL0
        have hfact : (w - yq i) * (w - (β i - yq i)) = 0 := by
          simp only [quadF, eval_add, eval_sub, eval_pow, eval_X, eval_mul, eval_C] at hi
          linear_combination hi - hyq i
        have hyqmem : yq i ∈ adjoin E (s '' ↑(univ : Finset (Fin n))) := by
          have e : yq i = (s i + β i) / 2 := by simp only [hsdef]; ring
          rw [e]
          exact div_mem (add_mem (hsS i) (hβS i)) (ofNat_mem _ 2)
        show w ∈ adjoin E (s '' ↑(univ : Finset (Fin n)))
        rcases mul_eq_zero.1 hfact with h | h
        · rw [sub_eq_zero.1 h]; exact hyqmem
        · rw [sub_eq_zero.1 h]; exact sub_mem (hβS i) hyqmem
      exact hle (hgen ▸ Algebra.mem_top)
    rw [htop, IntermediateField.finrank_top', Finset.card_univ, Fintype.card_fin] at hdeg
    apply hexc
    rw [Gal.card_of_separable hsep, ← htower, hEfin, hdeg, mul_comm]
  obtain ⟨U, hU, hUE⟩ := hkum
  have hcases : InE π (∏ i, s i) ∨ (Odd n ∧ ∀ i j, InE π (s i * s j)) := by
    rcases step_pairs hβ hs hs0 hπsurj U hU hUE with h | h
    · exact Or.inl h
    · rcases Nat.even_or_odd n with he | ho
      · exact Or.inl (InE_prod_of_pairs_even hβ hs hs0 he h)
      · exact Or.inr ⟨ho, h⟩
  rcases hcases with hD | ⟨hodd, hpairs⟩
  · -- Case A: `G_f ⊆ G₁` or `G₂`
    set w := lcL * ∏ i, s i with hwdef
    have hw2 : w ^ 2 = (nu n b g : L) := by
      rw [hnu, hwdef, mul_pow, ← Finset.prod_pow]
      simp_rw [hs]
    have hw0 : w ≠ 0 := by
      intro h
      apply hnu0
      have : (nu n b g : L) = 0 := by rw [← hw2, h]; ring
      exact_mod_cast this
    have hwE : InE π w := fun κ hκ => by
      rw [hwdef, map_mul, hlcL, map_intCast, hD κ hκ]
    have hw2bot : w ^ 2 ∈ (⊥ : IntermediateField ℚ L) := by
      rw [hw2]; exact intCast_mem _ _
    rcases caseA hβ hπsurj hw0 hwE hw2bot with h | h
    · left
      rw [mem_bot] at h
      obtain ⟨r, hr⟩ := h
      rw [← Rat.isSquare_intCast_iff]
      refine ⟨r, (algebraMap ℚ L).injective ?_⟩
      rw [map_mul, hr, ← sq, hw2, map_intCast]
    · right; left
      rw [mem_bot] at h
      obtain ⟨r, hr⟩ := h
      have hdisc := discr_eq_lc_pow_mul_vandermonde_sq hn1 hg β hβinj hgfac
      rw [← Rat.isSquare_intCast_iff]
      refine ⟨r * (g.leadingCoeff : ℚ) ^ (n - 1), (algebraMap ℚ L).injective ?_⟩
      rw [map_intCast, map_mul, map_mul, map_pow, hr, map_intCast]
      push_cast
      rw [hdisc, ← hw2, ← hlcL]
      have e : 2 * n - 2 = 2 * (n - 1) := by omega
      rw [e, pow_mul]
      ring
  · -- Case B: `G_f ⊆ G₃`
    right; right
    refine ⟨hodd, ?_⟩
    set i₀ : Fin n := ⟨0, by omega⟩
    have hq := InE_prod_erase_of_pairs_odd hβ hs hs0 hodd hpairs i₀
    obtain ⟨t, ht, z, hz, hzt⟩ := caseB hβ hβinj hπsurj hs hs0 i₀ hq
    have hpfac' : (toQ (tau n b g)).map (algebraMap ℚ L) =
        C (algebraMap ℚ L (g.leadingCoeff : ℚ)) * ∏ i, quadF (b : L) (β i) := by
      rw [map_intCast]; exact hpfac
    obtain ⟨K, hK0, hK2, c, h, hh, heq⟩ :=
      g3_in_L hβ (by exact_mod_cast hb) ht hz hzt _ hpfac'
    exact g3Fact_of_field IsAlgClosed.lift K hK0 hK2 c h hh heq

end BTwisted
