import BTwisted.Galois

/-!
# The Kummer-theoretic bound: if `ν_b(g)` is a nonzero square then `#Gal(τ_b g) < 2ⁿ n!`

Let `E ⊆ ℂ` be the splitting field of `g`, of degree `n!` when `G_g = Sₙ`. For each root `β` of
`g` choose a root `x_β` of `X² - βX + b`; the roots of `f = τ_b(g)` are the `x_β` and `β - x_β`.
Since `(2x_β - β)² = β² - 4b` and `lc(g)² ∏_β (β² - 4b) = ν_b(g)`, the element
`lc(g) ∏_β (2x_β - β)` is a square root of `ν_b(g)`, hence rational when `ν_b(g)` is a square.
So one of the `x_β` lies in the field generated over `E` by the others, and the splitting field
of `f` has degree at most `n! · 2ⁿ⁻¹` over `ℚ`.
-/

open Polynomial IntermediateField Module

namespace BTwisted

lemma quadF_monic {R : Type*} [CommRing R] [Nontrivial R] (b β : R) : (quadF b β).Monic := by
  rw [quadF, ← tau_X_sub_C]
  exact (monic_tau_iff' b (natDegree_X_sub_C β)).2 (monic_X_sub_C β)

lemma quadF_natDegree {R : Type*} [CommRing R] [Nontrivial R] (b β : R) :
    (quadF b β).natDegree = 2 := by
  rw [quadF, ← tau_X_sub_C, natDegree_tau b (natDegree_X_sub_C β).le (X_sub_C_ne_zero β),
    natDegree_X_sub_C]

/-- A root of a quadratic over `E` generates an extension of degree `≤ 2`. -/
lemma finrank_adjoin_quad_le (E : IntermediateField ℚ ℂ) {x β b : ℂ} (hβ : β ∈ E) (hb : b ∈ E)
    (h : x ^ 2 - β * x + b = 0) : finrank E E⟮x⟯ ≤ 2 ∧ IsIntegral E x := by
  set p : E[X] := quadF ⟨b, hb⟩ ⟨β, hβ⟩
  have hp : p.Monic := quadF_monic _ _
  have hx : aeval x p = 0 := by simp [p, quadF, h]
  have hint : IsIntegral E x := ⟨p, hp, hx⟩
  refine ⟨?_, hint⟩
  rw [adjoin.finrank hint]
  exact (natDegree_le_of_dvd (minpoly.dvd E x hx) hp.ne_zero).trans (quadF_natDegree _ _).le

/-- The field generated over `E` by the chosen roots `x_β`, `β ∈ t`. -/
lemma adjoin_xr_le (E : IntermediateField ℚ ℂ) {b : ℂ} (hb : b ∈ E) (xr : ℂ → ℂ)
    (hx : ∀ β, xr β ^ 2 - β * xr β + b = 0) (t : Multiset ℂ) (ht : ∀ β ∈ t, β ∈ E) :
    finrank E (adjoin E {y | ∃ β ∈ t, y = xr β}) ≤ 2 ^ Multiset.card t ∧
      FiniteDimensional E (adjoin E {y | ∃ β ∈ t, y = xr β}) := by
  constructor
  · induction t using Multiset.induction_on with
    | empty =>
      have e : {y | ∃ β ∈ (0 : Multiset ℂ), y = xr β} = ∅ := by ext; simp
      rw [e, adjoin_empty, IntermediateField.finrank_bot]; simp
    | cons a t ih =>
      have e : {y | ∃ β ∈ a ::ₘ t, y = xr β} = {xr a} ∪ {y | ∃ β ∈ t, y = xr β} := by
        ext y; simp [or_and_right, exists_or, eq_comm]
      rw [e, adjoin_union, Multiset.card_cons, pow_succ]
      calc _ ≤ finrank E E⟮xr a⟯ * finrank E (adjoin E {y | ∃ β ∈ t, y = xr β}) :=
            finrank_sup_le _ _
        _ ≤ 2 * 2 ^ Multiset.card t :=
            Nat.mul_le_mul (finrank_adjoin_quad_le E (ht a (Multiset.mem_cons_self _ _)) hb
              (hx a)).1 (ih fun β hβ => ht β (Multiset.mem_cons_of_mem hβ))
        _ = _ := by ring
  · have hfin : {y | ∃ β ∈ t, y = xr β}.Finite :=
      (t.toFinset.finite_toSet.image xr).subset (by
        rintro y ⟨β, hβ, rfl⟩; exact ⟨β, by simpa using hβ, rfl⟩)
    have := hfin.to_subtype
    exact finiteDimensional_adjoin fun y ⟨β, hβ, hy⟩ => hy ▸
      (finrank_adjoin_quad_le E (ht β hβ) hb (hx β)).2

theorem card_gal_tau_lt' {n : ℕ} (hn : 1 ≤ n) {b : ℤ} {g : ℤ[X]} (hg : g.natDegree = n)
    (hS : Nat.card (toQ g).Gal = n.factorial) (hnu : nu n b g ≠ 0) (hsq : IsSquare (nu n b g)) :
    Nat.card (toQ (tau n b g)).Gal < 2 ^ n * n.factorial := by
  classical
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (b : ℂ) two_pos
  obtain ⟨r, hr⟩ := hsq
  set G := g.map (Int.castRingHom ℂ) with hGdef
  have hGd : G.natDegree = n := (natDegree_map_complex g).trans hg
  have hG0 : G ≠ 0 := by intro h; rw [h] at hGd; simp at hGd; omega
  set rs := G.roots with hrs
  have hcard : Multiset.card rs = n := by
    rw [← hGd]; exact (IsAlgClosed.splits G).natDegree_eq_card_roots.symm
  set lc := G.leadingCoeff with hlcdef
  have hlc : lc ≠ 0 := leadingCoeff_ne_zero.2 hG0
  have hlcZ : lc = (g.leadingCoeff : ℂ) := by
    rw [hlcdef, hGdef, leadingCoeff_map_of_injective (RingHom.injective_int _)]; simp
  have hGfac : C lc * (rs.map fun β => X - C β).prod = G :=
    C_leadingCoeff_mul_prod_multiset_X_sub_C (hcard.trans hGd.symm)
  -- roots of the quadratic factors
  have hxex : ∀ β : ℂ, ∃ x : ℂ, x ^ 2 - β * x + b = 0 := by
    intro β
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_root (quadF (b : ℂ) β) (by
      rw [degree_eq_natDegree (quadF_monic _ _).ne_zero, quadF_natDegree]; decide)
    exact ⟨x, by simpa [quadF] using hx⟩
  choose xr hxr using hxex
  -- the splitting field `E` of `g`
  set p := toQ g with hp
  have hgQ : p.natDegree = n := by
    rw [hp, toQ, natDegree_map_eq_of_injective (RingHom.injective_int _)]; exact hg
  have hp0 : p ≠ 0 := by intro h; rw [h] at hgQ; simp at hgQ; omega
  have hsepQ := separable_of_card_gal hn hgQ hS
  have hpsplit : (p.map (algebraMap ℚ ℂ)).Splits := IsAlgClosed.splits _
  set E := adjoin ℚ (p.rootSet ℂ) with hEdef
  have hpG : p.map (algebraMap ℚ ℂ) = G := toQ_map_complex g
  have hrsE : ∀ β ∈ rs, β ∈ E := by
    intro β hβ
    apply subset_adjoin
    rw [mem_rootSet]
    refine ⟨hp0, ?_⟩
    rw [← eval_map_algebraMap, hpG]
    exact (mem_roots hG0).1 hβ
  have hE : finrank ℚ E = n.factorial := by
    have := adjoin_rootSet_isSplittingField hpsplit
    rw [(IsSplittingField.algEquiv E p).toLinearEquiv.finrank_eq, ← Gal.card_of_separable hsepQ,
      hS]
  have hEfin : FiniteDimensional ℚ E :=
    Module.finite_of_finrank_pos (by rw [hE]; exact Nat.factorial_pos n)
  have hbE : (b : ℂ) ∈ E := intCast_mem E b
  -- `lc · ∏ (2x_β - β)` squares to `ν`
  set D : Multiset ℂ → ℂ := fun t => (t.map fun β => 2 * xr β - β).prod with hD
  have hevalG : ∀ y : ℂ, G.eval y = lc * (rs.map fun β => y - β).prod := by
    intro y
    conv_lhs => rw [← hGfac]
    rw [eval_mul, eval_C, eval_multiset_prod, Multiset.map_map]
    congr 2
    apply Multiset.map_congr rfl
    intro β _
    simp
  have hDsq : (lc * D rs) ^ 2 = (nu n b g : ℂ) := by
    rw [nu_eq_eval_mul_eval hg.le hs, hevalG, hevalG, hD]
    simp only
    rw [mul_pow, ← Multiset.prod_map_pow]
    have e1 : ∀ β : ℂ, (2 * xr β - β) ^ 2 = (2 * s - β) * (2 * -s - β) := by
      intro β
      linear_combination 4 * hxr β + 4 * hs
    simp_rw [e1]
    rw [Multiset.prod_map_mul]
    calc _ = lc ^ 2 * ((rs.map fun β => 2 * s - β).prod * (rs.map fun β => 2 * -s - β).prod) := rfl
      _ = _ := by ring
  have hD0 : D rs ≠ 0 := by
    intro h
    rw [h, mul_zero, zero_pow two_ne_zero, eq_comm] at hDsq
    exact hnu (by exact_mod_cast hDsq)
  have hDr : lc * D rs = r ∨ lc * D rs = -r := by
    apply sq_eq_sq_iff_eq_or_eq_neg.1
    rw [hDsq, hr]; push_cast; ring
  -- split off one root
  obtain ⟨β₀, rs', hrs'⟩ : ∃ β₀ rs', rs = β₀ ::ₘ rs' := by
    have : rs ≠ 0 := by intro h; rw [h] at hcard; simp at hcard; omega
    obtain ⟨β₀, hβ₀⟩ := Multiset.exists_mem_of_ne_zero this
    exact ⟨β₀, rs.erase β₀, (Multiset.cons_erase hβ₀).symm⟩
  have hrs'E : ∀ β ∈ rs', β ∈ E := fun β hβ => hrsE β (by rw [hrs']; exact Multiset.mem_cons_of_mem hβ)
  set M := adjoin E {y | ∃ β ∈ rs', y = xr β} with hMdef
  obtain ⟨hMrank, hMfin⟩ := adjoin_xr_le E hbE xr hxr rs' hrs'E
  have hEM : ∀ β ∈ E, β ∈ M := fun β hβ => by
    have := IntermediateField.algebraMap_mem M (⟨β, hβ⟩ : E); simpa using this
  have hxM : ∀ β ∈ rs', xr β ∈ M := fun β hβ => subset_adjoin _ _ ⟨β, hβ, rfl⟩
  have hDrs : D rs = (2 * xr β₀ - β₀) * D rs' := by rw [hD]; simp only; rw [hrs', Multiset.map_cons, Multiset.prod_cons]
  have hD'M : D rs' ∈ M := by
    apply multiset_prod_mem
    intro y hy
    obtain ⟨β, hβ, rfl⟩ := Multiset.mem_map.1 hy
    exact sub_mem (mul_mem (ofNat_mem M 2) (hxM β hβ)) (hEM β (hrs'E β hβ))
  have hD'0 : D rs' ≠ 0 := by rw [hDrs] at hD0; exact right_ne_zero_of_mul hD0
  have hDM : D rs ∈ M := by
    have hlcM : lc ∈ M := by rw [hlcZ]; exact intCast_mem M _
    have hrM : (r : ℂ) ∈ M := intCast_mem M r
    have : D rs = (lc * D rs) / lc := by field_simp
    rw [this]
    rcases hDr with h | h <;> rw [h]
    · exact div_mem hrM hlcM
    · exact div_mem (neg_mem hrM) hlcM
  have hx₀M : xr β₀ ∈ M := by
    have h1 : 2 * xr β₀ - β₀ ∈ M := by
      have : 2 * xr β₀ - β₀ = D rs / D rs' := by rw [hDrs]; field_simp
      rw [this]; exact div_mem hDM hD'M
    have h2 : xr β₀ = ((2 * xr β₀ - β₀) + β₀) / 2 := by ring
    rw [h2]
    exact div_mem (add_mem h1 (hEM β₀ (hrsE β₀ (by rw [hrs']; exact Multiset.mem_cons_self _ _))))
      (ofNat_mem M 2)
  -- all roots of `f` lie in `M`
  have hroots : (toQ (tau n b g)).rootSet ℂ ⊆ M.restrictScalars ℚ := by
    intro z hz
    rw [mem_rootSet] at hz
    have h0 := hz.2
    rw [← eval_map_algebraMap, tau_map_complex, ← hGdef, tau_eq_C_mul_prod_quadF _ hGd,
      eval_mul, eval_C, eval_multiset_prod, mul_eq_zero, Multiset.prod_eq_zero_iff] at h0
    rcases h0 with h0 | h0
    · exact absurd h0 hlc
    obtain ⟨q, hq, hq0⟩ := Multiset.mem_map.1 h0
    obtain ⟨β, hβ, rfl⟩ := Multiset.mem_map.1 hq
    have hzq : (z - xr β) * (z - (β - xr β)) = 0 := by
      simp [quadF] at hq0
      linear_combination hq0 - hxr β
    have hβM : xr β ∈ M ∧ β ∈ M := by
      rw [← hrs, hrs'] at hβ
      rcases Multiset.mem_cons.1 hβ with rfl | hβ'
      · exact ⟨hx₀M, hEM _ (hrsE _ (by rw [hrs']; exact Multiset.mem_cons_self _ _))⟩
      · exact ⟨hxM β hβ', hEM β (hrs'E β hβ')⟩
    show z ∈ M
    rcases mul_eq_zero.1 hzq with h | h
    · rw [sub_eq_zero.1 h]; exact hβM.1
    · rw [sub_eq_zero.1 h]; exact sub_mem hβM.2 hβM.1
  -- the degree count
  have hMQfin : FiniteDimensional ℚ (M.restrictScalars ℚ) := FiniteDimensional.trans ℚ E M
  have hFree1 : Module.Free E M := Module.Free.of_divisionRing E M
  have hFree2 : Module.Free ℚ E := Module.Free.of_divisionRing ℚ E
  have htower : finrank ℚ (M.restrictScalars ℚ) = finrank ℚ E * finrank E M := by
    rw [Module.finrank_mul_finrank]; rfl
  set q := toQ (tau n b g)
  have hqsplit : (q.map (algebraMap ℚ ℂ)).Splits := IsAlgClosed.splits _
  have := adjoin_rootSet_isSplittingField hqsplit
  have hSF : finrank ℚ q.SplittingField = finrank ℚ (adjoin ℚ (q.rootSet ℂ)) :=
    (IsSplittingField.algEquiv (adjoin ℚ (q.rootSet ℂ)) q).toLinearEquiv.finrank_eq.symm
  have hle : finrank ℚ (adjoin ℚ (q.rootSet ℂ)) ≤ finrank ℚ (M.restrictScalars ℚ) :=
    IntermediateField.finrank_le_of_le_right (adjoin_le_iff.2 hroots)
  have hcardle : Nat.card q.Gal ≤ finrank ℚ q.SplittingField := by
    rw [Nat.card_eq_fintype_card]; exact AlgEquiv.card_le
  have hn1 : 2 ^ (n - 1) < 2 ^ n := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hrs'card : Multiset.card rs' = n - 1 := by
    rw [hrs', Multiset.card_cons] at hcard; omega
  rw [hrs'card] at hMrank
  calc Nat.card q.Gal ≤ n.factorial * 2 ^ (n - 1) := by
        rw [hSF, htower, hE] at *
        exact hcardle.trans (hle.trans (Nat.mul_le_mul_left _ hMrank))
    _ < 2 ^ n * n.factorial := by
        rw [mul_comm]; exact Nat.mul_lt_mul_of_pos_right hn1 (Nat.factorial_pos n)

end BTwisted
