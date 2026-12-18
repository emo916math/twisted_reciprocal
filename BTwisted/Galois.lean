import BTwisted.TauAlg

/-!
# `τ_b` over `ℂ`: multiplicativity, factorization, separability

* `tau_map`: `τ_b` commutes with ring homomorphisms;
* `tau_mul`: `τ_{n+m}(gh) = τ_n(g) τ_m(h)` (via Laurent polynomials: `τ_n(g) = Tⁿ g(T + b/T)`);
* `tau_prod_X_sub_C`: `τ(∏ (X - βᵢ)) = ∏ (X² - βᵢ X + b)`;
* `nu_eq_eval_mul_eval`: `ν_b(g) = g(2√b) g(-2√b)`;
* separability of `τ_b(g)` in terms of `g` and `ν_b(g)`.
-/

open Polynomial

namespace BTwisted

section General

variable {R : Type*} [CommRing R]

lemma tau_map {S : Type*} [CommRing S] (φ : R →+* S) (n : ℕ) (b : R) (g : R[X]) :
    (tau n b g).map φ = tau n (φ b) (g.map φ) := by
  simp [tau, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow, coeff_map]

open LaurentPolynomial in
lemma toLaurent_tau {n : ℕ} (b : R) {g : R[X]} (hg : g.natDegree ≤ n) :
    toLaurent (tau n b g) =
      T (n : ℤ) * aeval (T 1 + LaurentPolynomial.C b * T (-1) : R[T;T⁻¹]) g := by
  rw [aeval_eq_sum_range' (n := n + 1) (by omega), tau, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [Finset.mem_range] at hi
  have hT : (T (n : ℤ) : R[T;T⁻¹]) = T ((n - i : ℕ) : ℤ) * T (i : ℤ) := by
    rw [← T_add]; congr 1; omega
  have hu : (T 1 * (T 1 + LaurentPolynomial.C b * T (-1)) : R[T;T⁻¹]) =
      T 2 + LaurentPolynomial.C b := by
    rw [mul_add, ← T_add, mul_left_comm, ← T_add]
    norm_num [T_zero]
  have hTi : (T (i : ℤ) : R[T;T⁻¹]) = T 1 ^ i := by rw [T_pow]; simp
  rw [map_mul, map_mul, toLaurent_C, toLaurent_X_pow, map_pow, map_add, toLaurent_X_pow,
    toLaurent_C, hT, Algebra.smul_def, hTi, show ((2 : ℕ) : ℤ) = 2 from rfl, ← hu, mul_pow]
  rw [← LaurentPolynomial.C_eq_algebraMap]
  ring

/-- `τ` is multiplicative. -/
lemma tau_mul {n m : ℕ} (b : R) {g h : R[X]} (hg : g.natDegree ≤ n) (hh : h.natDegree ≤ m) :
    tau (n + m) b (g * h) = tau n b g * tau m b h := by
  apply toLaurent_injective
  rw [toLaurent_tau b (natDegree_mul_le.trans (add_le_add hg hh)), map_mul, map_mul,
    toLaurent_tau b hg, toLaurent_tau b hh, Nat.cast_add, LaurentPolynomial.T_add]
  ring

lemma tau_X_sub_C (b β : R) : tau 1 b (X - C β) = X ^ 2 - C β * X + C b := by
  simp [tau, Finset.sum_range_succ, coeff_X, coeff_C]
  ring

/-- The quadratic factor `X² - βX + b`. -/
noncomputable def quadF (b β : R) : R[X] := X ^ 2 - C β * X + C b

lemma tau_prod_X_sub_C [Nontrivial R] (b : R) (s : Multiset R) :
    tau (Multiset.card s) b (s.map fun β => X - C β).prod =
      (s.map fun β => quadF b β).prod := by
  induction s using Multiset.induction_on with
  | empty => simp [tau]
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, add_comm,
      tau_mul b (natDegree_X_sub_C_le a) (natDegree_multiset_prod_X_sub_C_eq_card s).le,
      tau_X_sub_C, ih, Multiset.map_cons, Multiset.prod_cons, quadF]

/-- The even/odd splitting of `∑ cₖ xᵏ`. -/
lemma sum_range_even_odd (c : ℕ → R) (x : R) (N : ℕ) :
    ∑ k ∈ Finset.range (2 * N), c k * x ^ k =
      ∑ j ∈ Finset.range N, c (2 * j) * (x ^ 2) ^ j +
        x * ∑ j ∈ Finset.range N, c (2 * j + 1) * (x ^ 2) ^ j := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, Finset.sum_range_succ, Finset.sum_range_succ]
    ring

end General

/-! ### `ν_b(g)` as a product of values -/

/-- `g(2s) = X(g) + 2s Y(g)` whenever `s² = b`. -/
lemma eval_two_mul_sqrt {n : ℕ} {b : ℤ} {g : ℤ[X]} (hg : g.natDegree ≤ n) {s : ℂ}
    (hs : s ^ 2 = b) :
    (g.map (Int.castRingHom ℂ)).eval (2 * s) = ((evenC n b g : ℤ) : ℂ) + 2 * s * ((oddC n b g : ℤ) : ℂ) := by
  rw [eval_eq_sum_range' (n := 2 * (n + 1)) ((natDegree_map_le).trans_lt (by omega)),
    sum_range_even_odd]
  simp only [coeff_map, eq_intCast, evenC, oddC]
  push_cast
  rw [show (2 * s) ^ 2 = 4 * (b : ℂ) by rw [mul_pow, hs]; norm_num]

/-- `ν_b(g) = g(2s) g(-2s)` whenever `s² = b`. -/
lemma nu_eq_eval_mul_eval {n : ℕ} {b : ℤ} {g : ℤ[X]} (hg : g.natDegree ≤ n) {s : ℂ}
    (hs : s ^ 2 = b) :
    (nu n b g : ℂ) = (g.map (Int.castRingHom ℂ)).eval (2 * s) *
      (g.map (Int.castRingHom ℂ)).eval (2 * -s) := by
  rw [eval_two_mul_sqrt hg hs, eval_two_mul_sqrt hg (by rw [neg_sq, hs]), nu]
  push_cast
  rw [← hs]
  ring

lemma toQ_map_complex (f : ℤ[X]) :
    (toQ f).map (algebraMap ℚ ℂ) = f.map (Int.castRingHom ℂ) := by
  rw [toQ, Polynomial.map_map]
  congr 1

/-! ### Separability over `ℂ` -/

section Complex

lemma quadF_eq_sq {b β : ℂ} (h : β ^ 2 = 4 * b) : quadF b β = (X - C (β / 2)) ^ 2 := by
  have e : (X - C (β / 2)) ^ 2 = X ^ 2 - C (2 * (β / 2)) * X + C ((β / 2) ^ 2) := by
    simp only [map_mul, map_pow, map_ofNat]; ring
  rw [e, quadF, mul_div_cancel₀ _ two_ne_zero, show (β / 2) ^ 2 = b by
    rw [div_pow, h]; ring]

lemma quadF_separable {b β : ℂ} (hD : β ^ 2 - 4 * b ≠ 0) : (quadF b β).Separable := by
  have hd : derivative (quadF b β) = 2 * X - C β := by
    simp [quadF]; norm_num
  have h1 : C (1 / (β ^ 2 - 4 * b)) * (C β ^ 2 - 4 * C b) = 1 := by
    rw [show (C β ^ 2 - 4 * C b : ℂ[X]) = C (β ^ 2 - 4 * b) by
      simp only [map_sub, map_mul, map_pow, map_ofNat],
      ← C_mul, one_div_mul_cancel hD, C_1]
  refine ⟨C (1 / (β ^ 2 - 4 * b)) * (-4), C (1 / (β ^ 2 - 4 * b)) * (2 * X - C β), ?_⟩
  rw [hd, quadF]
  linear_combination h1

lemma quadF_coprime {b β γ : ℂ} (hb : b ≠ 0) (hβγ : β ≠ γ) :
    IsCoprime (quadF b β) (quadF b γ) := by
  have h1 : C (1 / (γ - β)) * (C γ - C β) = 1 := by
    rw [← C_sub, ← C_mul, one_div_mul_cancel (sub_ne_zero.2 hβγ.symm), C_1]
  have h2 : C (1 / b) * C b = 1 := by rw [← C_mul, one_div_mul_cancel hb, C_1]
  refine ⟨C (1 / b) * (1 - C (1 / (γ - β)) * (X - C β)), C (1 / b) * C (1 / (γ - β)) * (X - C β),
    ?_⟩
  unfold quadF
  linear_combination (-(C (1 / b)) * (X - C β) * X) * h1 + h2

lemma separable_multiset_prod {F : ℂ → ℂ[X]} {s : Multiset ℂ} (hs : s.Nodup)
    (h1 : ∀ x ∈ s, (F x).Separable) (h2 : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → IsCoprime (F x) (F y)) :
    (s.map F).prod.Separable :=
  separable_prod' (s := ⟨s, hs⟩) h2 h1

/-- Over `ℂ`, `G` of degree `n` with `G = lc · ∏ (X - βᵢ)`: `τ_b(G) = lc · ∏ (X² - βᵢ X + b)`. -/
lemma tau_eq_C_mul_prod_quadF {n : ℕ} (b : ℂ) {G : ℂ[X]} (hG : G.natDegree = n) :
    tau n b G = C G.leadingCoeff * (G.roots.map fun β => quadF b β).prod := by
  have hcard : Multiset.card G.roots = G.natDegree :=
    (IsAlgClosed.splits G).natDegree_eq_card_roots.symm
  conv_lhs => rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C hcard]
  rw [tau_C_mul, ← hG, ← hcard, tau_prod_X_sub_C]

/-- Over `ℂ`: if `G` is separable of degree `n`, `b ≠ 0`, and `G(±2s) ≠ 0` where `s² = b`, then
`τ_b(G)` is separable. -/
lemma tau_separable_complex {n : ℕ} {b s : ℂ} (hs : s ^ 2 = b) (hb : b ≠ 0) {G : ℂ[X]}
    (hG : G.natDegree = n) (hsep : G.Separable) (h1 : G.eval (2 * s) ≠ 0)
    (h2 : G.eval (2 * -s) ≠ 0) : (tau n b G).Separable := by
  have hG0 : G ≠ 0 := by rintro rfl; simp at h1
  rw [tau_eq_C_mul_prod_quadF b hG]
  have hlc : G.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hG0
  refine Separable.mul ((separable_C _).2 (isUnit_iff_ne_zero.2 hlc)) ?_
    ⟨C G.leadingCoeff⁻¹, 0, by rw [← C_mul, inv_mul_cancel₀ hlc, C_1, zero_mul, add_zero]⟩
  refine separable_multiset_prod (nodup_roots hsep) (fun β hβ => quadF_separable ?_)
    (fun β _ γ _ hβγ => quadF_coprime hb hβγ)
  have hr : G.eval β = 0 := (mem_roots hG0).1 hβ
  have hne1 : β - 2 * s ≠ 0 := fun h => h1 (by rwa [← sub_eq_zero.1 h])
  have hne2 : β + 2 * s ≠ 0 := fun h => h2 (by
    rwa [show 2 * -s = β by linear_combination (-1 : ℂ) * h])
  have : β ^ 2 - 4 * b = (β - 2 * s) * (β + 2 * s) := by rw [← hs]; ring
  rw [this]
  exact mul_ne_zero hne1 hne2

end Complex

/-! ### Consequences over `ℤ` -/

lemma natDegree_map_complex (g : ℤ[X]) : (g.map (Int.castRingHom ℂ)).natDegree = g.natDegree :=
  natDegree_map_eq_of_injective (RingHom.injective_int _) _

lemma tau_map_complex (n : ℕ) (b : ℤ) (g : ℤ[X]) :
    (toQ (tau n b g)).map (algebraMap ℚ ℂ) = tau n (b : ℂ) (g.map (Int.castRingHom ℂ)) := by
  rw [toQ_map_complex, tau_map, eq_intCast]

/-- A rational polynomial of degree `n ≥ 1` with Galois group of order `n!` is separable. -/
lemma separable_of_card_gal {p : ℚ[X]} {n : ℕ} (hn : 1 ≤ n) (hp : p.natDegree = n)
    (hG : Nat.card p.Gal = n.factorial) : p.Separable := by
  classical
  by_contra hns
  have hspl : (p.map (algebraMap ℚ ℂ)).Splits := IsAlgClosed.splits _
  have : Fact (p.map (algebraMap ℚ ℂ)).Splits := ⟨hspl⟩
  have hp0 : p ≠ 0 := by rintro rfl; simp at hp; omega
  have hcard : Multiset.card (p.aroots ℂ) = n := by
    rw [← hp, ← natDegree_map (algebraMap ℚ ℂ), hspl.natDegree_eq_card_roots]
  have hnd : ¬ (p.aroots ℂ).Nodup := by
    rw [nodup_roots_iff_of_splits (Polynomial.map_ne_zero hp0) hspl, separable_map]
    exact hns
  set m := (p.aroots ℂ).toFinset.card
  have hm : m < n := by
    have := Multiset.toFinset_card_le (m := p.aroots ℂ)
    have := (Multiset.toFinset_card_eq_card_iff_nodup (m := p.aroots ℂ)).not.2 hnd
    omega
  have hm0 : 0 < m := by
    rw [Finset.card_pos, Multiset.toFinset_nonempty]
    intro h
    rw [h] at hcard
    simp at hcard
    omega
  have hrs : Nat.card (p.rootSet ℂ) = m := by
    rw [rootSet_def, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  have hle : Nat.card p.Gal ≤ m.factorial := by
    rw [← hrs, ← Nat.card_perm]
    exact Nat.card_le_card_of_injective _ (Gal.galActionHom_injective p ℂ)
  have := (Nat.factorial_lt hm0).2 hm
  omega

/-- If `f = τ_b(g)` is separable then `ν_b(g) ≠ 0`: otherwise `g(β) = 0` with `β² = 4b`, and
`X² - βX + b = (X - β/2)²` divides `f`. -/
theorem nu_ne_zero_of_separable' {n : ℕ} {b : ℤ} {g : ℤ[X]} (hg : g.natDegree = n)
    (hsep : (toQ (tau n b g)).Separable) : nu n b g ≠ 0 := by
  intro hν
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (b : ℂ) two_pos
  set G := g.map (Int.castRingHom ℂ)
  have hsepC : (tau n (b : ℂ) G).Separable := by
    rw [← tau_map_complex, separable_map]; exact hsep
  have hprod := nu_eq_eval_mul_eval hg.le hs
  rw [hν, Int.cast_zero, eq_comm, mul_eq_zero] at hprod
  obtain ⟨β, hβr, hβ2⟩ : ∃ β, G.IsRoot β ∧ β ^ 2 = 4 * b := by
    rcases hprod with h | h
    · exact ⟨2 * s, h, by rw [mul_pow, hs]; norm_num⟩
    · exact ⟨2 * -s, h, by rw [mul_pow, neg_sq, hs]; norm_num⟩
  have hGd : G.natDegree = n := (natDegree_map_complex g).trans hg
  by_cases hG0 : G = 0
  · rw [hG0, tau_zero] at hsepC; exact not_separable_zero hsepC
  have hfac := mul_divByMonic_eq_iff_isRoot.2 hβr
  set q := G /ₘ (X - C β)
  have hq : q.natDegree = n - 1 := by
    rw [natDegree_divByMonic _ (monic_X_sub_C β), natDegree_X_sub_C, hGd]
  have hn : 1 ≤ n := by
    by_contra h0
    have hq0 : q ≠ 0 := by rintro hq0; rw [hq0, mul_zero] at hfac; exact hG0 hfac.symm
    have := natDegree_mul (X_sub_C_ne_zero β) hq0
    rw [hfac, natDegree_X_sub_C] at this
    omega
  have htau : tau n (b : ℂ) G = (X - C (β / 2)) ^ 2 * tau (n - 1) (b : ℂ) q := by
    have e : tau n (b : ℂ) G = tau (1 + (n - 1)) (b : ℂ) ((X - C β) * q) := by
      rw [hfac, show 1 + (n - 1) = n by omega]
    rw [e, tau_mul _ (natDegree_X_sub_C_le β) hq.le, tau_X_sub_C, ← quadF, quadF_eq_sq hβ2]
  rw [htau, sq] at hsepC
  exact not_isUnit_X_sub_C _ (hsepC.squarefree _ (dvd_mul_right _ _))

/-- If `G_g = Sₙ`, `b ≠ 0` and `ν_b(g) ≠ 0`, then `f = τ_b(g)` is separable. -/
theorem tau_separable' {n : ℕ} (hn : 1 ≤ n) {b : ℤ} (hb : b ≠ 0) {g : ℤ[X]}
    (hg : g.natDegree = n) (hS : Nat.card (toQ g).Gal = n.factorial) (hnu : nu n b g ≠ 0) :
    (toQ (tau n b g)).Separable := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (b : ℂ) two_pos
  have hgQ : (toQ g).natDegree = n := by
    rw [toQ, natDegree_map_eq_of_injective (RingHom.injective_int _)]; exact hg
  have hsepQ := separable_of_card_gal hn hgQ hS
  have hsepC : (g.map (Int.castRingHom ℂ)).Separable := by
    rw [← toQ_map_complex]; exact hsepQ.map
  have hν : (nu n b g : ℂ) ≠ 0 := by exact_mod_cast hnu
  rw [nu_eq_eval_mul_eval hg.le hs] at hν
  rw [← separable_map (algebraMap ℚ ℂ), tau_map_complex]
  exact tau_separable_complex hs (by exact_mod_cast hb) ((natDegree_map_complex g).trans hg)
    hsepC (left_ne_zero_of_mul hν) (right_ne_zero_of_mul hν)

end BTwisted
