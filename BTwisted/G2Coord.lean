import BTwisted.G2Sieve
import BTwisted.G1Quad

/-!
# Coordinates adapted to the marked roots `±2√b`

The marked roots of the pointed local weights are `c = ±2√b`, and the conditions they impose
only see `g` modulo `(X² - 4b)²`. We change coordinates on the coefficient space so that these
conditions become coordinate conditions:

* `b` nonsquare: `x = (X(g), Y(g), X(g'), Y(g'), g₄, …)` with `X = evenC`, `Y = oddC`, so that
  `g(2s) = X(g) + 2s Y(g)` whenever `s² = b`;
* `b = r²`: `x = (g(2r), g(-2r), g'(2r), g'(-2r), g₄, …)`.

The coordinates `i ≥ 4` are left unchanged. Both maps are additive, commute with reduction
modulo `p`, and are injective modulo every prime `p ∤ 2b`.
-/

open Finset Polynomial Classical

namespace BTwisted

/-- A root of `P` at which `P'` also vanishes is a double root. -/
lemma sq_dvd_of_eval_derivative {R : Type*} [CommRing R] {P : R[X]} {c : R} (h0 : P.eval c = 0)
    (h1 : (derivative P).eval c = 0) : (X - C c) ^ 2 ∣ P := by
  obtain ⟨Q, hQ⟩ := dvd_iff_isRoot.2 h0
  have hQc : Q.eval c = 0 := by
    rw [hQ, derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul] at h1
    simpa [eval_add, eval_mul] using h1
  obtain ⟨Q₂, hQ₂⟩ := dvd_iff_isRoot.2 hQc
  exact ⟨Q₂, by rw [hQ, hQ₂]; ring⟩

section Coord

variable {R : Type*} [CommRing R] {m : ℕ}

/-- The even norm coordinate as an additive map. -/
noncomputable def evenHom (n : ℕ) (b : R) : R[X] →+ R where
  toFun := evenC n b
  map_zero' := by simp [evenC]
  map_add' P Q := by simp [evenC, add_mul, Finset.sum_add_distrib]

/-- The odd norm coordinate as an additive map. -/
noncomputable def oddHom (n : ℕ) (b : R) : R[X] →+ R where
  toFun := oddC n b
  map_zero' := by simp [oddC]
  map_add' P Q := by simp [oddC, add_mul, Finset.sum_add_distrib]

/-- Evaluation as an additive map. -/
noncomputable def evHom (c : R) : R[X] →+ R := (Polynomial.evalRingHom c).toAddMonoidHom

/-- The derivative as an additive map. -/
noncomputable def derivHom : R[X] →+ R[X] := (Polynomial.derivative (R := R)).toAddMonoidHom

@[simp] lemma evenHom_apply (n : ℕ) (b : R) (P : R[X]) : evenHom n b P = evenC n b P := rfl
@[simp] lemma oddHom_apply (n : ℕ) (b : R) (P : R[X]) : oddHom n b P = oddC n b P := rfl
@[simp] lemma evHom_apply (c : R) (P : R[X]) : evHom c P = P.eval c := rfl
@[simp] lemma derivHom_apply (P : R[X]) : derivHom P = derivative P := rfl

/-- The coordinate change: the first four coordinates are additive functionals of the polynomial,
the others are unchanged. -/
noncomputable def coordMap (f : Fin 4 → (R[X] →+ R)) : (Fin m → R) →+ (Fin m → R) where
  toFun v i := if h : (i : ℕ) < 4 then f ⟨i, h⟩ (polyLin v) else v i
  map_zero' := by
    funext i
    have : polyLin (0 : Fin m → R) = 0 := by simp [polyLin]
    simp [this]
  map_add' v w := by
    funext i
    simp only [Pi.add_apply, polyLin_add]
    split_ifs <;> simp

lemma coordMap_lt (f : Fin 4 → (R[X] →+ R)) (v : Fin m → R) (i : Fin m) (h : (i : ℕ) < 4) :
    coordMap f v i = f ⟨i, h⟩ (polyLin v) := by
  simp [coordMap, h]

lemma coordMap_ge (f : Fin 4 → (R[X] →+ R)) (v : Fin m → R) (i : Fin m) (h : 4 ≤ (i : ℕ)) :
    coordMap f v i = v i := by
  simp [coordMap, show ¬ (i : ℕ) < 4 by omega]

/-- The functionals for nonsquare `b`. -/
noncomputable def fNS (n : ℕ) (b : R) : Fin 4 → (R[X] →+ R) :=
  ![evenHom n b, oddHom n b, (evenHom n b).comp derivHom, (oddHom n b).comp derivHom]

/-- The functionals for `b = r²`. -/
noncomputable def fSq (r : R) : Fin 4 → (R[X] →+ R) :=
  ![evHom (2 * r), evHom (-2 * r), (evHom (2 * r)).comp derivHom, (evHom (-2 * r)).comp derivHom]

end Coord

/-! ### Compatibility with reduction -/

section Reduce

variable {R S : Type*} [CommRing R] [CommRing S] {m : ℕ}

lemma polyLin_map (φ : R →+* S) (v : Fin m → R) : polyLin (fun i => φ (v i)) = (polyLin v).map φ := by
  simp [polyLin, Polynomial.map_sum]

lemma coordMap_map (φ : R →+* S) (f : Fin 4 → (R[X] →+ R)) (f' : Fin 4 → (S[X] →+ S))
    (hf : ∀ k P, f' k (P.map φ) = φ (f k P)) (v : Fin m → R) :
    coordMap f' (fun i => φ (v i)) = fun i => φ (coordMap f v i) := by
  funext i
  by_cases h : (i : ℕ) < 4
  · rw [coordMap_lt _ _ _ h, coordMap_lt _ _ _ h, polyLin_map, hf]
  · push_neg at h
    rw [coordMap_ge _ _ _ h, coordMap_ge _ _ _ h]

lemma fNS_map (φ : R →+* S) (n : ℕ) (b : R) (k : Fin 4) (P : R[X]) :
    fNS n (φ b) k (P.map φ) = φ (fNS n b k P) := by
  fin_cases k <;>
    simp [fNS, map_evenC, map_oddC, derivative_map]

lemma fSq_map (φ : R →+* S) (r : R) (k : Fin 4) (P : R[X]) :
    fSq (φ r) k (P.map φ) = φ (fSq r k P) := by
  have h2 : (2 : S) * φ r = φ (2 * r) := by rw [map_mul, map_ofNat]
  have h3 : -(2 * φ r) = φ (-(2 * r)) := by rw [map_neg, map_mul, map_ofNat]
  have e2 : ∀ Q : R[X], eval (2 * φ r) (Q.map φ) = φ (eval (2 * r) Q) := by
    intro Q; rw [eval_map, h2, eval₂_at_apply]
  have e3 : ∀ Q : R[X], eval (-(2 * φ r)) (Q.map φ) = φ (eval (-(2 * r)) Q) := by
    intro Q; rw [eval_map, h3, eval₂_at_apply]
  fin_cases k <;> simp [fSq, derivative_map, e2, e3]

end Reduce

/-! ### Injectivity modulo `p` -/

section Inj

variable {K : Type*} [Field K] {m : ℕ}

lemma coeff_polyLin_eq_zero_of_coordMap (f : Fin 4 → (K[X] →+ K)) {v : Fin m → K}
    (hv : coordMap f v = 0) (j : ℕ) (hj : 4 ≤ j) : (polyLin v).coeff j = 0 := by
  rw [coeff_polyLin]
  split_ifs with h
  · have := congrFun hv ⟨j, h⟩
    rwa [coordMap_ge _ _ _ (by simpa using hj)] at this
  · rfl

lemma evenC_of_small {R : Type*} [CommRing R] {n : ℕ} (hn : 1 ≤ n) (b : R) (P : R[X])
    (hP : ∀ j, 4 ≤ j → P.coeff j = 0) : evenC n b P = P.coeff 0 + P.coeff 2 * (4 * b) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [evenC, Finset.sum_range_succ', Finset.sum_range_succ']
  rw [Finset.sum_eq_zero (fun j _ => by rw [hP _ (by omega), zero_mul])]
  simp; ring

lemma oddC_of_small {R : Type*} [CommRing R] {n : ℕ} (hn : 1 ≤ n) (b : R) (P : R[X])
    (hP : ∀ j, 4 ≤ j → P.coeff j = 0) : oddC n b P = P.coeff 1 + P.coeff 3 * (4 * b) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [oddC, Finset.sum_range_succ', Finset.sum_range_succ']
  rw [Finset.sum_eq_zero (fun j _ => by rw [hP _ (by omega), zero_mul])]
  simp; ring

lemma vec_eq_zero_of_poly {v : Fin m → K} (hP : polyLin v = 0) : v = 0 :=
  polyLin_injective (by rw [hP]; simp [polyLin])

theorem coordMap_fNS_injective (n : ℕ) (hn : 1 ≤ n) (b : K) (h2 : (2 : K) ≠ 0) (hb : b ≠ 0)
    (hm : 4 ≤ m) : Function.Injective (coordMap (m := m) (fNS n b)) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  set P := polyLin v
  have hP : ∀ j, 4 ≤ j → P.coeff j = 0 := coeff_polyLin_eq_zero_of_coordMap _ hv
  have hP' : ∀ j, 4 ≤ j → (derivative P).coeff j = 0 := by
    intro j hj; rw [coeff_derivative, hP _ (by omega), zero_mul]
  have e : ∀ k : Fin 4, fNS n b k P = 0 := by
    intro k
    have := congrFun hv ⟨k, by omega⟩
    rwa [coordMap_lt _ _ _ (by simp), Pi.zero_apply] at this
  have e0 : evenC n b P = 0 := by simpa [fNS] using e 0
  have e1 : oddC n b P = 0 := by simpa [fNS] using e 1
  have e2 : evenC n b (derivative P) = 0 := by simpa [fNS] using e 2
  have e3 : oddC n b (derivative P) = 0 := by simpa [fNS] using e 3
  rw [evenC_of_small hn _ _ hP] at e0
  rw [oddC_of_small hn _ _ hP] at e1
  rw [evenC_of_small hn _ _ hP'] at e2
  rw [oddC_of_small hn _ _ hP'] at e3
  simp only [coeff_derivative] at e2 e3
  rw [hP 4 le_rfl] at e3
  norm_num at e2 e3
  have hc2 : P.coeff 2 = 0 := by
    rcases e3 with h | h
    · exact h
    · exact absurd h (by norm_num; exact h2)
  have hc0 : P.coeff 0 = 0 := by rw [hc2] at e0; simpa using e0
  have hc3 : P.coeff 3 = 0 := by
    have : 8 * b * P.coeff 3 = 0 := by linear_combination e2 - e1
    have h8 : (8 : K) ≠ 0 := by
      have : (8 : K) = 2 ^ 3 := by norm_num
      rw [this]; exact pow_ne_zero _ h2
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h (mul_ne_zero h8 hb)
    · exact h
  have hc1 : P.coeff 1 = 0 := by rw [hc3] at e1; simpa using e1
  apply vec_eq_zero_of_poly
  ext j
  rw [coeff_zero]
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ 4 ≤ j by omega) with rfl | rfl | rfl | rfl | hj
  · exact hc0
  · exact hc1
  · exact hc2
  · exact hc3
  · exact hP j hj

theorem coordMap_fSq_injective (r : K) (h4r : (4 : K) * r ≠ 0) (hm : 4 ≤ m) :
    Function.Injective (coordMap (m := m) (fSq r)) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  set P := polyLin v
  have hP : ∀ j, 4 ≤ j → P.coeff j = 0 := coeff_polyLin_eq_zero_of_coordMap _ hv
  have e : ∀ k : Fin 4, fSq r k P = 0 := by
    intro k
    have := congrFun hv ⟨k, by omega⟩
    rwa [coordMap_lt _ _ _ (by simp), Pi.zero_apply] at this
  have e0 := e 0; have e1 := e 1; have e2 := e 2; have e3 := e 3
  simp only [fSq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, evHom_apply, AddMonoidHom.comp_apply,
    derivHom_apply] at e0 e1 e2 e3
  have d1 := sq_dvd_of_eval_derivative e0 e2
  have d2 := sq_dvd_of_eval_derivative e1 e3
  have hcop : IsCoprime (X - C (2 * r)) (X - C (-2 * r)) := by
    apply isCoprime_X_sub_C_of_isUnit_sub
    rw [isUnit_iff_ne_zero]
    intro h; apply h4r; linear_combination h
  have hdvd := (hcop.pow (m := 2) (n := 2)).mul_dvd d1 d2
  have hdeg : P.natDegree < ((X - C (2 * r)) ^ 2 * (X - C (-2 * r)) ^ 2).natDegree := by
    rw [natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero _)) (pow_ne_zero _ (X_sub_C_ne_zero _)),
      natDegree_pow, natDegree_pow, natDegree_X_sub_C, natDegree_X_sub_C]
    have : P.natDegree ≤ 3 := by
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro j hj
      exact hP j hj
    omega
  exact vec_eq_zero_of_poly (eq_zero_of_dvd_of_natDegree_lt hdvd hdeg)

end Inj

/-! ### Conditions on the frequencies -/

section Cond

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] {m : ℕ}

lemma dotZK_single (i : Fin m) (c : K) (y : Fin m → K) :
    ∑ j, (Pi.single i c : Fin m → K) j * y j = c * y i := by
  rw [Finset.sum_eq_single i (fun j _ hj => by simp [Pi.single_apply, hj]) (by simp)]
  simp

end Cond

section CondZMod

variable {p : ℕ} [Fact p.Prime] {m : ℕ}

lemma dotZ_single (i : Fin m) (c : ZMod p) (y : Fin m → ZMod p) :
    dotZ (Pi.single i c) y = c * y i := dotZK_single i c y

lemma perp_test {Φ : (Fin m → ZMod p) →+ (Fin m → ZMod p)} (hΦ : Function.Injective Φ)
    {U : AddSubgroup (Fin m → ZMod p)} {y : Fin m → ZMod p}
    (hy : ∀ u ∈ U, dotZ (Φ u) y = 0) (z : Fin m → ZMod p) (hz : ∀ u, Φ u = z → u ∈ U) :
    dotZ z y = 0 := by
  obtain ⟨u, hu⟩ := (Finite.injective_iff_surjective.1 hΦ) z
  rw [← hu]; exact hy u (hz u hu)

/-- Unpointed weights force `y = 0`. -/
theorem cond_unp {Φ : (Fin m → ZMod p) →+ (Fin m → ZMod p)} (hΦ : Function.Injective Φ)
    {y : Fin m → ZMod p} (hy : ∀ u ∈ (⊤ : AddSubgroup (Fin m → ZMod p)), dotZ (Φ u) y = 0) :
    y = 0 := by
  funext i
  have := perp_test hΦ hy (Pi.single i 1) (fun u _ => AddSubgroup.mem_top u)
  rwa [dotZ_single, one_mul] at this

lemma eval_coordNS {n : ℕ} (hm4 : 4 ≤ m) (hmn : m ≤ n + 1) {b s : ZMod p} (hs : s ^ 2 = b)
    (u : Fin m → ZMod p) :
    (polyLin u).eval (2 * s) = coordMap (fNS n b) u ⟨0, by omega⟩ +
      2 * s * coordMap (fNS n b) u ⟨1, by omega⟩ := by
  rw [coordMap_lt _ _ _ (by simp), coordMap_lt _ _ _ (by simp)]
  have hd : (polyLin u).natDegree ≤ n := by
    have := natDegree_polyLin_lt (by omega : 0 < m) u; omega
  simpa [fNS] using eval_two_mul_of_sq hd hs

lemma eval_deriv_coordNS {n : ℕ} (hm4 : 4 ≤ m) (hmn : m ≤ n + 1) {b s : ZMod p} (hs : s ^ 2 = b)
    (u : Fin m → ZMod p) :
    (derivative (polyLin u)).eval (2 * s) = coordMap (fNS n b) u ⟨2, by omega⟩ +
      2 * s * coordMap (fNS n b) u ⟨3, by omega⟩ := by
  rw [coordMap_lt _ _ _ (by simp), coordMap_lt _ _ _ (by simp)]
  have hd : (derivative (polyLin u)).natDegree ≤ n := by
    have := natDegree_polyLin_lt (by omega : 0 < m) u
    have := natDegree_derivative_le (polyLin u); omega
  simpa [fNS] using eval_two_mul_of_sq hd hs

lemma single_ne' (i j : Fin m) (h : (j : ℕ) ≠ (i : ℕ)) (c : ZMod p) :
    (Pi.single i c : Fin m → ZMod p) j = 0 := by
  have : j ≠ i := fun e => h (by rw [e])
  simp [Pi.single_apply, this]

lemma pair_apply (i j k : Fin m) (c : ZMod p) :
    (Pi.single j 1 + Pi.single i (-c) : Fin m → ZMod p) k =
      (Pi.single j 1 : Fin m → ZMod p) k + (Pi.single i (-c) : Fin m → ZMod p) k := rfl

/-- Test vector `e_j - c e_i`. -/
lemma dotZ_pair (i j : Fin m) (hij : i ≠ j) (c : ZMod p) (y : Fin m → ZMod p) :
    dotZ (Pi.single j 1 + Pi.single i (-c)) y = y j - c * y i := by
  rw [dotZ_add, dotZ_single, dotZ_single]; ring

/-- Nonsquare coordinates, pointed type `•1 1²` at `2s`. -/
theorem condNS1 {n : ℕ} (hm4 : 4 ≤ m) (hmn : m ≤ n + 1) {b s : ZMod p} (hs : s ^ 2 = b)
    (hinj : Function.Injective (coordMap (m := m) (fNS n b))) {y : Fin m → ZMod p}
    (hy : ∀ u ∈ divSub m (X - C (2 * s)), dotZ (coordMap (fNS n b) u) y = 0) :
    (∀ i : Fin m, 2 ≤ (i : ℕ) → y i = 0) ∧ y ⟨1, by omega⟩ = 2 * s * y ⟨0, by omega⟩ := by
  have key : ∀ z : Fin m → ZMod p, z ⟨0, by omega⟩ + 2 * s * z ⟨1, by omega⟩ = 0 →
      dotZ z y = 0 := by
    intro z hz
    apply perp_test hinj hy z
    intro u hu
    rw [mem_divSub, dvd_iff_isRoot, IsRoot, eval_coordNS hm4 hmn hs, hu, hz]
  constructor
  · intro i hi
    have := key (Pi.single i 1) (by
      rw [single_ne' _ _ (by simp; omega), single_ne' _ _ (by simp; omega)]; ring)
    rwa [dotZ_single, one_mul] at this
  · have := key (Pi.single ⟨1, by omega⟩ 1 + Pi.single ⟨0, by omega⟩ (-(2 * s))) (by
      rw [pair_apply, pair_apply, Pi.single_eq_same, Pi.single_eq_same,
        single_ne' _ _ (by simp), single_ne' _ _ (by simp)]; ring)
    rw [dotZ_pair _ _ (by simp [Fin.ext_iff])] at this
    exact sub_eq_zero.1 this

/-- Nonsquare coordinates, pointed type `•1²` at `2s`. -/
theorem condNS2 {n : ℕ} (hm4 : 4 ≤ m) (hmn : m ≤ n + 1) {b s : ZMod p} (hs : s ^ 2 = b)
    (hinj : Function.Injective (coordMap (m := m) (fNS n b))) {y : Fin m → ZMod p}
    (hy : ∀ u ∈ divSub m ((X - C (2 * s)) ^ 2), dotZ (coordMap (fNS n b) u) y = 0) :
    (∀ i : Fin m, 4 ≤ (i : ℕ) → y i = 0) ∧ y ⟨1, by omega⟩ = 2 * s * y ⟨0, by omega⟩ ∧
      y ⟨3, by omega⟩ = 2 * s * y ⟨2, by omega⟩ := by
  have key : ∀ z : Fin m → ZMod p, z ⟨0, by omega⟩ + 2 * s * z ⟨1, by omega⟩ = 0 →
      z ⟨2, by omega⟩ + 2 * s * z ⟨3, by omega⟩ = 0 → dotZ z y = 0 := by
    intro z hz hz'
    apply perp_test hinj hy z
    intro u hu
    rw [mem_divSub]
    apply sq_dvd_of_eval_derivative
    · rw [eval_coordNS hm4 hmn hs, hu, hz]
    · rw [eval_deriv_coordNS hm4 hmn hs, hu, hz']
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    have := key (Pi.single i 1)
      (by rw [single_ne' _ _ (by simp; omega), single_ne' _ _ (by simp; omega)]; ring)
      (by rw [single_ne' _ _ (by simp; omega), single_ne' _ _ (by simp; omega)]; ring)
    rwa [dotZ_single, one_mul] at this
  · have := key (Pi.single ⟨1, by omega⟩ 1 + Pi.single ⟨0, by omega⟩ (-(2 * s)))
      (by rw [pair_apply, pair_apply, Pi.single_eq_same, Pi.single_eq_same,
            single_ne' _ _ (by simp), single_ne' _ _ (by simp)]; ring)
      (by rw [pair_apply, pair_apply, single_ne' _ _ (by simp), single_ne' _ _ (by simp),
            single_ne' _ _ (by simp), single_ne' _ _ (by simp)]; ring)
    rw [dotZ_pair _ _ (by simp [Fin.ext_iff])] at this
    exact sub_eq_zero.1 this
  · have := key (Pi.single ⟨3, by omega⟩ 1 + Pi.single ⟨2, by omega⟩ (-(2 * s)))
      (by rw [pair_apply, pair_apply, single_ne' _ _ (by simp), single_ne' _ _ (by simp),
            single_ne' _ _ (by simp), single_ne' _ _ (by simp)]; ring)
      (by rw [pair_apply, pair_apply, Pi.single_eq_same, Pi.single_eq_same,
            single_ne' _ _ (by simp), single_ne' _ _ (by simp)]; ring)
    rw [dotZ_pair _ _ (by simp [Fin.ext_iff])] at this
    exact sub_eq_zero.1 this

lemma fSq_coord (hm4 : 4 ≤ m) (r : ZMod p) (u : Fin m → ZMod p) :
    (polyLin u).eval (2 * r) = coordMap (fSq r) u ⟨0, by omega⟩ ∧
    (polyLin u).eval (-2 * r) = coordMap (fSq r) u ⟨1, by omega⟩ ∧
    (derivative (polyLin u)).eval (2 * r) = coordMap (fSq r) u ⟨2, by omega⟩ ∧
    (derivative (polyLin u)).eval (-2 * r) = coordMap (fSq r) u ⟨3, by omega⟩ := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [coordMap_lt _ _ _ (by simp)] <;> simp [fSq]

/-- Square coordinates, pointed type `•1 1²` at `c = ±2r`: only the coordinate `k`
(`k = 0` for `c = 2r`, `k = 1` for `c = -2r`) survives. -/
theorem condSq1 (hm4 : 4 ≤ m) {r c : ZMod p} (k : ℕ) (hk : (k = 0 ∧ c = 2 * r) ∨ (k = 1 ∧ c = -2 * r))
    (hinj : Function.Injective (coordMap (m := m) (fSq r))) {y : Fin m → ZMod p}
    (hy : ∀ u ∈ divSub m (X - C c), dotZ (coordMap (fSq r) u) y = 0) :
    ∀ i : Fin m, (i : ℕ) ≠ k → y i = 0 := by
  intro i hi
  have := perp_test hinj hy (Pi.single i 1) (by
    intro u hu
    rw [mem_divSub, dvd_iff_isRoot, IsRoot]
    obtain ⟨h0, h1, -, -⟩ := fSq_coord hm4 r u
    rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [h0, hu, Pi.single_apply, if_neg]
      intro h; rw [Fin.ext_iff] at h; simp at h; omega
    · rw [h1, hu, Pi.single_apply, if_neg]
      intro h; rw [Fin.ext_iff] at h; simp at h; omega)
  rwa [dotZ_single, one_mul] at this

/-- Square coordinates, pointed type `•1²` at `c = ±2r`: only the coordinates `k, k + 2`
survive. -/
theorem condSq2 (hm4 : 4 ≤ m) {r c : ZMod p} (k : ℕ) (hk : (k = 0 ∧ c = 2 * r) ∨ (k = 1 ∧ c = -2 * r))
    (hinj : Function.Injective (coordMap (m := m) (fSq r))) {y : Fin m → ZMod p}
    (hy : ∀ u ∈ divSub m ((X - C c) ^ 2), dotZ (coordMap (fSq r) u) y = 0) :
    ∀ i : Fin m, (i : ℕ) ≠ k → (i : ℕ) ≠ k + 2 → y i = 0 := by
  intro i hi hi'
  have := perp_test hinj hy (Pi.single i 1) (by
    intro u hu
    rw [mem_divSub]
    obtain ⟨h0, h1, h2, h3⟩ := fSq_coord hm4 r u
    rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · apply sq_dvd_of_eval_derivative
      · rw [h0, hu, Pi.single_apply, if_neg]
        intro h; rw [Fin.ext_iff] at h; simp at h; omega
      · rw [h2, hu, Pi.single_apply, if_neg]
        intro h; rw [Fin.ext_iff] at h; simp at h; omega
    · apply sq_dvd_of_eval_derivative
      · rw [h1, hu, Pi.single_apply, if_neg]
        intro h; rw [Fin.ext_iff] at h; simp at h; omega
      · rw [h3, hu, Pi.single_apply, if_neg]
        intro h; rw [Fin.ext_iff] at h; simp at h; omega)
  rwa [dotZ_single, one_mul] at this

end CondZMod

end BTwisted
