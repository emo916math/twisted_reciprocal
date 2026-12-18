import BTwisted.G2CaseIIIb

/-!
# Lemma 4.4, algebra: the discriminant along a line

For `a = ±2r` (`b = r²`) and `q = (X - a)²`, the line `g_s = g₀ + s q` keeps `g(a)` and `g'(a)`
fixed while `g(-a) = g₀(-a) + 4a² s` moves linearly. Along it,
`F(s) = ± lc · g(a) g(-a) · Res_{n,n-1}(g_s, g_s')` (`Fline`) is `lc² ν_b(g_s) Disc(g_s)`, and has
a simple root modulo every prime not dividing `2a · lc · g₀(a) · E(g₀)`, where
`E(g₀) = Res(4a² g₀ - g₀(-a) q, ·')` (`Eres`). `E` is a nonzero polynomial in the coefficients.
-/

open Polynomial Finset Classical

namespace BTwisted

/-! ### Degrees of determinants and resultants -/

lemma natDegree_det_le {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι R[X]) (d : ℕ) (h : ∀ i j, (M i j).natDegree ≤ d) :
    M.det.natDegree ≤ Fintype.card ι * d := by
  rw [Matrix.det_apply]
  refine (natDegree_sum_le _ _).trans ?_
  refine Finset.sup_le fun σ _ => ?_
  simp only [Function.comp_apply]
  refine (natDegree_smul_le _ _).trans ?_
  refine (natDegree_prod_le _ _).trans ?_
  calc ∑ i, (M (σ i) i).natDegree ≤ ∑ _i : ι, d := Finset.sum_le_sum fun i _ => h _ _
    _ = _ := by simp

lemma natDegree_resultant_le {R : Type*} [CommRing R] (f g : R[X][X]) (m n d : ℕ)
    (hf : ∀ i, (f.coeff i).natDegree ≤ d) (hg : ∀ i, (g.coeff i).natDegree ≤ d) :
    (resultant f g m n).natDegree ≤ (m + n) * d := by
  unfold resultant
  have := natDegree_det_le (sylvester f g m n) d (by
    intro i j
    induction j using Fin.addCases with
    | left j => simp only [sylvester, Matrix.of_apply, Fin.addCases_left]; split_ifs <;> simp [hg]
    | right j => simp only [sylvester, Matrix.of_apply, Fin.addCases_right]; split_ifs <;> simp [hf])
  simpa using this

/-! ### The line `g₀ + s q` -/

section Line

variable {S T : Type*} [CommRing S] [CommRing T]

/-- `Res_{n,n-1}(g₀ + s q, (g₀ + s q)')` as a polynomial in `s`. -/
noncomputable def Lres (n : ℕ) (g₀ q : S[X]) : S[X] :=
  resultant (g₀.map C + C X * q.map C) (g₀.derivative.map C + C X * q.derivative.map C) n (n - 1)

lemma eval_Lres (n : ℕ) (g₀ q : S[X]) (s : S) :
    (Lres n g₀ q).eval s = resultant (g₀ + C s * q) (g₀ + C s * q).derivative n (n - 1) := by
  unfold Lres
  rw [← coe_evalRingHom, ← resultant_map_map]
  have hid : (evalRingHom s).comp (C : S →+* S[X]) = RingHom.id S := by ext; simp
  congr 1
  · simp [Polynomial.map_map, hid]
  · simp [Polynomial.map_map, hid, derivative_mul]

lemma map_Lres (φ : S →+* T) (n : ℕ) (g₀ q : S[X]) :
    (Lres n g₀ q).map φ = Lres n (g₀.map φ) (q.map φ) := by
  unfold Lres
  rw [← coe_mapRingHom, ← resultant_map_map]
  have e : ∀ P : S[X], (P.map C).map (mapRingHom φ) = (P.map φ).map C := by
    intro P; rw [Polynomial.map_map, Polynomial.map_map]; congr 1; ext a i; simp [coeff_C]
  congr 1
  · rw [Polynomial.map_add, Polynomial.map_mul, map_C, e, e]; simp
  · rw [Polynomial.map_add, Polynomial.map_mul, map_C, e, e]; simp [derivative_map]

lemma natDegree_Lres_le (n : ℕ) (g₀ q : S[X]) : (Lres n g₀ q).natDegree ≤ n + (n - 1) := by
  unfold Lres
  have h := natDegree_resultant_le (g₀.map C + C X * q.map C)
    (g₀.derivative.map C + C X * q.derivative.map C) n (n - 1) 1 ?_ ?_
  · simpa using h
  all_goals
    intro i
    simp only [coeff_add, coeff_C_mul, coeff_map]
    refine (natDegree_add_le _ _).trans (max_le (by simp) ?_)
    refine natDegree_mul_le.trans ?_
    rw [natDegree_C, add_zero]; exact natDegree_X_le

/-- `F(s) = σ lc · g₀(a) · g_s(-a) · Res(g_s, g_s')`, `σ = (-1)^{n(n-1)/2}`, `q = (X - a)²`. -/
noncomputable def Fline (n : ℕ) (a : S) (g₀ : S[X]) : S[X] :=
  C ((-1) ^ (n * (n - 1) / 2) * g₀.coeff n * g₀.eval a) *
    (C (g₀.eval (-a)) + C (4 * a ^ 2) * X) * Lres n g₀ ((X - C a) ^ 2)

lemma eval_map_hom (φ : S →+* T) (g₀ : S[X]) (x : S) : (g₀.map φ).eval (φ x) = φ (g₀.eval x) := by
  rw [eval_map, eval₂_at_apply]

lemma map_Fline (φ : S →+* T) (n : ℕ) (a : S) (g₀ : S[X]) :
    (Fline n a g₀).map φ = Fline n (φ a) (g₀.map φ) := by
  unfold Fline
  rw [Polynomial.map_mul, Polynomial.map_mul, map_Lres, Polynomial.map_add, Polynomial.map_mul,
    map_C, map_C, map_C, map_X, Polynomial.map_pow, Polynomial.map_sub, map_X, map_C]
  rw [← map_neg, eval_map_hom, eval_map_hom, coeff_map]
  simp [map_ofNat]

lemma natDegree_Fline_le (n : ℕ) (a : S) (g₀ : S[X]) :
    (Fline n a g₀).natDegree ≤ 2 * n + 1 := by
  unfold Fline
  refine natDegree_mul_le.trans ?_
  have h1 : (C ((-1) ^ (n * (n - 1) / 2) * g₀.coeff n * g₀.eval a) *
      (C (g₀.eval (-a)) + C (4 * a ^ 2) * X)).natDegree ≤ 1 := by
    refine natDegree_mul_le.trans ?_
    have : (C (g₀.eval (-a)) + C (4 * a ^ 2) * X).natDegree ≤ 1 :=
      (natDegree_add_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans natDegree_X_le))
    simp only [natDegree_C, zero_add]; exact this
  have h2 := natDegree_Lres_le n g₀ ((X - C a) ^ 2)
  omega

/-- `E(g₀) = Res_{n,n-1}(h, h')`, `h = 4a² g₀ - g₀(-a) q`: `h` is `4a²` times the member of the
line through the point with `g(-a) = 0`. -/
noncomputable def Eres (n : ℕ) (a : S) (g₀ : S[X]) : S :=
  resultant (C (4 * a ^ 2) * g₀ - C (g₀.eval (-a)) * (X - C a) ^ 2)
    (C (4 * a ^ 2) * g₀ - C (g₀.eval (-a)) * (X - C a) ^ 2).derivative n (n - 1)

lemma map_Eres (φ : S →+* T) (n : ℕ) (a : S) (g₀ : S[X]) :
    φ (Eres n a g₀) = Eres n (φ a) (g₀.map φ) := by
  unfold Eres
  have hh : (C (4 * a ^ 2) * g₀ - C (g₀.eval (-a)) * (X - C a) ^ 2).map φ =
      C (4 * φ a ^ 2) * g₀.map φ - C ((g₀.map φ).eval (-φ a)) * (X - C (φ a)) ^ 2 := by
    rw [← map_neg, eval_map_hom]
    simp [map_ofNat]
  rw [← resultant_map_map, ← derivative_map, hh]

end Line

/-! ### Over a field: the simple root -/

section Field

variable {F : Type*} [Field F]

lemma resultant_C_mul_C_mul (c : F) (f g : F[X]) (m n : ℕ) :
    resultant (C c * f) (C c * g) m n = c ^ n * c ^ m * resultant f g m n := by
  rw [resultant_C_mul_left, resultant_C_mul_right]; ring

/-- **The simple root** of `F` at the point of the line where `g(-a) = 0`. -/
lemma Fline_simple_root {n : ℕ} {a : F} {g₀ : F[X]} (ha : (4 : F) * a ^ 2 ≠ 0)
    (hlc : g₀.coeff n ≠ 0) (hA : g₀.eval a ≠ 0) (hE : Eres n a g₀ ≠ 0) :
    ∃ s₀ : F, (Fline n a g₀).eval s₀ = 0 ∧ (Fline n a g₀).derivative.eval s₀ ≠ 0 := by
  set c := (4 : F) * a ^ 2
  set ℓ₀ := g₀.eval (-a)
  set s₀ := -ℓ₀ / c
  have hℓ : ℓ₀ + c * s₀ = 0 := by simp only [s₀]; field_simp; ring
  set q : F[X] := (X - C a) ^ 2
  set κ := (-1 : F) ^ (n * (n - 1) / 2) * g₀.coeff n * g₀.eval a
  have hκ : κ ≠ 0 := mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) hlc) hA
  have hL : (Lres n g₀ q).eval s₀ ≠ 0 := by
    rw [eval_Lres]
    intro h0
    apply hE
    unfold Eres
    have e : C c * g₀ - C ℓ₀ * q = C c * (g₀ + C s₀ * q) := by
      rw [mul_add, ← mul_assoc, ← C_mul]
      have : c * s₀ = -ℓ₀ := by linear_combination hℓ
      rw [this, C_neg]; ring
    rw [e, derivative_mul, derivative_C, zero_mul, zero_add, resultant_C_mul_C_mul, h0, mul_zero]
  refine ⟨s₀, ?_, ?_⟩
  · simp only [Fline, eval_mul, eval_add, eval_C, eval_X]
    rw [show g₀.eval (-a) + 4 * a ^ 2 * s₀ = 0 from hℓ]; ring
  · unfold Fline
    rw [derivative_mul, derivative_mul]
    simp only [eval_add, eval_mul, eval_C, eval_X, derivative_C, derivative_add,
      derivative_mul, derivative_X, zero_mul, zero_add, mul_one]
    rw [show g₀.eval (-a) + 4 * a ^ 2 * s₀ = 0 from hℓ]
    simp only [mul_zero, add_zero, zero_mul]
    exact mul_ne_zero (mul_ne_zero hκ ha) hL

end Field

/-! ### The identity `F(s) = lc² ν(g_s) Disc(g_s)` -/

lemma isSquare_Fline {n : ℕ} (hn : 3 ≤ n) {b r a : ℤ} (hb : b = r ^ 2) (ha : a = 2 * r ∨ a = -2 * r)
    {g₀ : ℤ[X]} {s : ℤ} (hg : (g₀ + C s * (X - C a) ^ 2).natDegree = n)
    (hsq : IsSquare (nu n b (g₀ + C s * (X - C a) ^ 2) * (g₀ + C s * (X - C a) ^ 2).discr)) :
    IsSquare ((Fline n a g₀).eval s) := by
  set g := g₀ + C s * (X - C a) ^ 2
  have hq : ((X - C a) ^ 2 : ℤ[X]).natDegree = 2 := by
    rw [natDegree_pow, natDegree_X_sub_C]
  have hlc : g.coeff n = g₀.coeff n := by
    simp only [g, coeff_add, coeff_C_mul]
    rw [coeff_eq_zero_of_natDegree_lt (p := (X - C a) ^ 2) (by omega), mul_zero, add_zero]
  have hga : g.eval a = g₀.eval a := by simp [g]
  have hgma : g.eval (-a) = g₀.eval (-a) + 4 * a ^ 2 * s := by simp [g]; ring
  -- `ν(g) = g(a) g(-a)`
  obtain ⟨s', hs', ha'⟩ : ∃ s' : ℤ, s' ^ 2 = b ∧ a = 2 * s' := by
    rcases ha with rfl | rfl
    · exact ⟨r, hb.symm, rfl⟩
    · exact ⟨-r, by rw [hb]; ring, by ring⟩
  have hnu : nu n b g = g.eval a * g.eval (-a) := by
    unfold nu
    rw [nuC_eq_eval_mul hg.le hs', ha']; ring_nf
  have hres : resultant g g.derivative n (n - 1) =
      (-1) ^ (n * (n - 1) / 2) * g.coeff n * g.discr := by
    have hpos : 0 < g.degree := by
      rw [degree_eq_natDegree (by intro h0; rw [h0, natDegree_zero] at hg; omega), hg]
      exact_mod_cast (by omega : 0 < n)
    have := resultant_deriv hpos
    rw [hg] at this
    rw [this, leadingCoeff, hg]
  have hF : (Fline n a g₀).eval s =
      (g.coeff n) ^ 2 * (nu n b g * g.discr) * ((-1) ^ (n * (n - 1) / 2)) ^ 2 := by
    simp only [Fline, eval_mul, eval_add, eval_C, eval_X]
    rw [eval_Lres, hres, hnu, hga, hgma, hlc]; ring
  rw [hF]
  obtain ⟨z, hz⟩ := hsq
  refine ⟨g.coeff n * z * (-1) ^ (n * (n - 1) / 2), ?_⟩
  rw [hz]; ring

/-! ### The generic `g₀` (no `X²` term) and `E ≠ 0` -/

/-- The exponents `0, 1, 3, 4, …` (skipping `2`). -/
def idx2 (i : ℕ) : ℕ := if i < 2 then i else i + 1

/-- Its inverse on `ℕ \ {2}`. -/
def jdx2 (j : ℕ) : ℕ := if j < 2 then j else j - 1

/-- `g₀(y) = [Xⁿ] + ∑ᵢ yᵢ X^{idx2 i}`. -/
noncomputable def g0x {R : Type*} [CommRing R] (n : ℕ) (mon : Bool) {k : ℕ} (y : Fin k → R) :
    R[X] :=
  (if mon then X ^ n else 0) + ∑ i : Fin k, C (y i) * X ^ (idx2 i)

lemma map_g0x {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (n : ℕ) (mon : Bool) {k : ℕ}
    (y : Fin k → R) : (g0x n mon y).map φ = g0x n mon (fun i => φ (y i)) := by
  unfold g0x
  cases mon <;> simp [Polynomial.map_sum]

lemma coeff_g0x {R : Type*} [CommRing R] (n : ℕ) (mon : Bool) {k : ℕ} (y : Fin k → R) (j : ℕ) :
    (g0x n mon y).coeff j = (if mon = true ∧ j = n then 1 else 0) +
      if h : j ≠ 2 ∧ jdx2 j < k then y ⟨jdx2 j, h.2⟩ else 0 := by
  unfold g0x
  rw [coeff_add, finsetSum_coeff]
  congr 1
  · cases mon <;> simp [coeff_X_pow]
  · simp only [coeff_C_mul_X_pow]
    split_ifs with h
    · rw [Finset.sum_eq_single ⟨jdx2 j, h.2⟩]
      · rw [if_pos]; simp only [idx2, jdx2]; split_ifs <;> omega
      · intro i _ hi
        rw [if_neg]
        intro e; apply hi; ext; simp only [idx2, jdx2] at e ⊢; split_ifs at e ⊢ <;> omega
      · simp
    · refine Finset.sum_eq_zero fun i _ => ?_
      rw [if_neg]
      intro e; apply h; simp only [idx2, jdx2] at e ⊢
      split_ifs at e ⊢ <;> refine ⟨by omega, by omega⟩

/-- Every `g₀` of degree `n` (monic if `mon`) with no `X²` term is a `g0x`. -/
lemma eq_g0x {n : ℕ} (hn : 3 ≤ n) {mon : Bool} {g₀ : ℤ[X]} (hg : g₀.natDegree = n)
    (hmon : mon = true → g₀.Monic) (h2 : g₀.coeff 2 = 0) :
    g₀ = g0x n mon (k := mdim n mon - 1) (fun i => g₀.coeff (idx2 i)) := by
  ext j
  rw [coeff_g0x]
  by_cases hj2 : j = 2
  · subst hj2; rw [h2, if_neg (by omega), dif_neg (by simp)]; simp
  have hij : idx2 (jdx2 j) = j := by simp only [idx2, jdx2]; split_ifs <;> omega
  cases mon
  · simp only [Bool.false_eq_true, false_and, if_false, zero_add, mdim]
    split_ifs with h
    · show g₀.coeff j = g₀.coeff (idx2 (jdx2 j)); rw [hij]
    · push_neg at h
      rw [coeff_eq_zero_of_natDegree_lt]
      have := h hj2; simp only [jdx2] at this; split_ifs at this <;> omega
  · simp only [true_and, mdim, if_true]
    have hm := hmon rfl
    by_cases hjn : j = n
    · subst hjn
      rw [if_pos rfl, dif_neg (by simp only [jdx2]; split_ifs <;> omega), add_zero, ← hg]
      exact hm
    · rw [if_neg hjn, zero_add]
      split_ifs with h
      · show g₀.coeff j = g₀.coeff (idx2 (jdx2 j)); rw [hij]
      · push_neg at h
        rw [coeff_eq_zero_of_natDegree_lt]
        have := h hj2; simp only [jdx2] at this; split_ifs at this <;> omega

/-- The generic `E` as a polynomial in the coefficients of `g₀`. -/
noncomputable def Egen (n : ℕ) (mon : Bool) (a : ℤ) (k : ℕ) : MvPolynomial (Fin k) ℤ :=
  Eres n (MvPolynomial.C a) (g0x n mon (fun i : Fin k => MvPolynomial.X i))

lemma eval_Egen (n : ℕ) (mon : Bool) (a : ℤ) {k : ℕ} (y : Fin k → ℤ) :
    MvPolynomial.eval y (Egen n mon a k) = Eres n a (g0x n mon y) := by
  unfold Egen
  rw [map_Eres, map_g0x]
  simp

lemma Egen_ne_zero {n : ℕ} (hn : 4 ≤ n) (mon : Bool) {a : ℤ} (ha : 2 ≤ |a|) :
    Egen n mon a (mdim n mon - 1) ≠ 0 := by
  have ha0 : a ≠ 0 := by intro h; rw [h] at ha; simp at ha
  set q : ℤ[X] := (X - C a) ^ 2
  have hqm : q.Monic := (monic_X_sub_C a).pow 2
  have hqd : q.natDegree = 2 := by rw [natDegree_pow, natDegree_X_sub_C]
  set gs : ℤ[X] := (X + C a) * (X ^ (n - 1) - C 1)
  have hgsm : gs.Monic := (monic_X_add_C a).mul (monic_X_pow_sub_C 1 (by omega))
  have hgsd : gs.natDegree = n := by
    simp only [gs]
    rw [(monic_X_add_C a).natDegree_mul (monic_X_pow_sub_C 1 (by omega)), natDegree_X_add_C,
      natDegree_X_pow_sub_C]; omega
  set c₂ := gs.coeff 2
  set g₀ := gs - C c₂ * q
  have hlt : (C c₂ * q).natDegree < gs.natDegree :=
    (natDegree_C_mul_le _ _).trans_lt (by rw [hqd, hgsd]; omega)
  have hg₀m : g₀.Monic := hgsm.sub_of_left (degree_lt_degree hlt)
  have hg₀d : g₀.natDegree = n := by rw [natDegree_sub_eq_left_of_natDegree_lt hlt, hgsd]
  have hg₀2 : g₀.coeff 2 = 0 := by
    simp only [g₀, coeff_sub, coeff_C_mul]
    have : q.coeff 2 = 1 := by rw [← hqd]; exact hqm
    rw [this, mul_one, sub_self]
  -- `E(g₀) = (4a²)^{2n-1} Res(gs, gs')`
  have hgsa : gs.eval (-a) = 0 := by simp [gs]
  have hg₀a : g₀.eval (-a) = -(c₂ * (4 * a ^ 2)) := by
    simp only [g₀, q, eval_sub, eval_mul, eval_C, eval_pow, eval_X, hgsa]; ring
  have hh : C (4 * a ^ 2) * g₀ - C (g₀.eval (-a)) * q = C (4 * a ^ 2) * gs := by
    rw [hg₀a]; simp only [g₀, C_neg, C_mul]; ring
  have hE : Eres n a g₀ = (4 * a ^ 2) ^ (n - 1) * (4 * a ^ 2) ^ n *
      resultant gs gs.derivative n (n - 1) := by
    unfold Eres
    rw [hh, derivative_mul, derivative_C, zero_mul, zero_add, resultant_C_mul_left,
      resultant_C_mul_right]; ring
  have hres : resultant gs gs.derivative n (n - 1) ≠ 0 := by
    intro h0
    have hmap := congrArg (Int.castRingHom ℚ) h0
    rw [map_zero, ← resultant_map_map, ← derivative_map] at hmap
    set gq := gs.map (Int.castRingHom ℚ)
    have hgqd : gq.natDegree = n := by
      rw [natDegree_map_eq_of_injective (RingHom.injective_int _), hgsd]
    have hsep : gq.Separable := by
      have e : gq = (X + C (a : ℚ)) * (X ^ (n - 1) - C 1) := by simp [gq, gs]
      rw [e]
      refine (separable_X_add_C _).mul (separable_X_pow_sub_C 1
        (by exact_mod_cast (show n - 1 ≠ 0 by omega)) one_ne_zero) ?_
      rw [show (X + C (a : ℚ)) = X - C (-(a : ℚ)) by simp]
      rw [(irreducible_X_sub_C _).coprime_iff_not_dvd, dvd_iff_isRoot]
      simp only [IsRoot, eval_sub, eval_pow, eval_X, eval_C]
      intro h
      have h1 : |(-(a : ℚ)) ^ (n - 1)| = 1 := by rw [sub_eq_zero.1 h, abs_one]
      rw [abs_pow, abs_neg] at h1
      have h2 : (2 : ℚ) ≤ |(a : ℚ)| := by exact_mod_cast ha
      have h3 : (2 : ℚ) ^ (n - 1) ≤ |(a : ℚ)| ^ (n - 1) := pow_le_pow_left₀ (by norm_num) h2 _
      have h4 : (2 : ℚ) ≤ 2 ^ (n - 1) := by
        calc (2 : ℚ) = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (n - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
    have := resultant_ne_zero gq gq.derivative hsep
    rw [hgqd, natDegree_derivative, hgqd] at this
    exact this hmap
  have hE0 : Eres n a g₀ ≠ 0 := by
    rw [hE]
    have : (4 : ℤ) * a ^ 2 ≠ 0 := by positivity
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ this) (pow_ne_zero _ this)) hres
  intro h0
  apply hE0
  have := congrArg (MvPolynomial.eval (fun i : Fin (mdim n mon - 1) => g₀.coeff (idx2 i))) h0
  rw [eval_Egen, map_zero, ← eq_g0x (by omega) hg₀d (fun _ => hg₀m) hg₀2] at this
  exact this

end BTwisted
