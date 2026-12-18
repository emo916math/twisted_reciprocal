import BTwisted.Reduction

/-!
# Algebra of the map `τ_b`

`τ_b(g) = ∑_{i ≤ n} gᵢ X^{n-i} (X² + b)ⁱ` over an arbitrary commutative ring. We show:

* `τ_b` is additive, and upper-triangular unipotent with respect to the bases `Xⁱ` and
  `X^{n-i}(X² + b)ⁱ`: if `deg g = k ≤ n` then `deg τ_b(g) = n + k` with the same leading
  coefficient (`natDegree_tau`, `leadingCoeff_tau`);
* hence `τ_b` is injective on polynomials of degree `≤ n`;
* `τ_b(g)` is `b`-reciprocal about the centre `n` (`recipC_tau`);
* conversely every polynomial that is `b`-reciprocal about `n` is some `τ_b(g)`
  (`exists_tau_of_recipC`).
-/

open Polynomial

namespace BTwisted

variable {R : Type*} [CommRing R]

/-! ### The basis `X^{n-i} (X² + b)ⁱ` -/

/-- The polynomial `X^{n-i} (X² + b)ⁱ`, so that `τ_b(g) = ∑ gᵢ · tauBasis n b i`. -/
noncomputable def tauBasis (n : ℕ) (b : R) (i : ℕ) : R[X] := X ^ (n - i) * (X ^ 2 + C b) ^ i

lemma quad_monic (b : R) : (X ^ 2 + C b : R[X]).Monic := monic_X_pow_add_C b two_ne_zero

lemma tauBasis_monic (n : ℕ) (b : R) (i : ℕ) : (tauBasis n b i).Monic :=
  (monic_X_pow _).mul ((quad_monic b).pow i)

lemma natDegree_tauBasis [Nontrivial R] {n i : ℕ} (b : R) (hi : i ≤ n) :
    (tauBasis n b i).natDegree = n + i := by
  rw [tauBasis, (monic_X_pow _).natDegree_mul ((quad_monic b).pow i), natDegree_X_pow,
    (quad_monic b).natDegree_pow, natDegree_X_pow_add_C]
  omega

lemma tau_eq_sum (n : ℕ) (b : R) (g : R[X]) :
    tau n b g = ∑ i ∈ Finset.range (n + 1), C (g.coeff i) * tauBasis n b i := by
  simp only [tau, tauBasis, mul_assoc]

lemma coeff_tau (n : ℕ) (b : R) (g : R[X]) (m : ℕ) :
    (tau n b g).coeff m = ∑ i ∈ Finset.range (n + 1), g.coeff i * (tauBasis n b i).coeff m := by
  rw [tau_eq_sum, finsetSum_coeff]
  simp only [coeff_C_mul]

/-! ### Linearity -/

@[simp] lemma tau_zero (n : ℕ) (b : R) : tau n b (0 : R[X]) = 0 := by simp [tau]

lemma tau_add (n : ℕ) (b : R) (g h : R[X]) : tau n b (g + h) = tau n b g + tau n b h := by
  simp only [tau_eq_sum, coeff_add, C_add, add_mul, Finset.sum_add_distrib]

lemma tau_neg (n : ℕ) (b : R) (g : R[X]) : tau n b (-g) = -tau n b g := by
  simp only [tau_eq_sum, coeff_neg, C_neg, neg_mul, Finset.sum_neg_distrib]

lemma tau_sub (n : ℕ) (b : R) (g h : R[X]) : tau n b (g - h) = tau n b g - tau n b h := by
  rw [sub_eq_add_neg, tau_add, tau_neg, ← sub_eq_add_neg]

lemma tau_C_mul (n : ℕ) (b a : R) (g : R[X]) : tau n b (C a * g) = C a * tau n b g := by
  simp only [tau_eq_sum, coeff_C_mul, C_mul, Finset.mul_sum, mul_assoc]

lemma tau_C_mul_X_pow {n k : ℕ} (b a : R) (hk : k ≤ n) :
    tau n b (C a * X ^ k) = C a * tauBasis n b k := by
  rw [tau_eq_sum, Finset.sum_eq_single k]
  · simp
  · intro i _ hik
    simp [hik]
  · intro h
    simp at h
    omega

/-! ### Triangularity -/

/-- If `deg g ≤ k ≤ n` then `deg τ_b(g) ≤ n + k` and the coefficient of `X^{n+k}` in `τ_b(g)`
is `g_k`. -/
lemma tau_natDegree_le_and_coeff [Nontrivial R] {n k : ℕ} (b : R) {g : R[X]} (hk : k ≤ n)
    (hg : g.natDegree ≤ k) :
    (tau n b g).natDegree ≤ n + k ∧ (tau n b g).coeff (n + k) = g.coeff k := by
  constructor
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro N hN
    rw [coeff_tau]
    apply Finset.sum_eq_zero
    intro i hi
    simp only [Finset.mem_range] at hi
    rcases le_or_gt i k with hik | hik
    · rw [coeff_eq_zero_of_natDegree_lt (p := tauBasis n b i), mul_zero]
      rw [natDegree_tauBasis b (by omega)]
      exact_mod_cast (show n + i < N by omega)
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
  · rw [coeff_tau, Finset.sum_eq_single k]
    · have h := tauBasis_monic n b k
      rw [Monic, leadingCoeff, natDegree_tauBasis b hk] at h
      rw [h, mul_one]
    · intro i hi hik
      simp only [Finset.mem_range] at hi
      rcases lt_or_gt_of_ne hik with hlt | hlt
      · rw [coeff_eq_zero_of_natDegree_lt (p := tauBasis n b i), mul_zero]
        rw [natDegree_tauBasis b (by omega)]
        omega
      · rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
    · intro h
      simp at h
      omega

lemma natDegree_tau [Nontrivial R] {n : ℕ} (b : R) {g : R[X]} (hg : g.natDegree ≤ n)
    (hg0 : g ≠ 0) : (tau n b g).natDegree = n + g.natDegree := by
  obtain ⟨h1, h2⟩ := tau_natDegree_le_and_coeff b hg le_rfl
  apply le_antisymm h1
  apply le_natDegree_of_ne_zero
  rw [h2]
  exact leadingCoeff_ne_zero.2 hg0

lemma leadingCoeff_tau [Nontrivial R] {n : ℕ} (b : R) {g : R[X]} (hg : g.natDegree ≤ n)
    (hg0 : g ≠ 0) : (tau n b g).leadingCoeff = g.leadingCoeff := by
  rw [leadingCoeff, natDegree_tau b hg hg0]
  exact (tau_natDegree_le_and_coeff b hg le_rfl).2

lemma tau_eq_zero_iff [Nontrivial R] {n : ℕ} (b : R) {g : R[X]} (hg : g.natDegree ≤ n) :
    tau n b g = 0 ↔ g = 0 := by
  constructor
  · intro h
    by_contra hg0
    have := leadingCoeff_tau b hg hg0
    rw [h, leadingCoeff_zero] at this
    exact hg0 (leadingCoeff_eq_zero.1 this.symm)
  · rintro rfl
    exact tau_zero n b

lemma tau_injOn' [Nontrivial R] (n : ℕ) (b : R) :
    Set.InjOn (tau n b) {g : R[X] | g.natDegree ≤ n} := by
  intro g hg h hh e
  have hd : (g - h).natDegree ≤ n := (natDegree_sub_le _ _).trans (max_le hg hh)
  rw [← sub_eq_zero, ← tau_eq_zero_iff b hd, tau_sub, e, sub_self]

lemma monic_tau_iff' [Nontrivial R] {n : ℕ} (b : R) {g : R[X]} (hg : g.natDegree = n) :
    (tau n b g).Monic ↔ g.Monic := by
  by_cases hg0 : g = 0
  · subst hg0
    simp
  · rw [Monic, Monic, leadingCoeff_tau b hg.le hg0]

/-! ### Reciprocity about a centre -/

/-- `f` has degree `≤ 2c` and is `b`-reciprocal about `c`: `f_{c-k} = bᵏ f_{c+k}` for `k ≤ c`. -/
def RecipC (c : ℕ) (b : R) (f : R[X]) : Prop :=
  f.natDegree ≤ 2 * c ∧ ∀ k ≤ c, f.coeff (c - k) = b ^ k * f.coeff (c + k)

lemma recipC_zero (c : ℕ) (b : R) : RecipC c b (0 : R[X]) := by
  simp [RecipC]

lemma recipC_one (b : R) : RecipC 0 b (1 : R[X]) := by
  refine ⟨by simp, fun k hk => ?_⟩
  obtain rfl : k = 0 := by omega
  simp

lemma RecipC.add {c : ℕ} {b : R} {f h : R[X]} (hf : RecipC c b f) (hh : RecipC c b h) :
    RecipC c b (f + h) :=
  ⟨(natDegree_add_le _ _).trans (max_le hf.1 hh.1), fun k hk => by
    rw [coeff_add, coeff_add, hf.2 k hk, hh.2 k hk, mul_add]⟩

lemma RecipC.C_mul {c : ℕ} {b : R} {f : R[X]} (hf : RecipC c b f) (a : R) :
    RecipC c b (C a * f) :=
  ⟨(natDegree_C_mul_le _ _).trans hf.1, fun k hk => by
    rw [coeff_C_mul, coeff_C_mul, hf.2 k hk]; ring⟩

lemma RecipC.sub {c : ℕ} {b : R} {f h : R[X]} (hf : RecipC c b f) (hh : RecipC c b h) :
    RecipC c b (f - h) := by
  have := hf.add (hh.C_mul (-1))
  simpa [sub_eq_add_neg] using this

lemma recipC_sum {ι : Type*} {c : ℕ} {b : R} (s : Finset ι) (f : ι → R[X])
    (hf : ∀ i ∈ s, RecipC c b (f i)) : RecipC c b (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using recipC_zero c b
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma coeff_quad_mul (b : R) (f : R[X]) (j : ℕ) :
    ((X ^ 2 + C b) * f).coeff j = (if 2 ≤ j then f.coeff (j - 2) else 0) + b * f.coeff j := by
  rw [add_mul, coeff_add, coeff_X_pow_mul', coeff_C_mul]

lemma RecipC.quad_mul {c : ℕ} {b : R} {f : R[X]} (hf : RecipC c b f) :
    RecipC (c + 1) b ((X ^ 2 + C b) * f) := by
  have hdeg : ∀ m, 2 * c < m → f.coeff m = 0 := fun m hm =>
    coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hf.1 hm)
  refine ⟨?_, fun k hk => ?_⟩
  · refine (natDegree_mul_le).trans ?_
    have : (X ^ 2 + C b : R[X]).natDegree ≤ 2 := natDegree_add_le_of_degree_le
      (natDegree_X_pow_le 2) (by simp)
    have := hf.1
    omega
  · rcases k with _ | k
    · simp
    · have hR : ((X ^ 2 + C b) * f).coeff (c + 1 + (k + 1)) =
          f.coeff (c + k) + b * f.coeff (c + k + 2) := by
        rw [coeff_quad_mul, ite_cond_eq_true _ _ (eq_true (by omega)),
          show c + 1 + (k + 1) - 2 = c + k by omega, show c + 1 + (k + 1) = c + k + 2 by omega]
      have hL : ((X ^ 2 + C b) * f).coeff (c + 1 - (k + 1)) =
          (if k + 2 ≤ c then f.coeff (c - (k + 2)) else 0) + b * f.coeff (c - k) := by
        rw [coeff_quad_mul, show c + 1 - (k + 1) = c - k by omega]
        congr 1
        by_cases h : k + 2 ≤ c
        · rw [if_pos (by omega), if_pos h, show c - k - 2 = c - (k + 2) by omega]
        · rw [if_neg (by omega), if_neg h]
      rw [hR, hL, hf.2 k (by omega)]
      split_ifs with h2
      · rw [hf.2 (k + 2) h2, show c + (k + 2) = c + k + 2 by omega]
        ring
      · rw [hdeg (c + k + 2) (by omega)]
        ring

lemma RecipC.X_pow_mul {c : ℕ} {b : R} {f : R[X]} (hf : RecipC c b f) (s : ℕ) :
    RecipC (c + s) b (X ^ s * f) := by
  refine ⟨(natDegree_mul_le).trans ?_, fun k hk => ?_⟩
  · have := natDegree_X_pow_le (R := R) s
    have := hf.1
    omega
  · have hR : (X ^ s * f).coeff (c + s + k) = f.coeff (c + k) := by
      rw [coeff_X_pow_mul', if_pos (by omega), show c + s + k - s = c + k by omega]
    rw [hR, coeff_X_pow_mul']
    rcases le_or_gt k c with hkc | hkc
    · rw [if_pos (by omega), show c + s - k - s = c - k by omega, hf.2 k hkc]
    · rw [if_neg (by omega),
        coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hf.1 (by omega)), mul_zero]

lemma recipC_quad_pow (b : R) (i : ℕ) : RecipC i b ((X ^ 2 + C b) ^ i) := by
  induction i with
  | zero => simpa using recipC_one b
  | succ i ih => rw [pow_succ']; exact ih.quad_mul

lemma recipC_tauBasis {n i : ℕ} (b : R) (hi : i ≤ n) : RecipC n b (tauBasis n b i) := by
  have := (recipC_quad_pow b i).X_pow_mul (n - i)
  rwa [show i + (n - i) = n by omega] at this

lemma recipC_tau (n : ℕ) (b : R) (g : R[X]) : RecipC n b (tau n b g) := by
  rw [tau_eq_sum]
  exact recipC_sum _ _ fun i hi =>
    (recipC_tauBasis b (by simp at hi; omega)).C_mul _

/-- A polynomial reciprocal about `c` whose coefficients from `X^c` on vanish is zero. -/
lemma RecipC.eq_zero {c : ℕ} {b : R} {f : R[X]} (hf : RecipC c b f)
    (h : ∀ m, c ≤ m → f.coeff m = 0) : f = 0 := by
  ext m
  rcases le_or_gt c m with hm | hm
  · exact h m hm
  · rw [show m = c - (c - m) by omega, hf.2 _ (by omega), h _ (by omega), mul_zero,
      coeff_zero]

/-- Every polynomial reciprocal about `n` is `τ_b(g)` for some `g` of degree `≤ n`. -/
lemma exists_tau_of_recipC [Nontrivial R] {n : ℕ} {b : R} :
    ∀ k ≤ n + 1, ∀ f : R[X], RecipC n b f → (∀ m, n + k ≤ m → f.coeff m = 0) →
      ∃ g : R[X], (∀ m, k ≤ m → g.coeff m = 0) ∧ tau n b g = f := by
  intro k
  induction k with
  | zero =>
    intro _ f hf h
    exact ⟨0, by simp, by rw [tau_zero, hf.eq_zero (by simpa using h)]⟩
  | succ k ih =>
    intro hk f hf h
    set a := f.coeff (n + k)
    have hP := tauBasis_monic n b k
    have hPd := natDegree_tauBasis b (show k ≤ n by omega)
    obtain ⟨g', hg', e⟩ := ih (by omega) (f - C a * tauBasis n b k)
      (hf.sub ((recipC_tauBasis b (by omega)).C_mul a)) (by
        intro m hm
        rw [coeff_sub, coeff_C_mul]
        rcases hm.lt_or_eq with hm | rfl
        · rw [h m (by omega), coeff_eq_zero_of_natDegree_lt (by omega)]
          ring
        · rw [Monic, leadingCoeff, hPd] at hP
          rw [hP]
          ring)
    refine ⟨g' + C a * X ^ k, fun m hm => ?_, ?_⟩
    · rw [coeff_add, hg' m (by omega), coeff_C_mul_X_pow, if_neg (by omega), add_zero]
    · rw [tau_add, e, tau_C_mul_X_pow b a (by omega), sub_add_cancel]

lemma exists_tau_of_recipC' [Nontrivial R] {n : ℕ} {b : R} {f : R[X]} (hf : RecipC n b f) :
    ∃ g : R[X], g.natDegree ≤ n ∧ tau n b g = f := by
  obtain ⟨g, hg, e⟩ := exists_tau_of_recipC (n + 1) le_rfl f hf (fun m hm =>
    coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hf.1 (by omega)))
  refine ⟨g, ?_, e⟩
  rw [natDegree_le_iff_coeff_eq_zero]
  intro N hN
  exact hg N (by exact_mod_cast hN)

end BTwisted
