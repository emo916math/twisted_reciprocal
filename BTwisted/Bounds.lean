import BTwisted.TauAlg

/-!
# Elementary bounds: coefficients of `g` against `Ht_b(τ_b g)`, and lattice-point boxes

* `exists_coeff_bound'`: the coefficients of `g` are `O(Ht_b(τ_b g))` (for `b ≠ 0`);
* `rbox`: integer polynomials of degree `< k` with coefficients bounded by `T`; it is finite and
  has at most `(3T)ᵏ` elements when `T ≥ 1`.
-/

open Polynomial

namespace BTwisted

/-! ### Coefficients of `g` are bounded by those of `τ_b g` -/

lemma tau_succ {R : Type*} [CommRing R] (n : ℕ) (b : R) (g : R[X]) :
    tau (n + 1) b g = X * tau n b g + C (g.coeff (n + 1)) * (X ^ 2 + C b) ^ (n + 1) := by
  rw [tau, Finset.sum_range_succ, tau, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro i hi
    simp only [Finset.mem_range] at hi
    rw [show n + 1 - i = (n - i) + 1 by omega, pow_succ]
    ring
  · simp

/-- Bound on `|(coeff)|` of a polynomial by the sum of the absolute values of its coefficients. -/
lemma abs_coeff_le_sum (Q : ℤ[X]) (m : ℕ) :
    |(Q.coeff m : ℝ)| ≤ ∑ j ∈ Finset.range (Q.natDegree + 1), |(Q.coeff j : ℝ)| := by
  by_cases hm : m ≤ Q.natDegree
  · exact Finset.single_le_sum (f := fun j => |(Q.coeff j : ℝ)|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.2 (by omega))
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), Int.cast_zero, abs_zero]
    exact Finset.sum_nonneg fun _ _ => abs_nonneg _

lemma coeff_bound_aux (b : ℤ) : ∀ n : ℕ, ∃ K : ℝ, 1 ≤ K ∧ ∀ (g : ℤ[X]) (A : ℝ),
    (∀ m, |((tau n b g).coeff m : ℝ)| ≤ A) → ∀ i ≤ n, |(g.coeff i : ℝ)| ≤ K * A
  | 0 => ⟨1, le_rfl, fun g A h i hi => by
      obtain rfl : i = 0 := by omega
      simpa [tau] using h 0⟩
  | n + 1 => by
      obtain ⟨K, hK1, hK⟩ := coeff_bound_aux b n
      set Q : ℤ[X] := (X ^ 2 + C b) ^ (n + 1) with hQ
      set M : ℝ := ∑ j ∈ Finset.range (Q.natDegree + 1), |(Q.coeff j : ℝ)|
      have hM : ∀ m, |(Q.coeff m : ℝ)| ≤ M := abs_coeff_le_sum Q
      have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
      have hQm : Q.Monic := (quad_monic b).pow _
      have hQd : Q.natDegree = 2 * (n + 1) := by
        rw [hQ, (quad_monic b).natDegree_pow, natDegree_X_pow_add_C]; ring
      refine ⟨K * (1 + M), by nlinarith, fun g A h i hi => ?_⟩
      have hA : 0 ≤ A := (abs_nonneg _).trans (h 0)
      have hdeg : (X * tau n b g).natDegree < 2 * (n + 1) := by
        have := (recipC_tau n b g).1
        have := natDegree_mul_le (p := (X : ℤ[X])) (q := tau n b g)
        have := natDegree_X_le (R := ℤ)
        omega
      -- the top coefficient
      have htop : |(g.coeff (n + 1) : ℝ)| ≤ A := by
        have := h (2 * (n + 1))
        rw [tau_succ, coeff_add, coeff_eq_zero_of_natDegree_lt hdeg, coeff_C_mul, ← hQd,
          ← leadingCoeff, hQm.leadingCoeff] at this
        simpa using this
      -- the lower coefficients, from `τ_n g`
      have hlow : ∀ m, |((tau n b g).coeff m : ℝ)| ≤ A * (1 + M) := by
        intro m
        have e : (tau n b g).coeff m =
            (tau (n + 1) b g).coeff (m + 1) - g.coeff (n + 1) * Q.coeff (m + 1) := by
          rw [tau_succ, coeff_add, coeff_X_mul, coeff_C_mul]; ring
        rw [e]
        push_cast
        calc |((tau (n + 1) b g).coeff (m + 1) : ℝ) - (g.coeff (n + 1) : ℝ) * (Q.coeff (m + 1) : ℝ)|
            ≤ |((tau (n + 1) b g).coeff (m + 1) : ℝ)| +
                |(g.coeff (n + 1) : ℝ)| * |(Q.coeff (m + 1) : ℝ)| := by
              rw [← abs_mul]; exact abs_sub _ _
          _ ≤ A + A * M := by
              gcongr
              · exact h _
              · exact hM _
          _ = A * (1 + M) := by ring
      rcases (Nat.lt_succ_iff.1 (Nat.lt_succ_of_le hi)).lt_or_eq with hi' | rfl
      · calc |(g.coeff i : ℝ)| ≤ K * (A * (1 + M)) := hK g _ hlow i (by omega)
          _ = K * (1 + M) * A := by ring
      · calc |(g.coeff (n + 1) : ℝ)| ≤ A := htop
          _ = 1 * A := (one_mul _).symm
          _ ≤ K * (1 + M) * A := by gcongr; nlinarith

/-- For `b ≠ 0` and `deg f ≤ 2n`, every coefficient of `f` is at most `Ht_b(f)` in size. -/
lemma abs_coeff_le_htB {n : ℕ} {b : ℤ} (hb : b ≠ 0) {f : ℤ[X]} (hf : f.natDegree ≤ 2 * n)
    (m : ℕ) : |(f.coeff m : ℝ)| ≤ htB n b f := by
  by_cases hm : m ≤ 2 * n
  · unfold htB
    apply Real.abs_le_sqrt
    have hb1 : (1 : ℝ) ≤ |(b : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hb
    calc (f.coeff m : ℝ) ^ 2 ≤ |(b : ℝ)| ^ m * (f.coeff m : ℝ) ^ 2 :=
          le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ hb1)
      _ ≤ ∑ i ∈ Finset.range (2 * n + 1), |(b : ℝ)| ^ i * ((f.coeff i : ℤ) : ℝ) ^ 2 :=
          Finset.single_le_sum (f := fun i => |(b : ℝ)| ^ i * ((f.coeff i : ℤ) : ℝ) ^ 2)
            (fun i _ => by positivity) (Finset.mem_range.2 (by omega))
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), Int.cast_zero, abs_zero]
    exact Real.sqrt_nonneg _

lemma htB_nonneg (n : ℕ) (b : ℤ) (f : ℤ[X]) : 0 ≤ htB n b f := Real.sqrt_nonneg _

/-- The coefficients of `g` are bounded by a constant times `Ht_b(τ_b g)`. -/
theorem exists_coeff_bound' (n : ℕ) {b : ℤ} (hb : b ≠ 0) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ g : ℤ[X], g.natDegree ≤ n → ∀ i,
      |((g.coeff i : ℤ) : ℝ)| ≤ K * htB n b (tau n b g) := by
  obtain ⟨K, hK, h⟩ := coeff_bound_aux b n
  refine ⟨K, hK, fun g hg i => ?_⟩
  by_cases hi : i ≤ n
  · exact h g _ (abs_coeff_le_htB hb (recipC_tau n b g).1) i hi
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), Int.cast_zero, abs_zero]
    exact mul_nonneg (by linarith) (htB_nonneg _ _ _)

/-! ### Boxes of integer polynomials -/

/-- Integer polynomials whose coefficients vanish from degree `k` on and are bounded by `T`. -/
def rbox (k : ℕ) (T : ℝ) : Set ℤ[X] :=
  {g | (∀ i, k ≤ i → g.coeff i = 0) ∧ ∀ i, |(g.coeff i : ℝ)| ≤ T}

/-- The polynomial with coefficient vector `v`. -/
noncomputable def ofVec {k : ℕ} (v : Fin k → ℤ) : ℤ[X] := ∑ i : Fin k, C (v i) * X ^ (i : ℕ)

lemma rbox_subset (k : ℕ) (T : ℝ) :
    rbox k T ⊆ ((Fintype.piFinset fun _ : Fin k =>
      Finset.Icc (-(⌊T⌋₊ : ℤ)) ⌊T⌋₊).image ofVec : Set ℤ[X]) := by
  rintro g ⟨h0, hT⟩
  simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Fintype.mem_piFinset,
    Finset.mem_Icc]
  refine ⟨fun i => g.coeff i, fun i => ?_, ?_⟩
  · have h1 : ((g.coeff i).natAbs : ℝ) ≤ T := by
      rw [Nat.cast_natAbs, Int.cast_abs]; exact hT i
    have h2 : (g.coeff i).natAbs ≤ ⌊T⌋₊ := Nat.le_floor h1
    show -(⌊T⌋₊ : ℤ) ≤ g.coeff i ∧ g.coeff i ≤ ⌊T⌋₊
    omega
  · ext m
    simp only [ofVec, finsetSum_coeff, coeff_C_mul_X_pow]
    rw [Fin.sum_univ_eq_sum_range (fun i => if m = i then g.coeff i else 0)]
    rw [Finset.sum_ite_eq]
    split_ifs with hm
    · rfl
    · simp only [Finset.mem_range, not_lt] at hm
      exact (h0 m hm).symm

lemma rbox_finite (k : ℕ) (T : ℝ) : (rbox k T).Finite :=
  (Finset.finite_toSet _).subset (rbox_subset k T)

lemma rbox_ncard_le (k : ℕ) {T : ℝ} (hT : 1 ≤ T) : ((rbox k T).ncard : ℝ) ≤ (3 * T) ^ k := by
  have h1 := Set.ncard_le_ncard (rbox_subset k T) (Finset.finite_toSet _)
  rw [Set.ncard_coe_finset] at h1
  have h2 := (Finset.card_image_le (f := ofVec) (s := Fintype.piFinset fun _ : Fin k =>
      Finset.Icc (-(⌊T⌋₊ : ℤ)) ⌊T⌋₊))
  rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Int.card_Icc] at h2
  have h3 : ((⌊T⌋₊ : ℤ) + 1 - -(⌊T⌋₊ : ℤ)).toNat = 2 * ⌊T⌋₊ + 1 := by omega
  rw [h3] at h2
  have h4 : ((2 * ⌊T⌋₊ + 1 : ℕ) : ℝ) ≤ 3 * T := by
    push_cast
    have := Nat.floor_le (show (0 : ℝ) ≤ T by linarith)
    linarith
  calc ((rbox k T).ncard : ℝ) ≤ ((2 * ⌊T⌋₊ + 1) ^ k : ℕ) := by exact_mod_cast h1.trans h2
    _ ≤ (3 * T) ^ k := by push_cast at h4 ⊢; gcongr

end BTwisted
