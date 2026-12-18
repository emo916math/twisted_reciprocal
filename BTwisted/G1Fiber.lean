import BTwisted.Basic

/-!
# Section 3: fibre coordinates `(X, Y, c₂, …, cₙ)`

For `g = ∑ cⱼ zʲ` of degree `≤ n`, the linear functionals `X(g) = evenC n b g` and
`Y(g) = oddC n b g` together with `c₂, …, cₙ` are coordinates on polynomials of degree `≤ n`
(the change of coordinates `(c₀, …, cₙ) ↦ (X, Y, c₂, …, cₙ)` is unipotent). `gOf n b X Y w` is the
polynomial with coordinates `(X, Y, w)`.
-/

open Polynomial
open scoped Pointwise

namespace BTwisted

section Algebra

variable {R : Type*} [CommRing R]

/-! ### Linearity of `X(g)` and `Y(g)` -/

lemma evenC_add (n : ℕ) (b : R) (g h : R[X]) :
    evenC n b (g + h) = evenC n b g + evenC n b h := by
  simp only [evenC, coeff_add, add_mul, Finset.sum_add_distrib]

lemma oddC_add (n : ℕ) (b : R) (g h : R[X]) :
    oddC n b (g + h) = oddC n b g + oddC n b h := by
  simp only [oddC, coeff_add, add_mul, Finset.sum_add_distrib]

lemma evenC_C_mul (n : ℕ) (b a : R) (g : R[X]) : evenC n b (C a * g) = a * evenC n b g := by
  simp only [evenC, coeff_C_mul, Finset.mul_sum, mul_assoc]

lemma oddC_C_mul (n : ℕ) (b a : R) (g : R[X]) : oddC n b (C a * g) = a * oddC n b g := by
  simp only [oddC, coeff_C_mul, Finset.mul_sum, mul_assoc]

@[simp] lemma evenC_C (n : ℕ) (b a : R) : evenC n b (C a) = a := by
  rw [evenC, Finset.sum_eq_single 0] <;> simp [coeff_C]
  intro j _ hj; simp [hj]

@[simp] lemma oddC_C (n : ℕ) (b a : R) : oddC n b (C a) = 0 := by
  simp [oddC, coeff_C]

@[simp] lemma evenC_C_mul_X (n : ℕ) (b a : R) : evenC n b (C a * X) = 0 := by
  simp only [evenC, coeff_C_mul_X]
  apply Finset.sum_eq_zero
  intro j _
  rw [if_neg (by omega), zero_mul]

@[simp] lemma oddC_C_mul_X (n : ℕ) (b a : R) : oddC n b (C a * X) = a := by
  rw [oddC, Finset.sum_eq_single 0]
  · simp [coeff_C_mul_X]
  · intro j _ hj; rw [coeff_C_mul_X, if_neg (by omega), zero_mul]
  · simp

lemma map_evenC {S : Type*} [CommRing S] (φ : R →+* S) (n : ℕ) (b : R) (g : R[X]) :
    φ (evenC n b g) = evenC n (φ b) (g.map φ) := by
  simp [evenC, map_sum, coeff_map, map_ofNat]

lemma map_oddC {S : Type*} [CommRing S] (φ : R →+* S) (n : ℕ) (b : R) (g : R[X]) :
    φ (oddC n b g) = oddC n (φ b) (g.map φ) := by
  simp [oddC, map_sum, coeff_map, map_ofNat]

/-! ### The polynomial with given coordinates -/

/-- The polynomial `∑_{k} wₖ z^{k+2}` (coefficients in degrees `2, …, n`). -/
noncomputable def upperPoly (n : ℕ) (w : Fin (n - 1) → R) : R[X] :=
  ∑ k : Fin (n - 1), C (w k) * X ^ ((k : ℕ) + 2)

/-- `g_{X,Y,w}`: the polynomial with coefficients `w` in degrees `2, …, n` and `X(g) = x`,
`Y(g) = y`. -/
noncomputable def gOf (n : ℕ) (b : R) (x y : R) (w : Fin (n - 1) → R) : R[X] :=
  upperPoly n w + C (x - evenC n b (upperPoly n w)) + C (y - oddC n b (upperPoly n w)) * X

lemma coeff_upperPoly (n : ℕ) (w : Fin (n - 1) → R) (m : ℕ) :
    (upperPoly n w).coeff m = if h : 2 ≤ m ∧ m - 2 < n - 1 then w ⟨m - 2, h.2⟩ else 0 := by
  rw [upperPoly, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨m - 2, h.2⟩]
    · rw [if_pos (by simp; omega)]
    · intro k _ hk
      rw [if_neg]
      intro e; apply hk; ext; simp; omega
    · simp
  · apply Finset.sum_eq_zero
    intro k _
    rw [if_neg]
    intro e; apply h; have := k.2; omega

lemma upperPoly_add (n : ℕ) (w w' : Fin (n - 1) → R) :
    upperPoly n (w + w') = upperPoly n w + upperPoly n w' := by
  simp only [upperPoly, Pi.add_apply, C_add, add_mul, Finset.sum_add_distrib]

lemma upperPoly_smul (n : ℕ) (a : R) (w : Fin (n - 1) → R) :
    upperPoly n (a • w) = C a * upperPoly n w := by
  simp only [upperPoly, Pi.smul_apply, smul_eq_mul, C_mul, Finset.mul_sum, mul_assoc]

@[simp] lemma evenC_gOf (n : ℕ) (b x y : R) (w : Fin (n - 1) → R) :
    evenC n b (gOf n b x y w) = x := by
  rw [gOf, evenC_add, evenC_add, evenC_C, evenC_C_mul_X]; ring

@[simp] lemma oddC_gOf (n : ℕ) (b x y : R) (w : Fin (n - 1) → R) :
    oddC n b (gOf n b x y w) = y := by
  rw [gOf, oddC_add, oddC_add, oddC_C, oddC_C_mul_X]; ring

lemma coeff_gOf (n : ℕ) (b x y : R) (w : Fin (n - 1) → R) (k : Fin (n - 1)) :
    (gOf n b x y w).coeff ((k : ℕ) + 2) = w k := by
  simp only [gOf, coeff_add, coeff_C, coeff_C_mul_X, coeff_upperPoly]
  rw [dif_pos ⟨by omega, by simp⟩]
  simp

lemma gOf_add (n : ℕ) (b x y x' y' : R) (w w' : Fin (n - 1) → R) :
    gOf n b (x + x') (y + y') (w + w') = gOf n b x y w + gOf n b x' y' w' := by
  simp only [gOf, upperPoly_add, evenC_add, oddC_add, C_add, C_sub]
  ring

lemma gOf_smul (n : ℕ) (b a x y : R) (w : Fin (n - 1) → R) :
    gOf n b (a * x) (a * y) (a • w) = C a * gOf n b x y w := by
  simp only [gOf, upperPoly_smul, evenC_C_mul, oddC_C_mul, C_mul, C_sub]
  ring

lemma map_upperPoly {S : Type*} [CommRing S] (φ : R →+* S) (n : ℕ) (w : Fin (n - 1) → R) :
    (upperPoly n w).map φ = upperPoly n (φ ∘ w) := by
  simp [upperPoly, Polynomial.map_sum]

lemma map_gOf {S : Type*} [CommRing S] (φ : R →+* S) (n : ℕ) (b x y : R)
    (w : Fin (n - 1) → R) : (gOf n b x y w).map φ = gOf n (φ b) (φ x) (φ y) (φ ∘ w) := by
  simp only [gOf, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
    map_sub φ, map_evenC φ, map_oddC φ, map_upperPoly]

lemma natDegree_gOf_le (n : ℕ) (hn : 1 ≤ n) (b x y : R) (w : Fin (n - 1) → R) :
    (gOf n b x y w).natDegree ≤ n := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro N hN
  have hN' : n < N := by exact_mod_cast hN
  simp only [gOf, coeff_add, coeff_C, coeff_C_mul_X, coeff_upperPoly]
  rw [dif_neg (by omega), if_neg (by omega), if_neg (by omega)]
  simp

/-- Every `g` of degree `≤ n` has coordinates `(X(g), Y(g), g₂, …, gₙ)`. -/
lemma gOf_eta {n : ℕ} (hn : 1 ≤ n) (b : R) {g : R[X]} (hg : g.natDegree ≤ n) :
    gOf n b (evenC n b g) (oddC n b g) (fun k => g.coeff ((k : ℕ) + 2)) = g := by
  set u := upperPoly n (fun k : Fin (n - 1) => g.coeff ((k : ℕ) + 2))
  have hd : g = u + C (g.coeff 0) + C (g.coeff 1) * X := by
    ext m
    simp only [u, coeff_add, coeff_C, coeff_C_mul_X, coeff_upperPoly]
    rcases m with _ | _ | m
    · simp
    · simp
    · by_cases hm : m + 2 ≤ n
      · rw [dif_pos ⟨by omega, by omega⟩]; simp
      · rw [dif_neg (by omega), coeff_eq_zero_of_natDegree_lt (by omega)]; simp
  have he : evenC n b g = evenC n b u + g.coeff 0 := by
    conv_lhs => rw [hd]
    simp [evenC_add]
  have ho : oddC n b g = oddC n b u + g.coeff 1 := by
    conv_lhs => rw [hd]
    simp [oddC_add]
  calc gOf n b (evenC n b g) (oddC n b g) (fun k => g.coeff ((k : ℕ) + 2))
      = u + C (evenC n b g - evenC n b u) + C (oddC n b g - oddC n b u) * X := rfl
    _ = g := by rw [he, ho, add_sub_cancel_left, add_sub_cancel_left]; exact hd.symm

lemma gOf_injective (n : ℕ) (b : R) {x y x' y' : R} {w w' : Fin (n - 1) → R}
    (h : gOf n b x y w = gOf n b x' y' w') : x = x' ∧ y = y' ∧ w = w' := by
  refine ⟨?_, ?_, ?_⟩
  · have := congrArg (evenC n b) h; simpa using this
  · have := congrArg (oddC n b) h; simpa using this
  · funext k
    have := congrArg (fun p => p.coeff ((k : ℕ) + 2)) h
    simpa [coeff_gOf] using this

end Algebra

section Real

/-! ### The real height and the fibres -/

/-- `Ht_b(τ_b g)²` for a real polynomial `g`. -/
noncomputable def htQ (n : ℕ) (b : ℝ) (g : ℝ[X]) : ℝ :=
  ∑ i ∈ Finset.range (2 * n + 1), |b| ^ i * ((tau n b g).coeff i) ^ 2

/-- `Ht_b(τ_b g)` for a real polynomial `g`. -/
noncomputable def htR (n : ℕ) (b : ℝ) (g : ℝ[X]) : ℝ := Real.sqrt (htQ n b g)

lemma htQ_nonneg (n : ℕ) (b : ℝ) (g : ℝ[X]) : 0 ≤ htQ n b g :=
  Finset.sum_nonneg fun _ _ => by positivity

lemma htB_tau_eq_htR (n : ℕ) (b : ℤ) (g : ℤ[X]) :
    htB n b (tau n b g) = htR n b (g.map (Int.castRingHom ℝ)) := by
  have e : tau n (b : ℝ) (g.map (Int.castRingHom ℝ)) = (tau n b g).map (Int.castRingHom ℝ) := by
    rw [tau_map]; simp
  simp [htB, htR, htQ, e, coeff_map]

lemma htQ_C_mul (n : ℕ) (b a : ℝ) (g : ℝ[X]) : htQ n b (C a * g) = a ^ 2 * htQ n b g := by
  simp only [htQ, tau_C_mul, coeff_C_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _; ring

lemma htR_C_mul (n : ℕ) (b : ℝ) {a : ℝ} (ha : 0 ≤ a) (g : ℝ[X]) :
    htR n b (C a * g) = a * htR n b g := by
  rw [htR, htR, htQ_C_mul, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha]

lemma htQ_convex (n : ℕ) (b : ℝ) (g h : ℝ[X]) {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hac : a + c = 1) :
    htQ n b (C a * g + C c * h) ≤ a * htQ n b g + c * htQ n b h := by
  simp only [htQ, tau_add, tau_C_mul, coeff_add, coeff_C_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have hb : 0 ≤ |b| ^ i := by positivity
  have hc' : c = 1 - a := by linarith
  subst hc'
  have key : (a * (tau n b g).coeff i + (1 - a) * (tau n b h).coeff i) ^ 2 ≤
      a * (tau n b g).coeff i ^ 2 + (1 - a) * (tau n b h).coeff i ^ 2 := by
    nlinarith [mul_nonneg ha hc, sq_nonneg ((tau n b g).coeff i - (tau n b h).coeff i)]
  nlinarith [mul_le_mul_of_nonneg_left key hb]

lemma htR_le_iff {n : ℕ} {b : ℝ} {g : ℝ[X]} {H : ℝ} (hH : 0 ≤ H) :
    htR n b g ≤ H ↔ htQ n b g ≤ H ^ 2 := by
  rw [htR, Real.sqrt_le_left hH]

/-- The fibre `{w : Ht_b(τ_b g_{x,y,w}) ≤ H}` in the free coordinates `c₂, …, cₙ`. -/
def fiberSet (n : ℕ) (b x y H : ℝ) : Set (Fin (n - 1) → ℝ) :=
  {w | htR n b (gOf n b x y w) ≤ H}

/-- `ψ_{n,b}(x, y)`: the `(n-1)`-dimensional volume of the unit-height fibre over `(x, y)`
(equation (3.4) of the paper). -/
noncomputable def psi (n : ℕ) (b x y : ℝ) : ℝ :=
  (MeasureTheory.volume (fiberSet n b x y 1)).toReal

lemma convex_fiberSet (n : ℕ) (b x y H : ℝ) : Convex ℝ (fiberSet n b x y H) := by
  intro w hw w' hw' a c ha hc hac
  have hH : 0 ≤ H := (Real.sqrt_nonneg _).trans hw
  simp only [fiberSet, Set.mem_setOf_eq] at hw hw' ⊢
  rw [htR_le_iff hH] at hw hw' ⊢
  have e : gOf n b x y (a • w + c • w') = C a * gOf n b x y w + C c * gOf n b x y w' := by
    rw [← gOf_smul, ← gOf_smul, ← gOf_add]
    congr 1
    all_goals first | rfl | linear_combination (-x) * hac | linear_combination (-y) * hac
  rw [e]
  calc _ ≤ a * htQ n b (gOf n b x y w) + c * htQ n b (gOf n b x y w') := htQ_convex _ _ _ _ ha hc hac
    _ ≤ a * H ^ 2 + c * H ^ 2 := by gcongr
    _ = H ^ 2 := by rw [← add_mul, hac, one_mul]

/-! ### Coefficient bounds over `ℝ` -/

lemma coeff_bound_auxR (b : ℝ) : ∀ n : ℕ, ∃ K : ℝ, 1 ≤ K ∧ ∀ (g : ℝ[X]) (A : ℝ),
    (∀ m, |(tau n b g).coeff m| ≤ A) → ∀ i ≤ n, |g.coeff i| ≤ K * A
  | 0 => ⟨1, le_rfl, fun g A h i hi => by
      obtain rfl : i = 0 := by omega
      simpa [tau] using h 0⟩
  | n + 1 => by
      obtain ⟨K, hK1, hK⟩ := coeff_bound_auxR b n
      set Q : ℝ[X] := (X ^ 2 + C b) ^ (n + 1) with hQ
      set M : ℝ := ∑ j ∈ Finset.range (Q.natDegree + 1), |Q.coeff j|
      have hM : ∀ m, |Q.coeff m| ≤ M := by
        intro m
        by_cases hm : m ≤ Q.natDegree
        · exact Finset.single_le_sum (f := fun j => |Q.coeff j|) (fun _ _ => abs_nonneg _)
            (Finset.mem_range.2 (by omega))
        · rw [coeff_eq_zero_of_natDegree_lt (by omega), abs_zero]
          exact Finset.sum_nonneg fun _ _ => abs_nonneg _
      have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
      have hQm : Q.Monic := (quad_monic b).pow _
      have hQd : Q.natDegree = 2 * (n + 1) := by
        rw [hQ, (quad_monic b).natDegree_pow, natDegree_X_pow_add_C]; ring
      refine ⟨K * (1 + M), by nlinarith, fun g A h i hi => ?_⟩
      have hA : 0 ≤ A := (abs_nonneg _).trans (h 0)
      have hdeg : (X * tau n b g).natDegree < 2 * (n + 1) := by
        have := (recipC_tau n b g).1
        have := natDegree_mul_le (p := (X : ℝ[X])) (q := tau n b g)
        have := natDegree_X_le (R := ℝ)
        omega
      have htop : |g.coeff (n + 1)| ≤ A := by
        have := h (2 * (n + 1))
        rw [tau_succ, coeff_add, coeff_eq_zero_of_natDegree_lt hdeg, coeff_C_mul, ← hQd,
          ← leadingCoeff, hQm.leadingCoeff] at this
        simpa using this
      have hlow : ∀ m, |(tau n b g).coeff m| ≤ A * (1 + M) := by
        intro m
        have e : (tau n b g).coeff m =
            (tau (n + 1) b g).coeff (m + 1) - g.coeff (n + 1) * Q.coeff (m + 1) := by
          rw [tau_succ, coeff_add, coeff_X_mul, coeff_C_mul]; ring
        rw [e]
        calc |(tau (n + 1) b g).coeff (m + 1) - g.coeff (n + 1) * Q.coeff (m + 1)|
            ≤ |(tau (n + 1) b g).coeff (m + 1)| + |g.coeff (n + 1)| * |Q.coeff (m + 1)| := by
              rw [← abs_mul]; exact abs_sub _ _
          _ ≤ A + A * M := by gcongr; exact h _; exact hM _
          _ = A * (1 + M) := by ring
      rcases (Nat.lt_succ_iff.1 (Nat.lt_succ_of_le hi)).lt_or_eq with hi' | rfl
      · calc |g.coeff i| ≤ K * (A * (1 + M)) := hK g _ hlow i (by omega)
          _ = K * (1 + M) * A := by ring
      · calc |g.coeff (n + 1)| ≤ A := htop
          _ = 1 * A := (one_mul _).symm
          _ ≤ K * (1 + M) * A := by gcongr; nlinarith

lemma abs_coeff_tau_le_htR {n : ℕ} {b : ℝ} (hb : 1 ≤ |b|) (g : ℝ[X]) (m : ℕ) :
    |(tau n b g).coeff m| ≤ htR n b g := by
  have hf := (recipC_tau n b g).1
  by_cases hm : m ≤ 2 * n
  · apply Real.abs_le_sqrt
    calc (tau n b g).coeff m ^ 2 ≤ |b| ^ m * (tau n b g).coeff m ^ 2 :=
          le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ hb)
      _ ≤ htQ n b g :=
          Finset.single_le_sum (f := fun i => |b| ^ i * ((tau n b g).coeff i) ^ 2)
            (fun i _ => by positivity) (Finset.mem_range.2 (by omega))
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), abs_zero]
    exact Real.sqrt_nonneg _

/-- The free coordinates are `O(Ht)`. -/
lemma exists_fiber_coord_bound (n : ℕ) {b : ℝ} (hb : 1 ≤ |b|) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (x y : ℝ) (w : Fin (n - 1) → ℝ) (k : Fin (n - 1)),
      |w k| ≤ K * htR n b (gOf n b x y w) := by
  obtain ⟨K, hK, h⟩ := coeff_bound_auxR b n
  refine ⟨K, hK, fun x y w k => ?_⟩
  rw [← coeff_gOf n b x y w k]
  exact h _ _ (abs_coeff_tau_le_htR hb _) _ (by have := k.2; omega)

/-! ### Compactness and scaling of the fibres -/

/-- `w ↦ (τ_b g_{0,0,w})ᵢ` is linear. -/
noncomputable def coeffLin (n : ℕ) (b : ℝ) (i : ℕ) : (Fin (n - 1) → ℝ) →ₗ[ℝ] ℝ where
  toFun w := (tau n b (gOf n b 0 0 w)).coeff i
  map_add' w w' := by
    rw [show gOf n b 0 0 (w + w') = gOf n b 0 0 w + gOf n b 0 0 w' by
      rw [← gOf_add]; simp, tau_add, coeff_add]
  map_smul' a w := by
    rw [show gOf n b 0 0 (a • w) = C a * gOf n b 0 0 w by
      rw [← gOf_smul]; simp, tau_C_mul, coeff_C_mul]
    rfl

lemma continuous_htR_gOf (n : ℕ) (b x y : ℝ) :
    Continuous fun w : Fin (n - 1) → ℝ => htR n b (gOf n b x y w) := by
  have hc : ∀ i, Continuous (coeffLin n b i) := fun i => LinearMap.continuous_of_finiteDimensional _
  have e : (fun w : Fin (n - 1) → ℝ => htR n b (gOf n b x y w)) = fun w => Real.sqrt
      (∑ i ∈ Finset.range (2 * n + 1), |b| ^ i *
        (coeffLin n b i w + (tau n b (gOf n b x y 0)).coeff i) ^ 2) := by
    funext w
    have : gOf n b x y w = gOf n b 0 0 w + gOf n b x y 0 := by rw [← gOf_add]; simp
    simp only [htR, htQ, this, tau_add, coeff_add]
    rfl
  rw [e]
  fun_prop

lemma isCompact_fiberSet (n : ℕ) {b : ℝ} (hb : 1 ≤ |b|) (x y H : ℝ) :
    IsCompact (fiberSet n b x y H) := by
  obtain ⟨K, hK, h⟩ := exists_fiber_coord_bound n hb
  apply Metric.isCompact_of_isClosed_isBounded
  · exact isClosed_le (continuous_htR_gOf n b x y) continuous_const
  · rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨K * |H|, fun w hw => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by positivity)]
    intro k
    rw [Real.norm_eq_abs]
    exact (h x y w k).trans (by gcongr; exact hw.trans (le_abs_self H))

lemma fiberSet_eq_smul (n : ℕ) (b x y : ℝ) {H : ℝ} (hH : 0 < H) :
    fiberSet n b x y H = H • fiberSet n b (x / H) (y / H) 1 := by
  ext w
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hH.ne']
  simp only [fiberSet, Set.mem_setOf_eq]
  rw [div_eq_inv_mul, div_eq_inv_mul, gOf_smul, htR_C_mul _ _ (inv_nonneg.2 hH.le),
    inv_mul_le_iff₀ hH, mul_one]

lemma volume_fiberSet (n : ℕ) (b x y : ℝ) {H : ℝ} (hH : 0 < H) :
    (MeasureTheory.volume (fiberSet n b x y H)).toReal = H ^ (n - 1) * psi n b (x / H) (y / H) := by
  rw [fiberSet_eq_smul n b x y hH, MeasureTheory.Measure.addHaar_smul, psi,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), Module.finrank_fin_fun,
    abs_of_pos (pow_pos hH _)]

/-! ### Step (II): the fibre count -/

/-- The number of integer points `(c₂, …, cₙ)` in the fibre over the integer point `(X, Y)`. -/
noncomputable def fiberCount (n : ℕ) (b X Y : ℤ) (H : ℝ) : ℕ :=
  {z : Fin (n - 1) → ℤ | (fun i => (z i : ℝ)) ∈ fiberSet n b X Y H}.ncard

/-- **Equation (3.5)**: `#fibre = H^{n-1} ψ(X/H, Y/H) + O(H^{n-2})`, uniformly in `(X, Y)`. -/
theorem fiberCount_estimate (n : ℕ) {b : ℤ} (hb : b ≠ 0) :
    ∃ C : ℝ, ∀ (X Y : ℤ) (H : ℝ), 1 ≤ H →
      |(fiberCount n b X Y H : ℝ) - H ^ (n - 1) * psi n b (X / H) (Y / H)| ≤ C * H ^ (n - 2) := by
  have hb1 : (1 : ℝ) ≤ |(b : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hb
  obtain ⟨K, hK, hKb⟩ := exists_fiber_coord_bound n hb1
  obtain ⟨CD, hCD⟩ := davenport_convex (n - 1)
  refine ⟨|CD| * (3 * K) ^ (n - 2), fun X Y H hH => ?_⟩
  have hbound : ∀ w ∈ fiberSet n b X Y H, ∀ k, |w k| ≤ K * H := fun w hw k =>
    (hKb _ _ w k).trans (by gcongr; exact hw)
  have hD := hCD (fiberSet n b X Y H) (2 * (K * H)) (by positivity) (convex_fiberSet _ _ _ _ _)
    (isCompact_fiberSet n hb1 _ _ _) (fun w hw w' hw' k => by
      have := hbound w hw k; have := hbound w' hw' k
      rw [abs_le] at *; constructor <;> linarith)
  rw [volume_fiberSet n _ _ _ (by linarith)] at hD
  rw [show n - 1 - 1 = n - 2 by omega] at hD
  calc _ ≤ CD * (1 + 2 * (K * H)) ^ (n - 2) := hD
    _ ≤ |CD| * (3 * K * H) ^ (n - 2) := by
        gcongr
        · exact le_abs_self _
        · nlinarith
    _ = |CD| * (3 * K) ^ (n - 2) * H ^ (n - 2) := by rw [mul_pow]; ring

end Real

end BTwisted
