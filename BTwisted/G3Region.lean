import BTwisted.G3Lattice

/-!
# Section 5: size and integrality of the coefficients of `h`

Setting: `f₀ = q₀ · h · h̄` with `f₀ ∈ ℤ[X]` of coefficient height `≤ T₀`, `h* = c' h̄`.
* `region_bound` (Gelfond): `|θᵢ|² ≤ |c'| G T₀ / |q₀|` and `|σθᵢ|² ≤ |σc'| G T₀ / |q₀|`;
* `prague_span` (Dedekind): `q₀ x σ(y)` is integral for `x, y` in the `𝓞`-span of the `θᵢ`.
-/

open Polynomial

namespace BTwisted

variable {K : IntermediateField ℚ ℂ}

/-- The complex image of a polynomial over `K`. -/
noncomputable abbrev toC (p : K[X]) : ℂ[X] := p.map (algebraMap K ℂ)

lemma coeff_toC (p : K[X]) (i : ℕ) : (toC p).coeff i = ((p.coeff i : K) : ℂ) := by
  simp [toC, coeff_map]

/-- The basic product inequality from Gelfond's lemma. -/
lemma gelfond_pair {n : ℕ} (σ : K ≃ₐ[ℚ] K) {h : K[X]} (hh : h.natDegree = n) {q₀ : ℚ}
    {f₀ : ℤ[X]} (hf : (toQ f₀).map (algebraMap ℚ K) =
      C (algebraMap ℚ K q₀) * (h * h.map (σ : K →+* K)))
    {T₀ : ℝ} (hT : ∀ i, |(f₀.coeff i : ℝ)| ≤ T₀) (i j : ℕ) :
    |(q₀ : ℝ)| * ‖((h.coeff i : K) : ℂ)‖ * ‖((σ (h.coeff j) : K) : ℂ)‖ ≤
      2 ^ (2 * n) * ((2 * n : ℕ) + 1) * T₀ := by
  set P : ℂ[X] := C (q₀ : ℂ) * toC h
  set Q : ℂ[X] := toC (h.map (σ : K →+* K))
  have hPQ : P * Q = f₀.map (Int.castRingHom ℂ) := by
    have := congrArg (Polynomial.map (algebraMap K ℂ)) hf
    rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq, toQ_map_complex] at this
    rw [this]
    simp only [P, Q, toC, Polynomial.map_mul, map_C]
    rw [mul_assoc]; congr 2
  have hdP : P.natDegree ≤ n := by
    refine (natDegree_C_mul_le _ _).trans ?_
    simp only [toC]
    rw [natDegree_map_eq_of_injective (algebraMap K ℂ).injective, hh]
  have hdQ : Q.natDegree ≤ n := by
    simp only [Q, toC]
    rw [natDegree_map_eq_of_injective (algebraMap K ℂ).injective,
      natDegree_map_eq_of_injective σ.injective, hh]
  have hT' : ∀ k, ‖(P * Q).coeff k‖ ≤ T₀ := by
    intro k
    rw [hPQ, coeff_map]
    simpa using hT k
  have := gelfond_height_complex (2 * n) P Q (by omega) T₀ hT' i j
  simp only [P, Q, coeff_C_mul, coeff_map, norm_mul] at this
  have hq : ‖(q₀ : ℂ)‖ = |(q₀ : ℝ)| := by
    rw [← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_eq_abs]
  rw [hq] at this
  exact this

/-- **Region bound** (Gelfond + `h* = c' h̄`). -/
theorem region_bound {n : ℕ} {b : ℤ} (hb : b ≠ 0) (σ : K ≃ₐ[ℚ] K) (hσσ : ∀ x : K, σ (σ x) = x)
    {h : K[X]} (hh : h.natDegree = n) {q₀ : ℚ} (hq₀ : q₀ ≠ 0) {f₀ : ℤ[X]}
    (hf : (toQ f₀).map (algebraMap ℚ K) = C (algebraMap ℚ K q₀) * (h * h.map (σ : K →+* K)))
    {T₀ : ℝ} (hT : ∀ i, |(f₀.coeff i : ℝ)| ≤ T₀) {c' : K}
    (hc' : hstar n (b : K) h = C c' * h.map (σ : K →+* K)) (i : ℕ) :
    ‖((h.coeff i : K) : ℂ)‖ ^ 2 ≤
        ‖((c' : K) : ℂ)‖ * (2 ^ (2 * n) * ((2 * n : ℕ) + 1) * T₀ / |(q₀ : ℝ)|) ∧
      ‖((σ (h.coeff i) : K) : ℂ)‖ ^ 2 ≤
        ‖((σ c' : K) : ℂ)‖ * (2 ^ (2 * n) * ((2 * n : ℕ) + 1) * T₀ / |(q₀ : ℝ)|) := by
  set G : ℝ := 2 ^ (2 * n) * ((2 * n : ℕ) + 1)
  have hT0 : 0 ≤ T₀ := (abs_nonneg _).trans (hT 0)
  have hq : 0 < |(q₀ : ℝ)| := abs_pos.2 (by exact_mod_cast hq₀)
  have hRHS : 0 ≤ G * T₀ / |(q₀ : ℝ)| := by positivity
  by_cases hi : i ≤ n
  swap
  · have h0 : h.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    simp only [h0, map_zero, IntermediateField.coe_zero, norm_zero]
    constructor <;> nlinarith [norm_nonneg ((c' : K) : ℂ), norm_nonneg ((σ c' : K) : ℂ)]
  have hb1 : (1 : ℝ) ≤ |(b : ℝ)| ^ i := one_le_pow₀ (by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hb)
  have hbn : ‖((b : K) : ℂ)‖ ^ i = |(b : ℝ)| ^ i := by
    congr 1; push_cast; rw [Complex.norm_intCast]
  -- the two relations
  have r1 := coeff_rel (σ := σ) hc' hi
  have r2 : σ (h.coeff i) * (b : K) ^ i = σ c' * h.coeff (n - i) := by
    have := congrArg σ r1
    simpa [map_mul, map_pow, map_intCast, hσσ] using this
  have n1 : ‖((h.coeff i : K) : ℂ)‖ * |(b : ℝ)| ^ i =
      ‖((c' : K) : ℂ)‖ * ‖((σ (h.coeff (n - i)) : K) : ℂ)‖ := by
    rw [← hbn, ← norm_pow, ← norm_mul, ← norm_mul]
    congr 1
    have := congrArg (fun x : K => (x : ℂ)) r1
    simpa using this
  have n2 : ‖((σ (h.coeff i) : K) : ℂ)‖ * |(b : ℝ)| ^ i =
      ‖((σ c' : K) : ℂ)‖ * ‖((h.coeff (n - i) : K) : ℂ)‖ := by
    rw [← hbn, ← norm_pow, ← norm_mul, ← norm_mul]
    congr 1
    have := congrArg (fun x : K => (x : ℂ)) r2
    simpa using this
  have g1 := gelfond_pair σ hh hf hT i (n - i)
  have g2 := gelfond_pair σ hh hf hT (n - i) i
  set A := ‖((h.coeff i : K) : ℂ)‖
  set B := ‖((σ (h.coeff i) : K) : ℂ)‖
  constructor
  · rw [mul_div_assoc', le_div_iff₀ hq]
    calc A ^ 2 * |(q₀ : ℝ)| ≤ A ^ 2 * |(b : ℝ)| ^ i * |(q₀ : ℝ)| := by
          nlinarith [mul_nonneg (mul_nonneg (sq_nonneg A) hq.le) (sub_nonneg.2 hb1)]
      _ = ‖((c' : K) : ℂ)‖ * (|(q₀ : ℝ)| * A * ‖((σ (h.coeff (n - i)) : K) : ℂ)‖) := by
          rw [pow_two, mul_assoc A A, n1]; ring
      _ ≤ ‖((c' : K) : ℂ)‖ * (G * T₀) := by gcongr
      _ = _ := by ring
  · rw [mul_div_assoc', le_div_iff₀ hq]
    calc B ^ 2 * |(q₀ : ℝ)| ≤ B ^ 2 * |(b : ℝ)| ^ i * |(q₀ : ℝ)| := by
          nlinarith [mul_nonneg (mul_nonneg (sq_nonneg B) hq.le) (sub_nonneg.2 hb1)]
      _ = ‖((σ c' : K) : ℂ)‖ * (|(q₀ : ℝ)| * ‖((h.coeff (n - i) : K) : ℂ)‖ * B) := by
          rw [pow_two, mul_assoc B B, n2]; ring
      _ ≤ ‖((σ c' : K) : ℂ)‖ * (G * T₀) := by gcongr
      _ = _ := by ring

/-- **Prague integrality** for the coefficients. -/
lemma prague_coeff (hK : Module.finrank ℚ K = 2) (σ : K ≃ₐ[ℚ] K) {h : K[X]} {q₀ : ℚ}
    {f₀ : ℤ[X]}
    (hf : (toQ f₀).map (algebraMap ℚ K) = C (algebraMap ℚ K q₀) * (h * h.map (σ : K →+* K)))
    (i j : ℕ) : IsIntegral ℤ (algebraMap ℚ K q₀ * h.coeff i * σ (h.coeff j)) := by
  haveI : FiniteDimensional ℚ K := Module.finite_of_finrank_eq_succ hK
  set P : ℂ[X] := C (q₀ : ℂ) * toC h
  set Q : ℂ[X] := toC (h.map (σ : K →+* K))
  have hPQ : P * Q = f₀.map (Int.castRingHom ℂ) := by
    have := congrArg (Polynomial.map (algebraMap K ℂ)) hf
    rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq, toQ_map_complex] at this
    rw [this]
    simp only [P, Q, toC, Polynomial.map_mul, map_C]
    rw [mul_assoc]; congr 2
  have halg : ∀ x : K, IsAlgebraic ℚ ((x : K) : ℂ) := fun x =>
    ((IsIntegral.of_finite ℚ x).map (IsScalarTower.toAlgHom ℚ K ℂ)).isAlgebraic
  have hP : ∀ k, IsAlgebraic ℚ (P.coeff k) := by
    intro k
    simp only [P, coeff_C_mul, coeff_toC]
    have := halg (algebraMap ℚ K q₀ * h.coeff k)
    simpa using this
  have hQ : ∀ k, IsAlgebraic ℚ (Q.coeff k) := by
    intro k
    simp only [Q, coeff_toC, coeff_map]
    exact halg _
  have hPQi : ∀ k, IsIntegral ℤ ((P * Q).coeff k) := by
    intro k
    rw [hPQ, coeff_map]
    exact isIntegral_algebraMap
  have := dedekind_prague P Q hP hQ hPQi i j
  simp only [P, Q, coeff_C_mul, coeff_toC, coeff_map] at this
  have e : ((algebraMap ℚ K q₀ * h.coeff i * σ (h.coeff j) : K) : ℂ) =
      (q₀ : ℂ) * ((h.coeff i : K) : ℂ) * ((σ (h.coeff j) : K) : ℂ) := by simp
  rw [← isIntegral_algebraMap_iff (A := K) (B := ℂ) (R := ℤ)]
  change IsIntegral ℤ (((algebraMap ℚ K q₀ * h.coeff i * σ (h.coeff j) : K) : ℂ))
  rw [e]
  convert this using 1
  simp [mul_assoc]

/-- **Prague integrality** on the `𝓞`-span of the coefficients. -/
lemma prague_span [NumberField K] (σ : K ≃ₐ[ℚ] K) (S : Set K) (q : K)
    (hS : ∀ s ∈ S, ∀ t ∈ S, IsIntegral ℤ (q * s * σ t)) {x y : K}
    (hx : x ∈ Submodule.span (NumberField.RingOfIntegers K) S)
    (hy : y ∈ Submodule.span (NumberField.RingOfIntegers K) S) :
    IsIntegral ℤ (q * x * σ y) := by
  have hσint : ∀ a : NumberField.RingOfIntegers K, IsIntegral ℤ (σ (a : K)) := fun a =>
    (a.2).map ((σ : K →ₐ[ℚ] K).restrictScalars ℤ)
  -- first for `x ∈ S`
  have h1 : ∀ s ∈ S, IsIntegral ℤ (q * s * σ y) := by
    intro s hs
    induction hy using Submodule.span_induction with
    | mem t ht => exact hS s hs t ht
    | zero => simpa using isIntegral_zero
    | add u v _ _ hu hv =>
        rw [map_add, mul_add]; exact hu.add hv
    | smul a u _ hu =>
        rw [Algebra.smul_def, map_mul]
        have : q * s * (σ (algebraMap _ K a) * σ u) = σ (algebraMap _ K a) * (q * s * σ u) := by
          ring
        rw [this]
        exact (hσint a).mul hu
  induction hx using Submodule.span_induction with
  | mem s hs => exact h1 s hs
  | zero => simpa using isIntegral_zero
  | add u v _ _ hu hv =>
      rw [mul_add, add_mul]; exact hu.add hv
  | smul a u _ hu =>
      rw [Algebra.smul_def]
      have : q * (algebraMap _ K a * u) * σ y = (algebraMap _ K a) * (q * u * σ y) := by ring
      rw [this]
      exact (a.2).mul hu

end BTwisted
