import BTwisted.G3
import BTwisted.GalAux
import BTwisted.Galois

/-!
# Section 5: the algebra of the quadratic case

For `n` odd, `G_g = Sₙ` and `f = τ_b(g) = c · h · h*` over a quadratic field `K`, every
nonconstant factor of `f` over `K` has degree `≥ n`; hence `h` and `h*` are irreducible over `K`,
and the conjugate `h̄` of `h` is associate either to `h` (then `f` factors over `ℚ`) or to `h*`.
-/

open Polynomial

namespace BTwisted

lemma eval_tau_complex {n : ℕ} (b : ℂ) {G : ℂ[X]} (hG : G.natDegree ≤ n) {α : ℂ} (hα : α ≠ 0) :
    (tau n b G).eval α = α ^ n * G.eval (α + b / α) := by
  unfold tau
  rw [eval_finsetSum, eval_eq_sum_range' (Nat.lt_succ_of_le hG), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  simp only [eval_mul, eval_C, eval_pow, eval_X, eval_add]
  have e1 : α ^ 2 + b = α * (α + b / α) := by field_simp
  have e2 : α ^ n = α ^ (n - i) * α ^ i := by rw [← pow_add]; congr 1; omega
  rw [e1, mul_pow, e2]; ring

lemma eval_zero_tau {R : Type*} [CommRing R] (n : ℕ) (b : R) (G : R[X]) :
    (tau n b G).eval 0 = G.coeff n * b ^ n := by
  unfold tau
  rw [eval_finsetSum, Finset.sum_eq_single n]
  · simp
  · intro i hi hin
    rw [Finset.mem_range] at hi
    simp [zero_pow (show n - i ≠ 0 by omega)]
  · intro h; exact absurd (Finset.mem_range.2 (Nat.lt_succ_self n)) h

variable {K : IntermediateField ℚ ℂ}

/-- A root of `f = τ_b(g)` lies over a root of `g`, and the field it generates over a quadratic
field `K` has degree `≥ n` when `n` is odd and `g` is irreducible of degree `n`. -/
lemma le_finrank_adjoin {n : ℕ} (hn : Odd n) (hK : Module.finrank ℚ K = 2) {b : ℤ} (hb : b ≠ 0)
    {g : ℤ[X]} (hg : g.natDegree = n) (hirr : Irreducible (toQ g)) {α : ℂ}
    (hα : (tau n (b : ℂ) (g.map (Int.castRingHom ℂ))).eval α = 0) :
    n ≤ Module.finrank K (IntermediateField.adjoin K {α}) := by
  have hn1 : 1 ≤ n := hn.pos
  set G := g.map (Int.castRingHom ℂ)
  have hGd : G.natDegree = n := by rw [natDegree_map_complex, hg]
  have h00 : (tau n (b : ℂ) G).eval 0 ≠ 0 := by
    rw [eval_zero_tau]
    have h1 : G.coeff n ≠ 0 := by
      rw [← hGd]; exact leadingCoeff_ne_zero.2 (by rintro h; rw [h] at hGd; simp at hGd; omega)
    have h2 : (b : ℂ) ^ n ≠ 0 := pow_ne_zero _ (by exact_mod_cast hb)
    exact mul_ne_zero h1 h2
  have hα0 : α ≠ 0 := by
    rintro rfl
    exact h00 hα
  set β := α + (b : ℂ) / α
  have hβ : (toQ g).aeval β = 0 := by
    rw [eval_tau_complex _ hGd.le hα0] at hα
    have := (mul_eq_zero.1 hα).resolve_left (pow_ne_zero _ hα0)
    rw [aeval_def, eval₂_eq_eval_map, toQ_map_complex]; exact this
  have hβint : IsIntegral ℚ β := (isAlgebraic_iff_isIntegral).1 ⟨toQ g, hirr.ne_zero, hβ⟩
  have hβn : Module.finrank ℚ (IntermediateField.adjoin ℚ {β}) = n := by
    rw [IntermediateField.adjoin.finrank hβint, ← minpoly.eq_of_irreducible hirr hβ,
      natDegree_mul_C (inv_ne_zero (leadingCoeff_ne_zero.2 hirr.ne_zero))]
    exact natDegree_map_eq_of_injective (RingHom.injective_int _) _ |>.trans hg
  -- `α` is integral over `K`
  have hαint : IsIntegral ℚ α := by
    refine (isAlgebraic_iff_isIntegral).1 ⟨toQ (tau n b g), ?_, ?_⟩
    · intro h0
      have := congrArg (Polynomial.map (algebraMap ℚ ℂ)) h0
      rw [tau_map_complex, Polynomial.map_zero] at this
      exact h00 (by rw [this]; simp)
    · rw [aeval_def, eval₂_eq_eval_map, tau_map_complex]; exact hα
  have hαK : IsIntegral K α := hαint.tower_top
  set E := IntermediateField.adjoin K {β}
  have hβE : β ∈ IntermediateField.adjoin K {α} := by
    have ha : α ∈ IntermediateField.adjoin K {α} := IntermediateField.mem_adjoin_simple_self K α
    have hbm : ((b : ℂ)) ∈ IntermediateField.adjoin K {α} := intCast_mem _ b
    exact add_mem ha (div_mem hbm ha)
  have hEle : E ≤ IntermediateField.adjoin K {α} :=
    (IntermediateField.adjoin_simple_le_iff).2 hβE
  have : FiniteDimensional K (IntermediateField.adjoin K {α}) :=
    IntermediateField.adjoin.finiteDimensional hαK
  have hd1 : Module.finrank K E ≤ Module.finrank K (IntermediateField.adjoin K {α}) :=
    IntermediateField.finrank_le_of_le_right hEle
  have : FiniteDimensional K E := IntermediateField.adjoin.finiteDimensional hβint.tower_top
  have : FiniteDimensional ℚ K := Module.finite_of_finrank_eq_succ hK
  have : FiniteDimensional ℚ E := Module.Finite.trans K E
  have htower : Module.finrank ℚ K * Module.finrank K E = Module.finrank ℚ E :=
    Module.finrank_mul_finrank ℚ K E
  have hle : IntermediateField.adjoin ℚ {β} ≤ E.restrictScalars ℚ := by
    rw [IntermediateField.adjoin_simple_le_iff]
    exact IntermediateField.mem_adjoin_simple_self K β
  have : FiniteDimensional ℚ (E.restrictScalars ℚ) := by
    change FiniteDimensional ℚ E; infer_instance
  have hdvd := IntermediateField.finrank_dvd_of_le_right hle
  have hres : Module.finrank ℚ (E.restrictScalars ℚ) = Module.finrank ℚ E := rfl
  rw [hβn, hres, ← htower, hK] at hdvd
  have hcop : Nat.Coprime n 2 := Nat.coprime_two_right.2 hn
  have hdvd' : n ∣ Module.finrank K E := hcop.dvd_of_dvd_mul_left hdvd
  have hpos : 0 < Module.finrank K E := Module.finrank_pos
  exact (Nat.le_of_dvd hpos hdvd').trans hd1

/-- Every nonconstant factor over `K` of `f = τ_b(g)` has degree `≥ n`. -/
lemma le_natDegree_of_dvd {n : ℕ} (hn : Odd n) (hK : Module.finrank ℚ K = 2) {b : ℤ}
    (hb : b ≠ 0) {g : ℤ[X]} (hg : g.natDegree = n) (hirr : Irreducible (toQ g)) {P : K[X]}
    (hP : P ∣ (toQ (tau n b g)).map (algebraMap ℚ K)) (hP0 : P.natDegree ≠ 0) :
    n ≤ P.natDegree := by
  have hPne : P ≠ 0 := by rintro rfl; simp at hP0
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_root (P.map (algebraMap K ℂ)) (by
    rw [degree_map, degree_eq_natDegree hPne]; exact_mod_cast hP0)
  have hPa : aeval α P = 0 := by rw [aeval_def, eval₂_eq_eval_map]; exact hα
  have hfα : (tau n (b : ℂ) (g.map (Int.castRingHom ℂ))).eval α = 0 := by
    obtain ⟨Q, hQ⟩ := hP
    have e : ((toQ (tau n b g)).map (algebraMap ℚ K)).map (algebraMap K ℂ) =
        tau n (b : ℂ) (g.map (Int.castRingHom ℂ)) := by
      rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq, tau_map_complex]
    rw [← e, hQ, Polynomial.map_mul, eval_mul, hα.eq_zero, zero_mul]
  have hint : IsIntegral K α := (isAlgebraic_iff_isIntegral).1 ⟨P, hPne, hPa⟩
  have h1 := le_finrank_adjoin hn hK hb hg hirr hfα
  rw [IntermediateField.adjoin.finrank hint] at h1
  exact h1.trans (natDegree_le_of_dvd (minpoly.dvd K α hPa) hPne)

/-- A degree-`n` factor of `f` over `K` is irreducible. -/
lemma irreducible_of_dvd_tau {n : ℕ} (hn : Odd n) (hK : Module.finrank ℚ K = 2) {b : ℤ}
    (hb : b ≠ 0) {g : ℤ[X]} (hg : g.natDegree = n) (hirr : Irreducible (toQ g)) {P : K[X]}
    (hP : P ∣ (toQ (tau n b g)).map (algebraMap ℚ K)) (hPd : P.natDegree = n) :
    Irreducible P := by
  have hn1 : 1 ≤ n := hn.pos
  have hPne : P ≠ 0 := by rintro rfl; simp at hPd; omega
  refine ⟨fun hu => ?_, fun a c hac => ?_⟩
  · rw [natDegree_eq_zero_of_isUnit hu] at hPd; omega
  · by_contra hcon
    push_neg at hcon
    obtain ⟨ha, hc⟩ := hcon
    have ha0 : a ≠ 0 := by rintro rfl; rw [zero_mul] at hac; exact hPne hac
    have hc0 : c ≠ 0 := by rintro rfl; rw [mul_zero] at hac; exact hPne hac
    have hda : a.natDegree ≠ 0 := fun h => ha (isUnit_iff_degree_eq_zero.2 (by
      rw [degree_eq_natDegree ha0, h]; rfl))
    have hdc : c.natDegree ≠ 0 := fun h => hc (isUnit_iff_degree_eq_zero.2 (by
      rw [degree_eq_natDegree hc0, h]; rfl))
    have h1 := le_natDegree_of_dvd hn hK hb hg hirr
      ((Dvd.intro c hac.symm).trans hP) hda
    have h2 := le_natDegree_of_dvd hn hK hb hg hirr
      ((Dvd.intro_left a hac.symm).trans hP) hdc
    have : P.natDegree = a.natDegree + c.natDegree := by rw [hac, natDegree_mul ha0 hc0]
    omega

/-- The nontrivial automorphism of a quadratic field. -/
lemma exists_conj (hK : Module.finrank ℚ K = 2) :
    ∃ σ : K ≃ₐ[ℚ] K, σ ≠ 1 ∧ (∀ x : K, σ x = x → ∃ q : ℚ, x = algebraMap ℚ K q) ∧
      (∀ x : K, σ (σ x) = x) ∧ ∀ τ : K ≃ₐ[ℚ] K, τ = 1 ∨ τ = σ := by
  haveI : Algebra.IsQuadraticExtension ℚ K := ⟨hK⟩
  haveI : FiniteDimensional ℚ K := Module.finite_of_finrank_eq_succ hK
  have hcard : Nat.card (K ≃ₐ[ℚ] K) = 2 := by rw [IsGalois.card_aut_eq_finrank, hK]
  obtain ⟨x, y, hxy, huniv⟩ := Nat.card_eq_two_iff.1 hcard
  have hall : ∀ τ : K ≃ₐ[ℚ] K, τ = x ∨ τ = y := fun τ => by
    have : τ ∈ ({x, y} : Set _) := huniv ▸ Set.mem_univ τ
    simpa using this
  obtain ⟨σ, hσ⟩ : ∃ σ : K ≃ₐ[ℚ] K, σ ≠ 1 := by
    rcases hall 1 with h | h
    · exact ⟨y, fun e => hxy (h.symm.trans e.symm)⟩
    · exact ⟨x, fun e => hxy (e.trans h)⟩
  have hall' : ∀ τ : K ≃ₐ[ℚ] K, τ = 1 ∨ τ = σ := by
    intro τ
    rcases hall τ with h1 | h1 <;> rcases hall 1 with h2 | h2 <;> rcases hall σ with h3 | h3
    all_goals first
      | exact Or.inl (h1.trans h2.symm)
      | exact Or.inr (h1.trans h3.symm)
      | exact absurd (h3.trans h2.symm) hσ
  refine ⟨σ, hσ, fun z hz => ?_, fun z => ?_, hall'⟩
  · have : z ∈ Set.range (algebraMap ℚ K) := by
      rw [IsGalois.mem_range_algebraMap_iff_fixed]
      intro τ
      rcases hall' τ with rfl | rfl
      · rfl
      · exact hz
    obtain ⟨q, hq⟩ := this
    exact ⟨q, hq.symm⟩
  · rcases hall' (σ * σ) with h | h
    · have := congrArg (fun τ : K ≃ₐ[ℚ] K => τ z) h
      simpa using this
    · exact absurd (mul_left_cancel (a := σ) (h.trans (mul_one σ).symm)) hσ

/-- If the ratios of the coefficients of `h` are fixed by `σ`, then `f` factors over `ℚ`. -/
lemma ratFact_of_prop {n : ℕ} {b : ℤ} {f : ℤ[X]} (hf : f ≠ 0) (σ : K ≃ₐ[ℚ] K)
    (hfix : ∀ x : K, σ x = x → ∃ q : ℚ, x = algebraMap ℚ K q) {c : K} {h : K[X]}
    (hdeg : h.natDegree = n)
    (heq : (toQ f).map (algebraMap ℚ K) = C c * h * hstar n (b : K) h)
    (hprop : ∀ i j, h.coeff i * σ (h.coeff j) = σ (h.coeff i) * h.coeff j) :
    RatFact n b f := by
  classical
  have hh0 : h ≠ 0 := by
    rintro rfl
    simp only [mul_zero, zero_mul] at heq
    rw [Polynomial.map_eq_zero_iff (algebraMap ℚ K).injective,
      Polynomial.map_eq_zero_iff (RingHom.injective_int _)] at heq
    exact hf heq
  set t := h.coeff n
  have ht : t ≠ 0 := by
    have := leadingCoeff_ne_zero.2 hh0; rwa [leadingCoeff, hdeg] at this
  have hσt : σ t ≠ 0 := by rw [_root_.map_ne_zero]; exact ht
  -- the ratios are rational
  have hrat : ∀ i, ∃ q : ℚ, h.coeff i / t = algebraMap ℚ K q := by
    intro i
    apply hfix
    rw [map_div₀, div_eq_div_iff hσt ht]
    exact (hprop i n).symm
  choose r hr using hrat
  set h₁ : ℚ[X] := ∑ i ∈ Finset.range (n + 1), C (r i) * X ^ i
  have hmap : h₁.map (algebraMap ℚ K) = C t⁻¹ * h := by
    refine Polynomial.ext fun i => ?_
    simp only [h₁, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow, map_X, map_C,
      finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_range]
    split_ifs with hi
    · rw [← hr, div_eq_inv_mul]
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
  have hhh : h = C t * h₁.map (algebraMap ℚ K) := by
    rw [hmap, ← mul_assoc, ← C_mul, mul_inv_cancel₀ ht, C_1, one_mul]
  have hdeg₁ : h₁.natDegree = n := by
    have := congrArg natDegree hmap
    rw [natDegree_map_eq_of_injective (algebraMap ℚ K).injective,
      natDegree_C_mul (inv_ne_zero ht), hdeg] at this
    exact this
  set P := h₁ * hstar n (b : ℚ) h₁
  have hPmap : P.map (algebraMap ℚ K) =
      h₁.map (algebraMap ℚ K) * hstar n (b : K) (h₁.map (algebraMap ℚ K)) := by
    rw [Polynomial.map_mul, hstar_map]; simp
  have heq' : (toQ f).map (algebraMap ℚ K) = C (c * t ^ 2) * P.map (algebraMap ℚ K) := by
    rw [heq, hPmap, hhh, hstar_C_mul, C_mul, pow_two, C_mul]; ring
  have hP0 : P ≠ 0 := by
    rintro hP
    rw [hP, Polynomial.map_zero, mul_zero, Polynomial.map_eq_zero_iff (algebraMap ℚ K).injective,
      Polynomial.map_eq_zero_iff (RingHom.injective_int _)] at heq'
    exact hf heq'
  have hlc := congrArg leadingCoeff heq'
  rw [leadingCoeff_mul, leadingCoeff_C,
    leadingCoeff_map_of_injective (algebraMap ℚ K).injective,
    leadingCoeff_map_of_injective (algebraMap ℚ K).injective] at hlc
  have hlP : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hP0
  set q := (toQ f).leadingCoeff / P.leadingCoeff
  have hq : c * t ^ 2 = algebraMap ℚ K q := by
    rw [map_div₀, hlc, mul_div_assoc, div_self (by rwa [_root_.map_ne_zero]), mul_one]
  refine ⟨q, h₁, hdeg₁, ?_⟩
  apply Polynomial.map_injective (algebraMap ℚ K) (algebraMap ℚ K).injective
  rw [heq', hq]; simp only [P, Polynomial.map_mul, map_C]; ring

/-- **The dichotomy** (paper, §5): either `f` factors over `ℚ`, or `h* = c' · h̄` with `h` not
proportional to a rational polynomial. -/
theorem quad_dichotomy {n : ℕ} (hn : Odd n) {b : ℤ} (hb : b ≠ 0) {g : ℤ[X]} (hg : g.natDegree = n)
    (hS : Nat.card (toQ g).Gal = n.factorial) (hK : Module.finrank ℚ K = 2)
    (σ : K ≃ₐ[ℚ] K) (hfix : ∀ x : K, σ x = x → ∃ q : ℚ, x = algebraMap ℚ K q)
    {c : K} {h : K[X]} (hdeg : h.natDegree = n)
    (heq : (toQ (tau n b g)).map (algebraMap ℚ K) = C c * h * hstar n (b : K) h) :
    RatFact n b (tau n b g) ∨
      ∃ c' : K, hstar n (b : K) h = C c' * h.map (σ : K →+* K) ∧
        ¬ ∀ i j, h.coeff i * σ (h.coeff j) = σ (h.coeff i) * h.coeff j := by
  have hn1 : 1 ≤ n := hn.pos
  have hgQ : (toQ g).natDegree = n := by
    rw [natDegree_map_eq_of_injective (RingHom.injective_int _), hg]
  have hirr : Irreducible (toQ g) := irreducible_of_card_gal (by omega) (by rw [hgQ, hS])
  have hg0 : g ≠ 0 := by rintro rfl; simp at hg; omega
  have hf0 : tau n b g ≠ 0 := fun h0 => hg0 ((tau_eq_zero_iff b hg.le).1 h0)
  set fK := (toQ (tau n b g)).map (algebraMap ℚ K)
  have hfK0 : fK ≠ 0 := by
    rw [Ne, Polynomial.map_eq_zero_iff (algebraMap ℚ K).injective,
      Polynomial.map_eq_zero_iff (RingHom.injective_int _)]; exact hf0
  by_cases hprop : ∀ i j, h.coeff i * σ (h.coeff j) = σ (h.coeff i) * h.coeff j
  · exact Or.inl (ratFact_of_prop hf0 σ hfix hdeg heq hprop)
  right
  set σh := h.map (σ : K →+* K)
  have hσdeg : σh.natDegree = n := by
    rw [natDegree_map_eq_of_injective σ.injective, hdeg]
  have hfix' : fK.map (σ : K →+* K) = fK := by
    simp only [fK, Polynomial.map_map]
    congr 1
    exact RingHom.ext fun x => σ.commutes x
  have hσdvd : σh ∣ fK := by
    rw [← hfix', heq, Polynomial.map_mul, Polynomial.map_mul]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have hσirr : Irreducible σh := irreducible_of_dvd_tau hn hK hb hg hirr hσdvd hσdeg
  have hc0 : c ≠ 0 := by rintro rfl; rw [C_0, zero_mul, zero_mul] at heq; exact hfK0 heq
  have hσh0 : σh ≠ 0 := hσirr.ne_zero
  rcases hσirr.prime.dvd_or_dvd (show σh ∣ C c * h * hstar n (b : K) h from heq ▸ hσdvd) with
    h1 | h1
  · rcases hσirr.prime.dvd_or_dvd h1 with h2 | h2
    · exact absurd (isUnit_of_dvd_unit h2 (isUnit_C.2 (IsUnit.mk0 c hc0))) hσirr.not_isUnit
    · exfalso
      obtain ⟨u, hu⟩ := h2
      have hh0 : h ≠ 0 := by rintro rfl; simp at hdeg; omega
      have hu0 : u ≠ 0 := by rintro rfl; rw [mul_zero] at hu; exact hh0 hu
      have hud : u.natDegree = 0 := by
        have := congrArg natDegree hu
        rw [natDegree_mul hσh0 hu0, hσdeg, hdeg] at this; omega
      rw [eq_C_of_natDegree_eq_zero hud] at hu
      apply hprop
      intro i j
      have hi : h.coeff i = σ (h.coeff i) * u.coeff 0 := by
        conv_lhs => rw [hu]
        rw [coeff_mul_C, coeff_map]; rfl
      have hj : h.coeff j = σ (h.coeff j) * u.coeff 0 := by
        conv_lhs => rw [hu]
        rw [coeff_mul_C, coeff_map]; rfl
      calc h.coeff i * σ (h.coeff j) = σ (h.coeff i) * u.coeff 0 * σ (h.coeff j) := by
            rw [← hi]
        _ = σ (h.coeff i) * (σ (h.coeff j) * u.coeff 0) := by ring
        _ = _ := by rw [← hj]
  · obtain ⟨u, hu⟩ := h1
    have hs0 : hstar n (b : K) h ≠ 0 := by
      rintro h0; rw [h0, mul_zero] at heq; exact hfK0 heq
    have hu0 : u ≠ 0 := by rintro rfl; rw [mul_zero] at hu; exact hs0 hu
    have hud : u.natDegree = 0 := by
      have h3 := congrArg natDegree hu
      rw [natDegree_mul hσh0 hu0, hσdeg] at h3
      have := natDegree_hstar_le n (b : K) h
      omega
    rw [eq_C_of_natDegree_eq_zero hud, mul_comm] at hu
    exact ⟨u.coeff 0, hu, hprop⟩

/-! ### Consequences of `h* = c' h̄` -/

lemma coeff_hstar' {R : Type*} [CommRing R] (n : ℕ) (b : R) (h : R[X]) (k : ℕ) :
    (hstar n b h).coeff k = if k ≤ n then h.coeff (n - k) * b ^ (n - k) else 0 := by
  split_ifs with hk
  · have := coeff_hstar n b h (show n - k ≤ n by omega)
    rwa [show n - (n - k) = k by omega] at this
  · exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (natDegree_hstar_le n b h) (by omega))

lemma hstar_hstar {R : Type*} [CommRing R] (n : ℕ) (b : R) {h : R[X]} (hh : h.natDegree ≤ n) :
    hstar n b (hstar n b h) = C (b ^ n) * h := by
  refine Polynomial.ext fun k => ?_
  rw [coeff_hstar', coeff_C_mul]
  split_ifs with hk
  · rw [coeff_hstar', if_pos (by omega), show n - (n - k) = k by omega, mul_assoc, ← pow_add,
      show k + (n - k) = n by omega, mul_comm]
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]

variable {σ : K ≃ₐ[ℚ] K}

lemma hstar_map_conj (n : ℕ) (b : ℤ) (h : K[X]) :
    (hstar n (b : K) h).map (σ : K →+* K) = hstar n (b : K) (h.map (σ : K →+* K)) := by
  rw [hstar_map]; simp

/-- Under `h* = c' h̄`: `c' · σ(c') = bⁿ`. -/
lemma norm_c' (hσσ : ∀ x : K, σ (σ x) = x) {n : ℕ} {b : ℤ} {h : K[X]} (hh : h.natDegree = n)
    (hh0 : h ≠ 0) {c' : K} (hc' : hstar n (b : K) h = C c' * h.map (σ : K →+* K)) :
    c' * σ c' = (b : K) ^ n := by
  have h1 := hstar_hstar n (b : K) hh.le
  have hmm : (h.map (σ : K →+* K)).map (σ : K →+* K) = h := by
    rw [Polynomial.map_map]
    conv_rhs => rw [← Polynomial.map_id (p := h)]
    congr 1; exact RingHom.ext fun x => hσσ x
  have h2 : hstar n (b : K) (h.map (σ : K →+* K)) = C (σ c') * h := by
    rw [← hstar_map_conj, hc', Polynomial.map_mul, map_C, hmm]; rfl
  rw [hc', hstar_C_mul, h2, ← mul_assoc, ← C_mul] at h1
  have := congrArg (fun p => p.coeff n) h1
  simp only [coeff_C_mul] at this
  have hn0 : h.coeff n ≠ 0 := by
    have := leadingCoeff_ne_zero.2 hh0; rwa [leadingCoeff, hh] at this
  exact mul_right_cancel₀ hn0 this

/-- Under `h* = c' h̄`: `θᵢ bⁱ = c' σ(θ_{n-i})`. -/
lemma coeff_rel {n : ℕ} {b : ℤ} {h : K[X]} {c' : K}
    (hc' : hstar n (b : K) h = C c' * h.map (σ : K →+* K)) {i : ℕ} (hi : i ≤ n) :
    h.coeff i * (b : K) ^ i = c' * σ (h.coeff (n - i)) := by
  have := congrArg (fun p => p.coeff (n - i)) hc'
  simp only [coeff_C_mul, coeff_map] at this
  rw [coeff_hstar n (b : K) h hi] at this
  exact this

/-- `q = c c'` is rational. -/
lemma rational_q (hσσ : ∀ x : K, σ (σ x) = x) {n : ℕ} {b : ℤ} {f : ℤ[X]} (hf : f ≠ 0)
    {c c' : K} {h : K[X]}
    (heq : (toQ f).map (algebraMap ℚ K) = C c * h * hstar n (b : K) h)
    (hc' : hstar n (b : K) h = C c' * h.map (σ : K →+* K)) :
    σ (c * c') = c * c' := by
  set σh := h.map (σ : K →+* K)
  set fK := (toQ f).map (algebraMap ℚ K)
  have hfK0 : fK ≠ 0 := by
    rw [Ne, Polynomial.map_eq_zero_iff (algebraMap ℚ K).injective,
      Polynomial.map_eq_zero_iff (RingHom.injective_int _)]; exact hf
  have e1 : fK = C (c * c') * (h * σh) := by rw [heq, hc', C_mul]; ring
  have hfix' : fK.map (σ : K →+* K) = fK := by
    simp only [fK, Polynomial.map_map]
    congr 1
    exact RingHom.ext fun x => σ.commutes x
  have hmm : σh.map (σ : K →+* K) = h := by
    rw [Polynomial.map_map]
    conv_rhs => rw [← Polynomial.map_id (p := h)]
    congr 1; exact RingHom.ext fun x => hσσ x
  have e2 : fK = C (σ (c * c')) * (h * σh) := by
    conv_lhs => rw [← hfix', e1]
    rw [Polynomial.map_mul, map_C, Polynomial.map_mul, hmm]; rw [mul_comm σh h]; rfl
  have hP : h * σh ≠ 0 := by rintro h0; rw [h0, mul_zero] at e1; exact hfK0 e1
  have := e2.symm.trans e1
  have h3 := congrArg leadingCoeff this
  simp only [leadingCoeff_mul, leadingCoeff_C] at h3
  rw [← leadingCoeff_mul] at h3
  exact mul_right_cancel₀ (leadingCoeff_ne_zero.2 hP) h3

/-- A quadratic subfield of `ℂ` is either real, or stable under complex conjugation, which then
induces `σ`. -/
lemma real_or_conj (hK : Module.finrank ℚ K = 2) (σ : K ≃ₐ[ℚ] K)
    (huniq : ∀ τ : K ≃ₐ[ℚ] K, τ = 1 ∨ τ = σ) :
    (∀ x : K, ((x : ℂ)).im = 0) ∨ (∀ x : K, ((σ x : K) : ℂ) = (starRingEnd ℂ) (x : ℂ)) := by
  haveI : Algebra.IsQuadraticExtension ℚ K := ⟨hK⟩
  set χ : ℂ ≃ₐ[ℚ] ℂ := Complex.conjAe.restrictScalars ℚ
  set τ := χ.restrictNormal K
  have hτ : ∀ x : K, ((τ x : K) : ℂ) = (starRingEnd ℂ) (x : ℂ) := fun x =>
    AlgEquiv.restrictNormal_commutes χ K x
  rcases huniq τ with h | h
  · left
    intro x
    have := hτ x
    rw [h] at this
    exact Complex.conj_eq_iff_im.1 this.symm
  · right
    intro x
    rw [← h]
    exact hτ x

end BTwisted
