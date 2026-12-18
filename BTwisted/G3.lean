import BTwisted.Basic

/-!
# Section 5: Theorem 5.1 (the `G₃` bound)

`f = τ_b(g)` has `G_f ⊆ G₃` when `f = c · h · xⁿh(b/x)` over a field `K` with `[K : ℚ] ≤ 2`
(`G3Factorization`). We split according to `[K : ℚ]`:

* `[K : ℚ] = 1` (**rational case**, `g3_rational`, **proved** from Gelfond's lemma): normalizing
  `h` to be a primitive integer polynomial, Gauss's lemma gives `|c| ≥ |b|^{-n}`, so
  `Ht(h) ≪ √H`; then `f` is determined by `h` and its leading coefficient, giving
  `O(H^{(n+3)/2}) ⊆ O(H^{n-1})` for `n ≥ 5`;
* `[K : ℚ] = 2` (**quadratic case**, `g3_quadratic` in `G3Final.lean`, proved in
  `G3Alg` … `G3Sum`: class group normalization, units, lattice points of the content ideal).
-/

open Polynomial

namespace BTwisted

/-! ### The reversed factor `h*(x) = xⁿ h(b/x)` -/

/-- `h*(x) = xⁿ h(b/x) = ∑ hᵢ bⁱ x^{n-i}`. -/
noncomputable def hstar {R : Type*} [CommRing R] (n : ℕ) (b : R) (h : R[X]) : R[X] :=
  ∑ i ∈ Finset.range (n + 1), C (h.coeff i * b ^ i) * X ^ (n - i)

lemma coeff_hstar {R : Type*} [CommRing R] (n : ℕ) (b : R) (h : R[X]) {i : ℕ} (hi : i ≤ n) :
    (hstar n b h).coeff (n - i) = h.coeff i * b ^ i := by
  unfold hstar
  rw [finsetSum_coeff, Finset.sum_eq_single i]
  · rw [coeff_C_mul_X_pow, if_pos rfl]
  · intro j hj hji
    rw [Finset.mem_range] at hj
    rw [coeff_C_mul_X_pow, if_neg (by omega)]
  · intro h; exact absurd (Finset.mem_range.2 (by omega)) h

lemma natDegree_hstar_le {R : Type*} [CommRing R] (n : ℕ) (b : R) (h : R[X]) :
    (hstar n b h).natDegree ≤ n := by
  unfold hstar
  apply natDegree_sum_le_of_forall_le
  intro i _
  exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)

lemma hstar_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (n : ℕ) (b : R) (h : R[X]) :
    (hstar n b h).map φ = hstar n (φ b) (h.map φ) := by
  simp [hstar, Polynomial.map_sum, coeff_map]

lemma hstar_C_mul {R : Type*} [CommRing R] (n : ℕ) (b r : R) (h : R[X]) :
    hstar n b (C r * h) = C r * hstar n b h := by
  simp only [hstar, coeff_C_mul, Finset.mul_sum, C_mul, mul_assoc]

/-! ### Splitting by the degree of the field of definition -/

/-- `f = c · h · h*` over `ℚ`. -/
def RatFact (n : ℕ) (b : ℤ) (f : ℤ[X]) : Prop :=
  ∃ (c : ℚ) (h : ℚ[X]), h.natDegree = n ∧ toQ f = C c * h * hstar n (b : ℚ) h

/-- `f = c · h · h*` over a quadratic field. -/
def QuadFact (n : ℕ) (b : ℤ) (f : ℤ[X]) : Prop :=
  ∃ K : IntermediateField ℚ ℂ, Module.finrank ℚ K = 2 ∧
    ∃ (c : K) (h : K[X]), h.natDegree = n ∧
      (toQ f).map (algebraMap ℚ K) =
        C c * h * ∑ i ∈ Finset.range (n + 1), C (h.coeff i * (b : K) ^ i) * X ^ (n - i)

lemma g3Fact_cases {n : ℕ} {b : ℤ} {f : ℤ[X]} (hf : G3Factorization n b f) :
    RatFact n b f ∨ QuadFact n b f := by
  obtain ⟨K, h0, h2, c, h, hdeg, heq⟩ := hf
  rcases (show Module.finrank ℚ K = 1 ∨ Module.finrank ℚ K = 2 by omega) with h1 | h1
  · left
    have hK : K = ⊥ := IntermediateField.finrank_eq_one_iff.1 h1
    let e : K ≃ₐ[ℚ] ℚ := (IntermediateField.equivOfEq hK).trans (IntermediateField.botEquiv ℚ ℂ)
    refine ⟨e c, h.map (e : K →+* ℚ), ?_, ?_⟩
    · rw [natDegree_map_eq_of_injective e.injective, hdeg]
    · have := congrArg (Polynomial.map (e : K →+* ℚ)) heq
      rw [Polynomial.map_map] at this
      have e1 : ((e : K →+* ℚ).comp (algebraMap ℚ K)) = RingHom.id ℚ := by
        ext x; simp
      rw [e1, Polynomial.map_id] at this
      rw [this]
      simp [hstar, Polynomial.map_sum, coeff_map]
  · right
    exact ⟨K, h1, c, h, hdeg, heq⟩

/-! ### The rational case -/

/-- Normalization: `h` primitive integral, and then `|b|ⁿ |c| ≥ 1` by Gauss's lemma. -/
lemma ratFact_normalize {n : ℕ} {b : ℤ} (hb : b ≠ 0) {f : ℤ[X]} (hf : f ≠ 0)
    (hR : RatFact n b f) :
    ∃ (h₀ : ℤ[X]) (c₀ : ℚ), h₀.natDegree ≤ n ∧ c₀ ≠ 0 ∧ (1 : ℝ) ≤ |(b : ℝ)| ^ n * |(c₀ : ℝ)| ∧
      toQ f = C c₀ * (toQ h₀ * hstar n (b : ℚ) (toQ h₀)) := by
  classical
  obtain ⟨c, h, hdeg, heq⟩ := hR
  have hf' : toQ f ≠ 0 := by
    rw [Ne, Polynomial.map_eq_zero_iff (RingHom.injective_int _)]; exact hf
  have hh0 : h ≠ 0 := by rintro rfl; simp at heq; exact hf' heq
  obtain ⟨m, hm, hmap⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) h
  set P := IsLocalization.integerNormalization (nonZeroDivisors ℤ) h
  have hm0 : m ≠ 0 := nonZeroDivisors.ne_zero hm
  set h₀ := P.primPart
  have hP : P = C P.content * h₀ := eq_C_content_mul_primPart P
  have halg : algebraMap ℤ ℚ = Int.castRingHom ℚ := by ext; simp
  rw [halg] at hmap
  -- `h = C r * toQ h₀`
  set r : ℚ := (P.content : ℚ) / m
  have hhr : h = C r * toQ h₀ := by
    have h1 : toQ P = C (m : ℚ) * h := by
      show P.map (Int.castRingHom ℚ) = _
      rw [hmap]; ext i; simp
    have h2 : toQ P = C (P.content : ℚ) * toQ h₀ := by
      conv_lhs => rw [hP]
      simp [Polynomial.map_mul]
    have hmQ : (m : ℚ) ≠ 0 := by exact_mod_cast hm0
    calc h = C (m : ℚ)⁻¹ * (C (m : ℚ) * h) := by
          rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ hmQ, C_1, one_mul]
      _ = C r * toQ h₀ := by
          rw [← h1, h2, ← mul_assoc, ← C_mul]; congr 2; simp only [r]; ring
  have hr0 : r ≠ 0 := by rintro hr; rw [hr, C_0, zero_mul] at hhr; exact hh0 hhr
  set c₀ := c * r ^ 2
  have heq' : toQ f = C c₀ * (toQ h₀ * hstar n (b : ℚ) (toQ h₀)) := by
    rw [heq, hhr, hstar_C_mul]
    simp only [c₀, C_mul, pow_two]; ring
  have hc₀ : c₀ ≠ 0 := by
    rintro hc; rw [hc, C_0, zero_mul] at heq'; exact hf' heq'
  have hdeg₀ : h₀.natDegree ≤ n := by
    have : (toQ h₀).natDegree = h₀.natDegree :=
      natDegree_map_eq_of_injective (RingHom.injective_int _) _
    rw [← this, ← hdeg, hhr, natDegree_C_mul hr0]
  refine ⟨h₀, c₀, hdeg₀, hc₀, ?_, heq'⟩
  -- the content argument
  set hs := hstar n b h₀
  have hsQ : hs.map (Int.castRingHom ℚ) = hstar n (b : ℚ) (toQ h₀) := by
    rw [hstar_map]; simp
  set Q := h₀ * hs
  have hcont₀ : h₀.content = 1 := content_primPart P
  have hcs : hs.content ∣ b ^ n := by
    have h1 : hs.content ∣ (C (b ^ n) * h₀).content := by
      rw [dvd_content_iff_C_dvd, C_dvd_iff_dvd_coeff]
      intro i
      rw [coeff_C_mul]
      by_cases hi : i ≤ n
      · have h2 := content_dvd_coeff (p := hs) (n - i)
        rw [coeff_hstar n b h₀ hi] at h2
        calc hs.content ∣ h₀.coeff i * b ^ i := h2
          _ ∣ b ^ n * h₀.coeff i := ⟨b ^ (n - i), by
              rw [show b ^ n = b ^ i * b ^ (n - i) by rw [← pow_add]; congr 1; omega]; ring⟩
      · rw [coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]; exact dvd_zero _
    rw [content_C_mul, hcont₀, mul_one] at h1
    exact h1.trans (normalize_associated (b ^ n)).dvd
  -- `den · f = num · Q`
  set num := c₀.num
  set den := c₀.den
  have hnum : num ≠ 0 := Rat.num_ne_zero.2 hc₀
  have hZ : C (den : ℤ) * f = C num * Q := by
    apply Polynomial.map_injective _ (RingHom.injective_int (Int.castRingHom ℚ))
    have heq'' : f.map (Int.castRingHom ℚ) = C c₀ * (toQ h₀ * hstar n (b : ℚ) (toQ h₀)) := heq'
    rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_C, heq'',
      Polynomial.map_mul, hsQ, ← mul_assoc, ← C_mul]
    congr 2
    simp only [eq_intCast, Int.cast_natCast]
    exact Rat.den_mul_eq_num c₀
  have hcontZ := congrArg Polynomial.content hZ
  rw [content_C_mul, content_C_mul, content_mul, hcont₀, one_mul] at hcontZ
  have hden_dvd : (den : ℤ) ∣ num * hs.content := by
    have : (den : ℤ) ∣ normalize num * hs.content := by
      rw [← hcontZ, Int.normalize_coe_nat]; exact dvd_mul_right _ _
    exact this.trans (mul_dvd_mul_right (normalize_associated num).dvd _)
  have hcop : IsCoprime (den : ℤ) num := by
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm]
    exact c₀.reduced
  have hden_b : (den : ℤ) ∣ b ^ n := (hcop.dvd_of_dvd_mul_left hden_dvd).trans hcs
  have hden_le : (den : ℝ) ≤ |(b : ℝ)| ^ n := by
    have h1 := Int.natAbs_dvd_natAbs.2 hden_b
    rw [Int.natAbs_natCast, Int.natAbs_pow] at h1
    have h2 := Nat.le_of_dvd (by positivity) h1
    calc (den : ℝ) ≤ ((b.natAbs ^ n : ℕ) : ℝ) := by exact_mod_cast h2
      _ = |(b : ℝ)| ^ n := by push_cast; rw [Nat.cast_natAbs, Int.cast_abs]
  have hc₀R : (c₀ : ℝ) = num / den := by
    rw [← Rat.num_div_den c₀]; push_cast; rfl
  have hnum1 : (1 : ℝ) ≤ |(num : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hnum
  have hden0 : (0 : ℝ) < den := by exact_mod_cast c₀.den_pos
  rw [hc₀R, abs_div, abs_of_pos hden0]
  rw [mul_div_assoc', le_div_iff₀ hden0]
  nlinarith [abs_nonneg (b : ℝ), pow_nonneg (abs_nonneg (b : ℝ)) n]

/-- The rational `G₃` locus. -/
def G3RatSet (n : ℕ) (b : ℤ) (H : ℝ) : Set ℤ[X] :=
  {g | g.natDegree = n ∧ htB n b (tau n b g) ≤ H ∧ RatFact n b (tau n b g)}

/-- **Rational case of Theorem 5.1**: `O(H^{(n+3)/2}) ⊆ O(H^{n-1})` for `n ≥ 5`. -/
theorem g3_rational (n : ℕ) (hn : 5 ≤ n) {b : ℤ} (hb : b ≠ 0) :
    ∃ C : ℝ, ∀ H : ℝ, 1 ≤ H → ((G3RatSet n b H).ncard : ℝ) ≤ C * H ^ (n - 1) := by
  classical
  set G : ℝ := 2 ^ (2 * n) * ((2 * n : ℕ) + 1)
  set B : ℝ := |(b : ℝ)| ^ n
  have hb1 : (1 : ℝ) ≤ |(b : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hb
  have hB : 1 ≤ B := one_le_pow₀ hb1
  have hG : 1 ≤ G := by
    have : (1 : ℝ) ≤ 2 ^ (2 * n) := one_le_pow₀ (by norm_num)
    have : (1 : ℝ) ≤ ((2 * n : ℕ) : ℝ) + 1 := by linarith [(Nat.cast_nonneg (2 * n) : (0 : ℝ) ≤ _)]
    nlinarith
  set c := G * B
  have hc : 1 ≤ c := by nlinarith
  refine ⟨3 ^ (n + 2) * c ^ (n - 2), fun H hH => ?_⟩
  have hH0 : 0 < H := by linarith
  set s := Real.sqrt (c * H)
  have hs1 : 1 ≤ s := by rw [Real.one_le_sqrt]; nlinarith
  have hs2 : s ^ 2 = c * H := Real.sq_sqrt (by positivity)
  -- data attached to each polynomial
  have hdata : ∀ g ∈ G3RatSet n b H, ∃ h₀ : ℤ[X], ∃ c₀ : ℚ, h₀ ∈ rbox (n + 1) s ∧
      toQ (tau n b g) = C c₀ * (toQ h₀ * hstar n (b : ℚ) (toQ h₀)) := by
    intro g ⟨hg, hH', hR⟩
    have hg0 : g ≠ 0 := by rintro rfl; simp at hg; omega
    have hf0 : tau n b g ≠ 0 := by rwa [Ne, tau_eq_zero_iff b hg.le]
    have hfdeg : (tau n b g).natDegree ≤ 2 * n := by
      rw [natDegree_tau b hg.le hg0, hg]; omega
    obtain ⟨h₀, c₀, hdeg₀, hc₀, hc₀b, heq⟩ := ratFact_normalize hb hf0 hR
    refine ⟨h₀, c₀, ⟨fun i hi => coeff_eq_zero_of_natDegree_lt (by omega), fun i => ?_⟩, heq⟩
    by_cases hi : i ≤ n
    swap
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]; simp; linarith
    -- Gelfond
    set P := toQ h₀
    set Q := hstar n (b : ℚ) P
    have hPQ : P * Q = C c₀⁻¹ * toQ (tau n b g) := by
      rw [heq, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hc₀, C_1, one_mul]
    have hdegPQ : P.natDegree + Q.natDegree ≤ 2 * n := by
      have : P.natDegree = h₀.natDegree :=
        natDegree_map_eq_of_injective (RingHom.injective_int _) _
      have : Q.natDegree ≤ n := natDegree_hstar_le n (b : ℚ) P
      omega
    have hT : ∀ j, |((P * Q).coeff j : ℝ)| ≤ B * H := by
      intro j
      rw [hPQ, coeff_C_mul, coeff_map]
      push_cast
      rw [abs_mul, abs_inv]
      have h1 : |(c₀ : ℝ)|⁻¹ ≤ B := by
        rw [inv_le_iff_one_le_mul₀ (abs_pos.2 (by exact_mod_cast hc₀))]
        linarith [hc₀b]
      have h2 : |((tau n b g).coeff j : ℝ)| ≤ H :=
        (abs_coeff_le_htB hb hfdeg j).trans hH'
      exact mul_le_mul h1 (by simpa using h2) (abs_nonneg _) (by linarith)
    have hgel := gelfond_height (2 * n) P Q hdegPQ (B * H) hT i (n - i)
    have hQi : (Q.coeff (n - i) : ℝ) = (h₀.coeff i : ℝ) * (b : ℝ) ^ i := by
      rw [coeff_hstar n (b : ℚ) P hi]
      simp [P, coeff_map]
    rw [hQi] at hgel
    have hPi : (P.coeff i : ℝ) = (h₀.coeff i : ℝ) := by simp [P, coeff_map]
    rw [hPi, abs_mul, abs_pow] at hgel
    have hbi : (1 : ℝ) ≤ |(b : ℝ)| ^ i := one_le_pow₀ hb1
    have hsq : |(h₀.coeff i : ℝ)| ^ 2 ≤ s ^ 2 := by
      rw [hs2]
      have : |(h₀.coeff i : ℝ)| * |(h₀.coeff i : ℝ)| ≤
          |(h₀.coeff i : ℝ)| * (|(h₀.coeff i : ℝ)| * |(b : ℝ)| ^ i) := by
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        nlinarith [abs_nonneg (h₀.coeff i : ℝ)]
      have hGn : (2 : ℝ) ^ (2 * n) * ((2 * n : ℕ) + 1 : ℝ) = G := by simp [G]
      push_cast at hgel hGn
      nlinarith
    rw [sq_abs] at hsq
    exact abs_le.2 (abs_le_of_sq_le_sq' hsq (by linarith))
  choose! h₀f c₀f hbox heqf using hdata
  set T : Set (ℤ[X] × ℤ) := rbox (n + 1) s ×ˢ (Finset.Icc (-(⌊H⌋₊ : ℤ)) ⌊H⌋₊ : Set ℤ)
  have hTfin : T.Finite := (rbox_finite _ _).prod (Finset.finite_toSet _)
  have hmaps : ∀ g ∈ G3RatSet n b H, (h₀f g, (tau n b g).leadingCoeff) ∈ T := by
    intro g hgS
    have ⟨hg, hH', _⟩ := hgS
    refine ⟨hbox g hgS, ?_⟩
    have hg0 : g ≠ 0 := by rintro rfl; simp at hg; omega
    have hfdeg : (tau n b g).natDegree ≤ 2 * n := by
      rw [natDegree_tau b hg.le hg0, hg]; omega
    have h1 : |((tau n b g).leadingCoeff : ℝ)| ≤ H :=
      (abs_coeff_le_htB hb hfdeg _).trans hH'
    have h2 : |(tau n b g).leadingCoeff| ≤ (⌊H⌋₊ : ℤ) := by
      have h3 : ((tau n b g).leadingCoeff.natAbs : ℝ) ≤ H := by
        rw [Nat.cast_natAbs, Int.cast_abs]; exact h1
      have := Nat.le_floor h3
      rw [Int.abs_eq_natAbs]; exact_mod_cast this
    rw [Finset.coe_Icc, Set.mem_Icc]
    exact abs_le.1 h2
  have hinj : Set.InjOn (fun g => (h₀f g, (tau n b g).leadingCoeff)) (G3RatSet n b H) := by
    intro g hgS g' hgS' he
    simp only [Prod.mk.injEq] at he
    obtain ⟨e1, e2⟩ := he
    have hgS₀ := hgS; have hgS₀' := hgS'
    obtain ⟨hg, -, -⟩ := hgS
    obtain ⟨hg', -, -⟩ := hgS'
    have q1 := heqf g hgS₀
    have q2 := heqf g' hgS₀'
    rw [e1] at q1
    set R := toQ (h₀f g') * hstar n (b : ℚ) (toQ (h₀f g'))
    have hR0 : R ≠ 0 := by
      intro h0; rw [h0, mul_zero] at q2
      have hg0 : g' ≠ 0 := by rintro rfl; simp at hg'; omega
      have : tau n b g' = 0 :=
        Polynomial.map_injective _ (RingHom.injective_int (Int.castRingHom ℚ)) (by simpa using q2)
      exact hg0 ((tau_eq_zero_iff b hg'.le).1 this)
    have l1 := congrArg leadingCoeff q1
    have l2 := congrArg leadingCoeff q2
    rw [leadingCoeff_mul, leadingCoeff_C, leadingCoeff_map_of_injective
      (RingHom.injective_int _)] at l1 l2
    rw [e2] at l1
    have hlR : R.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hR0
    have hc : c₀f g = c₀f g' := by
      apply mul_right_cancel₀ hlR; rw [← l1, ← l2]
    have hf : tau n b g = tau n b g' :=
      Polynomial.map_injective _ (RingHom.injective_int (Int.castRingHom ℚ))
        (by show toQ _ = toQ _; rw [q1, q2, hc])
    exact tau_injOn n b hg.le hg'.le hf
  have hcard := Set.ncard_le_ncard_of_injOn _ hmaps hinj hTfin
  have hTcard : (T.ncard : ℝ) ≤ (3 * s) ^ (n + 1) * (3 * H) := by
    rw [Set.ncard_prod, Set.ncard_coe_finset, Int.card_Icc]
    push_cast
    have h1 := rbox_ncard_le (n + 1) hs1
    have hf : (⌊H⌋₊ : ℝ) ≤ H := Nat.floor_le hH0.le
    have h2 : (((⌊H⌋₊ : ℤ) + 1 - -(⌊H⌋₊ : ℤ)).toNat : ℝ) ≤ 3 * H := by
      rw [show ((⌊H⌋₊ : ℤ) + 1 - -(⌊H⌋₊ : ℤ)).toNat = 2 * ⌊H⌋₊ + 1 by omega]
      push_cast; linarith
    exact mul_le_mul h1 h2 (by positivity) (by positivity)
  have hfinal : (3 * s) ^ (n + 1) * (3 * H) ≤ 3 ^ (n + 2) * c ^ (n - 2) * H ^ (n - 1) := by
    have h1 : s ^ (n + 1) ≤ s ^ (2 * (n - 2)) := pow_le_pow_right₀ hs1 (by omega)
    have h2 : s ^ (2 * (n - 2)) = c ^ (n - 2) * H ^ (n - 2) := by
      rw [pow_mul, hs2, mul_pow]
    have h3 : H ^ (n - 1) = H ^ (n - 2) * H := by
      rw [show n - 1 = n - 2 + 1 by omega, pow_succ]
    rw [mul_pow, h3, show 3 ^ (n + 2) = (3 : ℝ) ^ (n + 1) * 3 by rw [pow_succ]]
    calc 3 ^ (n + 1) * s ^ (n + 1) * (3 * H) ≤ 3 ^ (n + 1) * s ^ (2 * (n - 2)) * (3 * H) := by
          gcongr
      _ = _ := by rw [h2]; ring
  calc ((G3RatSet n b H).ncard : ℝ) ≤ (T.ncard : ℝ) := by exact_mod_cast hcard
    _ ≤ _ := hTcard
    _ ≤ _ := hfinal

end BTwisted
