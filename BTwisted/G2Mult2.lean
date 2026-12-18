import BTwisted.G2Mult
import BTwisted.G2Prim
import BTwisted.G3Aux

/-!
# Lemma 4.8: polynomials defining a given field (nonmonic)

The number of integer polynomials of degree `n` with coefficients in `[-H, H]` having a root
generating a given `Sₙ`-field `K` is `O_η(H^{2+η} |Disc K|^{-1/(2n)})`.
-/

open Polynomial NumberField Height

namespace BTwisted

lemma IsSnField.isIntegral_gen {n : ℕ} {K : IntermediateField ℚ ℂ} (hK : IsSnField n K) :
    ∃ α : ℂ, K = IntermediateField.adjoin ℚ {α} ∧ IsIntegral ℚ α ∧
      (minpoly ℚ α).natDegree = n := by
  obtain ⟨α, q, rfl, hirr, hroot, hdeg, -⟩ := hK
  have hα : IsIntegral ℚ α := (show IsAlgebraic ℚ α from ⟨q, hirr.ne_zero, hroot⟩).isIntegral
  refine ⟨α, rfl, hα, ?_⟩
  rw [← minpoly.eq_of_irreducible hirr hroot, natDegree_mul_C (by simp [hirr.ne_zero]), hdeg]

lemma IsSnField.finiteDimensional {n : ℕ} {K : IntermediateField ℚ ℂ} (hK : IsSnField n K) :
    FiniteDimensional ℚ K := by
  obtain ⟨α, rfl, hα, -⟩ := hK.isIntegral_gen
  exact IntermediateField.adjoin.finiteDimensional hα

lemma IsSnField.finrank_eq {n : ℕ} {K : IntermediateField ℚ ℂ} (hK : IsSnField n K) :
    Module.finrank ℚ K = n := by
  obtain ⟨α, rfl, hα, hn⟩ := hK.isIntegral_gen
  rw [IntermediateField.adjoin.finrank hα, hn]

/-- Generators of a subfield of `ℂ`, read inside the subfield. -/
lemma adjoin_eq_top_of {K : IntermediateField ℚ ℂ} [FiniteDimensional ℚ K] (γ : K)
    (h : IntermediateField.adjoin ℚ {(γ : ℂ)} = K) :
    IntermediateField.adjoin ℚ {γ} = ⊤ := by
  apply IntermediateField.map_injective K.val
  rw [IntermediateField.adjoin_map, Set.image_singleton, ← AlgHom.fieldRange_eq_map,
    IntermediateField.fieldRange_val]
  exact h

lemma aeval_toQ (P : ℤ[X]) (α : ℂ) : aeval α (toQ P) = aeval α P := by
  unfold toQ
  rw [show Int.castRingHom ℚ = algebraMap ℤ ℚ from RingHom.ext_int _ _, aeval_map_algebraMap]

/-- An integer polynomial of the right degree vanishing at `α` is a multiple of its minimal
polynomial. -/
lemma toQ_eq_C_mul_minpoly {P : ℤ[X]} {α : ℂ} (hα : IsIntegral ℚ α) (hroot : aeval α P = 0)
    (hdeg : P.natDegree = (minpoly ℚ α).natDegree) :
    toQ P = C (toQ P).leadingCoeff * minpoly ℚ α := by
  apply eq_leadingCoeff_mul_of_monic_of_dvd_of_natDegree_le (minpoly.monic hα)
  · exact minpoly.dvd ℚ α (by rw [aeval_toQ, hroot])
  · rw [natDegree_map_eq_of_injective (RingHom.injective_int _), hdeg]

lemma irreducible_toQ {P : ℤ[X]} {α : ℂ} (hα : IsIntegral ℚ α) (hroot : aeval α P = 0)
    (hdeg : P.natDegree = (minpoly ℚ α).natDegree) (hP : P ≠ 0) : Irreducible (toQ P) := by
  have h := toQ_eq_C_mul_minpoly hα hroot hdeg
  have hl : (toQ P).leadingCoeff ≠ 0 := by
    rw [Ne, leadingCoeff_eq_zero]
    exact (Polynomial.map_ne_zero_iff (RingHom.injective_int _)).2 hP
  rw [h]
  exact (associated_unit_mul_right _ _ (isUnit_C.2 (Ne.isUnit hl))).irreducible
    (minpoly.irreducible hα)

lemma irreducible_primPart {g : ℤ[X]} {α : ℂ} (hα : IsIntegral ℚ α) (hroot : aeval α g = 0)
    (hdeg : g.natDegree = (minpoly ℚ α).natDegree) (hg : g ≠ 0) :
    Irreducible g.primPart ∧ aeval α g.primPart = 0 := by
  have hc : (g.content : ℂ) ≠ 0 := by exact_mod_cast (content_eq_zero_iff.not.2 hg)
  have hr : aeval α g.primPart = 0 := by
    have := hroot
    rw [eq_C_content_mul_primPart g, map_mul, aeval_C] at this
    simpa [hc] using this
  refine ⟨?_, hr⟩
  rw [IsPrimitive.Int.irreducible_iff_irreducible_map_cast (isPrimitive_primPart g)]
  exact irreducible_toQ hα hr (by rw [natDegree_primPart, hdeg]) (primPart_ne_zero g)

/-- A polynomial of the right degree vanishing at `α` is determined by its content and the sign
of its leading coefficient. -/
lemma eq_of_root_content_sign {g₁ g₂ : ℤ[X]} {α : ℂ} (hα : IsIntegral ℚ α)
    (h₁ : aeval α g₁ = 0) (h₂ : aeval α g₂ = 0)
    (hd₁ : g₁.natDegree = (minpoly ℚ α).natDegree) (hd₂ : g₂.natDegree = (minpoly ℚ α).natDegree)
    (hg₁ : g₁ ≠ 0) (hg₂ : g₂ ≠ 0) (hc : g₁.content = g₂.content)
    (hs : Int.sign g₁.leadingCoeff = Int.sign g₂.leadingCoeff) : g₁ = g₂ := by
  obtain ⟨-, hr₁⟩ := irreducible_primPart hα h₁ hd₁ hg₁
  obtain ⟨-, hr₂⟩ := irreducible_primPart hα h₂ hd₂ hg₂
  have e₁ := toQ_eq_C_mul_minpoly hα hr₁ (by rw [natDegree_primPart, hd₁])
  have e₂ := toQ_eq_C_mul_minpoly hα hr₂ (by rw [natDegree_primPart, hd₂])
  have hl₁ : (toQ g₁.primPart).leadingCoeff ≠ 0 := by
    rw [Ne, leadingCoeff_eq_zero]
    exact (Polynomial.map_ne_zero_iff (RingHom.injective_int _)).2 (primPart_ne_zero _)
  have key : toQ g₂.primPart =
      C ((toQ g₂.primPart).leadingCoeff / (toQ g₁.primPart).leadingCoeff) * toQ g₁.primPart := by
    set l₁ := (toQ g₁.primPart).leadingCoeff
    set l₂ := (toQ g₂.primPart).leadingCoeff
    rw [e₁, ← mul_assoc, ← C_mul, div_mul_cancel₀ _ hl₁]
    exact e₂
  have hg : g₂ = g₁ ∨ g₂ = -g₁ := by
    rcases prim_eq_of_rat (isPrimitive_primPart g₁) (isPrimitive_primPart g₂) key with h | h
    · left; rw [eq_C_content_mul_primPart g₂, eq_C_content_mul_primPart g₁, h, hc]
    · right; rw [eq_C_content_mul_primPart g₂, eq_C_content_mul_primPart g₁, h, hc]; ring
  rcases hg with h | h
  · exact h.symm
  · exfalso
    rw [h, leadingCoeff_neg, Int.sign_neg] at hs
    have : Int.sign g₁.leadingCoeff = 0 := by omega
    rw [Int.sign_eq_zero_iff_zero, leadingCoeff_eq_zero] at this
    exact hg₁ this

lemma sum_norm_coeff_le {P : ℤ[X]} {t : ℝ} (hP : ∀ i, |(P.coeff i : ℝ)| ≤ t) :
    (P.map (Int.castRingHom ℂ)).sum (fun _ a => ‖a‖) ≤ (P.natDegree + 1) * t := by
  classical
  rw [Polynomial.sum_def]
  have hsub : (P.map (Int.castRingHom ℂ)).support ⊆ Finset.range (P.natDegree + 1) := by
    intro i hi
    rw [Finset.mem_range, Nat.lt_succ_iff]
    exact (le_natDegree_of_mem_supp i hi).trans (natDegree_map_le)
  have ht : 0 ≤ t := (abs_nonneg _).trans (hP 0)
  calc ∑ i ∈ (P.map (Int.castRingHom ℂ)).support, ‖(P.map (Int.castRingHom ℂ)).coeff i‖
      ≤ ∑ i ∈ Finset.range (P.natDegree + 1), ‖(P.map (Int.castRingHom ℂ)).coeff i‖ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => norm_nonneg _)
    _ ≤ ∑ _i ∈ Finset.range (P.natDegree + 1), t := by
        apply Finset.sum_le_sum; intro i _
        rw [coeff_map, eq_intCast, Complex.norm_intCast]
        exact hP i
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring

lemma content_nonneg (g : ℤ[X]) : 0 ≤ g.content :=
  Int.nonneg_of_normalize_eq_self normalize_content

lemma sum_Icc_inv_rpow_le (N : ℕ) {η : ℝ} (hη : 0 ≤ η) :
    ∑ c ∈ Finset.Icc 1 N, ((c : ℝ) ^ (2 + η))⁻¹ ≤ 2 := by
  have e : Finset.Icc 1 N = Finset.Ioo 0 (N + 1) := by ext; simp; omega
  calc ∑ c ∈ Finset.Icc 1 N, ((c : ℝ) ^ (2 + η))⁻¹ ≤ ∑ c ∈ Finset.Icc 1 N, ((c : ℝ) ^ 2)⁻¹ := by
        apply Finset.sum_le_sum; intro c hc
        have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast (Finset.mem_Icc.1 hc).1
        apply inv_anti₀ (by positivity)
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le hc1 (by push_cast; linarith)
    _ ≤ 2 / ((0 : ℕ) + 1) := by rw [e]; exact sum_Ioo_inv_sq_le 0 (N + 1)
    _ = 2 := by norm_num

/-- **Lemma 4.8** (nonmonic polynomials defining a given `Sₙ`-field), with `H^{2+η}` in place of
`H² (log H)^{n-1}`. -/
theorem nonmonic_mult (n : ℕ) (hn : 2 ≤ n) {η : ℝ} (hη : 0 < η) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (K : IntermediateField ℚ ℂ), IsSnField n K → ∀ H : ℝ, 1 ≤ H →
    (({g : ℤ[X] | (false = true → g.Monic) ∧ g.natDegree = n ∧ (∀ i, |(g.coeff i : ℝ)| ≤ H) ∧
        ∃ α : ℂ, (g.map (Int.castRingHom ℂ)).IsRoot α ∧ IntermediateField.adjoin ℚ {α} = K}.ncard
        : ℕ) : ℝ) ≤
      C * H ^ (2 + η) * ((fdisc K).natAbs : ℝ) ^ (-(1 / (2 * (n : ℝ)))) := by
  classical
  obtain ⟨Ch, hCh0, hCh⟩ := height_count n hη
  obtain ⟨Cs, hCs0, hCs⟩ := silverman_disc n
  refine ⟨3 * Ch * ((n : ℝ) + 1) ^ (2 + η) * 2 * Cs ^ (1 / (2 * (n : ℝ))), by positivity,
    fun K hK H hH => ?_⟩
  haveI hfd := hK.finiteDimensional
  haveI : NumberField K := ⟨⟩
  have hd : Module.finrank ℚ K = n := hK.finrank_eq
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  set D : ℝ := ((fdisc K).natAbs : ℝ)
  have hD : D = |(NumberField.discr K : ℝ)| := by
    simp only [D]; unfold fdisc; rw [dif_pos hfd, Nat.cast_natAbs]; push_cast; rfl
  have hD1 : 1 ≤ D := by
    rw [hD]
    have h := NumberField.discr_ne_zero K
    have : (1 : ℤ) ≤ |NumberField.discr K| := Int.one_le_abs h
    exact_mod_cast this
  -- the lower bound `M` for heights of generators (Silverman)
  set e : ℝ := 1 / (2 * (n : ℝ) - 2)
  have he : 0 < e := by simp only [e]; apply div_pos one_pos; linarith
  have hDC : 0 < (D / Cs) ^ e := by have : 0 < D / Cs := by positivity
                                    positivity
  set M : ℝ := max 1 ((D / Cs) ^ e)
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM : ∀ γ : K, γ ∉ Set.range (algebraMap ℚ K) → M ≤ mulHeight₁ γ := by
    intro γ hγ
    apply max_le (one_le_mulHeight₁ γ)
    have hγQ : (γ : ℂ) ∉ (⊥ : IntermediateField ℚ ℂ) := by
      intro h
      rw [IntermediateField.mem_bot] at h
      obtain ⟨q, hq⟩ := h
      exact hγ ⟨q, Subtype.ext (by simpa using hq)⟩
    have hgen := adjoin_eq_top_of γ (hK.adjoin_eq γ.2 hγQ)
    have hs := hCs K hd γ hgen
    rw [← hD] at hs
    have h0 : 0 ≤ mulHeight₁ γ := by linarith [one_le_mulHeight₁ γ]
    have hcast : (((2 * n - 2 : ℕ) : ℝ)) * e = 1 := by
      have : (n : ℝ) - 1 ≠ 0 := by linarith
      rw [Nat.cast_sub (by omega)]; push_cast; simp only [e]; field_simp
    calc (D / Cs) ^ e ≤ (mulHeight₁ γ ^ (2 * n - 2)) ^ e := by
          apply Real.rpow_le_rpow (by positivity) _ he.le
          rw [div_le_iff₀ hCs0]; linarith
      _ = mulHeight₁ γ := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul h0, hcast, Real.rpow_one]
  have hMb : M ^ (1 / (n : ℝ) - 1) ≤ Cs ^ (1 / (2 * (n : ℝ))) * D ^ (-(1 / (2 * (n : ℝ)))) := by
    have hexp : 1 / (n : ℝ) - 1 ≤ 0 := by
      rw [sub_nonpos, div_le_one (by linarith)]; linarith
    calc M ^ (1 / (n : ℝ) - 1) ≤ ((D / Cs) ^ e) ^ (1 / (n : ℝ) - 1) :=
          Real.rpow_le_rpow_of_nonpos hDC (le_max_right _ _) hexp
      _ = (D / Cs) ^ (-(1 / (2 * (n : ℝ)))) := by
          rw [← Real.rpow_mul (by positivity)]
          congr 1
          simp only [e]
          have : (2 * (n : ℝ) - 2) ≠ 0 := by linarith
          have : (n : ℝ) ≠ 0 := by linarith
          have h3 : (-1 + (n : ℝ)) ≠ 0 := by linarith
          rw [div_sub_one this, show 2 * (n : ℝ) - 2 = 2 * (n - 1) by ring,
            show 1 - (n : ℝ) = -(n - 1) by ring]
          have h4 : (n : ℝ) - 1 ≠ 0 := by linarith
          field_simp
      _ = _ := by
          rw [Real.div_rpow (by linarith) hCs0.le, Real.rpow_neg hCs0.le, div_inv_eq_mul,
            mul_comm]
  -- each polynomial gives a generator `γ ∈ K`
  set S := {g : ℤ[X] | (false = true → g.Monic) ∧ g.natDegree = n ∧
    (∀ i, |(g.coeff i : ℝ)| ≤ H) ∧
    ∃ α : ℂ, (g.map (Int.castRingHom ℂ)).IsRoot α ∧ IntermediateField.adjoin ℚ {α} = K}
  have hex : ∀ g ∈ S, ∃ γ : K, aeval (γ : ℂ) g = 0 ∧
      IntermediateField.adjoin ℚ {(γ : ℂ)} = K := by
    rintro g ⟨-, -, -, α, hα, hadj⟩
    refine ⟨⟨α, hadj ▸ IntermediateField.mem_adjoin_simple_self ℚ α⟩, ?_, hadj⟩
    rw [IsRoot, eval_map] at hα
    rw [aeval_def]
    convert hα using 2
  choose! γf hγf using hex
  -- properties of the attached generator
  have hprop : ∀ g ∈ S, IsIntegral ℚ (γf g : ℂ) ∧ (minpoly ℚ (γf g : ℂ)).natDegree = n ∧
      γf g ∉ Set.range (algebraMap ℚ K) := by
    intro g hg
    have hi : IsIntegral ℚ (γf g : ℂ) := (Algebra.IsIntegral.isIntegral (γf g)).map K.val
    have hdeg : (minpoly ℚ (γf g : ℂ)).natDegree = n := by
      rw [← IntermediateField.adjoin.finrank hi, (hγf g hg).2, hd]
    refine ⟨hi, hdeg, ?_⟩
    rintro ⟨q, hq⟩
    have hb : ((γf g : K) : ℂ) ∈ (⊥ : IntermediateField ℚ ℂ) := by
      rw [← hq, IntermediateField.mem_bot]; exact ⟨q, rfl⟩
    have h1 := (hγf g hg).2
    rw [IntermediateField.adjoin_simple_eq_bot_iff.2 hb] at h1
    have : Module.finrank ℚ K = 1 := by rw [← h1]; exact IntermediateField.finrank_bot
    omega
  -- content and height
  have hcont : ∀ g ∈ S, 1 ≤ g.content.natAbs ∧ (g.content.natAbs : ℝ) ≤ H ∧
      mulHeight₁ (γf g) ≤ ((n : ℝ) + 1) * H / g.content.natAbs := by
    intro g hg
    obtain ⟨hi, hdeg, -⟩ := hprop g hg
    have hγ := hγf g hg
    obtain ⟨-, hgn, hgH, -⟩ := hg
    have hg0 : g ≠ 0 := by rintro rfl; simp at hgn; omega
    have hc0 : g.content ≠ 0 := content_eq_zero_iff.not.2 hg0
    have hc1 : 1 ≤ g.content.natAbs := Nat.one_le_iff_ne_zero.2 (Int.natAbs_ne_zero.2 hc0)
    have hlc : g.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hg0
    have hcH : (g.content.natAbs : ℝ) ≤ H := by
      have h1 : g.content.natAbs ≤ g.leadingCoeff.natAbs :=
        Int.natAbs_le_of_dvd_ne_zero (content_dvd_coeff _) hlc
      calc (g.content.natAbs : ℝ) ≤ g.leadingCoeff.natAbs := by exact_mod_cast h1
        _ = |(g.leadingCoeff : ℝ)| := by rw [Nat.cast_natAbs]; push_cast; rfl
        _ ≤ H := hgH _
    refine ⟨hc1, hcH, ?_⟩
    obtain ⟨hirr, hr⟩ := irreducible_primPart hi hγ.1 (by rw [hgn, hdeg]) hg0
    have hrK : aeval (γf g) g.primPart = 0 := by
      apply (algebraMap K ℂ).injective
      rw [← aeval_algebraMap_apply, map_zero]
      exact hr
    have hmh := mahler_eq_mulHeight (γf g) g.primPart hirr hrK (by rw [natDegree_primPart, hgn, hd])
    have hcpos : (0 : ℝ) < g.content.natAbs := by exact_mod_cast hc1
    have hcoef : ∀ i, |(g.primPart.coeff i : ℝ)| ≤ H / g.content.natAbs := by
      intro i
      rw [le_div_iff₀ hcpos]
      have e : g.coeff i = g.content * g.primPart.coeff i := by
        conv_lhs => rw [eq_C_content_mul_primPart g]
        rw [coeff_C_mul]
      have := hgH i
      rw [e] at this
      push_cast at this
      rw [abs_mul] at this
      have h2 : |(g.content : ℝ)| = g.content.natAbs := by rw [Nat.cast_natAbs]; push_cast; rfl
      rw [h2] at this
      linarith
    rw [hmh]
    calc _ ≤ _ := mahlerMeasure_le_sum_norm_coeff _
      _ ≤ (g.primPart.natDegree + 1) * (H / g.content.natAbs) := sum_norm_coeff_le hcoef
      _ = _ := by rw [natDegree_primPart, hgn]; ring
  -- fibres by content and sign of the leading coefficient
  set N := ⌊H⌋₊
  let F : ℕ → ℤ → Set ℤ[X] := fun c s =>
    {g | g ∈ S ∧ g.content.natAbs = c ∧ g.leadingCoeff.sign = s}
  let Gs : ℕ → Set K := fun c =>
    {γ | γ ∉ Set.range (algebraMap ℚ K) ∧ mulHeight₁ γ ≤ ((n : ℝ) + 1) * H / c}
  have hSfin : S.Finite := (rbox_finite (n + 1) H).subset fun g ⟨_, hg, hc, _⟩ =>
    ⟨fun i hi => coeff_eq_zero_of_natDegree_lt (by omega), hc⟩
  have hcover : S ⊆ ⋃ c ∈ Finset.Icc 1 N, ⋃ s ∈ Finset.Icc (-1 : ℤ) 1, F c s := by
    intro g hg
    obtain ⟨hc1, hcH, -⟩ := hcont g hg
    simp only [Set.mem_iUnion, exists_prop, Finset.mem_Icc]
    refine ⟨g.content.natAbs, ⟨hc1, Nat.le_floor hcH⟩, g.leadingCoeff.sign, ?_, hg, rfl, rfl⟩
    rcases Int.sign_trichotomy g.leadingCoeff with h | h | h <;> rw [h] <;> norm_num
  have hfib : ∀ c ∈ Finset.Icc 1 N, ∀ s : ℤ,
      (((F c s).ncard : ℕ) : ℝ) ≤ Ch * (((n : ℝ) + 1) * H / c) ^ (2 + η) * M ^ (1 / (n : ℝ) - 1) := by
    intro c hc s
    have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast (Finset.mem_Icc.1 hc).1
    have hcH : (c : ℝ) ≤ H := (Nat.cast_le.2 (Finset.mem_Icc.1 hc).2).trans (Nat.floor_le (by linarith))
    have hX : 1 ≤ ((n : ℝ) + 1) * H / c := by
      rw [le_div_iff₀ (by linarith)]; nlinarith
    have hGfin : (Gs c).Finite :=
      (NumberField.finite_setOfPred_mulHeight₁_le K _).subset fun γ hγ => hγ.2
    have hinj : Set.InjOn γf (F c s) := by
      intro g₁ hg₁ g₂ hg₂ he
      obtain ⟨hi, hdeg, -⟩ := hprop g₁ hg₁.1
      have hr₁ := (hγf g₁ hg₁.1).1
      have hr₂ := (hγf g₂ hg₂.1).1
      rw [← he] at hr₂
      have hn₁ := hg₁.1.2.1
      have hn₂ := hg₂.1.2.1
      apply eq_of_root_content_sign hi hr₁ hr₂ (by rw [hn₁, hdeg]) (by rw [hn₂, hdeg])
      · rintro rfl; simp at hn₁; omega
      · rintro rfl; simp at hn₂; omega
      · have := content_nonneg g₁; have := content_nonneg g₂
        have := hg₁.2.1; have := hg₂.2.1; omega
      · rw [hg₁.2.2, hg₂.2.2]
    have hmaps : ∀ g ∈ F c s, γf g ∈ Gs c := by
      intro g hg
      refine ⟨(hprop g hg.1).2.2, ?_⟩
      have := (hcont g hg.1).2.2
      rwa [hg.2.1] at this
    calc (((F c s).ncard : ℕ) : ℝ) ≤ (((Gs c).ncard : ℕ) : ℝ) := by
          exact_mod_cast Set.ncard_le_ncard_of_injOn γf hmaps hinj hGfin
      _ ≤ _ := hCh K hd M hM1 hM _ hX
  set M' := M ^ (1 / (n : ℝ) - 1)
  have hM' : 0 ≤ M' := by positivity
  have hsumc : ∑ c ∈ Finset.Icc 1 N, (((n : ℝ) + 1) * H / c) ^ (2 + η) ≤
      (((n : ℝ) + 1) * H) ^ (2 + η) * 2 := by
    calc ∑ c ∈ Finset.Icc 1 N, (((n : ℝ) + 1) * H / c) ^ (2 + η)
        = (((n : ℝ) + 1) * H) ^ (2 + η) * ∑ c ∈ Finset.Icc 1 N, ((c : ℝ) ^ (2 + η))⁻¹ := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro c _
          rw [Real.div_rpow (by positivity) (by positivity), div_eq_mul_inv]
      _ ≤ _ := by gcongr; exact sum_Icc_inv_rpow_le N hη.le
  have hsfin : ∀ c, ∀ s, (F c s).Finite := fun c s => hSfin.subset fun g hg => hg.1
  calc ((S.ncard : ℕ) : ℝ)
      ≤ (((⋃ c ∈ Finset.Icc 1 N, ⋃ s ∈ Finset.Icc (-1 : ℤ) 1, F c s).ncard : ℕ) : ℝ) := by
        exact_mod_cast Set.ncard_le_ncard hcover
          (Set.Finite.biUnion (Finset.finite_toSet _) fun c _ =>
            Set.Finite.biUnion (Finset.finite_toSet _) fun s _ => hsfin c s)
    _ ≤ ∑ c ∈ Finset.Icc 1 N, (((⋃ s ∈ Finset.Icc (-1 : ℤ) 1, F c s).ncard : ℕ) : ℝ) := by
        exact_mod_cast ncard_biUnion_le' _ _
    _ ≤ ∑ c ∈ Finset.Icc 1 N, ∑ s ∈ Finset.Icc (-1 : ℤ) 1, (((F c s).ncard : ℕ) : ℝ) := by
        apply Finset.sum_le_sum; intro c _
        exact_mod_cast ncard_biUnion_le' _ _
    _ ≤ ∑ c ∈ Finset.Icc 1 N, ∑ _s ∈ Finset.Icc (-1 : ℤ) 1,
          Ch * (((n : ℝ) + 1) * H / c) ^ (2 + η) * M' := by
        apply Finset.sum_le_sum; intro c hc
        apply Finset.sum_le_sum; intro s _
        exact hfib c hc s
    _ = 3 * Ch * M' * ∑ c ∈ Finset.Icc 1 N, (((n : ℝ) + 1) * H / c) ^ (2 + η) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro c _
        rw [Finset.sum_const]
        simp only [Int.card_Icc, nsmul_eq_mul]
        norm_num; ring
    _ ≤ 3 * Ch * M' * ((((n : ℝ) + 1) * H) ^ (2 + η) * 2) := by gcongr
    _ ≤ 3 * Ch * (Cs ^ (1 / (2 * (n : ℝ))) * D ^ (-(1 / (2 * (n : ℝ))))) *
          ((((n : ℝ) + 1) * H) ^ (2 + η) * 2) := by gcongr
    _ = _ := by
        rw [Real.mul_rpow (by positivity) (by linarith)]
        ring

end BTwisted
