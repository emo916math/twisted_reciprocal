import BTwisted.G2Gen
import BTwisted.LiteratureG2
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Counting elements of bounded height in a number field (towards Lemma 4.8)

`#{α ∈ K \ ℚ : H_K(α) ≤ X} ≪_{d,η} X^{2+η} M^{1/d - 1}` uniformly in `K` of degree `d`, where `M`
is a lower bound for the heights of generators. Each `α` lies in `m⁻¹J` with `J = (m, mα)` of norm
`m^{d-1}` (so `A = m`), in a dyadic box `B` with `m ∏ B_w^{m_w} ≤ 2^d H_K(α)`; sum Lemma 4.7 over
`(m, J, B)`, using the divisor bound for the number of `J ⊇ (m)`.
-/

open NumberField Height

namespace BTwisted

variable {K : Type*} [Field K] [NumberField K]

/-- The frame `(m, J)` of `α`: `J = (m, mα)`, `N(J) = m^{d-1}`, and
`H_K(α) = m ∏ max(|α|_w, 1)^{m_w}`. -/
lemma exists_frame (α : K) : ∃ (m : ℕ) (J : Ideal (𝓞 K)), m ≠ 0 ∧ ((m : ℕ) : 𝓞 K) ∈ J ∧
    J ≠ ⊥ ∧ Ideal.absNorm J = m ^ (Module.finrank ℚ K - 1) ∧ α ∈ lat m J ∧
    (m : ℝ) * ∏ w : InfinitePlace K, max (w α) 1 ^ w.mult ≤ mulHeight₁ α := by
  classical
  obtain ⟨m, hm, a, ha, hN⟩ := exists_nat_ne_zero_exists_integer_mul_eq_and_absNorm_span_eq_pow α
  set d := Module.finrank ℚ K
  have hd : 0 < d := Module.finrank_pos
  set J : Ideal (𝓞 K) := Ideal.span {(m : 𝓞 K), a}
  have hJ0 : J ≠ ⊥ := by
    intro h; rw [h, Ideal.absNorm_bot] at hN
    exact (pow_ne_zero _ hm) hN.symm
  refine ⟨m, J, hm, Ideal.subset_span (by simp), hJ0, hN,
    ⟨a, Ideal.subset_span (by simp), ha⟩, ?_⟩
  have hmK : (m : K) ≠ 0 := by exact_mod_cast hm
  let u : Fin 2 → 𝓞 K := ![a, m]
  have hu : u ≠ 0 := fun h => hm (by
    have := congrFun h 1; simpa [u] using this)
  have hv : (m : K) • ![α, 1] = fun i => ((u i : 𝓞 K) : K) := by
    ext i; fin_cases i <;> simp [u, ha]
  have hv0 : (fun i => ((u i : 𝓞 K) : K)) ≠ 0 := by
    intro h; apply hm; have := congrFun h 1; simpa [u] using this
  rw [mulHeight₁_eq_mulHeight, ← mulHeight_smul_eq_mulHeight _ hmK, hv,
    NumberField.mulHeight_eq hv0]
  have hfin := absNorm_mul_finprod_finitePlace_eq_one hu
  have hspan : Ideal.span (Set.range u) = J := by
    simp only [J, u]; congr 1
    ext x; simp [Set.mem_insert_iff, or_comm]
  rw [hspan, hN] at hfin
  have hF : ∏ᶠ v : FinitePlace K, ⨆ i, v ((u i : 𝓞 K) : K) = 1 / (m : ℝ) ^ (d - 1) := by
    rw [eq_div_iff (by positivity), mul_comm]; exact_mod_cast hfin
  have hinf : ∏ w : InfinitePlace K, (⨆ i, w ((u i : 𝓞 K) : K)) ^ w.mult =
      (m : ℝ) ^ d * ∏ w : InfinitePlace K, max (w α) 1 ^ w.mult := by
    have h1 : ∀ w : InfinitePlace K, (⨆ i, w ((u i : 𝓞 K) : K)) = (m : ℝ) * max (w α) 1 := by
      intro w
      rw [iSup_fin_two']
      simp only [u, Matrix.cons_val_zero, Matrix.cons_val_one, ← ha, map_mul]
      rw [show w (m : K) = (m : ℝ) by simp, mul_max_of_nonneg _ _ (by positivity), mul_one]
      simp
    simp_rw [h1, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
      InfinitePlace.sum_mult_eq]
    rfl
  rw [hinf, hF]
  have hP : 0 ≤ ∏ w : InfinitePlace K, max (w α) 1 ^ w.mult :=
    Finset.prod_nonneg fun w _ => by positivity
  apply le_of_eq
  have hmd : (m : ℝ) ^ d = (m : ℝ) * (m : ℝ) ^ (d - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hd]
  rw [hmd]
  field_simp

/-- Dyadic rounding. -/
lemma dyadic_round {t : ℝ} (ht : 1 ≤ t) :
    t ≤ (2 : ℝ) ^ ⌈Real.logb 2 t⌉₊ ∧ (2 : ℝ) ^ ⌈Real.logb 2 t⌉₊ ≤ 2 * t := by
  have hl : 0 ≤ Real.logb 2 t := Real.logb_nonneg (by norm_num) ht
  have ht0 : 0 < t := by linarith
  have e : (2 : ℝ) ^ Real.logb 2 t = t := Real.rpow_logb (by norm_num) (by norm_num) ht0
  constructor
  · calc t = (2 : ℝ) ^ Real.logb 2 t := e.symm
      _ ≤ (2 : ℝ) ^ (⌈Real.logb 2 t⌉₊ : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (Nat.le_ceil _)
      _ = _ := Real.rpow_natCast _ _
  · calc (2 : ℝ) ^ ⌈Real.logb 2 t⌉₊ = (2 : ℝ) ^ (⌈Real.logb 2 t⌉₊ : ℝ) := (Real.rpow_natCast _ _).symm
      _ ≤ (2 : ℝ) ^ (Real.logb 2 t + 1) := Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (Nat.ceil_lt_add_one hl).le
      _ = 2 * t := by rw [Real.rpow_add (by norm_num), e, Real.rpow_one]; ring

lemma card_places_le : Fintype.card (InfinitePlace K) ≤ Module.finrank ℚ K := by
  rw [← InfinitePlace.sum_mult_eq, ← Finset.card_univ, Finset.card_eq_sum_ones]
  exact Finset.sum_le_sum fun w _ => InfinitePlace.mult_pos

/-- **Counting elements of bounded height**, uniformly in fields of degree `d`. -/
theorem height_count (d : ℕ) {η : ℝ} (hη : 0 < η) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d → ∀ M : ℝ, 1 ≤ M →
      (∀ γ : K, γ ∉ Set.range (algebraMap ℚ K) → M ≤ mulHeight₁ γ) → ∀ X : ℝ, 1 ≤ X →
      (({α : K | α ∉ Set.range (algebraMap ℚ K) ∧ mulHeight₁ α ≤ X}.ncard : ℕ) : ℝ) ≤
        C * X ^ (2 + η) * M ^ (1 / (d : ℝ) - 1) := by
  classical
  obtain ⟨Cd, hCd0, hCd⟩ := ideal_divisor_bound d hη
  refine ⟨6 * 7 ^ d * Cd * 2 ^ d * ((2 : ℝ) ^ d) ^ (2 + η), by positivity,
    fun K _ _ hd M hM1 hM X hX => ?_⟩
  have hd0 : 0 < d := hd ▸ Module.finrank_pos
  set Y : ℝ := 2 ^ d * X
  have hY : 1 ≤ Y := by
    have : (1 : ℝ) ≤ 2 ^ d := one_le_pow₀ (by norm_num)
    nlinarith
  have hM0 : 0 < M := by linarith
  set M' : ℝ := M ^ (1 / (d : ℝ) - 1)
  have hM' : 0 ≤ M' := by positivity
  set G := {α : K | α ∉ Set.range (algebraMap ℚ K) ∧ mulHeight₁ α ≤ X}
  -- the data attached to each `α`
  choose mf Jf hm0 hmJ hJ0 hN hlat hht using fun α : K => exists_frame α
  let kf : K → InfinitePlace K → ℕ := fun α w => ⌈Real.logb 2 (max (w α) 1)⌉₊
  let B : (InfinitePlace K → ℕ) → InfinitePlace K → ℝ := fun k w => (2 : ℝ) ^ k w
  let V : (InfinitePlace K → ℕ) → ℝ := fun k => ∏ w : InfinitePlace K, B k w ^ w.mult
  have hB1 : ∀ k w, 1 ≤ B k w := fun k w => one_le_pow₀ (by norm_num)
  have hV1 : ∀ k, 1 ≤ V k := fun k =>
    Finset.one_le_prod₀ fun w _ => one_le_pow₀ (hB1 k w)
  have hBV : ∀ k w, B k w ≤ V k := by
    intro k w
    calc B k w ≤ B k w ^ w.mult := le_self_pow₀ (hB1 k w) InfinitePlace.mult_ne_zero
      _ ≤ V k := by
          have := Finset.prod_le_prod_of_subset_of_one_le₀ (s := {w})
            (f := fun w => B k w ^ w.mult) (Finset.subset_univ _)
            (fun _ _ => by positivity) (fun _ _ _ => one_le_pow₀ (hB1 k _))
          simpa using this
  -- basic properties of the attached data
  have hbox : ∀ α : K, ∀ w, w α ≤ B (kf α) w := fun α w =>
    (le_max_left _ _).trans (dyadic_round (le_max_right (w α) 1)).1
  have hmV : ∀ α ∈ G, (mf α : ℝ) * V (kf α) ≤ Y := by
    intro α hα
    have h1 : V (kf α) ≤ 2 ^ d * ∏ w : InfinitePlace K, max (w α) 1 ^ w.mult := by
      calc V (kf α) ≤ ∏ w : InfinitePlace K, (2 * max (w α) 1) ^ w.mult := by
            apply Finset.prod_le_prod₀ (fun w _ => by positivity)
            intro w _
            exact pow_le_pow_left₀ (by positivity) (dyadic_round (le_max_right (w α) 1)).2 _
        _ = 2 ^ d * ∏ w : InfinitePlace K, max (w α) 1 ^ w.mult := by
            simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
              InfinitePlace.sum_mult_eq, hd]
    calc (mf α : ℝ) * V (kf α) ≤ (mf α : ℝ) * (2 ^ d * ∏ w : InfinitePlace K, max (w α) 1 ^ w.mult) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 2 ^ d * ((mf α : ℝ) * ∏ w : InfinitePlace K, max (w α) 1 ^ w.mult) := by ring
      _ ≤ 2 ^ d * X := mul_le_mul_of_nonneg_left ((hht α).trans hα.2) (by positivity)
  -- index sets
  set K0 : ℕ := ⌈Real.logb 2 Y⌉₊
  let Ks := Fintype.piFinset (fun _ : InfinitePlace K => Finset.range (K0 + 1))
  let Ms : (InfinitePlace K → ℕ) → Finset ℕ := fun k =>
    (Finset.Icc 1 ⌊Y / V k⌋₊)
  let Js : ℕ → Finset (Ideal (𝓞 K)) := fun m =>
    if h : ((m : ℕ) : 𝓞 K) = 0 then ∅
    else (Ring.HasFiniteQuotients.finite_setOfPred_mem _ h).toFinset
  let Fib : (InfinitePlace K → ℕ) → ℕ → Ideal (𝓞 K) → Set K := fun k m J =>
    {α | α ∈ G ∧ mf α = m ∧ Jf α = J ∧ kf α = k}
  have hcover : G = ⋃ k ∈ Ks, ⋃ m ∈ Ms k, ⋃ J ∈ Js m, Fib k m J := by
    ext α
    simp only [Set.mem_iUnion, exists_prop]
    constructor
    · intro hα
      refine ⟨kf α, ?_, mf α, ?_, Jf α, ?_, hα, rfl, rfl, rfl⟩
      · rw [Fintype.mem_piFinset]
        intro w
        rw [Finset.mem_range, Nat.lt_succ_iff]
        have h2 : (2 : ℝ) ^ kf α w ≤ Y := (hBV (kf α) w).trans
          (le_trans (le_mul_of_one_le_left (by positivity)
            (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (hm0 α))) (hmV α hα))
        have h3 : (kf α w : ℝ) ≤ Real.logb 2 Y := by
          rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith), Real.rpow_natCast]; exact h2
        exact_mod_cast (h3.trans (Nat.le_ceil _) : (kf α w : ℝ) ≤ K0)
      · rw [Finset.mem_Icc]
        refine ⟨Nat.one_le_iff_ne_zero.2 (hm0 α), Nat.le_floor ?_⟩
        rw [le_div_iff₀ (by linarith [hV1 (kf α)])]; exact hmV α hα
      · have hne : ((mf α : ℕ) : 𝓞 K) ≠ 0 := by exact_mod_cast hm0 α
        simp only [Js, dif_neg hne, Set.Finite.mem_toFinset]
        exact hmJ α
    · rintro ⟨k, -, m, -, J, -, hα, -⟩; exact hα
  -- the fibre bound
  have hfib : ∀ k ∈ Ks, ∀ m ∈ Ms k, ∀ J ∈ Js m,
      (((Fib k m J).ncard : ℕ) : ℝ) ≤ 6 * 7 ^ d * ((m : ℝ) * V k) * M' := by
    intro k _ m hm J _
    rcases (Fib k m J).eq_empty_or_nonempty with he | ⟨α, hα, rfl, rfl, rfl⟩
    · rw [he, Set.ncard_empty, Nat.cast_zero]; positivity
    have hsub : Fib (kf α) (mf α) (Jf α) ⊆ {x | x ∈ lat (mf α) (Jf α) ∧
        (∀ w : InfinitePlace K, w x ≤ B (kf α) w) ∧ x ∉ Set.range (algebraMap ℚ K)} := by
      rintro β ⟨hβ, hβm, hβJ, hβk⟩
      refine ⟨hβm ▸ hβJ ▸ hlat β, fun w => hβk ▸ hbox β w, hβ.1⟩
    have hfin : {x | x ∈ lat (mf α) (Jf α) ∧
        (∀ w : InfinitePlace K, w x ≤ B (kf α) w) ∧ x ∉ Set.range (algebraMap ℚ K)}.Finite := by
      apply (NumberField.finite_setOfPred_mulHeight₁_le K
        ((mf α : ℝ) ^ d / Ideal.absNorm (Jf α) * V (kf α))).subset
      rintro x ⟨hx, hxB, -⟩
      have h2 := mulHeight_div_le_lat (hm0 α) (hJ0 α) (one_mem_lat (hmJ α)) hx one_ne_zero
      rw [div_one, hd] at h2
      refine h2.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      apply Finset.prod_le_prod₀ (fun w _ => by positivity)
      intro w _
      rw [map_one]
      exact pow_le_pow_left₀ (by positivity) (max_le (hxB w) (hB1 _ w)) _
    have hgen := gen_count_lat (hm0 α) (hJ0 α) (hmJ α) hM1 hM (B (kf α)) (hB1 (kf α))
    rw [hd, hN α, hd] at hgen
    have hA : ((mf α : ℝ) ^ d / ((mf α ^ (d - 1) : ℕ) : ℝ)) = mf α := by
      have : (mf α : ℝ) ≠ 0 := by exact_mod_cast hm0 α
      rw [Nat.cast_pow, div_eq_iff (by positivity), ← pow_succ', Nat.sub_add_cancel hd0]
    rw [hA] at hgen
    calc (((Fib (kf α) (mf α) (Jf α)).ncard : ℕ) : ℝ) ≤ _ := by
          exact_mod_cast Set.ncard_le_ncard hsub hfin
      _ ≤ _ := hgen
      _ = _ := by simp only [V, M']
  -- summing
  have hJs : ∀ m ∈ Finset.range 1 ∪ Finset.Icc 1 ⌊Y⌋₊, ((Js m).card : ℝ) ≤ Cd * (m : ℝ) ^ η := by
    intro m _
    by_cases hne : ((m : ℕ) : 𝓞 K) = 0
    · simp only [Js, dif_pos hne, Finset.card_empty, Nat.cast_zero]; positivity
    · simp only [Js, dif_neg hne]
      have hm : m ≠ 0 := by rintro rfl; exact hne (by simp)
      rw [← Set.ncard_eq_toFinset_card _ (Ring.HasFiniteQuotients.finite_setOfPred_mem _ hne)]
      have := hCd K hd m hm
      simpa using this
  have hsumk : ∀ k ∈ Ks, ∑ m ∈ Ms k, ∑ J ∈ Js m, (((Fib k m J).ncard : ℕ) : ℝ) ≤
      6 * 7 ^ d * Cd * M' * Y ^ (2 + η) * (V k)⁻¹ := by
    intro k hk
    have hVk := hV1 k
    set Z := Y / V k
    calc ∑ m ∈ Ms k, ∑ J ∈ Js m, (((Fib k m J).ncard : ℕ) : ℝ)
        ≤ ∑ m ∈ Ms k, ∑ J ∈ Js m, 6 * 7 ^ d * ((m : ℝ) * V k) * M' :=
          Finset.sum_le_sum fun m hm => Finset.sum_le_sum fun J hJ => hfib k hk m hm J hJ
      _ = ∑ m ∈ Ms k, ((Js m).card : ℝ) * (6 * 7 ^ d * ((m : ℝ) * V k) * M') := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ m ∈ Ms k, (Cd * Z ^ η) * (6 * 7 ^ d * (Z * V k) * M') := by
          apply Finset.sum_le_sum
          intro m hm
          have hmZ : (m : ℝ) ≤ Z := by
            have := (Finset.mem_Icc.1 hm).2
            exact (Nat.cast_le.2 this).trans (Nat.floor_le (by positivity))
          have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (Finset.mem_Icc.1 hm).1
          have hcard : ((Js m).card : ℝ) ≤ Cd * (m : ℝ) ^ η := by
            by_cases hne : ((m : ℕ) : 𝓞 K) = 0
            · simp only [Js, dif_pos hne, Finset.card_empty, Nat.cast_zero]; positivity
            · simp only [Js, dif_neg hne]
              have hm' : m ≠ 0 := by rintro rfl; exact hne (by simp)
              rw [← Set.ncard_eq_toFinset_card _ (Ring.HasFiniteQuotients.finite_setOfPred_mem _ hne)]
              simpa using hCd K hd m hm'
          apply mul_le_mul (hcard.trans (by gcongr)) (by gcongr) (by positivity) (by positivity)
      _ = (Ms k).card * ((Cd * Z ^ η) * (6 * 7 ^ d * (Z * V k) * M')) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ Z * ((Cd * Z ^ η) * (6 * 7 ^ d * (Z * V k) * M')) := by
          gcongr
          simp only [Ms, Nat.card_Icc, Nat.add_sub_cancel]
          exact Nat.floor_le (by positivity)
      _ = 6 * 7 ^ d * Cd * M' * (Z ^ (2 + η) * V k) := by
          rw [Real.rpow_add (by positivity), Real.rpow_two]; ring
      _ ≤ 6 * 7 ^ d * Cd * M' * Y ^ (2 + η) * (V k)⁻¹ := by
          have hV0 : 0 < V k := by linarith
          have e : Z ^ (2 + η) * V k = Y ^ (2 + η) / (V k) ^ (1 + η) := by
            simp only [Z]
            rw [Real.div_rpow (by positivity) hV0.le,
              show (2 : ℝ) + η = 1 + (1 + η) by ring, Real.rpow_add hV0, Real.rpow_one]
            field_simp
          have h1 : V k ≤ (V k) ^ (1 + η) := by
            calc V k = (V k) ^ (1 : ℝ) := (Real.rpow_one _).symm
              _ ≤ (V k) ^ (1 + η) := Real.rpow_le_rpow_of_exponent_le hVk (by linarith)
          rw [e, mul_assoc (6 * 7 ^ d * Cd * M'), ← div_eq_mul_inv]
          gcongr
  have hsumV : ∑ k ∈ Ks, (V k)⁻¹ ≤ 2 ^ d := by
    have e : ∀ k, (V k)⁻¹ = ∏ w : InfinitePlace K, (((2 : ℝ) ^ k w) ^ w.mult)⁻¹ := by
      intro k; simp only [V, B, Finset.prod_inv_distrib]
    simp_rw [e]
    rw [← Finset.prod_univ_sum (t := fun _ : InfinitePlace K => Finset.range (K0 + 1))
      (f := fun w j => (((2 : ℝ) ^ j) ^ w.mult)⁻¹)]
    calc ∏ w : InfinitePlace K, ∑ j ∈ Finset.range (K0 + 1), (((2 : ℝ) ^ j) ^ w.mult)⁻¹
        ≤ ∏ _w : InfinitePlace K, (2 : ℝ) := by
          apply Finset.prod_le_prod₀ (fun w _ => Finset.sum_nonneg fun j _ => by positivity)
          intro w _
          calc ∑ j ∈ Finset.range (K0 + 1), (((2 : ℝ) ^ j) ^ w.mult)⁻¹
              ≤ ∑ j ∈ Finset.range (K0 + 1), (1 / 2 : ℝ) ^ j := by
                apply Finset.sum_le_sum
                intro j _
                rw [one_div, inv_pow]
                apply inv_anti₀ (by positivity)
                exact le_self_pow₀ (one_le_pow₀ (by norm_num)) InfinitePlace.mult_ne_zero
            _ ≤ 2 := sum_geometric_two_le _
      _ = 2 ^ Fintype.card (InfinitePlace K) := by rw [Finset.prod_const, Finset.card_univ]
      _ ≤ 2 ^ d := pow_le_pow_right₀ (by norm_num) (hd ▸ card_places_le)
  calc ((G.ncard : ℕ) : ℝ) = (((⋃ k ∈ Ks, ⋃ m ∈ Ms k, ⋃ J ∈ Js m, Fib k m J).ncard : ℕ) : ℝ) := by
        rw [← hcover]
    _ ≤ ∑ k ∈ Ks, (((⋃ m ∈ Ms k, ⋃ J ∈ Js m, Fib k m J).ncard : ℕ) : ℝ) := by
        exact_mod_cast ncard_biUnion_le' Ks _
    _ ≤ ∑ k ∈ Ks, ∑ m ∈ Ms k, (((⋃ J ∈ Js m, Fib k m J).ncard : ℕ) : ℝ) := by
        apply Finset.sum_le_sum; intro k _
        exact_mod_cast ncard_biUnion_le' (Ms k) _
    _ ≤ ∑ k ∈ Ks, ∑ m ∈ Ms k, ∑ J ∈ Js m, (((Fib k m J).ncard : ℕ) : ℝ) := by
        apply Finset.sum_le_sum; intro k _
        apply Finset.sum_le_sum; intro m _
        exact_mod_cast ncard_biUnion_le' (Js m) _
    _ ≤ ∑ k ∈ Ks, 6 * 7 ^ d * Cd * M' * Y ^ (2 + η) * (V k)⁻¹ := Finset.sum_le_sum hsumk
    _ = 6 * 7 ^ d * Cd * M' * Y ^ (2 + η) * ∑ k ∈ Ks, (V k)⁻¹ := by rw [Finset.mul_sum]
    _ ≤ 6 * 7 ^ d * Cd * M' * Y ^ (2 + η) * 2 ^ d := by gcongr
    _ = _ := by
        simp only [Y]
        rw [Real.mul_rpow (by positivity) (by positivity)]
        ring

end BTwisted
