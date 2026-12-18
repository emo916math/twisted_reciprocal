import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Ideals containing a given integer (for Lemma 4.8)

The number of ideals of `𝓞 K` containing a positive integer `m` is `O_{d,ε}(m^ε)`, uniformly in
number fields `K` of degree `d`.
-/

open UniqueFactorizationMonoid NumberField

namespace BTwisted

/-- The submultisets of `s` number at most `∏_{a ∈ s} (count a s + 1)`. -/
lemma ncard_le_multiset_le {α : Type*} [DecidableEq α] (s : Multiset α) :
    {t : Multiset α | t ≤ s}.ncard ≤ ∏ a ∈ s.toFinset, (s.count a + 1) := by
  classical
  let f : Multiset α → (∀ a : s.toFinset, Fin (s.count (a : α) + 1)) := fun t a =>
    ⟨min (t.count (a : α)) (s.count (a : α)), Nat.lt_succ_of_le (min_le_right _ _)⟩
  have hinj : Set.InjOn f {t : Multiset α | t ≤ s} := by
    intro t ht t' ht' h
    ext a
    by_cases ha : a ∈ s.toFinset
    · have := congrFun h ⟨a, ha⟩
      simp only [f, Fin.mk.injEq] at this
      have h1 := Multiset.le_iff_count.1 ht a
      have h2 := Multiset.le_iff_count.1 ht' a
      rwa [min_eq_left h1, min_eq_left h2] at this
    · rw [Multiset.mem_toFinset, ← Multiset.count_eq_zero] at ha
      have h1 := Multiset.le_iff_count.1 ht a
      have h2 := Multiset.le_iff_count.1 ht' a
      omega
  calc {t : Multiset α | t ≤ s}.ncard ≤ (Set.univ : Set (∀ a : s.toFinset, Fin (s.count (a : α) + 1))).ncard :=
        Set.ncard_le_ncard_of_injOn f (fun _ _ => Set.mem_univ _) hinj Set.finite_univ
    _ = ∏ a ∈ s.toFinset, (s.count a + 1) := by
        rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_pi]
        simp only [Fintype.card_fin]
        exact Finset.prod_coe_sort s.toFinset (fun a => s.count a + 1)

variable {K : Type*} [Field K] [NumberField K]

/-- The ideals containing `y ≠ 0` number at most `∏ (count + 1)` over its prime factors. -/
lemma ncard_ideal_ge_le (y : Ideal (𝓞 K)) (hy : y ≠ ⊥) :
    {I : Ideal (𝓞 K) | y ≤ I}.ncard ≤
      ∏ P ∈ (normalizedFactors y).toFinset, ((normalizedFactors y).count P + 1) := by
  classical
  refine le_trans ?_ (ncard_le_multiset_le (normalizedFactors y))
  refine Set.ncard_le_ncard_of_injOn normalizedFactors ?_ ?_ ?_
  · intro I hI
    have hI0 : I ≠ ⊥ := by
      rintro rfl; exact hy (le_bot_iff.1 hI)
    exact (dvd_iff_normalizedFactors_le_normalizedFactors hI0 hy).1 (Ideal.dvd_iff_le.2 hI)
  · intro I hI J hJ h
    have hI0 : I ≠ ⊥ := by rintro rfl; exact hy (le_bot_iff.1 hI)
    have hJ0 : J ≠ ⊥ := by rintro rfl; exact hy (le_bot_iff.1 hJ)
    have := (associated_iff_normalizedFactors_eq_normalizedFactors hI0 hJ0).2 h
    exact associated_iff_eq.1 this
  · apply Set.Finite.subset (Multiset.powerset (normalizedFactors y)).toFinset.finite_toSet
    intro t ht
    simpa using ht

lemma two_le_absNorm_of_mem {y P : Ideal (𝓞 K)} (hP : P ∈ normalizedFactors y) :
    2 ≤ Ideal.absNorm P := by
  have h0 : P ≠ ⊥ := ne_zero_of_mem_normalizedFactors hP
  have h1 : P ≠ ⊤ := by simpa [Ideal.one_eq_top] using (prime_of_normalized_factor P hP).ne_one
  have a0 : Ideal.absNorm P ≠ 0 := by rwa [Ne, Ideal.absNorm_eq_zero_iff]
  have a1 : Ideal.absNorm P ≠ 1 := by rwa [Ne, Ideal.absNorm_eq_one_iff]
  omega

/-- The norm of `y` is the product of the norms of its prime factors. -/
lemma absNorm_eq_prod_factors {y : Ideal (𝓞 K)} (hy : y ≠ ⊥) :
    Ideal.absNorm y = ∏ P ∈ (normalizedFactors y).toFinset,
      Ideal.absNorm P ^ (normalizedFactors y).count P := by
  classical
  have h := prod_normalizedFactors hy
  rw [associated_iff_eq] at h
  conv_lhs => rw [← h, Finset.prod_multiset_count]
  rw [map_prod]
  simp only [map_pow]

lemma absNorm_span_nat (m : ℕ) :
    Ideal.absNorm (Ideal.span {(m : 𝓞 K)}) = m ^ Module.finrank ℚ K := by
  rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank]

/-- Few prime factors of small norm: at most `(X!)^d` distinct primes of norm `< X`. -/
lemma card_small_primes_le {y : Ideal (𝓞 K)} (X : ℕ) :
    ((normalizedFactors y).toFinset.filter (fun P => Ideal.absNorm P < X)).card ≤
      (X.factorial) ^ Module.finrank ℚ K := by
  classical
  set S := (normalizedFactors y).toFinset.filter (fun P => Ideal.absNorm P < X)
  set z : Ideal (𝓞 K) := Ideal.span {((X.factorial : ℕ) : 𝓞 K)}
  have hz : z ≠ ⊥ := by
    simp only [z, ne_eq, Ideal.span_singleton_eq_bot]
    exact_mod_cast X.factorial_ne_zero
  have hmem : ∀ P ∈ S, P ∈ normalizedFactors z := by
    intro P hP
    rw [Finset.mem_filter, Multiset.mem_toFinset] at hP
    rw [mem_normalizedFactors_iff hz]
    refine ⟨prime_of_normalized_factor P hP.1, ?_⟩
    rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
    have h2 := two_le_absNorm_of_mem hP.1
    obtain ⟨k, hk⟩ := Nat.dvd_factorial (by omega : 0 < Ideal.absNorm P) hP.2.le
    rw [hk, Nat.cast_mul]
    exact Ideal.mul_mem_right _ _ (Ideal.absNorm_mem P)
  have hle : S.val ≤ normalizedFactors z := by
    rw [Multiset.le_iff_count]
    intro P
    by_cases hP : P ∈ S
    · rw [Multiset.count_eq_one_of_mem S.nodup hP]
      exact Multiset.one_le_count_iff_mem.2 (hmem P hP)
    · rw [Multiset.count_eq_zero_of_notMem hP]; exact Nat.zero_le _
  have hdvd : S.val.prod ∣ z := by
    have := Multiset.prod_dvd_prod_of_le hle
    have h := prod_normalizedFactors hz
    rw [associated_iff_eq] at h
    rwa [h] at this
  have hN : Ideal.absNorm S.val.prod ≤ X.factorial ^ Module.finrank ℚ K := by
    rw [← absNorm_span_nat]
    apply Nat.le_of_dvd
    · rw [absNorm_span_nat]; positivity
    · exact map_dvd Ideal.absNorm hdvd
  have h2 : 2 ^ S.card ≤ Ideal.absNorm S.val.prod := by
    rw [show S.val.prod = ∏ P ∈ S, P by rw [Finset.prod_eq_multiset_prod, Multiset.map_id'], map_prod]
    rw [← Finset.prod_const]
    apply Finset.prod_le_prod' 
    intro P hP
    rw [Finset.mem_filter, Multiset.mem_toFinset] at hP
    exact two_le_absNorm_of_mem hP.1
  calc S.card ≤ 2 ^ S.card := (Nat.lt_two_pow_self).le
    _ ≤ _ := h2.trans hN

/-- **Divisor bound for ideals**: uniformly in number fields of degree `d`, the number of ideals
containing a positive integer `m` is `O_{d,ε}(m^ε)`. -/
theorem ideal_divisor_bound (d : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d → ∀ m : ℕ, m ≠ 0 →
      (({I : Ideal (𝓞 K) | ((m : ℕ) : 𝓞 K) ∈ I}.ncard : ℕ) : ℝ) ≤ C * (m : ℝ) ^ ε := by
  classical
  set ε₁ : ℝ := ε / (2 * (d + 1)) with hε₁
  have hε₁0 : 0 < ε₁ := by positivity
  set X : ℕ := ⌈(2 : ℝ) ^ (1 / ε₁)⌉₊
  set K₀ : ℕ := X.factorial ^ d
  set δ : ℝ := ε / (2 * (K₀ + 1))
  have hδ : 0 < δ := by positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set C₁ : ℝ := 1 + d / (Real.log 2 * δ)
  have hC₁ : 1 ≤ C₁ := by simp only [C₁]; have : 0 ≤ (d : ℝ) / (Real.log 2 * δ) := by positivity
                          linarith
  refine ⟨C₁ ^ K₀, by positivity, fun K _ _ hd m hm => ?_⟩
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hm
  set y : Ideal (𝓞 K) := Ideal.span {((m : ℕ) : 𝓞 K)}
  have hy : y ≠ ⊥ := by
    simp only [y, ne_eq, Ideal.span_singleton_eq_bot]; exact_mod_cast hm
  set s := normalizedFactors y
  set S := s.toFinset
  have hset : {I : Ideal (𝓞 K) | ((m : ℕ) : 𝓞 K) ∈ I} = {I | y ≤ I} := by
    ext I; simp [y, Ideal.span_singleton_le_iff_mem]
  have hNy : (∏ P ∈ S, (Ideal.absNorm P : ℝ) ^ s.count P) = (m : ℝ) ^ d := by
    have := absNorm_eq_prod_factors hy
    rw [absNorm_span_nat, hd] at this
    exact_mod_cast this.symm
  have hN2 : ∀ P ∈ S, (2 : ℝ) ≤ Ideal.absNorm P := fun P hP => by
    exact_mod_cast two_le_absNorm_of_mem (Multiset.mem_toFinset.1 hP)
  have hsingle : ∀ P ∈ S, (Ideal.absNorm P : ℝ) ^ s.count P ≤ (m : ℝ) ^ d := by
    intro P hP
    have hN := absNorm_eq_prod_factors hy
    rw [absNorm_span_nat, hd] at hN
    have : Ideal.absNorm P ^ s.count P ≤ m ^ d := by
      rw [hN]
      exact Finset.single_le_prod (f := fun Q => Ideal.absNorm Q ^ (normalizedFactors y).count Q)
        (fun Q hQ => one_le_pow₀
        ((by norm_num : 1 ≤ 2).trans (two_le_absNorm_of_mem (Multiset.mem_toFinset.1 hQ)))) hP
    exact_mod_cast this
  -- the bound on the number of ideals
  have h1 : (({I : Ideal (𝓞 K) | ((m : ℕ) : 𝓞 K) ∈ I}.ncard : ℕ) : ℝ) ≤
      ∏ P ∈ S, ((s.count P : ℝ) + 1) := by
    rw [hset]; exact_mod_cast ncard_ideal_ge_le y hy
  rw [← Finset.prod_filter_mul_prod_filter_not S (fun P => Ideal.absNorm P < X)] at h1
  refine h1.trans ?_
  -- small primes
  have hsmall : ∏ P ∈ S.filter (fun P => Ideal.absNorm P < X), ((s.count P : ℝ) + 1) ≤
      C₁ ^ K₀ * (m : ℝ) ^ (ε / 2) := by
    have hcard := card_small_primes_le (y := y) X
    rw [hd] at hcard
    have hfac : ∀ P ∈ S.filter (fun P => Ideal.absNorm P < X),
        (s.count P : ℝ) + 1 ≤ C₁ * (m : ℝ) ^ δ := by
      intro P hP
      have hP' := (Finset.mem_filter.1 hP).1
      have hc : (s.count P : ℝ) * Real.log 2 ≤ d * Real.log m := by
        have h2 : (2 : ℝ) ^ s.count P ≤ (m : ℝ) ^ d :=
          (pow_le_pow_left₀ (by norm_num) (hN2 P hP') _).trans (hsingle P hP')
        have := Real.log_le_log (by positivity) h2
        rwa [Real.log_pow, Real.log_pow] at this
      have hl : Real.log m ≤ (m : ℝ) ^ δ / δ := Real.log_le_rpow_div (by positivity) hδ
      have hmδ : 1 ≤ (m : ℝ) ^ δ := Real.one_le_rpow hm1 hδ.le
      have : (s.count P : ℝ) ≤ d / (Real.log 2 * δ) * (m : ℝ) ^ δ := by
        calc (s.count P : ℝ) ≤ d * Real.log m / Real.log 2 := by rw [le_div_iff₀ hlog2]; exact hc
          _ ≤ d * ((m : ℝ) ^ δ / δ) / Real.log 2 := by gcongr
          _ = _ := by field_simp
      calc (s.count P : ℝ) + 1 ≤ d / (Real.log 2 * δ) * (m : ℝ) ^ δ + (m : ℝ) ^ δ := by linarith
        _ = C₁ * (m : ℝ) ^ δ := by simp only [C₁]; ring
    have hbase : 1 ≤ C₁ * (m : ℝ) ^ δ := one_le_mul_of_one_le_of_one_le hC₁ (Real.one_le_rpow hm1 hδ.le)
    calc _ ≤ ∏ P ∈ S.filter (fun P => Ideal.absNorm P < X), C₁ * (m : ℝ) ^ δ :=
          Finset.prod_le_prod₀ (fun P _ => by positivity) hfac
      _ = (C₁ * (m : ℝ) ^ δ) ^ (S.filter (fun P => Ideal.absNorm P < X)).card := Finset.prod_const _
      _ ≤ (C₁ * (m : ℝ) ^ δ) ^ K₀ := pow_le_pow_right₀ hbase hcard
      _ = C₁ ^ K₀ * (m : ℝ) ^ (δ * K₀) := by
          rw [mul_pow, ← Real.rpow_natCast ((m : ℝ) ^ δ), ← Real.rpow_mul (by positivity)]
      _ ≤ C₁ ^ K₀ * (m : ℝ) ^ (ε / 2) := by
          gcongr
          simp only [δ]
          rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith [show (0 : ℝ) ≤ K₀ by positivity]
  -- large primes
  have hlarge : ∏ P ∈ S.filter (fun P => ¬ Ideal.absNorm P < X), ((s.count P : ℝ) + 1) ≤
      (m : ℝ) ^ (ε / 2) := by
    have hfac : ∀ P ∈ S.filter (fun P => ¬ Ideal.absNorm P < X),
        (s.count P : ℝ) + 1 ≤ ((Ideal.absNorm P : ℝ) ^ s.count P) ^ ε₁ := by
      intro P hP
      have hX : (X : ℝ) ≤ Ideal.absNorm P := by
        exact_mod_cast not_lt.1 (Finset.mem_filter.1 hP).2
      have h2 : (2 : ℝ) ≤ (Ideal.absNorm P : ℝ) ^ ε₁ := by
        calc (2 : ℝ) = ((2 : ℝ) ^ (1 / ε₁)) ^ ε₁ := by
              rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hε₁0.ne', Real.rpow_one]
          _ ≤ (X : ℝ) ^ ε₁ := by gcongr; exact Nat.le_ceil _
          _ ≤ _ := by gcongr
      calc (s.count P : ℝ) + 1 ≤ 2 ^ s.count P := by
            have := Nat.lt_two_pow_self (n := s.count P)
            exact_mod_cast this
        _ ≤ ((Ideal.absNorm P : ℝ) ^ ε₁) ^ s.count P := pow_le_pow_left₀ (by norm_num) h2 _
        _ = _ := by rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
                    ← Real.rpow_mul (by positivity), mul_comm]
    calc _ ≤ ∏ P ∈ S.filter (fun P => ¬ Ideal.absNorm P < X),
          ((Ideal.absNorm P : ℝ) ^ s.count P) ^ ε₁ :=
          Finset.prod_le_prod₀ (fun P _ => by positivity) hfac
      _ ≤ ∏ P ∈ S, ((Ideal.absNorm P : ℝ) ^ s.count P) ^ ε₁ := by
          apply Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.filter_subset _ _)
            (fun P _ => by positivity)
          intro P hP _
          exact Real.one_le_rpow (one_le_pow₀ ((by norm_num : (1:ℝ) ≤ 2).trans (hN2 P hP))) hε₁0.le
      _ = ((m : ℝ) ^ d) ^ ε₁ := by
          rw [Real.finsetProd_rpow _ _ (fun P _ => by positivity), hNy]
      _ ≤ (m : ℝ) ^ (ε / 2) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          apply Real.rpow_le_rpow_of_exponent_le hm1
          · simp only [ε₁]
            rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
            nlinarith
  calc _ ≤ C₁ ^ K₀ * (m : ℝ) ^ (ε / 2) * (m : ℝ) ^ (ε / 2) :=
        mul_le_mul hsmall hlarge (Finset.prod_nonneg fun _ _ => by positivity) (by positivity)
    _ = C₁ ^ K₀ * (m : ℝ) ^ ε := by
        rw [mul_assoc, ← Real.rpow_add (by positivity)]; ring_nf

end BTwisted
