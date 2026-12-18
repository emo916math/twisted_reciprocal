import BTwisted.G2Small

/-!
# Case I of Theorem 4.1 (small radical, large discriminant)

Lemma 4.5 (`small_radical`) is summed over the "discriminant types" of the polynomials:
for each `g` the type records the exponents `v_p(D₀)` at the good primes `p > n`, `p ∤ b`.
The resulting sum over squarefull moduli is bounded by Rankin's trick and an Euler product
(`euler_bound`).
-/

open Finset Polynomial Classical

namespace BTwisted

/-! ### Lemma 4.5 for arbitrary `b ≠ 0` -/

theorem small_radical {n : ℕ} (hn : 4 ≤ n) {b : ℤ} (hb : b ≠ 0) (mon : Bool) :
    ∃ A₀ A₁ : ℝ, 0 < A₀ ∧ 0 ≤ A₁ ∧ ∀ (H : ℝ), 1 ≤ H → ∀ (P : Finset ℕ) (e : ℕ → ℕ),
      (∀ p ∈ P, p.Prime ∧ n < p ∧ ¬ (p : ℤ) ∣ b ∧ 1 ≤ e p) →
      ((∏ p ∈ P, p : ℕ) : ℝ) ^ (24 * n) ≤ H ^ (24 * n + 1) →
      ∀ F : Finset ℤ[X], (∀ g ∈ F, g ∈ G2Sub n b H mon ∧ ¬ Exceptional b H g ∧
        ∀ p ∈ P, (p : ℤ) ^ e p ∣ fdisc (rootField g)) →
      (F.card : ℝ) ≤ A₀ * A₁ ^ P.card * H ^ (mdim n mon) *
        (∏ p ∈ P, (p : ℝ)⁻¹ ^ max 2 (e p)) *
        (1 + Real.sqrt (((∏ p ∈ P, p : ℕ) : ℝ) / H)) := by
  have hA₁ : 0 ≤ 10 * (bhC n mon + 2) := by have := bhC_pos n mon; linarith
  by_cases hsq : IsSquare b
  · obtain ⟨s, hs⟩ := hsq
    have hs0 : s ≠ 0 := by rintro rfl; exact hb (by simpa using hs)
    have hr : 0 < |s| := abs_pos.2 hs0
    have hb' : b = |s| ^ 2 := by rw [hs, sq_abs, sq]
    subst hb'
    obtain ⟨A₀, hA₀, h⟩ := small_radical_Sq hn hr mon
    exact ⟨A₀, _, hA₀, hA₁, h⟩
  · obtain ⟨A₀, hA₀, h⟩ := small_radical_NS hn hb hsq mon
    refine ⟨A₀, _, hA₀, hA₁, fun H hH P e hP hR F hF => h H hH P e hP hR F
      (fun g hg => ⟨(hF g hg).1, (hF g hg).2.2⟩)⟩

/-! ### Rankin's trick and Euler products -/

lemma prod_rpow' {ι : Type*} (s : Finset ι) (x : ι → ℝ) (hx : ∀ i ∈ s, 0 ≤ x i) (r : ℝ) :
    (∏ i ∈ s, x i) ^ r = ∏ i ∈ s, x i ^ r := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha,
      Real.mul_rpow (hx a (mem_insert_self a s)) (prod_nonneg fun i hi => hx i (mem_insert_of_mem hi)),
      ih (fun i hi => hx i (mem_insert_of_mem hi))]

/-- Rankin's trick for one term. -/
lemma rankin_term (P : Finset ℕ) (hP : ∀ p ∈ P, 1 ≤ p) (M : ℕ → ℕ) (Y σ : ℝ) (hY : 0 < Y)
    (hσ0 : 0 ≤ σ) (hN : Y ≤ ∏ p ∈ P, (p : ℝ) ^ (M p)) :
    ∏ p ∈ P, (p : ℝ)⁻¹ ^ (M p) ≤ Y ^ (-σ) * ∏ p ∈ P, (p : ℝ) ^ (-(1 - σ) * M p) := by
  set N := ∏ p ∈ P, (p : ℝ) ^ (M p) with hNdef
  have hN0 : 0 < N := lt_of_lt_of_le hY hN
  have h1 : ∏ p ∈ P, (p : ℝ)⁻¹ ^ (M p) = N⁻¹ := by
    rw [hNdef, ← prod_inv_distrib]; simp [inv_pow]
  have h2 : N⁻¹ = N ^ (-σ) * N ^ (-(1 - σ)) := by
    rw [← Real.rpow_add hN0, show -σ + -(1 - σ) = (-1 : ℝ) by ring, Real.rpow_neg_one]
  have h3 : N ^ (-(1 - σ)) = ∏ p ∈ P, (p : ℝ) ^ (-(1 - σ) * M p) := by
    rw [hNdef, prod_rpow' _ _ (fun p _ => by positivity)]
    apply prod_congr rfl
    intro p hp
    have : (0 : ℝ) ≤ p := by positivity
    rw [← Real.rpow_natCast, ← Real.rpow_mul this, mul_comm]
  rw [h1, h2, h3]
  apply mul_le_mul_of_nonneg_right _ (prod_nonneg fun p _ => by positivity)
  exact Real.rpow_le_rpow_of_nonpos hY hN (by linarith)

/-- Sums over finitely many types are bounded by an Euler product. -/
lemma type_sum (S : Finset ℕ) (E : ℕ) (T : Finset (ℕ → ℕ))
    (hT : ∀ f ∈ T, ∀ p, p ∉ S → f p = 0) (hTE : ∀ f ∈ T, ∀ p, f p ≤ E)
    (y : ℕ → ℕ → ℝ) (hy : ∀ p k, 0 ≤ y p k) :
    ∑ f ∈ T, ∏ p ∈ S, y p (f p) ≤ ∏ p ∈ S, ∑ k ∈ range (E + 1), y p k := by
  rw [prod_sum]
  set ι : (ℕ → ℕ) → ((p : ℕ) → p ∈ S → ℕ) := fun f p _ => f p with hι
  have hinj : Set.InjOn ι ↑T := by
    intro f hf f' hf' h
    funext p
    by_cases hp : p ∈ S
    · exact congrFun (congrFun h p) hp
    · rw [hT f hf p hp, hT f' hf' p hp]
  have hsub : T.image ι ⊆ S.pi (fun _ => range (E + 1)) := by
    intro φ hφ
    obtain ⟨f, hf, rfl⟩ := mem_image.1 hφ
    rw [mem_pi]
    intro p hp
    exact mem_range.2 (Nat.lt_succ_of_le (hTE f hf p))
  calc ∑ f ∈ T, ∏ p ∈ S, y p (f p)
      = ∑ φ ∈ T.image ι, ∏ x ∈ S.attach, y x (φ x x.2) := by
        rw [sum_image hinj]
        apply sum_congr rfl
        intro f _
        rw [← prod_attach S (fun p => y p (f p))]
    _ ≤ ∑ φ ∈ S.pi (fun _ => range (E + 1)), ∏ x ∈ S.attach, y x (φ x x.2) :=
        sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => prod_nonneg fun _ _ => hy _ _)

/-- `∏_{p ∈ S} (1 + c p^{-s}) ≤ Z` uniformly in finite sets `S` of positive integers. -/
lemma euler_bound (s : ℝ) (hs : 1 < s) (c : ℝ) (hc : 0 ≤ c) :
    ∃ Z : ℝ, 0 < Z ∧ ∀ S : Finset ℕ, (∀ p ∈ S, 1 ≤ p) →
      ∏ p ∈ S, (1 + c * (p : ℝ) ^ (-s)) ≤ Z := by
  have hsum : Summable (fun k : ℕ => ((k : ℝ) ^ s)⁻¹) := Real.summable_nat_rpow_inv.2 hs
  refine ⟨Real.exp (c * ∑' k : ℕ, ((k : ℝ) ^ s)⁻¹), Real.exp_pos _, fun S hS => ?_⟩
  calc ∏ p ∈ S, (1 + c * (p : ℝ) ^ (-s))
      ≤ ∏ p ∈ S, Real.exp (c * ((p : ℝ) ^ s)⁻¹) := by
        apply prod_le_prod₀
        · intro p _; positivity
        · intro p hp
          rw [Real.rpow_neg (by positivity)]
          linarith [Real.add_one_le_exp (c * ((p : ℝ) ^ s)⁻¹)]
    _ = Real.exp (c * ∑ p ∈ S, ((p : ℝ) ^ s)⁻¹) := by rw [mul_sum, Real.exp_sum]
    _ ≤ Real.exp (c * ∑' k : ℕ, ((k : ℝ) ^ s)⁻¹) := by
        apply Real.exp_le_exp.2
        apply mul_le_mul_of_nonneg_left _ hc
        exact hsum.sum_le_tsum S (fun k _ => by positivity)

/-- The local factor of the Euler product. -/
noncomputable def yfac (A σ : ℝ) (p k : ℕ) : ℝ :=
  if k = 0 then 1 else A * (p : ℝ) ^ (-(1 - σ) * (max 2 k : ℕ))

lemma yfac_nonneg {A σ : ℝ} (hA : 0 ≤ A) (p k : ℕ) : 0 ≤ yfac A σ p k := by
  unfold yfac; split_ifs
  · norm_num
  · positivity

lemma sum_yfac_le {A σ : ℝ} (hA : 0 ≤ A) (hσ : σ ≤ 1) (E p : ℕ) (hp : 1 ≤ p) :
    ∑ k ∈ range (E + 1), yfac A σ p k ≤ 1 + (E * A) * (p : ℝ) ^ (-(2 * (1 - σ))) := by
  rw [sum_range_succ']
  have h0 : yfac A σ p 0 = 1 := by simp [yfac]
  rw [h0]
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hk : ∀ k ∈ range E, yfac A σ p (k + 1) ≤ A * (p : ℝ) ^ (-(2 * (1 - σ))) := by
    intro k _
    unfold yfac
    rw [if_neg (by omega)]
    apply mul_le_mul_of_nonneg_left _ hA
    apply Real.rpow_le_rpow_of_exponent_le hp1
    have : (2 : ℝ) ≤ ((max 2 (k + 1) : ℕ) : ℝ) := by exact_mod_cast le_max_left 2 (k + 1)
    nlinarith
  have := sum_le_sum hk
  rw [sum_const, card_range, nsmul_eq_mul] at this
  linarith

/-- The `y`-product reproduces the Rankin-weighted term. -/
lemma prod_yfac (S P : Finset ℕ) (hPS : P ⊆ S) (f : ℕ → ℕ) (hfP : ∀ p ∈ P, f p ≠ 0)
    (hfS : ∀ p ∈ S, p ∉ P → f p = 0) (A σ : ℝ) :
    A ^ P.card * ∏ p ∈ P, (p : ℝ) ^ (-(1 - σ) * (max 2 (f p) : ℕ)) =
      ∏ p ∈ S, yfac A σ p (f p) := by
  rw [← prod_subset hPS (fun p hpS hpP => by simp [yfac, hfS p hpS hpP])]
  rw [pow_card_mul_prod]
  apply prod_congr rfl
  intro p hp
  simp [yfac, hfP p hp]

/-! ### Discriminant types -/

/-- The good primes: `p > n`, `p ∤ b`. -/
def goodP (n : ℕ) (b : ℤ) (p : ℕ) : Prop := p.Prime ∧ n < p ∧ ¬ (p : ℤ) ∣ b

/-- The good prime factors of `D₀(g)`. -/
noncomputable def goodPF (n : ℕ) (b : ℤ) (g : ℤ[X]) : Finset ℕ :=
  (D0 g).primeFactors.filter (goodP n b)

/-- The discriminant type of `g`: `p ↦ v_p(D₀)` at the good primes, `0` elsewhere. -/
noncomputable def dtype (n : ℕ) (b : ℤ) (g : ℤ[X]) : ℕ → ℕ :=
  fun p => if p ∈ goodPF n b g then (D0 g).factorization p else 0

lemma dtype_ne_zero_iff {n : ℕ} {b : ℤ} {g : ℤ[X]} (p : ℕ) :
    dtype n b g p ≠ 0 ↔ p ∈ goodPF n b g := by
  unfold dtype
  constructor
  · intro h; by_contra hp; exact h (if_neg hp)
  · intro hp
    rw [if_pos hp]
    have h1 := (mem_filter.1 hp).1
    rw [← Nat.support_factorization] at h1
    exact Finsupp.mem_support_iff.1 h1

lemma val_eq_factorization {g : ℤ[X]} {p : ℕ} (hp : p.Prime) :
    padicValInt p (fdisc (rootField g)) = (D0 g).factorization p := by
  rw [Nat.factorization_def _ hp]; rfl

lemma dtype_le {n : ℕ} (hn : 2 ≤ n) {b : ℤ} {H : ℝ} {mon : Bool} {g : ℤ[X]}
    (hg : g ∈ G2Sub n b H mon) (p : ℕ) : dtype n b g p ≤ n - 1 := by
  unfold dtype
  split_ifs with hp
  · obtain ⟨hpp, hpn, -⟩ := (mem_filter.1 hp).2
    have := val_fdisc_le hn hg hpp hpn
    rwa [val_eq_factorization hpp] at this
  · omega

lemma pow_dtype_dvd {n : ℕ} {b : ℤ} {g : ℤ[X]} (p : ℕ) :
    (p : ℤ) ^ dtype n b g p ∣ fdisc (rootField g) := by
  have h : p ^ dtype n b g p ∣ D0 g := by
    unfold dtype
    split_ifs
    · exact Nat.ordProj_dvd _ _
    · simp
  have h2 : ((p ^ dtype n b g p : ℕ) : ℤ) ∣ fdisc (rootField g) := Int.natCast_dvd.2 h
  exact_mod_cast h2

/-- `D₀` is at most a constant times its good part. -/
lemma D0_le_good {n : ℕ} (hn : 2 ≤ n) {b : ℤ} (hb : b ≠ 0) :
    ∃ c₀ : ℝ, 1 ≤ c₀ ∧ ∀ (H : ℝ) (mon : Bool) (g : ℤ[X]), g ∈ G2Sub n b H mon →
      (D0 g : ℝ) ≤ c₀ * ∏ p ∈ goodPF n b g, (p : ℝ) ^ ((D0 g).factorization p) := by
  set Bad : Finset ℕ := ((range (n + 1)).filter Nat.Prime) ∪ b.natAbs.primeFactors with hBad
  set c : ℕ := ∏ p ∈ Bad, p ^ (n - 1 + n * padicValNat p n) with hc
  have hc1 : 1 ≤ c := Nat.one_le_iff_ne_zero.2 (prod_ne_zero_iff.2 fun p hp => by
    have : p.Prime := by
      rcases mem_union.1 hp with h | h
      · exact (mem_filter.1 h).2
      · exact Nat.prime_of_mem_primeFactors h
    exact pow_ne_zero _ this.ne_zero)
  refine ⟨c, by exact_mod_cast hc1, fun H mon g hg => ?_⟩
  obtain ⟨⟨hgn, -, hS, -, -⟩, -⟩ := hg
  have hK := isSnField_rootField hn hgn hS
  haveI := hK.finiteDimensional
  have hD0 : D0 g ≠ 0 := Int.natAbs_ne_zero.2 (fdisc_ne_zero hK.finiteDimensional)
  have hsplit := prod_filter_mul_prod_filter_not (D0 g).primeFactors (goodP n b)
    (fun p => p ^ (D0 g).factorization p)
  rw [← Nat.prod_primeFactors_pow_factorization hD0] at hsplit
  have hbad : ∏ p ∈ (D0 g).primeFactors.filter (fun p => ¬ goodP n b p),
      p ^ (D0 g).factorization p ≤ c := by
    calc ∏ p ∈ (D0 g).primeFactors.filter (fun p => ¬ goodP n b p), p ^ (D0 g).factorization p
        ≤ ∏ p ∈ (D0 g).primeFactors.filter (fun p => ¬ goodP n b p),
            p ^ (n - 1 + n * padicValNat p n) := by
          apply prod_le_prod' 
          intro p hp
          have hpp := Nat.prime_of_mem_primeFactors (mem_filter.1 hp).1
          apply Nat.pow_le_pow_right hpp.pos
          have := serre_disc_bound (rootField g) hK.finrank_eq p hpp
          rw [val_eq_factorization hpp] at this
          exact this
      _ ≤ c := by
          apply Finset.prod_le_prod_of_subset_of_one_le'
          · intro p hp
            obtain ⟨hp1, hp2⟩ := mem_filter.1 hp
            have hpp := Nat.prime_of_mem_primeFactors hp1
            unfold goodP at hp2
            rw [hBad, mem_union]
            by_cases hpn : p ≤ n
            · left; exact mem_filter.2 ⟨mem_range.2 (by omega), hpp⟩
            · right
              have hpb : (p : ℤ) ∣ b := by
                by_contra h; exact hp2 ⟨hpp, by omega, h⟩
              exact Nat.mem_primeFactors.2 ⟨hpp, Int.natCast_dvd.1 hpb, Int.natAbs_ne_zero.2 hb⟩
          · intro p hp _
            have : p.Prime := by
              rcases mem_union.1 hp with h | h
              · exact (mem_filter.1 h).2
              · exact Nat.prime_of_mem_primeFactors h
            exact Nat.one_le_pow _ _ this.pos
  have hmain : D0 g ≤ (∏ p ∈ goodPF n b g, p ^ (D0 g).factorization p) * c := by
    unfold goodPF
    calc D0 g = (∏ p ∈ (D0 g).primeFactors.filter (goodP n b), p ^ (D0 g).factorization p) *
          ∏ p ∈ (D0 g).primeFactors.filter (fun p => ¬ goodP n b p), p ^ (D0 g).factorization p :=
          hsplit.symm
      _ ≤ _ := Nat.mul_le_mul_left _ hbad
  have : (D0 g : ℝ) ≤ ((∏ p ∈ goodPF n b g, p ^ (D0 g).factorization p : ℕ) : ℝ) * c := by
    exact_mod_cast hmain
  push_cast at this
  linarith

/-! ### Case I -/

lemma g2δ_pos {n : ℕ} (hn : 1 ≤ n) : 0 < g2δ n := by
  unfold g2δ; have : (1 : ℝ) ≤ n := by exact_mod_cast hn
  positivity

lemma g2δ_le_one {n : ℕ} (hn : 1 ≤ n) : g2δ n ≤ 1 := by
  unfold g2δ
  have : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [div_le_one (by positivity)]; linarith

lemma rpow_delta_pow {n : ℕ} (hn : 1 ≤ n) {H : ℝ} (hH : 0 ≤ H) :
    (H ^ (1 + g2δ n)) ^ (24 * n) = H ^ (24 * n + 1) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hH, ← Real.rpow_natCast]
  congr 1
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have : (n : ℝ) ≠ 0 := by linarith
  unfold g2δ; push_cast; field_simp

lemma one_add_sqrt_le {H R δ : ℝ} (hH : 1 ≤ H) (hR0 : 0 ≤ R) (hδ : 0 ≤ δ)
    (hR : R ≤ H ^ (1 + δ)) : 1 + Real.sqrt (R / H) ≤ 2 * H ^ (δ / 2) := by
  have hH0 : 0 < H := by linarith
  have h1 : R / H ≤ H ^ δ := by
    rw [div_le_iff₀ hH0]
    calc R ≤ H ^ (1 + δ) := hR
      _ = H ^ δ * H := by rw [Real.rpow_add hH0, Real.rpow_one, mul_comm]
  have h2 : Real.sqrt (R / H) ≤ H ^ (δ / 2) := by
    calc Real.sqrt (R / H) ≤ Real.sqrt (H ^ δ) := Real.sqrt_le_sqrt h1
      _ = H ^ (δ / 2) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hH0.le]; ring_nf
  have h3 : 1 ≤ H ^ (δ / 2) := Real.one_le_rpow hH (by linarith)
  linarith

theorem caseI_bound (n : ℕ) (hn : 4 ≤ n) {b : ℤ} (hb : b ≠ 0) (mon : Bool) :
    ∃ C : ℝ, ∀ H : ℝ, 2 ≤ H →
      (({g | g ∈ G2Sub n b H mon ∧ ¬ Exceptional b H g ∧ H ^ (2 + 4 * g2δ n) < (D0 g : ℝ) ∧
          (rad (D0 g) : ℝ) ≤ H ^ (1 + g2δ n)}.ncard : ℕ) : ℝ) ≤ C * H ^ (mdim n mon - 1) := by
  have hm4 : 4 ≤ mdim n mon := by unfold mdim; split_ifs <;> omega
  have hδ0 := g2δ_pos (n := n) (by omega)
  have hδ1 := g2δ_le_one (n := n) (by omega)
  set δ := g2δ n with hδ
  obtain ⟨A₀, A₁, hA₀, hA₁, hsmall⟩ := small_radical hn hb mon
  set σ : ℝ := 1 / 2 - δ / 4 with hσ
  have hσ0 : 0 ≤ σ := by linarith
  have hσ1 : σ ≤ 1 := by linarith
  have hs : 1 < 2 * (1 - σ) := by linarith
  obtain ⟨Z, hZ, hEuler⟩ := euler_bound (2 * (1 - σ)) hs (((n - 1 : ℕ) : ℝ) * A₁) (by positivity)
  obtain ⟨c₀, hc₀, hD0⟩ := D0_le_good (n := n) (by omega) hb
  have hc₀0 : 0 < c₀ := by linarith
  refine ⟨2 * A₀ * c₀ ^ σ * Z, fun H hH => ?_⟩
  have hH1 : 1 ≤ H := by linarith
  have hH0 : 0 < H := by linarith
  apply ncard_le_of_finset _ _ (by positivity)
  intro F hF
  have hFm : ∀ g ∈ F, g ∈ G2Sub n b H mon ∧ ¬ Exceptional b H g ∧
      H ^ (2 + 4 * δ) < (D0 g : ℝ) ∧ (rad (D0 g) : ℝ) ≤ H ^ (1 + δ) := fun g hg => hF hg
  set τ := dtype n b with hτ
  set T := F.image τ with hT
  set S := F.biUnion (goodPF n b) with hS
  set Y : ℝ := H ^ (2 + 4 * δ) / c₀ with hY
  have hY0 : 0 < Y := by positivity
  set W : ℝ := A₀ * H ^ (mdim n mon) * (2 * H ^ (δ / 2)) * Y ^ (-σ) with hW
  have hW0 : 0 ≤ W := by positivity
  have hfib : ∀ f ∈ T, ((F.filter (fun g => τ g = f)).card : ℝ) ≤
      W * ∏ p ∈ S, yfac A₁ σ p (f p) := by
    intro f hf
    obtain ⟨g₁, hg₁, rfl⟩ := mem_image.1 hf
    obtain ⟨hG₁, -, hD₁, hrad₁⟩ := hFm g₁ hg₁
    set P := goodPF n b g₁ with hP
    have hPgood : ∀ p ∈ P, goodP n b p := fun p hp => (mem_filter.1 hp).2
    have hPprime : ∀ p ∈ P, p.Prime := fun p hp => (hPgood p hp).1
    have hPpos : ∀ p ∈ P, 1 ≤ τ g₁ p :=
      fun p hp => Nat.one_le_iff_ne_zero.2 ((dtype_ne_zero_iff p).2 hp)
    have hRrad : ((∏ p ∈ P, p : ℕ) : ℝ) ≤ rad (D0 g₁) := by
      exact_mod_cast Finset.prod_le_prod_of_subset_of_one_le' (filter_subset _ _)
        (fun p hp _ => (Nat.prime_of_mem_primeFactors hp).one_lt.le)
    have hRH : ((∏ p ∈ P, p : ℕ) : ℝ) ≤ H ^ (1 + δ) := hRrad.trans hrad₁
    have hR24 : ((∏ p ∈ P, p : ℕ) : ℝ) ^ (24 * n) ≤ H ^ (24 * n + 1) := by
      rw [← rpow_delta_pow (n := n) (by omega) hH0.le]
      exact pow_le_pow_left₀ (by positivity) hRH _
    have hsr := hsmall H hH1 P (τ g₁)
      (fun p hp => ⟨(hPgood p hp).1, (hPgood p hp).2.1, (hPgood p hp).2.2, hPpos p hp⟩) hR24
      (F.filter (fun g => τ g = τ g₁)) (by
        intro g hg
        obtain ⟨hgF, hgτ⟩ := mem_filter.1 hg
        obtain ⟨hG, hE, -, -⟩ := hFm g hgF
        refine ⟨hG, hE, fun p _ => ?_⟩
        rw [← hgτ]; exact pow_dtype_dvd p)
    refine hsr.trans ?_
    have hX := one_add_sqrt_le hH1 (by positivity) hδ0.le hRH
    have hYN : Y ≤ ∏ p ∈ P, (p : ℝ) ^ (max 2 (τ g₁ p)) := by
      have h1 := hD0 H mon g₁ hG₁
      have h2 : ∏ p ∈ goodPF n b g₁, (p : ℝ) ^ ((D0 g₁).factorization p) =
          ∏ p ∈ P, (p : ℝ) ^ (τ g₁ p) := by
        apply prod_congr rfl
        intro p hp
        simp only [hτ, dtype, if_pos hp]
      rw [h2] at h1
      have h3 : ∏ p ∈ P, (p : ℝ) ^ (τ g₁ p) ≤ ∏ p ∈ P, (p : ℝ) ^ (max 2 (τ g₁ p)) := by
        apply prod_le_prod₀
        · intro p _; positivity
        · intro p hp
          exact pow_le_pow_right₀ (by exact_mod_cast (hPprime p hp).one_lt.le) (le_max_right _ _)
      rw [hY, div_le_iff₀ hc₀0]
      nlinarith
    have hrank := rankin_term P (fun p hp => (hPprime p hp).one_lt.le)
      (fun p => max 2 (τ g₁ p)) Y σ hY0 hσ0 hYN
    have hPS : P ⊆ S := fun p hp => mem_biUnion.2 ⟨g₁, hg₁, hp⟩
    have hy := prod_yfac S P hPS (τ g₁) (fun p hp => (dtype_ne_zero_iff p).2 hp)
      (fun p _ hpP => by
        by_contra h
        exact hpP ((dtype_ne_zero_iff p).1 h)) A₁ σ
    have hA1P : 0 ≤ A₁ ^ P.card := pow_nonneg hA₁ _
    have hprodnn : 0 ≤ ∏ p ∈ P, (p : ℝ)⁻¹ ^ max 2 (τ g₁ p) := prod_nonneg fun p _ => by positivity
    have hsq0 : 0 ≤ 1 + Real.sqrt (((∏ p ∈ P, p : ℕ) : ℝ) / H) := by positivity
    calc A₀ * A₁ ^ P.card * H ^ (mdim n mon) * (∏ p ∈ P, (p : ℝ)⁻¹ ^ max 2 (τ g₁ p)) *
          (1 + Real.sqrt (((∏ p ∈ P, p : ℕ) : ℝ) / H))
        ≤ A₀ * A₁ ^ P.card * H ^ (mdim n mon) *
          (Y ^ (-σ) * ∏ p ∈ P, (p : ℝ) ^ (-(1 - σ) * (max 2 (τ g₁ p) : ℕ))) *
          (2 * H ^ (δ / 2)) := by
          have hc : 0 ≤ A₀ * A₁ ^ P.card * H ^ (mdim n mon) := by positivity
          exact mul_le_mul (mul_le_mul_of_nonneg_left hrank hc) hX hsq0
            (mul_nonneg hc (by positivity))
      _ = W * (A₁ ^ P.card * ∏ p ∈ P, (p : ℝ) ^ (-(1 - σ) * (max 2 (τ g₁ p) : ℕ))) := by
          rw [hW]; ring
      _ = W * ∏ p ∈ S, yfac A₁ σ p (τ g₁ p) := by rw [hy]
  -- summing over the types
  have hcard : (F.card : ℝ) = ∑ f ∈ T, ((F.filter (fun g => τ g = f)).card : ℝ) := by
    rw [card_eq_sum_card_image τ F]; push_cast; rfl
  have hTS : ∀ f ∈ T, ∀ p, p ∉ S → f p = 0 := by
    intro f hf p hp
    obtain ⟨g, hg, rfl⟩ := mem_image.1 hf
    by_contra h
    exact hp (mem_biUnion.2 ⟨g, hg, (dtype_ne_zero_iff p).1 h⟩)
  have hTE : ∀ f ∈ T, ∀ p, f p ≤ n - 1 := by
    intro f hf p
    obtain ⟨g, hg, rfl⟩ := mem_image.1 hf
    exact dtype_le (by omega) (hFm g hg).1 p
  have hSpos : ∀ p ∈ S, 1 ≤ p := by
    intro p hp
    obtain ⟨g, _, hpg⟩ := mem_biUnion.1 hp
    exact (mem_filter.1 hpg).2.1.one_lt.le
  have hsum : ∑ f ∈ T, ∏ p ∈ S, yfac A₁ σ p (f p) ≤ Z := by
    refine (type_sum S (n - 1) T hTS hTE (yfac A₁ σ) (yfac_nonneg hA₁)).trans ?_
    refine le_trans ?_ (hEuler S hSpos)
    apply prod_le_prod₀
    · intro p _; exact sum_nonneg fun k _ => yfac_nonneg hA₁ p k
    · intro p hp; exact sum_yfac_le hA₁ hσ1 (n - 1) p (hSpos p hp)
  have hmain : (F.card : ℝ) ≤ W * Z := by
    rw [hcard]
    calc ∑ f ∈ T, ((F.filter (fun g => τ g = f)).card : ℝ)
        ≤ ∑ f ∈ T, W * ∏ p ∈ S, yfac A₁ σ p (f p) := sum_le_sum hfib
      _ = W * ∑ f ∈ T, ∏ p ∈ S, yfac A₁ σ p (f p) := by rw [mul_sum]
      _ ≤ W * Z := mul_le_mul_of_nonneg_left hsum hW0
  refine hmain.trans ?_
  have hYs : Y ^ (-σ) = c₀ ^ σ * H ^ (-((2 + 4 * δ) * σ)) := by
    rw [hY, Real.div_rpow (by positivity) hc₀0.le, ← Real.rpow_mul hH0.le, Real.rpow_neg hc₀0.le,
      div_inv_eq_mul, show (2 + 4 * δ) * -σ = -((2 + 4 * δ) * σ) by ring, mul_comm]
  have hexp : H ^ (mdim n mon) * H ^ (δ / 2) * H ^ (-((2 + 4 * δ) * σ)) ≤
      H ^ (mdim n mon - 1) := by
    rw [← Real.rpow_natCast H (mdim n mon), ← Real.rpow_add hH0, ← Real.rpow_add hH0,
      ← Real.rpow_natCast H (mdim n mon - 1)]
    apply Real.rpow_le_rpow_of_exponent_le hH1
    rw [Nat.cast_sub (by omega)]
    push_cast
    rw [hσ]
    nlinarith
  calc W * Z = 2 * A₀ * c₀ ^ σ * Z *
        (H ^ (mdim n mon) * H ^ (δ / 2) * H ^ (-((2 + 4 * δ) * σ))) := by rw [hW, hYs]; ring
    _ ≤ 2 * A₀ * c₀ ^ σ * Z * H ^ (mdim n mon - 1) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)

end BTwisted
