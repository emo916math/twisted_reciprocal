import BTwisted.G2CaseI

/-!
# Case III of Theorem 4.1, first part: the window subcase

`rankin_count` is the summed form of Lemma 4.5 (as in Case I) for an arbitrary choice
`P g ⊆ goodPF g` of moduli. In the window subcase of Case III, `P g` is a set of good primes with
`H^{1+3δ/4} < ∏ P g ≤ H^{1+δ}`, found greedily (`exists_window`).
-/

open Polynomial Finset Classical

namespace BTwisted

/-- The type of `g` relative to a choice `P g`: `p ↦ v_p(D₀)` on `P g`, `0` elsewhere. -/
noncomputable def ptype (P : ℤ[X] → Finset ℕ) (g : ℤ[X]) : ℕ → ℕ :=
  fun p => if p ∈ P g then (D0 g).factorization p else 0

lemma factorization_ne_zero_of_goodPF {n : ℕ} {b : ℤ} {g : ℤ[X]} {p : ℕ}
    (hp : p ∈ goodPF n b g) : (D0 g).factorization p ≠ 0 := by
  have h1 := (mem_filter.1 hp).1
  rw [← Nat.support_factorization] at h1
  exact Finsupp.mem_support_iff.1 h1

lemma pow_factorization_dvd_fdisc {g : ℤ[X]} (p : ℕ) :
    (p : ℤ) ^ (D0 g).factorization p ∣ fdisc (rootField g) := by
  have h : p ^ (D0 g).factorization p ∣ D0 g := Nat.ordProj_dvd _ _
  have h2 : ((p ^ (D0 g).factorization p : ℕ) : ℤ) ∣ fdisc (rootField g) := Int.natCast_dvd.2 h
  exact_mod_cast h2

theorem rankin_count (n : ℕ) (hn : 4 ≤ n) {b : ℤ} (hb : b ≠ 0) (mon : Bool) {σ : ℝ}
    (hσ0 : 0 ≤ σ) (hσ : σ < 1 / 2) :
    ∃ K : ℝ, 0 < K ∧ ∀ H : ℝ, 1 ≤ H → ∀ Y : ℝ, 0 < Y → ∀ (F : Finset ℤ[X])
      (P : ℤ[X] → Finset ℕ),
      (∀ g ∈ F, g ∈ G2Sub n b H mon ∧ ¬ Exceptional b H g ∧ P g ⊆ goodPF n b g ∧
        ((∏ p ∈ P g, p : ℕ) : ℝ) ≤ H ^ (1 + g2δ n) ∧
        Y ≤ ∏ p ∈ P g, (p : ℝ) ^ (max 2 ((D0 g).factorization p))) →
      (F.card : ℝ) ≤ K * H ^ (mdim n mon) * H ^ (g2δ n / 2) * Y ^ (-σ) := by
  have hδ0 := g2δ_pos (n := n) (by omega)
  set δ := g2δ n with hδ
  obtain ⟨A₀, A₁, hA₀, hA₁, hsmall⟩ := small_radical hn hb mon
  have hσ1 : σ ≤ 1 := by linarith
  have hs : 1 < 2 * (1 - σ) := by linarith
  obtain ⟨Z, hZ, hEuler⟩ := euler_bound (2 * (1 - σ)) hs (((n - 1 : ℕ) : ℝ) * A₁) (by positivity)
  refine ⟨2 * A₀ * Z, by positivity, fun H hH1 Y hY0 F P hFm => ?_⟩
  have hH0 : 0 < H := by linarith
  set τ := ptype P with hτ
  set T := F.image τ with hT
  set S := F.biUnion P with hS
  set W : ℝ := A₀ * H ^ (mdim n mon) * (2 * H ^ (δ / 2)) * Y ^ (-σ) with hW
  have hW0 : 0 ≤ W := by positivity
  have hτne : ∀ g ∈ F, ∀ p, τ g p ≠ 0 ↔ p ∈ P g := by
    intro g hg p
    simp only [hτ, ptype]
    constructor
    · intro h; by_contra hp; exact h (if_neg hp)
    · intro hp; rw [if_pos hp]
      exact factorization_ne_zero_of_goodPF ((hFm g hg).2.2.1 hp)
  have hfib : ∀ f ∈ T, ((F.filter (fun g => τ g = f)).card : ℝ) ≤
      W * ∏ p ∈ S, yfac A₁ σ p (f p) := by
    intro f hf
    obtain ⟨g₁, hg₁, rfl⟩ := mem_image.1 hf
    obtain ⟨hG₁, -, hPsub, hRH, hYN⟩ := hFm g₁ hg₁
    set Q := P g₁ with hQ
    have hQgood : ∀ p ∈ Q, goodP n b p := fun p hp => (mem_filter.1 (hPsub hp)).2
    have hQprime : ∀ p ∈ Q, p.Prime := fun p hp => (hQgood p hp).1
    have hQpos : ∀ p ∈ Q, 1 ≤ τ g₁ p :=
      fun p hp => Nat.one_le_iff_ne_zero.2 ((hτne g₁ hg₁ p).2 hp)
    have hR24 : ((∏ p ∈ Q, p : ℕ) : ℝ) ^ (24 * n) ≤ H ^ (24 * n + 1) := by
      rw [← rpow_delta_pow (n := n) (by omega) hH0.le]
      exact pow_le_pow_left₀ (by positivity) hRH _
    have hsr := hsmall H hH1 Q (τ g₁)
      (fun p hp => ⟨(hQgood p hp).1, (hQgood p hp).2.1, (hQgood p hp).2.2, hQpos p hp⟩) hR24
      (F.filter (fun g => τ g = τ g₁)) (by
        intro g hg
        obtain ⟨hgF, hgτ⟩ := mem_filter.1 hg
        obtain ⟨hG, hE, -, -, -⟩ := hFm g hgF
        refine ⟨hG, hE, fun p _ => ?_⟩
        rw [← hgτ]
        simp only [hτ, ptype]
        split_ifs
        · exact pow_factorization_dvd_fdisc p
        · simp)
    refine hsr.trans ?_
    have hX := one_add_sqrt_le hH1 (by positivity) hδ0.le hRH
    have hYN' : Y ≤ ∏ p ∈ Q, (p : ℝ) ^ (max 2 (τ g₁ p)) := by
      refine hYN.trans (le_of_eq (prod_congr rfl fun p hp => ?_))
      have hp' : p ∈ P g₁ := hp
      simp only [hτ, ptype, if_pos hp']
    have hrank := rankin_term Q (fun p hp => (hQprime p hp).one_lt.le)
      (fun p => max 2 (τ g₁ p)) Y σ hY0 hσ0 hYN'
    have hQS : Q ⊆ S := fun p hp => mem_biUnion.2 ⟨g₁, hg₁, hp⟩
    have hy := prod_yfac S Q hQS (τ g₁) (fun p hp => (hτne g₁ hg₁ p).2 hp)
      (fun p _ hpQ => by
        by_contra h
        exact hpQ ((hτne g₁ hg₁ p).1 h)) A₁ σ
    have hsq0 : 0 ≤ 1 + Real.sqrt (((∏ p ∈ Q, p : ℕ) : ℝ) / H) := by positivity
    calc A₀ * A₁ ^ Q.card * H ^ (mdim n mon) * (∏ p ∈ Q, (p : ℝ)⁻¹ ^ max 2 (τ g₁ p)) *
          (1 + Real.sqrt (((∏ p ∈ Q, p : ℕ) : ℝ) / H))
        ≤ A₀ * A₁ ^ Q.card * H ^ (mdim n mon) *
          (Y ^ (-σ) * ∏ p ∈ Q, (p : ℝ) ^ (-(1 - σ) * (max 2 (τ g₁ p) : ℕ))) *
          (2 * H ^ (δ / 2)) := by
          have hc : 0 ≤ A₀ * A₁ ^ Q.card * H ^ (mdim n mon) := by positivity
          exact mul_le_mul (mul_le_mul_of_nonneg_left hrank hc) hX hsq0
            (mul_nonneg hc (by positivity))
      _ = W * (A₁ ^ Q.card * ∏ p ∈ Q, (p : ℝ) ^ (-(1 - σ) * (max 2 (τ g₁ p) : ℕ))) := by
          rw [hW]; ring
      _ = W * ∏ p ∈ S, yfac A₁ σ p (τ g₁ p) := by rw [hy]
  have hcard : (F.card : ℝ) = ∑ f ∈ T, ((F.filter (fun g => τ g = f)).card : ℝ) := by
    rw [card_eq_sum_card_image τ F]; push_cast; rfl
  have hTS : ∀ f ∈ T, ∀ p, p ∉ S → f p = 0 := by
    intro f hf p hp
    obtain ⟨g, hg, rfl⟩ := mem_image.1 hf
    by_contra h
    exact hp (mem_biUnion.2 ⟨g, hg, (hτne g hg p).1 h⟩)
  have hTE : ∀ f ∈ T, ∀ p, f p ≤ n - 1 := by
    intro f hf p
    obtain ⟨g, hg, rfl⟩ := mem_image.1 hf
    simp only [hτ, ptype]
    split_ifs with hp
    · have h := dtype_le (by omega) (hFm g hg).1 p
      have hpg := (hFm g hg).2.2.1 hp
      simp only [dtype, if_pos hpg] at h
      exact h
    · omega
  have hSpos : ∀ p ∈ S, 1 ≤ p := by
    intro p hp
    obtain ⟨g, hg, hpg⟩ := mem_biUnion.1 hp
    exact (mem_filter.1 ((hFm g hg).2.2.1 hpg)).2.1.one_lt.le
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
  refine hmain.trans (le_of_eq ?_)
  rw [hW]; ring

/-! ### The window -/

lemma exists_window (B : ℕ) (X y : ℝ) (hB : (B : ℝ) ≤ X) (hX : 0 ≤ X) :
    ∀ S : Finset ℕ, (∀ p ∈ S, (p : ℝ) ≤ y) → X < (B : ℝ) * ∏ p ∈ S, (p : ℝ) →
      ∃ S' ⊆ S, X < (B : ℝ) * ∏ p ∈ S', (p : ℝ) ∧ (B : ℝ) * ∏ p ∈ S', (p : ℝ) ≤ X * y := by
  intro S
  induction S using Finset.induction_on with
  | empty => intro _ h; simp at h; linarith
  | insert a S ha IH =>
    intro hy htot
    by_cases h : X < (B : ℝ) * ∏ p ∈ S, (p : ℝ)
    · obtain ⟨S', hS', h1, h2⟩ := IH (fun p hp => hy p (mem_insert_of_mem hp)) h
      exact ⟨S', hS'.trans (subset_insert _ _), h1, h2⟩
    · push_neg at h
      refine ⟨insert a S, subset_refl _, htot, ?_⟩
      rw [prod_insert ha]
      have ha' : (a : ℝ) ≤ y := hy a (mem_insert_self _ _)
      have h0 : 0 ≤ (B : ℝ) * ∏ p ∈ S, (p : ℝ) := by positivity
      calc (B : ℝ) * ((a : ℝ) * ∏ p ∈ S, (p : ℝ)) = (a : ℝ) * ((B : ℝ) * ∏ p ∈ S, (p : ℝ)) := by
            ring
        _ ≤ y * X := mul_le_mul ha' h h0 ((Nat.cast_nonneg a).trans ha')
        _ = X * y := by ring

/-- The prime factors of `D₀(g)` exceeding `H^{δ/4}`. -/
noncomputable def bigPF (n : ℕ) (H : ℝ) (g : ℤ[X]) : Finset ℕ :=
  (D0 g).primeFactors.filter (fun p => H ^ (g2δ n / 4) < (p : ℝ))

/-- The bad primes: `p ≤ n` or `p ∣ b`. -/
def badSet (n : ℕ) (b : ℤ) : Finset ℕ := ((range (n + 1)).filter Nat.Prime) ∪ b.natAbs.primeFactors

lemma badSet_pos (n : ℕ) (b : ℤ) : ∀ p ∈ badSet n b, 1 ≤ p := by
  intro p hp
  rcases mem_union.1 hp with h | h
  · exact (mem_filter.1 h).2.one_lt.le
  · exact (Nat.prime_of_mem_primeFactors h).one_lt.le

lemma goodP_of_not_bad {n : ℕ} {b : ℤ} (hb : b ≠ 0) {p : ℕ} (hp : p.Prime)
    (hbad : p ∉ badSet n b) : goodP n b p := by
  refine ⟨hp, ?_, ?_⟩
  · by_contra h; push_neg at h
    exact hbad (mem_union_left _ (mem_filter.2 ⟨mem_range.2 (by omega), hp⟩))
  · intro hd
    apply hbad
    apply mem_union_right
    rw [Nat.mem_primeFactors]
    refine ⟨hp, ?_, Int.natAbs_ne_zero.2 hb⟩
    exact Int.natCast_dvd.1 hd

lemma rad_le_good_mul (n : ℕ) {b : ℤ} (hb : b ≠ 0) (g : ℤ[X]) :
    (rad (D0 g) : ℝ) ≤ (∏ p ∈ goodPF n b g, (p : ℝ)) * ∏ p ∈ badSet n b, (p : ℝ) := by
  unfold rad goodPF
  rw [← prod_filter_mul_prod_filter_not (D0 g).primeFactors (goodP n b)]
  have hle : ∏ p ∈ (D0 g).primeFactors.filter (fun p => ¬ goodP n b p), p ≤
      ∏ p ∈ badSet n b, p := by
    apply prod_le_prod_of_subset_of_one_le'
    · intro p hp
      obtain ⟨hp1, hp2⟩ := mem_filter.1 hp
      by_contra hpb
      exact hp2 (goodP_of_not_bad hb (Nat.prime_of_mem_primeFactors hp1) hpb)
    · intro p hp _
      exact badSet_pos n b p hp
  have hle' : ((∏ p ∈ (D0 g).primeFactors.filter (fun p => ¬ goodP n b p), p : ℕ) : ℝ) ≤
      ((∏ p ∈ badSet n b, p : ℕ) : ℝ) := by exact_mod_cast hle
  push_cast at hle' ⊢
  exact mul_le_mul_of_nonneg_left hle' (prod_nonneg fun p _ => by positivity)

lemma bigPF_sub_good {n : ℕ} {b : ℤ} (hb : b ≠ 0) {H : ℝ} (g : ℤ[X])
    (hHbad : ∀ p ∈ badSet n b, (p : ℝ) ≤ H ^ (g2δ n / 4)) : bigPF n H g ⊆ goodPF n b g := by
  intro p hp
  obtain ⟨hp1, hp2⟩ := mem_filter.1 hp
  refine mem_filter.2 ⟨hp1, goodP_of_not_bad hb (Nat.prime_of_mem_primeFactors hp1) ?_⟩
  intro hbad
  linarith [hHbad p hbad]

/-- **Case III, window subcase** (`A ≤ H`). -/
theorem caseIIIa_bound (n : ℕ) (hn : 4 ≤ n) {b : ℤ} (hb : b ≠ 0) (mon : Bool) :
    ∃ C H₀ : ℝ, 1 ≤ H₀ ∧ ∀ H : ℝ, H₀ ≤ H →
      (({g | g ∈ G2Sub n b H mon ∧ ¬ Exceptional b H g ∧ H ^ (1 + g2δ n) < (rad (D0 g) : ℝ) ∧
          ((∏ p ∈ bigPF n H g, p : ℕ) : ℝ) ≤ H}.ncard : ℕ) : ℝ) ≤ C * H ^ (mdim n mon - 1) := by
  have hm4 : 4 ≤ mdim n mon := by unfold mdim; split_ifs <;> omega
  have hδ0 := g2δ_pos (n := n) (by omega)
  have hδ1 := g2δ_le_one (n := n) (by omega)
  set δ := g2δ n with hδ
  set σ : ℝ := 1 / 2 - δ / 16 with hσ
  obtain ⟨K, hK, hcount⟩ := rankin_count n hn hb mon (σ := σ) (by linarith) (by linarith)
  set c₁ : ℝ := ∏ p ∈ badSet n b, (p : ℝ) with hc₁
  have hc₁1 : 1 ≤ c₁ := one_le_prod₀ fun p hp => by exact_mod_cast badSet_pos n b p hp
  -- `H₀` with `H₀^{δ/4} ≥ c₁`
  set H₀ : ℝ := c₁ ^ (4 / δ) with hH₀
  have hH₀1 : 1 ≤ H₀ := Real.one_le_rpow hc₁1 (by positivity)
  refine ⟨2 * K, H₀, hH₀1, fun H hH => ?_⟩
  have hH1 : 1 ≤ H := hH₀1.trans hH
  have hH0 : 0 < H := by linarith
  have hHc : c₁ ≤ H ^ (δ / 4) := by
    calc c₁ = H₀ ^ (δ / 4) := by
          rw [hH₀, ← Real.rpow_mul (by linarith)]
          rw [show 4 / δ * (δ / 4) = 1 by field_simp, Real.rpow_one]
      _ ≤ H ^ (δ / 4) := Real.rpow_le_rpow (by linarith) hH (by positivity)
  have hHbad : ∀ p ∈ badSet n b, (p : ℝ) ≤ H ^ (δ / 4) := by
    intro p hp
    refine le_trans ?_ hHc
    have h1 : p ≤ ∏ q ∈ badSet n b, q :=
      single_le_prod' (f := fun q : ℕ => q) (fun q hq => badSet_pos n b q hq) hp
    have h2 : (p : ℝ) ≤ ((∏ q ∈ badSet n b, q : ℕ) : ℝ) := by exact_mod_cast h1
    rw [hc₁]; push_cast at h2; exact h2
  set X : ℝ := H ^ (1 + 3 * δ / 4) with hX
  set y : ℝ := H ^ (δ / 4) with hy
  have hXy : X * y = H ^ (1 + δ) := by
    rw [hX, hy, ← Real.rpow_add hH0]; ring_nf
  have hHX : H ≤ X := by
    calc H = H ^ (1 : ℝ) := (Real.rpow_one H).symm
      _ ≤ X := Real.rpow_le_rpow_of_exponent_le hH1 (by linarith)
  apply ncard_le_of_finset _ _ (by positivity)
  intro F hF
  -- the window
  have hwin : ∀ g ∈ F, ∃ Q : Finset ℕ, Q ⊆ goodPF n b g ∧ X < ((∏ p ∈ Q, p : ℕ) : ℝ) ∧
      ((∏ p ∈ Q, p : ℕ) : ℝ) ≤ H ^ (1 + δ) := by
    intro g hg
    obtain ⟨-, -, hrad, hA⟩ := hF hg
    set L := bigPF n H g
    have hLg : L ⊆ goodPF n b g := bigPF_sub_good hb g hHbad
    set Sm := goodPF n b g \ L
    have hsplit : ∏ p ∈ goodPF n b g, (p : ℝ) = (∏ p ∈ L, (p : ℝ)) * ∏ p ∈ Sm, (p : ℝ) := by
      rw [mul_comm, prod_sdiff hLg]
    have hgood : X < ∏ p ∈ goodPF n b g, (p : ℝ) := by
      have h1 := rad_le_good_mul n hb g
      have h2 : H ^ (1 + δ) < (∏ p ∈ goodPF n b g, (p : ℝ)) * c₁ := lt_of_lt_of_le hrad h1
      have h3 : (∏ p ∈ goodPF n b g, (p : ℝ)) * c₁ ≤ (∏ p ∈ goodPF n b g, (p : ℝ)) * y :=
        mul_le_mul_of_nonneg_left hHc (prod_nonneg fun p _ => by positivity)
      have hy0 : 0 < y := by positivity
      rw [← hXy] at h2
      nlinarith
    have hSm : ∀ p ∈ Sm, (p : ℝ) ≤ y := by
      intro p hp
      obtain ⟨hp1, hp2⟩ := mem_sdiff.1 hp
      by_contra h; push_neg at h
      exact hp2 (mem_filter.2 ⟨(mem_filter.1 hp1).1, h⟩)
    have hB : ((∏ p ∈ L, p : ℕ) : ℝ) ≤ X := hA.trans hHX
    obtain ⟨S', hS', h1, h2⟩ := exists_window (∏ p ∈ L, p) X y hB (by positivity) Sm hSm
      (by push_cast; rw [← hsplit]; exact hgood)
    refine ⟨L ∪ S', union_subset hLg (hS'.trans sdiff_subset), ?_, ?_⟩
    · have hd : Disjoint L S' := disjoint_of_subset_right hS' disjoint_sdiff
      rw [prod_union hd]; push_cast at h1 ⊢; exact h1
    · have hd : Disjoint L S' := disjoint_of_subset_right hS' disjoint_sdiff
      rw [prod_union hd, ← hXy]; push_cast at h2 ⊢; exact h2
  set P : ℤ[X] → Finset ℕ := fun g => if h : g ∈ F then (hwin g h).choose else ∅ with hP
  have hPspec : ∀ g ∈ F, P g ⊆ goodPF n b g ∧ X < ((∏ p ∈ P g, p : ℕ) : ℝ) ∧
      ((∏ p ∈ P g, p : ℕ) : ℝ) ≤ H ^ (1 + δ) := by
    intro g hg
    simp only [hP, dif_pos hg]
    exact (hwin g hg).choose_spec
  set Y : ℝ := H ^ (2 + 3 * δ / 2) with hY
  have hY0 : 0 < Y := by positivity
  have hc := hcount H hH1 Y hY0 F P (by
    intro g hg
    obtain ⟨hG, hE, -, -⟩ := hF hg
    obtain ⟨hPg, hX1, hX2⟩ := hPspec g hg
    refine ⟨hG, hE, hPg, hX2, ?_⟩
    have hsq : Y = X ^ 2 := by
      rw [hY, hX, ← Real.rpow_natCast, ← Real.rpow_mul hH0.le]; ring_nf
    calc Y = X ^ 2 := hsq
      _ ≤ ((∏ p ∈ P g, p : ℕ) : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hX1.le 2
      _ = ∏ p ∈ P g, (p : ℝ) ^ 2 := by push_cast; rw [prod_pow]
      _ ≤ ∏ p ∈ P g, (p : ℝ) ^ (max 2 ((D0 g).factorization p)) := by
          apply prod_le_prod₀ (fun p _ => by positivity)
          intro p hp
          have hpp : 1 ≤ (p : ℝ) := by
            have := (mem_filter.1 (hPg hp)).2.1.one_lt.le
            exact_mod_cast this
          exact pow_le_pow_right₀ hpp (le_max_left _ _))
  refine hc.trans ?_
  have hexp : H ^ (mdim n mon) * H ^ (δ / 2) * Y ^ (-σ) ≤ H ^ (mdim n mon - 1) := by
    rw [hY, ← Real.rpow_mul hH0.le, ← Real.rpow_natCast H (mdim n mon), ← Real.rpow_add hH0,
      ← Real.rpow_add hH0, ← Real.rpow_natCast H (mdim n mon - 1)]
    apply Real.rpow_le_rpow_of_exponent_le hH1
    rw [Nat.cast_sub (by omega)]
    push_cast
    rw [hσ]
    nlinarith
  calc K * H ^ (mdim n mon) * H ^ (δ / 2) * Y ^ (-σ)
      = K * (H ^ (mdim n mon) * H ^ (δ / 2) * Y ^ (-σ)) := by ring
    _ ≤ K * H ^ (mdim n mon - 1) := mul_le_mul_of_nonneg_left hexp hK.le
    _ ≤ 2 * K * H ^ (mdim n mon - 1) := by
        have : 0 ≤ K * H ^ (mdim n mon - 1) := by positivity
        linarith

end BTwisted
