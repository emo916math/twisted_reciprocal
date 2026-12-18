import BTwisted.G2SmallDual
import BTwisted.G2Numerics

/-!
# Lemma 4.5: the small-radical estimate

For a set `P` of primes `p > n`, `p ∤ 2b`, with `R = ∏_P p ≤ H^{1+δ}`, and exponents `e_p ≥ 1`,
the nonexceptional `G₂`-polynomials with `p^{e_p} ∣ Disc K_g` for all `p ∈ P` number
`≪ C^{|P|} H^m ∏_P p^{-max(2, e_p)} (1 + √(R/H))`.

The proof chooses a local weight at each prime (`choice_cover`), applies the finite sieve
(`sieve_choice`) in the coordinates of `G2Coord`, bounds the dual sums (`dual_NS`, `dual_Sq`) and
concludes with `numerics_core`.
-/

open Finset Polynomial Classical

namespace BTwisted

/-! ### Generic helpers -/

lemma pow_le_pow_of_pow_le {a b : ℝ} (ha : 0 ≤ a) (hb : 1 ≤ b) {k l c d : ℕ} (hk : k ≠ 0)
    (h : a ^ k ≤ b ^ l) (hcd : l * c ≤ d * k) : a ^ c ≤ b ^ d := by
  rw [← pow_le_pow_iff_left₀ (pow_nonneg ha c) (by positivity) hk, ← pow_mul, ← pow_mul,
    mul_comm c k, pow_mul]
  calc (a ^ k) ^ c ≤ (b ^ l) ^ c := pow_le_pow_left₀ (pow_nonneg ha k) h c
    _ = b ^ (l * c) := (pow_mul b l c).symm
    _ ≤ b ^ (d * k) := pow_le_pow_right₀ hb hcd

lemma ncard_le_of_finset {α : Type*} (S : Set α) (B : ℝ) (hB : 0 ≤ B)
    (h : ∀ F : Finset α, (↑F : Set α) ⊆ S → (F.card : ℝ) ≤ B) : (S.ncard : ℝ) ≤ B := by
  by_cases hS : S.Finite
  · have := h hS.toFinset (by simp)
    rwa [Set.ncard_eq_toFinset_card S hS]
  · rw [Set.Infinite.ncard hS]; simpa using hB

lemma abs_hom_polyLin_le {m : ℕ} (f : ℤ[X] →+ ℤ) (v : Fin m → ℤ) (M : ℝ)
    (hv : ∀ j, |(v j : ℝ)| ≤ M) :
    |((f (polyLin v) : ℤ) : ℝ)| ≤ (∑ j : Fin m, |((f (X ^ (j : ℕ)) : ℤ) : ℝ)|) * M := by
  have e : f (polyLin v) = ∑ j, v j * f (X ^ (j : ℕ)) := by
    simp only [polyLin, map_sum]
    apply sum_congr rfl
    intro j _
    rw [C_mul', map_zsmul, smul_eq_mul]
  rw [e]
  push_cast
  calc |∑ j : Fin m, (v j : ℝ) * (f (X ^ (j : ℕ)) : ℝ)|
      ≤ ∑ j : Fin m, |(v j : ℝ) * (f (X ^ (j : ℕ)) : ℝ)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin m, |((f (X ^ (j : ℕ)) : ℤ) : ℝ)| * M := by
        apply sum_le_sum
        intro j _
        rw [abs_mul, mul_comm]
        exact mul_le_mul_of_nonneg_left (hv j) (abs_nonneg _)
    _ = _ := by rw [sum_mul]

/-- The size constant of a coordinate map. -/
noncomputable def coordConst (m : ℕ) (f : Fin 4 → (ℤ[X] →+ ℤ)) : ℝ :=
  1 + ∑ k, ∑ j : Fin m, |((f k (X ^ (j : ℕ)) : ℤ) : ℝ)|

lemma one_le_coordConst (m : ℕ) (f : Fin 4 → (ℤ[X] →+ ℤ)) : 1 ≤ coordConst m f := by
  unfold coordConst
  have : 0 ≤ ∑ k, ∑ j : Fin m, |((f k (X ^ (j : ℕ)) : ℤ) : ℝ)| := by positivity
  linarith

lemma coordMap_bound {m : ℕ} (f : Fin 4 → (ℤ[X] →+ ℤ)) (v : Fin m → ℤ) (M : ℝ) (hM : 0 ≤ M)
    (hv : ∀ j, |(v j : ℝ)| ≤ M) (i : Fin m) :
    |((coordMap f v i : ℤ) : ℝ)| ≤ coordConst m f * M := by
  by_cases h : (i : ℕ) < 4
  · rw [coordMap_lt _ _ _ h]
    refine (abs_hom_polyLin_le _ v M hv).trans ?_
    apply mul_le_mul_of_nonneg_right _ hM
    unfold coordConst
    have := single_le_sum (f := fun k => ∑ j : Fin m, |((f k (X ^ (j : ℕ)) : ℤ) : ℝ)|)
      (fun k _ => by positivity) (mem_univ (⟨i, h⟩ : Fin 4))
    linarith
  · push_neg at h
    rw [coordMap_ge _ _ _ h]
    have := one_le_coordConst m f
    nlinarith [hv i]

lemma coordMap_int_injective {m : ℕ} (f : Fin 4 → (ℤ[X] →+ ℤ)) (fQ : Fin 4 → (ℚ[X] →+ ℚ))
    (hf : ∀ k P, fQ k (P.map (Int.castRingHom ℚ)) = Int.castRingHom ℚ (f k P))
    (hQ : Function.Injective (coordMap (m := m) fQ)) :
    Function.Injective (coordMap (m := m) f) := by
  intro v w hvw
  have h1 := coordMap_map (Int.castRingHom ℚ) f fQ hf v
  have h2 := coordMap_map (Int.castRingHom ℚ) f fQ hf w
  have h3 : coordMap fQ (fun i => Int.castRingHom ℚ (v i)) =
      coordMap fQ (fun i => Int.castRingHom ℚ (w i)) := by rw [h1, h2, hvw]
  have h4 := hQ h3
  funext i
  have := congrFun h4 i
  simpa using this

lemma prod_rpow_half_mul_sqrt (S : Finset ℕ) (hS : ∀ p ∈ S, 1 ≤ p) :
    (∏ p ∈ S, (p : ℝ) ^ (-(1 / 2 : ℝ))) * Real.sqrt ((∏ p ∈ S, p : ℕ) : ℝ) = 1 := by
  push_cast
  rw [Real.sqrt_prod _ (fun p _ => by positivity), ← prod_mul_distrib]
  apply prod_eq_one
  intro p hp
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hS p hp
  rw [Real.rpow_neg hp0.le, Real.sqrt_eq_rpow, inv_mul_cancel₀]
  exact (Real.rpow_pos_of_pos hp0 _).ne'

lemma sum_powerset_le (P : Finset ℕ) (hP : ∀ p ∈ P, 1 ≤ p) (D : Finset ℕ → ℝ) (Y : ℝ)
    (hY : 0 ≤ Y) (hD : ∀ ℓ ∈ P.powerset, D ℓ ≤ Real.sqrt ((∏ p ∈ P \ ℓ, p : ℕ) : ℝ) * Y) :
    ∑ ℓ ∈ P.powerset, (∏ p ∈ P \ ℓ, (p : ℝ) ^ (-(1 / 2 : ℝ))) * D ℓ ≤ 2 ^ P.card * Y := by
  calc ∑ ℓ ∈ P.powerset, (∏ p ∈ P \ ℓ, (p : ℝ) ^ (-(1 / 2 : ℝ))) * D ℓ
      ≤ ∑ ℓ ∈ P.powerset, Y := by
        apply sum_le_sum
        intro ℓ hℓ
        have hpos : 0 ≤ ∏ p ∈ P \ ℓ, (p : ℝ) ^ (-(1 / 2 : ℝ)) :=
          prod_nonneg fun p _ => by positivity
        calc (∏ p ∈ P \ ℓ, (p : ℝ) ^ (-(1 / 2 : ℝ))) * D ℓ
            ≤ (∏ p ∈ P \ ℓ, (p : ℝ) ^ (-(1 / 2 : ℝ))) *
              (Real.sqrt ((∏ p ∈ P \ ℓ, p : ℕ) : ℝ) * Y) :=
              mul_le_mul_of_nonneg_left (hD ℓ hℓ) hpos
          _ = Y := by
              rw [← mul_assoc, prod_rpow_half_mul_sqrt _ (fun p hp => hP p (mem_sdiff.1 hp).1),
                one_mul]
    _ = 2 ^ P.card * Y := by rw [sum_const, card_powerset, nsmul_eq_mul]; push_cast; ring

/-- Union bound over the local choices. -/
lemma card_le_choices {α : Type*} [DecidableEq α] (P : Finset ℕ) (F : Finset α)
    (Pred : (ℕ → Fin 5) → α → Prop) [∀ ch, DecidablePred (Pred ch)] (B : ℝ)
    (hcov : ∀ g ∈ F, ∃ c : P → Fin 5,
      Pred (fun p => if h : p ∈ P then c ⟨p, h⟩ else 0) g)
    (hB : ∀ c : P → Fin 5,
      ((F.filter (Pred (fun p => if h : p ∈ P then c ⟨p, h⟩ else 0))).card : ℝ) ≤ B) :
    (F.card : ℝ) ≤ 5 ^ P.card * B := by
  have hsub : F ⊆ (univ : Finset (P → Fin 5)).biUnion
      (fun c => F.filter (Pred (fun p => if h : p ∈ P then c ⟨p, h⟩ else 0))) := by
    intro g hg
    obtain ⟨c, hc⟩ := hcov g hg
    exact mem_biUnion.2 ⟨c, mem_univ _, mem_filter.2 ⟨hg, hc⟩⟩
  have h1 := (card_le_card hsub).trans card_biUnion_le
  have h2 : (F.card : ℝ) ≤ ∑ c : P → Fin 5,
      ((F.filter (Pred (fun p => if h : p ∈ P then c ⟨p, h⟩ else 0))).card : ℝ) := by
    exact_mod_cast h1
  refine h2.trans ?_
  calc ∑ c : P → Fin 5, ((F.filter (Pred (fun p => if h : p ∈ P then c ⟨p, h⟩ else 0))).card : ℝ)
      ≤ ∑ c : P → Fin 5, B := sum_le_sum fun c _ => hB c
    _ = 5 ^ P.card * B := by
        rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin,
          nsmul_eq_mul]
        push_cast; ring

/-! ### The chosen weights -/

lemma bhW_nonneg (n : ℕ) (mon : Bool) (p : ℕ) [Fact p.Prime] (k : ℕ)
    (v : Fin (mdim n mon) → ZMod p) : 0 ≤ bhW n mon p k v := by
  unfold bhW
  split_ifs with h
  · exact (Classical.choose_spec
      ((Classical.choose_spec (bhargava_weight n mon)).2 p h.1 k h.2)).1 v
  · simp

lemma wCh_nonneg' (n : ℕ) (mon : Bool) {p : ℕ} [Fact p.Prime] (j : Fin 5) (t : ℕ) (s : ZMod p)
    (v : Fin (mdim n mon) → ZMod p) : 0 ≤ wCh n mon j t s v := by
  unfold wCh
  split_ifs
  · exact bhW_nonneg n mon p t v
  · unfold wPt1
    refine add_nonneg (sum_nonneg fun b _ => divW_nonneg _ _ _ _) ?_
    split_ifs
    · exact le_refl _
    · exact wInf_nonneg _ _ _
  · exact divW_nonneg _ _ _ _

/-- The chosen local weights, as a family over all `p`. -/
noncomputable def wFam (n : ℕ) (mon : Bool) (ch : ℕ → Fin 5) (t : ℕ → ℕ) (s₀ : ∀ p, ZMod p)
    (p : ℕ) : (Fin (mdim n mon) → ZMod p) → ℝ :=
  if h : p.Prime then (haveI := Fact.mk h; wCh n mon (ch p) (t p) (s₀ p)) else fun _ => 0

lemma wFam_nonneg (n : ℕ) (mon : Bool) (ch : ℕ → Fin 5) (t : ℕ → ℕ) (s₀ : ∀ p, ZMod p) :
    ∀ p y, 0 ≤ wFam n mon ch t s₀ p y := by
  intro p y
  unfold wFam
  split_ifs with h
  · haveI := Fact.mk h; exact wCh_nonneg' n mon _ _ _ y
  · exact le_refl _

lemma wFam_eq (n : ℕ) (mon : Bool) (ch : ℕ → Fin 5) (t : ℕ → ℕ) (s₀ : ∀ p, ZMod p) {p : ℕ}
    [hp : Fact p.Prime] : wFam n mon ch t s₀ p = wCh n mon (ch p) (t p) (s₀ p) := by
  unfold wFam; rw [dif_pos hp.out]

lemma UFam_eq (n : ℕ) (mon : Bool) (ch : ℕ → Fin 5) (s₀ : ∀ p, ZMod p) {p : ℕ}
    [hp : Fact p.Prime] : UFam n mon ch s₀ p = UCh n mon (ch p) (s₀ p) := by
  unfold UFam; rw [dif_pos hp.out]

/-! ### The sieve applied to polynomials -/

theorem sieve_polys {n : ℕ} (hn : 4 ≤ n) {b : ℤ} (mon : Bool)
    (fZ : Fin 4 → (ℤ[X] →+ ℤ)) (fp : ∀ p : ℕ, Fin 4 → ((ZMod p)[X] →+ ZMod p))
    (hf : ∀ p k (Q : ℤ[X]),
      fp p k (Q.map (Int.castRingHom (ZMod p))) = Int.castRingHom (ZMod p) (fZ k Q))
    (hinj : Function.Injective (coordMap (m := mdim n mon) fZ))
    (K₀ : ℝ) (hK₀ : 1 ≤ K₀) (H : ℝ) (hH : 1 ≤ H)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ n < p) (t : ℕ → ℕ) (ht : ∀ p ∈ P, t p ≤ n)
    (ch : ℕ → Fin 5) (s₀ : ∀ p, ZMod p) (hadm : ∀ p ∈ P, (ch p).val ≠ 0 → t p = 2)
    (F : Finset ℤ[X])
    (hF : ∀ g ∈ F, g ∈ G2Sub n b H mon ∧ (∀ i, |(g.coeff i : ℝ)| ≤ K₀ * H) ∧
      ∀ p ∈ P, 1 ≤ wFam n mon ch t s₀ p (fun i => ((gvec (mdim n mon) g i : ℤ) : ZMod p)))
    (R : ℕ) [NeZero R] (hR : R = ∏ p ∈ P, p) (L : ℕ) (hL1 : 1 ≤ L)
    (hLlow : coordConst (mdim n mon) fZ * K₀ * H ≤ L)
    (hLup : (L : ℝ) ≤ 2 * coordConst (mdim n mon) fZ * K₀ * H) (Y : ℝ) (hY : 0 ≤ Y)
    (hD : ∀ ℓ ∈ P.powerset, dualSum R L (fun p => coordMap (fp p)) (UFam n mon ch s₀) ℓ ≤
      Real.sqrt ((∏ p ∈ P \ ℓ, p : ℕ) : ℝ) * Y) :
    (F.card : ℝ) ≤ 16 ^ (mdim n mon) * (2 * coordConst (mdim n mon) fZ * K₀) ^ (mdim n mon) *
      H ^ (mdim n mon) * (2 * (bhC n mon + 2)) ^ P.card * (∏ p ∈ P, (p : ℝ)⁻¹ ^ t p) * Y := by
  set m := mdim n mon with hm
  set Kc := coordConst m fZ with hKc
  set C := bhC n mon + 2 with hCdef
  have hC : 0 ≤ C := by have := bhC_pos n mon; linarith
  have hKc1 : 1 ≤ Kc := one_le_coordConst m fZ
  set T : Finset (Fin m → ℤ) := F.image (fun g => coordMap fZ (gvec m g)) with hTdef
  have hinjF : Set.InjOn (fun g => coordMap fZ (gvec m g)) ↑F := by
    intro g hg g' hg' h
    have h1 : gvec m g = gvec m g' := hinj h
    obtain ⟨⟨⟨hgn, -⟩, hmon⟩, -⟩ := hF g hg
    obtain ⟨⟨⟨hgn', -⟩, hmon'⟩, -⟩ := hF g' hg'
    calc g = polyOf n mon (gvec m g) := (polyOf_gvec hgn hmon).symm
      _ = polyOf n mon (gvec m g') := by rw [h1]
      _ = g' := polyOf_gvec hgn' hmon'
  have hcard : T.card = F.card := card_image_of_injOn hinjF
  have hT : ∀ x ∈ T, ∀ i, |x i| ≤ (L : ℤ) := by
    intro x hx i
    obtain ⟨g, hg, rfl⟩ := mem_image.1 hx
    have hb := coordMap_bound fZ (gvec m g) (K₀ * H) (by positivity)
      (fun j => (hF g hg).2.1 j) i
    have h2 : |((coordMap fZ (gvec m g) i : ℤ) : ℝ)| ≤ L := by
      refine hb.trans ?_
      rw [← mul_assoc]; exact hLlow
    rw [← Int.cast_abs] at h2
    exact_mod_cast h2
  have hWT : ∀ x ∈ T, ∀ p ∈ P, ∃ v, coordMap (fp p) v = (fun i => (x i : ZMod p)) ∧
      1 ≤ wFam n mon ch t s₀ p v := by
    intro x hx p hp
    obtain ⟨g, hg, rfl⟩ := mem_image.1 hx
    refine ⟨fun i => ((gvec m g i : ℤ) : ZMod p), ?_, (hF g hg).2.2 p hp⟩
    have := coordMap_map (Int.castRingHom (ZMod p)) fZ (fp p) (hf p) (gvec m g)
    simpa using this
  have hsc := sieve_choice P (fun p hp => (hP p hp).1) C hC t (wFam n mon ch t s₀)
    (wFam_nonneg n mon ch t s₀) (fun p => coordMap (fp p)) (UFam n mon ch s₀)
    (by
      intro p hp y
      obtain ⟨hpp, hpn⟩ := hP p hp
      haveI := Fact.mk hpp
      rw [wFam_eq, UFam_eq]
      exact fourier_wCh n mon hn hpn (ch p) (t p) (ht p hp) (hadm p hp) (s₀ p) y)
    T L hT hWT R hR
  have hsum := sum_powerset_le P (fun p hp => (hP p hp).1.one_lt.le)
    (fun ℓ => dualSum R L (fun p => coordMap (fp p)) (UFam n mon ch s₀) ℓ) Y hY hD
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL1
  have hPi : 0 ≤ ∏ p ∈ P, (p : ℝ)⁻¹ ^ t p := prod_nonneg fun p _ => by positivity
  have hCP : 0 ≤ C ^ P.card := pow_nonneg hC _
  have key : (F.card : ℝ) * (L : ℝ) ^ m ≤
      (16 ^ m * (L : ℝ) ^ m * C ^ P.card * (∏ p ∈ P, (p : ℝ)⁻¹ ^ t p) * (2 ^ P.card * Y)) *
        (L : ℝ) ^ m := by
    rw [← hcard]
    refine hsc.trans ?_
    have e : (16 * (L : ℝ) ^ 2) ^ m = 16 ^ m * (L : ℝ) ^ m * (L : ℝ) ^ m := by
      ring
    rw [e]
    have h0 : 0 ≤ 16 ^ m * (L : ℝ) ^ m * (L : ℝ) ^ m * C ^ P.card *
        (∏ p ∈ P, (p : ℝ)⁻¹ ^ t p) := by positivity
    calc 16 ^ m * (L : ℝ) ^ m * (L : ℝ) ^ m * C ^ P.card * (∏ p ∈ P, (p : ℝ)⁻¹ ^ t p) *
          ∑ ℓ ∈ P.powerset, (∏ p ∈ P \ ℓ, (p : ℝ) ^ (-(1 / 2 : ℝ))) *
            dualSum R L (fun p => coordMap (fp p)) (UFam n mon ch s₀) ℓ
        ≤ 16 ^ m * (L : ℝ) ^ m * (L : ℝ) ^ m * C ^ P.card * (∏ p ∈ P, (p : ℝ)⁻¹ ^ t p) *
          (2 ^ P.card * Y) := mul_le_mul_of_nonneg_left hsum h0
      _ = _ := by ring
  have k2 := le_of_mul_le_mul_right key (pow_pos hLpos m)
  refine k2.trans ?_
  have hLm : (L : ℝ) ^ m ≤ (2 * Kc * K₀) ^ m * H ^ m := by
    rw [← mul_pow]; exact pow_le_pow_left₀ hLpos.le hLup m
  have hrest : 0 ≤ C ^ P.card * (∏ p ∈ P, (p : ℝ)⁻¹ ^ t p) * (2 ^ P.card * Y) := by positivity
  calc 16 ^ m * (L : ℝ) ^ m * C ^ P.card * (∏ p ∈ P, (p : ℝ)⁻¹ ^ t p) * (2 ^ P.card * Y)
      = 16 ^ m * (L : ℝ) ^ m * (C ^ P.card * (∏ p ∈ P, (p : ℝ)⁻¹ ^ t p) * (2 ^ P.card * Y)) := by
        ring
    _ ≤ 16 ^ m * ((2 * Kc * K₀) ^ m * H ^ m) *
          (C ^ P.card * (∏ p ∈ P, (p : ℝ)⁻¹ ^ t p) * (2 ^ P.card * Y)) := by gcongr
    _ = _ := by rw [mul_pow 2 C]; ring

/-! ### Numerical consequences of `R ≤ H^{1+δ}` -/

lemma R_facts {n m : ℕ} (hn : 4 ≤ n) (hm1 : 1 ≤ m) (hmn : m ≤ n + 1) {R H : ℝ} (hR0 : 0 ≤ R) (hH : 1 ≤ H)
    (h : R ^ (24 * n) ≤ H ^ (24 * n + 1)) :
    R ^ 4 ≤ H ^ 5 ∧ R ^ 7 ≤ H ^ 8 ∧ R ≤ H ^ 2 ∧ R ^ (2 * m - 1) ≤ H ^ (2 * m) ∧
      R ^ 24 ≤ H ^ 25 := by
  have hk : 24 * n ≠ 0 := by omega
  refine ⟨pow_le_pow_of_pow_le hR0 hH hk h (by omega),
    pow_le_pow_of_pow_le hR0 hH hk h (by omega),
    by simpa using pow_le_pow_of_pow_le (c := 1) (d := 2) hR0 hH hk h (by omega),
    pow_le_pow_of_pow_le hR0 hH hk h ?_,
    pow_le_pow_of_pow_le hR0 hH hk h (by omega)⟩
  have ha : 2 * m - 1 ≤ 24 * n := by omega
  have h2m : 2 * m = (2 * m - 1) + 1 := by omega
  set a := 2 * m - 1
  rw [h2m]
  calc (24 * n + 1) * a = 24 * n * a + a := by ring
    _ ≤ 24 * n * a + 24 * n := by omega
    _ = (a + 1) * (24 * n) := by ring

lemma prod_filter_le_prod (ℓ : Finset ℕ) (hℓ : ∀ p ∈ ℓ, p.Prime) (pr : ℕ → Prop)
    [DecidablePred pr] : ∏ p ∈ ℓ.filter pr, p ≤ ∏ p ∈ ℓ, p :=
  Finset.prod_le_prod_of_subset_of_one_le' (filter_subset _ _)
    (fun p hp _ => (hℓ p hp).one_lt.le)

lemma prod_filter_mono (ℓ : Finset ℕ) (hℓ : ∀ p ∈ ℓ, p.Prime) (pr pr' : ℕ → Prop)
    [DecidablePred pr] [DecidablePred pr'] (h : ∀ p, pr p → pr' p) :
    ∏ p ∈ ℓ.filter pr, p ≤ ∏ p ∈ ℓ.filter pr', p :=
  Finset.prod_le_prod_of_subset_of_one_le'
    (fun p hp => mem_filter.2 ⟨(mem_filter.1 hp).1, h p (mem_filter.1 hp).2⟩)
    (fun p hp _ => (hℓ p (mem_filter.1 hp).1).one_lt.le)

/-- The dual-sum bound for nonsquare `b`, in the form used by `sieve_polys`. -/
theorem dual_bound_NS {n : ℕ} (hn : 4 ≤ n) (mon : Bool) {b : ℤ} (hbsq : ¬ IsSquare b) :
    ∃ Cn : ℝ, 0 < Cn ∧ ∀ (H : ℝ), 1 ≤ H → ∀ (P : Finset ℕ),
      (∀ p ∈ P, p.Prime ∧ n < p ∧ ¬ (p : ℤ) ∣ b) →
      ∀ (R : ℕ) [NeZero R], R = ∏ p ∈ P, p → (R : ℝ) ^ (24 * n) ≤ H ^ (24 * n + 1) →
      ∀ (L : ℕ), 1 ≤ L → H ≤ L → ∀ (ch : ℕ → Fin 5) (s₀ : ∀ p, ZMod p),
      (∀ p ∈ P, (ch p).val ≠ 0 → s₀ p ^ 2 = (b : ZMod p)) →
      ∀ ℓ ∈ P.powerset, dualSum R L (PhiNS n mon b) (UFam n mon ch s₀) ℓ ≤
        Real.sqrt ((∏ p ∈ P \ ℓ, p : ℕ) : ℝ) * (Cn * (1 + Real.sqrt (R / H))) := by
  have hm4 : 4 ≤ mdim n mon := by unfold mdim; split_ifs <;> omega
  have hmn : mdim n mon ≤ n + 1 := by unfold mdim; split_ifs <;> omega
  set Kn : ℝ := 2 * (1 + 4 * (b.natAbs : ℝ)) with hKn
  have hKn1 : 1 ≤ Kn := by
    rw [hKn]
    have : (0 : ℝ) ≤ b.natAbs := by positivity
    linarith
  obtain ⟨Cn, hCn, hnum⟩ := numerics_core (mdim n mon) hm4 Kn hKn1
  refine ⟨Cn, hCn, ?_⟩
  intro H hH P hP R _ hR hRH L hL1 hHL ch s₀ hadm ℓ hℓ
  have hℓP : ℓ ⊆ P := mem_powerset.1 hℓ
  have hprimeP : ∀ p ∈ P, p.Prime := fun p hp => (hP p hp).1
  have hprime : ∀ p ∈ ℓ, p.Prime := fun p hp => hprimeP p (hℓP hp)
  set q : ℝ := ((∏ p ∈ P \ ℓ, p : ℕ) : ℝ) with hqdef
  set ℓr : ℝ := ((∏ p ∈ ℓ, p : ℕ) : ℝ) with hℓrdef
  have hq : (R : ℝ) = q * ℓr := by
    rw [hqdef, hℓrdef, hR]; exact_mod_cast (prod_sdiff hℓP).symm
  have hd := dual_NS (mon := mon) hn hbsq ch s₀ ℓ
    (fun p hp => ⟨hprime p hp, by have := (hP p (hℓP hp)).2.1; omega, (hP p (hℓP hp)).2.2⟩)
    (fun p hp => hadm p (hℓP hp)) R (fun p hp => hR ▸ dvd_prod_of_mem _ (hℓP hp)) L hL1 q hq Kn
    le_rfl
  refine hd.trans ?_
  set ℓ₁ : ℕ := ∏ p ∈ ℓ.filter (fun p => (ch p).val ≠ 0), p with hℓ₁
  set ℓ₂ : ℕ := ∏ p ∈ ℓ.filter (fun p => 3 ≤ (ch p).val), p with hℓ₂
  have hR0 : (0 : ℝ) ≤ R := by positivity
  obtain ⟨hR4, hR7, hR2, hRm, -⟩ := R_facts (m := mdim n mon) hn (by omega) hmn hR0 hH hRH
  have hq1 : 1 ≤ q := by
    rw [hqdef]; exact_mod_cast prod_primes_pos _ (fun p hp => hprimeP p (mem_sdiff.1 hp).1)
  have hℓ1 : 1 ≤ ℓr := by rw [hℓrdef]; exact_mod_cast prod_primes_pos _ hprime
  have hℓ₁1 : (1 : ℝ) ≤ ℓ₁ := by
    exact_mod_cast prod_primes_pos _ (fun p hp => hprime p (mem_filter.1 hp).1)
  have hℓ₂1 : (1 : ℝ) ≤ ℓ₂ := by
    exact_mod_cast prod_primes_pos _ (fun p hp => hprime p (mem_filter.1 hp).1)
  have hℓ₁ℓ : (ℓ₁ : ℝ) ≤ ℓr := by
    rw [hℓrdef]; exact_mod_cast prod_filter_le_prod ℓ hprime _
  have hℓ₂ℓ₁ : (ℓ₂ : ℝ) ≤ ℓ₁ := by
    exact_mod_cast prod_filter_mono ℓ hprime _ _ (fun p hp => by omega)
  have hℓR : ℓr ≤ R := by rw [hq]; nlinarith
  have hsq1 : Real.sqrt ℓ₁ ≤ H := by
    calc Real.sqrt ℓ₁ ≤ Real.sqrt (H ^ 2) := Real.sqrt_le_sqrt (by linarith)
      _ = H := Real.sqrt_sq (by linarith)
  have hsq2 : Real.sqrt ℓ₂ ≤ Real.sqrt R := Real.sqrt_le_sqrt (by linarith)
  have hR3 : (R : ℝ) ^ 3 * Real.sqrt R ≤ H ^ 4 := by
    rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero, mul_pow,
      Real.sq_sqrt hR0, ← pow_mul, ← pow_succ, ← pow_mul]
    exact hR7
  have hH0 : (0 : ℝ) < H := by linarith
  have hnum' := hnum H q ℓr L (Real.sqrt ℓ₁) (Real.sqrt ℓ₁) (Real.sqrt ℓ₂) (Real.sqrt ℓ₂) hH hq1
    hℓ1 hHL (Real.one_le_sqrt.2 hℓ₁1) (Real.one_le_sqrt.2 hℓ₁1) (Real.one_le_sqrt.2 hℓ₂1)
    (Real.one_le_sqrt.2 hℓ₂1)
    (by rw [Real.mul_self_sqrt (by linarith)]; exact hℓ₁ℓ)
    (Real.sqrt_le_sqrt hℓ₂ℓ₁) (Real.sqrt_le_sqrt hℓ₂ℓ₁)
    (by nlinarith) (by nlinarith)
    (by
      rw [← hq]
      calc (R : ℝ) ^ 3 * Real.sqrt ℓ₂ ≤ R ^ 3 * Real.sqrt R := by gcongr
        _ ≤ H ^ 4 := hR3
        _ ≤ Kn * H ^ 4 := by nlinarith [pow_pos hH0 4])
    (by
      rw [← hq]
      calc (R : ℝ) ^ 3 * Real.sqrt ℓ₂ ≤ R ^ 3 * Real.sqrt R := by gcongr
        _ ≤ H ^ 4 := hR3
        _ ≤ Kn * H ^ 4 := by nlinarith [pow_pos hH0 4])
    (by rw [← hq]; exact hR4) (by rw [← hq]; exact hRm)
  refine hnum'.trans (le_of_eq ?_)
  rw [← hq]; ring

/-! ### Facts about `G₂`-polynomials -/

lemma coeff_bound_G2 (n : ℕ) {b : ℤ} (hb : b ≠ 0) :
    ∃ K₀ : ℝ, 1 ≤ K₀ ∧ ∀ (H : ℝ) (mon : Bool) (g : ℤ[X]), g ∈ G2Sub n b H mon →
      ∀ i, |(g.coeff i : ℝ)| ≤ K₀ * H := by
  obtain ⟨K, hK, h⟩ := exists_coeff_bound' n hb
  refine ⟨K, hK, fun H mon g hg i => ?_⟩
  obtain ⟨⟨hgn, hht, -⟩, -⟩ := hg
  exact (h g hgn.le i).trans (mul_le_mul_of_nonneg_left hht (by linarith))

lemma fdisc_rootField_ne_zero {n : ℕ} (hn : 2 ≤ n) {b : ℤ} {H : ℝ} {mon : Bool} {g : ℤ[X]}
    (hg : g ∈ G2Sub n b H mon) : fdisc (rootField g) ≠ 0 := by
  obtain ⟨⟨hgn, -, hS, -, -⟩, -⟩ := hg
  exact fdisc_ne_zero (isSnField_rootField hn hgn hS).finiteDimensional

lemma le_val_of_dvd {p : ℕ} [Fact p.Prime] {e : ℕ} {D : ℤ} (hD : D ≠ 0)
    (h : (p : ℤ) ^ e ∣ D) : e ≤ padicValInt p D := by
  rcases (padicValInt_dvd_iff e D).1 h with h0 | h
  · exact absurd h0 hD
  · exact h

lemma bound_nonneg (a k c d h π x : ℝ) (ha : 0 ≤ a) (hk : 0 ≤ k) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hh : 0 ≤ h) (hπ : 0 ≤ π) (hx : 0 ≤ x) : 0 ≤ a * k * h * d * π * (c * x) := by
  have := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg ha hk) hh) hd) hπ
  exact mul_nonneg this (mul_nonneg hc hx)

/-! ### Lemma 4.5, nonsquare `b` -/

theorem small_radical_NS {n : ℕ} (hn : 4 ≤ n) {b : ℤ} (hb : b ≠ 0) (hbsq : ¬ IsSquare b)
    (mon : Bool) :
    ∃ A₀ : ℝ, 0 < A₀ ∧ ∀ (H : ℝ), 1 ≤ H → ∀ (P : Finset ℕ) (e : ℕ → ℕ),
      (∀ p ∈ P, p.Prime ∧ n < p ∧ ¬ (p : ℤ) ∣ b ∧ 1 ≤ e p) →
      ((∏ p ∈ P, p : ℕ) : ℝ) ^ (24 * n) ≤ H ^ (24 * n + 1) →
      ∀ F : Finset ℤ[X], (∀ g ∈ F, g ∈ G2Sub n b H mon ∧
        ∀ p ∈ P, (p : ℤ) ^ e p ∣ fdisc (rootField g)) →
      (F.card : ℝ) ≤ A₀ * (10 * (bhC n mon + 2)) ^ P.card * H ^ (mdim n mon) *
        (∏ p ∈ P, (p : ℝ)⁻¹ ^ max 2 (e p)) *
        (1 + Real.sqrt (((∏ p ∈ P, p : ℕ) : ℝ) / H)) := by
  have hm4 : 4 ≤ mdim n mon := by unfold mdim; split_ifs <;> omega
  obtain ⟨K₀, hK₀, hcoef⟩ := coeff_bound_G2 n hb
  obtain ⟨Cn, hCn, hDn⟩ := dual_bound_NS hn mon hbsq
  have hKc := one_le_coordConst (mdim n mon) (fNS n b)
  set Kc := coordConst (mdim n mon) (fNS n b) with hKcdef
  have hC0 : 0 < bhC n mon + 2 := by have := bhC_pos n mon; linarith
  have hKK : 1 ≤ Kc * K₀ := one_le_mul_of_one_le_of_one_le hKc hK₀
  refine ⟨16 ^ (mdim n mon) * (2 * Kc * K₀) ^ (mdim n mon) * Cn, by
    have : 0 < 2 * Kc * K₀ := by nlinarith
    positivity, ?_⟩
  intro H hH P e hP hRH F hF
  have hinj : Function.Injective (coordMap (m := mdim n mon) (fNS n b)) :=
    coordMap_int_injective (fNS n b) (fNS n (b : ℚ)) (fun k Q => fNS_map (Int.castRingHom ℚ) n b k Q)
      (coordMap_fNS_injective n (by omega) (b : ℚ) two_ne_zero (Int.cast_ne_zero.2 hb) hm4)
  have hfp : ∀ (p : ℕ) (k : Fin 4) (Q : ℤ[X]),
      fNS n (b : ZMod p) k (Q.map (Int.castRingHom (ZMod p))) =
        Int.castRingHom (ZMod p) (fNS n b k Q) := by
    intro p k Q
    have := fNS_map (Int.castRingHom (ZMod p)) n b k Q
    simp only [eq_intCast] at this ⊢
    exact this
  set R : ℕ := ∏ p ∈ P, p with hR
  have hR1 : 1 ≤ R := prod_primes_pos P (fun p hp => (hP p hp).1)
  haveI : NeZero R := ⟨by omega⟩
  set t : ℕ → ℕ := fun p => max 2 (e p) with ht
  set s₀ : ∀ p, ZMod p :=
    fun p => if h : ∃ s : ZMod p, s ^ 2 = (b : ZMod p) then h.choose else 0 with hs₀def
  have hs₀ : ∀ p, (∃ s : ZMod p, s ^ 2 = (b : ZMod p)) → s₀ p ^ 2 = (b : ZMod p) := by
    intro p h; simp only [hs₀def, dif_pos h]; exact h.choose_spec
  set X := 1 + Real.sqrt ((R : ℝ) / H) with hX
  have hX0 : 0 ≤ X := by positivity
  set B : ℝ := 16 ^ (mdim n mon) * (2 * Kc * K₀) ^ (mdim n mon) * H ^ (mdim n mon) *
    (2 * (bhC n mon + 2)) ^ P.card * (∏ p ∈ P, (p : ℝ)⁻¹ ^ t p) * (Cn * X) with hBdef
  have hB0 : 0 ≤ B := bound_nonneg _ _ _ _ _ _ _ (by positivity)
    (pow_nonneg (by nlinarith) _) hCn.le (by positivity) (by positivity)
    (prod_nonneg fun p _ => by positivity) hX0
  set Pred : (ℕ → Fin 5) → ℤ[X] → Prop := fun ch g => ∀ p ∈ P,
    1 ≤ wFam n mon ch t s₀ p (fun i => ((gvec (mdim n mon) g i : ℤ) : ZMod p)) ∧
      ((ch p).val ≠ 0 → t p = 2 ∧ s₀ p ^ 2 = (b : ZMod p)) with hPred
  have hcov : ∀ g ∈ F, ∃ c : P → Fin 5,
      Pred (fun p => if h : p ∈ P then c ⟨p, h⟩ else 0) g := by
    intro g hg
    obtain ⟨hgG, hgD⟩ := hF g hg
    have hD0 := fdisc_rootField_ne_zero (by omega) hgG
    have hex : ∀ p : P, ∃ j : Fin 5,
        (haveI := Fact.mk (hP p p.2).1;
          1 ≤ wCh n mon j (t p) (s₀ p) (fun i => ((gvec (mdim n mon) g i : ℤ) : ZMod p))) ∧
        (j.val ≠ 0 → t p = 2 ∧ s₀ p ^ 2 = (b : ZMod p)) := by
      intro ⟨p, hp⟩
      obtain ⟨hpp, hpn, hpb, he1⟩ := hP p hp
      haveI := Fact.mk hpp
      exact choice_cover hn hgG hpn (by omega) (e p) he1 (le_val_of_dvd hD0 (hgD p hp)) (s₀ p)
        (hs₀ p)
    choose c hc using hex
    refine ⟨c, fun p hp => ?_⟩
    haveI := Fact.mk (hP p hp).1
    rw [wFam_eq]
    simp only [dif_pos hp]
    exact hc ⟨p, hp⟩
  have hBc : ∀ c : P → Fin 5,
      ((F.filter (Pred (fun p => if h : p ∈ P then c ⟨p, h⟩ else 0))).card : ℝ) ≤ B := by
    intro c
    set ch : ℕ → Fin 5 := fun p => if h : p ∈ P then c ⟨p, h⟩ else 0 with hch
    set F' := F.filter (Pred ch) with hF'def
    by_cases hF' : F'.Nonempty
    swap
    · rw [not_nonempty_iff_eq_empty.1 hF']; simpa using hB0
    obtain ⟨g₀, hg₀⟩ := hF'
    have hg₀' := mem_filter.1 hg₀
    have hadm : ∀ p ∈ P, (ch p).val ≠ 0 → t p = 2 ∧ s₀ p ^ 2 = (b : ZMod p) :=
      fun p hp => (hg₀'.2 p hp).2
    have htn : ∀ p ∈ P, t p ≤ n := by
      intro p hp
      obtain ⟨hpp, hpn, -, -⟩ := hP p hp
      haveI := Fact.mk hpp
      have hgG := (hF g₀ hg₀'.1).1
      have h1 := val_fdisc_le (by omega) hgG hpp hpn
      have h2 := le_val_of_dvd (fdisc_rootField_ne_zero (by omega) hgG) ((hF g₀ hg₀'.1).2 p hp)
      simp only [ht]; omega
    set L : ℕ := ⌈Kc * K₀ * H⌉₊ with hLdef
    have hLlow : Kc * K₀ * H ≤ L := Nat.le_ceil _
    have hHL : H ≤ L := le_trans (by nlinarith) hLlow
    have hL1 : 1 ≤ L := by exact_mod_cast (show (1 : ℝ) ≤ L by linarith)
    have hLup : (L : ℝ) ≤ 2 * Kc * K₀ * H := by
      have := Nat.ceil_lt_add_one (show 0 ≤ Kc * K₀ * H by positivity)
      nlinarith
    exact sieve_polys hn mon (fNS n b) (fun p => fNS n (b : ZMod p))
      hfp hinj K₀ hK₀ H hH P
      (fun p hp => ⟨(hP p hp).1, (hP p hp).2.1⟩) t htn ch s₀ (fun p hp h => (hadm p hp h).1) F'
      (fun g hg => ⟨(hF g (mem_filter.1 hg).1).1, hcoef H mon g (hF g (mem_filter.1 hg).1).1,
        fun p hp => ((mem_filter.1 hg).2 p hp).1⟩)
      R hR L hL1 hLlow hLup (Cn * X) (mul_nonneg hCn.le hX0)
      (hDn H hH P (fun p hp => ⟨(hP p hp).1, (hP p hp).2.1, (hP p hp).2.2.1⟩) R hR hRH L hL1 hHL
        ch s₀ (fun p hp h => (hadm p hp h).2))
  refine (card_le_choices P F Pred B hcov hBc).trans (le_of_eq ?_)
  rw [hBdef, show (10 * (bhC n mon + 2)) = 5 * (2 * (bhC n mon + 2)) by ring,
    mul_pow (5 : ℝ) (2 * (bhC n mon + 2)) P.card]
  simp only [ht]
  ring

/-! ### Square `b`: marked roots and the values `g(±2r)` -/

lemma wCh_dvd {p : ℕ} [Fact p.Prime] {n : ℕ} {mon : Bool} (j : Fin 5) (hj : j.val ≠ 0)
    (t : ℕ) (s : ZMod p) (v : Fin (mdim n mon) → ZMod p) (h : 1 ≤ wCh n mon j t s v) :
    (X - C (2 * chSign j s)) ∣ polyOf n mon v ∧
      (3 ≤ j.val → (X - C (2 * chSign j s)) ^ 2 ∣ polyOf n mon v) := by
  unfold wCh at h
  rw [if_neg hj] at h
  set c := 2 * chSign j s
  by_cases h2 : j.val ≤ 2
  · rw [if_pos h2] at h
    refine ⟨?_, fun h3 => by omega⟩
    by_contra hnd
    have h0 : wPt1 n mon c v = 0 := by
      unfold wPt1
      have hs : ∑ b : ZMod p, divW n mon ((X - C c) * (X - C b) ^ 2) v = 0 := by
        apply sum_eq_zero
        intro b' _
        unfold divW
        rw [if_neg]
        exact fun hd => hnd (dvd_trans (dvd_mul_right _ _) hd)
      rw [hs, zero_add]
      split_ifs with hmon
      · rfl
      · have hm : mon = false := by simpa using hmon
        subst hm
        unfold wInf
        rw [if_neg]
        exact fun hd => hnd hd.1
    linarith
  · rw [if_neg h2] at h
    have hd : (X - C c) ^ 2 ∣ polyOf n mon v := by
      by_contra hnd
      unfold wPt2 divW at h
      rw [if_neg hnd] at h
      linarith
    exact ⟨dvd_trans (dvd_pow_self _ two_ne_zero) hd, fun _ => hd⟩

lemma int_dvd_eval {p : ℕ} [Fact p.Prime] (g : ℤ[X]) (c : ℤ)
    (h : (X - C (c : ZMod p)) ∣ g.map (Int.castRingHom (ZMod p))) : (p : ℤ) ∣ g.eval c := by
  have h1 := (dvd_iff_isRoot).1 h
  rw [IsRoot, eval_intCast_map] at h1
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (by simpa using h1)

lemma int_dvd_eval_deriv {p : ℕ} [Fact p.Prime] (g : ℤ[X]) (c : ℤ)
    (h : (X - C (c : ZMod p)) ^ 2 ∣ g.map (Int.castRingHom (ZMod p))) :
    (p : ℤ) ∣ g.derivative.eval c := by
  obtain ⟨Q, hQ⟩ := h
  have h1 : (g.map (Int.castRingHom (ZMod p))).derivative.eval (c : ZMod p) = 0 := by
    rw [hQ]
    simp [derivative_mul, derivative_pow]
  rw [derivative_map, eval_intCast_map] at h1
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (by simpa using h1)

lemma abs_eval_le {g : ℤ[X]} {n : ℕ} (hg : g.natDegree ≤ n) (c : ℤ) (M : ℝ)
    (hM : ∀ i, |(g.coeff i : ℝ)| ≤ M) :
    |((g.eval c : ℤ) : ℝ)| ≤ (∑ i ∈ range (n + 1), |(c : ℝ)| ^ i) * M := by
  rw [eval_eq_sum_range' (n := n + 1) (by omega)]
  push_cast
  calc |∑ i ∈ range (n + 1), (g.coeff i : ℝ) * (c : ℝ) ^ i|
      ≤ ∑ i ∈ range (n + 1), |(g.coeff i : ℝ) * (c : ℝ) ^ i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ range (n + 1), |(c : ℝ)| ^ i * M := by
        apply sum_le_sum
        intro i _
        rw [abs_mul, abs_pow, mul_comm]
        exact mul_le_mul_of_nonneg_left (hM i) (by positivity)
    _ = _ := by rw [sum_mul]

lemma eval_ne_zero_of_G2Sub {n : ℕ} (hn : 2 ≤ n) {b : ℤ} {H : ℝ} {mon : Bool} {g : ℤ[X]}
    (hg : g ∈ G2Sub n b H mon) (c : ℤ) : g.eval c ≠ 0 := by
  obtain ⟨⟨hgn, -, hS, -, -⟩, -⟩ := hg
  have hdegQ : (toQ g).natDegree = n := by
    rw [← hgn]; exact natDegree_map_eq_of_injective (RingHom.injective_int _) _
  have hirr : Irreducible (toQ g) :=
    irreducible_of_card_gal (by rw [hdegQ]; omega) (by rw [hdegQ]; exact hS)
  intro h0
  have hroot : (toQ g).IsRoot (c : ℚ) := by
    rw [IsRoot, toQ, eval_intCast_map]
    simp [h0]
  have h1 := degree_eq_one_of_irreducible_of_root hirr hroot
  rw [degree_eq_natDegree hirr.ne_zero, hdegQ] at h1
  have : n = 1 := by exact_mod_cast h1
  omega

lemma afree_two_imp {j : Fin 5} (h : afree j 2) : afree j 0 := by unfold afree at *; omega
lemma afree_three_imp {j : Fin 5} (h : afree j 3) : afree j 1 := by unfold afree at *; omega
lemma afree_zero_one {j : Fin 5} (h0 : afree j 0) (h1 : afree j 1) : False := by
  unfold afree at *; omega

/-- The dual-sum bound for `b = r²`, given the size bounds on the marked-root products. -/
theorem dual_bound_Sq {n : ℕ} (hn : 4 ≤ n) (mon : Bool) (r : ℤ) (Ke : ℝ) (hKe : 1 ≤ Ke) :
    ∃ Cn : ℝ, 0 < Cn ∧ ∀ (H : ℝ), 1 ≤ H → ∀ (P : Finset ℕ),
      (∀ p ∈ P, p.Prime ∧ n < p ∧ ¬ (p : ℤ) ∣ r) →
      ∀ (R : ℕ) [NeZero R], R = ∏ p ∈ P, p → (R : ℝ) ^ (24 * n) ≤ H ^ (24 * n + 1) →
      ∀ (L : ℕ), 1 ≤ L → H ≤ L → ∀ (ch : ℕ → Fin 5),
      ((∏ p ∈ P.filter (fun p => afree (ch p) 0), p : ℕ) : ℝ) ≤ Ke * H →
      ((∏ p ∈ P.filter (fun p => afree (ch p) 1), p : ℕ) : ℝ) ≤ Ke * H →
      ((∏ p ∈ P.filter (fun p => afree (ch p) 2), p : ℕ) : ℝ) ^ 8 ≤ H ^ 7 →
      ((∏ p ∈ P.filter (fun p => afree (ch p) 3), p : ℕ) : ℝ) ^ 8 ≤ H ^ 7 →
      ∀ ℓ ∈ P.powerset,
        dualSum R L (PhiSq n mon r) (UFam n mon ch (fun p => (r : ZMod p))) ℓ ≤
          Real.sqrt ((∏ p ∈ P \ ℓ, p : ℕ) : ℝ) * (Cn * (1 + Real.sqrt (R / H))) := by
  have hm4 : 4 ≤ mdim n mon := by unfold mdim; split_ifs <;> omega
  have hmn : mdim n mon ≤ n + 1 := by unfold mdim; split_ifs <;> omega
  obtain ⟨Cn, hCn, hnum⟩ := numerics_core (mdim n mon) hm4 Ke hKe
  refine ⟨Cn, hCn, ?_⟩
  intro H hH P hP R _ hR hRH L hL1 hHL ch hA0 hA1 hB2 hB3 ℓ hℓ
  have hℓP : ℓ ⊆ P := mem_powerset.1 hℓ
  have hprimeP : ∀ p ∈ P, p.Prime := fun p hp => (hP p hp).1
  have hprime : ∀ p ∈ ℓ, p.Prime := fun p hp => hprimeP p (hℓP hp)
  set q : ℝ := ((∏ p ∈ P \ ℓ, p : ℕ) : ℝ) with hqdef
  set ℓr : ℝ := ((∏ p ∈ ℓ, p : ℕ) : ℝ) with hℓrdef
  have hq : (R : ℝ) = q * ℓr := by
    rw [hqdef, hℓrdef, hR]; exact_mod_cast (prod_sdiff hℓP).symm
  have hd := dual_Sq (mon := mon) hn ch ℓ
    (fun p hp => ⟨hprime p hp, by have := (hP p (hℓP hp)).2.1; omega, (hP p (hℓP hp)).2.2⟩)
    R (fun p hp => hR ▸ dvd_prod_of_mem _ (hℓP hp)) L hL1 q hq Ke hKe
  refine hd.trans ?_
  have hsub : ∀ k, ((∏ p ∈ ℓ.filter (fun p => afree (ch p) k), p : ℕ) : ℝ) ≤
      ((∏ p ∈ P.filter (fun p => afree (ch p) k), p : ℕ) : ℝ) := by
    intro k
    exact_mod_cast Finset.prod_le_prod_of_subset_of_one_le' (filter_subset_filter _ hℓP)
      (fun p hp _ => (hprimeP p (mem_filter.1 hp).1).one_lt.le)
  have hone : ∀ k, (1 : ℝ) ≤ ((∏ p ∈ ℓ.filter (fun p => afree (ch p) k), p : ℕ) : ℝ) := by
    intro k
    exact_mod_cast prod_primes_pos _ (fun p hp => hprime p (mem_filter.1 hp).1)
  set a0 : ℝ := ((∏ p ∈ ℓ.filter (fun p => afree (ch p) 0), p : ℕ) : ℝ) with ha0
  set a1 : ℝ := ((∏ p ∈ ℓ.filter (fun p => afree (ch p) 1), p : ℕ) : ℝ) with ha1
  set a2 : ℝ := ((∏ p ∈ ℓ.filter (fun p => afree (ch p) 2), p : ℕ) : ℝ) with ha2
  set a3 : ℝ := ((∏ p ∈ ℓ.filter (fun p => afree (ch p) 3), p : ℕ) : ℝ) with ha3
  have hR0 : (0 : ℝ) ≤ R := by positivity
  obtain ⟨hR4, -, -, hRm, hR24⟩ := R_facts (m := mdim n mon) hn (by omega) hmn hR0 hH hRH
  have hq1 : 1 ≤ q := by
    rw [hqdef]; exact_mod_cast prod_primes_pos _ (fun p hp => hprimeP p (mem_sdiff.1 hp).1)
  have hℓ1 : 1 ≤ ℓr := by rw [hℓrdef]; exact_mod_cast prod_primes_pos _ hprime
  have haa : a0 * a1 ≤ ℓr := by
    rw [ha0, ha1, hℓrdef]
    have hdisj : Disjoint (ℓ.filter (fun p => afree (ch p) 0)) (ℓ.filter (fun p => afree (ch p) 1)) :=
      disjoint_filter.2 (fun p _ h0 h1 => afree_zero_one h0 h1)
    rw [← Nat.cast_mul, ← prod_union hdisj]
    exact_mod_cast Finset.prod_le_prod_of_subset_of_one_le'
      (union_subset (filter_subset _ _) (filter_subset _ _))
      (fun p hp _ => (hprime p hp).one_lt.le)
  have h20 : a2 ≤ a0 := by
    rw [ha0, ha2]; exact_mod_cast prod_filter_mono ℓ hprime _ _ (fun p h => afree_two_imp h)
  have h31 : a3 ≤ a1 := by
    rw [ha1, ha3]; exact_mod_cast prod_filter_mono ℓ hprime _ _ (fun p h => afree_three_imp h)
  have hH0 : (0 : ℝ) < H := by linarith
  have hcube : ∀ a : ℝ, 0 ≤ a → a ^ 8 ≤ H ^ 7 → (q * ℓr) ^ 3 * a ≤ Ke * H ^ 4 := by
    intro a ha0' ha8
    rw [← hq]
    have : (R : ℝ) ^ 3 * a ≤ H ^ 4 := by
      rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) (show (8 : ℕ) ≠ 0 by norm_num)]
      calc ((R : ℝ) ^ 3 * a) ^ 8 = (R : ℝ) ^ 24 * a ^ 8 := by ring
        _ ≤ H ^ 25 * H ^ 7 := by gcongr
        _ = (H ^ 4) ^ 8 := by ring
    nlinarith [pow_pos hH0 4]
  have hpow8 : ∀ k, ((∏ p ∈ P.filter (fun p => afree (ch p) k), p : ℕ) : ℝ) ^ 8 ≤ H ^ 7 →
      ((∏ p ∈ ℓ.filter (fun p => afree (ch p) k), p : ℕ) : ℝ) ^ 8 ≤ H ^ 7 := by
    intro k hk
    exact le_trans (pow_le_pow_left₀ (by linarith [hone k]) (hsub k) 8) hk
  have hnum' := hnum H q ℓr L a0 a1 a2 a3 hH hq1 hℓ1 hHL (hone 0) (hone 1) (hone 2) (hone 3)
    haa h20 h31 ((hsub 0).trans hA0) ((hsub 1).trans hA1)
    (hcube a2 (by linarith [hone 2]) (hpow8 2 hB2)) (hcube a3 (by linarith [hone 3]) (hpow8 3 hB3))
    (by rw [← hq]; exact hR4) (by rw [← hq]; exact hRm)
  refine hnum'.trans (le_of_eq ?_)
  rw [← hq]; ring

lemma prod_le_abs_of_dvd (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (z : ℤ) (hz : z ≠ 0)
    (h : ∀ p ∈ S, (p : ℤ) ∣ z) : ((∏ p ∈ S, p : ℕ) : ℝ) ≤ |(z : ℝ)| := by
  have hd : (∏ p ∈ S, p) ∣ z.natAbs :=
    Finset.prod_primes_dvd _ (fun p hp => Nat.prime_iff.1 (hS p hp))
      (fun p hp => Int.natCast_dvd.1 (h p hp))
  have := Nat.le_of_dvd (Int.natAbs_pos.2 hz) hd
  have h2 : ((∏ p ∈ S, p : ℕ) : ℝ) ≤ (z.natAbs : ℝ) := by exact_mod_cast this
  rw [Nat.cast_natAbs, Int.cast_abs] at h2
  exact h2

lemma prod_le_gcd (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (z w : ℤ) (hz : z ≠ 0)
    (h : ∀ p ∈ S, (p : ℤ) ∣ z ∧ (p : ℤ) ∣ w) : ((∏ p ∈ S, p : ℕ) : ℝ) ≤ (Int.gcd z w : ℝ) := by
  have hd : (∏ p ∈ S, p) ∣ Int.gcd z w := by
    rw [Int.gcd_eq_natAbs]
    exact Finset.prod_primes_dvd _ (fun p hp => Nat.prime_iff.1 (hS p hp))
      (fun p hp => Nat.dvd_gcd (Int.natCast_dvd.1 (h p hp).1) (Int.natCast_dvd.1 (h p hp).2))
  exact_mod_cast Nat.le_of_dvd (Int.gcd_pos_of_ne_zero_left w hz) hd

lemma pow8_le_of_le_rpow {H x : ℝ} (hH : 0 ≤ H) (hx0 : 0 ≤ x) (hx : x ≤ H ^ ((7 : ℝ) / 8)) :
    x ^ 8 ≤ H ^ 7 := by
  calc x ^ 8 ≤ (H ^ ((7 : ℝ) / 8)) ^ 8 := pow_le_pow_left₀ hx0 hx 8
    _ = H ^ 7 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hH]
        norm_num

lemma marked_dvd {p : ℕ} [Fact p.Prime] {n : ℕ} {mon : Bool} {g : ℤ[X]}
    (hgn : g.natDegree = n) (hmon : mon = true → g.Monic) (j : Fin 5) (hj : j.val ≠ 0) (t : ℕ)
    (s : ZMod p) (c : ℤ) (hc : 2 * chSign j s = (c : ZMod p))
    (h : 1 ≤ wCh n mon j t s (fun i => ((gvec (mdim n mon) g i : ℤ) : ZMod p))) :
    (p : ℤ) ∣ g.eval c ∧ (3 ≤ j.val → (p : ℤ) ∣ g.derivative.eval c) := by
  obtain ⟨h1, h2⟩ := wCh_dvd j hj t s _ h
  have hv : polyOf n mon (fun i => ((gvec (mdim n mon) g i : ℤ) : ZMod p)) =
      g.map (Int.castRingHom (ZMod p)) := polyOf_gvec_map (Int.castRingHom (ZMod p)) hgn hmon
  rw [hv, hc] at h1 h2
  exact ⟨int_dvd_eval g c h1, fun h3 => int_dvd_eval_deriv g c (h2 h3)⟩

/-- The integer marked root of a pointed choice: `2r` for choices `1, 3`, `-2r` for `2, 4`. -/
def mroot (j : Fin 5) (r : ℤ) : ℤ := if j.val = 1 ∨ j.val = 3 then 2 * r else -2 * r

/-! ### Lemma 4.5, square `b = r²` -/

theorem small_radical_Sq {n : ℕ} (hn : 4 ≤ n) {r : ℤ} (hr : 0 < r) (mon : Bool) :
    ∃ A₀ : ℝ, 0 < A₀ ∧ ∀ (H : ℝ), 1 ≤ H → ∀ (P : Finset ℕ) (e : ℕ → ℕ),
      (∀ p ∈ P, p.Prime ∧ n < p ∧ ¬ (p : ℤ) ∣ r ^ 2 ∧ 1 ≤ e p) →
      ((∏ p ∈ P, p : ℕ) : ℝ) ^ (24 * n) ≤ H ^ (24 * n + 1) →
      ∀ F : Finset ℤ[X], (∀ g ∈ F, g ∈ G2Sub n (r ^ 2) H mon ∧ ¬ Exceptional (r ^ 2) H g ∧
        ∀ p ∈ P, (p : ℤ) ^ e p ∣ fdisc (rootField g)) →
      (F.card : ℝ) ≤ A₀ * (10 * (bhC n mon + 2)) ^ P.card * H ^ (mdim n mon) *
        (∏ p ∈ P, (p : ℝ)⁻¹ ^ max 2 (e p)) *
        (1 + Real.sqrt (((∏ p ∈ P, p : ℕ) : ℝ) / H)) := by
  have hm4 : 4 ≤ mdim n mon := by unfold mdim; split_ifs <;> omega
  have hb : r ^ 2 ≠ 0 := pow_ne_zero _ hr.ne'
  obtain ⟨K₀, hK₀, hcoef⟩ := coeff_bound_G2 n hb
  set Ke : ℝ := (∑ i ∈ range (n + 1), |((2 * r : ℤ) : ℝ)| ^ i) * K₀ with hKe
  have hKe1 : 1 ≤ Ke := by
    have h1 : (1 : ℝ) ≤ ∑ i ∈ range (n + 1), |((2 * r : ℤ) : ℝ)| ^ i := by
      have := single_le_sum (f := fun i => |((2 * r : ℤ) : ℝ)| ^ i) (fun i _ => by positivity)
        (mem_range.2 (show 0 < n + 1 by omega))
      simpa using this
    nlinarith
  obtain ⟨Cn, hCn, hDn⟩ := dual_bound_Sq hn mon r Ke hKe1
  have hKc := one_le_coordConst (mdim n mon) (fSq r)
  set Kc := coordConst (mdim n mon) (fSq r) with hKcdef
  have hC0 : 0 < bhC n mon + 2 := by have := bhC_pos n mon; linarith
  have hKK : 1 ≤ Kc * K₀ := one_le_mul_of_one_le_of_one_le hKc hK₀
  refine ⟨16 ^ (mdim n mon) * (2 * Kc * K₀) ^ (mdim n mon) * Cn, by
    have : 0 < 2 * Kc * K₀ := by nlinarith
    positivity, ?_⟩
  intro H hH P e hP hRH F hF
  have h4r : (4 : ℚ) * (r : ℚ) ≠ 0 := mul_ne_zero (by norm_num) (by exact_mod_cast hr.ne')
  have hinj : Function.Injective (coordMap (m := mdim n mon) (fSq r)) :=
    coordMap_int_injective (fSq r) (fSq (r : ℚ)) (fun k Q => fSq_map (Int.castRingHom ℚ) r k Q)
      (coordMap_fSq_injective (r : ℚ) h4r hm4)
  have hfp : ∀ (p : ℕ) (k : Fin 4) (Q : ℤ[X]),
      fSq (r : ZMod p) k (Q.map (Int.castRingHom (ZMod p))) =
        Int.castRingHom (ZMod p) (fSq r k Q) := by
    intro p k Q
    have := fSq_map (Int.castRingHom (ZMod p)) r k Q
    simp only [eq_intCast] at this ⊢
    exact this
  have hPr : ∀ p ∈ P, ¬ (p : ℤ) ∣ r := by
    intro p hp hdvd
    exact (hP p hp).2.2.1 (dvd_pow hdvd two_ne_zero)
  set R : ℕ := ∏ p ∈ P, p with hR
  have hR1 : 1 ≤ R := prod_primes_pos P (fun p hp => (hP p hp).1)
  haveI : NeZero R := ⟨by omega⟩
  set t : ℕ → ℕ := fun p => max 2 (e p) with ht
  set s₀ : ∀ p, ZMod p := fun p => (r : ZMod p) with hs₀def
  have hs₀ : ∀ p, s₀ p ^ 2 = ((r ^ 2 : ℤ) : ZMod p) := by intro p; simp [hs₀def]
  set X := 1 + Real.sqrt ((R : ℝ) / H) with hX
  have hX0 : 0 ≤ X := by positivity
  set B : ℝ := 16 ^ (mdim n mon) * (2 * Kc * K₀) ^ (mdim n mon) * H ^ (mdim n mon) *
    (2 * (bhC n mon + 2)) ^ P.card * (∏ p ∈ P, (p : ℝ)⁻¹ ^ t p) * (Cn * X) with hBdef
  have hB0 : 0 ≤ B := bound_nonneg _ _ _ _ _ _ _ (by positivity)
    (pow_nonneg (by nlinarith) _) hCn.le (by positivity) (by positivity)
    (prod_nonneg fun p _ => by positivity) hX0
  set Pred : (ℕ → Fin 5) → ℤ[X] → Prop := fun ch g => ∀ p ∈ P,
    1 ≤ wFam n mon ch t s₀ p (fun i => ((gvec (mdim n mon) g i : ℤ) : ZMod p)) ∧
      ((ch p).val ≠ 0 → t p = 2) with hPred
  have hcov : ∀ g ∈ F, ∃ c : P → Fin 5,
      Pred (fun p => if h : p ∈ P then c ⟨p, h⟩ else 0) g := by
    intro g hg
    obtain ⟨hgG, -, hgD⟩ := hF g hg
    have hD0 := fdisc_rootField_ne_zero (by omega) hgG
    have hex : ∀ p : P, ∃ j : Fin 5,
        (haveI := Fact.mk (hP p p.2).1;
          1 ≤ wCh n mon j (t p) (s₀ p) (fun i => ((gvec (mdim n mon) g i : ℤ) : ZMod p))) ∧
        (j.val ≠ 0 → t p = 2) := by
      intro ⟨p, hp⟩
      obtain ⟨hpp, hpn, hpb, he1⟩ := hP p hp
      haveI := Fact.mk hpp
      obtain ⟨j, hj1, hj2⟩ := choice_cover hn hgG hpn (by omega) (e p) he1
        (le_val_of_dvd hD0 (hgD p hp)) (s₀ p) (fun _ => hs₀ p)
      exact ⟨j, hj1, fun h => (hj2 h).1⟩
    choose c hc using hex
    refine ⟨c, fun p hp => ?_⟩
    haveI := Fact.mk (hP p hp).1
    rw [wFam_eq]
    simp only [dif_pos hp]
    exact hc ⟨p, hp⟩
  have hBc : ∀ c : P → Fin 5,
      ((F.filter (Pred (fun p => if h : p ∈ P then c ⟨p, h⟩ else 0))).card : ℝ) ≤ B := by
    intro c
    set ch : ℕ → Fin 5 := fun p => if h : p ∈ P then c ⟨p, h⟩ else 0 with hch
    set F' := F.filter (Pred ch) with hF'def
    by_cases hF' : F'.Nonempty
    swap
    · rw [not_nonempty_iff_eq_empty.1 hF']; simpa using hB0
    obtain ⟨g₀, hg₀⟩ := hF'
    have hg₀' := mem_filter.1 hg₀
    obtain ⟨hgG, hgE, hgD⟩ := hF g₀ hg₀'.1
    have hadm : ∀ p ∈ P, (ch p).val ≠ 0 → t p = 2 := fun p hp => (hg₀'.2 p hp).2
    have htn : ∀ p ∈ P, t p ≤ n := by
      intro p hp
      obtain ⟨hpp, hpn, -, -⟩ := hP p hp
      haveI := Fact.mk hpp
      have h1 := val_fdisc_le (by omega) hgG hpp hpn
      have h2 := le_val_of_dvd (fdisc_rootField_ne_zero (by omega) hgG) (hgD p hp)
      simp only [ht]; omega
    -- the marked-root divisibilities at the witness `g₀`
    have hgn : g₀.natDegree = n := hgG.1.1
    have hgmon := hgG.2
    have hmk : ∀ p ∈ P, (ch p).val ≠ 0 →
        (p : ℤ) ∣ g₀.eval (mroot (ch p) r) ∧
        (3 ≤ (ch p).val → (p : ℤ) ∣ g₀.derivative.eval (mroot (ch p) r)) := by
      intro p hp hj
      haveI := Fact.mk (hP p hp).1
      have hw := (hg₀'.2 p hp).1
      rw [wFam_eq] at hw
      refine marked_dvd hgn hgmon (ch p) hj (t p) (s₀ p) _ ?_ hw
      simp only [hs₀def, chSign, mroot]
      split_ifs <;> push_cast <;> ring
    have hEx : (Int.gcd (g₀.eval (2 * r)) (g₀.derivative.eval (2 * r)) : ℝ) ≤
          H ^ ((7 : ℝ) / 8) ∧
        (Int.gcd (g₀.eval (-2 * r)) (g₀.derivative.eval (-2 * r)) : ℝ) ≤ H ^ ((7 : ℝ) / 8) := by
      unfold Exceptional at hgE
      push_neg at hgE
      exact hgE r hr rfl
    have hne : ∀ c : ℤ, g₀.eval c ≠ 0 := eval_ne_zero_of_G2Sub (by omega) hgG
    have hev : ∀ c : ℤ, |c| = |2 * r| → |((g₀.eval c : ℤ) : ℝ)| ≤ Ke * H := by
      intro c hc
      have h1 := abs_eval_le hgn.le c (K₀ * H) (hcoef H mon g₀ hgG)
      have h2 : |(c : ℝ)| = |((2 * r : ℤ) : ℝ)| := by
        rw [← Int.cast_abs, hc, Int.cast_abs]
      rw [h2] at h1
      rw [hKe]
      linarith [h1]
    have hprimeP : ∀ p ∈ P, p.Prime := fun p hp => (hP p hp).1
    have hfprime : ∀ k, ∀ p ∈ P.filter (fun p => afree (ch p) k), p.Prime :=
      fun k p hp => hprimeP p (mem_filter.1 hp).1
    have hm0 : ∀ p ∈ P, afree (ch p) 0 → mroot (ch p) r = 2 * r := by
      intro p _ h; unfold mroot; rw [if_pos (by unfold afree at h; omega)]
    have hm1 : ∀ p ∈ P, afree (ch p) 1 → mroot (ch p) r = -2 * r := by
      intro p _ h; unfold mroot; rw [if_neg (by unfold afree at h; omega)]
    have hA0 : ((∏ p ∈ P.filter (fun p => afree (ch p) 0), p : ℕ) : ℝ) ≤ Ke * H := by
      refine (prod_le_abs_of_dvd _ (hfprime 0) (g₀.eval (2 * r)) (hne _) ?_).trans
        (hev _ rfl)
      intro p hp
      obtain ⟨hpP, hpa⟩ := mem_filter.1 hp
      have := (hmk p hpP (afree_ne_zero hpa)).1
      rwa [hm0 p hpP hpa] at this
    have hA1 : ((∏ p ∈ P.filter (fun p => afree (ch p) 1), p : ℕ) : ℝ) ≤ Ke * H := by
      refine (prod_le_abs_of_dvd _ (hfprime 1) (g₀.eval (-2 * r)) (hne _) ?_).trans
        (hev _ (by rw [neg_mul, abs_neg]))
      intro p hp
      obtain ⟨hpP, hpa⟩ := mem_filter.1 hp
      have := (hmk p hpP (afree_ne_zero hpa)).1
      rwa [hm1 p hpP hpa] at this
    have hH0 : (0 : ℝ) ≤ H := by linarith
    have hB2 : ((∏ p ∈ P.filter (fun p => afree (ch p) 2), p : ℕ) : ℝ) ^ 8 ≤ H ^ 7 := by
      apply pow8_le_of_le_rpow hH0 (by positivity)
      refine (prod_le_gcd _ (hfprime 2) _ _ (hne _) ?_).trans hEx.1
      intro p hp
      obtain ⟨hpP, hpa⟩ := mem_filter.1 hp
      have h0 := hm0 p hpP (afree_two_imp hpa)
      have hmk' := hmk p hpP (afree_ne_zero hpa)
      rw [h0] at hmk'
      exact ⟨hmk'.1, hmk'.2 (by unfold afree at hpa; omega)⟩
    have hB3 : ((∏ p ∈ P.filter (fun p => afree (ch p) 3), p : ℕ) : ℝ) ^ 8 ≤ H ^ 7 := by
      apply pow8_le_of_le_rpow hH0 (by positivity)
      refine (prod_le_gcd _ (hfprime 3) _ _ (hne _) ?_).trans hEx.2
      intro p hp
      obtain ⟨hpP, hpa⟩ := mem_filter.1 hp
      have h0 := hm1 p hpP (afree_three_imp hpa)
      have hmk' := hmk p hpP (afree_ne_zero hpa)
      rw [h0] at hmk'
      exact ⟨hmk'.1, hmk'.2 (by unfold afree at hpa; omega)⟩
    set L : ℕ := ⌈Kc * K₀ * H⌉₊ with hLdef
    have hLlow : Kc * K₀ * H ≤ L := Nat.le_ceil _
    have hHL : H ≤ L := le_trans (by nlinarith) hLlow
    have hL1 : 1 ≤ L := by exact_mod_cast (show (1 : ℝ) ≤ L by linarith)
    have hLup : (L : ℝ) ≤ 2 * Kc * K₀ * H := by
      have := Nat.ceil_lt_add_one (show 0 ≤ Kc * K₀ * H by positivity)
      nlinarith
    exact sieve_polys hn mon (fSq r) (fun p => fSq (r : ZMod p))
      hfp hinj K₀ hK₀ H hH P
      (fun p hp => ⟨(hP p hp).1, (hP p hp).2.1⟩) t htn ch s₀ hadm F'
      (fun g hg => ⟨(hF g (mem_filter.1 hg).1).1, hcoef H mon g (hF g (mem_filter.1 hg).1).1,
        fun p hp => ((mem_filter.1 hg).2 p hp).1⟩)
      R hR L hL1 hLlow hLup (Cn * X) (mul_nonneg hCn.le hX0)
      (hDn H hH P (fun p hp => ⟨(hP p hp).1, (hP p hp).2.1, hPr p hp⟩) R hR hRH L hL1 hHL
        ch hA0 hA1 hB2 hB3)
  refine (card_le_choices P F Pred B hcov hBc).trans (le_of_eq ?_)
  rw [hBdef, show (10 * (bhC n mon + 2)) = 5 * (2 * (bhC n mon + 2)) by ring,
    mul_pow (5 : ℝ) (2 * (bhC n mon + 2)) P.card]
  simp only [ht]
  ring

end BTwisted
