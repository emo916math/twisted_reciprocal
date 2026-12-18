import BTwisted.G1Conic
import BTwisted.G1Const

/-!
# Section 3: Theorem 3.1 (nonmonic) — counting `G₁`-polynomials

The proof is organised as in the paper:

* **(I)** `g1Set_ncard_eq`: `#G1Set(H) = ∑_{(X,Y)} #fibre(X, Y, H)`, the sum over integer points
  of the conic `X² - 4bY² = Z²`, `Z ≠ 0` (proved);
* **(II)** `fiberCount_estimate`: `#fibre = H^{n-1} ψ(X/H, Y/H) + O(H^{n-2})` (proved from
  Davenport's lemma, in `G1Fiber`);
* **(III)** `conicBox_card_le`: the conic has `O(H log H)` integer points in a box of side `O(H)`
  (proved in `G1Conic`);
* **(IV)** `psi_sum_asymptotic`: `∑_{(X,Y)} ψ(X/H, Y/H) = κ ρ |b|^{-n(3n+1)/4} H log H + O(H)`
  (parametrization of the conic, Riemann sum in `λ`, Lemma 3.2, and the evaluation of the
  archimedean and nonarchimedean constants; proved in `G1Const`);
* assembly `g1Asymptotic_of`: (I)–(IV) give `G1Asymptotic` (proved).
-/

open Polynomial

namespace BTwisted

/-! ### Step (I) -/

lemma htB_tau_gOf (n : ℕ) (b X Y : ℤ) (z : Fin (n - 1) → ℤ) :
    htB n b (tau n b (gOf n b X Y z)) =
      htR n b (gOf n (b : ℝ) (X : ℝ) (Y : ℝ) (fun i => (z i : ℝ))) := by
  rw [htB_tau_eq_htR, map_gOf]
  simp only [eq_intCast]
  rfl

lemma mem_fiberSet_iff (n : ℕ) (b X Y : ℤ) (z : Fin (n - 1) → ℤ) (H : ℝ) :
    (fun i => (z i : ℝ)) ∈ fiberSet n b X Y H ↔ htB n b (tau n b (gOf n b X Y z)) ≤ H := by
  rw [htB_tau_gOf]; rfl

/-- The coordinates `X(g)`, `Y(g)`, `gₖ` of `g` with `Ht_b(τ_b g) ≤ H` are `O(H)`. -/
lemma exists_coord_bound (n : ℕ) {b : ℤ} (hb : b ≠ 0) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (H : ℝ) (g : ℤ[X]), g.natDegree ≤ n → htB n b (tau n b g) ≤ H →
      |((evenC n b g : ℤ) : ℝ)| ≤ K * H ∧ |((oddC n b g : ℤ) : ℝ)| ≤ K * H ∧ ∀ i, |(g.coeff i : ℝ)| ≤ K * H := by
  obtain ⟨K, hK, h⟩ := exists_coeff_bound n hb
  set M : ℝ := (n + 1) * (4 * |(b : ℝ)| + 1) ^ n
  have hM : 1 ≤ M := by
    have : (1 : ℝ) ≤ (4 * |(b : ℝ)| + 1) ^ n := one_le_pow₀ (by linarith [abs_nonneg (b : ℝ)])
    have : (1 : ℝ) ≤ n + 1 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    nlinarith
  refine ⟨M * K, by nlinarith, fun H g hg hH => ?_⟩
  have hc : ∀ i, |(g.coeff i : ℝ)| ≤ K * H := fun i => (h g hg i).trans (by gcongr)
  have hKH : 0 ≤ K * H := (abs_nonneg _).trans (hc 0)
  have hterm : ∀ j ∈ Finset.range (n + 1), ∀ i : ℕ,
      |(g.coeff i : ℝ) * (4 * (b : ℝ)) ^ j| ≤ (4 * |(b : ℝ)| + 1) ^ n * (K * H) := by
    intro j hj i
    simp only [Finset.mem_range] at hj
    rw [abs_mul, abs_pow, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), mul_comm]
    have hpow : (4 * |(b : ℝ)|) ^ j ≤ (4 * |(b : ℝ)| + 1) ^ n :=
      calc (4 * |(b : ℝ)|) ^ j ≤ (4 * |(b : ℝ)| + 1) ^ j := by gcongr; linarith
        _ ≤ (4 * |(b : ℝ)| + 1) ^ n := pow_le_pow_right₀ (by linarith [abs_nonneg (b : ℝ)]) (by omega)
    exact mul_le_mul hpow (hc i) (abs_nonneg _) (by positivity)
  have hsum : ∀ f : ℕ → ℕ, |∑ j ∈ Finset.range (n + 1), (g.coeff (f j) : ℝ) * (4 * (b : ℝ)) ^ j|
      ≤ M * K * H := by
    intro f
    calc _ ≤ ∑ j ∈ Finset.range (n + 1), |(g.coeff (f j) : ℝ) * (4 * (b : ℝ)) ^ j| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range (n + 1), (4 * |(b : ℝ)| + 1) ^ n * (K * H) :=
          Finset.sum_le_sum fun j hj => hterm j hj _
      _ = M * K * H := by simp [M]; ring
  refine ⟨?_, ?_, fun i => (hc i).trans (by nlinarith)⟩
  · have := hsum (fun j => 2 * j); simpa [evenC] using this
  · have := hsum (fun j => 2 * j + 1); simpa [oddC] using this

/-- **Step (I)**: for `R ≥ K₁ H`, `#G1Set(H) = ∑_{(X,Y) ∈ conic, |X|,|Y| ≤ R} #fibre(X, Y, H)`. -/
theorem g1Set_ncard_eq (n : ℕ) (hn : 1 ≤ n) {b : ℤ} (hb : b ≠ 0) :
    ∃ K₁ : ℝ, 0 < K₁ ∧ ∀ (H : ℝ) (R : ℕ), K₁ * H ≤ R →
      (G1Set n b H).ncard = ∑ p ∈ conicBox b R, fiberCount n b p.1 p.2 H := by
  classical
  obtain ⟨K, hK, hKb⟩ := exists_coord_bound n hb
  refine ⟨K, by linarith, fun H R hR => ?_⟩
  -- integer points of the box are those with real absolute value `≤ R`
  have hbox : ∀ a : ℤ, |(a : ℝ)| ≤ K * H → a ∈ Finset.Icc (-(R : ℤ)) R := by
    intro a ha
    have h1 : |(a : ℝ)| ≤ R := ha.trans hR
    rw [← Int.cast_abs] at h1
    have h2 : |a| ≤ (R : ℤ) := by exact_mod_cast h1
    rw [Finset.mem_Icc]; constructor <;> linarith [abs_le.1 h2]
  set Bz := Fintype.piFinset fun _ : Fin (n - 1) => Finset.Icc (-(R : ℤ)) R
  set T := (conicBox b R ×ˢ Bz).filter
    (fun q => (fun i => (q.2 i : ℝ)) ∈ fiberSet n b q.1.1 q.1.2 H)
  set Ψ : (ℤ × ℤ) × (Fin (n - 1) → ℤ) → ℤ[X] := fun q => gOf n b q.1.1 q.1.2 q.2
  have hΨ : Function.Injective Ψ := by
    rintro ⟨⟨x, y⟩, z⟩ ⟨⟨x', y'⟩, z'⟩ h
    obtain ⟨rfl, rfl, rfl⟩ := gOf_injective n b h
    rfl
  -- the members of a fibre lie in the box
  have hfib : ∀ (p : ℤ × ℤ) (z : Fin (n - 1) → ℤ),
      (fun i => (z i : ℝ)) ∈ fiberSet n b p.1 p.2 H → z ∈ Bz := by
    intro p z hz
    rw [Fintype.mem_piFinset]
    intro k
    apply hbox
    have hz' : htB n b (tau n b (gOf n b p.1 p.2 z)) ≤ H := (mem_fiberSet_iff n b _ _ z H).1 hz
    have := (hKb H _ (natDegree_gOf_le n hn b _ _ _) hz').2.2 ((k : ℕ) + 2)
    rwa [coeff_gOf] at this
  -- `G1Set` is the image of `T`
  have hG : G1Set n b H = Ψ '' (T : Set _) := by
    ext g
    constructor
    · rintro ⟨hg, hH, hnu, hsq⟩
      refine ⟨((evenC n b g, oddC n b g), fun k => g.coeff ((k : ℕ) + 2)), ?_,
        (gOf_eta hn b hg : gOf n b _ _ _ = g)⟩
      have hmem : (fun i => ((fun k : Fin (n - 1) => g.coeff ((k : ℕ) + 2)) i : ℝ)) ∈
          fiberSet n b ((evenC n b g : ℤ) : ℝ) ((oddC n b g : ℤ) : ℝ) H := by
        rw [mem_fiberSet_iff, gOf_eta hn b hg]; exact hH
      obtain ⟨h1, h2, -⟩ := hKb H g hg hH
      have hc : (evenC n b g, oddC n b g) ∈ conicBox b R := by
        unfold conicBox boxZ2
        rw [Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨hbox _ h1, hbox _ h2⟩, hnu, hsq⟩
      exact Finset.mem_coe.2 (Finset.mem_filter.2
        ⟨Finset.mem_product.2 ⟨hc, hfib (evenC n b g, oddC n b g)
          (fun k => g.coeff ((k : ℕ) + 2)) hmem⟩, hmem⟩)
    · rintro ⟨⟨⟨x, y⟩, z⟩, hq, rfl⟩
      obtain ⟨hq1, hf⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hq)
      have hc := (Finset.mem_filter.1 (Finset.mem_product.1 hq1).1).2
      refine ⟨natDegree_gOf_le n hn b _ _ _, (mem_fiberSet_iff n b x y z H).1 hf, ?_⟩
      have e : nu n b (gOf n b x y z) = x ^ 2 - 4 * b * y ^ 2 := by simp [nu]
      rw [e]; exact hc
  -- the fibre counts are cardinalities of filters of the box
  have hfc : ∀ p : ℤ × ℤ, fiberCount n b p.1 p.2 H =
      (Bz.filter fun z => (fun i => (z i : ℝ)) ∈ fiberSet n b p.1 p.2 H).card := by
    intro p
    rw [fiberCount, ← Set.ncard_coe_finset]
    congr 1
    ext z
    simp only [Finset.coe_filter, Set.mem_setOf_eq]
    exact ⟨fun hz => ⟨hfib p z hz, hz⟩, fun hz => hz.2⟩
  rw [hG, Set.ncard_image_of_injective _ hΨ, Set.ncard_coe_finset]
  simp only [T, Finset.card_filter, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro p _
  rw [hfc, Finset.card_filter]

/-! ### Steps (III) and (IV) -/

/-- **Step (III)** (proved in `G1Conic`). -/
theorem conicBox_card_le {b : ℤ} (hb : b ≠ 0) (K : ℝ) :
    ∃ C : ℝ, ∀ (H : ℝ) (R : ℕ), 2 ≤ H → (R : ℝ) ≤ K * H →
      ((conicBox b R).card : ℝ) ≤ C * H * Real.log H :=
  conicBox_card_le' hb K

/-- **Step (IV)**, equations (3.6)–(3.19): the weighted conic sum. -/
theorem psi_sum_asymptotic (n : ℕ) (hn : 2 ≤ n) {b : ℤ} (hb : b ≠ 0) :
    ∃ K₀ C : ℝ, ∀ (H : ℝ) (R : ℕ), 2 ≤ H → K₀ * H ≤ R →
      |∑ p ∈ conicBox b R, psi n b (p.1 / H) (p.2 / H) - mainConst n b * H * Real.log H|
        ≤ C * H :=
  psi_sum_asymptotic' n hn hb

/-! ### Assembly -/

/-- **Theorem 3.1, (3.1)**, from steps (I)–(IV). -/
theorem g1Asymptotic_of (n : ℕ) (hn : 2 ≤ n) {b : ℤ} (hb : b ≠ 0) : G1Asymptotic n b := by
  obtain ⟨K₁, hK₁, hI⟩ := g1Set_ncard_eq n (by omega) hb
  obtain ⟨C₂, hII⟩ := fiberCount_estimate n hb
  obtain ⟨K₀, C₄, hIV⟩ := psi_sum_asymptotic n hn hb
  set K := max K₁ K₀ + 1
  obtain ⟨C₃, hIII⟩ := conicBox_card_le hb (K + 1)
  refine ⟨|C₃| * |C₂| + C₄, fun H hH => ?_⟩
  have hH1 : (1 : ℝ) ≤ H := by linarith
  have hH0 : (0 : ℝ) < H := by linarith
  set R := ⌈K * H⌉₊
  have hRge : K * H ≤ R := Nat.le_ceil _
  have hKpos : 0 < K := by have := le_max_left K₁ K₀; linarith
  have hRle : (R : ℝ) ≤ (K + 1) * H := by
    have := Nat.ceil_lt_add_one (show 0 ≤ K * H by positivity); nlinarith
  have hR1 : K₁ * H ≤ R := le_trans (by gcongr; exact (le_max_left _ _).trans (by linarith)) hRge
  have hR0 : K₀ * H ≤ R := le_trans (by gcongr; exact (le_max_right _ _).trans (by linarith)) hRge
  have hlog : 0 ≤ Real.log H := Real.log_nonneg hH1
  have hlogH : Real.log H ≤ H := (Real.log_le_sub_one_of_pos hH0).trans (by linarith)
  set S := ∑ p ∈ conicBox b R, psi n b (p.1 / H) (p.2 / H)
  -- the fibre-count error
  have hE : |((G1Set n b H).ncard : ℝ) - H ^ (n - 1) * S| ≤ |C₃| * |C₂| * H ^ n := by
    rw [hI H R hR1, Nat.cast_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    have hcard := hIII H R hH hRle
    calc _ ≤ ∑ p ∈ conicBox b R, |(fiberCount n b p.1 p.2 H : ℝ) -
            H ^ (n - 1) * psi n b (p.1 / H) (p.2 / H)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _p ∈ conicBox b R, C₂ * H ^ (n - 2) := by
          apply Finset.sum_le_sum; intro p _
          have := hII p.1 p.2 H hH1; push_cast at this; exact this
      _ = (conicBox b R).card * (C₂ * H ^ (n - 2)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (|C₃| * H * Real.log H) * (|C₂| * H ^ (n - 2)) := by
          have h0 : 0 ≤ C₂ * H ^ (n - 2) := (abs_nonneg _).trans (hII 0 0 H hH1)
          exact mul_le_mul (hcard.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_abs_self _) hH0.le) hlog))
            (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)) h0 (by positivity)
      _ ≤ (|C₃| * H * H) * (|C₂| * H ^ (n - 2)) := by gcongr
      _ = |C₃| * |C₂| * H ^ n := by
          rw [show n = (n - 2) + 1 + 1 by omega, pow_succ, pow_succ]
          simp only [show n - 2 + 1 + 1 - 2 = n - 2 by omega]
          ring
  -- the main term
  have hM : |H ^ (n - 1) * S - mainConst n b * H ^ n * Real.log H| ≤ C₄ * H ^ n := by
    have h4 := hIV H R hH hR0
    have e : H ^ (n - 1) * S - mainConst n b * H ^ n * Real.log H =
        H ^ (n - 1) * (S - mainConst n b * H * Real.log H) := by
      rw [show n = (n - 1) + 1 by omega, pow_succ]
      simp only [show n - 1 + 1 - 1 = n - 1 by omega]
      ring
    rw [e, abs_mul, abs_of_pos (by positivity)]
    calc _ ≤ H ^ (n - 1) * (C₄ * H) := by gcongr
      _ = C₄ * H ^ n := by
          rw [show n = (n - 1) + 1 by omega, pow_succ]
          simp only [show n - 1 + 1 - 1 = n - 1 by omega]
          ring
  have := abs_sub_le ((G1Set n b H).ncard : ℝ) (H ^ (n - 1) * S)
    (mainConst n b * H ^ n * Real.log H)
  simp only [mainConst] at this hM ⊢
  calc _ ≤ _ := this
    _ ≤ |C₃| * |C₂| * H ^ n + C₄ * H ^ n := add_le_add hE hM
    _ = (|C₃| * |C₂| + C₄) * H ^ n := by ring

end BTwisted
