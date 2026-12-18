import BTwisted.G3Sum

/-!
# Section 5: Theorem 5.1, assembly

The quadratic case `g3_quadratic`: write `f = τ_b(g) = κ · f₀` with `f₀` primitive; `f₀` lies in
`PrimSet n b (H/κ)`, whose size is `≪ (H/κ)^{(n+3)/2}` (`prim_count`); summing over `κ` gives
`≪ H^{(n+3)/2} ≤ H^{n-1}` for `n ≥ 5`.
-/

open Polynomial

namespace BTwisted

/-- The quadratic `G₃` locus (not already rational). -/
def G3QuadSet (n : ℕ) (b : ℤ) (H : ℝ) : Set ℤ[X] :=
  {g | g.natDegree = n ∧ htB n b (tau n b g) ≤ H ∧ Nat.card (toQ g).Gal = n.factorial ∧
    QuadFact n b (tau n b g) ∧ ¬ RatFact n b (tau n b g)}

/-- Membership in `PrimSet` of the primitive part. -/
lemma primPart_mem {n : ℕ} (hodd : Odd n) {b : ℤ} (hb : b ≠ 0) {H : ℝ} {g : ℤ[X]}
    (hg : g ∈ G3QuadSet n b H) :
    0 < (tau n b g).content ∧ ((tau n b g).content : ℝ) ≤ H ∧
      (tau n b g).primPart ∈ PrimSet n b (H / (tau n b g).content) := by
  obtain ⟨hg, hH', hS, ⟨K, hK, c, h, hdeg, heq⟩, hR⟩ := hg
  set f := tau n b g
  have hg0 : g ≠ 0 := by rintro rfl; simp at hg; have := hodd.pos; omega
  have hf0 : f ≠ 0 := by rwa [Ne, tau_eq_zero_iff b hg.le]
  have hfdeg : f.natDegree ≤ 2 * n := by
    rw [natDegree_tau b hg.le hg0, hg]; omega
  obtain ⟨σ, hσ1, hfix, hσσ, huniq⟩ := exists_conj hK
  rcases quad_dichotomy hodd hb hg hS hK σ hfix hdeg heq with hRat | ⟨c', hc', hnc⟩
  · exact absurd hRat hR
  obtain ⟨q, hq⟩ := hfix _ (rational_q hσσ hf0 heq hc')
  have hfq : (toQ f).map (algebraMap ℚ K) = C (algebraMap ℚ K q) * (h * h.map (σ : K →+* K)) := by
    change _ = C c * h * hstar n (b : K) h at heq
    rw [heq, hc', ← hq, C_mul]; ring
  set κ := f.content
  have hκ0 : κ ≠ 0 := content_eq_zero_iff.not.2 hf0
  have hκnn : 0 ≤ κ := by
    have h1 := Int.abs_eq_normalize κ
    have h2 : _root_.normalize κ = κ := normalize_content
    rw [h2] at h1
    rw [← h1]; exact abs_nonneg _
  have hκpos : 0 < κ := lt_of_le_of_ne hκnn (Ne.symm hκ0)
  have hfe : f = C κ * f.primPart := eq_C_content_mul_primPart f
  have hcoef : ∀ i, f.coeff i = κ * f.primPart.coeff i := by
    intro i; conv_lhs => rw [hfe]
    rw [coeff_C_mul]
  have hfi : ∀ i, |(f.coeff i : ℝ)| ≤ H := fun i => (abs_coeff_le_htB hb hfdeg i).trans hH'
  have hκR : (0 : ℝ) < κ := by exact_mod_cast hκpos
  have hκH : (κ : ℝ) ≤ H := by
    have hlc : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hf0
    have hdvd : κ ∣ f.leadingCoeff := content_dvd_coeff _
    have : κ ≤ |f.leadingCoeff| := Int.le_of_dvd (abs_pos.2 hlc) ((dvd_abs _ _).2 hdvd)
    have h2 : (κ : ℝ) ≤ |(f.leadingCoeff : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast this
    exact h2.trans (hfi _)
  refine ⟨hκpos, hκH, K, hK, σ, hσ1, isPrimitive_primPart f, fun i => ?_, h, c', q / κ,
    hdeg, hc', hnc, ?_⟩
  · rw [le_div_iff₀ hκR]
    have := hfi i
    rw [hcoef i] at this
    push_cast at this
    rw [abs_mul, abs_of_pos hκR] at this
    linarith
  · have hk : (κ : K) ≠ 0 := by exact_mod_cast hκ0
    have e : C (κ : K) * (toQ f.primPart).map (algebraMap ℚ K) =
        C (algebraMap ℚ K q) * (h * h.map (σ : K →+* K)) := by
      rw [← hfq]
      conv_rhs => rw [hfe]
      simp [Polynomial.map_mul, toQ]
    calc (toQ f.primPart).map (algebraMap ℚ K)
        = C (κ : K)⁻¹ * (C (κ : K) * (toQ f.primPart).map (algebraMap ℚ K)) := by
          rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ hk, C_1, one_mul]
      _ = C (algebraMap ℚ K (q / κ)) * (h * h.map (σ : K →+* K)) := by
          rw [e, ← mul_assoc, ← C_mul, map_div₀, inv_mul_eq_div, map_intCast]

/-- **Quadratic case of Theorem 5.1**: `O(H^{(n+3)/2}) ⊆ O(H^{n-1})` for odd `n ≥ 5`. -/
theorem g3_quadratic (n : ℕ) (hn : 5 ≤ n) (hodd : Odd n) {b : ℤ} (hb : b ≠ 0) :
    ∃ C : ℝ, ∀ H : ℝ, 2 ≤ H → ((G3QuadSet n b H).ncard : ℝ) ≤ C * H ^ (n - 1) := by
  classical
  obtain ⟨m, hm⟩ := hodd
  obtain ⟨C, hC0, hC⟩ := prim_count hm (by omega : 2 ≤ m) hb
  refine ⟨2 * C, fun H hH => ?_⟩
  have hH0 : 0 < H := by linarith
  set N := ⌊H⌋₊
  have hPfin : ∀ T, (PrimSet n b T).Finite := fun T =>
    (rbox_finite (2 * n + 1) T).subset (by rintro f ⟨K, -, σ, -, hf⟩; exact qsk_rbox hf)
  set S : Set (ℤ × ℤ[X]) :=
    ⋃ κ ∈ Finset.Ioo 0 (N + 1), (fun f₀ => ((κ : ℤ), f₀)) '' PrimSet n b (H / κ)
  have hSfin : S.Finite :=
    Set.Finite.biUnion (Finset.finite_toSet _) fun κ _ => (hPfin _).image _
  have hmaps : ∀ g ∈ G3QuadSet n b H, ((tau n b g).content, (tau n b g).primPart) ∈ S := by
    intro g hgS
    obtain ⟨hpos, hle, hmem⟩ := primPart_mem ⟨m, hm⟩ hb hgS
    simp only [S, Set.mem_iUnion, Set.mem_image, Finset.mem_Ioo, Prod.mk.injEq]
    refine ⟨(tau n b g).content.toNat, ⟨by omega, ?_⟩, _, ?_, ?_, rfl⟩
    · have : (tau n b g).content.toNat ≤ N := by
        apply Nat.le_floor
        have e : (((tau n b g).content.toNat : ℕ) : ℝ) = ((tau n b g).content : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg hpos.le
        rw [e]; exact hle
      omega
    · have e : (((tau n b g).content.toNat : ℕ) : ℝ) = ((tau n b g).content : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg hpos.le
      rw [e]; exact hmem
    · exact Int.toNat_of_nonneg hpos.le
  have hinj : Set.InjOn (fun g => ((tau n b g).content, (tau n b g).primPart))
      (G3QuadSet n b H) := by
    intro g hg g' hg' e
    simp only [Prod.mk.injEq] at e
    have : tau n b g = tau n b g' := by
      rw [eq_C_content_mul_primPart (tau n b g), eq_C_content_mul_primPart (tau n b g'), e.1, e.2]
    exact tau_injOn n b hg.1.le hg'.1.le this
  have hcard := Set.ncard_le_ncard_of_injOn _ hmaps hinj hSfin
  have hsum : (S.ncard : ℝ) ≤ ∑ κ ∈ Finset.Ioo 0 (N + 1), C * (H ^ (m + 2) * ((κ : ℝ) ^ 2)⁻¹) := by
    have h1 : S.ncard ≤ ∑ κ ∈ Finset.Ioo 0 (N + 1),
        ((fun f₀ => ((κ : ℤ), f₀)) '' PrimSet n b (H / κ)).ncard := ncard_biUnion_le _ _
    have h1' : (S.ncard : ℝ) ≤ ∑ κ ∈ Finset.Ioo 0 (N + 1),
        (((fun f₀ => ((κ : ℤ), f₀)) '' PrimSet n b (H / κ)).ncard : ℝ) := by exact_mod_cast h1
    refine h1'.trans (Finset.sum_le_sum fun κ hκ => ?_)
    have hκ1 : (1 : ℝ) ≤ κ := by
      have := (Finset.mem_Ioo.1 hκ).1; exact_mod_cast this
    have h2 : (((fun f₀ => ((κ : ℤ), f₀)) '' PrimSet n b (H / κ)).ncard : ℝ) ≤
        (PrimSet n b (H / κ)).ncard := by exact_mod_cast Set.ncard_image_le (hPfin _)
    refine h2.trans ((hC _ (by positivity)).trans ?_)
    gcongr
    rw [div_pow, div_eq_mul_inv]
    gcongr
    omega
  have hζ : ∑ κ ∈ Finset.Ioo 0 (N + 1), ((κ : ℝ) ^ 2)⁻¹ ≤ 2 := by
    have := sum_Ioo_inv_sq_le (α := ℝ) 0 (N + 1)
    simpa using this
  calc ((G3QuadSet n b H).ncard : ℝ) ≤ S.ncard := by exact_mod_cast hcard
    _ ≤ _ := hsum
    _ = C * H ^ (m + 2) * ∑ κ ∈ Finset.Ioo 0 (N + 1), ((κ : ℝ) ^ 2)⁻¹ := by
        rw [Finset.mul_sum]; congr 1; funext κ; ring
    _ ≤ C * H ^ (m + 2) * 2 := by gcongr
    _ ≤ 2 * C * H ^ (n - 1) := by
        have : H ^ (m + 2) ≤ H ^ (n - 1) := pow_le_pow_right₀ (by linarith) (by omega)
        nlinarith [mul_le_mul_of_nonneg_left this hC0]

/-! ### Assembly -/

theorem g3_bound_aux (n : ℕ) (hn : 5 ≤ n) (hodd : Odd n) {b : ℤ} (hb : b ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ H : ℝ, 2 ≤ H → ((G3Set n b H).ncard : ℝ) ≤ C * H ^ (n - 1) := by
  obtain ⟨C1, h1⟩ := g3_rational n hn hb
  obtain ⟨C2, h2⟩ := g3_quadratic n hn hodd hb
  refine ⟨|C1| + |C2|, by positivity, fun H hH => ?_⟩
  have hsub : G3Set n b H ⊆ G3RatSet n b H ∪ G3QuadSet n b H := by
    rintro g ⟨hg, hH', hS, -, hF⟩
    by_cases hR : RatFact n b (tau n b g)
    · exact Or.inl ⟨hg, hH', hR⟩
    · rcases g3Fact_cases hF with h | h
      · exact absurd h hR
      · exact Or.inr ⟨hg, hH', hS, h, hR⟩
  have hfin : (G3RatSet n b H ∪ G3QuadSet n b H).Finite :=
    (baseSet_finite n hb H).subset (by
      rintro g (⟨hg, hH', -⟩ | ⟨hg, hH', -⟩) <;> exact ⟨hg.le, hH'⟩)
  have hHp : 0 ≤ H ^ (n - 1) := by positivity
  calc ((G3Set n b H).ncard : ℝ) ≤ ((G3RatSet n b H ∪ G3QuadSet n b H).ncard : ℝ) := by
        exact_mod_cast Set.ncard_le_ncard hsub hfin
    _ ≤ ((G3RatSet n b H).ncard : ℝ) + (G3QuadSet n b H).ncard := by
        exact_mod_cast Set.ncard_union_le _ _
    _ ≤ C1 * H ^ (n - 1) + C2 * H ^ (n - 1) := add_le_add (h1 H (by linarith)) (h2 H hH)
    _ ≤ |C1| * H ^ (n - 1) + |C2| * H ^ (n - 1) := by
        gcongr <;> exact le_abs_self _
    _ = _ := by ring

/-- **Theorem 5.1, (5.1)** (in the weak form needed). -/
theorem g3Bound_of (n : ℕ) (hn : 5 ≤ n) (hodd : Odd n) {b : ℤ} (hb : b ≠ 0) : G3Bound n b := by
  obtain ⟨C, hC, h⟩ := g3_bound_aux n hn hodd hb
  refine ⟨C, fun H hH => (h H hH).trans ?_⟩
  have : H ^ (n - 1) ≤ H ^ n := pow_le_pow_right₀ (by linarith) (by omega)
  gcongr

/-- **Theorem 5.1, (5.2)** (in the weak form needed). -/
theorem g3BoundMonic_of (n : ℕ) (hn : 5 ≤ n) (hodd : Odd n) {b : ℤ} (hb : b ≠ 0) :
    G3BoundMonic n b := by
  obtain ⟨C, hC, h⟩ := g3_bound_aux n hn hodd hb
  refine ⟨C, fun H hH => le_trans ?_ (h H hH)⟩
  have hsub : G3Set n b H ⊆ baseSet n b H := fun g hg => by
    obtain ⟨h1, h2, -⟩ := hg; exact ⟨h1.le, h2⟩
  have hfin := (baseSet_finite n hb H).subset hsub
  exact_mod_cast Set.ncard_le_ncard (s := {g | g ∈ G3Set n b H ∧ g.Monic})
    (fun g hg => hg.1) hfin

end BTwisted
