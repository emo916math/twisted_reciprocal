import BTwisted.G2Fourier

/-!
# Dual sums over separated sets

The dual side of the sieve (`sieve_bound`) is a sum of `∏ᵢ (1 + cabs(hᵢ)/ρ)^{-2}` over the
frequencies `h` allowed by the local conditions. These form a subgroup whose nonzero elements are
large, hence a separated set; this file bounds such sums by `(4 + 2ρ/s)^k`.
-/

open Finset

namespace BTwisted

lemma sum_inv_sq_le_aux (a : ℝ) (ha : 0 < a) (J : ℕ) :
    ∑ j ∈ range (J + 1), (1 / (1 + j * a) ^ 2 : ℝ) ≤ 1 + (1 - 1 / (1 + J * a)) / a := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [sum_range_succ]
    have h0 : (0 : ℝ) < 1 + J * a := by positivity
    have h1 : (0 : ℝ) < 1 + (J + 1 : ℕ) * a := by positivity
    have step : 1 / (1 + ((J + 1 : ℕ) : ℝ) * a) ^ 2 ≤
        (1 / (1 + J * a) - 1 / (1 + ((J + 1 : ℕ) : ℝ) * a)) / a := by
      set x : ℝ := 1 + J * a
      set y : ℝ := 1 + ((J + 1 : ℕ) : ℝ) * a
      have hyx : y = x + a := by simp only [x, y]; push_cast; ring
      have : (1 / x - 1 / y) / a = 1 / (x * y) := by
        rw [hyx]; field_simp; ring
      rw [this]
      apply one_div_le_one_div_of_le (by positivity)
      rw [sq]; exact mul_le_mul_of_nonneg_right (by rw [hyx]; linarith) h1.le
    calc ∑ j ∈ range (J + 1), (1 / (1 + j * a) ^ 2 : ℝ) + 1 / (1 + ((J + 1 : ℕ) : ℝ) * a) ^ 2
        ≤ 1 + (1 - 1 / (1 + J * a)) / a +
            (1 / (1 + J * a) - 1 / (1 + ((J + 1 : ℕ) : ℝ) * a)) / a := add_le_add ih step
      _ = 1 + (1 - 1 / (1 + ((J + 1 : ℕ) : ℝ) * a)) / a := by ring

/-- `∑_{j<J} (1 + j a)^{-2} ≤ 1 + 1/a`. -/
lemma sum_inv_sq_le_dual (a : ℝ) (ha : 0 < a) (J : ℕ) :
    ∑ j ∈ range J, (1 / (1 + j * a) ^ 2 : ℝ) ≤ 1 + 1 / a := by
  rcases J with _ | J
  · simp; positivity
  · refine (sum_inv_sq_le_aux a ha J).trans ?_
    have : 0 ≤ 1 / (1 + J * a) := by positivity
    have : (1 - 1 / (1 + J * a)) / a ≤ 1 / a := by
      apply div_le_div_of_nonneg_right (by linarith) ha.le
    linarith

/-- The one-dimensional cell sum: `∑_{|t| ≤ J} g(t) ≤ 4 + 2/a`, where
`g(t) = (1 + (|t|-1)₊ a)^{-2}`. -/
lemma sum_cell_le (a : ℝ) (ha : 0 < a) (J : ℕ) :
    ∑ t ∈ Icc (-(J : ℤ)) J, (1 / (1 + (max (|t| - 1) 0 : ℤ) * a) ^ 2 : ℝ) ≤ 4 + 2 / a := by
  set g : ℤ → ℝ := fun t => 1 / (1 + (max (|t| - 1) 0 : ℤ) * a) ^ 2
  have hg0 : ∀ t, 0 ≤ g t := fun t => by positivity
  have hgneg : ∀ t, g (-t) = g t := fun t => by simp [g, abs_neg]
  have hsub : Icc (-(J : ℤ)) J ⊆ Icc 0 (J : ℤ) ∪ (Icc 0 (J : ℤ)).image (fun t => -t) := by
    intro t ht
    rw [mem_Icc] at ht
    rw [mem_union, mem_Icc, mem_image]
    by_cases h : 0 ≤ t
    · left; exact ⟨h, ht.2⟩
    · right; exact ⟨-t, by rw [mem_Icc]; omega, by ring⟩
  have hhalf : ∑ t ∈ Icc 0 (J : ℤ), g t ≤ 2 + 1 / a := by
    have : ∑ t ∈ Icc 0 (J : ℤ), g t = ∑ u ∈ range (J + 1), g u := by
      have hI : Icc 0 (J : ℤ) = (range (J + 1)).image (fun u : ℕ => (u : ℤ)) := by
        ext t
        simp only [mem_Icc, mem_image, mem_range]
        constructor
        · rintro ⟨h0, h1⟩; exact ⟨t.toNat, by omega, by omega⟩
        · rintro ⟨u, hu, rfl⟩; omega
      rw [hI, sum_image (fun x _ y _ h => by exact_mod_cast h)]
    rw [this, sum_range_succ']
    have hshift : ∀ u : ℕ, g ((u + 1 : ℕ) : ℤ) = 1 / (1 + u * a) ^ 2 := by
      intro u
      simp only [g]
      congr 3
      have : max (|((u + 1 : ℕ) : ℤ)| - 1) 0 = (u : ℤ) := by
        rw [abs_of_nonneg (by positivity)]; push_cast; omega
      rw [this]; push_cast; ring
    simp only [hshift]
    have hg00 : g ((0 : ℕ) : ℤ) = 1 := by simp [g]
    rw [hg00]
    have := sum_inv_sq_le_dual a ha J
    linarith
  calc ∑ t ∈ Icc (-(J : ℤ)) J, g t
      ≤ ∑ t ∈ Icc 0 (J : ℤ) ∪ (Icc 0 (J : ℤ)).image (fun t => -t), g t :=
        sum_le_sum_of_subset_of_nonneg hsub (fun t _ _ => hg0 t)
    _ ≤ ∑ t ∈ Icc 0 (J : ℤ), g t + ∑ t ∈ (Icc 0 (J : ℤ)).image (fun t => -t), g t := by
        rw [← sum_union_inter]
        have : 0 ≤ ∑ t ∈ Icc 0 (J : ℤ) ∩ (Icc 0 (J : ℤ)).image (fun t => -t), g t :=
          sum_nonneg fun t _ => hg0 t
        linarith
    _ = ∑ t ∈ Icc 0 (J : ℤ), g t + ∑ t ∈ Icc 0 (J : ℤ), g t := by
        rw [sum_image (fun x _ y _ h => neg_injective h)]
        simp only [hgneg]
    _ ≤ 4 + 2 / a := by have : 2 / a = 2 * (1 / a) := by ring
                        linarith

lemma cell_bound (z : ℤ) {s : ℕ} (hs : 1 ≤ s) :
    (max (|z / (s : ℤ)| - 1) 0 : ℤ) * s ≤ |z| := by
  have hs' : (0 : ℤ) < s := by exact_mod_cast hs
  have hz := Int.mul_ediv_add_emod z s
  have hr0 := Int.emod_nonneg z hs'.ne'
  have hr1 := Int.emod_lt_of_pos z hs'
  set j := z / (s : ℤ)
  set r := z % (s : ℤ)
  rcases le_or_gt 0 j with hj | hj
  · rw [abs_of_nonneg hj]
    have hz0 : 0 ≤ z := by nlinarith
    rw [abs_of_nonneg hz0]
    rcases le_or_gt (j - 1) 0 with h | h
    · rw [max_eq_right h]; simpa using hz0
    · rw [max_eq_left h.le]; nlinarith
  · rw [abs_of_neg hj]
    have hz0 : z < 0 := by nlinarith
    rw [abs_of_neg hz0, max_eq_left (by omega)]
    nlinarith

/-- **Separated sums in `ℤᵏ`.** If any two distinct points of `Z` differ by at least `sᵢ` in
some coordinate `i`, then `∑_{z ∈ Z} ∏ᵢ (1 + |zᵢ|/ρ)^{-2} ≤ ∏ᵢ (4 + 2ρ/sᵢ)`. -/
theorem sep_sum_int {k : ℕ} (Z : Finset (Fin k → ℤ)) {s : Fin k → ℕ} (hs : ∀ i, 1 ≤ s i) {ρ : ℝ}
    (hρ : 0 < ρ) (hsep : ∀ x ∈ Z, ∀ y ∈ Z, x ≠ y → ∃ i, (s i : ℤ) ≤ |x i - y i|) :
    ∑ z ∈ Z, ∏ i, (1 / (1 + |(z i : ℝ)| / ρ) ^ 2) ≤ ∏ i, (4 + 2 * ρ / s i) := by
  classical
  have hs' : ∀ i, (0 : ℤ) < s i := fun i => by exact_mod_cast hs i
  have hsR : ∀ i, (0 : ℝ) < s i := fun i => by exact_mod_cast hs i
  set a : Fin k → ℝ := fun i => s i / ρ
  have ha : ∀ i, 0 < a i := fun i => div_pos (hsR i) hρ
  set g : Fin k → ℤ → ℝ := fun i t => 1 / (1 + (max (|t| - 1) 0 : ℤ) * a i) ^ 2
  set cell : (Fin k → ℤ) → (Fin k → ℤ) := fun z i => z i / (s i : ℤ)
  have hinj : Set.InjOn cell Z := by
    intro x hx y hy hxy
    by_contra hne
    obtain ⟨i, hi⟩ := hsep x hx y hy hne
    have h := congrFun hxy i
    simp only [cell] at h
    have e1 := Int.mul_ediv_add_emod (x i) (s i)
    have e2 := Int.mul_ediv_add_emod (y i) (s i)
    have := Int.emod_nonneg (x i) (hs' i).ne'
    have := Int.emod_lt_of_pos (x i) (hs' i)
    have := Int.emod_nonneg (y i) (hs' i).ne'
    have := Int.emod_lt_of_pos (y i) (hs' i)
    rw [h] at e1
    have : |x i - y i| < s i := by rw [abs_lt]; constructor <;> linarith
    omega
  have hpt : ∀ z, ∏ i, (1 / (1 + |(z i : ℝ)| / ρ) ^ 2) ≤ ∏ i, g i (cell z i) := by
    intro z
    apply Finset.prod_le_prod₀ (fun i _ => by positivity)
    intro i _
    simp only [g, cell]
    apply one_div_le_one_div_of_le (by positivity)
    have hcb := cell_bound (z i) (hs i)
    have : ((max (|z i / (s i : ℤ)| - 1) 0 : ℤ) : ℝ) * a i ≤ |(z i : ℝ)| / ρ := by
      simp only [a]
      rw [← mul_div_assoc, div_le_div_iff_of_pos_right hρ]
      rw [← Int.cast_abs]
      exact_mod_cast hcb
    have h0 : (0 : ℝ) ≤ ((max (|z i / (s i : ℤ)| - 1) 0 : ℤ) : ℝ) * a i := by
      apply mul_nonneg _ (ha i).le; exact_mod_cast le_max_right _ _
    gcongr
  have hg0 : ∀ i t, 0 ≤ g i t := fun i t => by simp only [g]; positivity
  set J : ℕ := ∑ z ∈ Z, ∑ i, (cell z i).natAbs
  have hJ : ∀ z ∈ Z, ∀ i, cell z i ∈ Icc (-(J : ℤ)) J := by
    intro z hz i
    have h1 : (cell z i).natAbs ≤ ∑ i, (cell z i).natAbs :=
      Finset.single_le_sum (f := fun i => (cell z i).natAbs) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)
    have h2 : ∑ i, (cell z i).natAbs ≤ J :=
      Finset.single_le_sum (f := fun z => ∑ i, (cell z i).natAbs) (fun _ _ => Nat.zero_le _) hz
    rw [mem_Icc]
    omega
  calc ∑ z ∈ Z, ∏ i, (1 / (1 + |(z i : ℝ)| / ρ) ^ 2)
      ≤ ∑ z ∈ Z, ∏ i, g i (cell z i) := sum_le_sum fun z _ => hpt z
    _ = ∑ c ∈ Z.image cell, ∏ i, g i (c i) := by rw [sum_image hinj]
    _ ≤ ∑ c ∈ Fintype.piFinset (fun _ : Fin k => Icc (-(J : ℤ)) J), ∏ i, g i (c i) := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro c hc
          obtain ⟨z, hz, rfl⟩ := mem_image.1 hc
          rw [Fintype.mem_piFinset]
          exact hJ z hz
        · intro c _ _; exact prod_nonneg fun i _ => hg0 _ _
    _ = ∏ i : Fin k, ∑ t ∈ Icc (-(J : ℤ)) J, g i t := by rw [Finset.prod_univ_sum]
    _ ≤ ∏ i : Fin k, (4 + 2 * ρ / s i) := by
        apply Finset.prod_le_prod₀ (fun i _ => sum_nonneg fun t _ => hg0 i t)
        intro i _
        have e : 2 / a i = 2 * ρ / s i := by simp only [a]; field_simp
        rw [← e]; exact sum_cell_le (a i) (ha i) J

/-! ### Transfer to `ZMod N` -/

section ZModLift

variable {N : ℕ} [NeZero N]

/-- The centered integer lift of a residue. -/
def clift (c : ZMod N) : ℤ := if c.val ≤ N - c.val then (c.val : ℤ) else (c.val : ℤ) - N

lemma clift_cast (c : ZMod N) : ((clift c : ℤ) : ZMod N) = c := by
  unfold clift
  split_ifs <;> simp

lemma abs_clift (c : ZMod N) : |clift c| = (cabs c : ℤ) := by
  have hv := ZMod.val_lt c
  unfold clift cabs
  split_ifs with h
  · rw [abs_of_nonneg (by positivity), min_eq_left h]
  · push_neg at h
    rw [abs_of_neg (by omega), min_eq_right h.le]
    push_cast [Nat.cast_sub hv.le]; ring

lemma cabs_le_cast_abs (c : ZMod N) (z : ℤ) (hz : (z : ZMod N) = c) : (cabs c : ℤ) ≤ |z| := by
  subst hz
  rcases le_or_gt 0 z with h | h
  · obtain ⟨u, rfl⟩ := Int.eq_ofNat_of_zero_le h
    simp only [Int.cast_natCast, cabs]
    have : ((u : ZMod N)).val ≤ u := by rw [ZMod.val_natCast]; exact Nat.mod_le _ _
    rw [abs_of_nonneg (by positivity)]
    exact_mod_cast (min_le_left _ _).trans this
  · obtain ⟨u, hu⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -z by omega)
    have hz : z = -(u : ℤ) := by omega
    subst hz
    simp only [Int.cast_neg, Int.cast_natCast, cabs]
    by_cases hu0 : (u : ZMod N) = 0
    · rw [hu0, neg_zero, ZMod.val_zero]; simp
    · rw [ZMod.neg_val, if_neg hu0]
      have h1 : ((u : ZMod N)).val ≤ u := by rw [ZMod.val_natCast]; exact Nat.mod_le _ _
      have h2 := ZMod.val_lt (u : ZMod N)
      have : min (N - (u : ZMod N).val) (N - (N - (u : ZMod N).val)) ≤ u := by
        refine (min_le_right _ _).trans ?_; omega
      rw [abs_neg, abs_of_nonneg (by positivity)]
      exact_mod_cast this

/-- **Separated sums in `(ℤ/N)ᵏ`.** -/
theorem sep_sum_zmod {k : ℕ} (S : Finset (Fin k → ZMod N)) {s : Fin k → ℕ} (hs : ∀ i, 1 ≤ s i)
    {ρ : ℝ} (hρ : 0 < ρ) (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∃ i, s i ≤ cabs (x i - y i)) :
    ∑ h ∈ S, ∏ i, (1 / (1 + (cabs (h i) : ℝ) / ρ) ^ 2) ≤ ∏ i, (4 + 2 * ρ / s i) := by
  classical
  set L : (Fin k → ZMod N) → (Fin k → ℤ) := fun h i => clift (h i)
  have hLinj : Set.InjOn L S := by
    intro x _ y _ hxy
    funext i
    have := congrFun hxy i
    simp only [L] at this
    rw [← clift_cast (x i), ← clift_cast (y i), this]
  have hval : ∀ h : Fin k → ZMod N, ∏ i, (1 / (1 + (cabs (h i) : ℝ) / ρ) ^ 2) =
      ∏ i, (1 / (1 + |((L h i : ℤ) : ℝ)| / ρ) ^ 2) := by
    intro h
    apply prod_congr rfl; intro i _
    simp only [L]
    rw [← Int.cast_abs, abs_clift]; simp
  calc ∑ h ∈ S, ∏ i, (1 / (1 + (cabs (h i) : ℝ) / ρ) ^ 2)
      = ∑ h ∈ S, ∏ i, (1 / (1 + |((L h i : ℤ) : ℝ)| / ρ) ^ 2) := sum_congr rfl fun h _ => hval h
    _ = ∑ z ∈ S.image L, ∏ i, (1 / (1 + |((z i : ℤ) : ℝ)| / ρ) ^ 2) :=
        (sum_image (f := fun z : Fin k → ℤ => ∏ i, (1 / (1 + |((z i : ℤ) : ℝ)| / ρ) ^ 2)) hLinj).symm
    _ ≤ ∏ i, (4 + 2 * ρ / s i) := by
        apply sep_sum_int _ hs hρ
        intro x hx y hy hne
        obtain ⟨x', hx', rfl⟩ := mem_image.1 hx
        obtain ⟨y', hy', rfl⟩ := mem_image.1 hy
        have hne' : x' ≠ y' := fun h => hne (h ▸ rfl)
        obtain ⟨i, hi⟩ := hsep x' hx' y' hy' hne'
        refine ⟨i, ?_⟩
        have := cabs_le_cast_abs (x' i - y' i) (L x' i - L y' i) (by
          simp only [L]; push_cast; rw [clift_cast, clift_cast])
        exact (by exact_mod_cast hi : (s i : ℤ) ≤ cabs (x' i - y' i)).trans this

end ZModLift

end BTwisted
