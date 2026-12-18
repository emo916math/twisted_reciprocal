import BTwisted.Basic
import BTwisted.ABOCrit

/-!
# Assembly of Theorem 1.1 (§5.1 of the paper)

From the `G₁` asymptotic (Theorem 3.1), the `G₂` and `G₃` bounds (Theorems 4.1 and 5.1),
Bhargava's theorem and the group theory of [ABO].
-/

open Polynomial

namespace BTwisted

/-- `ExcSet` is the image under `τ_b` of the corresponding set of trace polynomials. -/
theorem excSet_eq_image (n : ℕ) (b : ℤ) (H : ℝ) :
    ExcSet n b H = tau n b '' {g | g.natDegree = n ∧ (toQ (tau n b g)).Separable ∧
      htB n b (tau n b g) ≤ H ∧ Nat.card (toQ (tau n b g)).Gal ≠ 2 ^ n * n.factorial} := by
  ext f
  constructor
  · rintro ⟨hf, hsep, hH, hexc⟩
    obtain ⟨g, hg, rfl⟩ := exists_tau_of_isBRecip hf
    exact ⟨g, ⟨hg, hsep, hH, hexc⟩, rfl⟩
  · rintro ⟨g, ⟨hg, hsep, hH, hexc⟩, rfl⟩
    exact ⟨isBRecip_tau hg, hsep, hH, hexc⟩

theorem excSetMonic_eq_image (n : ℕ) (b : ℤ) (H : ℝ) :
    ExcSetMonic n b H = tau n b '' {g | g.Monic ∧ g.natDegree = n ∧
      (toQ (tau n b g)).Separable ∧ htB n b (tau n b g) ≤ H ∧
      Nat.card (toQ (tau n b g)).Gal ≠ 2 ^ n * n.factorial} := by
  ext f
  constructor
  · rintro ⟨⟨hf, hsep, hH, hexc⟩, hm⟩
    obtain ⟨g, hg, rfl⟩ := exists_tau_of_isBRecip hf
    exact ⟨g, ⟨(monic_tau_iff hg).1 hm, hg, hsep, hH, hexc⟩, rfl⟩
  · rintro ⟨g, ⟨hm, hg, hsep, hH, hexc⟩, rfl⟩
    exact ⟨⟨isBRecip_tau hg, hsep, hH, hexc⟩, (monic_tau_iff hg).2 hm⟩

/-- Elementary: if `|a - m| ≤ e₁` and `|s - a| ≤ e₂` then `|s - m| ≤ e₁ + e₂`. -/
private lemma abs_sub_le_of {s a m e₁ e₂ : ℝ} (h₁ : |a - m| ≤ e₁) (h₂ : |s - a| ≤ e₂) :
    |s - m| ≤ e₂ + e₁ := by
  calc |s - m| = |(s - a) + (a - m)| := by ring_nf
    _ ≤ |s - a| + |a - m| := abs_add_le _ _
    _ ≤ e₂ + e₁ := add_le_add h₂ h₁

/-- **Theorem 1.1, (1.3).** -/
theorem mainTheorem_nonmonic (n : ℕ) (hn : 4 ≤ n) (b : ℤ) (hb : b ≠ 0)
    (h1 : G1Asymptotic n b) (h2 : G2Bound n b) (h3 : Odd n → G3Bound n b) :
    MainTheoremNonmonic n b := by
  obtain ⟨C1, hC1⟩ := h1
  obtain ⟨C2, hC2⟩ := h2
  obtain ⟨CL, hCL⟩ := lowDeg_bound n hb
  obtain ⟨CB, hCB⟩ := bh_bound n (by omega) hb
  -- the `G₃` contribution, `0` for even `n`
  obtain ⟨C3, hC3⟩ : ∃ C3 : ℝ, ∀ H : ℝ, 2 ≤ H →
      (({g | g ∈ G3Set n b H ∧ Odd n}.ncard : ℕ) : ℝ) ≤ C3 * H ^ n := by
    by_cases hodd : Odd n
    · obtain ⟨C3, hC3⟩ := h3 hodd
      exact ⟨C3, fun H hH => by simpa [hodd] using hC3 H hH⟩
    · exact ⟨0, fun H hH => by simp [hodd]⟩
  refine ⟨C1 + (CB + C2 + C3 + CL), fun H hH => ?_⟩
  have hH1 : (1 : ℝ) ≤ H := by linarith
  set S := {g : ℤ[X] | g.natDegree = n ∧ (toQ (tau n b g)).Separable ∧
      htB n b (tau n b g) ≤ H ∧ Nat.card (toQ (tau n b g)).Gal ≠ 2 ^ n * n.factorial} with hS
  set A := G1Set n b H
  set Bh := {g : ℤ[X] | g.natDegree = n ∧ htB n b (tau n b g) ≤ H ∧
          Nat.card (toQ g).Gal ≠ n.factorial}
  set L := {g : ℤ[X] | g.natDegree < n ∧ htB n b (tau n b g) ≤ H}
  set T2 := G2Set n b H
  set T3 := {g | g ∈ G3Set n b H ∧ Odd n}
  have hfin : (baseSet n b H).Finite := baseSet_finite n hb H
  have hsub : ∀ s : Set ℤ[X], (∀ g ∈ s, g.natDegree ≤ n ∧ htB n b (tau n b g) ≤ H) →
      s.Finite := fun s hs => hfin.subset fun g hg => hs g hg
  -- the cardinality of the exceptional set
  have hcard : (ExcSet n b H).ncard = S.ncard := by
    rw [excSet_eq_image]
    exact Set.InjOn.ncard_image ((tau_injOn n b).mono fun g hg => hg.1.le)
  -- upper inclusion
  have hup : S ⊆ A ∪ Bh ∪ T2 ∪ T3 := by
    rintro g ⟨hg, hsep, hH', hexc⟩
    have hnu := nu_ne_zero_of_separable hb hg hsep
    by_cases hG : Nat.card (toQ g).Gal = n.factorial
    · rcases abo_criterion n (by omega) b hb g hg hG hsep hexc with h | h | ⟨hodd, h⟩
      · exact Or.inl (Or.inl (Or.inl ⟨hg.le, hH', hnu, h⟩))
      · exact Or.inl (Or.inr ⟨hg, hH', hG, hnu, h⟩)
      · exact Or.inr ⟨⟨hg, hH', hG, hsep, h⟩, hodd⟩
    · exact Or.inl (Or.inl (Or.inr ⟨hg, hH', hG⟩))
  -- lower inclusion
  have hlow : A ⊆ S ∪ Bh ∪ L := by
    rintro g ⟨hg, hH', hnu, hsq⟩
    rcases hg.lt_or_eq with hlt | heq
    · exact Or.inr ⟨hlt, hH'⟩
    · by_cases hG : Nat.card (toQ g).Gal = n.factorial
      · refine Or.inl (Or.inl ⟨heq, tau_separable (by omega) hb heq hG hnu, hH', ?_⟩)
        exact (card_gal_tau_lt (by omega) heq hG hnu hsq).ne
      · exact Or.inl (Or.inr ⟨heq, hH', hG⟩)
  have hS_le : (S.ncard : ℝ) ≤ A.ncard + Bh.ncard + T2.ncard + T3.ncard := by
    have h0 : S.ncard ≤ (A ∪ Bh ∪ T2 ∪ T3).ncard :=
      Set.ncard_le_ncard hup (hsub _ (by
        rintro g (((⟨h1, h2, -⟩ | ⟨h1, h2, -⟩) | ⟨h1, h2, -⟩) | ⟨⟨h1, h2, -⟩, -⟩) <;>
          exact ⟨by omega, h2⟩))
    have h1 := Set.ncard_union_le (A ∪ Bh ∪ T2) T3
    have h2 := Set.ncard_union_le (A ∪ Bh) T2
    have h3 := Set.ncard_union_le A Bh
    exact_mod_cast h0.trans (by omega)
  have hA_le : (A.ncard : ℝ) ≤ S.ncard + Bh.ncard + L.ncard := by
    have h0 : A.ncard ≤ (S ∪ Bh ∪ L).ncard :=
      Set.ncard_le_ncard hlow (hsub _ (by
        rintro g ((⟨h1, -, h2, -⟩ | ⟨h1, h2, -⟩) | ⟨h1, h2⟩) <;> exact ⟨by omega, h2⟩))
    have h1 := Set.ncard_union_le (S ∪ Bh) L
    have h2 := Set.ncard_union_le S Bh
    exact_mod_cast h0.trans (by omega)
  have hBh := hCB H hH1
  have hL := hCL H hH1
  have hT2 := hC2 H hH
  have hT3 := hC3 H hH
  have hT2' : (0 : ℝ) ≤ T2.ncard := Nat.cast_nonneg _
  have hT3' : (0 : ℝ) ≤ T3.ncard := Nat.cast_nonneg _
  have hBh' : (0 : ℝ) ≤ Bh.ncard := Nat.cast_nonneg _
  have hL' : (0 : ℝ) ≤ L.ncard := Nat.cast_nonneg _
  have hdiff : |(S.ncard : ℝ) - A.ncard| ≤ (CB + C2 + C3 + CL) * H ^ n := by
    rw [abs_le]; constructor <;> nlinarith
  rw [hcard]
  have := abs_sub_le_of (hC1 H hH) hdiff
  linarith

/-- **Theorem 1.1, (1.4).** -/
theorem mainTheorem_monic (n : ℕ) (hn : 4 ≤ n) (b : ℤ) (hb : b ≠ 0)
    (h1 : G1AsymptoticMonic n b) (h2 : G2BoundMonic n b) (h3 : Odd n → G3BoundMonic n b) :
    MainTheoremMonic n b := by
  obtain ⟨C1, hC1⟩ := h1
  obtain ⟨C2, hC2⟩ := h2
  obtain ⟨CB, hCB⟩ := bh_bound_monic n (by omega) hb
  obtain ⟨C3, hC3⟩ : ∃ C3 : ℝ, ∀ H : ℝ, 2 ≤ H →
      (({g | (g ∈ G3Set n b H ∧ g.Monic) ∧ Odd n}.ncard : ℕ) : ℝ) ≤ C3 * H ^ (n - 1) := by
    by_cases hodd : Odd n
    · obtain ⟨C3, hC3⟩ := h3 hodd
      exact ⟨C3, fun H hH => by simpa [hodd] using hC3 H hH⟩
    · exact ⟨0, fun H hH => by simp [hodd]⟩
  refine ⟨C1 + (CB + C2 + C3), fun H hH => ?_⟩
  have hH1 : (1 : ℝ) ≤ H := by linarith
  set S := {g : ℤ[X] | g.Monic ∧ g.natDegree = n ∧ (toQ (tau n b g)).Separable ∧
      htB n b (tau n b g) ≤ H ∧ Nat.card (toQ (tau n b g)).Gal ≠ 2 ^ n * n.factorial}
  set A := G1SetMonic n b H
  set Bh := {g : ℤ[X] | g.Monic ∧ g.natDegree = n ∧ htB n b (tau n b g) ≤ H ∧
          Nat.card (toQ g).Gal ≠ n.factorial}
  set T2 := {g | g ∈ G2Set n b H ∧ g.Monic}
  set T3 := {g | (g ∈ G3Set n b H ∧ g.Monic) ∧ Odd n}
  have hfin : (baseSet n b H).Finite := baseSet_finite n hb H
  have hsub : ∀ s : Set ℤ[X], (∀ g ∈ s, g.natDegree ≤ n ∧ htB n b (tau n b g) ≤ H) →
      s.Finite := fun s hs => hfin.subset fun g hg => hs g hg
  have hcard : (ExcSetMonic n b H).ncard = S.ncard := by
    rw [excSetMonic_eq_image]
    exact Set.InjOn.ncard_image ((tau_injOn n b).mono fun g hg => hg.2.1.le)
  have hup : S ⊆ A ∪ Bh ∪ T2 ∪ T3 := by
    rintro g ⟨hm, hg, hsep, hH', hexc⟩
    have hnu := nu_ne_zero_of_separable hb hg hsep
    by_cases hG : Nat.card (toQ g).Gal = n.factorial
    · rcases abo_criterion n (by omega) b hb g hg hG hsep hexc with h | h | ⟨hodd, h⟩
      · exact Or.inl (Or.inl (Or.inl ⟨hm, hg, hH', hnu, h⟩))
      · exact Or.inl (Or.inr ⟨⟨hg, hH', hG, hnu, h⟩, hm⟩)
      · exact Or.inr ⟨⟨⟨hg, hH', hG, hsep, h⟩, hm⟩, hodd⟩
    · exact Or.inl (Or.inl (Or.inr ⟨hm, hg, hH', hG⟩))
  have hlow : A ⊆ S ∪ Bh := by
    rintro g ⟨hm, hg, hH', hnu, hsq⟩
    by_cases hG : Nat.card (toQ g).Gal = n.factorial
    · exact Or.inl ⟨hm, hg, tau_separable (by omega) hb hg hG hnu, hH',
        (card_gal_tau_lt (by omega) hg hG hnu hsq).ne⟩
    · exact Or.inr ⟨hm, hg, hH', hG⟩
  have hS_le : (S.ncard : ℝ) ≤ A.ncard + Bh.ncard + T2.ncard + T3.ncard := by
    have h0 : S.ncard ≤ (A ∪ Bh ∪ T2 ∪ T3).ncard :=
      Set.ncard_le_ncard hup (hsub _ (by
        rintro g (((⟨-, h1, h2, -⟩ | ⟨-, h1, h2, -⟩) | ⟨⟨h1, h2, -⟩, -⟩) |
            ⟨⟨⟨h1, h2, -⟩, -⟩, -⟩) <;> exact ⟨by omega, h2⟩))
    have h1 := Set.ncard_union_le (A ∪ Bh ∪ T2) T3
    have h2 := Set.ncard_union_le (A ∪ Bh) T2
    have h3 := Set.ncard_union_le A Bh
    exact_mod_cast h0.trans (by omega)
  have hA_le : (A.ncard : ℝ) ≤ S.ncard + Bh.ncard := by
    have h0 : A.ncard ≤ (S ∪ Bh).ncard :=
      Set.ncard_le_ncard hlow (hsub _ (by
        rintro g (⟨-, h1, -, h2, -⟩ | ⟨-, h1, h2, -⟩) <;> exact ⟨by omega, h2⟩))
    have h2 := Set.ncard_union_le S Bh
    exact_mod_cast h0.trans (by omega)
  have hBh := hCB H hH1
  have hT2 := hC2 H hH
  have hT3 := hC3 H hH
  have hT2' : (0 : ℝ) ≤ T2.ncard := Nat.cast_nonneg _
  have hT3' : (0 : ℝ) ≤ T3.ncard := Nat.cast_nonneg _
  have hBh' : (0 : ℝ) ≤ Bh.ncard := Nat.cast_nonneg _
  have hdiff : |(S.ncard : ℝ) - A.ncard| ≤ (CB + C2 + C3) * H ^ (n - 1) := by
    rw [abs_le]; constructor <;> nlinarith
  rw [hcard]
  have := abs_sub_le_of (hC1 H hH) hdiff
  linarith

end BTwisted
