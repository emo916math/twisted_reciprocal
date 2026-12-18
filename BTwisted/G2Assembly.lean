import BTwisted.G2CaseI
import BTwisted.G2CaseIIIb
import BTwisted.G2Exc

/-!
# Theorem 4.1: assembly of the four cases

* exceptional polynomials (Lemma 4.4): `g2_exceptional`;
* Case I: `caseI_bound` (`G2CaseI`);
* Case II: `g2_caseII` (`G2`);
* Case III: `g2_caseIII`.
-/

open Polynomial

namespace BTwisted

/-- **Lemma 4.4**: exceptional `G₂`-polynomials number `O(H^{m-5/4} log H)`. -/
theorem g2_exceptional (n : ℕ) (hn : 4 ≤ n) {b : ℤ} (hb : b ≠ 0) (mon : Bool) :
    ∃ C : ℝ, ∀ H : ℝ, 2 ≤ H →
      (({g | g ∈ G2Sub n b H mon ∧ Exceptional b H g}.ncard : ℕ) : ℝ) ≤
        C * H ^ (mdim n mon - 1) := by
  by_cases hr : ∃ r : ℤ, 0 < r ∧ b = r ^ 2
  swap
  · refine ⟨0, fun H _ => ?_⟩
    have : {g | g ∈ G2Sub n b H mon ∧ Exceptional b H g} = ∅ := by
      ext g
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro _ ⟨r, hr0, hbr, _⟩
      exact hr ⟨r, hr0, hbr⟩
    rw [this, Set.ncard_empty]; simp
  obtain ⟨r, hr0, hbr⟩ := hr
  have h2r : (2 : ℤ) ≤ |2 * r| := by rw [abs_of_pos (by omega)]; omega
  have h2r' : (2 : ℤ) ≤ |-2 * r| := by rw [abs_of_neg (by omega)]; omega
  obtain ⟨C₁, h₁⟩ := exc_bound_a n hn hb mon hbr (Or.inl rfl) h2r
  obtain ⟨C₂, h₂⟩ := exc_bound_a n hn hb mon hbr (Or.inr rfl) h2r'
  refine ⟨C₁ + C₂, fun H hH => ?_⟩
  set S₁ := {g | g ∈ G2Sub n b H mon ∧
    H ^ ((7 : ℝ) / 8) < (Int.gcd (g.eval (2 * r)) (g.derivative.eval (2 * r)) : ℝ)}
  set S₂ := {g | g ∈ G2Sub n b H mon ∧
    H ^ ((7 : ℝ) / 8) < (Int.gcd (g.eval (-2 * r)) (g.derivative.eval (-2 * r)) : ℝ)}
  have hsub : {g | g ∈ G2Sub n b H mon ∧ Exceptional b H g} ⊆ S₁ ∪ S₂ := by
    intro g ⟨hg, r', hr', hbr', hex⟩
    have hrr : r' = r := by
      have : (r' - r) * (r' + r) = 0 := by
        have : r' ^ 2 = r ^ 2 := by rw [← hbr', ← hbr]
        linear_combination this
      rcases mul_eq_zero.1 this with h | h
      · omega
      · omega
    subst hrr
    rcases hex with h | h
    · exact Or.inl ⟨hg, h⟩
    · exact Or.inr ⟨hg, h⟩
  have hfin : (S₁ ∪ S₂).Finite :=
    (baseSet_finite n hb H).subset (Set.union_subset
      (fun g hg => g2Sub_subset_baseSet hg.1) (fun g hg => g2Sub_subset_baseSet hg.1))
  calc (({g | g ∈ G2Sub n b H mon ∧ Exceptional b H g}.ncard : ℕ) : ℝ)
      ≤ ((S₁ ∪ S₂).ncard : ℝ) := by exact_mod_cast Set.ncard_le_ncard hsub hfin
    _ ≤ (S₁.ncard : ℝ) + S₂.ncard := by exact_mod_cast Set.ncard_union_le _ _
    _ ≤ C₁ * H ^ (mdim n mon - 1) + C₂ * H ^ (mdim n mon - 1) := add_le_add (h₁ H hH) (h₂ H hH)
    _ = (C₁ + C₂) * H ^ (mdim n mon - 1) := by ring

/-- **Case I** (Lemma 4.5 and the squarefull tail). -/
theorem g2_caseI (n : ℕ) (hn : 4 ≤ n) {b : ℤ} (hb : b ≠ 0) (mon : Bool) :
    ∃ C : ℝ, ∀ H : ℝ, 2 ≤ H →
      (({g | g ∈ G2Sub n b H mon ∧ ¬ Exceptional b H g ∧ H ^ (2 + 4 * g2δ n) < (D0 g : ℝ) ∧
          (rad (D0 g) : ℝ) ≤ H ^ (1 + g2δ n)}.ncard : ℕ) : ℝ) ≤ C * H ^ (mdim n mon - 1) :=
  caseI_bound n hn hb mon

/-- **Case III** (large radical: the sieve with `R ∈ (H^{1+3δ/4}, H^{1+δ}]`, and the
double-discriminant argument when the large primes have product `> H`). -/
theorem g2_caseIII (n : ℕ) (hn : 4 ≤ n) {b : ℤ} (hb : b ≠ 0) (mon : Bool) :
    ∃ C : ℝ, ∀ H : ℝ, 2 ≤ H →
      (({g | g ∈ G2Sub n b H mon ∧ ¬ Exceptional b H g ∧ H ^ (2 + 4 * g2δ n) < (D0 g : ℝ) ∧
          H ^ (1 + g2δ n) < (rad (D0 g) : ℝ)}.ncard : ℕ) : ℝ) ≤ C * H ^ (mdim n mon - 1) := by
  obtain ⟨Ca, Ha, hHa1, ha⟩ := caseIIIa_bound n hn hb mon
  obtain ⟨Cb, Hb, hHb1, hb'⟩ := caseIIIb_bound n hn hb mon
  set H₀ := max Ha Hb
  set B₀ : ℝ := ((baseSet n b H₀).ncard : ℝ)
  refine ⟨max (Ca + Cb) B₀, fun H hH => ?_⟩
  set S := {g | g ∈ G2Sub n b H mon ∧ ¬ Exceptional b H g ∧ H ^ (2 + 4 * g2δ n) < (D0 g : ℝ) ∧
    H ^ (1 + g2δ n) < (rad (D0 g) : ℝ)}
  have hk : (1 : ℝ) ≤ H ^ (mdim n mon - 1) := one_le_pow₀ (by linarith)
  have hk0 : (0 : ℝ) ≤ H ^ (mdim n mon - 1) := by linarith
  by_cases hH₀ : H₀ ≤ H
  · set A := {g | g ∈ G2Sub n b H mon ∧ ¬ Exceptional b H g ∧
      H ^ (1 + g2δ n) < (rad (D0 g) : ℝ) ∧ ((∏ p ∈ bigPF n H g, p : ℕ) : ℝ) ≤ H}
    set B := {g | g ∈ G2Sub n b H mon ∧ H < ((∏ p ∈ bigPF n H g, p : ℕ) : ℝ)}
    have hsub : S ⊆ A ∪ B := by
      rintro g ⟨hg, hE, -, hR⟩
      by_cases hP : ((∏ p ∈ bigPF n H g, p : ℕ) : ℝ) ≤ H
      · exact Or.inl ⟨hg, hE, hR, hP⟩
      · exact Or.inr ⟨hg, lt_of_not_ge hP⟩
    have hfin : (A ∪ B).Finite := (baseSet_finite n hb H).subset (by
      rintro g (⟨hg, -⟩ | ⟨hg, -⟩) <;> exact g2Sub_subset_baseSet hg)
    have h1 : (S.ncard : ℝ) ≤ A.ncard + B.ncard := by
      have := (Set.ncard_le_ncard hsub hfin).trans (Set.ncard_union_le A B)
      exact_mod_cast this
    have h2 := ha H ((le_max_left _ _).trans hH₀)
    have h3 := hb' H ((le_max_right _ _).trans hH₀)
    calc (S.ncard : ℝ) ≤ Ca * H ^ (mdim n mon - 1) + Cb * H ^ (mdim n mon - 1) :=
          h1.trans (add_le_add h2 h3)
      _ = (Ca + Cb) * H ^ (mdim n mon - 1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) hk0
  · push_neg at hH₀
    have hsub : S ⊆ baseSet n b H₀ := by
      rintro g ⟨hg, -⟩
      obtain ⟨hd, hht⟩ := g2Sub_subset_baseSet hg
      exact ⟨hd, hht.trans hH₀.le⟩
    have h1 : (S.ncard : ℝ) ≤ B₀ := by
      simp only [B₀]; exact_mod_cast Set.ncard_le_ncard hsub (baseSet_finite n hb H₀)
    calc (S.ncard : ℝ) ≤ B₀ := h1
      _ ≤ B₀ * H ^ (mdim n mon - 1) := le_mul_of_one_le_right (by positivity) hk
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hk0

/-! ### Assembly -/

theorem g2Sub_bound (n : ℕ) (hn : 4 ≤ n) {b : ℤ} (hb : b ≠ 0) (mon : Bool) :
    ∃ C : ℝ, ∀ H : ℝ, 2 ≤ H → ((G2Sub n b H mon).ncard : ℝ) ≤ C * H ^ (mdim n mon - 1) := by
  obtain ⟨C0, h0⟩ := g2_exceptional n hn hb mon
  obtain ⟨C1, h1⟩ := g2_caseI n hn hb mon
  obtain ⟨C2, h2⟩ := g2_caseII n hn hb mon
  obtain ⟨C3, h3⟩ := g2_caseIII n hn hb mon
  refine ⟨C0 + C1 + C2 + C3, fun H hH => ?_⟩
  set δ := g2δ n
  set E := {g | g ∈ G2Sub n b H mon ∧ Exceptional b H g}
  set S1 := {g | g ∈ G2Sub n b H mon ∧ ¬ Exceptional b H g ∧ H ^ (2 + 4 * δ) < (D0 g : ℝ) ∧
    (rad (D0 g) : ℝ) ≤ H ^ (1 + δ)}
  set S2 := {g | g ∈ G2Sub n b H mon ∧ (D0 g : ℝ) ≤ H ^ (2 + 4 * δ)}
  set S3 := {g | g ∈ G2Sub n b H mon ∧ ¬ Exceptional b H g ∧ H ^ (2 + 4 * δ) < (D0 g : ℝ) ∧
    H ^ (1 + δ) < (rad (D0 g) : ℝ)}
  have hsub : G2Sub n b H mon ⊆ E ∪ S1 ∪ S2 ∪ S3 := by
    intro g hg
    by_cases hE : Exceptional b H g
    · exact Or.inl (Or.inl (Or.inl ⟨hg, hE⟩))
    by_cases hD : (D0 g : ℝ) ≤ H ^ (2 + 4 * δ)
    · exact Or.inl (Or.inr ⟨hg, hD⟩)
    push_neg at hD
    by_cases hR : (rad (D0 g) : ℝ) ≤ H ^ (1 + δ)
    · exact Or.inl (Or.inl (Or.inr ⟨hg, hE, hD, hR⟩))
    · exact Or.inr ⟨hg, hE, hD, lt_of_not_ge hR⟩
  have hfin : (E ∪ S1 ∪ S2 ∪ S3).Finite :=
    (baseSet_finite n hb H).subset (by
      rintro g (((⟨hg, -⟩ | ⟨hg, -⟩) | ⟨hg, -⟩) | ⟨hg, -⟩) <;> exact g2Sub_subset_baseSet hg)
  have hc : ((E ∪ S1 ∪ S2 ∪ S3).ncard : ℝ) ≤
      (E.ncard : ℝ) + S1.ncard + S2.ncard + S3.ncard := by
    have := Set.ncard_union_le (E ∪ S1 ∪ S2) S3
    have := Set.ncard_union_le (E ∪ S1) S2
    have := Set.ncard_union_le E S1
    have : (E ∪ S1 ∪ S2 ∪ S3).ncard ≤ E.ncard + S1.ncard + S2.ncard + S3.ncard := by omega
    exact_mod_cast this
  calc ((G2Sub n b H mon).ncard : ℝ) ≤ ((E ∪ S1 ∪ S2 ∪ S3).ncard : ℝ) := by
        exact_mod_cast Set.ncard_le_ncard hsub hfin
    _ ≤ _ := hc
    _ ≤ C0 * H ^ (mdim n mon - 1) + C1 * H ^ (mdim n mon - 1) + C2 * H ^ (mdim n mon - 1) +
          C3 * H ^ (mdim n mon - 1) := by
        gcongr
        · exact h0 H hH
        · exact h1 H hH
        · exact h2 H hH
        · exact h3 H hH
    _ = _ := by ring

/-- **Theorem 4.1, (4.1)**. -/
theorem g2Bound_of (n : ℕ) (hn : 4 ≤ n) {b : ℤ} (hb : b ≠ 0) : G2Bound n b := by
  obtain ⟨C, hC⟩ := g2Sub_bound n hn hb false
  refine ⟨C, fun H hH => ?_⟩
  have e : G2Sub n b H false = G2Set n b H := by ext g; simp [G2Sub]
  have := hC H hH
  rwa [e, show mdim n false - 1 = n by simp [mdim]] at this

/-- **Theorem 4.1, (4.2)**. -/
theorem g2BoundMonic_of (n : ℕ) (hn : 4 ≤ n) {b : ℤ} (hb : b ≠ 0) : G2BoundMonic n b := by
  obtain ⟨C, hC⟩ := g2Sub_bound n hn hb true
  refine ⟨C, fun H hH => ?_⟩
  have e : G2Sub n b H true = {g | g ∈ G2Set n b H ∧ g.Monic} := by ext g; simp [G2Sub]
  have := hC H hH
  rwa [e, show mdim n true - 1 = n - 1 by simp [mdim]] at this

end BTwisted
