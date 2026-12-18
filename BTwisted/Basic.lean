import BTwisted.Components
import BTwisted.Bounds
import BTwisted.Kummer

/-!
# Basic algebraic and counting facts about `τ_b`

Statements used by the assembly of the main theorem. Proofs are in this file
(or, for the Galois-theoretic ones, in `BTwisted.Kummer`).
-/

open Polynomial

namespace BTwisted

theorem isBRecip_tau {n : ℕ} {b : ℤ} {g : ℤ[X]} (hg : g.natDegree = n) :
    IsBRecip n b (tau n b g) := by
  refine ⟨?_, fun i hi => (recipC_tau n b g).2 i hi⟩
  by_cases hg0 : g = 0
  · subst hg0
    simp at hg
    simp [← hg]
  · rw [natDegree_tau b hg.le hg0, hg]
    ring

theorem tau_injOn (n : ℕ) (b : ℤ) : Set.InjOn (tau n b) {g | g.natDegree ≤ n} :=
  tau_injOn' n b

theorem exists_tau_of_isBRecip {n : ℕ} {b : ℤ} {f : ℤ[X]} (hf : IsBRecip n b f) :
    ∃ g, g.natDegree = n ∧ tau n b g = f := by
  obtain ⟨g, hg, rfl⟩ := exists_tau_of_recipC' (show RecipC n b f from ⟨hf.1.le, hf.2⟩)
  refine ⟨g, ?_, rfl⟩
  by_cases hg0 : g = 0
  · subst hg0
    have := hf.1
    simp at this
    simp [this]
  · have := hf.1
    rw [natDegree_tau b hg hg0] at this
    omega

theorem monic_tau_iff {n : ℕ} {b : ℤ} {g : ℤ[X]} (hg : g.natDegree = n) :
    (tau n b g).Monic ↔ g.Monic :=
  monic_tau_iff' b hg

/-- The coefficients of `g` are bounded by a constant times `Ht_b(τ_b g)`. -/
theorem exists_coeff_bound (n : ℕ) {b : ℤ} (hb : b ≠ 0) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ g : ℤ[X], g.natDegree ≤ n → ∀ i,
      |((g.coeff i : ℤ) : ℝ)| ≤ C * htB n b (tau n b g) :=
  exists_coeff_bound' n hb

/-- `{g | deg g ≤ n, Ht_b(τ_b g) ≤ H}` lies in a box of side `O(H)`. -/
lemma baseSet_subset_rbox (n : ℕ) {b : ℤ} (hb : b ≠ 0) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ H : ℝ, baseSet n b H ⊆ rbox (n + 1) (K * H) := by
  obtain ⟨K, hK, h⟩ := exists_coeff_bound n hb
  refine ⟨K, hK, fun H g ⟨hg, hH⟩ => ⟨fun i hi => coeff_eq_zero_of_natDegree_lt (by omega),
    fun i => (h g hg i).trans (by gcongr)⟩⟩

theorem baseSet_finite (n : ℕ) {b : ℤ} (hb : b ≠ 0) (H : ℝ) : (baseSet n b H).Finite := by
  obtain ⟨K, -, h⟩ := baseSet_subset_rbox n hb
  exact (rbox_finite _ _).subset (h H)

/-- Polynomials of degree `< n` contribute `O(Hⁿ)`. -/
theorem lowDeg_bound (n : ℕ) {b : ℤ} (hb : b ≠ 0) :
    ∃ C : ℝ, ∀ H : ℝ, 1 ≤ H →
      (({g : ℤ[X] | g.natDegree < n ∧ htB n b (tau n b g) ≤ H}.ncard : ℕ) : ℝ) ≤ C * H ^ n := by
  obtain ⟨K, hK, h⟩ := exists_coeff_bound n hb
  refine ⟨(3 * K) ^ n, fun H hH => ?_⟩
  have hsub : {g : ℤ[X] | g.natDegree < n ∧ htB n b (tau n b g) ≤ H} ⊆ rbox n (K * H) :=
    fun g ⟨hg, hH'⟩ => ⟨fun i hi => coeff_eq_zero_of_natDegree_lt (by omega),
      fun i => (h g hg.le i).trans (by gcongr)⟩
  calc _ ≤ ((rbox n (K * H)).ncard : ℝ) := by
        exact_mod_cast Set.ncard_le_ncard hsub (rbox_finite _ _)
    _ ≤ (3 * (K * H)) ^ n := rbox_ncard_le n (by nlinarith)
    _ = (3 * K) ^ n * H ^ n := by ring

/-- Bhargava's bound, transferred to the height `Ht_b`. -/
theorem bh_bound (n : ℕ) (hn : 3 ≤ n) {b : ℤ} (hb : b ≠ 0) :
    ∃ C : ℝ, ∀ H : ℝ, 1 ≤ H →
      (({g : ℤ[X] | g.natDegree = n ∧ htB n b (tau n b g) ≤ H ∧
          Nat.card (toQ g).Gal ≠ n.factorial}.ncard : ℕ) : ℝ) ≤ C * H ^ n := by
  obtain ⟨K, hK, h⟩ := exists_coeff_bound n hb
  obtain ⟨CB, hCB⟩ := bhargava_nonmonic n hn
  refine ⟨CB * K ^ n, fun H hH => ?_⟩
  have hKH : 1 ≤ K * H := by nlinarith
  have hsub : {g : ℤ[X] | g.natDegree = n ∧ htB n b (tau n b g) ≤ H ∧
      Nat.card (toQ g).Gal ≠ n.factorial} ⊆ {g : ℤ[X] | g.natDegree = n ∧
        (∀ i, |(g.coeff i : ℝ)| ≤ K * H) ∧ Nat.card (toQ g).Gal ≠ n.factorial} :=
    fun g ⟨hg, hH', hG⟩ => ⟨hg, fun i => (h g hg.le i).trans (by gcongr), hG⟩
  have hfin : {g : ℤ[X] | g.natDegree = n ∧ (∀ i, |(g.coeff i : ℝ)| ≤ K * H) ∧
      Nat.card (toQ g).Gal ≠ n.factorial}.Finite :=
    (rbox_finite (n + 1) (K * H)).subset fun g ⟨hg, hc, _⟩ =>
      ⟨fun i hi => coeff_eq_zero_of_natDegree_lt (by omega), hc⟩
  calc _ ≤ _ := by exact_mod_cast Set.ncard_le_ncard hsub hfin
    _ ≤ CB * (K * H) ^ n := hCB _ hKH
    _ = CB * K ^ n * H ^ n := by ring

/-- Bhargava's monic bound, transferred to the height `Ht_b`. -/
theorem bh_bound_monic (n : ℕ) (hn : 3 ≤ n) {b : ℤ} (hb : b ≠ 0) :
    ∃ C : ℝ, ∀ H : ℝ, 1 ≤ H →
      (({g : ℤ[X] | g.Monic ∧ g.natDegree = n ∧ htB n b (tau n b g) ≤ H ∧
          Nat.card (toQ g).Gal ≠ n.factorial}.ncard : ℕ) : ℝ) ≤ C * H ^ (n - 1) := by
  obtain ⟨K, hK, h⟩ := exists_coeff_bound n hb
  obtain ⟨CB, hCB⟩ := bhargava_monic n hn
  refine ⟨CB * K ^ (n - 1), fun H hH => ?_⟩
  have hKH : 1 ≤ K * H := by nlinarith
  have hsub : {g : ℤ[X] | g.Monic ∧ g.natDegree = n ∧ htB n b (tau n b g) ≤ H ∧
      Nat.card (toQ g).Gal ≠ n.factorial} ⊆ {g : ℤ[X] | g.Monic ∧ g.natDegree = n ∧
        (∀ i, |(g.coeff i : ℝ)| ≤ K * H) ∧ Nat.card (toQ g).Gal ≠ n.factorial} :=
    fun g ⟨hm, hg, hH', hG⟩ => ⟨hm, hg, fun i => (h g hg.le i).trans (by gcongr), hG⟩
  have hfin : {g : ℤ[X] | g.Monic ∧ g.natDegree = n ∧ (∀ i, |(g.coeff i : ℝ)| ≤ K * H) ∧
      Nat.card (toQ g).Gal ≠ n.factorial}.Finite :=
    (rbox_finite (n + 1) (K * H)).subset fun g ⟨_, hg, hc, _⟩ =>
      ⟨fun i hi => coeff_eq_zero_of_natDegree_lt (by omega), hc⟩
  calc _ ≤ _ := by exact_mod_cast Set.ncard_le_ncard hsub hfin
    _ ≤ CB * (K * H) ^ (n - 1) := hCB _ hKH
    _ = CB * K ^ (n - 1) * H ^ (n - 1) := by ring

/-- If `G_g = Sₙ` and `ν_b(g) ≠ 0` then `f = τ_b(g)` is separable. -/
theorem tau_separable {n : ℕ} (hn : 1 ≤ n) {b : ℤ} (hb : b ≠ 0) {g : ℤ[X]} (hg : g.natDegree = n)
    (hS : Nat.card (toQ g).Gal = n.factorial) (hnu : nu n b g ≠ 0) :
    (toQ (tau n b g)).Separable :=
  tau_separable' hn hb hg hS hnu

/-- If `f = τ_b(g)` is separable then `ν_b(g) ≠ 0`. -/
theorem nu_ne_zero_of_separable {n : ℕ} {b : ℤ} (_hb : b ≠ 0) {g : ℤ[X]} (hg : g.natDegree = n)
    (hsep : (toQ (tau n b g)).Separable) : nu n b g ≠ 0 :=
  nu_ne_zero_of_separable' hg hsep

/-- (Easy direction of Lemma 2.4(a), by Kummer theory.) If `ν_b(g)` is a nonzero square, then
`#Gal(τ_b g) < 2ⁿ n!`. -/
theorem card_gal_tau_lt {n : ℕ} (hn : 1 ≤ n) {b : ℤ} {g : ℤ[X]} (hg : g.natDegree = n)
    (hS : Nat.card (toQ g).Gal = n.factorial)
    (hnu : nu n b g ≠ 0) (hsq : IsSquare (nu n b g)) :
    Nat.card (toQ (tau n b g)).Gal < 2 ^ n * n.factorial :=
  card_gal_tau_lt' hn hg hS hnu hsq

end BTwisted
