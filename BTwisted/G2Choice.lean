import BTwisted.G2Cover

/-!
# The local choices

At each prime `p` the sieve uses one of five local weights: the unpointed weight of Bhargava of
index `t` (choice `0`), or a pointed weight `w_{•1 1²}` / `w_{•1²}` with marked root `±2s`
(choices `1, 2` / `3, 4`), where `s` is a fixed square root of `b` modulo `p`.
-/

open Polynomial Classical

namespace BTwisted

/-- The constant in Bhargava's estimate. -/
noncomputable def bhC (n : ℕ) (mon : Bool) : ℝ := Classical.choose (bhargava_weight n mon)

lemma bhC_pos (n : ℕ) (mon : Bool) : 0 < bhC n mon :=
  (Classical.choose_spec (bhargava_weight n mon)).1

/-- Bhargava's weight of index `k` at `p` (zero when the hypotheses fail). -/
noncomputable def bhW (n : ℕ) (mon : Bool) (p : ℕ) [Fact p.Prime] (k : ℕ) :
    (Fin (mdim n mon) → ZMod p) → ℝ :=
  if h : n < p ∧ k ≤ n then
    Classical.choose ((Classical.choose_spec (bhargava_weight n mon)).2 p h.1 k h.2)
  else 0

lemma bhW_spec (n : ℕ) (mon : Bool) (p : ℕ) [Fact p.Prime] (k : ℕ) (hp : n < p) (hk : k ≤ n) :
    (∀ v, 0 ≤ bhW n mon p k v) ∧ (∀ v, IndexGE n k (polyOf n mon v) → 1 ≤ bhW n mon p k v) ∧
      ∀ h, ‖fhat (fun v => (bhW n mon p k v : ℂ)) h‖ ≤
        bhC n mon * (p : ℝ)⁻¹ ^ k * (if h = 0 then 1 else (p : ℝ) ^ (-(1 / 2 : ℝ))) := by
  unfold bhW
  rw [dif_pos ⟨hp, hk⟩]
  exact Classical.choose_spec ((Classical.choose_spec (bhargava_weight n mon)).2 p hp k hk)

/-- The marked root parameter of a choice: `s` for choices `1, 3`, `-s` for `2, 4`. -/
def chSign {p : ℕ} (j : Fin 5) (s : ZMod p) : ZMod p := if j.val = 1 ∨ j.val = 3 then s else -s

section Choice

variable (n : ℕ) (mon : Bool) {p : ℕ} [Fact p.Prime]


/-- The local weight of choice `j`. -/
noncomputable def wCh (j : Fin 5) (t : ℕ) (s : ZMod p) : (Fin (mdim n mon) → ZMod p) → ℝ :=
  if j.val = 0 then bhW n mon p t
  else if j.val ≤ 2 then wPt1 n mon (2 * chSign j s) else wPt2 n mon (2 * chSign j s)

/-- The subgroup of choice `j` (the main term of the Fourier transform lives on its annihilator). -/
noncomputable def UCh (j : Fin 5) (s : ZMod p) : AddSubgroup (Fin (mdim n mon) → ZMod p) :=
  if j.val = 0 then ⊤
  else if j.val ≤ 2 then divSub (mdim n mon) (X - C (2 * chSign j s))
  else divSub (mdim n mon) ((X - C (2 * chSign j s)) ^ 2)

lemma wCh_nonneg (hp : n < p) (j : Fin 5) (t : ℕ) (ht : t ≤ n) (s : ZMod p)
    (v : Fin (mdim n mon) → ZMod p) : 0 ≤ wCh n mon j t s v := by
  unfold wCh
  split_ifs
  · exact (bhW_spec n mon p t hp ht).1 v
  · unfold wPt1
    exact add_nonneg (Finset.sum_nonneg fun b _ => divW_nonneg _ _ _ _)
      (by split_ifs; exact le_refl _; exact wInf_nonneg _ _ _)
  · exact divW_nonneg _ _ _ _

/-- The uniform Fourier bound for the local choices. -/
theorem fourier_wCh (hn : 4 ≤ n) (hp : n < p) (j : Fin 5) (t : ℕ) (ht : t ≤ n)
    (hjt : j.val ≠ 0 → t = 2) (s : ZMod p) (h : Fin (mdim n mon) → ZMod p) :
    ‖fhat (fun v => (wCh n mon j t s v : ℂ)) h‖ ≤
      (bhC n mon + 2) * (p : ℝ)⁻¹ ^ t *
        ((if ∀ u ∈ UCh n mon j s, dotZ u h = 0 then 1 else 0) + (p : ℝ) ^ (-(1 / 2 : ℝ))) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hr : 0 ≤ (p : ℝ) ^ (-(1 / 2 : ℝ)) := by positivity
  have hpt : 0 ≤ (p : ℝ)⁻¹ ^ t := by positivity
  have hC := bhC_pos n mon
  have hI : ∀ (P : Prop) [Decidable P], 0 ≤ (if P then (1 : ℝ) else 0) := by
    intro P _; split_ifs <;> norm_num
  unfold wCh UCh
  by_cases h0 : j.val = 0
  · rw [if_pos h0, if_pos h0]
    refine ((bhW_spec n mon p t hp ht).2.2 h).trans ?_
    by_cases hh : h = 0
    · have hall : ∀ u ∈ (⊤ : AddSubgroup (Fin (mdim n mon) → ZMod p)), dotZ u h = 0 := by
        intro u _; rw [hh]; simp [dotZ]
      rw [if_pos hh, if_pos hall]
      have : bhC n mon * (p : ℝ)⁻¹ ^ t ≤ (bhC n mon + 2) * (p : ℝ)⁻¹ ^ t := by
        apply mul_le_mul_of_nonneg_right _ hpt; linarith
      have h3 : 0 ≤ (bhC n mon + 2) * (p : ℝ)⁻¹ ^ t * (p : ℝ) ^ (-(1 / 2 : ℝ)) :=
        mul_nonneg (by positivity) hr
      nlinarith
    · rw [if_neg hh]
      have : bhC n mon * (p : ℝ)⁻¹ ^ t * (p : ℝ) ^ (-(1 / 2 : ℝ)) ≤
          (bhC n mon + 2) * (p : ℝ)⁻¹ ^ t * (p : ℝ) ^ (-(1 / 2 : ℝ)) := by
        apply mul_le_mul_of_nonneg_right _ hr
        apply mul_le_mul_of_nonneg_right _ hpt; linarith
      have h2 : 0 ≤ (bhC n mon + 2) * (p : ℝ)⁻¹ ^ t *
          (if ∀ u ∈ (⊤ : AddSubgroup (Fin (mdim n mon) → ZMod p)), dotZ u h = 0 then 1 else 0) :=
        mul_nonneg (by positivity) (hI _)
      nlinarith
  rw [if_neg h0, if_neg h0, hjt h0]
  by_cases h1 : j.val ≤ 2
  · rw [if_pos h1, if_pos h1]
    have hp5 : 5 ≤ p := by omega
    refine (norm_fhat_wPt1_le (m := mdim n mon) n mon rfl hn hp5 _ h).trans ?_
    have : (0 : ℝ) ≤ (p : ℝ)⁻¹ ^ 2 * ((if ∀ u ∈ divSub (mdim n mon) (X - C (2 * chSign j s)),
        dotZ u h = 0 then 1 else 0) + (p : ℝ) ^ (-(1 / 2 : ℝ))) :=
      mul_nonneg (by positivity) (add_nonneg (hI _) hr)
    nlinarith
  · rw [if_neg h1, if_neg h1]
    have hm : 2 ≤ mdim n mon := by unfold mdim; split_ifs <;> omega
    refine (norm_fhat_wPt2_le (m := mdim n mon) n mon hm _ h).trans ?_
    have h1' : (0 : ℝ) ≤ (p : ℝ)⁻¹ ^ 2 := by positivity
    have := hI (∀ u ∈ divSub (mdim n mon) ((X - C (2 * chSign j s)) ^ 2), dotZ u h = 0)
    nlinarith [mul_nonneg h1' hr, mul_nonneg h1' this]

end Choice

/-- Discriminant exponents at `p > n` are at most `n - 1` (tame ramification). -/
lemma val_fdisc_le {n : ℕ} (hn : 2 ≤ n) {b : ℤ} {H : ℝ} {mon : Bool} {g : ℤ[X]}
    (hg : g ∈ G2Sub n b H mon) {p : ℕ} (hpp : p.Prime) (hpn : n < p) :
    padicValInt p (fdisc (rootField g)) ≤ n - 1 := by
  obtain ⟨⟨hgn, -, hS, -, -⟩, -⟩ := hg
  have hK := isSnField_rootField hn hgn hS
  haveI := hK.finiteDimensional
  have := serre_disc_bound (rootField g) hK.finrank_eq p hpp
  have h0 : padicValNat p n = 0 :=
    padicValNat.eq_zero_of_not_dvd (fun h => by have := Nat.le_of_dvd (by omega) h; omega)
  rw [h0, mul_zero, add_zero] at this
  exact this

/-- **Covering by the local choices.** -/
theorem choice_cover {n : ℕ} (hn : 4 ≤ n) {b : ℤ} {H : ℝ} {mon : Bool} {g : ℤ[X]}
    (hg : g ∈ G2Sub n b H mon) {p : ℕ} [hp : Fact p.Prime] (hpn : n < p) (hp2 : p ≠ 2)
    (e : ℕ) (he1 : 1 ≤ e) (he : e ≤ padicValInt p (fdisc (rootField g))) (s₀ : ZMod p)
    (hs₀ : (∃ s : ZMod p, s ^ 2 = (b : ZMod p)) → s₀ ^ 2 = (b : ZMod p)) :
    ∃ j : Fin 5, 1 ≤ wCh n mon j (max 2 e) s₀ (fun i => ((gvec (mdim n mon) g i : ℤ) : ZMod p)) ∧
      (j.val ≠ 0 → max 2 e = 2 ∧ s₀ ^ 2 = (b : ZMod p)) := by
  have hval := val_fdisc_le (by omega) hg hp.out hpn
  rcases local_cover hn hg hpn hp2 e he1 he with hI | ⟨he', s, hs, hw⟩
  · refine ⟨0, ?_, fun h => absurd rfl h⟩
    unfold wCh
    simp only [Fin.val_zero, if_true]
    exact (bhW_spec n mon p (max 2 e) hpn (by omega)).2.1 _ hI
  · have hs0 := hs₀ ⟨s, hs⟩
    have hmax : max 2 e = 2 := by omega
    have hpm : s = s₀ ∨ s = -s₀ := sq_eq_sq_iff_eq_or_eq_neg.1 (hs.trans hs0.symm)
    rcases hw with hw | hw
    · rcases hpm with rfl | rfl
      · refine ⟨1, ?_, fun _ => ⟨hmax, hs0⟩⟩
        unfold wCh chSign; simpa using hw
      · refine ⟨2, ?_, fun _ => ⟨hmax, hs0⟩⟩
        unfold wCh chSign; simpa using hw
    · rcases hpm with rfl | rfl
      · refine ⟨3, ?_, fun _ => ⟨hmax, hs0⟩⟩
        unfold wCh chSign; simpa using hw
      · refine ⟨4, ?_, fun _ => ⟨hmax, hs0⟩⟩
        unfold wCh chSign; simpa using hw

end BTwisted
