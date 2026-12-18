import BTwisted.G2Coord

/-!
# Separation of the allowed frequencies

For `h ∈ (ℤ/R)^m` satisfying the local conditions at the primes of `ℓ`, every nonzero `h` has a
large coordinate. This feeds `dualSum_le`.

* A coordinate `hᵢ` that vanishes modulo every `p` in a set `S ⊆ ℓ` is a multiple of `∏_S p`,
  hence (if nonzero) has `cabs(hᵢ) ≥ ∏_S p`.
* For nonsquare `b`, a block `(h_a, h_b)` with `h_b ≡ 2s_p h_a` (`s_p² ≡ b`) at the pointed primes
  and `h_a ≡ h_b ≡ 0` at the others has `h_b² - 4b h_a²` divisible by `∏ p^{e_p}`
  (`e_p = 1` pointed, `2` otherwise), and nonzero; so `max(cabs h_a, cabs h_b)² ≥ ∏ p^{e_p}/K`.
-/

open Finset

namespace BTwisted

variable {R : ℕ} [NeZero R]

lemma le_cabs_of_dvd {d : ℕ} (hdR : d ∣ R) {c : ZMod R} (hdc : d ∣ c.val) (hc : c ≠ 0) :
    d ≤ cabs c := by
  have hv0 : c.val ≠ 0 := by rwa [ZMod.val_ne_zero]
  have hvR := ZMod.val_lt c
  unfold cabs
  apply le_min (Nat.le_of_dvd (Nat.pos_of_ne_zero hv0) hdc)
  exact Nat.le_of_dvd (by omega) (Nat.dvd_sub hdR hdc)

/-- Products of powers of distinct primes dividing an integer. -/
lemma prod_pow_dvd_int (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (e : ℕ → ℕ) (z : ℤ)
    (h : ∀ p ∈ S, (p : ℤ) ^ e p ∣ z) : ((∏ p ∈ S, p ^ e p : ℕ) : ℤ) ∣ z := by
  push_cast
  apply Finset.prod_dvd_of_coprime _ h
  intro p hp q hq hpq
  simp only [Function.onFun]
  rw [show ((p : ℤ) ^ e p) = ((p ^ e p : ℕ) : ℤ) by push_cast; rfl,
    show ((q : ℤ) ^ e q) = ((q ^ e q : ℕ) : ℤ) by push_cast; rfl, Nat.isCoprime_iff_coprime]
  exact Nat.Coprime.pow _ _ ((Nat.coprime_primes (hS p hp) (hS q hq)).2 hpq)

lemma cast_eq_zero_iff_dvd_val {p : ℕ} (c : ZMod R) : (ZMod.cast c : ZMod p) = 0 ↔ p ∣ c.val := by
  rw [ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff]

/-- A coordinate that vanishes modulo every prime of `S` is a multiple of `∏_S p`. -/
lemma prod_dvd_val (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (c : ZMod R)
    (h : ∀ p ∈ S, (ZMod.cast c : ZMod p) = 0) : (∏ p ∈ S, p) ∣ c.val :=
  Finset.prod_primes_dvd c.val (fun p hp => Nat.prime_iff.1 (hS p hp))
    (fun p hp => (cast_eq_zero_iff_dvd_val c).1 (h p hp))

/-- **Separation from coordinate conditions.** Suppose that at each `p ∈ ℓ` all coordinates
outside `A p` vanish. Then a nonzero `h` has some `i` with `cabs(hᵢ) ≥ ∏_{p ∈ ℓ, i ∉ A p} p`. -/
theorem sep_coord {m : ℕ} (ℓ : Finset ℕ) (hℓ : ∀ p ∈ ℓ, p.Prime) (hℓR : ∀ p ∈ ℓ, p ∣ R)
    (A : ℕ → Finset (Fin m)) (h : Fin m → ZMod R)
    (hc : ∀ p ∈ ℓ, ∀ i, i ∉ A p → (ZMod.cast (h i) : ZMod p) = 0) (h0 : h ≠ 0) :
    ∃ i, (∏ p ∈ ℓ.filter (fun p => i ∉ A p), p) ≤ cabs (h i) := by
  obtain ⟨i, hi⟩ : ∃ i, h i ≠ 0 := by
    by_contra hne; push_neg at hne; exact h0 (funext hne)
  refine ⟨i, le_cabs_of_dvd ?_ ?_ hi⟩
  · exact Finset.prod_primes_dvd R (fun p hp => Nat.prime_iff.1 (hℓ p (mem_filter.1 hp).1))
      (fun p hp => hℓR p (mem_filter.1 hp).1)
  · exact prod_dvd_val _ (fun p hp => hℓ p (mem_filter.1 hp).1) _
      (fun p hp => hc p (mem_filter.1 hp).1 i (mem_filter.1 hp).2)

lemma cast_clift {p : ℕ} (hp : p ∣ R) (c : ZMod R) :
    (ZMod.cast c : ZMod p) = ((clift c : ℤ) : ZMod p) := by
  conv_lhs => rw [← clift_cast c]
  exact ZMod.cast_intCast hp _

lemma one_le_cabs {c : ZMod R} (hc : c ≠ 0) : 1 ≤ cabs c :=
  le_cabs_of_dvd (one_dvd R) (one_dvd _) hc

/-- **Block separation for nonsquare `b`.** -/
theorem sep_block (b : ℤ) (hb : ¬ IsSquare b) (ℓ : Finset ℕ) (hℓ : ∀ p ∈ ℓ, p.Prime)
    (hℓR : ∀ p ∈ ℓ, p ∣ R) (pt : ℕ → Prop) [DecidablePred pt] (σ : ∀ p : ℕ, ZMod p)
    (hσ : ∀ p ∈ ℓ, pt p → σ p ^ 2 = (b : ZMod p)) (x y : ZMod R)
    (hc : ∀ p ∈ ℓ, (pt p → (ZMod.cast y : ZMod p) = 2 * σ p * ZMod.cast x) ∧
      (¬ pt p → (ZMod.cast x : ZMod p) = 0 ∧ (ZMod.cast y : ZMod p) = 0))
    (hne : x ≠ 0 ∨ y ≠ 0) :
    (∏ p ∈ ℓ, p ^ (if pt p then 1 else 2)) ≤ (1 + 4 * b.natAbs) * (max (cabs x) (cabs y)) ^ 2 := by
  set A := clift x
  set B := clift y
  set Q : ℤ := B ^ 2 - 4 * b * A ^ 2
  have hdvd : ((∏ p ∈ ℓ, p ^ (if pt p then 1 else 2) : ℕ) : ℤ) ∣ Q := by
    apply prod_pow_dvd_int ℓ hℓ _ Q
    intro p hp
    have hx := cast_clift (hℓR p hp) x
    have hy := cast_clift (hℓR p hp) y
    by_cases hpt : pt p
    · rw [if_pos hpt, pow_one, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
      have h1 := (hc p hp).1 hpt
      rw [hx, hy] at h1
      have h2 := hσ p hp hpt
      simp only [Q]; push_cast
      rw [h1, ← h2]; ring
    · rw [if_neg hpt]
      obtain ⟨h1, h2⟩ := (hc p hp).2 hpt
      rw [hx, ZMod.intCast_zmod_eq_zero_iff_dvd] at h1
      rw [hy, ZMod.intCast_zmod_eq_zero_iff_dvd] at h2
      simp only [Q]
      exact dvd_sub (pow_dvd_pow_of_dvd h2 2) (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd h1 2) _)
  have hQ : Q ≠ 0 := by
    intro hQ
    have hBA : B ^ 2 = 4 * b * A ^ 2 := by simp only [Q] at hQ; linarith
    by_cases hA : A = 0
    · have hB : B = 0 := by rw [hA] at hBA; simpa using hBA
      rcases hne with h | h
      · apply h; rw [← clift_cast x]; simp [A] at hA; rw [hA]; simp
      · apply h; rw [← clift_cast y]; simp [B] at hB; rw [hB]; simp
    · apply hb
      rw [← Rat.isSquare_intCast_iff]
      refine ⟨(B : ℚ) / (2 * A), ?_⟩
      have hA' : (A : ℚ) ≠ 0 := by exact_mod_cast hA
      have : ((B : ℚ)) ^ 2 = 4 * b * (A : ℚ) ^ 2 := by exact_mod_cast hBA
      field_simp
      first | linear_combination this | linear_combination -this | linear_combination 4 * this | linear_combination -4 * this | linear_combination this / 4 | linear_combination -this / 4
  have hle : ((∏ p ∈ ℓ, p ^ (if pt p then 1 else 2) : ℕ) : ℤ) ≤ |Q| :=
    Int.le_of_dvd (abs_pos.2 hQ) ((dvd_abs _ _).2 hdvd)
  have hA : |A| = (cabs x : ℤ) := abs_clift x
  have hB : |B| = (cabs y : ℤ) := abs_clift y
  have hQle : |Q| ≤ (1 + 4 * |b|) * (max (cabs x : ℤ) (cabs y)) ^ 2 := by
    have hA2 : A ^ 2 ≤ (max (cabs x : ℤ) (cabs y)) ^ 2 := by
      rw [← sq_abs, hA]; exact pow_le_pow_left₀ (by positivity) (le_max_left _ _) 2
    have hB2 : B ^ 2 ≤ (max (cabs x : ℤ) (cabs y)) ^ 2 := by
      rw [← sq_abs, hB]; exact pow_le_pow_left₀ (by positivity) (le_max_right _ _) 2
    calc |Q| ≤ |B ^ 2| + |4 * b * A ^ 2| := abs_sub _ _
      _ = B ^ 2 + 4 * |b| * A ^ 2 := by
          rw [abs_of_nonneg (sq_nonneg _), abs_mul, abs_mul, abs_of_nonneg (sq_nonneg A)]; norm_num
      _ ≤ (max (cabs x : ℤ) (cabs y)) ^ 2 + 4 * |b| * (max (cabs x : ℤ) (cabs y)) ^ 2 := by
          gcongr
      _ = _ := by ring
  have := hle.trans hQle
  rw [Int.abs_eq_natAbs] at this
  exact_mod_cast this

end BTwisted
