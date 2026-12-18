import BTwisted.G2Sep
import BTwisted.G2Choice

/-!
# The dual sums of Lemma 4.5

For a choice of local weights at the primes of `P` and a subset `ℓ ⊆ P`, we bound
`dualSum R L Φ U ℓ` (see `G2Sieve`) by a product of one-dimensional factors, in the coordinates
of `G2Coord`:

* nonsquare `b`: coordinates `(evenC, oddC, evenC ∘ ∂, oddC ∘ ∂, g₄, …)`; the two blocks are
  separated by the norm form (`sep_block`), giving scales `≍ ℓ/√ℓ₁`, `ℓ/√ℓ₂`;
* square `b = r²`: coordinates `(g(2r), g(-2r), g'(2r), g'(-2r), g₄, …)`; single coordinates are
  separated (`sep_coord`), giving scales `ℓ/ℓ₁^±`, `ℓ/ℓ₂^±`.
-/

open Finset Polynomial Classical

namespace BTwisted

/-! ### Elementary helpers -/

lemma prod_split4 {m : ℕ} (hm : 4 ≤ m) (g : Fin 4 → ℝ) (c : ℝ) :
    ∏ i : Fin m, (if h : (i : ℕ) < 4 then g ⟨i, h⟩ else c) = (∏ j, g j) * c ^ (m - 4) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [Fin.prod_univ_add, Nat.add_sub_cancel_left]
  congr 1 <;> simp

lemma block_sep_le {Q K₀ M : ℕ} (hQ : Q ≤ K₀ * M ^ 2) (hM : 1 ≤ M) :
    max 1 (Nat.sqrt (Q / K₀)) ≤ M := by
  apply max_le hM
  calc Nat.sqrt (Q / K₀) ≤ Nat.sqrt (M ^ 2) := Nat.sqrt_le_sqrt (Nat.div_le_of_le_mul hQ)
    _ = M := Nat.sqrt_eq' M

lemma block_scale {Q ℓ₁ ℓp K₀ : ℕ} (hK₀ : 1 ≤ K₀) (hQ : Q * ℓ₁ = ℓp ^ 2) :
    (ℓp : ℝ) ≤ 2 * K₀ * Real.sqrt ℓ₁ * (max 1 (Nat.sqrt (Q / K₀)) : ℕ) := by
  set s := max 1 (Nat.sqrt (Q / K₀))
  have hs1 : 1 ≤ s := le_max_left _ _
  have h1 : Q / K₀ < (s + 1) ^ 2 := by
    have := Nat.lt_succ_sqrt' (Q / K₀)
    have h2 : Nat.sqrt (Q / K₀) ≤ s := le_max_right _ _
    calc Q / K₀ < (Nat.sqrt (Q / K₀)).succ ^ 2 := this
      _ ≤ (s + 1) ^ 2 := by gcongr; omega
  have h2 : Q < (s + 1) ^ 2 * K₀ := (Nat.div_lt_iff_lt_mul (by omega)).1 h1
  have h3 : ℓp ^ 2 ≤ 4 * K₀ * s ^ 2 * ℓ₁ := by
    rw [← hQ]
    have : (s + 1) ^ 2 ≤ 4 * s ^ 2 := by nlinarith
    have : Q ≤ 4 * K₀ * s ^ 2 := by nlinarith
    exact Nat.mul_le_mul_right _ this
  have h3' : ((ℓp : ℝ)) ^ 2 ≤ 4 * K₀ * s ^ 2 * ℓ₁ := by exact_mod_cast h3
  have hK : (1 : ℝ) ≤ K₀ := by exact_mod_cast hK₀
  have hl : (0 : ℝ) ≤ ℓ₁ := by positivity
  rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) (two_ne_zero)]
  have hsq : Real.sqrt (ℓ₁ : ℝ) ^ 2 = ℓ₁ := Real.sq_sqrt hl
  calc (ℓp : ℝ) ^ 2 ≤ 4 * K₀ * s ^ 2 * ℓ₁ := h3'
    _ ≤ 4 * K₀ * K₀ * s ^ 2 * ℓ₁ := by
        have : (0 : ℝ) ≤ 4 * s ^ 2 * ℓ₁ := by positivity
        nlinarith
    _ = (2 * K₀ * Real.sqrt ℓ₁ * s) ^ 2 := by rw [mul_pow, mul_pow, mul_pow, hsq]; ring

/-- `∏ p^{e_p} · ∏_{pointed} p = ∏ p²`. -/
lemma prod_pow_ite_mul (ℓ : Finset ℕ) (pt : ℕ → Prop) [DecidablePred pt] :
    (∏ p ∈ ℓ, p ^ (if pt p then 1 else 2)) * (∏ p ∈ ℓ.filter pt, p) = (∏ p ∈ ℓ, p) ^ 2 := by
  rw [prod_filter, ← prod_mul_distrib, ← prod_pow]
  apply prod_congr rfl
  intro p _
  split_ifs <;> ring

/-! ### Local frequency conditions -/

/-- Nonsquare coordinates: the conditions forced at one prime. -/
lemma ns_local {p : ℕ} [Fact p.Prime] {n : ℕ} {mon : Bool} (hm4 : 4 ≤ mdim n mon)
    (hmn : mdim n mon ≤ n + 1) {b : ZMod p}
    (hinj : Function.Injective (coordMap (m := mdim n mon) (fNS n b))) (j : Fin 5) (s : ZMod p)
    (hs : j.val ≠ 0 → s ^ 2 = b) {y : Fin (mdim n mon) → ZMod p}
    (hy : ∀ u ∈ UCh n mon j s, dotZ (coordMap (fNS n b) u) y = 0) :
    (∀ i : Fin (mdim n mon), 4 ≤ (i : ℕ) → y i = 0) ∧
    (j.val = 0 → ∀ i, y i = 0) ∧
    (j.val ≠ 0 → y ⟨1, by omega⟩ = 2 * chSign j s * y ⟨0, by omega⟩) ∧
    (j.val ≠ 0 → j.val ≤ 2 → ∀ i : Fin (mdim n mon), 2 ≤ (i : ℕ) → y i = 0) ∧
    (3 ≤ j.val → y ⟨3, by omega⟩ = 2 * chSign j s * y ⟨2, by omega⟩) := by
  unfold UCh at hy
  by_cases h0 : j.val = 0
  · rw [if_pos h0] at hy
    have hy0 := cond_unp hinj hy
    refine ⟨fun i _ => by rw [hy0]; rfl, fun _ i => by rw [hy0]; rfl, fun h => absurd h0 h,
      fun h => absurd h0 h, fun h => by omega⟩
  rw [if_neg h0] at hy
  have hs' : chSign j s ^ 2 = b := by
    unfold chSign; split_ifs
    · exact hs h0
    · rw [neg_sq]; exact hs h0
  by_cases h2 : j.val ≤ 2
  · rw [if_pos h2] at hy
    obtain ⟨hA, hB⟩ := condNS1 hm4 hmn hs' hinj hy
    exact ⟨fun i hi => hA i (by omega), fun h => absurd h h0, fun _ => hB, fun _ _ => hA,
      fun h => by omega⟩
  · rw [if_neg h2] at hy
    obtain ⟨hA, hB, hC⟩ := condNS2 hm4 hmn hs' hinj hy
    exact ⟨hA, fun h => absurd h h0, fun _ => hB, fun _ h => by omega, fun _ => hC⟩

/-- The free coordinates of the square-twist local conditions. -/
@[reducible] def afree (j : Fin 5) (i : ℕ) : Prop :=
  (j.val = 1 ∧ i = 0) ∨ (j.val = 2 ∧ i = 1) ∨ (j.val = 3 ∧ (i = 0 ∨ i = 2)) ∨
    (j.val = 4 ∧ (i = 1 ∨ i = 3))

lemma afree_lt {j : Fin 5} {i : ℕ} (h : afree j i) : i < 4 := by
  rcases h with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h | h⟩ | ⟨-, h | h⟩ <;> omega

lemma afree_ne_zero {j : Fin 5} {i : ℕ} (h : afree j i) : j.val ≠ 0 := by
  rcases h with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> omega

/-- Square coordinates: the conditions forced at one prime. -/
lemma sq_local {p : ℕ} [Fact p.Prime] {n : ℕ} {mon : Bool} (hm4 : 4 ≤ mdim n mon) {r : ZMod p}
    (hinj : Function.Injective (coordMap (m := mdim n mon) (fSq r))) (j : Fin 5)
    {y : Fin (mdim n mon) → ZMod p}
    (hy : ∀ u ∈ UCh n mon j r, dotZ (coordMap (fSq r) u) y = 0) :
    ∀ i : Fin (mdim n mon), ¬ afree j i → y i = 0 := by
  intro i hi
  unfold UCh at hy
  by_cases h0 : j.val = 0
  · rw [if_pos h0] at hy
    have := cond_unp hinj hy
    rw [this]; rfl
  rw [if_neg h0] at hy
  have hj : j.val = 1 ∨ j.val = 2 ∨ j.val = 3 ∨ j.val = 4 := by omega
  by_cases h2 : j.val ≤ 2
  · rw [if_pos h2] at hy
    rcases hj with hj | hj | hj | hj
    · have hc : chSign j r = r := by rw [chSign, if_pos (Or.inl hj)]
      rw [hc] at hy
      exact condSq1 hm4 0 (Or.inl ⟨rfl, rfl⟩) hinj hy i (fun h => hi (Or.inl ⟨hj, h⟩))
    · have hc : 2 * chSign j r = -2 * r := by rw [chSign, if_neg (by omega)]; ring
      rw [hc] at hy
      exact condSq1 hm4 1 (Or.inr ⟨rfl, rfl⟩) hinj hy i
        (fun h => hi (Or.inr (Or.inl ⟨hj, h⟩)))
    · omega
    · omega
  · rw [if_neg h2] at hy
    rcases hj with hj | hj | hj | hj
    · omega
    · omega
    · have hc : chSign j r = r := by rw [chSign, if_pos (Or.inr hj)]
      rw [hc] at hy
      exact condSq2 hm4 0 (Or.inl ⟨rfl, rfl⟩) hinj hy i
        (fun h => hi (Or.inr (Or.inr (Or.inl ⟨hj, Or.inl h⟩))))
        (fun h => hi (Or.inr (Or.inr (Or.inl ⟨hj, Or.inr h⟩))))
    · have hc : 2 * chSign j r = -2 * r := by rw [chSign, if_neg (by omega)]; ring
      rw [hc] at hy
      exact condSq2 hm4 1 (Or.inr ⟨rfl, rfl⟩) hinj hy i
        (fun h => hi (Or.inr (Or.inr (Or.inr ⟨hj, Or.inl h⟩))))
        (fun h => hi (Or.inr (Or.inr (Or.inr ⟨hj, Or.inr h⟩))))

/-! ### The families of coordinate maps and subgroups -/

/-- The coordinate maps at `p` (nonsquare `b`). -/
noncomputable def PhiNS (n : ℕ) (mon : Bool) (b : ℤ) (p : ℕ) :
    (Fin (mdim n mon) → ZMod p) →+ (Fin (mdim n mon) → ZMod p) :=
  coordMap (fNS n (b : ZMod p))

/-- The coordinate maps at `p` (`b = r²`). -/
noncomputable def PhiSq (n : ℕ) (mon : Bool) (r : ℤ) (p : ℕ) :
    (Fin (mdim n mon) → ZMod p) →+ (Fin (mdim n mon) → ZMod p) :=
  coordMap (fSq (r : ZMod p))

/-- The subgroups of the chosen local weights. -/
noncomputable def UFam (n : ℕ) (mon : Bool) (ch : ℕ → Fin 5) (s₀ : ∀ p, ZMod p) (p : ℕ) :
    AddSubgroup (Fin (mdim n mon) → ZMod p) :=
  if h : p.Prime then (haveI := Fact.mk h; UCh n mon (ch p) (s₀ p)) else ⊤

lemma two_ne_zero_zmod {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h
  have := (ZMod.natCast_eq_zero_iff 2 p).1 (by exact_mod_cast h)
  exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1 this)

lemma prod_primes_pos (ℓ : Finset ℕ) (h : ∀ p ∈ ℓ, p.Prime) : 1 ≤ ∏ p ∈ ℓ, p :=
  Nat.one_le_iff_ne_zero.2 (prod_ne_zero_iff.2 fun p hp => (h p hp).ne_zero)

/-! ### Nonsquare `b` -/

theorem dual_NS {n : ℕ} (hn : 4 ≤ n) {mon : Bool} {b : ℤ} (hbsq : ¬ IsSquare b)
    (ch : ℕ → Fin 5) (s₀ : ∀ p, ZMod p) (ℓ : Finset ℕ)
    (hℓ : ∀ p ∈ ℓ, p.Prime ∧ p ≠ 2 ∧ ¬ (p : ℤ) ∣ b)
    (hadm : ∀ p ∈ ℓ, (ch p).val ≠ 0 → s₀ p ^ 2 = (b : ZMod p))
    (R : ℕ) [NeZero R] (hℓR : ∀ p ∈ ℓ, p ∣ R) (L : ℕ) (hL : 1 ≤ L) (q : ℝ)
    (hq : (R : ℝ) = q * ((∏ p ∈ ℓ, p : ℕ) : ℝ)) (K : ℝ) (hK : 2 * (1 + 4 * (b.natAbs : ℝ)) ≤ K) :
    dualSum R L (PhiNS n mon b) (UFam n mon ch s₀) ℓ ≤
      (4 + q / L) ^ (mdim n mon - 4) *
        ((4 + K * q * Real.sqrt ((∏ p ∈ ℓ.filter (fun p => (ch p).val ≠ 0), p : ℕ) : ℝ) / L) *
         (4 + K * q * Real.sqrt ((∏ p ∈ ℓ.filter (fun p => 3 ≤ (ch p).val), p : ℕ) : ℝ) / L)) *
        ((4 + K * q * Real.sqrt ((∏ p ∈ ℓ.filter (fun p => (ch p).val ≠ 0), p : ℕ) : ℝ) / L) *
         (4 + K * q * Real.sqrt ((∏ p ∈ ℓ.filter (fun p => 3 ≤ (ch p).val), p : ℕ) : ℝ) / L)) := by
  have hm4 : 4 ≤ mdim n mon := by unfold mdim; split_ifs <;> omega
  have hmn : mdim n mon ≤ n + 1 := by unfold mdim; split_ifs <;> omega
  set K₀ : ℕ := 1 + 4 * b.natAbs with hK₀
  have hK₀1 : 1 ≤ K₀ := by omega
  set ℓp : ℕ := ∏ p ∈ ℓ, p with hℓp
  set ℓ₁ : ℕ := ∏ p ∈ ℓ.filter (fun p => (ch p).val ≠ 0), p with hℓ₁
  set ℓ₂ : ℕ := ∏ p ∈ ℓ.filter (fun p => 3 ≤ (ch p).val), p with hℓ₂
  set Q₁ : ℕ := ∏ p ∈ ℓ, p ^ (if (ch p).val ≠ 0 then 1 else 2) with hQ₁
  set Q₂ : ℕ := ∏ p ∈ ℓ, p ^ (if 3 ≤ (ch p).val then 1 else 2) with hQ₂
  set s1 : ℕ := max 1 (Nat.sqrt (Q₁ / K₀)) with hs1
  set s2 : ℕ := max 1 (Nat.sqrt (Q₂ / K₀)) with hs2
  set sv : Fin (mdim n mon) → ℕ :=
    fun i => if (i : ℕ) < 2 then s1 else if (i : ℕ) < 4 then s2 else ℓp with hsv_def
  have hprime : ∀ p ∈ ℓ, p.Prime := fun p hp => (hℓ p hp).1
  have hℓp1 : 1 ≤ ℓp := prod_primes_pos ℓ hprime
  have hsv : ∀ i, 1 ≤ sv i := by
    intro i; simp only [hsv_def]
    split_ifs
    · exact le_max_left _ _
    · exact le_max_left _ _
    · exact hℓp1
  -- the local conditions
  have hloc : ∀ h : Fin (mdim n mon) → ZMod R,
      (∀ p ∈ ℓ, ∀ u ∈ UFam n mon ch s₀ p,
        dotZ (PhiNS n mon b p u) (fun i => (ZMod.cast (h i) : ZMod p)) = 0) →
      ∀ p ∈ ℓ,
      (∀ i : Fin (mdim n mon), 4 ≤ (i : ℕ) → (ZMod.cast (h i) : ZMod p) = 0) ∧
      ((ch p).val = 0 → ∀ i, (ZMod.cast (h i) : ZMod p) = 0) ∧
      ((ch p).val ≠ 0 → (ZMod.cast (h ⟨1, by omega⟩) : ZMod p) =
        2 * chSign (ch p) (s₀ p) * ZMod.cast (h ⟨0, by omega⟩)) ∧
      ((ch p).val ≠ 0 → (ch p).val ≤ 2 →
        ∀ i : Fin (mdim n mon), 2 ≤ (i : ℕ) → (ZMod.cast (h i) : ZMod p) = 0) ∧
      (3 ≤ (ch p).val → (ZMod.cast (h ⟨3, by omega⟩) : ZMod p) =
        2 * chSign (ch p) (s₀ p) * ZMod.cast (h ⟨2, by omega⟩)) := by
    intro h hc p hp
    obtain ⟨hpp, hp2, hpb⟩ := hℓ p hp
    haveI := Fact.mk hpp
    have hb : (b : ZMod p) ≠ 0 := by rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hinj := coordMap_fNS_injective (m := mdim n mon) n (by omega) (b : ZMod p)
      (two_ne_zero_zmod hp2) hb hm4
    have hy := hc p hp
    unfold UFam at hy
    rw [dif_pos hpp] at hy
    exact ns_local hm4 hmn hinj (ch p) (s₀ p) (hadm p hp) hy
  have hσ : ∀ p ∈ ℓ, (ch p).val ≠ 0 → chSign (ch p) (s₀ p) ^ 2 = (b : ZMod p) := by
    intro p hp h0
    unfold chSign; split_ifs
    · exact hadm p hp h0
    · rw [neg_sq]; exact hadm p hp h0
  have hsep : ∀ h : Fin (mdim n mon) → ZMod R,
      (∀ p ∈ ℓ, ∀ u ∈ UFam n mon ch s₀ p,
        dotZ (PhiNS n mon b p u) (fun i => (ZMod.cast (h i) : ZMod p)) = 0) →
      h ≠ 0 → ∃ i, sv i ≤ cabs (h i) := by
    intro h hc hne
    have Lc := hloc h hc
    set i0 : Fin (mdim n mon) := ⟨0, by omega⟩
    set i1 : Fin (mdim n mon) := ⟨1, by omega⟩
    set i2 : Fin (mdim n mon) := ⟨2, by omega⟩
    set i3 : Fin (mdim n mon) := ⟨3, by omega⟩
    by_cases hA : ∃ i : Fin (mdim n mon), 4 ≤ (i : ℕ) ∧ h i ≠ 0
    · obtain ⟨i, hi4, hi⟩ := hA
      refine ⟨i, ?_⟩
      have : sv i = ℓp := by simp only [hsv_def]; rw [if_neg (by omega), if_neg (by omega)]
      rw [this]
      exact le_cabs_of_dvd
        (Finset.prod_primes_dvd R (fun p hp => Nat.prime_iff.1 (hprime p hp)) hℓR)
        (prod_dvd_val ℓ hprime (h i) (fun p hp => (Lc p hp).1 i hi4)) hi
    push_neg at hA
    by_cases hB : h i0 ≠ 0 ∨ h i1 ≠ 0
    · have hc1 : ∀ p ∈ ℓ, ((ch p).val ≠ 0 →
          (ZMod.cast (h i1) : ZMod p) = 2 * chSign (ch p) (s₀ p) * ZMod.cast (h i0)) ∧
          (¬ (ch p).val ≠ 0 → (ZMod.cast (h i0) : ZMod p) = 0 ∧ (ZMod.cast (h i1) : ZMod p) = 0) := by
        intro p hp
        refine ⟨(Lc p hp).2.2.1, fun h0 => ?_⟩
        push_neg at h0
        exact ⟨(Lc p hp).2.1 h0 i0, (Lc p hp).2.1 h0 i1⟩
      have hQ := sep_block b hbsq ℓ hprime hℓR (fun p => (ch p).val ≠ 0)
        (fun p => chSign (ch p) (s₀ p)) hσ (h i0) (h i1) hc1 hB
      have hM : 1 ≤ max (cabs (h i0)) (cabs (h i1)) := by
        rcases hB with hB | hB
        · exact le_max_of_le_left (one_le_cabs hB)
        · exact le_max_of_le_right (one_le_cabs hB)
      have hs := block_sep_le hQ hM
      rcases le_total (cabs (h i0)) (cabs (h i1)) with hle | hle
      · refine ⟨i1, ?_⟩
        have : sv i1 = s1 := by simp only [hsv_def, i1]; rw [if_pos (by norm_num)]
        rw [this]; rw [max_eq_right hle] at hs; exact hs
      · refine ⟨i0, ?_⟩
        have : sv i0 = s1 := by simp only [hsv_def, i0]; rw [if_pos (by norm_num)]
        rw [this]; rw [max_eq_left hle] at hs; exact hs
    push_neg at hB
    have hC : h i2 ≠ 0 ∨ h i3 ≠ 0 := by
      by_contra hC
      push_neg at hC
      apply hne
      funext i
      by_cases hi : 4 ≤ (i : ℕ)
      · exact hA i hi
      · have : (i : ℕ) = 0 ∨ (i : ℕ) = 1 ∨ (i : ℕ) = 2 ∨ (i : ℕ) = 3 := by omega
        rcases this with h' | h' | h' | h'
        · rw [show i = i0 from Fin.ext h']; exact hB.1
        · rw [show i = i1 from Fin.ext h']; exact hB.2
        · rw [show i = i2 from Fin.ext h']; exact hC.1
        · rw [show i = i3 from Fin.ext h']; exact hC.2
    have hc2 : ∀ p ∈ ℓ, (3 ≤ (ch p).val →
        (ZMod.cast (h i3) : ZMod p) = 2 * chSign (ch p) (s₀ p) * ZMod.cast (h i2)) ∧
        (¬ 3 ≤ (ch p).val → (ZMod.cast (h i2) : ZMod p) = 0 ∧ (ZMod.cast (h i3) : ZMod p) = 0) := by
      intro p hp
      refine ⟨(Lc p hp).2.2.2.2, fun h3 => ?_⟩
      by_cases h0 : (ch p).val = 0
      · exact ⟨(Lc p hp).2.1 h0 i2, (Lc p hp).2.1 h0 i3⟩
      · exact ⟨(Lc p hp).2.2.2.1 h0 (by omega) i2 (by simp [i2]),
          (Lc p hp).2.2.2.1 h0 (by omega) i3 (by simp [i3])⟩
    have hσ2 : ∀ p ∈ ℓ, 3 ≤ (ch p).val → chSign (ch p) (s₀ p) ^ 2 = (b : ZMod p) :=
      fun p hp h3 => hσ p hp (by omega)
    have hQ := sep_block b hbsq ℓ hprime hℓR (fun p => 3 ≤ (ch p).val)
      (fun p => chSign (ch p) (s₀ p)) hσ2 (h i2) (h i3) hc2 hC
    have hM : 1 ≤ max (cabs (h i2)) (cabs (h i3)) := by
      rcases hC with hC | hC
      · exact le_max_of_le_left (one_le_cabs hC)
      · exact le_max_of_le_right (one_le_cabs hC)
    have hs := block_sep_le hQ hM
    rcases le_total (cabs (h i2)) (cabs (h i3)) with hle | hle
    · refine ⟨i3, ?_⟩
      have : sv i3 = s2 := by
        simp only [hsv_def, i3]; rw [if_neg (by norm_num), if_pos (by norm_num)]
      rw [this]; rw [max_eq_right hle] at hs; exact hs
    · refine ⟨i2, ?_⟩
      have : sv i2 = s2 := by
        simp only [hsv_def, i2]; rw [if_neg (by norm_num), if_pos (by norm_num)]
      rw [this]; rw [max_eq_left hle] at hs; exact hs
  refine (dualSum_le R L hL (PhiNS n mon b) (UFam n mon ch s₀) ℓ hℓR sv hsv hsep).trans ?_
  -- the product of the one-dimensional factors
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  have hℓpr : (0 : ℝ) < ℓp := by exact_mod_cast hℓp1
  have hRpos : (0 : ℝ) < R := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne R)
  have hq0 : 0 < q := by
    by_contra hneg; push_neg at hneg
    have : (R : ℝ) ≤ 0 := by rw [hq]; exact mul_nonpos_of_nonpos_of_nonneg hneg hℓpr.le
    linarith
  have hKK : 2 * (K₀ : ℝ) ≤ K := by rw [hK₀]; push_cast; linarith
  set A1 : ℝ := 4 + K * q * Real.sqrt (ℓ₁ : ℝ) / L
  set A2 : ℝ := 4 + K * q * Real.sqrt (ℓ₂ : ℝ) / L
  have hblk : ∀ (Q l s : ℕ), Q * l = ℓp ^ 2 → s = max 1 (Nat.sqrt (Q / K₀)) →
      (4 : ℝ) + R / (L * s) ≤ 4 + K * q * Real.sqrt (l : ℝ) / L := by
    intro Q l s hQl hs
    have hsc := block_scale (ℓ₁ := l) hK₀1 hQl
    rw [← hs] at hsc
    have hs0 : (0 : ℝ) < s := by
      rw [hs]; exact_mod_cast lt_of_lt_of_le one_pos (le_max_left _ _)
    have hsq : 0 ≤ Real.sqrt (l : ℝ) := Real.sqrt_nonneg _
    have : (R : ℝ) / (L * s) ≤ K * q * Real.sqrt (l : ℝ) / L := by
      rw [div_le_div_iff₀ (by positivity) hLr, hq]
      have h3 : (ℓp : ℝ) ≤ K * Real.sqrt l * s := by
        have := mul_nonneg hsq hs0.le
        refine hsc.trans ?_
        nlinarith [mul_nonneg (sub_nonneg.2 hKK) this]
      calc q * (ℓp : ℝ) * L ≤ q * (K * Real.sqrt l * s) * L := by gcongr
        _ = K * q * Real.sqrt l * (L * s) := by ring
    linarith
  set g4 : Fin 4 → ℝ := fun k => if (k : ℕ) < 2 then A1 else A2 with hg4
  have hfac : ∀ i : Fin (mdim n mon), (4 : ℝ) + R / (L * (sv i : ℕ)) ≤
      (if h : (i : ℕ) < 4 then g4 ⟨i, h⟩ else 4 + q / L) := by
    intro i
    by_cases hi2 : (i : ℕ) < 2
    · have : sv i = s1 := by simp only [hsv_def]; rw [if_pos hi2]
      rw [this, dif_pos (by omega)]
      simp only [hg4]; rw [if_pos hi2]
      exact hblk Q₁ ℓ₁ s1 (prod_pow_ite_mul ℓ _) rfl
    by_cases hi4 : (i : ℕ) < 4
    · have : sv i = s2 := by simp only [hsv_def]; rw [if_neg hi2, if_pos hi4]
      rw [this, dif_pos hi4]
      simp only [hg4]; rw [if_neg hi2]
      exact hblk Q₂ ℓ₂ s2 (prod_pow_ite_mul ℓ _) rfl
    · have : sv i = ℓp := by simp only [hsv_def]; rw [if_neg hi2, if_neg hi4]
      rw [this, dif_neg hi4, hq]
      apply le_of_eq
      field_simp
  calc ∏ i, (4 + (R : ℝ) / (L * (sv i : ℕ)))
      ≤ ∏ i : Fin (mdim n mon), (if h : (i : ℕ) < 4 then g4 ⟨i, h⟩ else 4 + q / L) := by
        apply prod_le_prod₀
        · intro i _; positivity
        · intro i _; exact hfac i
    _ = (∏ k, g4 k) * (4 + q / L) ^ (mdim n mon - 4) := prod_split4 hm4 g4 _
    _ = _ := by
        rw [Fin.prod_univ_four]
        have e0 : g4 0 = A1 := by simp [hg4]
        have e1 : g4 1 = A1 := by simp [hg4]
        have e2 : g4 2 = A2 := by simp [hg4]
        have e3 : g4 3 = A2 := by simp [hg4]
        rw [e0, e1, e2, e3]
        ring

/-! ### Square `b = r²` -/

theorem dual_Sq {n : ℕ} (hn : 4 ≤ n) {mon : Bool} {r : ℤ}
    (ch : ℕ → Fin 5) (ℓ : Finset ℕ)
    (hℓ : ∀ p ∈ ℓ, p.Prime ∧ p ≠ 2 ∧ ¬ (p : ℤ) ∣ r)
    (R : ℕ) [NeZero R] (hℓR : ∀ p ∈ ℓ, p ∣ R) (L : ℕ) (hL : 1 ≤ L) (q : ℝ)
    (hq : (R : ℝ) = q * ((∏ p ∈ ℓ, p : ℕ) : ℝ)) (K : ℝ) (hK : 1 ≤ K) :
    dualSum R L (PhiSq n mon r) (UFam n mon ch (fun p => (r : ZMod p))) ℓ ≤
      (4 + q / L) ^ (mdim n mon - 4) *
        ((4 + K * q * ((∏ p ∈ ℓ.filter (fun p => afree (ch p) 0), p : ℕ) : ℝ) / L) *
         (4 + K * q * ((∏ p ∈ ℓ.filter (fun p => afree (ch p) 2), p : ℕ) : ℝ) / L)) *
        ((4 + K * q * ((∏ p ∈ ℓ.filter (fun p => afree (ch p) 1), p : ℕ) : ℝ) / L) *
         (4 + K * q * ((∏ p ∈ ℓ.filter (fun p => afree (ch p) 3), p : ℕ) : ℝ) / L)) := by
  have hm4 : 4 ≤ mdim n mon := by unfold mdim; split_ifs <;> omega
  have hprime : ∀ p ∈ ℓ, p.Prime := fun p hp => (hℓ p hp).1
  set ℓp : ℕ := ∏ p ∈ ℓ, p with hℓp
  have hℓp1 : 1 ≤ ℓp := prod_primes_pos ℓ hprime
  set A : ℕ → Finset (Fin (mdim n mon)) :=
    fun p => univ.filter (fun i : Fin (mdim n mon) => afree (ch p) i) with hA
  set sv : Fin (mdim n mon) → ℕ := fun i => ∏ p ∈ ℓ.filter (fun p => i ∉ A p), p with hsv_def
  have hsv : ∀ i, 1 ≤ sv i := fun i =>
    prod_primes_pos _ (fun p hp => hprime p (mem_filter.1 hp).1)
  have hsep : ∀ h : Fin (mdim n mon) → ZMod R,
      (∀ p ∈ ℓ, ∀ u ∈ UFam n mon ch (fun p => (r : ZMod p)) p,
        dotZ (PhiSq n mon r p u) (fun i => (ZMod.cast (h i) : ZMod p)) = 0) →
      h ≠ 0 → ∃ i, sv i ≤ cabs (h i) := by
    intro h hc hne
    apply sep_coord ℓ hprime hℓR A h _ hne
    intro p hp i hi
    obtain ⟨hpp, hp2, hpr⟩ := hℓ p hp
    haveI := Fact.mk hpp
    have h4r : (4 : ZMod p) * (r : ZMod p) ≠ 0 := by
      apply mul_ne_zero
      · have : (4 : ZMod p) = 2 * 2 := by norm_num
        rw [this]; exact mul_ne_zero (two_ne_zero_zmod hp2) (two_ne_zero_zmod hp2)
      · rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hinj := coordMap_fSq_injective (m := mdim n mon) (r : ZMod p) h4r hm4
    have hy := hc p hp
    unfold UFam at hy
    rw [dif_pos hpp] at hy
    exact sq_local hm4 hinj (ch p) hy i (fun h' => hi (by simp [hA, h']))
  refine (dualSum_le R L hL (PhiSq n mon r) _ ℓ hℓR sv hsv hsep).trans ?_
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  have hℓpr : (0 : ℝ) < ℓp := by exact_mod_cast hℓp1
  have hRpos : (0 : ℝ) < R := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne R)
  have hq0 : 0 < q := by
    by_contra hneg; push_neg at hneg
    have : (R : ℝ) ≤ 0 := by rw [hq]; exact mul_nonpos_of_nonpos_of_nonneg hneg hℓpr.le
    linarith
  set g4 : Fin 4 → ℝ := fun k =>
    4 + K * q * ((∏ p ∈ ℓ.filter (fun p => afree (ch p) k), p : ℕ) : ℝ) / L with hg4
  have hfac : ∀ i : Fin (mdim n mon), (4 : ℝ) + R / (L * (sv i : ℕ)) ≤
      (if h : (i : ℕ) < 4 then g4 ⟨i, h⟩ else 4 + q / L) := by
    intro i
    have hsplit := prod_filter_mul_prod_filter_not ℓ (fun p => i ∈ A p) (fun p => p)
    set ai : ℕ := ∏ p ∈ ℓ.filter (fun p => i ∈ A p), p with hai
    have hsvi : (0 : ℝ) < sv i := by exact_mod_cast hsv i
    have hRs : (R : ℝ) / (L * (sv i : ℕ)) = q * ai / L := by
      have hmul : ai * sv i = ℓp := hsplit
      have hmul' : (ai : ℝ) * (sv i : ℝ) = ℓp := by exact_mod_cast hmul
      rw [hq, ← hmul']
      field_simp
    rw [hRs]
    by_cases hi4 : (i : ℕ) < 4
    · rw [dif_pos hi4]
      simp only [hg4]
      have hai' : ai = ∏ p ∈ ℓ.filter (fun p => afree (ch p) (i : ℕ)), p := by
        rw [hai]; congr 1; apply filter_congr; intro p _; simp [hA]
      rw [hai']
      have hq' : 0 ≤ q * ((∏ p ∈ ℓ.filter (fun p => afree (ch p) (i : ℕ)), p : ℕ) : ℝ) :=
        by positivity
      have : q * ((∏ p ∈ ℓ.filter (fun p => afree (ch p) (i : ℕ)), p : ℕ) : ℝ) / L ≤
          K * q * ((∏ p ∈ ℓ.filter (fun p => afree (ch p) (i : ℕ)), p : ℕ) : ℝ) / L := by
        apply div_le_div_of_nonneg_right _ hLr.le
        rw [mul_assoc]; nlinarith
      linarith
    · rw [dif_neg hi4]
      have : ai = 1 := by
        rw [hai]
        apply prod_eq_one
        intro p hp
        exfalso
        have := (mem_filter.1 hp).2
        simp only [hA, mem_filter, mem_univ, true_and] at this
        exact hi4 (afree_lt this)
      rw [this]; simp
  have hK0 : 0 ≤ K := by linarith
  calc ∏ i, (4 + (R : ℝ) / (L * (sv i : ℕ)))
      ≤ ∏ i : Fin (mdim n mon), (if h : (i : ℕ) < 4 then g4 ⟨i, h⟩ else 4 + q / L) := by
        apply prod_le_prod₀
        · intro i _; positivity
        · intro i _; exact hfac i
    _ = (∏ k, g4 k) * (4 + q / L) ^ (mdim n mon - 4) := prod_split4 hm4 g4 _
    _ = _ := by
        rw [Fin.prod_univ_four]
        have e : ∀ k : ℕ, ∀ hk : k < 4, g4 ⟨k, hk⟩ =
            4 + K * q * ((∏ p ∈ ℓ.filter (fun p => afree (ch p) k), p : ℕ) : ℝ) / L :=
          fun k hk => rfl
        rw [show (0 : Fin 4) = ⟨0, by norm_num⟩ from rfl, show (1 : Fin 4) = ⟨1, by norm_num⟩ from rfl,
          show (2 : Fin 4) = ⟨2, by norm_num⟩ from rfl, show (3 : Fin 4) = ⟨3, by norm_num⟩ from rfl,
          e, e, e, e]
        ring

end BTwisted
