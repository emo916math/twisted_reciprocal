import BTwisted.Basic

/-!
# Section 4: auxiliary analysis

* `dyadic_sum_le`: partial summation (dyadic form): if `#{i : dᵢ ≤ Y} ≤ A Yᵃ`, then
  `∑_{dᵢ ≤ X} dᵢ^{-θ} ≤ A 2ᵃ (log₂ X + 1) X^{a-θ}`;
* `log_pow_le_rpow`: `(log H)ᵏ ≪_ε H^ε`.
-/

open Polynomial

namespace BTwisted

lemma dyadic_sum_le {ι : Type*} (P : ι → Prop) (d : ι → ℕ) {A a θ : ℝ} (hA : 0 ≤ A)
    (hθ : 0 ≤ θ) (hθa : θ ≤ a) (hd : ∀ i, P i → 1 ≤ d i)
    (hc : ∀ Y : ℝ, 1 ≤ Y → {i | P i ∧ (d i : ℝ) ≤ Y}.Finite ∧
      (({i | P i ∧ (d i : ℝ) ≤ Y}.ncard : ℕ) : ℝ) ≤ A * Y ^ a)
    (X : ℝ) (hX : 1 ≤ X) :
    ∑ i ∈ (hc X hX).1.toFinset, ((d i : ℝ)) ^ (-θ) ≤
      A * 2 ^ a * ((Nat.log 2 ⌊X⌋₊ : ℝ) + 1) * X ^ (a - θ) := by
  classical
  set T := (hc X hX).1.toFinset
  set J := Nat.log 2 ⌊X⌋₊
  have hmemT : ∀ i ∈ T, P i ∧ (d i : ℝ) ≤ X := fun i hi => by
    simpa [T] using hi
  -- each term is dominated by its dyadic block
  have hterm : ∀ i ∈ T, ((d i : ℝ)) ^ (-θ) ≤ ∑ j ∈ Finset.range (J + 1),
      if (d i : ℝ) ≤ 2 ^ (j + 1) then ((2 : ℝ) ^ j) ^ (-θ) else 0 := by
    intro i hi
    obtain ⟨hP, hdX⟩ := hmemT i hi
    have hd1 := hd i hP
    set j := Nat.log 2 (d i)
    have hj1 : 2 ^ j ≤ d i := Nat.pow_log_le_self 2 (by omega)
    have hj2 : d i < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
    have hjJ : j ≤ J := Nat.log_mono_right (Nat.le_floor hdX)
    have hle : (d i : ℝ) ≤ 2 ^ (j + 1) := by exact_mod_cast hj2.le
    calc ((d i : ℝ)) ^ (-θ) ≤ ((2 : ℝ) ^ j) ^ (-θ) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) (by exact_mod_cast hj1) (by linarith)
      _ = if (d i : ℝ) ≤ 2 ^ (j + 1) then ((2 : ℝ) ^ j) ^ (-θ) else 0 := by rw [if_pos hle]
      _ ≤ _ := Finset.single_le_sum (f := fun j => if (d i : ℝ) ≤ 2 ^ (j + 1) then
            ((2 : ℝ) ^ j) ^ (-θ) else 0) (fun j _ => by split_ifs <;> positivity)
            (Finset.mem_range.2 (by omega))
  have hblock : ∀ j ∈ Finset.range (J + 1),
      ((T.filter fun i => (d i : ℝ) ≤ 2 ^ (j + 1)).card : ℝ) ≤ A * (2 ^ (j + 1)) ^ a := by
    intro j _
    have hY : (1 : ℝ) ≤ 2 ^ (j + 1) := one_le_pow₀ (by norm_num)
    obtain ⟨hfin, hcnt⟩ := hc _ hY
    have hsub : (T.filter fun i => (d i : ℝ) ≤ 2 ^ (j + 1)) ⊆ hfin.toFinset := by
      intro i hi
      rw [Finset.mem_filter] at hi
      rw [Set.Finite.mem_toFinset]
      exact ⟨(hmemT i hi.1).1, hi.2⟩
    calc _ ≤ (hfin.toFinset.card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
      _ = _ := by rw [← Set.ncard_eq_toFinset_card _ hfin]
      _ ≤ _ := hcnt
  have hXJ : ∀ j ∈ Finset.range (J + 1), ((2 : ℝ) ^ j) ≤ X := by
    intro j hj
    rw [Finset.mem_range] at hj
    have h1 : 2 ^ j ≤ ⌊X⌋₊ := by
      calc 2 ^ j ≤ 2 ^ J := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ ≤ ⌊X⌋₊ := Nat.pow_log_le_self 2 (by
            have := Nat.floor_pos.2 hX; omega)
    calc ((2 : ℝ) ^ j) = ((2 ^ j : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ (⌊X⌋₊ : ℝ) := by exact_mod_cast h1
      _ ≤ X := Nat.floor_le (by linarith)
  calc ∑ i ∈ T, ((d i : ℝ)) ^ (-θ)
      ≤ ∑ i ∈ T, ∑ j ∈ Finset.range (J + 1),
          (if (d i : ℝ) ≤ 2 ^ (j + 1) then ((2 : ℝ) ^ j) ^ (-θ) else 0) :=
        Finset.sum_le_sum hterm
    _ = ∑ j ∈ Finset.range (J + 1), ((2 : ℝ) ^ j) ^ (-θ) *
          ((T.filter fun i => (d i : ℝ) ≤ 2 ^ (j + 1)).card : ℝ) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro j _
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
          mul_comm]
    _ ≤ ∑ j ∈ Finset.range (J + 1), ((2 : ℝ) ^ j) ^ (-θ) * (A * (2 ^ (j + 1)) ^ a) := by
        apply Finset.sum_le_sum
        intro j hj
        exact mul_le_mul_of_nonneg_left (hblock j hj) (by positivity)
    _ = ∑ j ∈ Finset.range (J + 1), A * 2 ^ a * ((2 : ℝ) ^ j) ^ (a - θ) := by
        apply Finset.sum_congr rfl
        intro j _
        have h2 : (0 : ℝ) < 2 ^ j := by positivity
        rw [pow_succ, Real.mul_rpow h2.le (by norm_num), Real.rpow_sub h2, Real.rpow_neg h2.le]
        field_simp
    _ ≤ ∑ j ∈ Finset.range (J + 1), A * 2 ^ a * X ^ (a - θ) := by
        apply Finset.sum_le_sum
        intro j hj
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (hXJ j hj)
          (by linarith)) (by positivity)
    _ = _ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        ring

lemma natLog_floor_le {X : ℝ} (hX : 1 ≤ X) :
    (Nat.log 2 ⌊X⌋₊ : ℝ) ≤ Real.log X / Real.log 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [le_div_iff₀ hlog2, ← Real.log_pow]
  apply Real.log_le_log (by positivity)
  have h1 : 2 ^ Nat.log 2 ⌊X⌋₊ ≤ ⌊X⌋₊ :=
    Nat.pow_log_le_self 2 (by have := Nat.floor_pos.2 hX; omega)
  calc ((2 : ℝ) ^ Nat.log 2 ⌊X⌋₊) = ((2 ^ Nat.log 2 ⌊X⌋₊ : ℕ) : ℝ) := by push_cast; rfl
    _ ≤ (⌊X⌋₊ : ℝ) := by exact_mod_cast h1
    _ ≤ X := Nat.floor_le (by linarith)

/-- `(log H)ᵏ ≤ C H^ε` for `H ≥ 1`. -/
lemma log_pow_le_rpow (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ H : ℝ, 1 ≤ H → Real.log H ^ k ≤ C * H ^ ε := by
  set δ := ε / (k + 1)
  have hδ : 0 < δ := by positivity
  refine ⟨(1 / δ) ^ k, by positivity, fun H hH => ?_⟩
  have hl0 : 0 ≤ Real.log H := Real.log_nonneg hH
  have hl : Real.log H ≤ H ^ δ / δ := Real.log_le_rpow_div (by linarith) hδ
  have hpow : (H ^ δ) ^ k ≤ H ^ ε := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    apply Real.rpow_le_rpow_of_exponent_le hH
    simp only [δ]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  calc Real.log H ^ k ≤ (H ^ δ / δ) ^ k := pow_le_pow_left₀ hl0 hl k
    _ = (1 / δ) ^ k * (H ^ δ) ^ k := by rw [← mul_pow]; ring
    _ ≤ (1 / δ) ^ k * H ^ ε := by gcongr

end BTwisted
