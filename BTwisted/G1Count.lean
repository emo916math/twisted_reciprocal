import BTwisted.G1Mobius
import BTwisted.G1Param

/-!
# Counting conic points weighted by `(1 - q)₊^γ`

`∑_{conic p} V (1 - q(p/H))₊^γ = (J c∞ A_b / 2) H log H + O(H)`.
-/

open Real Finset MeasureTheory

namespace BTwisted

/-- The profile `f(x) = max(1 - x², 0)^γ`. -/
noncomputable def prof (γ x : ℝ) : ℝ := (max (1 - x ^ 2) 0) ^ γ

/-- `J_γ = ∫₀¹ (1 - x²)^γ dx`. -/
noncomputable def Jγ (γ : ℝ) : ℝ := ∫ x in (0 : ℝ)..1, prof γ x

lemma prof_nonneg (γ x : ℝ) : 0 ≤ prof γ x := Real.rpow_nonneg (le_max_right _ _) _

lemma prof_le_one {γ : ℝ} (hγ : 0 ≤ γ) (x : ℝ) : prof γ x ≤ 1 := by
  unfold prof
  apply Real.rpow_le_one (le_max_right _ _) _ hγ
  exact max_le (by nlinarith [sq_nonneg x]) zero_le_one

lemma prof_eq_zero {γ : ℝ} (hγ : 0 < γ) {x : ℝ} (hx : 1 ≤ |x|) : prof γ x = 0 := by
  unfold prof
  rw [max_eq_right (by nlinarith [sq_abs x, abs_nonneg x]), Real.zero_rpow hγ.ne']

lemma prof_antitone {γ : ℝ} (hγ : 0 ≤ γ) : AntitoneOn (prof γ) (Set.Ici 0) := by
  intro x hx y hy hxy
  unfold prof
  apply Real.rpow_le_rpow (le_max_right _ _) _ hγ
  exact max_le_max (by nlinarith [show (0:ℝ) ≤ x from hx]) le_rfl

lemma prof_even (γ x : ℝ) : prof γ (-x) = prof γ x := by unfold prof; rw [neg_sq]

lemma prof_intervalIntegrable {γ : ℝ} (hγ : 0 ≤ γ) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    IntervalIntegrable (prof γ) MeasureTheory.volume x y := by
  apply AntitoneOn.intervalIntegrable
  apply (prof_antitone hγ).mono
  intro z hz
  rw [Set.uIcc_of_le hxy] at hz
  exact le_trans hx hz.1

lemma sum_range_succ_eq_Icc (h : ℕ → ℝ) (L : ℕ) :
    ∑ i ∈ Finset.range L, h (i + 1) = ∑ l ∈ Icc 1 L, h l := by
  induction L with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_Icc_succ_top (by omega)]

/-- **The `λ`-sum**: for `a > 0` and `a L ≥ 1`,
`J/a - 1 ≤ ∑_{λ=1}^{L} f(λ a) ≤ J/a`. -/
theorem lambda_sum {γ : ℝ} (hγ : 0 < γ) {a : ℝ} (ha : 0 < a) {L : ℕ} (hL : 1 ≤ a * L) :
    Jγ γ / a - 1 ≤ ∑ l ∈ Icc 1 L, prof γ (l * a) ∧ ∑ l ∈ Icc 1 L, prof γ (l * a) ≤ Jγ γ / a := by
  set g : ℝ → ℝ := fun y => prof γ (a * y)
  have hg : AntitoneOn g (Set.Icc 0 (0 + (L : ℝ))) := by
    intro x hx y hy hxy
    exact prof_antitone hγ.le (show 0 ≤ a * x from mul_nonneg ha.le hx.1)
      (show 0 ≤ a * y from mul_nonneg ha.le hy.1) (mul_le_mul_of_nonneg_left hxy ha.le)
  have hI : ∫ y in (0 : ℝ)..(0 + (L : ℝ)), g y = Jγ γ / a := by
    simp only [g, zero_add]
    rw [intervalIntegral.integral_comp_mul_left (fun x => prof γ x) ha.ne', mul_zero,
      smul_eq_mul]
    have hsplit : ∫ x in (0 : ℝ)..a * L, prof γ x =
        (∫ x in (0 : ℝ)..1, prof γ x) + ∫ x in (1 : ℝ)..a * L, prof γ x :=
      (intervalIntegral.integral_add_adjacent_intervals
        (prof_intervalIntegrable hγ.le le_rfl zero_le_one)
        (prof_intervalIntegrable hγ.le zero_le_one hL)).symm
    have hzero : ∫ x in (1 : ℝ)..a * L, prof γ x = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) (fun x hx => by
        rw [Set.uIcc_of_le hL] at hx
        exact prof_eq_zero hγ (hx.1.trans (le_abs_self x)))]
      simp
    rw [hsplit, hzero, add_zero]; unfold Jγ; field_simp
  have up := hg.sum_le_integral
  have low := hg.integral_le_sum
  rw [hI] at up low
  have e1 : ∑ i ∈ Finset.range L, g (0 + ((i + 1 : ℕ) : ℝ)) =
      ∑ l ∈ Icc 1 L, prof γ (l * a) := by
    rw [← sum_range_succ_eq_Icc (fun l : ℕ => prof γ (l * a)) L]
    apply Finset.sum_congr rfl; intro i _
    simp only [g, zero_add]; rw [mul_comm]
  rw [e1] at up
  refine ⟨?_, up⟩
  have hL1 : 1 ≤ L := by
    rcases Nat.eq_zero_or_pos L with h | h
    · subst h; simp at hL; linarith
    · exact h
  obtain ⟨M, rfl⟩ : ∃ M, L = M + 1 := ⟨L - 1, by omega⟩
  rw [Finset.sum_range_succ'] at low
  have h0 : g (0 + ((0 : ℕ) : ℝ)) ≤ 1 := prof_le_one hγ.le _
  have hrest : ∑ i ∈ Finset.range M, g (0 + ((i + 1 : ℕ) : ℝ)) ≤
      ∑ i ∈ Finset.range (M + 1), g (0 + ((i + 1 : ℕ) : ℝ)) := by
    rw [Finset.sum_range_succ]; linarith [prof_nonneg γ (a * (0 + ((M + 1 : ℕ) : ℝ)))]
  rw [e1] at hrest
  have := low.trans (add_le_add hrest h0)
  linarith

end BTwisted
