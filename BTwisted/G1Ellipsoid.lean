import BTwisted.G1Fiber

/-!
# Sections of the height ellipsoid

`htQ n b` is a positive semidefinite quadratic form on `ℝ[X]`. For an affine family
`v ↦ G₀ + L v` (with `L` linear on `ℝᵏ`) whose sublevel sets are compact, we complete the square:
there is a minimizer `v*` with `htQ(G₀ + L(v* + u)) = r + htQ(L u)`, so that

  `vol {v : htQ(G₀ + L v) ≤ s} = (s - r)₊^{k/2} · vol {u : htQ(L u) ≤ 1}`   (`ellipsoid_volume`).
-/

open Polynomial MeasureTheory
open scoped Pointwise

namespace BTwisted

/-- The bilinear form attached to `htQ`. -/
noncomputable def htBil (n : ℕ) (b : ℝ) (g h : ℝ[X]) : ℝ :=
  ∑ i ∈ Finset.range (2 * n + 1), |b| ^ i * (tau n b g).coeff i * (tau n b h).coeff i

lemma htQ_add (n : ℕ) (b : ℝ) (g h : ℝ[X]) :
    htQ n b (g + h) = htQ n b g + 2 * htBil n b g h + htQ n b h := by
  simp only [htQ, htBil, tau_add, coeff_add, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro i _; ring

lemma htBil_C_mul_right (n : ℕ) (b c : ℝ) (g h : ℝ[X]) :
    htBil n b g (C c * h) = c * htBil n b g h := by
  simp only [htBil, tau_C_mul, coeff_C_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _; ring

lemma htBil_sq_le (n : ℕ) (b : ℝ) (g h : ℝ[X]) :
    htBil n b g h ^ 2 ≤ htQ n b g * htQ n b h := by
  have := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (2 * n + 1))
    (fun i => Real.sqrt (|b| ^ i) * (tau n b g).coeff i)
    (fun i => Real.sqrt (|b| ^ i) * (tau n b h).coeff i)
  have e1 : ∀ i, Real.sqrt (|b| ^ i) ^ 2 = |b| ^ i := fun i => Real.sq_sqrt (by positivity)
  simp only [mul_pow, e1] at this
  convert this using 2 <;> try rfl
  · unfold htBil
    apply Finset.sum_congr rfl; intro i _
    have := e1 i
    rw [show |b| ^ i * (tau n b g).coeff i * (tau n b h).coeff i =
      (Real.sqrt (|b| ^ i)) ^ 2 * (tau n b g).coeff i * (tau n b h).coeff i by rw [this]]
    ring

lemma abs_htBil_le (n : ℕ) (b : ℝ) (g h : ℝ[X]) :
    |htBil n b g h| ≤ Real.sqrt (htQ n b g) * Real.sqrt (htQ n b h) := by
  rw [← Real.sqrt_mul (htQ_nonneg _ _ _), ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (htBil_sq_le n b g h)

/-- If `2tβ + t²a ≥ 0` for all real `t` (with `a ≥ 0`), then `β = 0`. -/
lemma eq_zero_of_forall_quad_nonneg {β a : ℝ} (ha : 0 ≤ a)
    (h : ∀ t : ℝ, 0 ≤ 2 * t * β + t ^ 2 * a) : β = 0 := by
  have h1 := h (-β / (1 + a))
  have hpos : 0 < 1 + a := by linarith
  have e : 2 * (-β / (1 + a)) * β + (-β / (1 + a)) ^ 2 * a =
      -(β ^ 2 * (2 + a)) / (1 + a) ^ 2 := by field_simp; ring
  rw [e, le_div_iff₀ (by positivity), zero_mul, neg_nonneg] at h1
  have : β ^ 2 ≤ 0 := by nlinarith [sq_nonneg β]
  nlinarith [sq_nonneg β]

section Ellipsoid

variable {n : ℕ} {b : ℝ} {k : ℕ}

/-- The data of an affine family `v ↦ G₀ + L v` with `L` linear. -/
structure AffFam (n : ℕ) (b : ℝ) (k : ℕ) where
  G0 : ℝ[X]
  L : (Fin k → ℝ) → ℝ[X]
  add : ∀ u v, L (u + v) = L u + L v
  smul : ∀ (c : ℝ) u, L (c • u) = C c * L u

variable (F : AffFam n b k)

lemma AffFam.L_zero : F.L 0 = 0 := by
  have := F.smul 0 0; rwa [zero_smul, C_0, zero_mul] at this

lemma AffFam.continuous_coeff (i : ℕ) : Continuous fun v => (tau n b (F.L v)).coeff i := by
  let ℓ : (Fin k → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun v => (tau n b (F.L v)).coeff i
      map_add' := fun u v => by rw [F.add, tau_add, coeff_add]
      map_smul' := fun c u => by rw [F.smul, tau_C_mul, coeff_C_mul]; rfl }
  exact ℓ.continuous_of_finiteDimensional

/-- `v ↦ htQ(G₀ + L v)`. -/
noncomputable def AffFam.P (v : Fin k → ℝ) : ℝ := htQ n b (F.G0 + F.L v)

/-- `u ↦ htQ(L u)`. -/
noncomputable def AffFam.A (u : Fin k → ℝ) : ℝ := htQ n b (F.L u)

lemma AffFam.continuous_P : Continuous F.P := by
  unfold AffFam.P htQ
  refine continuous_finsetSum _ fun i _ => ?_
  simp only [tau_add, coeff_add]
  exact continuous_const.mul ((continuous_const.add (F.continuous_coeff i)).pow 2)

lemma AffFam.A_smul (c : ℝ) (u : Fin k → ℝ) : F.A (c • u) = c ^ 2 * F.A u := by
  simp only [AffFam.A, F.smul, htQ_C_mul]

/-- Completing the square, given compact sublevel sets. -/
theorem AffFam.complete_square (hcpt : IsCompact {v | F.P v ≤ F.P 0}) :
    ∃ v₀ : Fin k → ℝ, ∀ u, F.P (v₀ + u) = F.P v₀ + F.A u := by
  obtain ⟨v₀, -, hmin⟩ := hcpt.exists_isMinOn ⟨0, show F.P 0 ≤ F.P 0 from le_rfl⟩ F.continuous_P.continuousOn
  have hglob : ∀ v, F.P v₀ ≤ F.P v := by
    intro v
    by_cases hv : F.P v ≤ F.P 0
    · exact hmin hv
    · exact (hmin (show F.P 0 ≤ F.P 0 from le_rfl)).trans (le_of_not_ge hv)
  have hexp : ∀ u, F.P (v₀ + u) = F.P v₀ + 2 * htBil n b (F.G0 + F.L v₀) (F.L u) + F.A u := by
    intro u
    simp only [AffFam.P, AffFam.A, F.add, ← add_assoc]
    exact htQ_add n b _ _
  refine ⟨v₀, fun u => ?_⟩
  have hβ : htBil n b (F.G0 + F.L v₀) (F.L u) = 0 := by
    apply eq_zero_of_forall_quad_nonneg (htQ_nonneg n b (F.L u))
    intro t
    have := hglob (v₀ + t • u)
    rw [hexp, F.smul, htBil_C_mul_right, AffFam.A, F.smul, htQ_C_mul] at this
    nlinarith
  rw [hexp, hβ]; ring

/-- The fibres are translates of dilates of `E = {A ≤ 1}`. -/
theorem AffFam.volume_sublevel (hk : 1 ≤ k) (hcpt : IsCompact {v | F.P v ≤ F.P 0})
    (hE : IsCompact {u | F.A u ≤ 1}) :
    ∃ r : ℝ, 0 ≤ r ∧ (∀ v, r ≤ F.P v) ∧ (∃ v, F.P v = r) ∧ ∀ s : ℝ,
      (volume {v | F.P v ≤ s}).toReal =
        (max (s - r) 0) ^ ((k : ℝ) / 2) * (volume {u | F.A u ≤ 1}).toReal := by
  obtain ⟨v₀, hv₀⟩ := F.complete_square hcpt
  set r := F.P v₀
  set E := {u | F.A u ≤ 1}
  have hA0 : ∀ u, 0 ≤ F.A u := fun u => htQ_nonneg _ _ _
  -- positivity of `A`
  have hApos : ∀ u, F.A u = 0 → u = 0 := by
    intro u hu
    by_contra hne
    obtain ⟨R, hR⟩ := hE.isBounded.subset_closedBall 0
    have hnu : 0 < ‖u‖ := norm_pos_iff.2 hne
    have hmem : ((R + 1) / ‖u‖) • u ∈ E := by
      show F.A _ ≤ 1; rw [F.A_smul, hu, mul_zero]; exact zero_le_one
    have := hR hmem
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by
        have : 0 ≤ R := by
          have h0 : (0 : Fin k → ℝ) ∈ E := by
            show F.A 0 ≤ 1; rw [AffFam.A, F.L_zero]; simp [htQ, tau]
          have := hR h0
          rwa [Metric.mem_closedBall, dist_self] at this
        positivity), div_mul_cancel₀ _ hnu.ne'] at this
    linarith
  refine ⟨r, htQ_nonneg _ _ _, fun v => ?_, ⟨v₀, rfl⟩, fun s => ?_⟩
  · have := hv₀ (v - v₀); rw [add_sub_cancel] at this; rw [this]; linarith [hA0 (v - v₀)]
  have hPv : ∀ v, F.P v = r + F.A (v - v₀) := by
    intro v; have := hv₀ (v - v₀); rwa [add_sub_cancel] at this
  rcases lt_trichotomy s r with hs | hs | hs
  · have : {v | F.P v ≤ s} = ∅ := by
      ext v; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_le]
      rw [hPv]; linarith [hA0 (v - v₀)]
    rw [this, max_eq_right (by linarith), Real.zero_rpow (by positivity)]
    simp
  · have hset0 : {v | F.P v ≤ s} = {v₀} := by
      ext v; simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
      rw [hPv, hs]
      constructor
      · intro h; exact sub_eq_zero.1 (hApos _ (le_antisymm (by linarith) (hA0 _)))
      · rintro rfl; rw [sub_self, AffFam.A, F.L_zero]; simp [htQ, tau]
    haveI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    rw [hset0, measure_singleton, hs, sub_self, max_self, Real.zero_rpow (by positivity)]
    simp
  · set c := Real.sqrt (s - r)
    have hc : 0 < c := Real.sqrt_pos.2 (by linarith)
    have hset : {v | F.P v ≤ s} = v₀ +ᵥ (c • E) := by
      ext v
      rw [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub,
        Set.mem_smul_set_iff_inv_smul_mem₀ hc.ne']
      show F.P v ≤ s ↔ F.A _ ≤ 1
      rw [F.A_smul, hPv, inv_pow, Real.sq_sqrt (by linarith), inv_mul_le_iff₀ (by linarith)]
      constructor <;> intro h <;> linarith
    rw [hset, measure_vadd, Measure.addHaar_smul, ENNReal.toReal_mul, ENNReal.toReal_ofReal
      (by positivity), Module.finrank_fin_fun, abs_pow, abs_of_pos hc, max_eq_left (by linarith)]
    congr 1
    rw [show c = (s - r) ^ (1 / 2 : ℝ) from Real.sqrt_eq_rpow _, ← Real.rpow_natCast,
      ← Real.rpow_mul (by linarith)]
    congr 1; ring

end Ellipsoid

/-- `max (s, 0)^γ` is Lipschitz below `B`, for `γ ≥ 1`. -/
lemma rpow_max_sub_le {γ a s B : ℝ} (hγ : 1 ≤ γ) (has : a ≤ s) (hsB : s ≤ B) (hB : 0 ≤ B) :
    (max s 0) ^ γ - (max a 0) ^ γ ≤ γ * B ^ (γ - 1) * (s - a) := by
  rcases le_or_gt s 0 with hs | hs
  · rw [max_eq_right hs, max_eq_right (by linarith), sub_self]
    have : 0 ≤ s - a := by linarith
    positivity
  rw [max_eq_left hs.le]
  -- tangent-line inequality at `s`: `m^γ ≥ s^γ - γ s^{γ-1} (s - m)` for `m = max a 0 ∈ [0, s]`
  set m := max a 0
  have hm0 : 0 ≤ m := le_max_right _ _
  have hms : m ≤ s := max_le has hs.le
  have hbern := one_add_mul_self_le_rpow_one_add (s := (m - s) / s) (by
    rw [le_div_iff₀ hs]; linarith) hγ
  have e : 1 + (m - s) / s = m / s := by field_simp; ring
  rw [e, Real.div_rpow hm0 hs.le, le_div_iff₀ (by positivity)] at hbern
  have hsγ : s ^ γ = s ^ (γ - 1) * s := by
    rw [← Real.rpow_add_one hs.ne']; ring_nf
  have h1 : s ^ γ - m ^ γ ≤ γ * s ^ (γ - 1) * (s - m) := by
    have : (1 + γ * ((m - s) / s)) * s ^ γ = s ^ γ - γ * s ^ (γ - 1) * (s - m) := by
      rw [hsγ]; field_simp; ring
    linarith
  have h2 : s ^ (γ - 1) ≤ B ^ (γ - 1) := Real.rpow_le_rpow hs.le hsB (by linarith)
  have h3 : s - m ≤ s - a := by linarith [le_max_left a 0]
  calc s ^ γ - m ^ γ ≤ γ * s ^ (γ - 1) * (s - m) := h1
    _ ≤ γ * B ^ (γ - 1) * (s - a) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left h2 (by linarith)) h3 (by linarith)
          (by positivity)

end BTwisted
