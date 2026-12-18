import BTwisted.G1Count
import BTwisted.Defs

/-!
# Volumes of balls, ellipsoids and the profile integrals `J_γ`

* `integral_prof`: `∫_ℝ (1 - x²)₊^γ dx = 2 J_γ`;
* `integral_max_sub_sq_rpow`: `∫_ℝ (A - βy²)₊^γ dy = A^{γ+1/2} · 2J_γ/√β`;
* `volume_sumsq_le`: `vol{Σ xᵢ² ≤ r} = r^{k/2} V_k`;
* `ballVol_succ`: `V_{k+1} = 2 J_{k/2} V_k`;
* `volume_diag_ellipsoid`: `vol{Σ cᵢ uᵢ² ≤ 1} = V_k / ∏ √cᵢ`.
-/

open Real MeasureTheory Set

namespace BTwisted

lemma continuous_prof {γ : ℝ} (hγ : 0 ≤ γ) : Continuous (prof γ) := by
  unfold prof
  exact ((continuous_const.sub (continuous_id.pow 2)).max continuous_const).rpow_const
    (fun _ => Or.inr hγ)

lemma prof_eq_zero_of_not_mem {γ : ℝ} (hγ : 0 < γ) {x : ℝ} (hx : x ∉ Ioc (-1 : ℝ) 1) :
    prof γ x = 0 := by
  apply prof_eq_zero hγ
  simp only [mem_Ioc, not_and_or, not_lt, not_le] at hx
  rcases hx with h | h
  · rw [abs_of_neg (by linarith)]; linarith
  · rw [abs_of_pos (by linarith)]; linarith

lemma integrable_prof {γ : ℝ} (hγ : 0 < γ) : Integrable (prof γ) := by
  apply (continuous_prof hγ.le).integrable_of_hasCompactSupport
  apply HasCompactSupport.intro (isCompact_Icc (a := -1) (b := 1))
  intro x hx
  exact prof_eq_zero_of_not_mem hγ (fun h => hx (Ioc_subset_Icc_self h))

lemma integral_prof {γ : ℝ} (hγ : 0 < γ) : ∫ x, prof γ x = 2 * Jγ γ := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioc (-1 : ℝ) 1)
    (fun x hx => prof_eq_zero_of_not_mem hγ hx), ← intervalIntegral.integral_of_le (by norm_num)]
  have hii : ∀ a b : ℝ, IntervalIntegrable (prof γ) volume a b :=
    fun a b => (continuous_prof hγ.le).intervalIntegrable a b
  rw [← intervalIntegral.integral_add_adjacent_intervals (hii (-1) 0) (hii 0 1)]
  have h1 : ∫ x in (-1 : ℝ)..0, prof γ x = ∫ x in (0 : ℝ)..1, prof γ x := by
    have := intervalIntegral.integral_comp_neg (a := 0) (b := 1) (prof γ)
    simp only [prof_even, neg_zero] at this
    exact this.symm
  rw [h1]; unfold Jγ; ring

/-- `∫_ℝ (A - βy²)₊^γ dy = A^{γ+1/2} · 2J_γ/√β`. -/
lemma integral_max_sub_sq_rpow {γ A β : ℝ} (hγ : 0 < γ) (hA : 0 ≤ A) (hβ : 0 < β) :
    ∫ y, (max (A - β * y ^ 2) 0) ^ γ = A ^ (γ + 1 / 2) * (2 * Jγ γ / √β) := by
  rcases hA.eq_or_lt with h | h
  · subst h
    have : ∀ y : ℝ, (max (0 - β * y ^ 2) 0) ^ γ = 0 := by
      intro y
      rw [max_eq_right (by nlinarith [sq_nonneg y]), zero_rpow hγ.ne']
    simp only [this, integral_zero]
    rw [zero_rpow (by linarith)]; ring
  · set c := √A / √β with hc_def
    have hsA : 0 < √A := sqrt_pos.2 h
    have hsβ : 0 < √β := sqrt_pos.2 hβ
    have hc : 0 < c := by positivity
    have hpt : ∀ u, (max (A - β * (c * u) ^ 2) 0) ^ γ = A ^ γ * prof γ u := by
      intro u
      have e : A - β * (c * u) ^ 2 = A * (1 - u ^ 2) := by
        rw [hc_def, mul_pow, div_pow, sq_sqrt h.le, sq_sqrt hβ.le]
        field_simp
      rw [e, show (0 : ℝ) = A * 0 by ring, ← mul_max_of_nonneg _ _ h.le,
        mul_rpow h.le (le_max_right _ _)]
      rfl
    have key := Measure.integral_comp_mul_left (fun y => (max (A - β * y ^ 2) 0) ^ γ) c
    simp only [hpt] at key
    rw [integral_const_mul, integral_prof hγ, abs_of_pos (inv_pos.2 hc), smul_eq_mul] at key
    have e2 : ∫ y, (max (A - β * y ^ 2) 0) ^ γ = c * (A ^ γ * (2 * Jγ γ)) := by
      rw [key]; field_simp
    rw [e2, hc_def, rpow_add h, sqrt_eq_rpow A]
    field_simp

/-- `vol{x ∈ ℝ^k : Σ xᵢ² ≤ r} = r^{k/2} V_k`. -/
lemma volume_sumsq_le {k : ℕ} (hk : 1 ≤ k) {r : ℝ} (hr : 0 ≤ r) :
    volume {x : Fin k → ℝ | ∑ i, x i ^ 2 ≤ r} =
      ENNReal.ofReal (r ^ ((k : ℝ) / 2) * ballVol k) := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hpre : {x : Fin k → ℝ | ∑ i, x i ^ 2 ≤ r} =
      (WithLp.toLp 2) ⁻¹' Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) (√r) := by
    ext x
    simp only [mem_setOf_eq, mem_preimage, mem_closedBall_zero_iff, EuclideanSpace.norm_eq,
      Real.norm_eq_abs, sq_abs, PiLp.toLp_apply]
    rw [Real.sqrt_le_sqrt_iff hr]
  rw [hpre, (PiLp.volume_preserving_toLp (Fin k)).measure_preimage
    measurableSet_closedBall.nullMeasurableSet, EuclideanSpace.volume_closedBall,
    Fintype.card_fin, ← ENNReal.ofReal_pow (sqrt_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  unfold ballVol
  rw [sqrt_eq_rpow, sqrt_eq_rpow, ← rpow_natCast, ← rpow_mul hr, ← rpow_natCast,
    ← rpow_mul pi_pos.le]
  ring_nf

lemma ballVol_nonneg (k : ℕ) : 0 ≤ ballVol k := by
  unfold ballVol
  exact div_nonneg (rpow_nonneg pi_pos.le _) (Gamma_pos_of_pos (by positivity)).le

/-- **Slicing the ball**: `V_{k+1} = 2 J_{k/2} V_k`. -/
lemma ballVol_succ {k : ℕ} (hk : 1 ≤ k) : ballVol (k + 1) = 2 * Jγ ((k : ℝ) / 2) * ballVol k := by
  have hγ : 0 < (k : ℝ) / 2 := by have : (1 : ℝ) ≤ k := by exact_mod_cast hk
                                  linarith
  have h1 := volume_sumsq_le (k := k + 1) (by omega) zero_le_one
  set S : Set (ℝ × (Fin k → ℝ)) := {p | p.1 ^ 2 + ∑ j, p.2 j ^ 2 ≤ 1}
  have hS : MeasurableSet S := by
    apply measurableSet_le _ measurable_const
    fun_prop
  have hpre : {x : Fin (k + 1) → ℝ | ∑ i, x i ^ 2 ≤ 1} =
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0) ⁻¹' S := by
    ext x
    simp only [mem_setOf_eq, mem_preimage, S, Fin.sum_univ_succ, MeasurableEquiv.piFinSuccAbove_apply,
      Fin.succAbove_zero]
    rfl
  rw [hpre, (volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0).measure_preimage
    hS.nullMeasurableSet, Measure.volume_eq_prod, Measure.prod_apply hS] at h1
  have hslice : ∀ x : ℝ, volume (Prod.mk x ⁻¹' S) =
      ENNReal.ofReal (ballVol k * prof ((k : ℝ) / 2) x) := by
    intro x
    have e : Prod.mk x ⁻¹' S = {v : Fin k → ℝ | ∑ j, v j ^ 2 ≤ 1 - x ^ 2} := by
      ext v; simp only [mem_preimage, S, mem_setOf_eq]; constructor <;> intro h <;> linarith
    rw [e]
    rcases le_or_gt 0 (1 - x ^ 2) with hx | hx
    · rw [volume_sumsq_le hk hx]
      unfold prof
      rw [max_eq_left hx, mul_comm]
    · have : {v : Fin k → ℝ | ∑ j, v j ^ 2 ≤ 1 - x ^ 2} = ∅ := by
        ext v
        simp only [mem_setOf_eq, mem_empty_iff_false, iff_false, not_le]
        exact lt_of_lt_of_le hx (Finset.sum_nonneg (fun j _ => sq_nonneg (v j)))
      rw [this, measure_empty]
      unfold prof
      rw [max_eq_right hx.le, zero_rpow hγ.ne', mul_zero, ENNReal.ofReal_zero]
  simp_rw [hslice] at h1
  rw [← ofReal_integral_eq_lintegral_ofReal ((integrable_prof hγ).const_mul _)
    (Filter.Eventually.of_forall (fun x => mul_nonneg (ballVol_nonneg k) (prof_nonneg _ _))),
    integral_const_mul, integral_prof hγ, one_rpow, one_mul] at h1
  have := (ENNReal.ofReal_eq_ofReal_iff (mul_nonneg (ballVol_nonneg k)
    (mul_nonneg zero_le_two (intervalIntegral.integral_nonneg zero_le_one
      (fun x _ => prof_nonneg _ x)))) (ballVol_nonneg _)).1 h1
  unfold Jγ; rw [← this]; ring

/-- `vol{u : Σ cᵢ uᵢ² ≤ 1} = V_k / ∏ √cᵢ`. -/
lemma volume_diag_ellipsoid {k : ℕ} (hk : 1 ≤ k) (c : Fin k → ℝ) (hc : ∀ i, 0 < c i) :
    volume {u : Fin k → ℝ | ∑ i, c i * u i ^ 2 ≤ 1} =
      ENNReal.ofReal (ballVol k / ∏ i, √(c i)) := by
  set S : (Fin k → ℝ) →ₗ[ℝ] (Fin k → ℝ) := Matrix.toLin' (Matrix.diagonal (fun i => √(c i)))
  have hdet : LinearMap.det S = ∏ i, √(c i) := by
    rw [LinearMap.det_toLin', Matrix.det_diagonal]
  have hpos : 0 < ∏ i, √(c i) := Finset.prod_pos (fun i _ => sqrt_pos.2 (hc i))
  have hpre : {u : Fin k → ℝ | ∑ i, c i * u i ^ 2 ≤ 1} = S ⁻¹' {x | ∑ i, x i ^ 2 ≤ 1} := by
    ext u
    simp only [mem_setOf_eq, mem_preimage, S, Matrix.toLin'_apply, Matrix.mulVec_diagonal,
      mul_pow, sq_sqrt (hc _).le]
  rw [hpre, Measure.addHaar_preimage_linearMap volume (by rw [hdet]; exact hpos.ne'),
    volume_sumsq_le hk zero_le_one, hdet, ← ENNReal.ofReal_mul (abs_nonneg _)]
  congr 1
  rw [one_rpow, one_mul, abs_of_pos (inv_pos.2 hpos)]
  ring

lemma ballVol_pos (k : ℕ) : 0 < ballVol k := by
  unfold ballVol
  exact div_pos (rpow_pos_of_pos pi_pos _) (Gamma_pos_of_pos (by positivity))

/-- The general form of `integral_max_sub_sq_rpow`, for any `A`. -/
lemma integral_max_sub_sq_rpow' {γ A β : ℝ} (hγ : 0 < γ) (hβ : 0 < β) :
    ∫ y, (max (A - β * y ^ 2) 0) ^ γ = (max A 0) ^ (γ + 1 / 2) * (2 * Jγ γ / √β) := by
  rcases le_or_gt 0 A with hA | hA
  · rw [max_eq_left hA]; exact integral_max_sub_sq_rpow hγ hA hβ
  · have : ∀ y : ℝ, (max (A - β * y ^ 2) 0) ^ γ = 0 := by
      intro y
      rw [max_eq_right (by nlinarith [sq_nonneg y]), zero_rpow hγ.ne']
    simp only [this, integral_zero]
    rw [max_eq_right hA.le, zero_rpow (by linarith), zero_mul]

lemma integrable_max_sub_sq_rpow {γ A β : ℝ} (hγ : 0 < γ) (hβ : 0 < β) :
    Integrable (fun y : ℝ => (max (A - β * y ^ 2) 0) ^ γ) := by
  apply Continuous.integrable_of_hasCompactSupport
  · exact ((continuous_const.sub (continuous_const.mul (continuous_id.pow 2))).max
      continuous_const).rpow_const (fun _ => Or.inr hγ.le)
  · set R := √(|A| / β) + 1
    apply HasCompactSupport.intro (isCompact_Icc (a := -R) (b := R))
    intro y hy
    have hR : R < |y| := by
      simp only [mem_Icc, not_and_or, not_le] at hy
      rcases hy with h | h
      · rw [abs_of_neg (by have := sqrt_nonneg (|A| / β); simp only [R] at h; linarith)]
        linarith
      · rw [abs_of_pos (by have := sqrt_nonneg (|A| / β); simp only [R] at h; linarith)]
        exact h
    have h1 : |A| / β < y ^ 2 := by
      have hs := sqrt_nonneg (|A| / β)
      have : √(|A| / β) < |y| := by simp only [R] at hR; linarith
      have h2 := (Real.sqrt_lt' (by linarith)).1 this
      rwa [sq_abs] at h2
    have h3 : |A| < β * y ^ 2 := by
      rw [div_lt_iff₀ hβ] at h1; linarith
    show (max (A - β * y ^ 2) 0) ^ γ = 0
    rw [max_eq_right (by linarith [le_abs_self A]), zero_rpow hγ.ne']

end BTwisted
