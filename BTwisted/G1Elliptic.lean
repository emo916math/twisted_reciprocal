import BTwisted.G1Lattice
import BTwisted.Defs

/-!
# The archimedean integral `c∞ = ∫ du / √Q(1, u)` as a complete elliptic integral

With `u = tan φ / √|b|`: `c∞ = 2 K(m) / √(|b| α)`, `m = (1 - ι)/2 - β/(4|b|α)`, `ι = sgn b`.
-/

open Real MeasureTheory Set

namespace BTwisted

/-- `k_m(ψ) = 1/√(1 - m sin² ψ)`. -/
noncomputable def kfun (m ψ : ℝ) : ℝ := 1 / √(1 - m * sin ψ ^ 2)

lemma one_sub_m_sin_pos {m : ℝ} (hm : m < 1) (ψ : ℝ) : 0 < 1 - m * sin ψ ^ 2 := by
  have h1 := sin_sq_le_one ψ
  have h0 := sq_nonneg (sin ψ)
  rcases le_or_gt m 0 with h | h
  · nlinarith
  · nlinarith

lemma continuous_kfun {m : ℝ} (hm : m < 1) : Continuous (kfun m) := by
  unfold kfun
  apply Continuous.div continuous_const
  · exact (continuous_const.sub (continuous_const.mul (continuous_sin.pow 2))).sqrt
  · intro ψ; exact (Real.sqrt_pos.2 (one_sub_m_sin_pos hm ψ)).ne'

lemma integral_kfun_period {m : ℝ} (hm : m < 1) :
    ∫ ψ in (-π)..π, kfun m ψ = 4 * ellipticK m := by
  have hc := continuous_kfun hm
  have hii : ∀ a b : ℝ, IntervalIntegrable (kfun m) volume a b :=
    fun a b => hc.intervalIntegrable a b
  have heven : ∀ ψ, kfun m (-ψ) = kfun m ψ := by intro ψ; unfold kfun; rw [sin_neg, neg_sq]
  have hrefl : ∀ ψ, kfun m (π - ψ) = kfun m ψ := by intro ψ; unfold kfun; rw [sin_pi_sub]
  have h1 : ∫ ψ in (-π)..0, kfun m ψ = ∫ ψ in (0 : ℝ)..π, kfun m ψ := by
    have := intervalIntegral.integral_comp_neg (a := 0) (b := π) (kfun m)
    simp only [heven, neg_zero] at this
    exact this.symm
  have h2 : ∫ ψ in (π / 2)..π, kfun m ψ = ∫ ψ in (0 : ℝ)..(π / 2), kfun m ψ := by
    have := intervalIntegral.integral_comp_sub_left (a := 0) (b := π / 2) (kfun m) π
    simp only [hrefl, sub_zero] at this
    rw [show π - π / 2 = π / 2 by ring] at this
    exact this.symm
  rw [← intervalIntegral.integral_add_adjacent_intervals (hii (-π) 0) (hii 0 π), h1,
    ← intervalIntegral.integral_add_adjacent_intervals (hii 0 (π / 2)) (hii (π / 2) π), h2]
  unfold ellipticK
  simp only [kfun]
  ring

namespace QParams

variable (P : QParams)

/-- The pointwise identity behind the substitution `u = tan φ / √|b|`. -/
lemma subst_identity {ι : ℝ} (hι : ι = 1 ∨ ι = -1) (hbι : P.b = ι * |P.b|) {φ : ℝ}
    (hφ : φ ∈ Ioo (-(π / 2)) (π / 2)) :
    |1 / cos φ ^ 2 / √(|P.b|)| * (1 / √(P.Q 1 (tan φ / √(|P.b|)))) =
      1 / √(|P.b| * P.α) * kfun ((1 - ι) / 2 - P.β / (4 * |P.b| * P.α)) (2 * φ) := by
  set B := |P.b|
  have hB : 0 < B := abs_pos.2 P.hb
  have hα := P.hα
  have hβ := P.hβ
  have hc : 0 < cos φ := cos_pos_of_mem_Ioo hφ
  set c := cos φ
  set s := sin φ
  have hsc : s ^ 2 + c ^ 2 = 1 := sin_sq_add_cos_sq φ
  have hι2 : ι ^ 2 = 1 := by rcases hι with h | h <;> rw [h] <;> norm_num
  set m := (1 - ι) / 2 - P.β / (4 * B * P.α)
  have hm : m < 1 := by
    have : 0 < P.β / (4 * B * P.α) := by positivity
    rcases hι with h | h <;> simp only [m, h] <;> linarith
  have hQpos : 0 < P.Q 1 (tan φ / √B) := P.Q_pos (Or.inl one_ne_zero)
  have hkpos : 0 < 1 - m * sin (2 * φ) ^ 2 := one_sub_m_sin_pos hm _
  have hsB : 0 < √B := Real.sqrt_pos.2 hB
  -- the key algebraic identity
  have hc0 : c ≠ 0 := hc.ne'
  have e1 : c ^ 4 * P.Q 1 (tan φ / √B) = P.α * (c ^ 2 + ι * s ^ 2) ^ 2 + P.β * s ^ 2 * c ^ 2 / B := by
    rw [tan_eq_sin_div_cos]
    unfold Q
    have hBsq : √B ^ 2 = B := Real.sq_sqrt hB.le
    have e : (s / c / √B) ^ 2 = s ^ 2 / c ^ 2 / B := by
      rw [div_pow, div_pow, hBsq]
    rw [e, hbι]
    field_simp
  have e2 : (c ^ 2 + ι * s ^ 2) ^ 2 = 1 - 2 * (1 - ι) * c ^ 2 * s ^ 2 := by
    linear_combination s ^ 4 * hι2 + (c ^ 2 + s ^ 2 + 1) * hsc
  have key : c ^ 4 * P.Q 1 (tan φ / √B) = P.α * (1 - m * sin (2 * φ) ^ 2) := by
    rw [e1, e2, sin_two_mul]
    simp only [m]
    field_simp
    ring
  have hL : c ^ 2 * √B * √(P.Q 1 (tan φ / √B)) = √(B * P.α) * √(1 - m * sin (2 * φ) ^ 2) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ c ^ 2), ← Real.sqrt_mul (by positivity),
      ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
    congr 1
    rw [mul_assoc B P.α, ← key]; ring
  have hQs : 0 < √(P.Q 1 (tan φ / √B)) := Real.sqrt_pos.2 hQpos
  have hks : 0 < √(1 - m * sin (2 * φ) ^ 2) := Real.sqrt_pos.2 hkpos
  have hBα : 0 < √(B * P.α) := Real.sqrt_pos.2 (by positivity)
  rw [abs_of_pos (by positivity)]
  unfold kfun
  rw [div_div, one_div_mul_one_div, one_div_mul_one_div, hL]

/-- **`c∞ = 2 K(m) / √(|b| α)`.** -/
theorem cInf_eq {ι : ℝ} (hι : ι = 1 ∨ ι = -1) (hbι : P.b = ι * |P.b|) :
    P.cInf = 2 / √(|P.b| * P.α) * ellipticK ((1 - ι) / 2 - P.β / (4 * |P.b| * P.α)) := by
  set B := |P.b|
  have hB : 0 < B := abs_pos.2 P.hb
  have hsB : 0 < √B := Real.sqrt_pos.2 hB
  set m := (1 - ι) / 2 - P.β / (4 * B * P.α)
  have hm : m < 1 := by
    have : 0 < P.β / (4 * B * P.α) := by have := P.hα; have := P.hβ; positivity
    rcases hι with h | h <;> simp only [m, h] <;> linarith
  set f : ℝ → ℝ := fun φ => tan φ / √B
  set S := Ioo (-(π / 2)) (π / 2)
  have hfS : f '' S = univ := by
    ext u
    simp only [mem_image, mem_univ, iff_true]
    refine ⟨arctan (u * √B), ⟨neg_pi_div_two_lt_arctan _, arctan_lt_pi_div_two _⟩, ?_⟩
    simp only [f]
    rw [tan_arctan]; field_simp
  have hderiv : ∀ φ ∈ S, HasDerivWithinAt f (1 / cos φ ^ 2 / √B) S φ := by
    intro φ hφ
    exact ((hasDerivAt_tan (cos_pos_of_mem_Ioo hφ).ne').div_const _).hasDerivWithinAt
  have hinj : InjOn f S := by
    intro x hx y hy hxy
    simp only [f] at hxy
    have : tan x = tan y := by
      have := congrArg (fun z => z * √B) hxy
      simpa [hsB.ne'] using this
    exact strictMonoOn_tan.injOn hx hy this
  have key := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj
    (fun u => 1 / √(P.Q 1 u))
  rw [hfS, Measure.restrict_univ] at key
  unfold cInf
  rw [key]
  simp only [smul_eq_mul]
  rw [setIntegral_congr_fun measurableSet_Ioo (fun φ hφ => P.subst_identity hι hbι hφ)]
  rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith [pi_pos]),
    intervalIntegral.integral_comp_mul_left (kfun m) (two_ne_zero),
    show 2 * -(π / 2) = -π by ring, show 2 * (π / 2) = π by ring,
    integral_kfun_period hm, smul_eq_mul]
  ring

end QParams

end BTwisted
