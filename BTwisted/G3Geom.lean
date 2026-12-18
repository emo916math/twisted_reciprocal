import BTwisted.Literature

/-!
# Lattice points in a parallelogram

`card_parallelogram_le`: a parallelogram `{x : |L₁ x| ≤ R₁, |L₂ x| ≤ R₂}` containing two linearly
independent integer points contains at most `12 R₁ R₂ / |det L|` integer points (Blichfeldt).
-/

open MeasureTheory

namespace BTwisted

/-- The parallelogram `{x : |a x₀ + b x₁| ≤ R₁, |c x₀ + d x₁| ≤ R₂}`. -/
def para (a b c d R₁ R₂ : ℝ) : Set (Fin 2 → ℝ) :=
  {x | |a * x 0 + b * x 1| ≤ R₁ ∧ |c * x 0 + d * x 1| ≤ R₂}

/-- The matrix `!![a, b; c, d]`. -/
def pmat (a b c d : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![a, b; c, d]

lemma para_eq_preimage (a b c d R₁ R₂ : ℝ) :
    para a b c d R₁ R₂ =
      Matrix.toLin' (pmat a b c d) ⁻¹' Set.pi Set.univ (fun i => Set.Icc (-![R₁, R₂] i) (![R₁, R₂] i)) := by
  ext x
  simp only [para, Set.mem_setOf_eq, Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies,
    Fin.forall_fin_two, Matrix.toLin'_apply, pmat, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one, Set.mem_Icc, abs_le]

lemma volume_para (a b c d R₁ R₂ : ℝ) (hdet : a * d - b * c ≠ 0) (h₁ : 0 ≤ R₁) (h₂ : 0 ≤ R₂) :
    (volume (para a b c d R₁ R₂)).toReal = 4 * R₁ * R₂ / |a * d - b * c| := by
  have hdet' : LinearMap.det (Matrix.toLin' (pmat a b c d)) ≠ 0 := by
    rw [LinearMap.det_toLin', pmat, Matrix.det_fin_two_of]; exact hdet
  rw [para_eq_preimage, MeasureTheory.Measure.addHaar_preimage_linearMap _ hdet', Set.pi_univ_Icc,
    Real.volume_Icc_pi,
    LinearMap.det_toLin', pmat, Matrix.det_fin_two_of]
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by linarith), abs_inv]
  field_simp
  ring

lemma convex_para (a b c d R₁ R₂ : ℝ) : Convex ℝ (para a b c d R₁ R₂) := by
  rw [para_eq_preimage]
  exact (convex_pi fun i _ => convex_Icc _ _).linear_preimage _

lemma isCompact_para (a b c d R₁ R₂ : ℝ) (hdet : a * d - b * c ≠ 0) :
    IsCompact (para a b c d R₁ R₂) := by
  have hM : IsUnit (pmat a b c d).det := by
    rw [pmat, Matrix.det_fin_two_of]; exact isUnit_iff_ne_zero.2 hdet
  set box := Set.pi Set.univ (fun i : Fin 2 => Set.Icc (-![R₁, R₂] i) (![R₁, R₂] i))
  have hbox : IsCompact box := isCompact_univ_pi fun i => isCompact_Icc
  have : para a b c d R₁ R₂ = Matrix.toLin' (pmat a b c d)⁻¹ '' box := by
    rw [para_eq_preimage]
    ext x
    simp only [Set.mem_preimage, Set.mem_image]
    constructor
    · intro hx
      refine ⟨_, hx, ?_⟩
      rw [Matrix.toLin'_apply, Matrix.toLin'_apply, Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul _ hM, Matrix.one_mulVec]
    · rintro ⟨y, hy, rfl⟩
      rwa [Matrix.toLin'_apply, Matrix.toLin'_apply, Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv _ hM, Matrix.one_mulVec]
  rw [this]
  exact hbox.image (LinearMap.continuous_of_finiteDimensional _)

/-- **Lattice points in a parallelogram.** -/
theorem card_para_le (a b c d R₁ R₂ : ℝ) (hdet : a * d - b * c ≠ 0) (v w : Fin 2 → ℤ)
    (hv : (fun i => (v i : ℝ)) ∈ para a b c d R₁ R₂) (hw : (fun i => (w i : ℝ)) ∈ para a b c d R₁ R₂)
    (hind : v 0 * w 1 - v 1 * w 0 ≠ 0) :
    (({z : Fin 2 → ℤ | (fun i => (z i : ℝ)) ∈ para a b c d R₁ R₂}.ncard : ℕ) : ℝ) ≤
      12 * R₁ * R₂ / |a * d - b * c| := by
  obtain ⟨hv1, hv2⟩ := hv
  obtain ⟨hw1, hw2⟩ := hw
  have h₁ : 0 ≤ R₁ := (abs_nonneg _).trans hv1
  have h₂ : 0 ≤ R₂ := (abs_nonneg _).trans hv2
  have hdet0 : 0 < |a * d - b * c| := abs_pos.2 hdet
  -- `|det L| · |det(v,w)| ≤ 2 R₁ R₂`
  have hvw : (1 : ℝ) ≤ |(v 0 : ℝ) * w 1 - v 1 * w 0| := by
    have : (1 : ℤ) ≤ |v 0 * w 1 - v 1 * w 0| := Int.one_le_abs hind
    exact_mod_cast this
  have key : (a * d - b * c) * ((v 0 : ℝ) * w 1 - v 1 * w 0) =
      (a * v 0 + b * v 1) * (c * w 0 + d * w 1) - (a * w 0 + b * w 1) * (c * v 0 + d * v 1) := by
    ring
  have hle : |a * d - b * c| ≤ 2 * R₁ * R₂ := by
    have h3 : |a * d - b * c| * |(v 0 : ℝ) * w 1 - v 1 * w 0| ≤ 2 * R₁ * R₂ := by
      rw [← abs_mul, key]
      calc _ ≤ |(a * v 0 + b * v 1) * (c * w 0 + d * w 1)| +
            |(a * w 0 + b * w 1) * (c * v 0 + d * v 1)| := abs_sub _ _
        _ ≤ R₁ * R₂ + R₁ * R₂ := by
            rw [abs_mul, abs_mul]
            gcongr
        _ = _ := by ring
    nlinarith [abs_nonneg (a * d - b * c)]
  have hB := blichfeldt_plane (para a b c d R₁ R₂) (convex_para _ _ _ _ _ _)
    (isCompact_para _ _ _ _ _ _ hdet) 0 v w
    ⟨by simp [h₁], by simp [h₂]⟩ ⟨hv1, hv2⟩ ⟨hw1, hw2⟩ (by simpa using hind)
  rw [volume_para _ _ _ _ _ _ hdet h₁ h₂] at hB
  have : 2 ≤ 4 * R₁ * R₂ / |a * d - b * c| := by
    rw [le_div_iff₀ hdet0]; linarith
  calc _ ≤ 2 * (4 * R₁ * R₂ / |a * d - b * c|) + 2 := hB
    _ ≤ 2 * (4 * R₁ * R₂ / |a * d - b * c|) + (4 * R₁ * R₂ / |a * d - b * c|) := by linarith
    _ = _ := by ring

/-- Integer points in a bounded set are finite. -/
lemma finite_int_points {S : Set (Fin 2 → ℝ)} (hS : Bornology.IsBounded S) :
    {z : Fin 2 → ℤ | (fun i => (z i : ℝ)) ∈ S}.Finite := by
  obtain ⟨R, hR⟩ := hS.subset_closedBall 0
  set N : ℕ := ⌈R⌉₊
  apply (Set.Finite.pi (t := fun _ : Fin 2 => (Set.Icc (-(N : ℤ)) N)) (fun _ => Set.finite_Icc _ _)).subset
  intro z hz
  simp only [Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Icc]
  intro i
  have h1 := hR hz
  rw [Metric.mem_closedBall, dist_zero_right] at h1
  have h2 : |(z i : ℝ)| ≤ R := (norm_le_pi_norm (fun i => (z i : ℝ)) i).trans h1
  have h3 : R ≤ (N : ℝ) := Nat.le_ceil R
  rw [abs_le] at h2
  constructor
  · have : (-(N : ℝ)) ≤ z i := by linarith
    exact_mod_cast this
  · have : (z i : ℝ) ≤ N := by linarith
    exact_mod_cast this

lemma finite_para (a b c d R₁ R₂ : ℝ) (hdet : a * d - b * c ≠ 0) :
    {z : Fin 2 → ℤ | (fun i => (z i : ℝ)) ∈ para a b c d R₁ R₂}.Finite :=
  finite_int_points (isCompact_para a b c d R₁ R₂ hdet).isBounded

end BTwisted
