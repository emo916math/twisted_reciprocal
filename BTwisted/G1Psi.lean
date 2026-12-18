import BTwisted.G1Quad

/-!
# Closed form of the fibre volume `ψ`

`ψ(x, y) = V_E · max(1 - q(x, y), 0)^{(n-1)/2}`, where `q = qform` is the minimum of the height
on the fibre over `(x, y)` and `V_E = ψ(0, 0)`-type constant (the volume of the central fibre).
-/

open Polynomial MeasureTheory

namespace BTwisted

/-- The affine family `w ↦ g_{x,y,w}`. -/
noncomputable def fullFam (n : ℕ) (b x y : ℝ) : AffFam n b (n - 1) where
  G0 := gOf n b x y 0
  L := fun w => gOf n b 0 0 w
  add := fun u v => by rw [← gOf_add]; simp
  smul := fun c u => by rw [← gOf_smul]; simp

lemma fullFam_P (n : ℕ) (b x y : ℝ) (w : Fin (n - 1) → ℝ) :
    (fullFam n b x y).P w = htQ n b (gOf n b x y w) := by
  simp only [AffFam.P, fullFam]; rw [← gOf_add, add_zero, add_zero, zero_add]

lemma fullFam_A (n : ℕ) (b x y : ℝ) (w : Fin (n - 1) → ℝ) :
    (fullFam n b x y).A w = htQ n b (gOf n b 0 0 w) := rfl

/-- The volume of the central unit fibre. -/
noncomputable def psiVE (n : ℕ) (b : ℝ) : ℝ :=
  (volume {w : Fin (n - 1) → ℝ | htQ n b (gOf n b 0 0 w) ≤ 1}).toReal

lemma psiVE_nonneg (n : ℕ) (b : ℝ) : 0 ≤ psiVE n b := ENNReal.toReal_nonneg

/-- Sublevel sets of `w ↦ htQ(g_{x,y,w})` are compact. -/
lemma isCompact_htQ_sublevel (n : ℕ) {b : ℝ} (hb : 1 ≤ |b|) (x y s : ℝ) :
    IsCompact {w : Fin (n - 1) → ℝ | htQ n b (gOf n b x y w) ≤ s} := by
  rcases lt_or_ge s 0 with hs | hs
  · have : {w : Fin (n - 1) → ℝ | htQ n b (gOf n b x y w) ≤ s} = ∅ :=
      Set.eq_empty_of_forall_notMem fun w hw =>
        absurd (lt_of_lt_of_le hs (htQ_nonneg _ _ _)) (not_lt.2 hw)
    rw [this]; exact isCompact_empty
  · have : {w : Fin (n - 1) → ℝ | htQ n b (gOf n b x y w) ≤ s} = fiberSet n b x y (Real.sqrt s) :=
      Set.ext fun w => by
        show htQ n b (gOf n b x y w) ≤ s ↔ htR n b (gOf n b x y w) ≤ Real.sqrt s
        rw [htR_le_iff (Real.sqrt_nonneg _), Real.sq_sqrt hs]
    rw [this]; exact isCompact_fiberSet n hb x y _

/-- **Closed form** of the fibre volume. -/
theorem psi_closed_form {n : ℕ} (hn : 2 ≤ n) {b : ℝ} (hb : 1 ≤ |b|) (x y : ℝ) :
    psi n b x y = (max (1 - qform n b x y) 0) ^ (((n - 1 : ℕ) : ℝ) / 2) * psiVE n b := by
  have hb0 : b ≠ 0 := by rintro rfl; simp at hb; linarith
  set F := fullFam n b x y
  have hk : 1 ≤ n - 1 := by omega
  obtain ⟨r, -, hrle, ⟨v₁, hv₁⟩, hvol⟩ := F.volume_sublevel hk
    (by
      have e : {v | F.P v ≤ F.P 0} = {w | htQ n b (gOf n b x y w) ≤ F.P 0} :=
        Set.ext fun w => by show F.P w ≤ _ ↔ htQ n b (gOf n b x y w) ≤ F.P 0; rw [fullFam_P]
      rw [e]; exact isCompact_htQ_sublevel n hb x y _)
    (isCompact_htQ_sublevel n hb 0 0 1)
  -- `r = q(x, y)`
  have hr : r = qform n b x y := by
    apply le_antisymm
    · obtain ⟨g, hg, hx, hy, hq⟩ := exists_htQ_eq_qform (by omega : 1 ≤ n) hb0 x y
      have := hrle (fun k => g.coeff ((k : ℕ) + 2))
      rw [fullFam_P, ← hx, ← hy, gOf_eta (by omega) b hg, hq] at this
      exact this
    · rw [← hv₁, fullFam_P]
      have := qform_le_htQ (by omega : 1 ≤ n) hb0 (natDegree_gOf_le n (by omega) b x y v₁)
      rwa [evenC_gOf, oddC_gOf] at this
  have h1 : psi n b x y = (volume {v | F.P v ≤ 1}).toReal := by
    unfold psi fiberSet
    congr 2
    ext w
    show htR n b _ ≤ 1 ↔ F.P w ≤ 1
    rw [fullFam_P, htR_le_iff zero_le_one, one_pow]
  rw [h1, hvol 1, hr]
  rfl

end BTwisted
