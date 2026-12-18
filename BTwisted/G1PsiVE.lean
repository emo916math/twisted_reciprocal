import BTwisted.G1Psi
import BTwisted.G1Volume

/-!
# The volume `psiVE` of the central unit fibre

In the coordinates `v = (x, y, w) ∈ ℝ^{n+1}`, the map `v ↦ (u₀, …, uₙ)`, `uᵢ = [z^{n+i}] τ_b(g_v)`,
is unitriangular, so the full unit ellipsoid `{htQ(g_v) ≤ 1}` has volume `V_{n+1} / ∏ √cᵢ`.
Slicing it over `(x, y)` (Fubini) gives `psiVE · 4 J_γ J_{γ+1/2} / √(αβ)`.
-/

open Polynomial MeasureTheory Real Set

namespace BTwisted

variable (N : ℕ) (b : ℝ)

/-- The polynomial with coordinates `v = (x, y, w)`, `n = N + 1`. -/
noncomputable def Gv (v : Fin (N + 2) → ℝ) : ℝ[X] :=
  gOf (N + 1) b (v 0) (v 1) (fun j : Fin N => v j.succ.succ)

lemma Gv_add (v v' : Fin (N + 2) → ℝ) : Gv N b (v + v') = Gv N b v + Gv N b v' := by
  unfold Gv
  rw [← gOf_add]
  rfl

lemma Gv_smul (c : ℝ) (v : Fin (N + 2) → ℝ) : Gv N b (c • v) = C c * Gv N b v := by
  unfold Gv
  rw [← gOf_smul]
  rfl

/-- The upper coordinates `uᵢ = [z^{n+i}] τ_b(g_v)`. -/
noncomputable def Lmap : (Fin (N + 2) → ℝ) →ₗ[ℝ] (Fin (N + 2) → ℝ) where
  toFun v i := (tau (N + 1) b (Gv N b v)).coeff (N + 1 + i)
  map_add' v v' := by
    ext i
    simp only [Pi.add_apply]
    rw [Gv_add, tau_add, coeff_add]
  map_smul' c v := by
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [Gv_smul, tau_C_mul, coeff_C_mul]

lemma coeff_Gv_zero (v : Fin (N + 2) → ℝ) :
    (Gv N b v).coeff 0 = v 0 - evenC (N + 1) b (upperPoly (N + 1) (fun j : Fin N => v j.succ.succ)) := by
  simp only [Gv, gOf, coeff_add, coeff_C, coeff_C_mul_X, coeff_upperPoly]
  simp

lemma coeff_Gv_one (v : Fin (N + 2) → ℝ) :
    (Gv N b v).coeff 1 = v 1 - oddC (N + 1) b (upperPoly (N + 1) (fun j : Fin N => v j.succ.succ)) := by
  simp only [Gv, gOf, coeff_add, coeff_C, coeff_C_mul_X, coeff_upperPoly]
  simp

lemma coeff_Gv_succ_succ (v : Fin (N + 2) → ℝ) (j : Fin N) :
    (Gv N b v).coeff ((j : ℕ) + 2) = v j.succ.succ := by
  unfold Gv
  exact coeff_gOf (N + 1) b _ _ (fun j : Fin N => v j.succ.succ) j

lemma natDegree_Gv_le (v : Fin (N + 2) → ℝ) : (Gv N b v).natDegree ≤ N + 1 :=
  natDegree_gOf_le (N + 1) (by omega) b _ _ _

lemma upperPoly_zero' : upperPoly (N + 1) (fun _ : Fin N => (0 : ℝ)) = 0 := by
  simp [upperPoly]

/-- The basis vectors map to polynomials of degree `≤ j` with `[z^j] = 1`. -/
lemma Gv_single (j : Fin (N + 2)) :
    (Gv N b (Pi.single j 1)).natDegree ≤ j ∧ (Gv N b (Pi.single j 1)).coeff j = 1 := by
  set v : Fin (N + 2) → ℝ := Pi.single j 1
  have hcoeff : ∀ m : ℕ, (j : ℕ) < m → (Gv N b v).coeff m = 0 := by
    intro m hm
    rcases Nat.lt_or_ge m (N + 2) with hlt | hge
    · rcases m with _ | _ | k
      · omega
      · -- `m = 1`, so `j = 0`
        have hj : j = 0 := Fin.ext (by rw [Fin.val_zero]; omega)
        rw [coeff_Gv_one]
        have hw : (fun i : Fin N => v i.succ.succ) = fun _ => 0 := by
          ext i; simp only [v, hj]; rw [Pi.single_apply, if_neg (Fin.succ_ne_zero _)]
        rw [hw, upperPoly_zero']
        simp only [v, hj]
        rw [Pi.single_apply, if_neg (by intro h; have := congrArg Fin.val h; simp at this)]
        simp [oddC]
      · have hk : k < N := by omega
        have := coeff_Gv_succ_succ N b v ⟨k, hk⟩
        simp only at this
        rw [this]
        simp only [v]
        rw [Pi.single_apply, if_neg]
        intro h
        have := congrArg Fin.val h
        simp at this
        omega
    · exact coeff_eq_zero_of_natDegree_lt (by have := natDegree_Gv_le N b v; omega)
  refine ⟨natDegree_le_iff_coeff_eq_zero.2 (fun m hm => hcoeff m (by exact_mod_cast hm)), ?_⟩
  rcases j with ⟨j, hj⟩
  rcases j with _ | _ | k
  · rw [coeff_Gv_zero]
    have hw : (fun i : Fin N => v i.succ.succ) = fun _ => 0 := by
      ext i; simp only [v]; rw [Pi.single_apply, if_neg (by
        intro h; have := congrArg Fin.val h; simp at this)]
    rw [hw, upperPoly_zero']
    simp [v, evenC]
  · rw [coeff_Gv_one]
    have hw : (fun i : Fin N => v i.succ.succ) = fun _ => 0 := by
      ext i; simp only [v]; rw [Pi.single_apply, if_neg (by
        intro h; have := congrArg Fin.val h; simp at this)]
    rw [hw, upperPoly_zero']
    simp only [v]
    rw [Pi.single_apply, if_pos (by ext; simp)]
    simp [oddC]
  · have hk : k < N := by omega
    have := coeff_Gv_succ_succ N b v ⟨k, hk⟩
    simp only at this
    show (Gv N b v).coeff (k + 2) = 1
    rw [this]
    simp only [v]
    rw [Pi.single_apply, if_pos (by ext; simp)]

/-- **Unimodularity**: `det L = 1`. -/
theorem det_Lmap : LinearMap.det (Lmap N b) = 1 := by
  rw [← LinearMap.det_toMatrix', Matrix.det_of_upperTriangular]
  · apply Finset.prod_eq_one
    intro i _
    rw [LinearMap.toMatrix'_apply]
    show (tau (N + 1) b (Gv N b (Pi.single i 1))).coeff (N + 1 + i) = 1
    obtain ⟨hdeg, hc⟩ := Gv_single N b i
    rw [(tau_natDegree_le_and_coeff b (by omega) hdeg).2, hc]
  · intro i j hij
    rw [LinearMap.toMatrix'_apply]
    show (tau (N + 1) b (Gv N b (Pi.single j 1))).coeff (N + 1 + i) = 0
    obtain ⟨hdeg, -⟩ := Gv_single N b j
    have h := (tau_natDegree_le_and_coeff b (show (j : ℕ) ≤ N + 1 by omega) hdeg).1
    exact coeff_eq_zero_of_natDegree_lt (by
      have : (j : ℕ) < i := hij
      omega)

/-- `htQ(g_v) = ∑ cᵢ uᵢ²`. -/
lemma htQ_Gv (v : Fin (N + 2) → ℝ) :
    htQ (N + 1) b (Gv N b v) = ∑ i : Fin (N + 2), cw (N + 1) b i * (Lmap N b v i) ^ 2 := by
  have h1 : ∑ i : Fin (N + 2), cw (N + 1) b i * (Lmap N b v i) ^ 2 =
      cw (N + 1) b 0 * (Lmap N b v 0) ^ 2 + ∑ i : Fin (N + 1),
        cw (N + 1) b ((i : ℕ) + 1) * (tau (N + 1) b (Gv N b v)).coeff (N + 1 + ((i : ℕ) + 1)) ^ 2 := by
    rw [Fin.sum_univ_succ]
    rfl
  rw [h1, Fin.sum_univ_eq_sum_range (fun i => cw (N + 1) b (i + 1) *
    (tau (N + 1) b (Gv N b v)).coeff (N + 1 + (i + 1)) ^ 2), htQ_eq_upper, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp only [cw]
  rw [if_neg (by omega)]
  ring

variable {N b}

/-- The full unit ellipsoid in the coordinates `v`. -/
def Efull (N : ℕ) (b : ℝ) : Set (Fin (N + 2) → ℝ) := {v | htQ (N + 1) b (Gv N b v) ≤ 1}

lemma Efull_eq : Efull N b =
    Lmap N b ⁻¹' {u : Fin (N + 2) → ℝ | ∑ i : Fin (N + 2), cw (N + 1) b (i : ℕ) * u i ^ 2 ≤ 1} := by
  ext v
  simp only [Efull, mem_setOf_eq, mem_preimage, htQ_Gv]

lemma measurableSet_Efull : MeasurableSet (Efull N b) := by
  rw [Efull_eq]
  apply IsClosed.measurableSet
  apply IsClosed.preimage (LinearMap.continuous_of_finiteDimensional _)
  exact isClosed_le (by fun_prop) continuous_const

/-- `vol(E) = V_{n+1} / ∏ √cᵢ`. -/
theorem volume_Efull (hb : b ≠ 0) :
    volume (Efull N b) = ENNReal.ofReal (ballVol (N + 2) / ∏ i : Fin (N + 2), √(cw (N + 1) b i)) := by
  rw [Efull_eq, Measure.addHaar_preimage_linearMap volume (by rw [det_Lmap]; exact one_ne_zero),
    det_Lmap, inv_one, abs_one, ENNReal.ofReal_one, one_mul]
  exact volume_diag_ellipsoid (by omega) _ (fun i => cw_pos hb _)

/-- The fibre over `(x, y)`. -/
lemma volume_fiber_eq (hb : 1 ≤ |b|) (x y : ℝ) :
    volume {w : Fin N → ℝ | htQ (N + 1) b (gOf (N + 1) b x y w) ≤ 1} =
      ENNReal.ofReal (psi (N + 1) b x y) := by
  have hset : {w : Fin N → ℝ | htQ (N + 1) b (gOf (N + 1) b x y w) ≤ 1} =
      fiberSet (N + 1) b x y 1 := by
    ext w
    simp only [mem_setOf_eq, fiberSet]
    exact ⟨fun h => (htR_le_iff zero_le_one).2 (by rwa [one_pow]),
      fun h => by have := (htR_le_iff zero_le_one).1 h; rwa [one_pow] at this⟩
  unfold psi
  rw [hset, ENNReal.ofReal_toReal]
  exact (isCompact_fiberSet (N + 1) hb x y 1).measure_lt_top.ne

/-- **Fubini**: `vol(E) = ∫∫ ψ(x, y) dx dy`. -/
theorem volume_Efull_fubini (hb : 1 ≤ |b|) :
    volume (Efull N b) = ∫⁻ x, ∫⁻ y, ENNReal.ofReal (psi (N + 1) b x y) := by
  set e1 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 2) => ℝ) 0
  set e2 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) => ℝ) 0
  set S2 : ℝ → Set (ℝ × (Fin N → ℝ)) :=
    fun x => {p | htQ (N + 1) b (gOf (N + 1) b x p.1 p.2) ≤ 1}
  set S1 : Set (ℝ × (Fin (N + 1) → ℝ)) := {q | e2 q.2 ∈ S2 q.1}
  have hpre : Efull N b = e1 ⁻¹' S1 := by
    ext v
    simp only [Efull, mem_setOf_eq, mem_preimage, S1, S2, Gv, e1, e2,
      MeasurableEquiv.piFinSuccAbove_apply]
    rfl
  have hS1 : MeasurableSet S1 := by
    have : S1 = e1.symm ⁻¹' Efull N b := by
      rw [hpre, ← Set.preimage_comp]
      simp
    rw [this]
    exact e1.symm.measurable measurableSet_Efull
  have hS2 : ∀ x, MeasurableSet (S2 x) := by
    intro x
    have : S2 x = e2.symm ⁻¹' (Prod.mk x ⁻¹' S1) := by
      ext p
      simp [S1]
    rw [this]
    exact e2.symm.measurable (measurable_prodMk_left hS1)
  rw [hpre, (volume_preserving_piFinSuccAbove (fun _ : Fin (N + 2) => ℝ) 0).measure_preimage
    hS1.nullMeasurableSet, Measure.volume_eq_prod, Measure.prod_apply hS1]
  apply lintegral_congr
  intro x
  have h1 : Prod.mk x ⁻¹' S1 = e2 ⁻¹' S2 x := rfl
  rw [h1, (volume_preserving_piFinSuccAbove (fun _ : Fin (N + 1) => ℝ) 0).measure_preimage
    (hS2 x).nullMeasurableSet, Measure.volume_eq_prod, Measure.prod_apply (hS2 x)]
  apply lintegral_congr
  intro y
  exact volume_fiber_eq hb x y

/-- `α = |b|ⁿ / A`, `β = 2|b|^{n+1} / m` (`n = N + 1`). -/
noncomputable def qα (N : ℕ) (b : ℝ) : ℝ := |b| ^ (N + 1) / qA (N + 1)
noncomputable def qβ (N : ℕ) (b : ℝ) : ℝ := 2 * |b| ^ (N + 1 + 1) / qM (N + 1)

lemma qα_pos (hb : b ≠ 0) : 0 < qα N b := by
  unfold qα; have := abs_pos.2 hb; have := qA_pos (N + 1); positivity

lemma qβ_pos (hb : b ≠ 0) : 0 < qβ N b := by
  unfold qβ; have := abs_pos.2 hb; have := qM_pos (show 1 ≤ N + 1 by omega); positivity

lemma qform_eq (x y : ℝ) : qform (N + 1) b x y = qα N b * x ^ 2 + qβ N b * y ^ 2 := by
  unfold qform qα qβ; ring

/-- **The central fibre volume**: `psiVE · J_{(n-1)/2} = V_n √(αβ) / (2 ∏ √cᵢ)`. -/
theorem psiVE_mul_J (hN : 1 ≤ N) (hb : 1 ≤ |b|) :
    psiVE (N + 1) b * Jγ ((N : ℝ) / 2) =
      ballVol (N + 1) * (√(qα N b) * √(qβ N b)) / (2 * ∏ i : Fin (N + 2), √(cw (N + 1) b i)) := by
  have hb0 : b ≠ 0 := by rintro rfl; simp at hb; linarith
  have hα := qα_pos (N := N) hb0
  have hβ := qβ_pos (N := N) hb0
  have hγ : 0 < (N : ℝ) / 2 := by have : (1 : ℝ) ≤ N := by exact_mod_cast hN
                                  linarith
  have hγ' : 0 < (N : ℝ) / 2 + 1 / 2 := by linarith
  set V := psiVE (N + 1) b
  have hV := psiVE_nonneg (N + 1) b
  set J := Jγ ((N : ℝ) / 2)
  set J' := Jγ ((N : ℝ) / 2 + 1 / 2)
  have hJ : 0 ≤ J := intervalIntegral.integral_nonneg zero_le_one
    (fun x _ => prof_nonneg ((N : ℝ) / 2) x)
  have hJ' : 0 ≤ J' := intervalIntegral.integral_nonneg zero_le_one
    (fun x _ => prof_nonneg ((N : ℝ) / 2 + 1 / 2) x)
  have hpsi : ∀ x y, psi (N + 1) b x y =
      V * (max ((1 - qα N b * x ^ 2) - qβ N b * y ^ 2) 0) ^ ((N : ℝ) / 2) := by
    intro x y
    rw [psi_closed_form (by omega) hb, qform_eq]
    simp only [Nat.add_sub_cancel]
    rw [mul_comm, show 1 - (qα N b * x ^ 2 + qβ N b * y ^ 2) =
      1 - qα N b * x ^ 2 - qβ N b * y ^ 2 by ring]
  have hF := volume_Efull_fubini (N := N) hb
  rw [volume_Efull hb0] at hF
  -- the inner integral
  have hinner : ∀ x, ∫⁻ y, ENNReal.ofReal (psi (N + 1) b x y) =
      ENNReal.ofReal (V * (2 * J / √(qβ N b)) *
        (max (1 - qα N b * x ^ 2) 0) ^ ((N : ℝ) / 2 + 1 / 2)) := by
    intro x
    simp_rw [hpsi]
    rw [← ofReal_integral_eq_lintegral_ofReal ((integrable_max_sub_sq_rpow hγ hβ).const_mul V)
      (Filter.Eventually.of_forall (fun y => mul_nonneg hV (rpow_nonneg (le_max_right _ _) _))),
      integral_const_mul, integral_max_sub_sq_rpow' hγ hβ]
    congr 1; ring
  simp_rw [hinner] at hF
  have hcont : ∀ x : ℝ, (max (1 - qα N b * x ^ 2) 0) ^ ((N : ℝ) / 2 + 1 / 2) =
      (max (1 - qα N b * x ^ 2) 0) ^ ((N : ℝ) / 2 + 1 / 2) := fun _ => rfl
  rw [← ofReal_integral_eq_lintegral_ofReal
    ((integrable_max_sub_sq_rpow hγ' hα).const_mul _)
    (Filter.Eventually.of_forall (fun x => mul_nonneg (by positivity)
      (rpow_nonneg (le_max_right _ _) _))),
    integral_const_mul, integral_max_sub_sq_rpow' hγ' hα, max_eq_left zero_le_one, one_rpow,
    one_mul] at hF
  have hP : 0 < ∏ i : Fin (N + 2), √(cw (N + 1) b i) :=
    Finset.prod_pos (fun i _ => sqrt_pos.2 (cw_pos hb0 _))
  have hreal := (ENNReal.ofReal_eq_ofReal_iff (div_nonneg (ballVol_nonneg _) hP.le)
    (by positivity)).1 hF
  -- `V_{n+1} = 2 J' V_n`
  have hball := ballVol_succ (k := N + 1) (by omega)
  have hcast : ((N + 1 : ℕ) : ℝ) / 2 = (N : ℝ) / 2 + 1 / 2 := by push_cast; ring
  rw [hcast] at hball
  change ballVol (N + 1 + 1) = 2 * J' * ballVol (N + 1) at hball
  change _ = V * (2 * J / √(qβ N b)) * (2 * J' / √(qα N b)) at hreal
  have hJ'pos : 0 < J' := by
    have h1 := ballVol_pos (N + 1 + 1)
    rw [hball] at h1
    have h2 := ballVol_pos (N + 1)
    by_contra h
    have : J' = 0 := le_antisymm (not_lt.1 h) hJ'
    rw [this] at h1; simp at h1
  rw [show N + 2 = N + 1 + 1 by ring, hball] at hreal
  have hsα := sqrt_pos.2 hα
  have hsβ := sqrt_pos.2 hβ
  field_simp at hreal ⊢
  linarith [hreal]

end BTwisted
