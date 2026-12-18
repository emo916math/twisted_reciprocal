import BTwisted.G1
import BTwisted.G1Ellipsoid

/-!
# Section 3: Theorem 3.1 (monic)

Monic `g` of degree `n` have coordinates `(X, Y, c₂, …, c_{n-1})` with `cₙ = 1`. The steps are as
in the nonmonic case:

* **(Iₘ)** `g1SetMonic_ncard_eq`: fibre decomposition (proved);
* **(IIₘ)** `fiberCountMon_estimate`: `#fibre = H^{n-2} ψᵐ(X/H, Y/H) + O(H^{n-3})`, proved from
  Davenport's lemma and the **shift estimate** `volume_shift_le` (the fibre volume of the section
  `cₙ = ε` differs from that of `cₙ = 0` by `O(ε)`; proved);
* **(IIIₘ)** = (III);
* **(IVₘ)** `psiMon_sum_asymptotic` (reduced to step (IV) in degree `n - 1`; proved);
* assembly `g1AsymptoticMonic_of` (proved).
-/

open Polynomial
open scoped Pointwise

namespace BTwisted

/-- Extend `(c₂, …, c_{n-1})` by `cₙ = ε`. -/
def extW {R : Type*} (n : ℕ) (ε : R) (v : Fin (n - 2) → R) : Fin (n - 1) → R :=
  fun k => if h : (k : ℕ) < n - 2 then v ⟨k, h⟩ else ε

/-- The monic-type fibre: `cₙ = ε`, free coordinates `c₂, …, c_{n-1}`. -/
def fiberSetMon (n : ℕ) (b x y ε H : ℝ) : Set (Fin (n - 2) → ℝ) :=
  {v | extW n ε v ∈ fiberSet n b x y H}

/-- `ψᵐ_{n,b}(x, y)`: the fibre volume of the section `cₙ = 0` of the unit-height ellipsoid. -/
noncomputable def psiMon (n : ℕ) (b x y : ℝ) : ℝ :=
  (MeasureTheory.volume (fiberSetMon n b x y 0 1)).toReal

/-- The number of integer points in the monic fibre over `(X, Y)`. -/
noncomputable def fiberCountMon (n : ℕ) (b X Y : ℤ) (H : ℝ) : ℕ :=
  {z : Fin (n - 2) → ℤ | (fun i => (z i : ℝ)) ∈ fiberSetMon n b X Y 1 H}.ncard

lemma extW_affine (n : ℕ) (ε : ℝ) (v v' : Fin (n - 2) → ℝ) {a c : ℝ} (hac : a + c = 1) :
    extW n ε (a • v + c • v') = a • extW n ε v + c • extW n ε v' := by
  funext k
  simp only [extW, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs
  · rfl
  · linear_combination (-ε) * hac

lemma extW_smul (n : ℕ) (ε r : ℝ) (v : Fin (n - 2) → ℝ) :
    r • extW n ε v = extW n (r * ε) (r • v) := by
  funext k
  simp only [extW, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> rfl

lemma convex_fiberSetMon (n : ℕ) (b x y ε H : ℝ) : Convex ℝ (fiberSetMon n b x y ε H) := by
  intro v hv v' hv' a c ha hc hac
  simp only [fiberSetMon, Set.mem_setOf_eq] at hv hv' ⊢
  rw [extW_affine n ε v v' hac]
  exact convex_fiberSet n b x y H hv hv' ha hc hac

lemma continuous_extW (n : ℕ) (ε : ℝ) : Continuous (extW n ε) := by
  apply continuous_pi
  intro k
  simp only [extW]
  split_ifs
  · exact continuous_apply _
  · exact continuous_const

lemma isCompact_fiberSetMon (n : ℕ) {b : ℝ} (hb : 1 ≤ |b|) (x y ε H : ℝ) :
    IsCompact (fiberSetMon n b x y ε H) := by
  obtain ⟨K, hK, h⟩ := exists_fiber_coord_bound n hb
  apply Metric.isCompact_of_isClosed_isBounded
  · exact isClosed_le ((continuous_htR_gOf n b x y).comp (continuous_extW n ε)) continuous_const
  · rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨K * |H|, fun v hv => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by positivity)]
    intro k
    rw [Real.norm_eq_abs]
    have hk : (k : ℕ) < n - 1 := by have := k.2; omega
    have := h x y (extW n ε v) ⟨k, hk⟩
    simp only [extW, dif_pos k.2] at this
    exact this.trans (by gcongr; exact hv.trans (le_abs_self H))

lemma fiberSetMon_eq_smul (n : ℕ) (b x y : ℝ) {H : ℝ} (hH : 0 < H) :
    fiberSetMon n b x y 1 H = H • fiberSetMon n b (x / H) (y / H) (1 / H) 1 := by
  ext v
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hH.ne']
  simp only [fiberSetMon, Set.mem_setOf_eq]
  rw [fiberSet_eq_smul n b x y hH, Set.mem_smul_set_iff_inv_smul_mem₀ hH.ne', extW_smul,
    one_div, mul_one]

/-- **Shift estimate** (paper: "after dilation by `H`, the affine section tends to `d₀ = 0`"):
the volume of the section `cₙ = ε` of the unit-height ellipsoid differs from that of the section
`cₙ = 0` by `O(ε)`, uniformly in `(x, y)`. Needs `n ≥ 4` (sections of dimension `≥ 2`). -/
lemma extW_split (n : ℕ) (ε : ℝ) (v : Fin (n - 2) → ℝ) :
    extW n ε v = extW n 0 v + ε • extW n 1 0 := by
  funext k; simp only [extW, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp

/-- The linear part `v ↦ g_{0,0,(v,0)}` of the monic fibre family. -/
noncomputable def monFam (n : ℕ) (b x y : ℝ) : AffFam n b (n - 2) where
  G0 := gOf n b x y (extW n 0 0)
  L := fun v => gOf n b 0 0 (extW n 0 v)
  add := fun u v => by
    rw [← gOf_add]; try simp only [add_zero]
    congr 1
    funext k; simp only [extW, Pi.add_apply]; split_ifs <;> simp
  smul := fun c u => by
    rw [← gOf_smul]; try simp only [mul_zero]
    congr 1
    funext k; simp only [extW, Pi.smul_apply, smul_eq_mul]; split_ifs <;> simp

lemma monFam_P (n : ℕ) (b x y : ℝ) (v : Fin (n - 2) → ℝ) :
    (monFam n b x y).P v = htQ n b (gOf n b x y (extW n 0 v)) := by
  simp only [AffFam.P, monFam]
  rw [← gOf_add, add_zero, add_zero]; congr 2
  funext k; simp only [extW, Pi.add_apply]; split_ifs <;> simp

lemma monFam_A (n : ℕ) (b x y : ℝ) (u : Fin (n - 2) → ℝ) :
    (monFam n b x y).A u = htQ n b (gOf n b 0 0 (extW n 0 u)) := rfl

lemma gOf_extW_eps (n : ℕ) (b x y ε : ℝ) (v : Fin (n - 2) → ℝ) :
    gOf n b x y (extW n ε v) = gOf n b x y (extW n 0 v) + C ε * gOf n b 0 0 (extW n 1 0) := by
  rw [extW_split, ← gOf_smul, mul_zero, ← gOf_add, add_zero, add_zero]

theorem volume_shift_le (n : ℕ) (hn : 4 ≤ n) {b : ℤ} (hb : b ≠ 0) :
    ∃ C : ℝ, ∀ (x y ε : ℝ), 0 ≤ ε → ε ≤ 1 →
      |(MeasureTheory.volume (fiberSetMon n b x y ε 1)).toReal - psiMon n b x y| ≤ C * ε := by
  have hb1 : (1 : ℝ) ≤ |(b : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hb
  set B : ℝ := (b : ℝ)
  set E1 := gOf n B 0 0 (extW n 1 0)
  set e := Real.sqrt (htQ n B E1)
  have he : 0 ≤ e := Real.sqrt_nonneg _
  have he2 : e ^ 2 = htQ n B E1 := Real.sq_sqrt (htQ_nonneg _ _ _)
  set M := 4 * e + 4 * e ^ 2
  have hM : 0 ≤ M := by positivity
  set E := {u : Fin (n - 2) → ℝ | htQ n B (gOf n B 0 0 (extW n 0 u)) ≤ 1}
  set VE := (MeasureTheory.volume E).toReal
  set γ : ℝ := ((n - 2 : ℕ) : ℝ) / 2
  have hγ : 1 ≤ γ := by
    simp only [γ]; rw [le_div_iff₀ (by norm_num)]
    have : (4 : ℝ) ≤ n := by exact_mod_cast hn
    push_cast [show 2 ≤ n by omega]; linarith
  refine ⟨VE * γ * (1 + M) ^ (γ - 1) * (2 * M), fun x y ε hε0 hε1 => ?_⟩
  set F := monFam n B x y
  have hFE : {u | F.A u ≤ 1} = E := Set.ext fun u => by
    show F.A u ≤ 1 ↔ htQ n B (gOf n B 0 0 (extW n 0 u)) ≤ 1; rw [monFam_A]
  -- compactness of sublevel sets
  have hcptS : ∀ s, IsCompact {v | F.P v ≤ s} := by
    intro s
    rcases lt_or_ge s 0 with hs | hs
    · have : {v | F.P v ≤ s} = ∅ := Set.eq_empty_of_forall_notMem fun v hv =>
        absurd (lt_of_lt_of_le hs (htQ_nonneg _ _ _)) (not_lt.2 (show F.P v ≤ s from hv))
      rw [this]; exact isCompact_empty
    · have : {v | F.P v ≤ s} = fiberSetMon n B x y 0 (Real.sqrt s) := Set.ext fun v => by
        show F.P v ≤ s ↔ htR n B (gOf n B x y (extW n 0 v)) ≤ Real.sqrt s
        rw [monFam_P, htR_le_iff (Real.sqrt_nonneg _), Real.sq_sqrt hs]
      rw [this]; exact isCompact_fiberSetMon n hb1 x y 0 _
  have hcptE : IsCompact E := by
    have : E = fiberSetMon n B 0 0 0 1 := Set.ext fun v => by
      show htQ n B (gOf n B 0 0 (extW n 0 v)) ≤ 1 ↔ htR n B (gOf n B 0 0 (extW n 0 v)) ≤ 1
      rw [htR_le_iff zero_le_one, one_pow]
    rw [this]; exact isCompact_fiberSetMon n hb1 0 0 0 1
  have hk : 1 ≤ n - 2 := by omega
  obtain ⟨r, hr0, -, -, hvol⟩ := F.volume_sublevel hk (hcptS _) (by rw [hFE]; exact hcptE)
  have hvolE : (MeasureTheory.volume {u | F.A u ≤ 1}).toReal = VE := by rw [hFE]
  -- the shifted fibre
  set Fε := fiberSetMon n B x y ε 1
  have hQ : ∀ v, htQ n B (gOf n B x y (extW n ε v)) =
      F.P v + 2 * ε * htBil n B (gOf n B x y (extW n 0 v)) E1 + ε ^ 2 * e ^ 2 := by
    intro v
    rw [gOf_extW_eps, htQ_add, htBil_C_mul_right, htQ_C_mul, monFam_P, he2]; ring
  have hβ : ∀ v, |htBil n B (gOf n B x y (extW n 0 v)) E1| ≤ Real.sqrt (F.P v) * e := by
    intro v; rw [monFam_P]; exact abs_htBil_le _ _ _ _
  have hmemFε : ∀ v, v ∈ Fε ↔ htQ n B (gOf n B x y (extW n ε v)) ≤ 1 := by
    intro v
    show htR n B (gOf n B x y (extW n ε v)) ≤ 1 ↔ _
    rw [htR_le_iff zero_le_one, one_pow]
  have hsub1 : Fε ⊆ {v | F.P v ≤ 1 + M * ε} := by
    intro v hv
    rw [hmemFε, hQ] at hv
    show F.P v ≤ _
    set p := Real.sqrt (F.P v)
    have hp : 0 ≤ p := Real.sqrt_nonneg _
    have hp2 : p ^ 2 = F.P v := Real.sq_sqrt (htQ_nonneg _ _ _)
    have h1 := hβ v
    have h2 : -(p * e) ≤ htBil n B (gOf n B x y (extW n 0 v)) E1 := by
      have := neg_abs_le (htBil n B (gOf n B x y (extW n 0 v)) E1); linarith
    have h3 : p ^ 2 - 2 * ε * (p * e) ≤ 1 := by nlinarith [sq_nonneg (ε * e)]
    have h4 : p ≤ 1 + 2 * ε * e := by nlinarith [mul_nonneg hε0 he]
    rw [← hp2]
    have : p ^ 2 ≤ (1 + 2 * ε * e) ^ 2 := pow_le_pow_left₀ hp h4 2
    have : ε ^ 2 ≤ ε := by nlinarith
    nlinarith [mul_nonneg hε0 he, sq_nonneg e]
  have hsub2 : {v | F.P v ≤ 1 - M * ε} ⊆ Fε := by
    intro v hv
    simp only [Set.mem_setOf_eq] at hv
    rw [hmemFε, hQ]
    set p := Real.sqrt (F.P v)
    have hp : 0 ≤ p := Real.sqrt_nonneg _
    have hp2 : p ^ 2 = F.P v := Real.sq_sqrt (htQ_nonneg _ _ _)
    have hp1 : p ≤ 1 := by
      rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
      exact Real.sqrt_le_sqrt (by nlinarith)
    have h1 := (le_abs_self _).trans (hβ v)
    have : ε ^ 2 ≤ ε := by nlinarith
    have h5 : 2 * ε * htBil n B (gOf n B x y (extW n 0 v)) E1 ≤ 2 * ε * e := by
      have : htBil n B (gOf n B x y (extW n 0 v)) E1 ≤ e := h1.trans (by nlinarith)
      nlinarith
    nlinarith [sq_nonneg e]
  -- finiteness and monotonicity of volumes
  have hfin : ∀ s, MeasureTheory.volume {v | F.P v ≤ s} ≠ ⊤ :=
    fun s => (hcptS s).measure_lt_top.ne
  have hlo : (MeasureTheory.volume {v | F.P v ≤ 1 - M * ε}).toReal ≤
      (MeasureTheory.volume Fε).toReal :=
    ENNReal.toReal_mono (isCompact_fiberSetMon n hb1 x y ε 1).measure_lt_top.ne
      (MeasureTheory.measure_mono hsub2)
  have hhi : (MeasureTheory.volume Fε).toReal ≤
      (MeasureTheory.volume {v | F.P v ≤ 1 + M * ε}).toReal :=
    ENNReal.toReal_mono (hfin _) (MeasureTheory.measure_mono hsub1)
  have hpsi : psiMon n B x y = (MeasureTheory.volume {v | F.P v ≤ 1}).toReal := by
    have : fiberSetMon n B x y 0 1 = {v | F.P v ≤ 1} := Set.ext fun v => by
      show htR n B (gOf n B x y (extW n 0 v)) ≤ 1 ↔ F.P v ≤ 1
      rw [htR_le_iff zero_le_one, one_pow, monFam_P]
    unfold psiMon; rw [this]
  have hlo1 : (MeasureTheory.volume {v | F.P v ≤ 1 - M * ε}).toReal ≤
      (MeasureTheory.volume {v | F.P v ≤ 1}).toReal :=
    ENNReal.toReal_mono (hfin _) (MeasureTheory.measure_mono fun v (hv : F.P v ≤ _) =>
      show F.P v ≤ 1 by nlinarith)
  have hhi1 : (MeasureTheory.volume {v | F.P v ≤ 1}).toReal ≤
      (MeasureTheory.volume {v | F.P v ≤ 1 + M * ε}).toReal :=
    ENNReal.toReal_mono (hfin _) (MeasureTheory.measure_mono fun v (hv : F.P v ≤ _) =>
      show F.P v ≤ 1 + M * ε by nlinarith)
  have hgap : (MeasureTheory.volume {v | F.P v ≤ 1 + M * ε}).toReal -
      (MeasureTheory.volume {v | F.P v ≤ 1 - M * ε}).toReal ≤
      VE * γ * (1 + M) ^ (γ - 1) * (2 * M) * ε := by
    rw [hvol, hvol, hvolE]
    have hγ' : ((n - 2 : ℕ) : ℝ) / 2 = γ := rfl
    rw [hγ']
    have := rpow_max_sub_le (γ := γ) (a := 1 - M * ε - r) (s := 1 + M * ε - r) (B := 1 + M) hγ
      (by nlinarith) (by nlinarith) (by linarith)
    have hVE : 0 ≤ VE := ENNReal.toReal_nonneg
    calc _ = VE * ((max (1 + M * ε - r) 0) ^ γ - (max (1 - M * ε - r) 0) ^ γ) := by ring
      _ ≤ VE * (γ * (1 + M) ^ (γ - 1) * ((1 + M * ε - r) - (1 - M * ε - r))) :=
          mul_le_mul_of_nonneg_left this hVE
      _ = _ := by ring
  rw [hpsi, abs_le]
  constructor <;> linarith

/-- **(IIₘ)**: `#fibre = H^{n-2} ψᵐ(X/H, Y/H) + O(H^{n-3})`. -/
theorem fiberCountMon_estimate (n : ℕ) (hn : 4 ≤ n) {b : ℤ} (hb : b ≠ 0) :
    ∃ C : ℝ, ∀ (X Y : ℤ) (H : ℝ), 1 ≤ H →
      |(fiberCountMon n b X Y H : ℝ) - H ^ (n - 2) * psiMon n b (X / H) (Y / H)|
        ≤ C * H ^ (n - 3) := by
  have hb1 : (1 : ℝ) ≤ |(b : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hb
  obtain ⟨K, hK, hKb⟩ := exists_fiber_coord_bound n hb1
  obtain ⟨CD, hCD⟩ := davenport_convex (n - 2)
  obtain ⟨CS, hCS⟩ := volume_shift_le n hn hb
  refine ⟨|CD| * (3 * K) ^ (n - 3) + |CS|, fun X Y H hH => ?_⟩
  have hH0 : 0 < H := by linarith
  have hbound : ∀ v ∈ fiberSetMon n b X Y 1 H, ∀ k, |v k| ≤ K * H := fun v hv k => by
    have hk : (k : ℕ) < n - 1 := by have := k.2; omega
    have := hKb X Y (extW n 1 v) ⟨k, hk⟩
    simp only [extW, dif_pos k.2] at this
    exact this.trans (by gcongr; exact hv)
  have hD := hCD (fiberSetMon n b X Y 1 H) (2 * (K * H)) (by positivity)
    (convex_fiberSetMon _ _ _ _ _ _) (isCompact_fiberSetMon n hb1 _ _ _ _) (fun v hv v' hv' k => by
      have := hbound v hv k; have := hbound v' hv' k
      rw [abs_le] at *; constructor <;> linarith)
  rw [show n - 2 - 1 = n - 3 by omega] at hD
  have hvol : (MeasureTheory.volume (fiberSetMon n b X Y 1 H)).toReal =
      H ^ (n - 2) * (MeasureTheory.volume (fiberSetMon n b (X / H) (Y / H) (1 / H) 1)).toReal := by
    rw [fiberSetMon_eq_smul n b X Y hH0, MeasureTheory.Measure.addHaar_smul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), Module.finrank_fin_fun, abs_of_pos (pow_pos hH0 _)]
  have hS := hCS (X / H) (Y / H) (1 / H) (by positivity) (by rw [div_le_one hH0]; exact hH)
  have hpow : H ^ (n - 2) * (1 / H) = H ^ (n - 3) := by
    rw [show n - 2 = (n - 3) + 1 by omega, pow_succ]; field_simp
  have e1 : |(fiberCountMon n b X Y H : ℝ) - (MeasureTheory.volume (fiberSetMon n b X Y 1 H)).toReal|
      ≤ |CD| * (3 * K) ^ (n - 3) * H ^ (n - 3) :=
    calc _ ≤ CD * (1 + 2 * (K * H)) ^ (n - 3) := hD
      _ ≤ |CD| * (3 * K * H) ^ (n - 3) := by
          gcongr
          · exact le_abs_self _
          · nlinarith
      _ = _ := by rw [mul_pow]; ring
  have e2 : |H ^ (n - 2) * (MeasureTheory.volume (fiberSetMon n b (X / H) (Y / H) (1 / H) 1)).toReal
      - H ^ (n - 2) * psiMon n b (X / H) (Y / H)| ≤ |CS| * H ^ (n - 3) := by
    rw [← mul_sub, abs_mul, abs_of_pos (by positivity)]
    calc _ ≤ H ^ (n - 2) * (CS * (1 / H)) := by gcongr
      _ ≤ H ^ (n - 2) * (|CS| * (1 / H)) := by gcongr; exact le_abs_self _
      _ = |CS| * (H ^ (n - 2) * (1 / H)) := by ring
      _ = _ := by rw [hpow]
  rw [hvol] at e1
  calc _ ≤ _ := abs_sub_le _ _ _
    _ ≤ |CD| * (3 * K) ^ (n - 3) * H ^ (n - 3) + |CS| * H ^ (n - 3) := add_le_add e1 e2
    _ = _ := by ring

/-! ### (Iₘ): fibre decomposition -/

lemma mem_fiberSetMon_iff (n : ℕ) (b X Y : ℤ) (z : Fin (n - 2) → ℤ) (H : ℝ) :
    (fun i => (z i : ℝ)) ∈ fiberSetMon n b X Y 1 H ↔
      htB n b (tau n b (gOf n b X Y (extW n 1 z))) ≤ H := by
  rw [htB_tau_gOf]
  show htR _ _ _ ≤ H ↔ htR _ _ _ ≤ H
  congr! 3
  funext k
  simp only [extW]
  split_ifs <;> simp

lemma coeff_gOf_extW_top (n : ℕ) (hn : 2 ≤ n) (b X Y : ℤ) (z : Fin (n - 2) → ℤ) :
    (gOf n b X Y (extW n 1 z)).coeff n = 1 := by
  have := coeff_gOf n b X Y (extW n 1 z) ⟨n - 2, by omega⟩
  simp only [show n - 2 + 2 = n by omega, extW, lt_irrefl, dif_neg, not_false_eq_true] at this
  exact this

/-- **(Iₘ)**. -/
theorem g1SetMonic_ncard_eq (n : ℕ) (hn : 2 ≤ n) {b : ℤ} (hb : b ≠ 0) :
    ∃ K₁ : ℝ, 0 < K₁ ∧ ∀ (H : ℝ) (R : ℕ), K₁ * H ≤ R →
      (G1SetMonic n b H).ncard = ∑ p ∈ conicBox b R, fiberCountMon n b p.1 p.2 H := by
  classical
  obtain ⟨K, hK, hKb⟩ := exists_coord_bound n hb
  refine ⟨K, by linarith, fun H R hR => ?_⟩
  have hbox : ∀ a : ℤ, |(a : ℝ)| ≤ K * H → a ∈ Finset.Icc (-(R : ℤ)) R := by
    intro a ha
    have h1 : |(a : ℝ)| ≤ R := ha.trans hR
    rw [← Int.cast_abs] at h1
    have h2 : |a| ≤ (R : ℤ) := by exact_mod_cast h1
    rw [Finset.mem_Icc]; constructor <;> linarith [abs_le.1 h2]
  set Bz := Fintype.piFinset fun _ : Fin (n - 2) => Finset.Icc (-(R : ℤ)) R
  set T := (conicBox b R ×ˢ Bz).filter
    (fun q => (fun i => (q.2 i : ℝ)) ∈ fiberSetMon n b q.1.1 q.1.2 1 H)
  set Ψ : (ℤ × ℤ) × (Fin (n - 2) → ℤ) → ℤ[X] := fun q => gOf n b q.1.1 q.1.2 (extW n 1 q.2)
  have hΨ : Function.Injective Ψ := by
    rintro ⟨⟨x, y⟩, z⟩ ⟨⟨x', y'⟩, z'⟩ h
    obtain ⟨rfl, rfl, hz⟩ := gOf_injective n b h
    have : z = z' := by
      funext k
      have := congrFun hz ⟨k, by have := k.2; omega⟩
      simpa [extW, k.2] using this
    rw [this]
  have hfib : ∀ (p : ℤ × ℤ) (z : Fin (n - 2) → ℤ),
      (fun i => (z i : ℝ)) ∈ fiberSetMon n b p.1 p.2 1 H → z ∈ Bz := by
    intro p z hz
    rw [Fintype.mem_piFinset]
    intro k
    apply hbox
    have hz' := (mem_fiberSetMon_iff n b _ _ z H).1 hz
    have := (hKb H _ (natDegree_gOf_le n (by omega) b _ _ _) hz').2.2 ((k : ℕ) + 2)
    have hk : (k : ℕ) < n - 1 := by have := k.2; omega
    rw [coeff_gOf n b _ _ _ ⟨k, hk⟩] at this
    simpa [extW, k.2] using this
  have hG : G1SetMonic n b H = Ψ '' (T : Set _) := by
    ext g
    constructor
    · rintro ⟨hm, hg, hH, hnu, hsq⟩
      set z : Fin (n - 2) → ℤ := fun k => g.coeff ((k : ℕ) + 2)
      have hext : extW n 1 z = fun k : Fin (n - 1) => g.coeff ((k : ℕ) + 2) := by
        funext k
        simp only [extW, z]
        split_ifs with h
        · rfl
        · have hk : (k : ℕ) = n - 2 := by have := k.2; omega
          rw [hk, show n - 2 + 2 = n by omega, ← hg]; exact hm.symm
      have hgeq : gOf n b (evenC n b g) (oddC n b g) (extW n 1 z) = g := by
        rw [hext]; exact gOf_eta (by omega) b hg.le
      have hmem : (fun i => (z i : ℝ)) ∈
          fiberSetMon n b ((evenC n b g : ℤ) : ℝ) ((oddC n b g : ℤ) : ℝ) 1 H := by
        rw [mem_fiberSetMon_iff, hgeq]; exact hH
      refine ⟨((evenC n b g, oddC n b g), z), ?_, (hgeq : Ψ ((evenC n b g, oddC n b g), z) = g)⟩
      obtain ⟨h1, h2, -⟩ := hKb H g hg.le hH
      have hc : (evenC n b g, oddC n b g) ∈ conicBox b R := by
        unfold conicBox boxZ2
        rw [Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨hbox _ h1, hbox _ h2⟩, hnu, hsq⟩
      exact Finset.mem_coe.2 (Finset.mem_filter.2
        ⟨Finset.mem_product.2 ⟨hc, hfib (evenC n b g, oddC n b g) z hmem⟩, hmem⟩)
    · rintro ⟨⟨⟨x, y⟩, z⟩, hq, rfl⟩
      obtain ⟨hq1, hf⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hq)
      have hc := (Finset.mem_filter.1 (Finset.mem_product.1 hq1).1).2
      have htop := coeff_gOf_extW_top n hn b x y z
      have hdeg := natDegree_gOf_le n (by omega) b x y (extW n 1 z)
      have hdeg' : (gOf n b x y (extW n 1 z)).natDegree = n :=
        le_antisymm hdeg (le_natDegree_of_ne_zero (by rw [htop]; exact one_ne_zero))
      refine ⟨?_, hdeg', (mem_fiberSetMon_iff n b x y z H).1 hf, ?_⟩
      · rw [Monic, leadingCoeff, hdeg', htop]
      · have e : nu n b (gOf n b x y (extW n 1 z)) = x ^ 2 - 4 * b * y ^ 2 := by simp [nu]
        rw [e]; exact hc
  have hfc : ∀ p : ℤ × ℤ, fiberCountMon n b p.1 p.2 H =
      (Bz.filter fun z => (fun i => (z i : ℝ)) ∈ fiberSetMon n b p.1 p.2 1 H).card := by
    intro p
    rw [fiberCountMon, ← Set.ncard_coe_finset]
    congr 1
    ext z
    simp only [Finset.coe_filter, Set.mem_setOf_eq]
    exact ⟨fun hz => ⟨hfib p z hz, hz⟩, fun hz => hz.2⟩
  rw [hG, Set.ncard_image_of_injective _ hΨ, Set.ncard_coe_finset]
  simp only [T, Finset.card_filter, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro p _
  rw [hfc, Finset.card_filter]

/-! ### (IVₘ) and the assembly -/

/-- The leading constant `κ_{n-1,sgn b} ρ(|b|) |b|^{-3n(n-1)/4}` of (1.4). -/
noncomputable def mainConstMon (n : ℕ) (b : ℤ) : ℝ :=
  kappa (n - 1) b.sign * rho b.natAbs * (|(b : ℝ)|) ^ (-(3 * (n : ℝ) * (n - 1) / 4))

/-! #### Reduction of the monic fibre to the nonmonic fibre in degree `n - 1` -/

lemma upperPoly_extW_zero (M : ℕ) (v : Fin M → ℝ) :
    upperPoly (M + 2) (extW (M + 2) 0 v) = upperPoly (M + 1) v := by
  unfold upperPoly
  change ∑ k : Fin (M + 1), C (extW (M + 2) 0 v k) * X ^ ((k : ℕ) + 2) =
    ∑ k : Fin M, C (v k) * X ^ ((k : ℕ) + 2)
  rw [Fin.sum_univ_castSucc]
  simp only [extW, Fin.coe_castSucc, Fin.val_last]
  rw [dif_neg (by omega), C_0, zero_mul, add_zero]
  apply Finset.sum_congr rfl
  intro k _
  rw [dif_pos (by have := k.2; omega)]
  rfl

lemma natDegree_upperPoly_le (M : ℕ) (v : Fin M → ℝ) : (upperPoly (M + 1) v).natDegree ≤ M + 1 := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro m hm
  have hm' : M + 1 < m := by exact_mod_cast hm
  rw [coeff_upperPoly, dif_neg (by omega)]

lemma evenC_succ_of_le (M : ℕ) (b : ℝ) {u : ℝ[X]} (hu : u.natDegree ≤ M + 1) :
    evenC (M + 2) b u = evenC (M + 1) b u := by
  unfold evenC
  rw [show M + 2 + 1 = (M + 1 + 1) + 1 by ring, Finset.sum_range_succ,
    coeff_eq_zero_of_natDegree_lt (by omega), zero_mul, add_zero]

lemma oddC_succ_of_le (M : ℕ) (b : ℝ) {u : ℝ[X]} (hu : u.natDegree ≤ M + 1) :
    oddC (M + 2) b u = oddC (M + 1) b u := by
  unfold oddC
  rw [show M + 2 + 1 = (M + 1 + 1) + 1 by ring, Finset.sum_range_succ,
    coeff_eq_zero_of_natDegree_lt (by omega), zero_mul, add_zero]

lemma gOf_extW_zero (M : ℕ) (b x y : ℝ) (v : Fin M → ℝ) :
    gOf (M + 2) b x y (extW (M + 2) 0 v) = gOf (M + 1) b x y v := by
  unfold gOf
  rw [upperPoly_extW_zero, evenC_succ_of_le M b (natDegree_upperPoly_le M v),
    oddC_succ_of_le M b (natDegree_upperPoly_le M v)]

lemma tau_succ_of_le (M : ℕ) (b : ℝ) {g : ℝ[X]} (hg : g.natDegree ≤ M + 1) :
    tau (M + 2) b g = X * tau (M + 1) b g := by
  unfold tau
  rw [Finset.sum_range_succ, coeff_eq_zero_of_natDegree_lt (by omega), C_0, zero_mul, zero_mul,
    add_zero, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  rw [show M + 2 - i = (M + 1 - i) + 1 by omega, pow_succ]
  ring

lemma htQ_succ_of_le (M : ℕ) (b : ℝ) {g : ℝ[X]} (hg : g.natDegree ≤ M + 1) :
    htQ (M + 2) b g = |b| * htQ (M + 1) b g := by
  unfold htQ
  rw [tau_succ_of_le M b hg]
  set f := tau (M + 1) b g
  have htop : f.coeff (2 * (M + 1) + 1) = 0 := by
    have := (tau_natDegree_le_and_coeff b (le_refl (M + 1)) hg).1
    exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt this (by omega))
  have h1 : ∑ i ∈ Finset.range (2 * (M + 2) + 1), |b| ^ i * (X * f).coeff i ^ 2 =
      ∑ i ∈ Finset.range (2 * (M + 1) + 2), |b| ^ (i + 1) * f.coeff i ^ 2 := by
    rw [show 2 * (M + 2) + 1 = (2 * (M + 1) + 2) + 1 by ring, Finset.sum_range_succ']
    simp only [coeff_X_mul, coeff_X_mul_zero]
    simp
  have h2 : ∑ i ∈ Finset.range (2 * (M + 1) + 2), |b| ^ (i + 1) * f.coeff i ^ 2 =
      ∑ i ∈ Finset.range (2 * (M + 1) + 1), |b| ^ (i + 1) * f.coeff i ^ 2 := by
    rw [show 2 * (M + 1) + 2 = (2 * (M + 1) + 1) + 1 by ring, Finset.sum_range_succ, htop]
    simp
  rw [h1, h2, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The monic fibre is a nonmonic fibre in degree `n - 1`, at height `|b|^{-1/2}`. -/
lemma fiberSetMon_eq (M : ℕ) {b : ℝ} (hb : b ≠ 0) (x y : ℝ) :
    fiberSetMon (M + 2) b x y 0 1 = fiberSet (M + 1) b x y (1 / √|b|) := by
  have hB : 0 < |b| := abs_pos.2 hb
  ext v
  change htR (M + 2) b (gOf (M + 2) b x y (extW (M + 2) 0 v)) ≤ 1 ↔
    htR (M + 1) b (gOf (M + 1) b x y v) ≤ 1 / √|b|
  rw [gOf_extW_zero, htR_le_iff zero_le_one, htR_le_iff (by positivity),
    htQ_succ_of_le M b (natDegree_gOf_le (M + 1) (by omega) b x y v), one_pow, div_pow,
    one_pow, Real.sq_sqrt hB.le, le_div_iff₀ hB, mul_comm]

/-- **Closed form of the monic fibre volume.** -/
lemma psiMon_eq (M : ℕ) (hM : 1 ≤ M) {b : ℝ} (hb : 1 ≤ |b|) (x y : ℝ) :
    psiMon (M + 2) b x y = (1 / √|b|) ^ M * psiVE (M + 1) b *
      (max (1 - |b| * qform (M + 1) b x y) 0) ^ ((M : ℝ) / 2) := by
  have hb0 : b ≠ 0 := by rintro rfl; simp at hb; linarith
  have hB : 0 < |b| := abs_pos.2 hb0
  have hH : 0 < 1 / √|b| := by positivity
  unfold psiMon
  rw [fiberSetMon_eq M hb0, volume_fiberSet (M + 1) b x y hH, psi_closed_form (by omega) hb]
  simp only [Nat.add_sub_cancel]
  have hq : qform (M + 1) b (x / (1 / √|b|)) (y / (1 / √|b|)) = |b| * qform (M + 1) b x y := by
    unfold qform
    have hs : √|b| ^ 2 = |b| := Real.sq_sqrt hB.le
    field_simp
    rw [hs]; ring
  rw [hq]
  ring

/-- Scaling the quartic form scales `c∞`. -/
noncomputable def QParams.scale (P : QParams) {c : ℝ} (hc : 0 < c) : QParams where
  α := c * P.α
  β := c * P.β
  b := P.b
  hα := mul_pos hc P.hα
  hβ := mul_pos hc P.hβ
  hb := P.hb

lemma QParams.cInf_scale (P : QParams) {c : ℝ} (hc : 0 < c) :
    (P.scale hc).cInf = P.cInf / √c := by
  unfold QParams.cInf
  have : ∀ u : ℝ, 1 / √((P.scale hc).Q 1 u) = (1 / √c) * (1 / √(P.Q 1 u)) := by
    intro u
    have e : (P.scale hc).Q 1 u = c * P.Q 1 u := by
      simp only [QParams.Q, QParams.scale]; ring
    rw [e, Real.sqrt_mul hc.le, one_div_mul_one_div]
  simp_rw [this]
  rw [MeasureTheory.integral_const_mul]
  ring

lemma mainConstMon_eq (M : ℕ) {b : ℤ} (hb : b ≠ 0) :
    mainConstMon (M + 2) b = (1 / √|(b : ℝ)|) ^ (M + 1) * mainConst (M + 1) b := by
  have hB : 0 < |(b : ℝ)| := abs_pos.2 (by exact_mod_cast hb)
  unfold mainConstMon mainConst
  rw [show M + 2 - 1 = M + 1 by omega]
  have h1 : (1 / √|(b : ℝ)|) ^ (M + 1) = |(b : ℝ)| ^ (-(((M + 1 : ℕ) : ℝ) / 2)) := by
    rw [Real.sqrt_eq_rpow, one_div, ← Real.rpow_neg hB.le, ← Real.rpow_natCast,
      ← Real.rpow_mul hB.le]
    congr 1; ring
  rw [h1]
  have h2 : |(b : ℝ)| ^ (-(3 * ((M + 2 : ℕ) : ℝ) * (((M + 2 : ℕ) : ℝ) - 1) / 4)) =
      |(b : ℝ)| ^ (-(((M + 1 : ℕ) : ℝ) / 2)) *
        |(b : ℝ)| ^ (-(((M + 1 : ℕ) : ℝ) * (3 * ((M + 1 : ℕ) : ℝ) + 1) / 4)) := by
    rw [← Real.rpow_add hB]
    congr 1; push_cast; ring
  rw [h2]
  ring

/-- **(IVₘ)**: the weighted conic sum for the monic fibre volumes. -/
theorem psiMon_sum_asymptotic (n : ℕ) (hn : 4 ≤ n) {b : ℤ} (hb : b ≠ 0) :
    ∃ K₀ C : ℝ, ∀ (H : ℝ) (R : ℕ), 2 ≤ H → K₀ * H ≤ R →
      |∑ p ∈ conicBox b R, psiMon n b (p.1 / H) (p.2 / H) - mainConstMon n b * H * Real.log H|
        ≤ C * H := by
  obtain ⟨M, rfl⟩ : ∃ M, n = M + 2 := ⟨n - 2, by omega⟩
  have hM : 1 ≤ M := by omega
  set B := |(b : ℝ)| with hB_def
  have hB1 : 1 ≤ B := one_le_abs_int hb
  have hB0 : 0 < B := by linarith
  set P := (qP M hb).scale hB0
  have hγ : 0 < (M : ℝ) / 2 := by
    have : (1 : ℝ) ≤ M := by exact_mod_cast hM
    linarith
  obtain ⟨K₀, C, h⟩ := P.weighted_sum_asymptotic (b := b) rfl hb hγ
  set W := (1 / √B) ^ M * psiVE (M + 1) b
  have hW : 0 ≤ W := mul_nonneg (by positivity) (psiVE_nonneg _ _)
  refine ⟨K₀, W * C, fun H R hH hR => ?_⟩
  have hpt : ∀ p : ℤ × ℤ, psiMon (M + 2) b (p.1 / H) (p.2 / H) = W * P.wt ((M : ℝ) / 2) H p := by
    intro p
    rw [psiMon_eq M hM hB1, qform_eq]
    simp only [W, QParams.wt, QParams.qq, P, QParams.scale, qP]
    congr 3
    ring
  have hconst : mainConstMon (M + 2) b = W * Jγ ((M : ℝ) / 2) * P.cInf * Ab b / 2 := by
    rw [mainConstMon_eq M hb, mainConst_eq hM hb, QParams.cInf_scale]
    simp only [W, ← hB_def]
    have hs : 0 < √B := Real.sqrt_pos.2 hB0
    have hs' : √B * (√B)⁻¹ = 1 := mul_inv_cancel₀ hs.ne'
    rw [pow_succ]
    field_simp
  rw [Finset.sum_congr rfl (fun p _ => hpt p), ← Finset.mul_sum, hconst]
  have e : W * ∑ p ∈ conicBox b R, P.wt ((M : ℝ) / 2) H p -
      W * Jγ ((M : ℝ) / 2) * P.cInf * Ab b / 2 * H * Real.log H =
      W * (∑ p ∈ conicBox b R, P.wt ((M : ℝ) / 2) H p -
        Jγ ((M : ℝ) / 2) * P.cInf * Ab b / 2 * H * Real.log H) := by ring
  rw [e, abs_mul, abs_of_nonneg hW]
  have := mul_le_mul_of_nonneg_left (h H R hH hR) hW
  rw [← mul_assoc] at this
  exact this

/-- **Theorem 3.1, (3.2)**, from steps (Iₘ)–(IVₘ). -/
theorem g1AsymptoticMonic_of (n : ℕ) (hn : 4 ≤ n) {b : ℤ} (hb : b ≠ 0) :
    G1AsymptoticMonic n b := by
  obtain ⟨K₁, hK₁, hI⟩ := g1SetMonic_ncard_eq n (by omega) hb
  obtain ⟨C₂, hII⟩ := fiberCountMon_estimate n hn hb
  obtain ⟨K₀, C₄, hIV⟩ := psiMon_sum_asymptotic n hn hb
  set K := max K₁ K₀ + 1
  obtain ⟨C₃, hIII⟩ := conicBox_card_le hb (K + 1)
  refine ⟨|C₃| * |C₂| + C₄, fun H hH => ?_⟩
  have hH1 : (1 : ℝ) ≤ H := by linarith
  have hH0 : (0 : ℝ) < H := by linarith
  set R := ⌈K * H⌉₊
  have hRge : K * H ≤ R := Nat.le_ceil _
  have hKpos : 0 < K := by have := le_max_left K₁ K₀; linarith
  have hRle : (R : ℝ) ≤ (K + 1) * H := by
    have := Nat.ceil_lt_add_one (show 0 ≤ K * H by positivity); nlinarith
  have hR1 : K₁ * H ≤ R := le_trans (by gcongr; exact (le_max_left _ _).trans (by linarith)) hRge
  have hR0 : K₀ * H ≤ R := le_trans (by gcongr; exact (le_max_right _ _).trans (by linarith)) hRge
  have hlog : 0 ≤ Real.log H := Real.log_nonneg hH1
  have hlogH : Real.log H ≤ H := (Real.log_le_sub_one_of_pos hH0).trans (by linarith)
  set S := ∑ p ∈ conicBox b R, psiMon n b (p.1 / H) (p.2 / H)
  have hE : |((G1SetMonic n b H).ncard : ℝ) - H ^ (n - 2) * S| ≤ |C₃| * |C₂| * H ^ (n - 1) := by
    rw [hI H R hR1, Nat.cast_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    have hcard := hIII H R hH hRle
    calc _ ≤ ∑ p ∈ conicBox b R, |(fiberCountMon n b p.1 p.2 H : ℝ) -
            H ^ (n - 2) * psiMon n b (p.1 / H) (p.2 / H)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _p ∈ conicBox b R, C₂ * H ^ (n - 3) := by
          apply Finset.sum_le_sum; intro p _
          exact hII p.1 p.2 H hH1
      _ = (conicBox b R).card * (C₂ * H ^ (n - 3)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (|C₃| * H * Real.log H) * (|C₂| * H ^ (n - 3)) := by
          have h0 : 0 ≤ C₂ * H ^ (n - 3) := (abs_nonneg _).trans (hII 0 0 H hH1)
          exact mul_le_mul (hcard.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_abs_self _) hH0.le) hlog))
            (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)) h0 (by positivity)
      _ ≤ (|C₃| * H * H) * (|C₂| * H ^ (n - 3)) := by gcongr
      _ = |C₃| * |C₂| * H ^ (n - 1) := by
          rw [show n - 1 = (n - 3) + 1 + 1 by omega, pow_succ, pow_succ]
          ring
  have hM : |H ^ (n - 2) * S - mainConstMon n b * H ^ (n - 1) * Real.log H| ≤ C₄ * H ^ (n - 1) := by
    have h4 := hIV H R hH hR0
    have hp : H ^ (n - 1) = H ^ (n - 2) * H := by
      rw [show n - 1 = (n - 2) + 1 by omega, pow_succ]
    have e : H ^ (n - 2) * S - mainConstMon n b * H ^ (n - 1) * Real.log H =
        H ^ (n - 2) * (S - mainConstMon n b * H * Real.log H) := by rw [hp]; ring
    rw [e, abs_mul, abs_of_pos (by positivity), hp]
    calc _ ≤ H ^ (n - 2) * (C₄ * H) := by gcongr
      _ = C₄ * (H ^ (n - 2) * H) := by ring
  have := abs_sub_le ((G1SetMonic n b H).ncard : ℝ) (H ^ (n - 2) * S)
    (mainConstMon n b * H ^ (n - 1) * Real.log H)
  simp only [mainConstMon] at this hM ⊢
  calc _ ≤ _ := this
    _ ≤ |C₃| * |C₂| * H ^ (n - 1) + C₄ * H ^ (n - 1) := add_le_add hE hM
    _ = (|C₃| * |C₂| + C₄) * H ^ (n - 1) := by ring

end BTwisted
