import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.NumberField.Norm
import BTwisted.G2Ideal

/-!
# Lemma 4.7: counting field generators in a fractional ideal

For an integral ideal `J` containing a positive integer `m`, put `Λ = m⁻¹ J ⊆ K`. We bound the
number of `x ∈ Λ \ ℚ` with `|x|_w ≤ B_w` at every infinite place, using the height lower bound
`M ≤ H_K(γ)` for every `γ ∈ K \ ℚ`. Instead of successive minima we cover the box by small
cells: within a cell all points are collinear (two independent differences would give an
element of small height), and along a line the points are separated (norm lower bound).
-/

open NumberField Height

namespace BTwisted

variable {K : Type*} [Field K] [NumberField K]

/-- `Λ = m⁻¹ J`. -/
def lat (m : ℕ) (J : Ideal (𝓞 K)) : Set K := {x | ∃ j ∈ J, (m : K) * x = (j : K)}

lemma lat_sub {m : ℕ} {J : Ideal (𝓞 K)} {x y : K} (hx : x ∈ lat m J) (hy : y ∈ lat m J) :
    x - y ∈ lat m J := by
  obtain ⟨a, ha, ea⟩ := hx
  obtain ⟨b, hb, eb⟩ := hy
  exact ⟨a - b, J.sub_mem ha hb, by push_cast; rw [mul_sub, ea, eb]⟩

lemma one_mem_lat {m : ℕ} {J : Ideal (𝓞 K)} (hmJ : ((m : ℕ) : 𝓞 K) ∈ J) : (1 : K) ∈ lat m J :=
  ⟨_, hmJ, by simp⟩

lemma iSup_fin_two' {α : Type*} [ConditionallyCompleteLattice α] (f : Fin 2 → α) :
    ⨆ i, f i = f 0 ⊔ f 1 := by
  apply le_antisymm
  · exact ciSup_le fun i => by fin_cases i <;> simp
  · exact sup_le (le_ciSup (Set.finite_range f).bddAbove 0) (le_ciSup (Set.finite_range f).bddAbove 1)

/-- **(P2)**: the height of a ratio of elements of `Λ`. -/
lemma mulHeight_div_le_lat {m : ℕ} (hm : m ≠ 0) {J : Ideal (𝓞 K)} (hJ : J ≠ ⊥) {x y : K}
    (hx : x ∈ lat m J) (hy : y ∈ lat m J) (hx0 : x ≠ 0) :
    mulHeight₁ (y / x) ≤ (m : ℝ) ^ Module.finrank ℚ K / Ideal.absNorm J *
      ∏ w : InfinitePlace K, max (w y) (w x) ^ w.mult := by
  classical
  obtain ⟨jx, hjx, ex⟩ := hx
  obtain ⟨jy, hjy, ey⟩ := hy
  have hmK : (m : K) ≠ 0 := by exact_mod_cast hm
  let u : Fin 2 → 𝓞 K := ![jy, jx]
  have hjx0 : jx ≠ 0 := by
    intro h; apply hx0
    have : (m : K) * x = 0 := by rw [ex, h]; simp
    exact (mul_eq_zero.1 this).resolve_left hmK
  have hu : u ≠ 0 := fun h => hjx0 (by simpa [u] using congrFun h 1)
  have hv : (m : K) • ![y, x] = fun i => ((u i : 𝓞 K) : K) := by
    ext i; fin_cases i <;> simp [u, ey, ex]
  have hv0 : (fun i => ((u i : 𝓞 K) : K)) ≠ 0 := by
    intro h; apply hjx0; have := congrFun h 1; simpa [u] using this
  rw [mulHeight₁_div_eq_mulHeight, ← mulHeight_smul_eq_mulHeight _ hmK, hv,
    NumberField.mulHeight_eq hv0]
  have hfin := absNorm_mul_finprod_finitePlace_eq_one hu
  set F := ∏ᶠ v : FinitePlace K, ⨆ i, v ((u i : 𝓞 K) : K)
  have hspan : Ideal.span (Set.range u) ≤ J := by
    rw [Ideal.span_le]; rintro _ ⟨i, rfl⟩; fin_cases i <;> simpa [u]
  have hN0 : Ideal.absNorm (Ideal.span (Set.range u)) ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff, Ideal.span_eq_bot]
    intro h; exact hjx0 (h _ ⟨1, rfl⟩)
  have hNJ : (Ideal.absNorm J : ℝ) ≤ Ideal.absNorm (Ideal.span (Set.range u)) := by
    exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hN0) (Ideal.absNorm_dvd_absNorm_of_le hspan)
  have hJ0 : (0 : ℝ) < Ideal.absNorm J := by
    have : Ideal.absNorm J ≠ 0 := by rwa [Ne, Ideal.absNorm_eq_zero_iff]
    exact_mod_cast Nat.pos_of_ne_zero this
  have hF : F ≤ 1 / Ideal.absNorm J := by
    have hF' : F = 1 / Ideal.absNorm (Ideal.span (Set.range u)) := by
      rw [eq_div_iff (by exact_mod_cast hN0), mul_comm]; exact_mod_cast hfin
    rw [hF']
    exact one_div_le_one_div_of_le hJ0 hNJ
  have hinf : ∏ w : InfinitePlace K, (⨆ i, w ((u i : 𝓞 K) : K)) ^ w.mult =
      (m : ℝ) ^ Module.finrank ℚ K * ∏ w : InfinitePlace K, max (w y) (w x) ^ w.mult := by
    have h1 : ∀ w : InfinitePlace K, (⨆ i, w ((u i : 𝓞 K) : K)) = (m : ℝ) * max (w y) (w x) := by
      intro w
      rw [iSup_fin_two']
      simp only [u, Matrix.cons_val_zero, Matrix.cons_val_one, ← ey, ← ex, map_mul]
      rw [show w (m : K) = (m : ℝ) by simp, mul_max_of_nonneg _ _ (by positivity)]
    simp_rw [h1, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
      InfinitePlace.sum_mult_eq]
  rw [hinf]
  have hP : 0 ≤ ∏ w : InfinitePlace K, max (w y) (w x) ^ w.mult :=
    Finset.prod_nonneg fun w _ => by positivity
  have := mul_le_mul_of_nonneg_left hF
    (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ Module.finrank ℚ K * ∏ w : InfinitePlace K, max (w y) (w x) ^ w.mult)
  calc _ ≤ (m : ℝ) ^ Module.finrank ℚ K * (∏ w : InfinitePlace K, max (w y) (w x) ^ w.mult) *
          (1 / Ideal.absNorm J) := this
    _ = _ := by ring

/-- **(P3)**: nonzero elements of `Λ` have norm at least `N(J)/m^d`. -/
lemma norm_ge_lat {m : ℕ} (hm : m ≠ 0) {J : Ideal (𝓞 K)} {x : K} (hx : x ∈ lat m J)
    (hx0 : x ≠ 0) :
    (Ideal.absNorm J : ℝ) / (m : ℝ) ^ Module.finrank ℚ K ≤
      ∏ w : InfinitePlace K, w x ^ w.mult := by
  obtain ⟨j, hj, e⟩ := hx
  have hdvd := Ideal.absNorm_dvd_norm_of_mem hj
  have hj0 : j ≠ 0 := by
    intro h; apply hx0
    have : (m : K) * x = 0 := by rw [e, h]; simp
    exact (mul_eq_zero.1 this).resolve_left (by exact_mod_cast hm)
  have hnorm : ((Algebra.norm ℤ j : ℤ) : ℚ) = (m : ℚ) ^ Module.finrank ℚ K * Algebra.norm ℚ x := by
    rw [Algebra.coe_norm_int, ← e, map_mul, show ((m : K)) = algebraMap ℚ K (m : ℚ) by simp,
      Algebra.norm_algebraMap]
  have hN0 : Algebra.norm ℤ j ≠ 0 := by
    rw [Ne, Algebra.norm_eq_zero_iff]; exact hj0
  have hle : (Ideal.absNorm J : ℝ) ≤ |((Algebra.norm ℤ j : ℤ) : ℝ)| := by
    have := Int.le_of_dvd (abs_pos.2 hN0) ((dvd_abs _ _).2 hdvd)
    exact_mod_cast this
  rw [InfinitePlace.prod_eq_abs_norm, div_le_iff₀ (by positivity)]
  have : |((Algebra.norm ℤ j : ℤ) : ℝ)| = (m : ℝ) ^ Module.finrank ℚ K * |(Algebra.norm ℚ x : ℝ)| := by
    have h2 : ((Algebra.norm ℤ j : ℤ) : ℝ) = (m : ℝ) ^ Module.finrank ℚ K * (Algebra.norm ℚ x : ℝ) := by
      exact_mod_cast congrArg (fun q : ℚ => (q : ℝ)) hnorm
    rw [h2, abs_mul, abs_of_nonneg (by positivity)]
  rw [this] at hle
  rw [Rat.cast_abs]
  linarith

/-- Points of `[-R, R]` at mutual distance `≥ s` number at most `2R/s + 1`. -/
lemma ncard_separated_le {T : Set ℝ} {R s : ℝ} (hs : 0 < s) (hR0 : 0 ≤ R)
    (hR : ∀ a ∈ T, |a| ≤ R) (hsep : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → s ≤ |a - b|) :
    (T.ncard : ℝ) ≤ 2 * R / s + 1 := by
  let f : ℝ → ℕ := fun a => ⌊(a + R) / s⌋₊
  have hmaps : ∀ a ∈ T, f a ∈ (Finset.range (⌊2 * R / s⌋₊ + 1) : Set ℕ) := by
    intro a ha
    simp only [Finset.coe_range, Set.mem_Iio, f]
    apply Nat.lt_succ_of_le
    apply Nat.floor_le_floor
    have := (abs_le.1 (hR a ha)).2
    rw [div_le_div_iff_of_pos_right hs]; linarith
  have hinj : Set.InjOn f T := by
    intro a ha b hb hab
    by_contra hne
    have h1 := hsep a ha b hb hne
    have hna : 0 ≤ (a + R) / s := div_nonneg (by linarith [(abs_le.1 (hR a ha)).1]) hs.le
    have hnb : 0 ≤ (b + R) / s := div_nonneg (by linarith [(abs_le.1 (hR b hb)).1]) hs.le
    have : ⌊(a + R) / s⌋ = ⌊(b + R) / s⌋ := by
      rw [← Int.natCast_floor_eq_floor hna, ← Int.natCast_floor_eq_floor hnb]
      exact congrArg _ hab
    have h2 := Int.abs_sub_lt_one_of_floor_eq_floor this
    rw [← sub_div, show a + R - (b + R) = a - b by ring, abs_div, abs_of_pos hs,
      div_lt_one hs] at h2
    linarith
  calc (T.ncard : ℝ) ≤ ((Finset.range (⌊2 * R / s⌋₊ + 1) : Set ℕ).ncard : ℝ) := by
        exact_mod_cast Set.ncard_le_ncard_of_injOn f hmaps hinj (Finset.finite_toSet _)
    _ = (⌊2 * R / s⌋₊ : ℝ) + 1 := by
        rw [Set.ncard_coe_finset, Finset.card_range]; push_cast; ring
    _ ≤ 2 * R / s + 1 := by
        gcongr; exact Nat.floor_le (by positivity)

lemma prod_rat_smul (q : ℚ) (z : K) :
    ∏ w : InfinitePlace K, w ((q : K) * z) ^ w.mult =
      |(q : ℝ)| ^ Module.finrank ℚ K * ∏ w : InfinitePlace K, w z ^ w.mult := by
  have h : ∀ w : InfinitePlace K, w ((q : K) * z) = |(q : ℝ)| * w z := by
    intro w
    rw [map_mul, InfinitePlace.map_ratCast]; rfl
  simp_rw [h, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    InfinitePlace.sum_mult_eq]

/-- **One cell**: points of `Λ` at mutual distance `< r_w` at every place, when
`A ∏ r_w^{m_w} < M`, are collinear and separated, hence few. -/
lemma fibre_count {m : ℕ} (hm : m ≠ 0) {J : Ideal (𝓞 K)} (hJ : J ≠ ⊥) {M : ℝ}
    (hM : ∀ γ : K, γ ∉ Set.range (algebraMap ℚ K) → M ≤ mulHeight₁ γ)
    {F : Set K} (hF : F ⊆ lat m J) (r : InfinitePlace K → ℝ) (hr : ∀ w, 0 < r w)
    (hclose : ∀ x ∈ F, ∀ y ∈ F, ∀ w : InfinitePlace K, w (x - y) < r w)
    (hsmall : (m : ℝ) ^ Module.finrank ℚ K / Ideal.absNorm J *
      ∏ w : InfinitePlace K, r w ^ w.mult < M) :
    (F.ncard : ℝ) ≤ 2 * ((m : ℝ) ^ Module.finrank ℚ K / Ideal.absNorm J *
      ∏ w : InfinitePlace K, r w ^ w.mult) ^ (1 / (Module.finrank ℚ K : ℝ)) + 1 := by
  classical
  set d := Module.finrank ℚ K
  have hd : 0 < d := Module.finrank_pos
  have hJ0 : (0 : ℝ) < Ideal.absNorm J := by
    have : Ideal.absNorm J ≠ 0 := by rwa [Ne, Ideal.absNorm_eq_zero_iff]
    exact_mod_cast Nat.pos_of_ne_zero this
  set A : ℝ := (m : ℝ) ^ d / Ideal.absNorm J
  have hA : 0 < A := by positivity
  set E : ℝ := ∏ w : InfinitePlace K, r w ^ w.mult
  have hE : 0 < E := Finset.prod_pos fun w _ => pow_pos (hr w) _
  by_cases hsub : F.Subsingleton
  · have := (Set.ncard_le_one hsub.finite).2 (fun a ha b hb => hsub ha hb)
    have h0 : 0 ≤ (A * E) ^ (1 / (d : ℝ)) := by positivity
    have : (F.ncard : ℝ) ≤ 1 := by exact_mod_cast this
    linarith
  obtain ⟨x0, hx0, x1, hx1, hne⟩ := Set.not_subsingleton_iff.1 hsub
  set w0 := x1 - x0
  have hw0 : w0 ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
  have hw0L : w0 ∈ lat m J := lat_sub (hF hx1) (hF hx0)
  -- collinearity
  have hlin : ∀ x ∈ F, ∃ t : ℚ, x - x0 = (t : K) * w0 := by
    intro x hx
    by_contra hno
    have hirr : (x - x0) / w0 ∉ Set.range (algebraMap ℚ K) := by
      rintro ⟨t, ht⟩
      apply hno
      refine ⟨t, ?_⟩
      rw [show ((t : K)) = algebraMap ℚ K t by simp, ht, div_mul_cancel₀ _ hw0]
    have h1 := hM _ hirr
    have h2 := mulHeight_div_le_lat hm hJ hw0L (lat_sub (hF hx) (hF hx0)) hw0
    have h3 : ∏ w : InfinitePlace K, max (w (x - x0)) (w w0) ^ w.mult ≤ E := by
      apply Finset.prod_le_prod₀ (fun w _ => by positivity)
      intro w _
      exact pow_le_pow_left₀ (by positivity)
        (max_le (hclose x hx x0 hx0 w).le (hclose x1 hx1 x0 hx0 w).le) _
    have h4 : A * ∏ w : InfinitePlace K, max (w (x - x0)) (w w0) ^ w.mult ≤ A * E :=
      mul_le_mul_of_nonneg_left h3 hA.le
    linarith
  choose! τ hτ using hlin
  set ν : ℝ := ∏ w : InfinitePlace K, w w0 ^ w.mult
  have hν : 0 < ν := Finset.prod_pos fun w _ => pow_pos (by
    rw [InfinitePlace.pos_iff]; exact hw0) _
  let f : K → ℝ := fun x => ((τ x : ℚ) : ℝ)
  have hinj : Set.InjOn f F := by
    intro x hx y hy hxy
    have hxy' : τ x = τ y := Rat.cast_injective hxy
    have e1 := hτ x hx
    have e2 := hτ y hy
    rw [hxy'] at e1
    have := e1.trans e2.symm
    linear_combination this
  have hncard : F.ncard = (f '' F).ncard := (hinj.ncard_image).symm
  set s : ℝ := (1 / (A * ν)) ^ (1 / (d : ℝ))
  set R : ℝ := (E / ν) ^ (1 / (d : ℝ))
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hs : 0 < s := by positivity
  have hroot : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → a ^ d ≤ b → a ≤ b ^ (1 / (d : ℝ)) := by
    intro a b ha hb hab
    calc a = (a ^ d) ^ (1 / (d : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul ha, mul_one_div_cancel hd'.ne', Real.rpow_one]
      _ ≤ b ^ (1 / (d : ℝ)) := by gcongr
  have hroot' : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → b ≤ a ^ d → b ^ (1 / (d : ℝ)) ≤ a := by
    intro a b ha hb hab
    calc b ^ (1 / (d : ℝ)) ≤ (a ^ d) ^ (1 / (d : ℝ)) := by gcongr
      _ = a := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul ha, mul_one_div_cancel hd'.ne', Real.rpow_one]
  have hRbd : ∀ a ∈ f '' F, |a| ≤ R := by
    rintro _ ⟨x, hx, rfl⟩
    apply hroot (abs_nonneg _) (by positivity)
    rw [le_div_iff₀ hν]
    have h1 := prod_rat_smul (K := K) (τ x) w0
    rw [← hτ x hx] at h1
    rw [← h1]
    apply Finset.prod_le_prod₀ (fun w _ => by positivity)
    intro w _
    exact pow_le_pow_left₀ (by positivity) (hclose x hx x0 hx0 w).le _
  have hsep : ∀ a ∈ f '' F, ∀ b ∈ f '' F, a ≠ b → s ≤ |a - b| := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hab
    apply hroot' (abs_nonneg _) (by positivity)
    have hxy : x ≠ y := fun h => hab (by rw [h])
    have hdiff : x - y = ((τ x - τ y : ℚ) : K) * w0 := by
      have e1 := hτ x hx
      have e2 := hτ y hy
      push_cast
      linear_combination e1 - e2
    have h1 := norm_ge_lat hm (lat_sub (hF hx) (hF hy)) (sub_ne_zero.2 hxy)
    rw [hdiff, prod_rat_smul] at h1
    simp only [f]
    push_cast at h1 ⊢
    calc 1 / (A * ν) = (Ideal.absNorm J / (m : ℝ) ^ d) / ν := by
          simp only [A]; field_simp
      _ ≤ (|(τ x : ℝ) - (τ y : ℝ)| ^ d * ν) / ν := by gcongr
      _ = |(τ x : ℝ) - (τ y : ℝ)| ^ d := by field_simp
  have hcount := ncard_separated_le hs (by positivity) hRbd hsep
  rw [hncard]
  calc ((f '' F).ncard : ℝ) ≤ 2 * R / s + 1 := hcount
    _ = 2 * (A * E) ^ (1 / (d : ℝ)) + 1 := by
        congr 1
        rw [mul_div_assoc, ← Real.div_rpow (by positivity) (by positivity)]
        congr 2
        field_simp

lemma ncard_biUnion_le' {ι α : Type*} (s : Finset ι) (U : ι → Set α) :
    (⋃ i ∈ s, U i).ncard ≤ ∑ i ∈ s, (U i).ncard := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (Set.ncard_union_le _ _).trans (by omega)

/-- The cell of `x` at scale `h_w`. -/
noncomputable def cellIdx (h : InfinitePlace K → ℝ) (x : K) : InfinitePlace K → ℤ × ℤ :=
  fun w => (⌊(w.embedding x).re / h w⌋, ⌊(w.embedding x).im / h w⌋)

lemma abs_sub_lt_of_floor_div_eq {a b c : ℝ} (hc : 0 < c) (h : ⌊a / c⌋ = ⌊b / c⌋) :
    |a - b| < c := by
  have := Int.abs_sub_lt_one_of_floor_eq_floor h
  rwa [← sub_div, abs_div, abs_of_pos hc, div_lt_one hc] at this

lemma cellIdx_close {h : InfinitePlace K → ℝ} (hh : ∀ w, 0 < h w) {x y : K}
    (hxy : cellIdx h x = cellIdx h y) (w : InfinitePlace K) : w (x - y) < 2 * h w := by
  have h1 := congrArg Prod.fst (congrFun hxy w)
  have h2 := congrArg Prod.snd (congrFun hxy w)
  simp only [cellIdx] at h1 h2
  have e1 := abs_sub_lt_of_floor_div_eq (hh w) h1
  have e2 := abs_sub_lt_of_floor_div_eq (hh w) h2
  rw [← InfinitePlace.norm_embedding_eq, map_sub]
  calc ‖w.embedding x - w.embedding y‖
      ≤ |(w.embedding x - w.embedding y).re| + |(w.embedding x - w.embedding y).im| :=
        Complex.norm_le_abs_re_add_abs_im _
    _ < h w + h w := by rw [Complex.sub_re, Complex.sub_im]; exact add_lt_add e1 e2
    _ = 2 * h w := by ring

/-- The possible cells inside a box. -/
noncomputable def cellRange (N : ℤ) (w : InfinitePlace K) : Finset (ℤ × ℤ) := by
  classical
  exact Finset.Icc (-N) N ×ˢ (if w.IsReal then {0} else Finset.Icc (-N) N)

lemma card_cellRange {N : ℤ} (hN : 0 ≤ N) (w : InfinitePlace K) :
    (cellRange N w).card = (2 * N + 1).toNat ^ w.mult := by
  classical
  have hI : (Finset.Icc (-N) N).card = (2 * N + 1).toNat := by
    rw [Int.card_Icc]; congr 1; ring
  unfold cellRange InfinitePlace.mult
  split_ifs with hw
  · rw [Finset.card_product, hI, Finset.card_singleton]; ring
  · rw [Finset.card_product, hI]; ring

lemma cellIdx_mem {ε : ℝ} (hε : 0 < ε) {B : InfinitePlace K → ℝ} (hB : ∀ w, 0 < B w) {x : K}
    (hx : ∀ w, w x ≤ B w) (w : InfinitePlace K) :
    cellIdx (fun w => ε * B w / 2) x w ∈ cellRange ⌈2 / ε⌉ w := by
  classical
  have hc : 0 < ε * B w / 2 := by have := hB w; positivity
  have hbd : ∀ t : ℝ, |t| ≤ B w → ⌊t / (ε * B w / 2)⌋ ∈ Finset.Icc (-⌈2 / ε⌉) ⌈2 / ε⌉ := by
    intro t ht
    have hq : |t / (ε * B w / 2)| ≤ 2 / ε := by
      rw [abs_div, abs_of_pos hc, div_le_iff₀ hc]
      calc |t| ≤ B w := ht
        _ = 2 / ε * (ε * B w / 2) := by field_simp
    rw [Finset.mem_Icc]
    constructor
    · calc -⌈2 / ε⌉ = ⌊-(2 / ε)⌋ := Int.floor_neg.symm
        _ ≤ _ := Int.floor_le_floor (by linarith [neg_abs_le (t / (ε * B w / 2))])
    · exact (Int.floor_le_floor (le_of_abs_le hq)).trans (Int.floor_le_ceil _) |>.trans le_rfl
  have hre : |(w.embedding x).re| ≤ B w :=
    (Complex.abs_re_le_norm _).trans ((InfinitePlace.norm_embedding_eq w x).symm ▸ hx w)
  have him : |(w.embedding x).im| ≤ B w :=
    (Complex.abs_im_le_norm _).trans ((InfinitePlace.norm_embedding_eq w x).symm ▸ hx w)
  unfold cellRange cellIdx
  rw [Finset.mem_product]
  refine ⟨hbd _ hre, ?_⟩
  split_ifs with hw
  · rw [Finset.mem_singleton]
    have : (w.embedding x).im = 0 := by
      rw [← InfinitePlace.embedding_of_isReal_apply hw, Complex.ofReal_im]
    simp [this]
  · exact hbd _ him

/-- **Lemma 4.7** (counting field generators in `m⁻¹ J`): with `A = m^d / N(J)`,
`V = ∏ B_w^{m_w}` and `M ≤ H_K(γ)` for all `γ ∈ K \ ℚ`, the elements of `m⁻¹J \ ℚ` in the box
`|x|_w ≤ B_w` number at most `6 · 7^d · A V · M^{1/d - 1}`. -/
theorem gen_count_lat {m : ℕ} (hm : m ≠ 0) {J : Ideal (𝓞 K)} (hJ : J ≠ ⊥)
    (hmJ : ((m : ℕ) : 𝓞 K) ∈ J) {M : ℝ} (hM1 : 1 ≤ M)
    (hM : ∀ γ : K, γ ∉ Set.range (algebraMap ℚ K) → M ≤ mulHeight₁ γ)
    (B : InfinitePlace K → ℝ) (hB : ∀ w, 1 ≤ B w) :
    (({x | x ∈ lat m J ∧ (∀ w : InfinitePlace K, w x ≤ B w) ∧
        x ∉ Set.range (algebraMap ℚ K)}.ncard : ℕ) : ℝ) ≤
      6 * 7 ^ Module.finrank ℚ K * ((m : ℝ) ^ Module.finrank ℚ K / Ideal.absNorm J *
        ∏ w : InfinitePlace K, B w ^ w.mult) * M ^ (1 / (Module.finrank ℚ K : ℝ) - 1) := by
  classical
  set d := Module.finrank ℚ K
  have hd : 0 < d := Module.finrank_pos
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hJ0 : (0 : ℝ) < Ideal.absNorm J := by
    have : Ideal.absNorm J ≠ 0 := by rwa [Ne, Ideal.absNorm_eq_zero_iff]
    exact_mod_cast Nat.pos_of_ne_zero this
  set A : ℝ := (m : ℝ) ^ d / Ideal.absNorm J
  have hA : 0 < A := by positivity
  set V : ℝ := ∏ w : InfinitePlace K, B w ^ w.mult
  have hB0 : ∀ w, 0 < B w := fun w => lt_of_lt_of_le one_pos (hB w)
  have hV : 0 < V := Finset.prod_pos fun w _ => pow_pos (hB0 w) _
  set S := {x | x ∈ lat m J ∧ (∀ w : InfinitePlace K, w x ≤ B w) ∧
    x ∉ Set.range (algebraMap ℚ K)}
  have hM0 : 0 < M := by linarith
  have hRHS : 0 ≤ 6 * 7 ^ d * (A * V) * M ^ (1 / (d : ℝ) - 1) := by positivity
  rcases S.eq_empty_or_nonempty with hS | ⟨x₀, hx₀⟩
  · rw [hS, Set.ncard_empty]; simpa using hRHS
  -- `M ≤ A V`
  have hMT : M ≤ A * V := by
    have h1 := hM x₀ hx₀.2.2
    have h2 := mulHeight_div_le_lat hm hJ (one_mem_lat hmJ) hx₀.1 one_ne_zero
    rw [div_one] at h2
    have h3 : ∏ w : InfinitePlace K, max (w x₀) (w 1) ^ w.mult ≤ V := by
      apply Finset.prod_le_prod₀ (fun w _ => by positivity)
      intro w _
      rw [map_one]
      exact pow_le_pow_left₀ (by positivity) (max_le (hx₀.2.1 w) (hB w)) _
    calc M ≤ _ := h1
      _ ≤ _ := h2
      _ ≤ A * V := mul_le_mul_of_nonneg_left h3 hA.le
  set T := A * V
  have hT : 0 < T := by positivity
  set ε : ℝ := (M / (2 * T)) ^ (1 / (d : ℝ))
  have hε : 0 < ε := by positivity
  have hεd : ε ^ d = M / (2 * T) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), one_div_mul_cancel hd'.ne',
      Real.rpow_one]
  have hε1 : ε ≤ 1 := by
    have : M / (2 * T) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    exact Real.rpow_le_one (by positivity) this (by positivity)
  set h : InfinitePlace K → ℝ := fun w => ε * B w / 2
  have hh : ∀ w, 0 < h w := fun w => by have := hB0 w; positivity
  set N : ℤ := ⌈2 / ε⌉
  have hN : 0 ≤ N := Int.ceil_nonneg (by positivity)
  set P := Fintype.piFinset (cellRange (K := K) N)
  set E : ℝ := ∏ w : InfinitePlace K, (ε * B w) ^ w.mult
  have hE : E = ε ^ d * V := by
    simp only [E, V, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
      InfinitePlace.sum_mult_eq, d]
  have hAE : A * E = M / 2 := by
    rw [hE, hεd]; field_simp; ring
  -- each cell
  have hcell : ∀ c ∈ P, (({x | x ∈ S ∧ cellIdx h x = c}.ncard : ℕ) : ℝ) ≤ 3 * M ^ (1 / (d : ℝ)) := by
    intro c _
    have hf := fibre_count hm hJ hM (F := {x | x ∈ S ∧ cellIdx h x = c})
      (fun x hx => hx.1.1) (fun w => ε * B w) (fun w => by have := hB0 w; positivity)
      (by
        rintro x ⟨-, hx⟩ y ⟨-, hy⟩ w
        have := cellIdx_close hh (hx.trans hy.symm) w
        simpa [h, mul_div_cancel₀] using this)
      (by rw [hAE]; linarith)
    refine hf.trans ?_
    rw [hAE]
    have h1 : (M / 2) ^ (1 / (d : ℝ)) ≤ M ^ (1 / (d : ℝ)) := by
      gcongr; linarith
    have h2 : 1 ≤ M ^ (1 / (d : ℝ)) := Real.one_le_rpow hM1 (by positivity)
    linarith
  -- the cells cover `S`
  have hcover : S = ⋃ c ∈ P, {x | x ∈ S ∧ cellIdx h x = c} := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_setOf_eq, exists_prop]
    constructor
    · intro hx
      refine ⟨cellIdx h x, ?_, hx, rfl⟩
      rw [Fintype.mem_piFinset]
      exact fun w => cellIdx_mem hε hB0 hx.2.1 w
    · rintro ⟨c, -, hx, -⟩; exact hx
  have hcardP : (P.card : ℝ) ≤ (7 / ε) ^ d := by
    rw [Fintype.card_piFinset]
    simp_rw [card_cellRange hN]
    rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
    push_cast
    gcongr
    have h1 : ((2 * N + 1).toNat : ℝ) = 2 * (N : ℝ) + 1 := by
      have : 0 ≤ 2 * N + 1 := by omega
      rw [show ((2 * N + 1).toNat : ℝ) = (((2 * N + 1).toNat : ℤ) : ℝ) by norm_cast,
        Int.toNat_of_nonneg this]; push_cast; ring
    rw [h1]
    have h2 : (N : ℝ) ≤ 2 / ε + 1 := (Int.ceil_lt_add_one _).le
    have h3 : 1 ≤ 1 / ε := by rw [le_div_iff₀ hε]; linarith
    calc 2 * (N : ℝ) + 1 ≤ 2 * (2 / ε + 1) + 1 := by linarith
      _ = 4 / ε + 3 := by ring
      _ ≤ 4 / ε + 3 / ε := by
          have : 3 ≤ 3 / ε := by rw [le_div_iff₀ hε]; linarith
          linarith
      _ = 7 / ε := by ring
  calc ((S.ncard : ℕ) : ℝ) = (((⋃ c ∈ P, {x | x ∈ S ∧ cellIdx h x = c}).ncard : ℕ) : ℝ) := by
        rw [← hcover]
    _ ≤ ∑ c ∈ P, (({x | x ∈ S ∧ cellIdx h x = c}.ncard : ℕ) : ℝ) := by
        exact_mod_cast ncard_biUnion_le' P _
    _ ≤ ∑ c ∈ P, 3 * M ^ (1 / (d : ℝ)) := Finset.sum_le_sum hcell
    _ = P.card * (3 * M ^ (1 / (d : ℝ))) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (7 / ε) ^ d * (3 * M ^ (1 / (d : ℝ))) := by gcongr
    _ = 6 * 7 ^ d * T * M ^ (1 / (d : ℝ) - 1) := by
        rw [div_pow, hεd, Real.rpow_sub hM0, Real.rpow_one]
        field_simp
        ring

end BTwisted
