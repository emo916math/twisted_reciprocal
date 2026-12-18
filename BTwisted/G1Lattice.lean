import Mathlib

/-!
# Lattice sums for the quartic `Q(s,t) = α(s² + bt²)² + β s²t²`

The weighted sum `L_k(R) = ∑_{(s,t) ≠ 0, k ∣ s, Q(s,t) ≤ R⁴} Q(s,t)^{-1/2}` equals
`(2 c∞ / k) log R + O(1)`, where `c∞ = ∫_ℝ Q(1,u)^{-1/2} du`.
-/

open Real MeasureTheory Set

namespace BTwisted

/-- Parameters of the quartic form. -/
structure QParams where
  α : ℝ
  β : ℝ
  b : ℝ
  hα : 0 < α
  hβ : 0 < β
  hb : b ≠ 0

namespace QParams

variable (P : QParams)

/-- `Q(s, t) = α(s² + bt²)² + β s² t²`. -/
def Q (s t : ℝ) : ℝ := P.α * (s ^ 2 + P.b * t ^ 2) ^ 2 + P.β * s ^ 2 * t ^ 2

lemma Q_nonneg (s t : ℝ) : 0 ≤ P.Q s t := by
  unfold Q; have := P.hα; have := P.hβ; positivity

lemma Q_pos {s t : ℝ} (h : s ≠ 0 ∨ t ≠ 0) : 0 < P.Q s t := by
  rcases (P.Q_nonneg s t).lt_or_eq with h' | h'
  · exact h'
  exfalso
  have hα := P.hα; have hβ := P.hβ
  have h1 : 0 ≤ P.α * (s ^ 2 + P.b * t ^ 2) ^ 2 := by positivity
  have h2 : 0 ≤ P.β * s ^ 2 * t ^ 2 := by positivity
  unfold Q at h'
  have e1 : (s ^ 2 + P.b * t ^ 2) ^ 2 = 0 := by
    rcases mul_eq_zero.1 (show P.α * (s ^ 2 + P.b * t ^ 2) ^ 2 = 0 by linarith) with h | h
    · linarith
    · exact h
  have e2 : s ^ 2 * t ^ 2 = 0 := by
    have : P.β * (s ^ 2 * t ^ 2) = 0 := by rw [← mul_assoc]; linarith
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · exact h
  have e1' : s ^ 2 + P.b * t ^ 2 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 e1
  rcases mul_eq_zero.1 e2 with h3 | h3
  · have hs : s = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h3
    rw [h3, zero_add] at e1'
    have ht : t = 0 := by
      rcases mul_eq_zero.1 e1' with h4 | h4
      · exact absurd h4 P.hb
      · exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h4
    rcases h with h | h <;> contradiction
  · have ht : t = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h3
    rw [ht] at e1'
    have hs : s = 0 := by simpa using e1'
    rcases h with h | h <;> contradiction

lemma Q_smul (r s t : ℝ) : P.Q (r * s) (r * t) = r ^ 4 * P.Q s t := by
  unfold Q; ring

lemma Q_neg_left (s t : ℝ) : P.Q (-s) t = P.Q s t := by unfold Q; ring

lemma Q_neg_right (s t : ℝ) : P.Q s (-t) = P.Q s t := by unfold Q; ring

lemma continuous_Q : Continuous fun p : ℝ × ℝ => P.Q p.1 p.2 := by
  unfold Q; fun_prop

/-- Lower bound `Q(s,t) ≥ c (s² + t²)²`. -/
lemma exists_Q_lower : ∃ c : ℝ, 0 < c ∧ ∀ s t : ℝ, c * (s ^ 2 + t ^ 2) ^ 2 ≤ P.Q s t := by
  set S : Set (ℝ × ℝ) := {p | p.1 ^ 2 + p.2 ^ 2 = 1}
  have hS : IsCompact S := by
    apply Metric.isCompact_of_isClosed_isBounded
    · exact isClosed_eq (by fun_prop) continuous_const
    · rw [Metric.isBounded_iff_subset_closedBall 0]
      refine ⟨1, fun p hp => ?_⟩
      have hp : p.1 ^ 2 + p.2 ^ 2 = 1 := hp
      rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff,
        Real.norm_eq_abs, Real.norm_eq_abs]
      constructor <;> nlinarith [abs_nonneg p.1, abs_nonneg p.2, sq_abs p.1, sq_abs p.2]
  have hne : S.Nonempty := ⟨(1, 0), by simp [S]⟩
  obtain ⟨p₀, hp₀, hmin⟩ := hS.exists_isMinOn hne P.continuous_Q.continuousOn
  have hp₀' : p₀.1 ^ 2 + p₀.2 ^ 2 = 1 := hp₀
  have hpos : 0 < P.Q p₀.1 p₀.2 := P.Q_pos (by
    by_contra h; push_neg at h; rw [h.1, h.2] at hp₀'; norm_num at hp₀')
  refine ⟨P.Q p₀.1 p₀.2, hpos, fun s t => ?_⟩
  rcases eq_or_lt_of_le (show 0 ≤ s ^ 2 + t ^ 2 by positivity) with h0 | h0
  · rw [← h0]; simp; exact P.Q_nonneg s t
  set r := Real.sqrt (s ^ 2 + t ^ 2)
  have hr : 0 < r := Real.sqrt_pos.2 h0
  have hr2 : r ^ 2 = s ^ 2 + t ^ 2 := Real.sq_sqrt h0.le
  have hmem : (s / r, t / r) ∈ S := by
    show (s / r) ^ 2 + (t / r) ^ 2 = 1
    rw [div_pow, div_pow, hr2]; field_simp
  have := hmin hmem
  simp only at this
  have e : P.Q s t = r ^ 4 * P.Q (s / r) (t / r) := by
    rw [← P.Q_smul]; congr 1 <;> field_simp
  rw [e, show (s ^ 2 + t ^ 2) ^ 2 = r ^ 4 by rw [← hr2]; ring, mul_comm]
  exact mul_le_mul_of_nonneg_left this (by positivity)

/-- Upper bound `Q(s,t) ≤ C (s² + t²)²`. -/
noncomputable def CU : ℝ := P.α * (1 + |P.b|) ^ 2 + P.β

lemma Q_upper (s t : ℝ) : P.Q s t ≤ P.CU * (s ^ 2 + t ^ 2) ^ 2 := by
  unfold Q CU
  have hα := P.hα; have hβ := P.hβ
  have habs : |s ^ 2 + P.b * t ^ 2| ≤ |(1 + |P.b|) * (s ^ 2 + t ^ 2)| := by
    rw [abs_of_nonneg (by positivity : (0:ℝ) ≤ (1 + |P.b|) * (s ^ 2 + t ^ 2))]
    calc |s ^ 2 + P.b * t ^ 2| ≤ |s ^ 2| + |P.b * t ^ 2| := abs_add_le _ _
      _ = s ^ 2 + |P.b| * t ^ 2 := by rw [abs_mul, abs_of_nonneg (sq_nonneg s),
          abs_of_nonneg (sq_nonneg t)]
      _ ≤ _ := by nlinarith [abs_nonneg P.b, sq_nonneg s, sq_nonneg t]
  have h1 := sq_le_sq.2 habs
  have h2 : s ^ 2 * t ^ 2 ≤ (s ^ 2 + t ^ 2) ^ 2 := by nlinarith [sq_nonneg s, sq_nonneg t]
  have h3 : P.α * (s ^ 2 + P.b * t ^ 2) ^ 2 ≤ P.α * ((1 + |P.b|) ^ 2 * (s ^ 2 + t ^ 2) ^ 2) := by
    rw [← mul_pow]; exact mul_le_mul_of_nonneg_left h1 hα.le
  have h4 : P.β * s ^ 2 * t ^ 2 ≤ P.β * (s ^ 2 + t ^ 2) ^ 2 := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h2 hβ.le
  nlinarith

/-- `Q(s, ·)` is antitone then monotone on `[0, ∞)`. -/
lemma Q_shape (s : ℝ) : ∃ p : ℝ, 0 ≤ p ∧ AntitoneOn (fun t => P.Q s t) (Icc 0 p) ∧
    MonotoneOn (fun t => P.Q s t) (Ici p) := by
  have hα := P.hα; have hβ := P.hβ
  have hb2 : 0 < P.α * P.b ^ 2 := by have := P.hb; positivity
  set B := 2 * P.α * P.b + P.β
  set T := max 0 (-(B * s ^ 2) / (2 * (P.α * P.b ^ 2)))
  have hT0 : 0 ≤ T := le_max_left _ _
  have hTB : 0 ≤ 2 * (P.α * P.b ^ 2) * T + B * s ^ 2 := by
    have := le_max_right 0 (-(B * s ^ 2) / (2 * (P.α * P.b ^ 2)))
    rw [div_le_iff₀ (by positivity)] at this
    nlinarith
  have hdiff : ∀ t₁ t₂ : ℝ, P.Q s t₂ - P.Q s t₁ =
      (t₂ ^ 2 - t₁ ^ 2) * (P.α * P.b ^ 2 * (t₁ ^ 2 + t₂ ^ 2) + B * s ^ 2) := by
    intro t₁ t₂; unfold Q; ring
  refine ⟨Real.sqrt T, Real.sqrt_nonneg _, ?_, ?_⟩
  · intro t₁ h₁ t₂ h₂ h12
    simp only
    have e1 : t₁ ^ 2 ≤ T := by
      have := pow_le_pow_left₀ h₁.1 h₁.2 2; rwa [Real.sq_sqrt hT0] at this
    have e2 : t₂ ^ 2 ≤ T := by
      have := pow_le_pow_left₀ h₂.1 h₂.2 2; rwa [Real.sq_sqrt hT0] at this
    have e12 : t₁ ^ 2 ≤ t₂ ^ 2 := pow_le_pow_left₀ h₁.1 h12 2
    have := hdiff t₁ t₂
    rcases le_or_gt (-(B * s ^ 2) / (2 * (P.α * P.b ^ 2))) 0 with hc | hc
    · have hT : T = 0 := max_eq_left hc
      rw [hT] at e1 e2
      have h' : t₂ ^ 2 - t₁ ^ 2 = 0 := by nlinarith [sq_nonneg t₁, sq_nonneg t₂]
      rw [h', zero_mul] at this
      linarith
    · have hT : T = -(B * s ^ 2) / (2 * (P.α * P.b ^ 2)) := max_eq_right hc.le
      have hTe : 2 * (P.α * P.b ^ 2) * T + B * s ^ 2 = 0 := by
        have := P.hb
        rw [hT]; field_simp; ring
      have : P.α * P.b ^ 2 * (t₁ ^ 2 + t₂ ^ 2) + B * s ^ 2 ≤ 0 := by nlinarith
      nlinarith
  · intro t₁ h₁ t₂ h₂ h12
    simp only
    have hs0 : 0 ≤ Real.sqrt T := Real.sqrt_nonneg _
    have h₁' : Real.sqrt T ≤ t₁ := h₁
    have e1 : T ≤ t₁ ^ 2 := by
      have := pow_le_pow_left₀ hs0 h₁' 2; rwa [Real.sq_sqrt hT0] at this
    have e2 : T ≤ t₂ ^ 2 := by
      have := pow_le_pow_left₀ hs0 (h₁'.trans h12) 2; rwa [Real.sq_sqrt hT0] at this
    have e12 : t₁ ^ 2 ≤ t₂ ^ 2 := pow_le_pow_left₀ (hs0.trans h₁') h12 2
    have := hdiff t₁ t₂
    have : 0 ≤ P.α * P.b ^ 2 * (t₁ ^ 2 + t₂ ^ 2) + B * s ^ 2 := by nlinarith
    nlinarith

end QParams

/-! ### Sum–integral comparison for unimodal functions -/

lemma sum_Ico_shift (g : ℝ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ i ∈ Finset.Ico a b, g ((i + 1 : ℕ) : ℝ) + g a = ∑ i ∈ Finset.Ico a b, g i + g b := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [Finset.sum_Ico_succ_top hab, Finset.sum_Ico_succ_top hab]
    linarith

/-- Sum–integral comparison for a function which is monotone on `[0, p]` and antitone on
`[p, ∞)`. -/
lemma unimodal_sum_integral {g : ℝ → ℝ} {p M : ℝ} (hp : 0 ≤ p) {N : ℕ}
    (hmono : MonotoneOn g (Icc 0 p)) (hanti : AntitoneOn g (Ici p))
    (h0 : ∀ x ∈ Icc (0 : ℝ) N, 0 ≤ g x) (hM : ∀ x ∈ Icc (0 : ℝ) N, g x ≤ M)
    (hint : IntervalIntegrable g volume 0 N) :
    |∑ i ∈ Finset.range (N + 1), g i - ∫ x in (0 : ℝ)..N, g x| ≤ 2 * M := by
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hM0 : 0 ≤ M := (h0 0 ⟨le_rfl, hN0⟩).trans (hM 0 ⟨le_rfl, hN0⟩)
  have hrange : ∑ i ∈ Finset.range (N + 1), g i = ∑ i ∈ Finset.Ico 0 N, g i + g N := by
    rw [Finset.range_eq_Ico, Finset.sum_Ico_succ_top (Nat.zero_le _)]
  set m := ⌊p⌋₊
  have hmp : (m : ℝ) ≤ p := Nat.floor_le hp
  have hpm : p < (m : ℝ) + 1 := Nat.lt_floor_add_one p
  rcases le_or_gt N m with hNm | hNm
  · -- monotone on all of `[0, N]`
    have hmon : MonotoneOn g (Icc ((0 : ℕ) : ℝ) ((N : ℕ) : ℝ)) :=
      hmono.mono (Icc_subset_Icc (by simp) ((Nat.cast_le.2 hNm).trans hmp))
    have a1 := hmon.sum_le_integral_Ico (Nat.zero_le N)
    have a2 := hmon.integral_le_sum_Ico (Nat.zero_le N)
    have a3 := sum_Ico_shift g (Nat.zero_le N)
    simp only [Nat.cast_zero] at a1 a2 a3
    have gN := hM N ⟨hN0, le_rfl⟩
    have g0 := h0 0 ⟨le_rfl, hN0⟩
    rw [hrange, abs_le]; constructor <;> linarith
  · -- split at `m` and `m + 1`
    have hm1N : m + 1 ≤ N := hNm
    have hmon : MonotoneOn g (Icc ((0 : ℕ) : ℝ) ((m : ℕ) : ℝ)) :=
      hmono.mono (Icc_subset_Icc (by simp) hmp)
    have hant : AntitoneOn g (Icc ((m + 1 : ℕ) : ℝ) ((N : ℕ) : ℝ)) :=
      hanti.mono (fun x hx => by
        have := hx.1; push_cast at this; exact (show p ≤ x by linarith))
    have a1 := hmon.sum_le_integral_Ico (Nat.zero_le m)
    have a2 := hmon.integral_le_sum_Ico (Nat.zero_le m)
    have a3 := sum_Ico_shift g (Nat.zero_le m)
    have b1 := hant.integral_le_sum_Ico hm1N
    have b2 := hant.sum_le_integral_Ico hm1N
    have b3 := sum_Ico_shift g hm1N
    simp only [Nat.cast_zero] at a1 a2 a3
    push_cast at b1 b2 b3
    have hmN : (m : ℝ) + 1 ≤ N := by exact_mod_cast hm1N
    have hi1 : IntervalIntegrable g volume 0 m := by
      apply hint.mono_set
      rw [uIcc_of_le (Nat.cast_nonneg m), uIcc_of_le hN0]
      exact Icc_subset_Icc le_rfl (by linarith)
    have hi2 : IntervalIntegrable g volume m (m + 1) := by
      apply hint.mono_set
      rw [uIcc_of_le (by linarith), uIcc_of_le hN0]
      exact Icc_subset_Icc (Nat.cast_nonneg m) hmN
    have hi3 : IntervalIntegrable g volume (m + 1) N := by
      apply hint.mono_set
      rw [uIcc_of_le hmN, uIcc_of_le hN0]
      exact Icc_subset_Icc (by positivity) le_rfl
    have hsplit : ∫ x in (0 : ℝ)..N, g x =
        (∫ x in (0 : ℝ)..m, g x) + (∫ x in (m : ℝ)..m + 1, g x) + ∫ x in (m + 1 : ℝ)..N, g x := by
      rw [intervalIntegral.integral_add_adjacent_intervals hi1 hi2,
        intervalIntegral.integral_add_adjacent_intervals (hi1.trans hi2) hi3]
    have hmid0 : 0 ≤ ∫ x in (m : ℝ)..m + 1, g x :=
      intervalIntegral.integral_nonneg (by linarith) (fun x hx =>
        h0 x ⟨(Nat.cast_nonneg m).trans hx.1, hx.2.trans hmN⟩)
    have hmidM : ∫ x in (m : ℝ)..m + 1, g x ≤ M := by
      have := intervalIntegral.integral_mono_on (by linarith) hi2 intervalIntegrable_const
        (fun x hx => hM x ⟨(Nat.cast_nonneg m).trans hx.1, hx.2.trans hmN⟩)
      simpa using this
    have hsumsplit : ∑ i ∈ Finset.Ico 0 N, g i =
        ∑ i ∈ Finset.Ico 0 m, g i + g m + ∑ i ∈ Finset.Ico (m + 1) N, g i := by
      rw [← Finset.sum_Ico_consecutive _ (Nat.zero_le m) (show m ≤ N by omega),
        Finset.sum_eq_sum_Ico_succ_bot (show m < N by omega)]
      ring
    have gm := hM m ⟨Nat.cast_nonneg m, by linarith⟩
    have gm1 := hM (m + 1) ⟨by positivity, hmN⟩
    have gN := h0 N ⟨hN0, le_rfl⟩
    have gN' := hM N ⟨hN0, le_rfl⟩
    have g0 := h0 0 ⟨le_rfl, hN0⟩
    rw [hrange, hsumsplit, hsplit, abs_le]
    constructor <;> linarith

/-! ### Even sums over `[-N, N]` -/

lemma sum_Icc_even (f : ℤ → ℝ) (hf : ∀ t, f (-t) = f t) (N : ℕ) :
    ∑ t ∈ Finset.Icc (-(N : ℤ)) N, f t = 2 * ∑ i ∈ Finset.range (N + 1), f i - f 0 := by
  induction N with
  | zero => simp; ring
  | succ N ih =>
    have e : Finset.Icc (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ) =
        insert (-((N : ℤ) + 1)) (insert ((N : ℤ) + 1) (Finset.Icc (-(N : ℤ)) N)) := by
      ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; push_cast; omega
    rw [e, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp), ih,
      Finset.sum_range_succ _ (N + 1), hf]
    push_cast; ring

namespace QParams

variable (P : QParams)

/-- The truncated weight `F_R(s, t) = 1[Q ≤ R⁴] Q^{-1/2}`. -/
noncomputable def F (R s t : ℝ) : ℝ := if P.Q s t ≤ R ^ 4 then 1 / Real.sqrt (P.Q s t) else 0

lemma F_nonneg (R s t : ℝ) : 0 ≤ P.F R s t := by
  unfold F; split_ifs <;> positivity

lemma F_le_inv_sqrt (R s t : ℝ) : P.F R s t ≤ 1 / Real.sqrt (P.Q s t) := by
  unfold F; split_ifs <;> [exact le_rfl; positivity]

lemma F_eq_zero {R s t : ℝ} (h : R ^ 4 < P.Q s t) : P.F R s t = 0 := by
  unfold F; rw [if_neg (not_le.2 h)]

lemma F_neg_right (R s t : ℝ) : P.F R s (-t) = P.F R s t := by
  unfold F; rw [Q_neg_right]

lemma F_neg_left (R s t : ℝ) : P.F R (-s) t = P.F R s t := by
  unfold F; rw [Q_neg_left]

lemma F_antitone_of_Q {R q₁ q₂ : ℝ} (h₁ : 0 < q₁) (h : q₁ ≤ q₂) :
    (if q₂ ≤ R ^ 4 then 1 / Real.sqrt q₂ else 0) ≤ (if q₁ ≤ R ^ 4 then 1 / Real.sqrt q₁ else 0) := by
  split_ifs with h2 h1
  · exact one_div_le_one_div_of_le (Real.sqrt_pos.2 h₁) (Real.sqrt_le_sqrt h)
  · exact absurd (h.trans h2) h1
  · positivity
  · exact le_rfl

lemma F_le_of_lower {c : ℝ} (hc0 : 0 < c) (hc : ∀ s t : ℝ, c * (s ^ 2 + t ^ 2) ^ 2 ≤ P.Q s t)
    {s : ℝ} (hs : s ≠ 0) (R t : ℝ) : P.F R s t ≤ 1 / (Real.sqrt c * s ^ 2) := by
  refine (P.F_le_inv_sqrt R s t).trans (one_div_le_one_div_of_le (by positivity) ?_)
  have h1 : c * (s ^ 2) ^ 2 ≤ P.Q s t :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg s) (by nlinarith [sq_nonneg t]) 2)
      hc0.le).trans (hc s t)
  calc Real.sqrt c * s ^ 2 = Real.sqrt (c * (s ^ 2) ^ 2) := by
        rw [Real.sqrt_mul hc0.le, Real.sqrt_sq (sq_nonneg s)]
    _ ≤ _ := Real.sqrt_le_sqrt h1

lemma measurable_F (R s : ℝ) : Measurable fun t => P.F R s t := by
  unfold F
  refine Measurable.ite ?_ ?_ measurable_const
  · exact measurableSet_le (by unfold Q; fun_prop) measurable_const
  · unfold Q; fun_prop

lemma integrable_F {R s : ℝ} {N : ℝ} (hN : ∀ t : ℝ, N ≤ |t| → R ^ 4 < P.Q s t) (M : ℝ)
    (hM : ∀ t, P.F R s t ≤ M) : Integrable fun t => P.F R s t := by
  have hsupp : Function.support (fun t => P.F R s t) ⊆ Icc (-N) N := by
    intro t ht
    by_contra h
    apply ht
    apply P.F_eq_zero
    apply hN
    rw [mem_Icc, not_and_or, not_le, not_le] at h
    rcases h with h | h
    · exact (show N ≤ -t by linarith).trans (neg_le_abs t)
    · exact h.le.trans (le_abs_self t)
  rw [← integrableOn_iff_integrable_of_support_subset hsupp]
  refine Measure.integrableOn_of_bounded (M := M) (by simp)
    (P.measurable_F R s).aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (P.F_nonneg R s t)]
  exact hM t

/-- **Inner sum**: for `s ≠ 0`, the sum over `t` of `F_R(s, t)` is its integral up to
`O(1/s²)`. -/
theorem inner_sum {c : ℝ} (hc0 : 0 < c) (hc : ∀ s t : ℝ, c * (s ^ 2 + t ^ 2) ^ 2 ≤ P.Q s t)
    {s : ℝ} (hs : s ≠ 0) (R : ℝ) (N : ℕ) (hN : ∀ t : ℝ, (N : ℝ) ≤ |t| → R ^ 4 < P.Q s t) :
    |∑ t ∈ Finset.Icc (-(N : ℤ)) N, P.F R s t - ∫ t, P.F R s t| ≤
      5 * (1 / (Real.sqrt c * s ^ 2)) := by
  set M := 1 / (Real.sqrt c * s ^ 2)
  have hM : ∀ t, P.F R s t ≤ M := P.F_le_of_lower hc0 hc hs R
  have hint := P.integrable_F hN M hM
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  -- the integral
  have hI : ∫ t, P.F R s t = 2 * ∫ t in (0 : ℝ)..N, P.F R s t := by
    have h1 : ∫ t, P.F R s t = ∫ t in Ioc (-(N : ℝ)) N, P.F R s t := by
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro t ht
      apply P.F_eq_zero
      apply hN
      rw [mem_Ioc, not_and_or, not_lt, not_le] at ht
      rcases ht with h | h
      · exact (show (N : ℝ) ≤ -t by linarith).trans (neg_le_abs t)
      · exact h.le.trans (le_abs_self t)
    rw [h1, ← intervalIntegral.integral_of_le (by linarith),
      ← intervalIntegral.integral_add_adjacent_intervals (b := 0) hint.intervalIntegrable
        hint.intervalIntegrable]
    have h2 : ∫ t in (-(N : ℝ))..0, P.F R s t = ∫ t in (0 : ℝ)..N, P.F R s t := by
      have := intervalIntegral.integral_comp_neg (a := 0) (b := (N : ℝ)) (fun t => P.F R s t)
      simp only [neg_zero, P.F_neg_right] at this
      exact this.symm
    rw [h2]; ring
  -- the sum
  have hS : ∑ t ∈ Finset.Icc (-(N : ℤ)) N, P.F R s t =
      2 * ∑ i ∈ Finset.range (N + 1), P.F R s (i : ℝ) - P.F R s 0 := by
    have := sum_Icc_even (fun t : ℤ => P.F R s t) (fun t => by
      simp only [Int.cast_neg, P.F_neg_right]) N
    simpa using this
  -- unimodality
  obtain ⟨p, hp0, hQa, hQm⟩ := P.Q_shape s
  have hQpos : ∀ t, 0 < P.Q s t := fun t => P.Q_pos (Or.inl hs)
  have hmono : MonotoneOn (fun t => P.F R s t) (Icc 0 p) := by
    intro t₁ h₁ t₂ h₂ h12
    exact F_antitone_of_Q (hQpos t₂) (hQa h₁ h₂ h12)
  have hanti : AntitoneOn (fun t => P.F R s t) (Ici p) := by
    intro t₁ h₁ t₂ h₂ h12
    exact F_antitone_of_Q (hQpos t₁) (hQm h₁ h₂ h12)
  have hu := unimodal_sum_integral hp0 hmono hanti (fun x _ => P.F_nonneg R s x)
    (fun x _ => hM x) hint.intervalIntegrable (N := N)
  have hF0 := P.F_nonneg R s 0
  have hF0' := hM 0
  rw [hS, hI]
  rw [abs_le] at hu ⊢
  constructor <;> linarith [hu.1, hu.2]

/-! ### Homogeneity and the profile `Φ` -/

/-- The lower constant `c` with `Q(s,t) ≥ c (s² + t²)²`. -/
noncomputable def cL : ℝ := Classical.choose P.exists_Q_lower

lemma cL_pos : 0 < P.cL := (Classical.choose_spec P.exists_Q_lower).1

lemma Q_lower (s t : ℝ) : P.cL * (s ^ 2 + t ^ 2) ^ 2 ≤ P.Q s t :=
  (Classical.choose_spec P.exists_Q_lower).2 s t

/-- `Φ(v) = ∫ F_v(1, u) du`. -/
noncomputable def Phi (v : ℝ) : ℝ := ∫ u, P.F v 1 u

/-- `c∞ = ∫ Q(1,u)^{-1/2} du`. -/
noncomputable def cInf : ℝ := ∫ u, 1 / Real.sqrt (P.Q 1 u)

lemma Q_one_scale (s u : ℝ) : P.Q s (|s| * u) = s ^ 4 * P.Q 1 u := by
  unfold Q
  have : |s| ^ 2 = s ^ 2 := sq_abs s
  have e : (|s| * u) ^ 2 = s ^ 2 * u ^ 2 := by rw [mul_pow, this]
  rw [e]; ring

lemma F_scale {s : ℝ} (hs : s ≠ 0) (R u : ℝ) :
    P.F R s (|s| * u) = (1 / s ^ 2) * P.F (R / |s|) 1 u := by
  have has : 0 < |s| := abs_pos.2 hs
  unfold F
  rw [P.Q_one_scale]
  have e4 : (R / |s|) ^ 4 = R ^ 4 / s ^ 4 := by
    rw [div_pow, show |s| ^ 4 = s ^ 4 by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_abs,
      ← pow_mul]]
  have hs4 : 0 < s ^ 4 := by positivity
  rw [e4]
  by_cases h : P.Q 1 u ≤ R ^ 4 / s ^ 4
  · rw [if_pos h, if_pos (by rw [le_div_iff₀ hs4] at h; linarith),
      Real.sqrt_mul hs4.le, show s ^ 4 = (s ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg s)]
    have : 0 < s ^ 2 := by positivity
    field_simp
  · rw [if_neg h, if_neg (by rw [le_div_iff₀ hs4] at h; linarith), mul_zero]

/-- **Homogeneity**: `∫ F_R(s,t) dt = Φ(R/|s|)/|s|`. -/
lemma integral_F_eq {s : ℝ} (hs : s ≠ 0) (R : ℝ) :
    ∫ t, P.F R s t = P.Phi (R / |s|) / |s| := by
  have has : 0 < |s| := abs_pos.2 hs
  have := Measure.integral_comp_mul_left (fun t => P.F R s t) |s|
  simp only [P.F_scale hs, integral_const_mul] at this
  unfold Phi
  rw [abs_inv, abs_of_pos has, smul_eq_mul] at this
  have hs2 : s ^ 2 = |s| ^ 2 := (sq_abs s).symm
  rw [hs2] at this
  field_simp at this ⊢
  linarith

lemma sqrt_Q_one_lower (u : ℝ) : Real.sqrt P.cL * (1 + u ^ 2) ≤ Real.sqrt (P.Q 1 u) := by
  have h := P.Q_lower 1 u
  rw [one_pow] at h
  calc Real.sqrt P.cL * (1 + u ^ 2) = Real.sqrt (P.cL * (1 + u ^ 2) ^ 2) := by
        rw [Real.sqrt_mul P.cL_pos.le, Real.sqrt_sq (by positivity)]
    _ ≤ _ := Real.sqrt_le_sqrt h

lemma inv_sqrt_Q_one_le (u : ℝ) :
    1 / Real.sqrt (P.Q 1 u) ≤ (1 / Real.sqrt P.cL) * (1 + u ^ 2)⁻¹ := by
  have := P.sqrt_Q_one_lower u
  have h1 : 0 < Real.sqrt P.cL := Real.sqrt_pos.2 P.cL_pos
  calc 1 / Real.sqrt (P.Q 1 u) ≤ 1 / (Real.sqrt P.cL * (1 + u ^ 2)) :=
        one_div_le_one_div_of_le (by positivity) this
    _ = _ := by field_simp

lemma integrable_inv_sqrt_Q : Integrable fun u => 1 / Real.sqrt (P.Q 1 u) := by
  refine (integrable_inv_one_add_sq.const_mul (1 / Real.sqrt P.cL)).mono' ?_ ?_
  · exact (by unfold Q; fun_prop : Measurable fun u => 1 / Real.sqrt (P.Q 1 u)).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun u => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact P.inv_sqrt_Q_one_le u

lemma integrable_F_one (v : ℝ) : Integrable fun u => P.F v 1 u := by
  refine P.integrable_inv_sqrt_Q.mono' (P.measurable_F v 1).aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun u => by
    rw [Real.norm_eq_abs, abs_of_nonneg (P.F_nonneg _ _ _)]; exact P.F_le_inv_sqrt v 1 u

lemma Phi_nonneg (v : ℝ) : 0 ≤ P.Phi v := integral_nonneg fun u => P.F_nonneg v 1 u

lemma Phi_le (v : ℝ) : P.Phi v ≤ P.cInf :=
  integral_mono (P.integrable_F_one v) P.integrable_inv_sqrt_Q fun u => P.F_le_inv_sqrt v 1 u

lemma cInf_nonneg : 0 ≤ P.cInf := (P.Phi_nonneg 0).trans (P.Phi_le 0)

lemma Phi_eq_zero {v : ℝ} (hv : v ^ 4 < P.cL) : P.Phi v = 0 := by
  unfold Phi
  have : (fun u => P.F v 1 u) = fun _ => 0 := by
    funext u
    apply P.F_eq_zero
    have := P.Q_lower 1 u
    have h1 : P.cL ≤ P.cL * (1 ^ 2 + u ^ 2) ^ 2 := by
      have := P.cL_pos
      nlinarith [sq_nonneg u, sq_nonneg (u ^ 2), sq_nonneg (1 + u ^ 2)]
    linarith
  rw [this, integral_zero]

end QParams

/-- `∫ min(A, B/(1+u²)) du ≤ 4 √(AB)`. -/
lemma integral_min_le {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    ∫ u, min A (B * (1 + u ^ 2)⁻¹) ≤ 4 * Real.sqrt (A * B) := by
  set T := Real.sqrt (B / A)
  have hT : 0 < T := Real.sqrt_pos.2 (div_pos hB hA)
  set f := fun u : ℝ => min A (B * (1 + u ^ 2)⁻¹)
  have hg : Integrable fun u : ℝ => B * (1 + u ^ 2)⁻¹ := integrable_inv_one_add_sq.const_mul B
  have hf : Integrable f := hg.mono' (by fun_prop) (Filter.Eventually.of_forall fun u => by
    rw [Real.norm_eq_abs, abs_of_nonneg (le_min hA.le (by positivity))]; exact min_le_right _ _)
  have hmeas : MeasurableSet (Icc (-T) T) := measurableSet_Icc
  rw [← integral_add_compl hmeas hf]
  have h1 : ∫ u in Icc (-T) T, f u ≤ 2 * T * A := by
    have := setIntegral_mono_on hf.integrableOn (integrableOn_const (by simp)) hmeas
      (fun u _ => min_le_left A (B * (1 + u ^ 2)⁻¹))
    refine this.trans (le_of_eq ?_)
    rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]
    ring
  have h2 : ∫ u in (Icc (-T) T)ᶜ, f u ≤ B * (2 / T) := by
    have := setIntegral_mono_on hf.integrableOn hg.integrableOn hmeas.compl
      (fun u _ => min_le_right A (B * (1 + u ^ 2)⁻¹))
    refine this.trans ?_
    have e := integral_add_compl hmeas hg
    have eI : ∫ u in Icc (-T) T, B * (1 + u ^ 2)⁻¹ = B * (2 * Real.arctan T) := by
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
        intervalIntegral.integral_const_mul]
      have := integral_inv_one_add_sq (a := -T) (b := T)
      rw [this, Real.arctan_neg]; ring
    have eU : ∫ u, B * (1 + u ^ 2)⁻¹ = B * Real.pi := by
      rw [integral_const_mul, integral_univ_inv_one_add_sq]
    have harc : Real.pi - 2 * Real.arctan T ≤ 2 / T := by
      have := Real.arctan_inv_of_pos hT
      have h3 := Real.arctan_le_self (inv_nonneg.2 hT.le)
      rw [div_eq_mul_inv]; linarith
    nlinarith
  have hAT : T * A = Real.sqrt (A * B) := by
    rw [show A * B = (B / A) * A ^ 2 by field_simp, Real.sqrt_mul (by positivity),
      Real.sqrt_sq hA.le]
  have hBT : B * (2 / T) = 2 * Real.sqrt (A * B) := by
    rw [← hAT]; field_simp
    rw [Real.sq_sqrt (by positivity)]; field_simp
  linarith

namespace QParams

variable (P : QParams)

/-- Tail of the profile: `c∞ - Φ(v) ≤ K/v`. -/
noncomputable def KT : ℝ := 4 * Real.sqrt (1 / Real.sqrt P.cL)

lemma KT_nonneg : 0 ≤ P.KT := by unfold KT; positivity

lemma cInf_sub_Phi_le {v : ℝ} (hv : 0 < v) : P.cInf - P.Phi v ≤ P.KT / v := by
  have hc := Real.sqrt_pos.2 P.cL_pos
  unfold cInf Phi
  rw [← integral_sub P.integrable_inv_sqrt_Q (P.integrable_F_one v)]
  have hpt : ∀ u, 1 / Real.sqrt (P.Q 1 u) - P.F v 1 u ≤
      min (1 / v ^ 2) ((1 / Real.sqrt P.cL) * (1 + u ^ 2)⁻¹) := by
    intro u
    have hQ := P.Q_pos (s := 1) (t := u) (Or.inl one_ne_zero)
    unfold F
    split_ifs with h
    · rw [sub_self]; positivity
    · rw [sub_zero]
      refine le_min ?_ (P.inv_sqrt_Q_one_le u)
      apply one_div_le_one_div_of_le (by positivity)
      rw [show v ^ 2 = Real.sqrt (v ^ 4) by
        rw [show v ^ 4 = (v ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]]
      exact Real.sqrt_le_sqrt (not_le.1 h).le
  have hint : Integrable fun u => min (1 / v ^ 2) ((1 / Real.sqrt P.cL) * (1 + u ^ 2)⁻¹) := by
    refine (integrable_inv_one_add_sq.const_mul (1 / Real.sqrt P.cL)).mono' (by fun_prop) ?_
    exact Filter.Eventually.of_forall fun u => by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min (by positivity) (by positivity))]
      exact min_le_right _ _
  refine (integral_mono (P.integrable_inv_sqrt_Q.sub (P.integrable_F_one v)) hint hpt).trans ?_
  refine (integral_min_le (by positivity) (by positivity)).trans (le_of_eq ?_)
  unfold KT
  rw [show 1 / v ^ 2 * (1 / Real.sqrt P.cL) = (1 / Real.sqrt P.cL) * (1 / v) ^ 2 by ring,
    Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  ring

end QParams

/-! ### Harmonic sums -/

/-- Real harmonic numbers. -/
noncomputable def harmR (n : ℕ) : ℝ := ∑ i ∈ Finset.Ioc 0 n, (i : ℝ)⁻¹

lemma harmR_eq (n : ℕ) : harmR n = (harmonic n : ℝ) := by
  rw [harmonic_eq_sum_Icc]; push_cast; unfold harmR
  congr 1

lemma log_le_harmR (n : ℕ) : Real.log (n + 1) ≤ harmR n := by
  rw [harmR_eq]; have := log_add_one_le_harmonic n; push_cast at this; exact this

lemma harmR_le (n : ℕ) : harmR n ≤ 1 + Real.log n := by
  rw [harmR_eq]; exact harmonic_le_one_add_log n

lemma harmR_nonneg (n : ℕ) : 0 ≤ harmR n := by
  unfold harmR; exact Finset.sum_nonneg fun i _ => by positivity

lemma harmR_sub_le {n m : ℕ} (hnm : n ≤ m) :
    ∑ i ∈ Finset.Ioc n m, (i : ℝ)⁻¹ = harmR m - harmR n := by
  unfold harmR
  rw [← Finset.sum_Ioc_consecutive _ (Nat.zero_le n) hnm]; ring

/-- **Harmonic comparison**: `∑_{j ≤ J} Φ(R/j)/j = c log⁺ R + O(1)`. -/
theorem harmonic_phi {Φ : ℝ → ℝ} {c K v₀ : ℝ} (hv₀ : 0 < v₀) (hv₀1 : v₀ ≤ 1) (hK : 0 ≤ K)
    (hc : 0 ≤ c) (h0 : ∀ v, 0 ≤ Φ v) (hle : ∀ v, Φ v ≤ c) (hlow : ∀ v, 0 < v → c - K / v ≤ Φ v)
    (hzero : ∀ v, 0 < v → v < v₀ → Φ v = 0) {R : ℝ} (hR : 0 < R) (J : ℕ) (hJ : R ≤ J) :
    |∑ j ∈ Finset.Ioc 0 J, Φ (R / j) / j - c * max (Real.log R) 0| ≤
      c * (2 + Real.log (1 / v₀)) + K := by
  set n := ⌊R⌋₊
  set m := ⌊R / v₀⌋₊
  have hnR : (n : ℝ) ≤ R := Nat.floor_le hR.le
  have hRn : R < n + 1 := Nat.lt_floor_add_one R
  have hnJ : n ≤ J := by exact_mod_cast hnR.trans hJ
  have hRv : R ≤ R / v₀ := by rw [le_div_iff₀ hv₀]; nlinarith
  have hnm : n ≤ m := Nat.floor_le_floor hRv
  have hlog1 : 0 ≤ Real.log (1 / v₀) := Real.log_nonneg (by rw [le_div_iff₀ hv₀]; linarith)
  rw [← Finset.sum_Ioc_consecutive _ (Nat.zero_le n) hnJ]
  -- first part
  have hS1u : ∑ j ∈ Finset.Ioc 0 n, Φ (R / j) / j ≤ c * harmR n := by
    unfold harmR; rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro j hj
    rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_right (hle _) (by positivity)
  have hS1l : c * harmR n - K ≤ ∑ j ∈ Finset.Ioc 0 n, Φ (R / j) / j := by
    have : ∀ j ∈ Finset.Ioc 0 n, c * (j : ℝ)⁻¹ - K / R ≤ Φ (R / j) / j := by
      intro j hj
      rw [Finset.mem_Ioc] at hj
      have hj0 : (0 : ℝ) < j := by exact_mod_cast hj.1
      have := hlow (R / j) (by positivity)
      rw [div_div_eq_mul_div] at this
      rw [le_div_iff₀ hj0]
      have e : (c * (j : ℝ)⁻¹ - K / R) * j = c - K * j / R := by field_simp
      rw [e]; linarith
    have hsum := Finset.sum_le_sum this
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Ioc,
      nsmul_eq_mul] at hsum
    unfold harmR
    have : (n - 0 : ℕ) * (K / R) ≤ K := by
      rw [Nat.sub_zero, ← mul_div_assoc, div_le_iff₀ hR]; nlinarith
    linarith
  -- second part
  have hS2l : 0 ≤ ∑ j ∈ Finset.Ioc n J, Φ (R / j) / j :=
    Finset.sum_nonneg fun j _ => div_nonneg (h0 _) (Nat.cast_nonneg _)
  have hS2u : ∑ j ∈ Finset.Ioc n J, Φ (R / j) / j ≤ c * (harmR m - harmR n) := by
    have hpt : ∀ j ∈ Finset.Ioc n J, Φ (R / j) / j ≤ if j ≤ m then c * (j : ℝ)⁻¹ else 0 := by
      intro j hj
      rw [Finset.mem_Ioc] at hj
      have hj0 : (0 : ℝ) < j := by exact_mod_cast (Nat.zero_le n).trans_lt hj.1
      split_ifs with hjm
      · rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_right (hle _) (by positivity)
      · have hlt : R / v₀ < j := by
          have := Nat.lt_floor_add_one (R / v₀)
          have : (m : ℝ) + 1 ≤ j := by exact_mod_cast (not_le.1 hjm)
          linarith
        have hlt' : R / j < v₀ := by
          rw [div_lt_iff₀ hj0]; rw [div_lt_iff₀ hv₀] at hlt; linarith
        rw [hzero (R / j) (by positivity) hlt', zero_div]
    refine (Finset.sum_le_sum hpt).trans ?_
    rw [← Finset.sum_filter, ← harmR_sub_le hnm, Finset.mul_sum]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_Ioc] at hj ⊢
      omega
    · intro j _ _; positivity
  -- harmonic number versus logarithm
  have hHlog : |harmR n - max (Real.log R) 0| ≤ 1 := by
    rcases Nat.eq_zero_or_pos n with hn0 | hn0
    · have hR1 : R < 1 := by rw [hn0] at hRn; simpa using hRn
      rw [hn0, max_eq_right (Real.log_nonpos hR.le hR1.le)]
      simp [harmR]
    · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn0
      rw [max_eq_left (Real.log_nonneg (hn1.trans hnR))]
      have a1 := log_le_harmR n
      have a2 := harmR_le n
      have a3 : Real.log n ≤ Real.log R := Real.log_le_log (by linarith) hnR
      have a4 : Real.log R ≤ Real.log (n + 1) := Real.log_le_log hR hRn.le
      rw [abs_le]; constructor <;> linarith
  have hHm : harmR m - harmR n ≤ 1 + Real.log (1 / v₀) := by
    rcases Nat.eq_zero_or_pos m with hm0 | hm0
    · have : n = 0 := by omega
      have h00 : harmR 0 = 0 := by simp [harmR]
      rw [hm0, this, h00]; linarith
    · have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm0
      have b1 := harmR_le m
      have b2 : Real.log m ≤ Real.log (R / v₀) := Real.log_le_log (by linarith)
        (Nat.floor_le (by positivity))
      rcases Nat.eq_zero_or_pos n with hn0 | hn0
      · have hR1 : R < 1 := by rw [hn0] at hRn; simpa using hRn
        have b3 : Real.log (R / v₀) ≤ Real.log (1 / v₀) :=
          Real.log_le_log (by positivity) (div_le_div_of_nonneg_right hR1.le hv₀.le)
        have h00 : harmR 0 = 0 := by simp [harmR]
        rw [hn0, h00]
        linarith
      · have b3 := log_le_harmR n
        have b4 : Real.log (R / v₀) ≤ Real.log (n + 1) + Real.log (1 / v₀) := by
          rw [← Real.log_mul (by positivity) (by positivity)]
          apply Real.log_le_log (by positivity)
          rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_right hRn.le (by positivity)
        linarith
  rw [abs_le] at hHlog ⊢
  constructor
  · nlinarith [hHlog.1, hHlog.2]
  · nlinarith [hHlog.1, hHlog.2]

lemma sum_Ioc_zero_eq (f : ℕ → ℝ) (M : ℕ) :
    ∑ i ∈ Finset.Ioc 0 M, f i = ∑ i ∈ Finset.range M, f (i + 1) := by
  induction M with
  | zero => simp
  | succ M ih => rw [Finset.sum_Ioc_succ_top (Nat.zero_le M), ih, Finset.sum_range_succ]

lemma sum_inv_sq_le (N : ℕ) : ∑ i ∈ Finset.Ioc 0 N, ((i : ℝ) ^ 2)⁻¹ ≤ 2 := by
  have h := sum_Ioo_inv_sq_le (α := ℝ) 0 (N + 1)
  have e : Finset.Ioo 0 (N + 1) = Finset.Ioc 0 N := by
    ext i; simp only [Finset.mem_Ioo, Finset.mem_Ioc]; omega
  rw [e] at h; simpa using h

namespace QParams

variable (P : QParams)

lemma F_le_of_t {t : ℝ} (ht : t ≠ 0) (R s : ℝ) : P.F R s t ≤ 1 / (Real.sqrt P.cL * t ^ 2) := by
  refine (P.F_le_inv_sqrt R s t).trans (one_div_le_one_div_of_le (by
    have := Real.sqrt_pos.2 P.cL_pos; positivity) ?_)
  have h1 : P.cL * (t ^ 2) ^ 2 ≤ P.Q s t :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg t) (by nlinarith [sq_nonneg s]) 2)
      P.cL_pos.le).trans (P.Q_lower s t)
  calc Real.sqrt P.cL * t ^ 2 = Real.sqrt (P.cL * (t ^ 2) ^ 2) := by
        rw [Real.sqrt_mul P.cL_pos.le, Real.sqrt_sq (sq_nonneg t)]
    _ ≤ _ := Real.sqrt_le_sqrt h1

/-- The truncated lattice sum over `kℤ × ℤ` (indexed by `s = k j`). -/
noncomputable def LS (k : ℕ) (R : ℝ) (M N : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc (-(M : ℤ)) M, ∑ t ∈ Finset.Icc (-(N : ℤ)) N,
    if j = 0 ∧ t = 0 then 0 else P.F R (k * j) t

/-- `v₀ = min(1, c^{1/4})`. -/
noncomputable def v0 : ℝ := min 1 (Real.sqrt (Real.sqrt P.cL))

lemma v0_pos : 0 < P.v0 := lt_min one_pos (Real.sqrt_pos.2 (Real.sqrt_pos.2 P.cL_pos))

lemma Phi_eq_zero_of_lt {v : ℝ} (hv : 0 < v) (hvv : v < P.v0) : P.Phi v = 0 := by
  apply P.Phi_eq_zero
  have h1 : v < Real.sqrt (Real.sqrt P.cL) := hvv.trans_le (min_le_right _ _)
  have h2 : v ^ 2 < Real.sqrt P.cL := by
    have := pow_lt_pow_left₀ h1 hv.le (two_ne_zero)
    rwa [Real.sq_sqrt (Real.sqrt_nonneg _)] at this
  have h3 := pow_lt_pow_left₀ h2 (by positivity) (two_ne_zero)
  rw [Real.sq_sqrt P.cL_pos.le, ← pow_mul] at h3
  exact h3

/-- The constant of the lattice-sum estimate. -/
noncomputable def CLS : ℝ :=
  24 / Real.sqrt P.cL + 2 * (P.cInf * (2 + Real.log (1 / P.v0)) + P.KT) + 2 * P.cInf

/-- **Lattice sum**: `L_k(R) = (2 c∞/k) log⁺ R + O(1)`, uniformly in `k ≥ 1`. -/
theorem LS_estimate {k : ℕ} (hk : 1 ≤ k) {R : ℝ} (hR : 0 < R) {M N : ℕ} (hM : R ≤ M)
    (hN : R ^ 4 < P.cL * (N : ℝ) ^ 4) :
    |P.LS k R M N - 2 * P.cInf / k * max (Real.log R) 0| ≤ P.CLS := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hcs := Real.sqrt_pos.2 P.cL_pos
  set g : ℤ → ℝ := fun j => ∑ t ∈ Finset.Icc (-(N : ℤ)) N,
    if j = 0 ∧ t = 0 then 0 else P.F R (k * j) t
  have hg_even : ∀ j, g (-j) = g j := by
    intro j; simp only [g, neg_eq_zero, Int.cast_neg, mul_neg, P.F_neg_left]
  have hLS : P.LS k R M N = g 0 + 2 * ∑ j ∈ Finset.Ioc 0 M, g j := by
    unfold LS
    rw [sum_Icc_even g hg_even M, Finset.sum_range_succ', sum_Ioc_zero_eq (fun j => g j)]
    push_cast; ring
  -- the row `j = 0`
  have hg0 : 0 ≤ g 0 ∧ g 0 ≤ 4 / Real.sqrt P.cL := by
    set f : ℤ → ℝ := fun t => if t = 0 then 0 else P.F R 0 t
    have hgf : g 0 = ∑ t ∈ Finset.Icc (-(N : ℤ)) N, f t := by
      simp only [g, f, true_and, Int.cast_zero, mul_zero]
    have hf_even : ∀ t, f (-t) = f t := by
      intro t; simp only [f, neg_eq_zero, Int.cast_neg, P.F_neg_right]
    have hf0 : f 0 = 0 := by simp [f]
    have hfn : ∀ t, 0 ≤ f t := fun t => by
      simp only [f]; split_ifs
      · exact le_rfl
      · exact P.F_nonneg _ _ _
    have hsum : ∑ i ∈ Finset.range (N + 1), f i = ∑ i ∈ Finset.Ioc 0 N, f i := by
      rw [Finset.sum_range_succ', sum_Ioc_zero_eq (fun i => f i)]
      push_cast; rw [hf0, add_zero]
    have hbd : ∑ i ∈ Finset.Ioc 0 N, f i ≤ 2 / Real.sqrt P.cL := by
      calc ∑ i ∈ Finset.Ioc 0 N, f i ≤ ∑ i ∈ Finset.Ioc 0 N, 1 / Real.sqrt P.cL * ((i : ℝ) ^ 2)⁻¹ := by
            apply Finset.sum_le_sum; intro i hi
            rw [Finset.mem_Ioc] at hi
            have hi0 : (i : ℤ) ≠ 0 := by exact_mod_cast hi.1.ne'
            simp only [f, if_neg hi0]
            have := P.F_le_of_t (t := ((i : ℤ) : ℝ)) (by exact_mod_cast hi0) R 0
            refine this.trans (le_of_eq ?_)
            push_cast; field_simp
        _ = 1 / Real.sqrt P.cL * ∑ i ∈ Finset.Ioc 0 N, ((i : ℝ) ^ 2)⁻¹ := by rw [Finset.mul_sum]
        _ ≤ 1 / Real.sqrt P.cL * 2 := by gcongr; exact sum_inv_sq_le N
        _ = _ := by ring
    have hnn : 0 ≤ ∑ i ∈ Finset.Ioc 0 N, f i := Finset.sum_nonneg fun i _ => hfn i
    rw [hgf, sum_Icc_even f hf_even N, hf0, hsum]
    have : 4 / Real.sqrt P.cL = 2 * (2 / Real.sqrt P.cL) := by ring
    constructor <;> linarith
  -- the rows `j ≥ 1`
  set E : ℕ → ℝ := fun j => g j - P.Phi (R / k / j) / (k * j)
  have hE : ∀ j ∈ Finset.Ioc 0 M, |E j| ≤ 5 / Real.sqrt P.cL * ((j : ℝ) ^ 2)⁻¹ := by
    intro j hj
    rw [Finset.mem_Ioc] at hj
    have hj0 : (0 : ℝ) < j := by exact_mod_cast hj.1
    have hs : (k : ℝ) * ((j : ℤ) : ℝ) ≠ 0 := by push_cast; positivity
    have hgj : g j = ∑ t ∈ Finset.Icc (-(N : ℤ)) N, P.F R (k * ((j : ℤ) : ℝ)) t := by
      apply Finset.sum_congr rfl; intro t _
      rw [if_neg (by push_cast; omega)]
    have hNt : ∀ t : ℝ, (N : ℝ) ≤ |t| → R ^ 4 < P.Q (k * ((j : ℤ) : ℝ)) t := by
      intro t ht
      have h1 := P.Q_lower (k * ((j : ℤ) : ℝ)) t
      have h2 : (N : ℝ) ^ 4 ≤ t ^ 4 := by
        have := pow_le_pow_left₀ (Nat.cast_nonneg N) ht 4
        rwa [show |t| ^ 4 = t ^ 4 by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_abs,
          ← pow_mul]] at this
      have h3 : t ^ 4 ≤ ((k * ((j : ℤ) : ℝ)) ^ 2 + t ^ 2) ^ 2 := by
        nlinarith [sq_nonneg (k * ((j : ℤ) : ℝ)), sq_nonneg t]
      have := P.cL_pos
      nlinarith
    have hin := P.inner_sum P.cL_pos P.Q_lower hs R N hNt
    rw [P.integral_F_eq hs] at hin
    have habs : |(k : ℝ) * ((j : ℤ) : ℝ)| = k * j := by
      push_cast; rw [abs_of_pos (by positivity)]
    rw [habs, ← hgj] at hin
    simp only [E]
    rw [show R / k / j = R / (k * j) by rw [div_div]]
    refine hin.trans ?_
    have hkj : ((j : ℝ) ^ 2) ≤ ((k : ℝ) * ((j : ℤ) : ℝ)) ^ 2 := by
      have hk2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ hk1
      push_cast; rw [mul_pow]; nlinarith [sq_nonneg (j : ℝ)]
    rw [show 5 / Real.sqrt P.cL * ((j : ℝ) ^ 2)⁻¹ = 5 * (1 / (Real.sqrt P.cL * (j : ℝ) ^ 2)) by
      field_simp]
    gcongr
  have hEsum : |∑ j ∈ Finset.Ioc 0 M, E j| ≤ 10 / Real.sqrt P.cL := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum hE).trans ?_
    rw [← Finset.mul_sum]
    calc 5 / Real.sqrt P.cL * ∑ i ∈ Finset.Ioc 0 M, ((i : ℝ) ^ 2)⁻¹ ≤ 5 / Real.sqrt P.cL * 2 := by
          gcongr; exact sum_inv_sq_le M
      _ = _ := by ring
  -- the harmonic sum
  have hR' : 0 < R / k := by positivity
  have hH := harmonic_phi (Φ := P.Phi) (c := P.cInf) (K := P.KT) P.v0_pos (min_le_left _ _)
    P.KT_nonneg P.cInf_nonneg P.Phi_nonneg P.Phi_le
    (fun v hv => by have := P.cInf_sub_Phi_le hv; linarith)
    (fun v hv hvv => P.Phi_eq_zero_of_lt hv hvv) hR' M
    ((div_le_self hR.le hk1).trans hM)
  have hmain : ∑ j ∈ Finset.Ioc 0 M, g j =
      (1 / k) * ∑ j ∈ Finset.Ioc 0 M, P.Phi (R / k / j) / j + ∑ j ∈ Finset.Ioc 0 M, E j := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro j _
    simp only [E]; field_simp; ring
  -- `log⁺ (R/k)` versus `log⁺ R`
  have hlogk : |max (Real.log (R / k)) 0 - max (Real.log R) 0| ≤ Real.log k := by
    rw [Real.log_div hR.ne' hk0.ne']
    have hlk : 0 ≤ Real.log k := Real.log_nonneg hk1
    rw [abs_le]; constructor
    · have := max_le_max (show Real.log R - Real.log k ≤ Real.log R by linarith) (le_refl (0:ℝ))
      have h2 : max (Real.log R) 0 ≤ max (Real.log R - Real.log k) 0 + Real.log k := by
        rcases le_total (Real.log R) 0 with h | h
        · rw [max_eq_right h]; linarith [le_max_right (Real.log R - Real.log k) 0]
        · rw [max_eq_left h]; linarith [le_max_left (Real.log R - Real.log k) 0]
      linarith
    · have := max_le_max (show Real.log R - Real.log k ≤ Real.log R by linarith) (le_refl (0:ℝ))
      linarith
  have hlogk2 : Real.log k / k ≤ 1 := by
    rw [div_le_one hk0]; linarith [Real.log_le_sub_one_of_pos hk0]
  -- assemble
  set Hs := ∑ j ∈ Finset.Ioc 0 M, P.Phi (R / k / j) / j
  have hc := P.cInf_nonneg
  have key : P.LS k R M N - 2 * P.cInf / k * max (Real.log R) 0 =
      g 0 + (2 / k) * (Hs - P.cInf * max (Real.log (R / k)) 0) +
        (2 * P.cInf / k) * (max (Real.log (R / k)) 0 - max (Real.log R) 0) +
        2 * ∑ j ∈ Finset.Ioc 0 M, E j := by
    rw [hLS, hmain]; ring
  rw [key]
  have t1 : |(2 / k) * (Hs - P.cInf * max (Real.log (R / k)) 0)| ≤
      2 * (P.cInf * (2 + Real.log (1 / P.v0)) + P.KT) := by
    rw [abs_mul, abs_of_pos (by positivity)]
    calc 2 / k * |Hs - P.cInf * max (Real.log (R / k)) 0|
        ≤ 2 / 1 * (P.cInf * (2 + Real.log (1 / P.v0)) + P.KT) := by
          apply mul_le_mul (div_le_div_of_nonneg_left (by norm_num) one_pos hk1) hH
            (abs_nonneg _) (by norm_num)
      _ = _ := by ring
  have t2 : |(2 * P.cInf / k) * (max (Real.log (R / k)) 0 - max (Real.log R) 0)| ≤
      2 * P.cInf := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    calc 2 * P.cInf / k * |max (Real.log (R / k)) 0 - max (Real.log R) 0|
        ≤ 2 * P.cInf / k * Real.log k := by gcongr
      _ = 2 * P.cInf * (Real.log k / k) := by ring
      _ ≤ 2 * P.cInf * 1 := by gcongr
      _ = _ := by ring
  have t0 : |g 0| ≤ 4 / Real.sqrt P.cL := by rw [abs_of_nonneg hg0.1]; exact hg0.2
  have t3 : |2 * ∑ j ∈ Finset.Ioc 0 M, E j| ≤ 20 / Real.sqrt P.cL := by
    rw [abs_mul, abs_two]
    have : 20 / Real.sqrt P.cL = 2 * (10 / Real.sqrt P.cL) := by ring
    linarith
  unfold CLS
  calc _ ≤ |g 0| + |(2 / k) * (Hs - P.cInf * max (Real.log (R / k)) 0)| +
        |(2 * P.cInf / k) * (max (Real.log (R / k)) 0 - max (Real.log R) 0)| +
        |2 * ∑ j ∈ Finset.Ioc 0 M, E j| := by
        refine (abs_add_le _ _).trans ?_
        gcongr
        refine (abs_add_le _ _).trans ?_
        gcongr
        exact abs_add_le _ _
    _ ≤ _ := by
        have : 4 / Real.sqrt P.cL + 20 / Real.sqrt P.cL = 24 / Real.sqrt P.cL := by ring
        linarith

end QParams

end BTwisted
