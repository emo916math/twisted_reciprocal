import BTwisted.G1Count

/-!
# Assembly of step (IV): the weighted conic sum

For `q(x, y) = α x² + β y²` and the weight `w(x, y) = (1 - q(x, y))₊^γ`,
`∑_{(X,Y) conic} w(X/H, Y/H) = (J_γ c∞ A_b / 2) H log H + O(H)`.
-/

open Real Finset

namespace BTwisted

namespace QParams

variable (P : QParams)

/-- `q(x, y) = α x² + β y²`. -/
def qq (x y : ℝ) : ℝ := P.α * x ^ 2 + P.β * y ^ 2

/-- The weight `(1 - q(X/H, Y/H))₊^γ`. -/
noncomputable def wt (γ H : ℝ) (p : ℤ × ℤ) : ℝ := (max (1 - P.qq (p.1 / H) (p.2 / H)) 0) ^ γ

lemma wt_nonneg (γ H : ℝ) (p : ℤ × ℤ) : 0 ≤ P.wt γ H p :=
  Real.rpow_nonneg (le_max_right _ _) _

lemma qq_lt_of_wt {γ H : ℝ} (hγ : 0 < γ) {p : ℤ × ℤ} (h : P.wt γ H p ≠ 0) :
    P.qq (p.1 / H) (p.2 / H) < 1 := by
  by_contra h'
  apply h
  unfold wt
  rw [max_eq_right (by linarith [not_lt.1 h']), Real.zero_rpow hγ.ne']

lemma abs_lt_of_qq {x y : ℝ} (h : P.qq x y < 1) : |x| < 1 / √P.α ∧ |y| < 1 / √P.β := by
  have hα := P.hα; have hβ := P.hβ
  unfold qq at h
  have hx : P.α * x ^ 2 < 1 := by nlinarith [sq_nonneg y]
  have hy : P.β * y ^ 2 < 1 := by nlinarith [sq_nonneg x]
  constructor
  · rw [lt_div_iff₀ (Real.sqrt_pos.2 hα), ← Real.sqrt_sq (abs_nonneg x), ← Real.sqrt_mul
      (sq_nonneg _), sq_abs, mul_comm, Real.sqrt_lt' one_pos, one_pow]
    exact hx
  · rw [lt_div_iff₀ (Real.sqrt_pos.2 hβ), ← Real.sqrt_sq (abs_nonneg y), ← Real.sqrt_mul
      (sq_nonneg _), sq_abs, mul_comm, Real.sqrt_lt' one_pos, one_pow]
    exact hy

/-- The weight at a parametrized point. -/
lemma wt_Θ {b : ℤ} (hPb : P.b = b) (hb : b ≠ 0) {γ H : ℝ} (hH : 0 < H) (l : ℤ) {s t : ℤ}
    (h3 : Conic.w3 b s t ≠ 0) :
    P.wt γ H (Conic.Θ b l s t) = prof γ (l * (√(P.Q s t) / (Conic.gB b s * H))) := by
  have hg : (0 : ℝ) < Conic.gB b s := by exact_mod_cast Conic.gB_pos hb s
  have e1 : (Conic.gB b s : ℝ) * Conic.w1 b s t = (s : ℝ) ^ 2 + b * (t : ℝ) ^ 2 := by
    exact_mod_cast Conic.gB_mul_w1 s t
  have e2 : (Conic.gB b s : ℝ) * Conic.w2 b s t = (s : ℝ) * t := by
    exact_mod_cast Conic.gB_mul_w2 s t
  have hσ : ((Int.sign (Conic.w3 b s t) : ℤ) : ℝ) ^ 2 = 1 := by
    exact_mod_cast Conic.sign_sq h3
  have w1r : (Conic.w1 b s t : ℝ) = ((s : ℝ) ^ 2 + b * (t : ℝ) ^ 2) / Conic.gB b s := by
    rw [← e1]; field_simp
  have w2r : (Conic.w2 b s t : ℝ) = ((s : ℝ) * t) / Conic.gB b s := by
    rw [← e2]; field_simp
  have hqq : P.qq ((Conic.Θ b l s t).1 / H) ((Conic.Θ b l s t).2 / H) =
      (l * (√(P.Q s t) / (Conic.gB b s * H))) ^ 2 := by
    rw [mul_pow, div_pow, Real.sq_sqrt (P.Q_nonneg _ _)]
    simp only [qq, Conic.Θ]
    push_cast
    set σ : ℝ := ((Int.sign (Conic.w3 b s t) : ℤ) : ℝ)
    have step : P.α * ((l : ℝ) * σ * (Conic.w1 b s t : ℝ) / H) ^ 2 +
        P.β * ((l : ℝ) * σ * (Conic.w2 b s t : ℝ) / H) ^ 2 =
        σ ^ 2 * ((l : ℝ) ^ 2 * (P.α * (Conic.w1 b s t : ℝ) ^ 2 +
          P.β * (Conic.w2 b s t : ℝ) ^ 2) / H ^ 2) := by
      field_simp
    rw [step, hσ, one_mul, w1r, w2r]
    unfold Q
    rw [hPb]
    field_simp
  unfold wt prof
  rw [hqq]

/-- `gcd(s, b) ≤ |b|`. -/
lemma gB_le {b : ℤ} (hb : b ≠ 0) (s : ℤ) : (Conic.gB b s : ℝ) ≤ |(b : ℝ)| := by
  have h : Conic.gB b s ≤ |b| :=
    Int.le_of_dvd (abs_pos.2 hb) ((Conic.gB_dvd_b s).trans (self_dvd_abs b))
  exact_mod_cast h

lemma prof_lt_one_of_ne {γ x : ℝ} (hγ : 0 < γ) (hx : 0 ≤ x) (h : prof γ x ≠ 0) : x < 1 := by
  by_contra h'
  exact h (prof_eq_zero hγ (by rw [abs_of_nonneg hx]; linarith))

/-- `a(s, t) = √Q(s,t) / (g H)`. -/
noncomputable def aa (b : ℤ) (H : ℝ) (s t : ℤ) : ℝ := √(P.Q s t) / (Conic.gB b s * H)

lemma aa_nonneg {b : ℤ} (hb : b ≠ 0) {H : ℝ} (hH : 0 < H) (s t : ℤ) : 0 ≤ P.aa b H s t := by
  have hg : (0 : ℝ) < Conic.gB b s := by exact_mod_cast Conic.gB_pos hb s
  unfold aa; positivity

/-- A lower bound for `a(s, t)` at a nonzero pair. -/
lemma aa_lower {b : ℤ} (hb : b ≠ 0) {H : ℝ} (hH : 0 < H) {s t : ℤ} (hst : s ≠ 0 ∨ t ≠ 0) :
    √P.cL * ((s : ℝ) ^ 2 + (t : ℝ) ^ 2) / (|(b : ℝ)| * H) ≤ P.aa b H s t := by
  have hg : (0 : ℝ) < Conic.gB b s := by exact_mod_cast Conic.gB_pos hb s
  have hgb := gB_le hb s
  have hb0 : (0 : ℝ) < |(b : ℝ)| := abs_pos.2 (by exact_mod_cast hb)
  have hQ : √P.cL * ((s : ℝ) ^ 2 + (t : ℝ) ^ 2) ≤ √(P.Q s t) := by
    rw [← Real.sqrt_sq (show (0 : ℝ) ≤ (s : ℝ) ^ 2 + (t : ℝ) ^ 2 by positivity), ← Real.sqrt_mul
      P.cL_pos.le]
    exact Real.sqrt_le_sqrt (P.Q_lower _ _)
  unfold aa
  calc √P.cL * ((s : ℝ) ^ 2 + (t : ℝ) ^ 2) / (|(b : ℝ)| * H)
      ≤ √(P.Q s t) / (|(b : ℝ)| * H) := by gcongr
    _ ≤ √(P.Q s t) / (Conic.gB b s * H) := by gcongr

lemma one_le_sq_add_sq {s t : ℤ} (hst : s ≠ 0 ∨ t ≠ 0) : (1 : ℝ) ≤ (s : ℝ) ^ 2 + (t : ℝ) ^ 2 := by
  have : (1 : ℤ) ≤ s ^ 2 + t ^ 2 := by
    rcases hst with h | h
    · have := Int.one_le_abs h; nlinarith [sq_abs s, sq_nonneg t]
    · have := Int.one_le_abs h; nlinarith [sq_abs t, sq_nonneg s]
  exact_mod_cast this

/-- The support bound: if `λ a(s, t) < 1` then `λ, s² + t² ≤ D = |b| H / √c_L`. -/
lemma support_bound {b : ℤ} (hb : b ≠ 0) {H : ℝ} (hH : 0 < H) {l s t : ℤ} (hl : 1 ≤ l)
    (hst : s ≠ 0 ∨ t ≠ 0) (h : l * P.aa b H s t < 1) :
    (l : ℝ) ≤ |(b : ℝ)| * H / √P.cL ∧ (s : ℝ) ^ 2 + (t : ℝ) ^ 2 ≤ |(b : ℝ)| * H / √P.cL := by
  have hm := one_le_sq_add_sq hst
  have hl' : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hc := Real.sqrt_pos.2 P.cL_pos
  have hb0 : (0 : ℝ) < |(b : ℝ)| := abs_pos.2 (by exact_mod_cast hb)
  have hlow := P.aa_lower hb hH hst
  have key : (l : ℝ) * (√P.cL * ((s : ℝ) ^ 2 + (t : ℝ) ^ 2)) < |(b : ℝ)| * H := by
    have h1 : (l : ℝ) * (√P.cL * ((s : ℝ) ^ 2 + (t : ℝ) ^ 2) / (|(b : ℝ)| * H)) < 1 :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left hlow (by linarith)) h
    rw [mul_div_assoc', div_lt_one (by positivity)] at h1
    exact h1
  have hl0 : (0 : ℝ) < l := by linarith
  have k1 : (l : ℝ) * √P.cL ≤ (l : ℝ) * (√P.cL * ((s : ℝ) ^ 2 + (t : ℝ) ^ 2)) := by
    have := mul_le_mul_of_nonneg_left hm (mul_pos hl0 hc).le
    nlinarith
  have k2 : ((s : ℝ) ^ 2 + (t : ℝ) ^ 2) * √P.cL ≤
      (l : ℝ) * (√P.cL * ((s : ℝ) ^ 2 + (t : ℝ) ^ 2)) := by
    have := mul_le_mul_of_nonneg_right hl' (mul_pos (by linarith : (0:ℝ) < (s : ℝ) ^ 2 +
      (t : ℝ) ^ 2) hc).le
    nlinarith
  constructor
  · rw [le_div_iff₀ hc]; linarith
  · rw [le_div_iff₀ hc]; linarith

lemma Good_ne {b s t : ℤ} (h : Conic.Good b s t) : s ≠ 0 ∨ t ≠ 0 := by
  by_contra h'
  push_neg at h'
  have := h.1
  rw [h'.1, h'.2] at this
  simp at this

lemma abs_le_of_sq_le {s : ℤ} {D : ℝ} {N : ℕ} (hs : (s : ℝ) ^ 2 ≤ D) (hN : D ≤ N) :
    s ∈ Icc (-(N : ℤ)) N := by
  have h1 : |s| ≤ s ^ 2 := by
    rcases eq_or_ne s 0 with h | h
    · simp [h]
    · have := Int.one_le_abs h; nlinarith [sq_abs s]
  have h2 : (s : ℝ) ^ 2 ≤ N := hs.trans hN
  have h3 : s ^ 2 ≤ (N : ℤ) := by exact_mod_cast h2
  rw [mem_Icc]; constructor <;> [linarith [neg_abs_le s]; linarith [le_abs_self s]]

lemma wt_Θ' {b : ℤ} (hPb : P.b = b) (hb : b ≠ 0) {γ H : ℝ} (hH : 0 < H) (l : ℤ) {s t : ℤ}
    (h3 : Conic.w3 b s t ≠ 0) :
    P.wt γ H (Conic.Θ b l s t) = prof γ (l * P.aa b H s t) := P.wt_Θ hPb hb hH l h3

open Classical in
/-- **The parametrized sum.** -/
theorem conic_sum_eq {b : ℤ} (hPb : P.b = b) (hb : b ≠ 0) {γ H : ℝ} (hγ : 0 < γ) (hH : 0 < H)
    {R N L : ℕ} (hRα : H / √P.α ≤ R) (hRβ : H / √P.β ≤ R) (hN : |(b : ℝ)| * H / √P.cL ≤ N)
    (hL : |(b : ℝ)| * H / √P.cL ≤ L) :
    ∑ p ∈ conicBox b R, P.wt γ H p =
      ∑ s ∈ Icc (-(N : ℤ)) N, ∑ t ∈ Icc (-(N : ℤ)) N,
        if Conic.Good b s t then ∑ l ∈ Icc 1 L, prof γ (l * P.aa b H s t) else 0 := by
  set T := ((Icc (-(N : ℤ)) N ×ˢ Icc (-(N : ℤ)) N).filter (fun x => Conic.Good b x.1 x.2)) ×ˢ
    Icc 1 L
  have hRHS : (∑ s ∈ Icc (-(N : ℤ)) N, ∑ t ∈ Icc (-(N : ℤ)) N,
        if Conic.Good b s t then ∑ l ∈ Icc 1 L, prof γ (l * P.aa b H s t) else 0) =
      ∑ y ∈ T, prof γ (y.2 * P.aa b H y.1.1 y.1.2) := by
    rw [Finset.sum_product, Finset.sum_filter, ← Finset.sum_product']
  rw [hRHS]
  symm
  apply Finset.sum_bij_ne_zero (fun y _ _ => Conic.Θ b y.2 y.1.1 y.1.2)
  · intro y hy hf
    simp only [T, mem_product, mem_filter] at hy
    have hl : (1 : ℤ) ≤ y.2 := by have := (mem_Icc.1 hy.2).1; exact_mod_cast this
    have hgood := hy.1.2
    have h3 := Conic.w3_ne_zero hb hgood.2.2
    have hf' : P.wt γ H (Conic.Θ b (y.2 : ℤ) y.1.1 y.1.2) ≠ 0 := by
      rw [P.wt_Θ' hPb hb hH _ h3]; push_cast; exact hf
    clear hf
    have hf := hf'
    obtain ⟨h1, h2⟩ := P.abs_lt_of_qq (P.qq_lt_of_wt hγ hf)
    simp only [conicBox, boxZ2, mem_filter, mem_product, mem_Icc]
    refine ⟨?_, Conic.conicPt_Θ hb hl hgood⟩
    have hb1 : |((Conic.Θ b (y.2 : ℤ) y.1.1 y.1.2).1 : ℝ)| < R := by
      have := h1
      rw [abs_div, abs_of_pos hH, div_lt_iff₀ hH] at this
      calc _ < 1 / √P.α * H := this
        _ = H / √P.α := by ring
        _ ≤ R := hRα
    have hb2 : |((Conic.Θ b (y.2 : ℤ) y.1.1 y.1.2).2 : ℝ)| < R := by
      have := h2
      rw [abs_div, abs_of_pos hH, div_lt_iff₀ hH] at this
      calc _ < 1 / √P.β * H := this
        _ = H / √P.β := by ring
        _ ≤ R := hRβ
    rw [abs_lt] at hb1 hb2
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · have : (-(R : ℝ)) ≤ ((Conic.Θ b (y.2 : ℤ) y.1.1 y.1.2).1 : ℝ) := hb1.1.le
      exact_mod_cast this
    · have : ((Conic.Θ b (y.2 : ℤ) y.1.1 y.1.2).1 : ℝ) ≤ R := hb1.2.le
      exact_mod_cast this
    · have : (-(R : ℝ)) ≤ ((Conic.Θ b (y.2 : ℤ) y.1.1 y.1.2).2 : ℝ) := hb2.1.le
      exact_mod_cast this
    · have : ((Conic.Θ b (y.2 : ℤ) y.1.1 y.1.2).2 : ℝ) ≤ R := hb2.2.le
      exact_mod_cast this
  · intro y₁ hy₁ _ y₂ hy₂ _ he
    simp only [T, mem_product, mem_filter] at hy₁ hy₂
    have hl₁ : (1 : ℤ) ≤ y₁.2 := by have := (mem_Icc.1 hy₁.2).1; exact_mod_cast this
    have hl₂ : (1 : ℤ) ≤ y₂.2 := by have := (mem_Icc.1 hy₂.2).1; exact_mod_cast this
    obtain ⟨e1, e2, e3⟩ := Conic.Θ_inj hb hl₁ hl₂ hy₁.1.2 hy₂.1.2 he
    have e1' : y₁.2 = y₂.2 := by exact_mod_cast e1
    exact Prod.ext (Prod.ext e2 e3) e1'
  · intro p hp hw
    simp only [conicBox, mem_filter] at hp
    obtain ⟨l, s, t, hl, hgood, hΘ⟩ := Conic.Θ_surj hb hp.2
    have h3 := Conic.w3_ne_zero hb hgood.2.2
    have hw' := hw
    rw [← hΘ, P.wt_Θ' hPb hb hH _ h3] at hw'
    have hlt := prof_lt_one_of_ne hγ (mul_nonneg (by exact_mod_cast (by omega : (0 : ℤ) ≤ l))
      (P.aa_nonneg hb hH s t)) hw'
    obtain ⟨hlD, hstD⟩ := P.support_bound hb hH hl (Good_ne hgood) hlt
    lift l to ℕ using (by omega)
    refine ⟨((s, t), l), ?_, ?_, ?_⟩
    · simp only [T, mem_product, mem_filter]
      refine ⟨⟨⟨abs_le_of_sq_le (by nlinarith [sq_nonneg (t : ℝ)]) hN,
        abs_le_of_sq_le (by nlinarith [sq_nonneg (s : ℝ)]) hN⟩, hgood⟩, ?_⟩
      rw [mem_Icc]
      constructor
      · exact_mod_cast hl
      · have : (l : ℝ) ≤ L := by push_cast at hlD; linarith
        exact_mod_cast this
    · push_cast; exact hw'
    · exact hΘ
  · intro y hy _
    simp only [T, mem_product, mem_filter] at hy
    have h3 := Conic.w3_ne_zero hb hy.1.2.2.2
    rw [P.wt_Θ' hPb hb hH _ h3]; push_cast; rfl

end QParams

lemma Jγ_nonneg (γ : ℝ) : 0 ≤ Jγ γ :=
  intervalIntegral.integral_nonneg zero_le_one (fun x _ => prof_nonneg γ x)

lemma Jγ_le_one {γ : ℝ} (hγ : 0 ≤ γ) : Jγ γ ≤ 1 := by
  unfold Jγ
  calc ∫ x in (0 : ℝ)..1, prof γ x ≤ ∫ _ in (0 : ℝ)..1, (1 : ℝ) :=
        intervalIntegral.integral_mono_on zero_le_one (prof_intervalIntegrable hγ le_rfl
          zero_le_one) intervalIntegrable_const (fun x _ => prof_le_one hγ x)
    _ = 1 := by simp

lemma one_le_abs_int {b : ℤ} (hb : b ≠ 0) : (1 : ℝ) ≤ |(b : ℝ)| := by
  have := Int.one_le_abs hb
  rw [← Int.cast_abs]; exact_mod_cast this

namespace QParams

variable (P : QParams)

/-- **The per-pair estimate.** -/
lemma pair_est {b : ℤ} (hb : b ≠ 0) {γ H : ℝ} (hγ : 0 < γ) (hH : 0 < H) {s t : ℤ}
    (hst : s ≠ 0 ∨ t ≠ 0) {L : ℕ} (hL : |(b : ℝ)| * H / √P.cL ≤ L) :
    |∑ l ∈ Icc 1 L, prof γ (l * P.aa b H s t) -
        Jγ γ * H * ((Conic.gB b s : ℝ) * P.F (√H) s t)| ≤
      if P.Q s t ≤ (b : ℝ) ^ 2 * H ^ 2 then |(b : ℝ)| else 0 := by
  have hg : (0 : ℝ) < Conic.gB b s := by exact_mod_cast Conic.gB_pos hb s
  have hgb := gB_le hb s
  have hb1 := one_le_abs_int hb
  have hc := Real.sqrt_pos.2 P.cL_pos
  have hJ0 := Jγ_nonneg γ
  have hJ1 := Jγ_le_one hγ.le
  have hm := one_le_sq_add_sq hst
  have hQ0 : 0 < P.Q s t := P.Q_pos (by
    rcases hst with h | h
    · left; exact_mod_cast h
    · right; exact_mod_cast h)
  have hsq : 0 < √(P.Q s t) := Real.sqrt_pos.2 hQ0
  set a := P.aa b H s t with ha_def
  have ha : 0 < a := by unfold aa at ha_def; rw [ha_def]; positivity
  have hJa : Jγ γ / a = Jγ γ * H * ((Conic.gB b s : ℝ) * (1 / √(P.Q s t))) := by
    rw [ha_def]; unfold aa; field_simp
  have hH4 : (√H) ^ 4 = H ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt hH.le]
  have hQH : P.Q s t ≤ H ^ 2 ↔ √(P.Q s t) ≤ H := by
    rw [Real.sqrt_le_left hH.le]
  have hbH : H ^ 2 ≤ (b : ℝ) ^ 2 * H ^ 2 := by
    have : (1 : ℝ) ≤ (b : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith
    nlinarith [sq_nonneg H]
  -- the λ-sum
  have hS0 : 0 ≤ ∑ l ∈ Icc 1 L, prof γ (l * a) := Finset.sum_nonneg (fun _ _ => prof_nonneg _ _)
  have hlarge : 1 ≤ a → ∑ l ∈ Icc 1 L, prof γ (l * a) = 0 := by
    intro h1
    apply Finset.sum_eq_zero
    intro l hl
    have hl1 : (1 : ℝ) ≤ l := by have := (mem_Icc.1 hl).1; exact_mod_cast this
    apply prof_eq_zero hγ
    rw [abs_of_nonneg (by positivity)]
    nlinarith
  have hsmall : a < 1 → Jγ γ / a - 1 ≤ ∑ l ∈ Icc 1 L, prof γ (l * a) ∧
      ∑ l ∈ Icc 1 L, prof γ (l * a) ≤ Jγ γ / a := by
    intro _
    apply lambda_sum hγ ha
    have hlow := P.aa_lower hb hH hst
    rw [← ha_def] at hlow
    have hb0 : (0 : ℝ) < |(b : ℝ)| * H := by positivity
    have h1 : √P.cL / (|(b : ℝ)| * H) ≤ a := by
      refine le_trans ?_ hlow
      gcongr; nlinarith
    have h2 : 1 = (√P.cL / (|(b : ℝ)| * H)) * (|(b : ℝ)| * H / √P.cL) := by field_simp
    rw [h2]
    exact mul_le_mul h1 hL (by positivity) ha.le
  unfold F
  rw [hH4]
  by_cases hQ : P.Q s t ≤ H ^ 2
  · rw [if_pos hQ, if_pos (hQ.trans hbH), ← hJa]
    rcases lt_or_ge a 1 with h | h
    · obtain ⟨h1, h2⟩ := hsmall h
      rw [abs_le]; constructor <;> linarith
    · rw [hlarge h, zero_sub, abs_neg, abs_of_nonneg (by positivity)]
      calc Jγ γ / a ≤ Jγ γ / 1 := by gcongr
        _ ≤ |(b : ℝ)| := by rw [div_one]; linarith
  · rw [if_neg hQ, mul_zero, mul_zero, sub_zero]
    rcases lt_or_ge a 1 with h | h
    · obtain ⟨_, h2⟩ := hsmall h
      have hgt : H < √(P.Q s t) := lt_of_not_ge (fun h' => hQ (hQH.2 h'))
      have ha1 : √(P.Q s t) < Conic.gB b s * H := by
        rw [ha_def] at h; unfold aa at h
        rwa [div_lt_one (by positivity)] at h
      have hQb : P.Q s t ≤ (b : ℝ) ^ 2 * H ^ 2 := by
        have : √(P.Q s t) ≤ |(b : ℝ)| * H := ha1.le.trans (by gcongr)
        have := (Real.sqrt_le_left (by positivity)).1 this
        rwa [mul_pow, sq_abs] at this
      rw [if_pos hQb, abs_of_nonneg hS0]
      calc ∑ l ∈ Icc 1 L, prof γ (l * a) ≤ Jγ γ / a := h2
        _ = Jγ γ * (Conic.gB b s * (H / √(P.Q s t))) := by rw [hJa]; ring
        _ ≤ 1 * (|(b : ℝ)| * 1) := by
          gcongr
          rw [div_le_one hsq]; exact hgt.le
        _ = |(b : ℝ)| := by ring
    · rw [hlarge h, abs_zero]
      split_ifs <;> linarith

/-- Lattice points in a disc. -/
lemma card_disc_le {Y : ℝ} (hY : 0 ≤ Y) (N : ℕ) :
    (((Icc (-(N : ℤ)) N ×ˢ Icc (-(N : ℤ)) N).filter
      (fun x : ℤ × ℤ => (x.1 : ℝ) ^ 2 + (x.2 : ℝ) ^ 2 ≤ Y)).card : ℝ) ≤ 8 * Y + 2 := by
  set M := ⌊√Y⌋₊
  have hsub : ((Icc (-(N : ℤ)) N ×ˢ Icc (-(N : ℤ)) N).filter
      (fun x : ℤ × ℤ => (x.1 : ℝ) ^ 2 + (x.2 : ℝ) ^ 2 ≤ Y)) ⊆
      Icc (-(M : ℤ)) M ×ˢ Icc (-(M : ℤ)) M := by
    intro x hx
    rw [mem_filter] at hx
    have bnd : ∀ z : ℤ, (z : ℝ) ^ 2 ≤ Y → z ∈ Icc (-(M : ℤ)) M := by
      intro z hz
      have h1 : ((z.natAbs : ℕ) : ℝ) ≤ √Y := by
        rw [Nat.cast_natAbs, Int.cast_abs]
        exact Real.le_sqrt_of_sq_le (by rwa [sq_abs])
      have h2 : z.natAbs ≤ M := Nat.le_floor h1
      rw [mem_Icc]; omega
    rw [mem_product]
    exact ⟨bnd _ (by nlinarith [sq_nonneg (x.2 : ℝ)]), bnd _ (by nlinarith [sq_nonneg (x.1 : ℝ)])⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_product, Int.card_Icc] at hcard
  have e : ((M : ℤ) + 1 - -(M : ℤ)).toNat = 2 * M + 1 := by omega
  rw [e] at hcard
  have hM : (M : ℝ) ≤ √Y := Nat.floor_le (Real.sqrt_nonneg _)
  have hY' : √Y ^ 2 = Y := Real.sq_sqrt hY
  calc _ ≤ (((2 * M + 1) * (2 * M + 1) : ℕ) : ℝ) := by exact_mod_cast hcard
    _ = (2 * (M : ℝ) + 1) ^ 2 := by push_cast; ring
    _ ≤ (2 * √Y + 1) ^ 2 := by gcongr
    _ ≤ 8 * Y + 2 := by nlinarith [sq_nonneg (2 * √Y - 1)]

lemma sum_Icc_neg (k : ℤ → ℝ) (N : ℕ) :
    ∑ t ∈ Icc (-(N : ℤ)) N, k (-t) = ∑ t ∈ Icc (-(N : ℤ)) N, k t := by
  apply Finset.sum_nbij' (fun t => -t) (fun t => -t)
  · intro t ht; rw [mem_Icc] at ht ⊢; omega
  · intro t ht; rw [mem_Icc] at ht ⊢; omega
  · intro t _; exact neg_neg t
  · intro t _; exact neg_neg t
  · intro t _; rfl

open Classical in
/-- Summing an even function over the box, by normalized pairs. -/
lemma sum_box_even (h : ℤ → ℤ → ℝ) (heven : ∀ s t, h (-s) (-t) = h s t)
    (hzero : ∀ s t, h s t ≠ 0 → Conic.Norm s t ∨ Conic.Norm (-s) (-t)) (N : ℕ) :
    ∑ s ∈ Icc (-(N : ℤ)) N, ∑ t ∈ Icc (-(N : ℤ)) N, h s t =
      2 * ∑ s ∈ Icc (-(N : ℤ)) N, ∑ t ∈ Icc (-(N : ℤ)) N,
        if Conic.Norm s t then h s t else 0 := by
  have hpt : ∀ s t, h s t = (if Conic.Norm s t then h s t else 0) +
      (if Conic.Norm (-s) (-t) then h s t else 0) := by
    intro s t
    by_cases h0 : h s t = 0
    · simp [h0]
    · rcases hzero s t h0 with hn | hn
      · have : ¬ Conic.Norm (-s) (-t) := by
          unfold Conic.Norm at hn ⊢; omega
        simp [hn, this]
      · have : ¬ Conic.Norm s t := by
          unfold Conic.Norm at hn ⊢; omega
        simp [hn, this]
  have h2 : ∑ s ∈ Icc (-(N : ℤ)) N, ∑ t ∈ Icc (-(N : ℤ)) N,
      (if Conic.Norm (-s) (-t) then h s t else 0) =
      ∑ s ∈ Icc (-(N : ℤ)) N, ∑ t ∈ Icc (-(N : ℤ)) N, if Conic.Norm s t then h s t else 0 := by
    rw [← sum_Icc_neg (fun s => ∑ t ∈ Icc (-(N : ℤ)) N, if Conic.Norm s t then h s t else 0)]
    apply Finset.sum_congr rfl; intro s _
    rw [← sum_Icc_neg (fun t => if Conic.Norm (-s) t then h (-s) t else 0)]
    apply Finset.sum_congr rfl; intro t _
    rw [heven]
  calc _ = ∑ s ∈ Icc (-(N : ℤ)) N, ∑ t ∈ Icc (-(N : ℤ)) N,
        ((if Conic.Norm s t then h s t else 0) + (if Conic.Norm (-s) (-t) then h s t else 0)) :=
        Finset.sum_congr rfl (fun s _ => Finset.sum_congr rfl (fun t _ => hpt s t))
    _ = _ := by
        simp only [Finset.sum_add_distrib]
        rw [h2]; ring

/-- Coprime pairs on the line `s² = bt²` have `t² = 1`. -/
lemma t_sq_of_exc {b s t : ℤ} (hc : Int.gcd s t = 1) (h : s ^ 2 = b * t ^ 2) : t ^ 2 = 1 := by
  have h1 : Int.gcd (s ^ 2) (t ^ 2) = 1 := Int.pow_gcd_pow_of_gcd_eq_one hc
  have h2 : t ^ 2 ∣ (Int.gcd (s ^ 2) (t ^ 2) : ℤ) :=
    Int.dvd_coe_gcd ⟨b, by rw [h]; ring⟩ dvd_rfl
  rw [h1, Nat.cast_one] at h2
  have := Int.eq_one_of_dvd_one (sq_nonneg t) h2
  exact this

open Classical in
lemma sum_ite_const_le {N : ℕ} {Y c : ℝ} (hY : 0 ≤ Y) (hc : 0 ≤ c) :
    ∑ s ∈ Icc (-(N : ℤ)) N, ∑ t ∈ Icc (-(N : ℤ)) N,
      (if (s : ℝ) ^ 2 + (t : ℝ) ^ 2 ≤ Y then c else 0) ≤ c * (8 * Y + 2) := by
  rw [← Finset.sum_product' (f := fun (s t : ℤ) => if (s : ℝ) ^ 2 + (t : ℝ) ^ 2 ≤ Y then c else 0)]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (card_disc_le hY N) hc

/-- `Q(s,t) ≤ X²` forces `s² + t² ≤ X / √c_L`. -/
lemma disc_of_Q {s t X : ℝ} (hX : 0 ≤ X) (h : P.Q s t ≤ X ^ 2) : s ^ 2 + t ^ 2 ≤ X / √P.cL := by
  have hc := Real.sqrt_pos.2 P.cL_pos
  have h1 := (P.Q_lower s t).trans h
  have h2 : √(P.cL * (s ^ 2 + t ^ 2) ^ 2) ≤ √(X ^ 2) := Real.sqrt_le_sqrt h1
  rw [Real.sqrt_mul P.cL_pos.le, Real.sqrt_sq (by positivity), Real.sqrt_sq hX] at h2
  rw [le_div_iff₀ hc]; linarith

open Classical in
/-- **The weighted conic sum asymptotic.** -/
theorem weighted_sum_asymptotic {b : ℤ} (hPb : P.b = b) (hb : b ≠ 0) {γ : ℝ} (hγ : 0 < γ) :
    ∃ K₀ C : ℝ, ∀ (H : ℝ) (R : ℕ), 2 ≤ H → K₀ * H ≤ R →
      |∑ p ∈ conicBox b R, P.wt γ H p - Jγ γ * P.cInf * Ab b / 2 * H * Real.log H| ≤ C * H := by
  obtain ⟨CT, κ, hT⟩ := P.TS_estimate hb
  set c := √P.cL with hc_def
  have hc : 0 < c := Real.sqrt_pos.2 P.cL_pos
  set B := |(b : ℝ)| with hB_def
  have hB1 : 1 ≤ B := one_le_abs_int hb
  set Cexc := B / c * (8 * (B + 1) + 2) with hCexc
  have hCexc0 : 0 ≤ Cexc := by positivity
  refine ⟨1 / √P.α + 1 / √P.β, B * (8 * B / c + 2) + Cexc + |CT| / 2, ?_⟩
  intro H R hH hR
  have hH0 : 0 < H := by linarith
  have hα := Real.sqrt_pos.2 P.hα
  have hβ := Real.sqrt_pos.2 P.hβ
  set D := B * H / c with hD
  have hD0 : 0 ≤ D := by positivity
  set N := ⌈max (κ * √H) D⌉₊
  set L := ⌈D⌉₊
  have hND : D ≤ N := (le_max_right _ _).trans (Nat.le_ceil _)
  have hNκ : κ * √H ≤ N := (le_max_left _ _).trans (Nat.le_ceil _)
  have hLD : D ≤ L := Nat.le_ceil _
  have hRα : H / √P.α ≤ R := by
    refine le_trans ?_ hR
    have : 0 ≤ 1 / √P.β * H := by positivity
    rw [div_eq_mul_one_div, mul_comm]; nlinarith
  have hRβ : H / √P.β ≤ R := by
    refine le_trans ?_ hR
    have : 0 ≤ 1 / √P.α * H := by positivity
    rw [div_eq_mul_one_div, mul_comm]; nlinarith
  rw [P.conic_sum_eq hPb hb hγ hH0 hRα hRβ hND hLD]
  -- notation
  set J := Jγ γ
  have hJ0 : 0 ≤ J := Jγ_nonneg γ
  have hJ1 : J ≤ 1 := Jγ_le_one hγ.le
  set gF : ℤ → ℤ → ℝ := fun s t => (Conic.gB b s : ℝ) * P.F (√H) s t with hgF
  set G : ℤ → ℤ → ℝ := fun s t =>
    if Conic.Good b s t then ∑ l ∈ Icc 1 L, prof γ (l * P.aa b H s t) else 0
  set A : ℤ → ℤ → ℝ := fun s t => if Conic.Good b s t then gF s t else 0
  set X : ℤ → ℤ → ℝ := fun s t =>
    if Conic.Norm s t ∧ Int.gcd s t = 1 ∧ s ^ 2 = b * t ^ 2 then gF s t else 0
  set box := Icc (-(N : ℤ)) N
  -- step 1: the λ-sums
  have step1 : |∑ s ∈ box, ∑ t ∈ box, G s t - J * H * ∑ s ∈ box, ∑ t ∈ box, A s t| ≤
      B * (8 * D + 2) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine le_trans ?_ (sum_ite_const_le (N := N) hD0 (by positivity))
    apply Finset.sum_le_sum; intro s _
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    apply Finset.sum_le_sum; intro t _
    simp only [G, A]
    split_ifs with hg hQ
    · have := P.pair_est hb hγ hH0 (Good_ne hg) hLD
      refine this.trans ?_
      split_ifs with h'
      · exact le_rfl
      · positivity
    · have := P.pair_est hb hγ hH0 (Good_ne hg) hLD
      refine this.trans ?_
      split_ifs with h'
      · exfalso; apply hQ
        have := P.disc_of_Q (show 0 ≤ B * H by positivity)
          (show P.Q s t ≤ (B * H) ^ 2 by rw [mul_pow, hB_def, sq_abs]; exact h')
        rw [hD]; push_cast at this ⊢; exact this
      · exact le_rfl
    · simp only [mul_zero, sub_zero, abs_zero]; linarith
    · simp only [mul_zero, sub_zero, abs_zero]; linarith
  -- step 2: comparison with `TS`
  have hTS : P.TS b (√H) N = 2 * ((∑ s ∈ box, ∑ t ∈ box, A s t) +
      ∑ s ∈ box, ∑ t ∈ box, X s t) := by
    unfold TS
    rw [sum_box_even]
    · congr 1
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro s _
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro t _
      have hgB : ((Int.gcd s b : ℕ) : ℝ) = (Conic.gB b s : ℝ) := by
        simp [Conic.gB]
      simp only [A, X, gF, Conic.Good, hgB]
      by_cases h1 : Conic.Norm s t <;> by_cases h2 : Int.gcd s t = 1 <;>
        by_cases h3 : s ^ 2 = b * t ^ 2 <;> simp [h1, h2, h3]
    · intro s t
      rw [Int.neg_gcd, Int.gcd_neg, Int.neg_gcd]
      push_cast
      rw [P.F_neg_left, P.F_neg_right]
    · intro s t h0
      have hc1 : Int.gcd s t = 1 := by by_contra h'; exact h0 (if_neg h')
      unfold Conic.Norm
      rcases lt_trichotomy s 0 with h | h | h
      · right; left; omega
      · subst h
        have : t.natAbs = 1 := by rw [Int.gcd_zero_left] at hc1; exact hc1
        rcases Int.natAbs_eq_iff.1 this with h' | h'
        · left; right; push_cast at h'; exact ⟨rfl, h'⟩
        · right; right; push_cast at h'; exact ⟨by simp, by omega⟩
      · left; left; exact h
  -- the exceptional pairs
  have hX : |∑ s ∈ box, ∑ t ∈ box, X s t| ≤ Cexc := by
    have hX0 : ∀ s t, 0 ≤ X s t := by
      intro s t; simp only [X, gF]
      split_ifs
      · have : (0 : ℝ) ≤ Conic.gB b s := by exact_mod_cast (Conic.gB_pos hb s).le
        exact mul_nonneg this (P.F_nonneg _ _ _)
      · exact le_rfl
    rw [abs_of_nonneg (Finset.sum_nonneg (fun s _ => Finset.sum_nonneg (fun t _ => hX0 s t)))]
    refine le_trans ?_ (sum_ite_const_le (N := N) (Y := B + 1) (by positivity)
      (show 0 ≤ B / c by positivity))
    apply Finset.sum_le_sum; intro s _
    apply Finset.sum_le_sum; intro t _
    simp only [X, gF]
    split_ifs with h1 h2
    · obtain ⟨_, hcop, hex⟩ := h1
      have ht := t_sq_of_exc hcop hex
      have hst : s ≠ 0 ∨ t ≠ 0 := by right; rintro rfl; simp at ht
      have hm := one_le_sq_add_sq hst
      have hgb := gB_le hb s
      have hF : P.F (√H) s t ≤ 1 / c := by
        refine (P.F_le_inv_sqrt _ _ _).trans (one_div_le_one_div_of_le hc ?_)
        have h1 := Real.sqrt_le_sqrt (P.Q_lower s t)
        rw [Real.sqrt_mul P.cL_pos.le, Real.sqrt_sq (by positivity)] at h1
        nlinarith
      have hF0 := P.F_nonneg (√H) s t
      calc (Conic.gB b s : ℝ) * P.F (√H) s t ≤ B * (1 / c) := by
            apply mul_le_mul hgb hF hF0 (by positivity)
        _ = B / c := by ring
    · exfalso; apply h2
      obtain ⟨_, hcop, hex⟩ := h1
      have ht := t_sq_of_exc hcop hex
      have hs : (s : ℝ) ^ 2 = b := by
        have : s ^ 2 = b := by rw [hex, ht, mul_one]
        exact_mod_cast this
      have ht' : (t : ℝ) ^ 2 = 1 := by exact_mod_cast ht
      rw [hs, ht']; linarith [le_abs_self (b : ℝ)]
    · positivity
    · exact le_rfl
  -- step 3: the `TS` asymptotic
  have hsH : 1 ≤ √H := by rw [Real.one_le_sqrt]; linarith
  have hT' := hT (√H) hsH N hNκ
  rw [Real.log_sqrt hH0.le] at hT'
  -- combine
  set SG := ∑ s ∈ box, ∑ t ∈ box, G s t
  set SA := ∑ s ∈ box, ∑ t ∈ box, A s t
  set SX := ∑ s ∈ box, ∑ t ∈ box, X s t
  have hSG : SG = ∑ s ∈ Icc (-(N : ℤ)) N, ∑ t ∈ Icc (-(N : ℤ)) N,
      if Conic.Good b s t then ∑ l ∈ Icc 1 L, prof γ (l * P.aa b H s t) else 0 := rfl
  have e : SG - J * P.cInf * Ab b / 2 * H * Real.log H =
      (SG - J * H * SA) - J * H * SX +
        J * H / 2 * (P.TS b (√H) N - 2 * P.cInf * Ab b * (Real.log H / 2)) := by
    rw [hTS]; ring
  rw [e]
  have h1 : |SG - J * H * SA| ≤ B * (8 * B / c + 2) * H := by
    refine step1.trans ?_
    rw [hD]
    have : B * (8 * (B * H / c) + 2) = B * (8 * B / c) * H + 2 * B := by ring
    rw [this]
    nlinarith
  have h2 : |J * H * SX| ≤ Cexc * H := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ J * H)]
    calc J * H * |SX| ≤ 1 * H * Cexc := by gcongr
      _ = Cexc * H := by ring
  have h3 : |J * H / 2 * (P.TS b (√H) N - 2 * P.cInf * Ab b * (Real.log H / 2))| ≤
      |CT| / 2 * H := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ J * H / 2)]
    calc J * H / 2 * |P.TS b (√H) N - 2 * P.cInf * Ab b * (Real.log H / 2)|
        ≤ 1 * H / 2 * |CT| := by
          apply mul_le_mul _ (hT'.trans (le_abs_self CT)) (abs_nonneg _) (by positivity)
          gcongr
      _ = |CT| / 2 * H := by ring
  calc _ ≤ |SG - J * H * SA - J * H * SX| +
        |J * H / 2 * (P.TS b (√H) N - 2 * P.cInf * Ab b * (Real.log H / 2))| := abs_add_le _ _
    _ ≤ |SG - J * H * SA| + |J * H * SX| +
        |J * H / 2 * (P.TS b (√H) N - 2 * P.cInf * Ab b * (Real.log H / 2))| := by
        gcongr; exact abs_sub _ _
    _ ≤ _ := by linarith

end QParams

end BTwisted
