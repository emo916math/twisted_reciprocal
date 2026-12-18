import BTwisted.G1Conic

/-!
# The parametrization of the conic `X² - 4bY² = Z²`

Every conic point `(X, Y)` (with `X² - 4bY²` a nonzero square) is uniquely
`λ · σ · ((s² + bt²)/g, st/g)` with `λ ≥ 1`, `(s, t)` coprime and normalized
(`s > 0`, or `(s, t) = (0, 1)`), `s² ≠ bt²`, `g = gcd(s, b)` and `σ = sign((s² - bt²)/g)`.
-/

namespace BTwisted

namespace Conic

variable (b : ℤ)

/-- `g = gcd(s, b)`. -/
def gB (s : ℤ) : ℤ := (Int.gcd s b : ℤ)

def w1 (s t : ℤ) : ℤ := (s ^ 2 + b * t ^ 2) / gB b s
def w2 (s t : ℤ) : ℤ := s * t / gB b s
def w3 (s t : ℤ) : ℤ := (s ^ 2 - b * t ^ 2) / gB b s

/-- The normalization of `(s, t)` up to sign. -/
def Norm (s t : ℤ) : Prop := 0 < s ∨ (s = 0 ∧ t = 1)

/-- The admissible parameters. -/
def Good (s t : ℤ) : Prop := Int.gcd s t = 1 ∧ Norm s t ∧ s ^ 2 ≠ b * t ^ 2

/-- The parametrization `Θ(λ, s, t)`. -/
def Θ (l s t : ℤ) : ℤ × ℤ := (l * Int.sign (w3 b s t) * w1 b s t, l * Int.sign (w3 b s t) * w2 b s t)

variable {b}

lemma gB_pos (hb : b ≠ 0) (s : ℤ) : 0 < gB b s := by
  unfold gB; exact_mod_cast Int.gcd_pos_of_ne_zero_right _ hb

lemma gB_dvd_s (s : ℤ) : gB b s ∣ s := Int.gcd_dvd_left s b
lemma gB_dvd_b (s : ℤ) : gB b s ∣ b := Int.gcd_dvd_right s b

lemma gB_mul_w1 (s t : ℤ) : gB b s * w1 b s t = s ^ 2 + b * t ^ 2 := by
  unfold w1
  apply Int.mul_ediv_cancel'
  exact dvd_add (dvd_pow (gB_dvd_s s) two_ne_zero) (dvd_mul_of_dvd_left (gB_dvd_b s) _)

lemma gB_mul_w2 (s t : ℤ) : gB b s * w2 b s t = s * t := by
  unfold w2
  exact Int.mul_ediv_cancel' (dvd_mul_of_dvd_left (gB_dvd_s s) _)

lemma gB_mul_w3 (s t : ℤ) : gB b s * w3 b s t = s ^ 2 - b * t ^ 2 := by
  unfold w3
  apply Int.mul_ediv_cancel'
  exact dvd_sub (dvd_pow (gB_dvd_s s) two_ne_zero) (dvd_mul_of_dvd_left (gB_dvd_b s) _)

lemma w_identity (hb : b ≠ 0) (s t : ℤ) :
    w1 b s t ^ 2 - 4 * b * w2 b s t ^ 2 = w3 b s t ^ 2 := by
  have hg := (gB_pos hb s).ne'
  have h1 := gB_mul_w1 (b := b) s t
  have h2 := gB_mul_w2 (b := b) s t
  have h3 := gB_mul_w3 (b := b) s t
  have : gB b s ^ 2 * (w1 b s t ^ 2 - 4 * b * w2 b s t ^ 2) = gB b s ^ 2 * w3 b s t ^ 2 := by
    have e1 : gB b s ^ 2 * (w1 b s t ^ 2 - 4 * b * w2 b s t ^ 2) =
        (gB b s * w1 b s t) ^ 2 - 4 * b * (gB b s * w2 b s t) ^ 2 := by ring
    rw [e1, h1, h2, show gB b s ^ 2 * w3 b s t ^ 2 = (gB b s * w3 b s t) ^ 2 by ring, h3]
    ring
  exact mul_left_cancel₀ (pow_ne_zero 2 hg) this

lemma w3_ne_zero (hb : b ≠ 0) {s t : ℤ} (h : s ^ 2 ≠ b * t ^ 2) : w3 b s t ≠ 0 := by
  intro h0
  have := gB_mul_w3 (b := b) s t
  rw [h0, mul_zero] at this
  exact h (by linarith)

lemma sign_mul_self (z : ℤ) : Int.sign z * z = |z| := by
  rcases lt_trichotomy z 0 with h | h | h
  · rw [Int.sign_eq_neg_one_of_neg h, abs_of_neg h]; ring
  · subst h; simp
  · rw [Int.sign_eq_one_of_pos h, abs_of_pos h]; ring

lemma sign_sq {z : ℤ} (h : z ≠ 0) : Int.sign z ^ 2 = 1 := by
  rcases lt_or_gt_of_ne h with h | h
  · rw [Int.sign_eq_neg_one_of_neg h]; norm_num
  · rw [Int.sign_eq_one_of_pos h]; norm_num

/-- `Θ(λ, s, t)` is a conic point. -/
theorem conicPt_Θ (hb : b ≠ 0) {l s t : ℤ} (hl : 1 ≤ l) (hst : Good b s t) :
    ConicPt b (Θ b l s t) := by
  have h3 := w3_ne_zero hb hst.2.2
  have key : (Θ b l s t).1 ^ 2 - 4 * b * (Θ b l s t).2 ^ 2 = (l * w3 b s t) ^ 2 := by
    simp only [Θ]
    have e : (l * Int.sign (w3 b s t) * w1 b s t) ^ 2 - 4 * b * (l * Int.sign (w3 b s t) *
        w2 b s t) ^ 2 = l ^ 2 * Int.sign (w3 b s t) ^ 2 *
          (w1 b s t ^ 2 - 4 * b * w2 b s t ^ 2) := by ring
    rw [e, sign_sq h3, w_identity hb]; ring
  refine ⟨?_, ?_⟩
  · rw [key]; exact pow_ne_zero 2 (mul_ne_zero (by omega) h3)
  · rw [key]; exact ⟨l * w3 b s t, by ring⟩

lemma Θ_sq (hb : b ≠ 0) (l s t : ℤ) (h3 : w3 b s t ≠ 0) :
    (Θ b l s t).1 ^ 2 - 4 * b * (Θ b l s t).2 ^ 2 = (l * w3 b s t) ^ 2 := by
  simp only [Θ]
  have e : (l * Int.sign (w3 b s t) * w1 b s t) ^ 2 - 4 * b * (l * Int.sign (w3 b s t) *
      w2 b s t) ^ 2 = l ^ 2 * Int.sign (w3 b s t) ^ 2 *
        (w1 b s t ^ 2 - 4 * b * w2 b s t ^ 2) := by ring
  rw [e, sign_sq h3, w_identity hb]; ring

/-- Two coprime normalized proportional pairs are equal. -/
lemma eq_of_proportional {s₁ t₁ s₂ t₂ : ℤ} (h₁ : Int.gcd s₁ t₁ = 1) (h₂ : Int.gcd s₂ t₂ = 1)
    (n₁ : Norm s₁ t₁) (n₂ : Norm s₂ t₂) (h : s₁ * t₂ = s₂ * t₁) : s₁ = s₂ ∧ t₁ = t₂ := by
  rcases n₁ with p₁ | ⟨rfl, rfl⟩ <;> rcases n₂ with p₂ | ⟨rfl, rfl⟩
  · have d1 : s₁ ∣ s₂ := Int.dvd_of_dvd_mul_left_of_gcd_one (show s₁ ∣ s₂ * t₁ from ⟨t₂, h.symm⟩)
      h₁
    have d2 : s₂ ∣ s₁ := Int.dvd_of_dvd_mul_left_of_gcd_one (show s₂ ∣ s₁ * t₂ from ⟨t₁, h⟩) h₂
    have hs : s₁ = s₂ := Int.dvd_antisymm p₁.le p₂.le d1 d2
    subst hs
    exact ⟨rfl, (mul_left_cancel₀ p₁.ne' h).symm⟩
  · simp at h; omega
  · simp at h; omega
  · exact ⟨rfl, rfl⟩

/-- **Injectivity** of the parametrization. -/
theorem Θ_inj (hb : b ≠ 0) {l₁ s₁ t₁ l₂ s₂ t₂ : ℤ} (hl₁ : 1 ≤ l₁) (hl₂ : 1 ≤ l₂)
    (h₁ : Good b s₁ t₁) (h₂ : Good b s₂ t₂) (h : Θ b l₁ s₁ t₁ = Θ b l₂ s₂ t₂) :
    l₁ = l₂ ∧ s₁ = s₂ ∧ t₁ = t₂ := by
  have h31 := w3_ne_zero hb h₁.2.2
  have h32 := w3_ne_zero hb h₂.2.2
  set c₁ := l₁ * Int.sign (w3 b s₁ t₁)
  set c₂ := l₂ * Int.sign (w3 b s₂ t₂)
  have hX : c₁ * w1 b s₁ t₁ = c₂ * w1 b s₂ t₂ := congrArg Prod.fst h
  have hY : c₁ * w2 b s₁ t₁ = c₂ * w2 b s₂ t₂ := congrArg Prod.snd h
  -- the `Z` coordinates agree
  have hZ : c₁ * w3 b s₁ t₁ = c₂ * w3 b s₂ t₂ := by
    have e1 := Θ_sq hb l₁ s₁ t₁ h31
    have e2 := Θ_sq hb l₂ s₂ t₂ h32
    rw [h, e2] at e1
    have a1 : c₁ * w3 b s₁ t₁ = l₁ * |w3 b s₁ t₁| := by
      simp only [c₁]; rw [mul_assoc, sign_mul_self]
    have a2 : c₂ * w3 b s₂ t₂ = l₂ * |w3 b s₂ t₂| := by
      simp only [c₂]; rw [mul_assoc, sign_mul_self]
    rw [a1, a2]
    have p1 : 0 ≤ l₁ * |w3 b s₁ t₁| := by positivity
    have p2 : 0 ≤ l₂ * |w3 b s₂ t₂| := by positivity
    have : (l₁ * |w3 b s₁ t₁|) ^ 2 = (l₂ * |w3 b s₂ t₂|) ^ 2 := by
      rw [mul_pow, mul_pow, sq_abs, sq_abs, ← mul_pow, ← mul_pow]; exact e1.symm
    nlinarith [sq_nonneg (l₁ * |w3 b s₁ t₁| - l₂ * |w3 b s₂ t₂|),
      sq_nonneg (l₁ * |w3 b s₁ t₁| + l₂ * |w3 b s₂ t₂|)]
  -- clear denominators
  set g₁ := gB b s₁
  set g₂ := gB b s₂
  set k₁ := c₁ * g₂
  set k₂ := c₂ * g₁
  have E1 : k₁ * (s₁ ^ 2 + b * t₁ ^ 2) = k₂ * (s₂ ^ 2 + b * t₂ ^ 2) := by
    rw [← gB_mul_w1 (b := b) s₁ t₁, ← gB_mul_w1 (b := b) s₂ t₂]
    have : k₁ * (g₁ * w1 b s₁ t₁) = g₁ * g₂ * (c₁ * w1 b s₁ t₁) := by simp only [k₁]; ring
    rw [this, hX]; simp only [k₂]; ring
  have E2 : k₁ * (s₁ * t₁) = k₂ * (s₂ * t₂) := by
    rw [← gB_mul_w2 (b := b) s₁ t₁, ← gB_mul_w2 (b := b) s₂ t₂]
    have : k₁ * (g₁ * w2 b s₁ t₁) = g₁ * g₂ * (c₁ * w2 b s₁ t₁) := by simp only [k₁]; ring
    rw [this, hY]; simp only [k₂]; ring
  have E3 : k₁ * (s₁ ^ 2 - b * t₁ ^ 2) = k₂ * (s₂ ^ 2 - b * t₂ ^ 2) := by
    rw [← gB_mul_w3 (b := b) s₁ t₁, ← gB_mul_w3 (b := b) s₂ t₂]
    have : k₁ * (g₁ * w3 b s₁ t₁) = g₁ * g₂ * (c₁ * w3 b s₁ t₁) := by simp only [k₁]; ring
    rw [this, hZ]; simp only [k₂]; ring
  have Es : k₁ * s₁ ^ 2 = k₂ * s₂ ^ 2 := by
    have : 2 * (k₁ * s₁ ^ 2) = 2 * (k₂ * s₂ ^ 2) := by linear_combination E1 + E3
    linarith
  have Et : k₁ * t₁ ^ 2 = k₂ * t₂ ^ 2 := by
    have : (2 * b) * (k₁ * t₁ ^ 2 - k₂ * t₂ ^ 2) = 0 := by linear_combination E1 - E3
    rcases mul_eq_zero.1 this with h | h
    · exact absurd (by linarith : b = 0) hb
    · linarith
  have hk₁ : k₁ ≠ 0 := by
    simp only [k₁, c₁]
    exact mul_ne_zero (mul_ne_zero (by omega) ((fun h => h31 (Int.sign_eq_zero_iff_zero.1 h))))
      (gB_pos hb s₂).ne'
  have hk₂ : k₂ ≠ 0 := by
    simp only [k₂, c₂]
    exact mul_ne_zero (mul_ne_zero (by omega) ((fun h => h32 (Int.sign_eq_zero_iff_zero.1 h))))
      (gB_pos hb s₁).ne'
  have hprop : s₁ * t₂ = s₂ * t₁ := by
    have : k₁ * k₂ * (s₁ * t₂ - s₂ * t₁) ^ 2 = 0 := by
      linear_combination (k₂ * t₂ ^ 2) * Es + (k₂ * s₂ ^ 2) * Et - 2 * (k₂ * (s₂ * t₂)) * E2
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h (mul_ne_zero hk₁ hk₂)
    · have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h
      linarith
  obtain ⟨rfl, rfl⟩ := eq_of_proportional h₁.1 h₂.1 h₁.2.1 h₂.2.1 hprop
  refine ⟨?_, rfl, rfl⟩
  have : c₁ = c₂ := mul_right_cancel₀ h31 hZ
  simp only [c₁, c₂] at this
  exact mul_right_cancel₀ ((fun h => h31 (Int.sign_eq_zero_iff_zero.1 h))) this

lemma Θ_of_eq {X Y Z c s t : ℤ} (hZ : 0 < Z) (hX : X = c * w1 b s t) (hY : Y = c * w2 b s t)
    (hZ' : Z = c * w3 b s t) : Θ b |c| s t = (X, Y) ∧ 1 ≤ |c| ∧ w3 b s t ≠ 0 := by
  have hc : c ≠ 0 := by rintro rfl; simp at hZ'; omega
  have h3 : w3 b s t ≠ 0 := by rintro h; rw [h, mul_zero] at hZ'; omega
  have hsign : Int.sign c = Int.sign (w3 b s t) := by
    have : Int.sign (c * w3 b s t) = 1 := by rw [← hZ']; exact Int.sign_eq_one_of_pos hZ
    rw [Int.sign_mul] at this
    rcases lt_or_gt_of_ne hc with h | h <;> rcases lt_or_gt_of_ne h3 with h' | h' <;>
      simp_all [Int.sign_eq_neg_one_of_neg, Int.sign_eq_one_of_pos]
  have habs : |c| * Int.sign (w3 b s t) = c := by
    rw [← hsign, mul_comm]; exact Int.sign_mul_abs c
  refine ⟨?_, Int.one_le_abs hc, h3⟩
  simp only [Θ, habs, hX, hY]

lemma w_neg (s t : ℤ) :
    w1 b (-s) (-t) = w1 b s t ∧ w2 b (-s) (-t) = w2 b s t ∧ w3 b (-s) (-t) = w3 b s t := by
  have hg : gB b (-s) = gB b s := by unfold gB; rw [Int.neg_gcd]
  unfold w1 w2 w3
  rw [hg]
  refine ⟨by ring_nf, by ring_nf, by ring_nf⟩

/-- **Surjectivity** of the parametrization. -/
theorem Θ_surj (hb : b ≠ 0) {p : ℤ × ℤ} (hp : ConicPt b p) :
    ∃ l s t : ℤ, 1 ≤ l ∧ Good b s t ∧ Θ b l s t = p := by
  obtain ⟨hne, r, hr⟩ := hp
  set X := p.1
  set Y := p.2
  set Z := |r|
  have hr0 : r ≠ 0 := by rintro rfl; simp at hr; exact hne hr
  have hZ0 : 0 < Z := abs_pos.2 hr0
  have hZsq : X ^ 2 - 4 * b * Y ^ 2 = Z ^ 2 := by rw [hr, sq_abs]; ring
  -- parity
  have hev : Even (X + Z) := by
    have h1 : Even ((X + Z) * (X - Z)) := ⟨2 * b * Y ^ 2, by linear_combination hZsq⟩
    rcases Int.even_mul.1 h1 with h | h
    · exact h
    · have : X + Z = (X - Z) + 2 * Z := by ring
      rw [this]; exact h.add (even_two_mul Z)
  obtain ⟨u, hu⟩ := hev
  set v := X - u
  have huv : u * v = b * Y ^ 2 := by
    have : 4 * (u * v) = 4 * (b * Y ^ 2) := by
      simp only [v]; linear_combination hZsq + (Z - X + 2 * u) * hu
    linarith
  have hXuv : X = u + v := by simp only [v]; ring
  have hZuv : Z = u - v := by simp only [v]; linarith
  rcases eq_or_ne u 0 with hu0 | hu0
  · -- the special point `(−Z, 0)`
    have hY0 : Y = 0 := by
      rw [hu0, zero_mul] at huv
      rcases mul_eq_zero.1 huv.symm with h | h
      · exact absurd h hb
      · exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h
    have hg : gB b 0 = |b| := by unfold gB; rw [Int.gcd_zero_left]; exact Int.natCast_natAbs b
    have hb' : |b| ≠ 0 := abs_ne_zero.2 hb
    have hw1 : w1 b 0 1 = Int.sign b := by
      have := gB_mul_w1 (b := b) 0 1
      rw [hg] at this
      apply mul_left_cancel₀ hb'
      rw [this]; linear_combination (Int.sign_mul_abs b).symm
    have hw2 : w2 b 0 1 = 0 := by
      have := gB_mul_w2 (b := b) 0 1
      rw [hg, zero_mul] at this
      exact (mul_eq_zero.1 this).resolve_left hb'
    have hw3 : w3 b 0 1 = -Int.sign b := by
      have := gB_mul_w3 (b := b) 0 1
      rw [hg] at this
      apply mul_left_cancel₀ hb'
      rw [this]; linear_combination -(Int.sign_mul_abs b).symm
    have hsb : Int.sign b * Int.sign b = 1 := by
      have := sign_sq hb; rw [sq] at this; exact this
    have hXZ : X = -Z := by
      have h1 : v = X := by simp only [v]; rw [hu0, sub_zero]
      rw [hZuv, hu0, h1]; ring
    obtain ⟨hΘ, hl, -⟩ := Θ_of_eq (b := b) (X := X) (Y := Y) (Z := Z) (c := -Z * Int.sign b)
      (s := 0) (t := 1) hZ0
      (by rw [hw1, hXZ]; linear_combination Z * hsb)
      (by rw [hw2, hY0, mul_zero])
      (by rw [hw3]; linear_combination -Z * hsb)
    refine ⟨_, 0, 1, hl, ⟨by simp, Or.inr ⟨rfl, rfl⟩, by simpa using hb.symm⟩, ?_⟩
    rw [hΘ]
  · -- the general case
    set d : ℤ := (Int.gcd u Y : ℤ)
    have hd0 : 0 < d := by simp only [d]; exact_mod_cast Int.gcd_pos_of_ne_zero_left _ hu0
    set s₀ := u / d
    set t₀ := Y / d
    have hds : d * s₀ = u := Int.mul_ediv_cancel' (Int.gcd_dvd_left u Y)
    have hdt : d * t₀ = Y := Int.mul_ediv_cancel' (Int.gcd_dvd_right u Y)
    have hcop : Int.gcd s₀ t₀ = 1 := Int.gcd_ediv_gcd_ediv_gcd_of_ne_zero_left hu0
    have hs₀ : s₀ ≠ 0 := by rintro h; rw [h, mul_zero] at hds; exact hu0 hds.symm
    -- `s₀ v = b d t₀²`
    have hsv : s₀ * v = b * d * t₀ ^ 2 := by
      have : d * (s₀ * v) = d * (b * d * t₀ ^ 2) := by
        rw [← mul_assoc, hds, huv, ← hdt]; ring
      exact mul_left_cancel₀ hd0.ne' this
    have hdiv1 : s₀ ∣ b * d := by
      apply Int.dvd_of_dvd_mul_left_of_gcd_one (c := t₀ ^ 2)
      · exact ⟨v, by rw [← hsv]⟩
      · exact Int.gcd_pow_right_of_gcd_eq_one hcop
    set g₀ := gB b s₀
    have hdiv2 : s₀ ∣ g₀ * d := by
      have h1 : s₀ ∣ (Int.gcd (s₀ * d) (b * d) : ℤ) :=
        Int.dvd_coe_gcd (dvd_mul_right s₀ d) hdiv1
      have e : ((Int.gcd s₀ b * d.natAbs : ℕ) : ℤ) = g₀ * d := by
        rw [Nat.cast_mul, Int.natCast_natAbs, abs_of_pos hd0]; rfl
      rw [Int.gcd_mul_right, e] at h1
      exact h1
    obtain ⟨c, hc⟩ := hdiv2
    -- the identities `g₀ X = c (s₀² + b t₀²)` etc.
    have hg0 : 0 < g₀ := gB_pos hb s₀
    have hgu : g₀ * u = c * s₀ ^ 2 := by linear_combination -g₀ * hds + s₀ * hc
    have hgY : g₀ * Y = c * (s₀ * t₀) := by linear_combination -g₀ * hdt + t₀ * hc
    have hgv : g₀ * v = c * (b * t₀ ^ 2) := by
      have : s₀ * (g₀ * v) = s₀ * (c * (b * t₀ ^ 2)) := by
        linear_combination g₀ * hsv + b * t₀ ^ 2 * hc
      exact mul_left_cancel₀ hs₀ this
    have hX' : X = c * w1 b s₀ t₀ := by
      apply mul_left_cancel₀ hg0.ne'
      rw [hXuv, mul_add, hgu, hgv]
      linear_combination (-c) * gB_mul_w1 (b := b) s₀ t₀
    have hY' : Y = c * w2 b s₀ t₀ := by
      apply mul_left_cancel₀ hg0.ne'
      rw [hgY]
      linear_combination (-c) * gB_mul_w2 (b := b) s₀ t₀
    have hZ' : Z = c * w3 b s₀ t₀ := by
      apply mul_left_cancel₀ hg0.ne'
      rw [hZuv, mul_sub, hgu, hgv]
      linear_combination (-c) * gB_mul_w3 (b := b) s₀ t₀
    have hpX : p = (X, Y) := rfl
    by_cases hpos : 0 < s₀
    · obtain ⟨hΘ, hl, h3⟩ := Θ_of_eq hZ0 hX' hY' hZ'
      refine ⟨_, s₀, t₀, hl, ⟨hcop, Or.inl hpos, fun h => h3 ?_⟩, by rw [hΘ]⟩
      have := gB_mul_w3 (b := b) s₀ t₀
      rw [h, sub_self] at this
      exact (mul_eq_zero.1 this).resolve_left hg0.ne'
    · obtain ⟨e1, e2, e3⟩ := w_neg (b := b) s₀ t₀
      rw [← e1] at hX'; rw [← e2] at hY'; rw [← e3] at hZ'
      obtain ⟨hΘ, hl, h3⟩ := Θ_of_eq hZ0 hX' hY' hZ'
      have hneg : 0 < -s₀ := by omega
      refine ⟨_, -s₀, -t₀, hl, ⟨by rw [Int.neg_gcd, Int.gcd_neg]; exact hcop, Or.inl hneg,
        fun h => h3 ?_⟩, by rw [hΘ]⟩
      have := gB_mul_w3 (b := b) (-s₀) (-t₀)
      rw [h, sub_self] at this
      exact (mul_eq_zero.1 this).resolve_left (gB_pos hb _).ne'

end Conic

end BTwisted
