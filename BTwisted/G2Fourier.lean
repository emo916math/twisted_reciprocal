import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Finite Fourier analysis on `(ℤ/N)^m`, and the Fejér cutoff

The sieve of §4 is carried out with finite Fourier analysis on `(ℤ/R)^m`, `R = rad D`, together
with the Fejér weight `ψ_M(a) = #{(j, k) ∈ [0, M)² : j - k = a}`, whose exponential sums are
`|∑_{j<M} e(jθ)|² ≥ 0`. This replaces the Schwartz cutoff and Poisson summation of the paper.
-/

open Finset Complex Real

namespace BTwisted

variable {N : ℕ} [NeZero N] {m : ℕ}

/-- The pairing `⟨x, h⟩` on `(ℤ/N)^m`. -/
def dotZ (x h : Fin m → ZMod N) : ZMod N := ∑ i, x i * h i

/-- The Fourier transform on `(ℤ/N)^m`: `f̂(h) = N^{-m} ∑_x f(x) e(-⟨x,h⟩/N)`. -/
noncomputable def fhat (f : (Fin m → ZMod N) → ℂ) (h : Fin m → ZMod N) : ℂ :=
  ((N : ℂ) ^ m)⁻¹ * ∑ x, f x * ZMod.stdAddChar (-(dotZ x h))

lemma addChar_sum {ι A : Type*} [AddCommMonoid A] (ψ : AddChar A ℂ) (s : Finset ι)
    (a : ι → A) : ψ (∑ i ∈ s, a i) = ∏ i ∈ s, ψ (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih => rw [Finset.sum_insert hj, Finset.prod_insert hj, AddChar.map_add_eq_mul, ih]

lemma stdAddChar_dotZ (x h : Fin m → ZMod N) :
    (ZMod.stdAddChar (dotZ x h) : ℂ) = ∏ i, ZMod.stdAddChar (x i * h i) := by
  rw [dotZ, addChar_sum]

/-- Orthogonality of characters on `(ℤ/N)^m`. -/
lemma sum_stdAddChar_dotZ (h : Fin m → ZMod N) :
    ∑ x : Fin m → ZMod N, (ZMod.stdAddChar (dotZ x h) : ℂ) = if h = 0 then (N : ℂ) ^ m else 0 := by
  classical
  simp_rw [stdAddChar_dotZ]
  rw [← Fintype.prod_sum (fun i a => (ZMod.stdAddChar (a * h i) : ℂ))]
  simp_rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar N), ZMod.card]
  split_ifs with h0
  · simp [h0]
  · obtain ⟨i, hi⟩ : ∃ i, h i ≠ 0 := by
      by_contra hc; push_neg at hc; exact h0 (funext hc)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

lemma dotZ_sub (x y h : Fin m → ZMod N) : dotZ (x - y) h = dotZ x h - dotZ y h := by
  simp only [dotZ, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

lemma dotZ_comm (x h : Fin m → ZMod N) : dotZ x h = dotZ h x := by
  simp only [dotZ, mul_comm]

lemma dotZ_sub_right (x h k : Fin m → ZMod N) : dotZ x (h - k) = dotZ x h - dotZ x k := by
  simp only [dotZ, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

/-- Fourier inversion on `(ℤ/N)^m`. -/
theorem fourier_inversion (f : (Fin m → ZMod N) → ℂ) (x : Fin m → ZMod N) :
    ∑ h, fhat f h * ZMod.stdAddChar (dotZ x h) = f x := by
  classical
  simp only [fhat, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  have key : ∀ y : Fin m → ZMod N, ∑ h : Fin m → ZMod N,
      ((N : ℂ) ^ m)⁻¹ * (f y * ZMod.stdAddChar (-(dotZ y h))) * ZMod.stdAddChar (dotZ x h) =
      ((N : ℂ) ^ m)⁻¹ * f y * ∑ h : Fin m → ZMod N, (ZMod.stdAddChar (dotZ h (x - y)) : ℂ) := by
    intro y
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro h _
    rw [dotZ_comm h, dotZ_sub, sub_eq_add_neg, AddChar.map_add_eq_mul, dotZ_comm x, dotZ_comm y]
    ring
  simp_rw [key, sum_stdAddChar_dotZ, sub_eq_zero]
  rw [Finset.sum_eq_single x]
  · have : ((N : ℂ) ^ m) ≠ 0 := pow_ne_zero _ (by exact_mod_cast NeZero.ne N)
    simp only [if_true]; field_simp
  · intro y _ hy; simp [Ne.symm hy]
  · simp

/-- Summing a periodic function against a weight: the Fourier expansion. -/
theorem sum_periodic_weight (f : (Fin m → ZMod N) → ℂ) (S : Finset (Fin m → ℤ))
    (Φ : (Fin m → ℤ) → ℂ) :
    ∑ x ∈ S, f (fun i => (x i : ZMod N)) * Φ x =
      ∑ h, fhat f h * ∑ x ∈ S, Φ x * ZMod.stdAddChar (dotZ (fun i => (x i : ZMod N)) h) := by
  simp_rw [← fourier_inversion f, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro x _
  apply Finset.sum_congr rfl; intro h _
  ring

/-! ### The Fejér weight -/

/-- `fej M a = #{(j, k) ∈ [0, M)² : j - k = a}`. -/
def fej (M : ℕ) (a : ℤ) : ℕ :=
  ((range M ×ˢ range M).filter (fun jk : ℕ × ℕ => (jk.1 : ℤ) - jk.2 = a)).card

/-- The geometric sum `G_M(c) = ∑_{j<M} e(jc/N)`. -/
noncomputable def geomZ (M : ℕ) (c : ZMod N) : ℂ := ∑ j ∈ range M, ZMod.stdAddChar ((j : ZMod N) * c)

lemma fej_sum (M : ℕ) (c : ZMod N) :
    ∑ a ∈ Icc (-(M : ℤ)) M, (fej M a : ℂ) * ZMod.stdAddChar ((a : ZMod N) * c) =
      ((‖geomZ M c‖ ^ 2 : ℝ) : ℂ) := by
  classical
  have h1 : ∑ a ∈ Icc (-(M : ℤ)) M, (fej M a : ℂ) * ZMod.stdAddChar ((a : ZMod N) * c) =
      ∑ jk ∈ range M ×ˢ range M,
        (ZMod.stdAddChar ((((jk.1 : ℤ) - jk.2 : ℤ) : ZMod N) * c) : ℂ) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun jk : ℕ × ℕ => (jk.1 : ℤ) - jk.2)
      (t := Icc (-(M : ℤ)) M)]
    · apply Finset.sum_congr rfl
      intro a _
      rw [fej, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro jk hjk
      rw [(Finset.mem_filter.1 hjk).2]; simp
    · intro jk hjk
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hjk
      rw [Finset.mem_Icc]; omega
  rw [h1, Finset.sum_product, Complex.ofReal_pow, ← Complex.mul_conj', geomZ, map_sum,
    Finset.sum_mul_sum]
  apply Finset.sum_congr rfl; intro j _
  apply Finset.sum_congr rfl; intro k _
  rw [← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul]
  congr 1
  push_cast; ring

lemma norm_geomZ_le (M : ℕ) (c : ZMod N) : ‖geomZ M c‖ ≤ M := by
  calc ‖geomZ M c‖ ≤ ∑ j ∈ range M, ‖(ZMod.stdAddChar ((j : ZMod N) * c) : ℂ)‖ :=
        norm_sum_le _ _
    _ = M := by simp [AddChar.norm_apply]

/-- The centred absolute value `min(v, N - v)` of `c = v mod N`. -/
def cabs (c : ZMod N) : ℕ := min c.val (N - c.val)

lemma sin_ge_cabs (c : ZMod N) :
    2 * ((cabs c : ℝ) / N) ≤ Real.sin (π * (c.val / N)) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hv : c.val < N := ZMod.val_lt c
  have hv' : (c.val : ℝ) ≤ N := by exact_mod_cast hv.le
  rcases le_total c.val (N - c.val) with h | h
  · have hc : cabs c = c.val := min_eq_left h
    rw [hc]
    have h2 : (c.val : ℝ) / N ≤ 1 / 2 := by
      rw [div_le_iff₀ hN]; have : (2 * c.val : ℝ) ≤ N := by exact_mod_cast (by omega : 2 * c.val ≤ N)
      linarith
    have h0 : 0 ≤ (c.val : ℝ) / N := by positivity
    have := Real.mul_le_sin (x := π * (c.val / N)) (by positivity) (by nlinarith [Real.pi_pos])
    calc 2 * ((c.val : ℝ) / N) = 2 / π * (π * (c.val / N)) := by field_simp
      _ ≤ _ := this
  · have hc : cabs c = N - c.val := min_eq_right h
    rw [hc, Nat.cast_sub hv.le]
    have e : Real.sin (π * (c.val / N)) = Real.sin (π * ((N - c.val) / N)) := by
      rw [show π * (((N : ℝ) - c.val) / N) = π - π * (c.val / N) by field_simp]
      rw [Real.sin_pi_sub]
    rw [e]
    have h2 : ((N : ℝ) - c.val) / N ≤ 1 / 2 := by
      rw [div_le_iff₀ hN]
      have : (2 * (N - c.val) : ℕ) ≤ N := by omega
      have : (2 * ((N : ℝ) - c.val)) ≤ N := by
        have := (Nat.cast_le (α := ℝ)).2 this; push_cast [Nat.cast_sub hv.le] at this; linarith
      linarith
    have h0 : 0 ≤ ((N : ℝ) - c.val) / N := by apply div_nonneg _ hN.le; linarith
    have := Real.mul_le_sin (x := π * (((N : ℝ) - c.val) / N)) (by positivity) (by nlinarith [Real.pi_pos])
    calc 2 * (((N : ℝ) - c.val) / N) = 2 / π * (π * (((N : ℝ) - c.val) / N)) := by field_simp
      _ ≤ _ := this

lemma stdAddChar_eq_exp (c : ZMod N) :
    (ZMod.stdAddChar c : ℂ) = Complex.exp (Complex.I * ((2 * π * (c.val / N) : ℝ) : ℂ)) := by
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]
  congr 1; push_cast; ring

lemma norm_stdAddChar_sub_one (c : ZMod N) :
    4 * ((cabs c : ℝ) / N) ≤ ‖(ZMod.stdAddChar c : ℂ) - 1‖ := by
  rw [stdAddChar_eq_exp, Complex.norm_exp_I_mul_ofReal_sub_one]
  have h := sin_ge_cabs c
  have hs : 0 ≤ Real.sin (π * (c.val / N)) := le_trans (by positivity) h
  rw [show 2 * π * ((c.val : ℝ) / N) / 2 = π * (c.val / N) by ring, norm_mul, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_nonneg hs, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith

lemma norm_geomZ_le_inv (M : ℕ) {c : ZMod N} (hc : c ≠ 0) :
    ‖geomZ M c‖ * (2 * ((cabs c : ℝ) / N)) ≤ 1 := by
  set ω : ℂ := ZMod.stdAddChar c
  have hG : geomZ M c = ∑ j ∈ range M, ω ^ j := by
    apply Finset.sum_congr rfl; intro j _
    rw [← nsmul_eq_mul, AddChar.map_nsmul_eq_pow]
  have hgeom : geomZ M c * (ω - 1) = ω ^ M - 1 := by rw [hG, geom_sum_mul]
  have hω : ‖ω‖ = 1 := AddChar.norm_apply _ _
  have h2 : ‖ω ^ M - 1‖ ≤ 2 := by
    calc ‖ω ^ M - 1‖ ≤ ‖ω ^ M‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_pow, hω]; norm_num
  have h4 := norm_stdAddChar_sub_one c
  have hG0 := norm_nonneg (geomZ M c)
  have := congrArg norm hgeom
  rw [norm_mul] at this
  nlinarith

/-- `|G_M(c)|² ≤ 4M² / (1 + M·|c|_N/N)²`. -/
lemma norm_geomZ_sq_le (M : ℕ) (c : ZMod N) :
    ‖geomZ M c‖ ^ 2 ≤ 4 * (M : ℝ) ^ 2 / (1 + M * ((cabs c : ℝ) / N)) ^ 2 := by
  set t : ℝ := (cabs c : ℝ) / N
  have ht : 0 ≤ t := by positivity
  have hM := norm_geomZ_le M c
  have hG0 := norm_nonneg (geomZ M c)
  rw [le_div_iff₀ (by positivity)]
  rcases le_total (M * t) 1 with h | h
  · calc ‖geomZ M c‖ ^ 2 * (1 + M * t) ^ 2 ≤ (M : ℝ) ^ 2 * 2 ^ 2 := by
          apply mul_le_mul (pow_le_pow_left₀ hG0 hM 2) (pow_le_pow_left₀ (by positivity)
            (by linarith) 2) (by positivity) (by positivity)
      _ = _ := by ring
  · have hc : c ≠ 0 := by
      rintro rfl
      simp [t, cabs] at h
      linarith
    have h1 := norm_geomZ_le_inv M hc
    have : ‖geomZ M c‖ * t ≤ 1 / 2 := by simp only [t]; linarith
    have h3 : 1 + M * t ≤ 2 * (M * t) := by linarith
    calc ‖geomZ M c‖ ^ 2 * (1 + M * t) ^ 2 ≤ ‖geomZ M c‖ ^ 2 * (2 * (M * t)) ^ 2 := by
          gcongr
      _ = 4 * (M : ℝ) ^ 2 * (‖geomZ M c‖ * t) ^ 2 := by ring
      _ ≤ 4 * (M : ℝ) ^ 2 * (1 / 2) ^ 2 := by gcongr
      _ ≤ 4 * (M : ℝ) ^ 2 := by nlinarith

/-! ### Chinese remainder theorem for Fourier transforms -/

section CRT

variable {a b : ℕ} [NeZero a] [NeZero b]

lemma crt_fst (hab : a.Coprime b) (z : ZMod (a * b)) :
    (ZMod.chineseRemainder hab z).1 = (ZMod.cast z : ZMod a) := by
  have : (ZMod.chineseRemainder hab z) =
      ZMod.castHom (show a.lcm b ∣ a * b by simp [Nat.lcm_dvd_iff]) (ZMod a × ZMod b) z := rfl
  rw [this, ZMod.castHom_apply]
  rw [← ZMod.natCast_zmod_val z, ZMod.cast_natCast (show a.lcm b ∣ a * b by
    simp [Nat.lcm_dvd_iff]), ZMod.cast_natCast (dvd_mul_right a b)]
  rfl

lemma crt_snd (hab : a.Coprime b) (z : ZMod (a * b)) :
    (ZMod.chineseRemainder hab z).2 = (ZMod.cast z : ZMod b) := by
  have : (ZMod.chineseRemainder hab z) =
      ZMod.castHom (show a.lcm b ∣ a * b by simp [Nat.lcm_dvd_iff]) (ZMod a × ZMod b) z := rfl
  rw [this, ZMod.castHom_apply]
  rw [← ZMod.natCast_zmod_val z, ZMod.cast_natCast (show a.lcm b ∣ a * b by
    simp [Nat.lcm_dvd_iff]), ZMod.cast_natCast (dvd_mul_left b a)]
  rfl

/-- Splitting the standard character along `ℤ/ab ≅ ℤ/a × ℤ/b`. -/
lemma stdAddChar_crt (hab : a.Coprime b) (z : ZMod (a * b)) :
    (ZMod.stdAddChar z : ℂ) =
      ZMod.stdAddChar ((Nat.gcdB a b : ZMod a) * (ZMod.cast z : ZMod a)) *
      ZMod.stdAddChar ((Nat.gcdA a b : ZMod b) * (ZMod.cast z : ZMod b)) := by
  set k : ℤ := (z.val : ℤ)
  have hz : z = (k : ZMod (a * b)) := by simp [k]
  have hza : (ZMod.cast z : ZMod a) = (k : ZMod a) := by
    rw [hz, ZMod.cast_intCast (dvd_mul_right a b)]
  have hzb : (ZMod.cast z : ZMod b) = (k : ZMod b) := by
    rw [hz, ZMod.cast_intCast (dvd_mul_left b a)]
  rw [hza, hzb, hz, ← Int.cast_mul, ← Int.cast_mul, ZMod.stdAddChar_coe, ZMod.stdAddChar_coe,
    ZMod.stdAddChar_coe, ← Complex.exp_add]
  congr 1
  have hbez : ((a.gcd b : ℕ) : ℤ) = a * Nat.gcdA a b + b * Nat.gcdB a b := Nat.gcd_eq_gcd_ab a b
  rw [hab.gcd_eq_one] at hbez
  have ha : (a : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne a
  have hb : (b : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne b
  have hbez' : (1 : ℂ) = a * (Nat.gcdA a b : ℂ) + b * (Nat.gcdB a b : ℂ) := by
    exact_mod_cast hbez
  push_cast
  rw [div_add_div _ _ ha hb, div_eq_div_iff (mul_ne_zero ha hb) (mul_ne_zero ha hb)]
  linear_combination (2 * π * I * k * (a * b)) * hbez'

lemma dotZ_cast {d n : ℕ} (hd : d ∣ n) (x h : Fin m → ZMod n) :
    (ZMod.cast (dotZ x h) : ZMod d) = dotZ (fun i => (ZMod.cast (x i) : ZMod d))
      (fun i => (ZMod.cast (h i) : ZMod d)) := by
  have := map_sum (ZMod.castHom hd (ZMod d)) (fun i => x i * h i) Finset.univ
  simp only [ZMod.castHom_apply, map_mul] at this
  simp only [dotZ]
  rw [this]

lemma dotZ_smul_right {n : ℕ} (c : ZMod n) (x h : Fin m → ZMod n) :
    c * dotZ x h = dotZ x (fun i => c * h i) := by
  simp only [dotZ, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _; ring

/-- The Fourier transform of a product of an `a`-periodic and a `b`-periodic function. -/
theorem fhat_crt (hab : a.Coprime b) (f : (Fin m → ZMod a) → ℂ) (g : (Fin m → ZMod b) → ℂ)
    (h : Fin m → ZMod (a * b)) :
    fhat (fun y : Fin m → ZMod (a * b) =>
        f (fun i => ZMod.cast (y i)) * g (fun i => ZMod.cast (y i))) h =
      fhat f (fun i => (Nat.gcdB a b : ZMod a) * ZMod.cast (h i)) *
      fhat g (fun i => (Nat.gcdA a b : ZMod b) * ZMod.cast (h i)) := by
  classical
  let e : (Fin m → ZMod (a * b)) ≃ (Fin m → ZMod a) × (Fin m → ZMod b) :=
    (Equiv.piCongrRight fun _ => (ZMod.chineseRemainder hab).toEquiv).trans
      (Equiv.arrowProdEquivProdArrow _ _ _)
  have he : ∀ y, e y = (fun i => (ZMod.cast (y i) : ZMod a), fun i => (ZMod.cast (y i) : ZMod b)) := by
    intro y
    ext i
    · exact crt_fst hab (y i)
    · exact crt_snd hab (y i)
  have hcard : ((((a * b : ℕ)) : ℂ) ^ m)⁻¹ = ((a : ℂ) ^ m)⁻¹ * ((b : ℂ) ^ m)⁻¹ := by
    push_cast; rw [mul_pow, mul_inv]
  set A : (Fin m → ZMod a) → ℂ := fun u =>
    f u * ZMod.stdAddChar (-(dotZ u (fun i => (Nat.gcdB a b : ZMod a) * ZMod.cast (h i))))
  set B : (Fin m → ZMod b) → ℂ := fun v =>
    g v * ZMod.stdAddChar (-(dotZ v (fun i => (Nat.gcdA a b : ZMod b) * ZMod.cast (h i))))
  have hterm : ∀ y : Fin m → ZMod (a * b),
      f (fun i => ZMod.cast (y i)) * g (fun i => ZMod.cast (y i)) *
        ZMod.stdAddChar (-(dotZ y h)) = A (e y).1 * B (e y).2 := by
    intro y
    rw [he, stdAddChar_crt hab]
    simp only [A, B]
    have h1 : (ZMod.cast (-(dotZ y h)) : ZMod a) = -(dotZ (fun i => (ZMod.cast (y i) : ZMod a))
        (fun i => (ZMod.cast (h i) : ZMod a))) := by
      rw [← dotZ_cast (dvd_mul_right a b)]
      exact map_neg (ZMod.castHom (dvd_mul_right a b) (ZMod a)) _
    have h2 : (ZMod.cast (-(dotZ y h)) : ZMod b) = -(dotZ (fun i => (ZMod.cast (y i) : ZMod b))
        (fun i => (ZMod.cast (h i) : ZMod b))) := by
      rw [← dotZ_cast (dvd_mul_left b a)]
      exact map_neg (ZMod.castHom (dvd_mul_left b a) (ZMod b)) _
    rw [h1, h2, mul_neg, mul_neg, dotZ_smul_right, dotZ_smul_right]
    ring
  simp only [fhat]
  simp_rw [hterm]
  rw [Fintype.sum_equiv e (fun y => A (e y).1 * B (e y).2) (fun p => A p.1 * B p.2)
    (fun _ => rfl), Fintype.sum_prod_type, ← Finset.sum_mul_sum, hcard]
  ring

end CRT

/-! ### The sieve inequality -/

lemma fej_ge (M : ℕ) {a : ℤ} (ha : |a| ≤ M) : (M : ℤ) - |a| ≤ fej M a := by
  classical
  rcases le_total 0 a with h0 | h0
  · obtain ⟨t, rfl⟩ : ∃ t : ℕ, a = t := ⟨a.toNat, by omega⟩
    have htM : t ≤ M := by rw [abs_of_nonneg h0] at ha; exact_mod_cast ha
    have : M - t ≤ fej M t := by
      rw [fej]
      calc M - t = ((range (M - t)).image (fun k => (k + t, k))).card := by
            rw [Finset.card_image_of_injective _ (fun x y hxy => by simpa using hxy), card_range]
        _ ≤ _ := by
            apply Finset.card_le_card
            intro jk hjk
            simp only [Finset.mem_image, Finset.mem_range] at hjk
            obtain ⟨k, hk, rfl⟩ := hjk
            simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
            refine ⟨⟨by omega, by omega⟩, by push_cast; ring⟩
    rw [abs_of_nonneg h0]; push_cast; omega
  · obtain ⟨t, ht⟩ : ∃ t : ℕ, a = -(t : ℤ) := ⟨(-a).toNat, by omega⟩
    subst ht
    have htM : t ≤ M := by rw [abs_neg, abs_of_nonneg (by positivity)] at ha; exact_mod_cast ha
    have : M - t ≤ fej M (-(t : ℤ)) := by
      rw [fej]
      calc M - t = ((range (M - t)).image (fun k => (k, k + t))).card := by
            rw [Finset.card_image_of_injective _ (fun x y hxy => by simpa using hxy), card_range]
        _ ≤ _ := by
            apply Finset.card_le_card
            intro jk hjk
            simp only [Finset.mem_image, Finset.mem_range] at hjk
            obtain ⟨k, hk, rfl⟩ := hjk
            simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
            refine ⟨⟨by omega, by omega⟩, by push_cast; ring⟩
    rw [abs_neg, abs_of_nonneg (by positivity)]; push_cast; omega

lemma sum_fej_prod (M : ℕ) (h : Fin m → ZMod N) :
    ∑ x ∈ Fintype.piFinset (fun _ : Fin m => Icc (-(M : ℤ)) M),
        ((∏ i, (fej M (x i) : ℂ)) * ZMod.stdAddChar (dotZ (fun i => (x i : ZMod N)) h)) =
      ∏ i, ((‖geomZ M (h i)‖ ^ 2 : ℝ) : ℂ) := by
  simp_rw [← fej_sum, stdAddChar_dotZ, ← Finset.prod_mul_distrib]
  rw [Finset.prod_univ_sum]

/-- **The sieve inequality.** If `W ≥ 0` is `N`-periodic and `≥ 1` on a finite set `T` of points
with coordinates in `[-L, L]`, then `#T · L^m ≤ ∑_h |Ŵ(h)| ∏_i 16L²/(1 + 2L|h_i|_N/N)²`. -/
theorem sieve_bound (W : (Fin m → ZMod N) → ℝ) (hW : ∀ y, 0 ≤ W y) (T : Finset (Fin m → ℤ))
    (L : ℕ) (hT : ∀ x ∈ T, ∀ i, |x i| ≤ L) (hWT : ∀ x ∈ T, 1 ≤ W (fun i => (x i : ZMod N))) :
    (T.card : ℝ) * (L : ℝ) ^ m ≤ ∑ h, ‖fhat (fun y => (W y : ℂ)) h‖ *
      ∏ i, (4 * ((2 * L : ℕ) : ℝ) ^ 2 / (1 + (2 * L : ℕ) * ((cabs (h i) : ℝ) / N)) ^ 2) := by
  classical
  set M := 2 * L
  set S := Fintype.piFinset (fun _ : Fin m => Icc (-(M : ℤ)) M)
  set Φ : (Fin m → ℤ) → ℝ := fun x => ∏ i, (fej M (x i) : ℝ)
  have hΦ0 : ∀ x, 0 ≤ Φ x := fun x => Finset.prod_nonneg fun i _ => by positivity
  have hTS : T ⊆ S := by
    intro x hx
    rw [Fintype.mem_piFinset]; intro i
    have := hT x hx i
    rw [Finset.mem_Icc]; constructor <;> [skip; skip] <;> (have := abs_le.1 this; push_cast [M]; omega)
  have hΦT : ∀ x ∈ T, (L : ℝ) ^ m ≤ Φ x := by
    intro x hx
    rw [← Finset.card_fin m, ← Finset.prod_const]
    apply Finset.prod_le_prod₀ (fun _ _ => by positivity)
    intro i _
    have h1 := hT x hx i
    have h1' := abs_le.1 h1
    have h2 := fej_ge M (a := x i) (by rw [abs_le]; push_cast [M]; constructor <;> omega)
    have h4 : (M : ℤ) - |x i| ≥ L := by
      rcases abs_cases (x i) with ⟨h5, _⟩ | ⟨h5, _⟩ <;> rw [h5] <;> push_cast [M] <;> omega
    have h3 : (L : ℤ) ≤ fej M (x i) := le_trans h4 h2
    exact_mod_cast h3
  have hlow : (T.card : ℝ) * (L : ℝ) ^ m ≤ ∑ x ∈ S, W (fun i => (x i : ZMod N)) * Φ x := by
    calc (T.card : ℝ) * (L : ℝ) ^ m = ∑ x ∈ T, (L : ℝ) ^ m := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ T, W (fun i => (x i : ZMod N)) * Φ x := by
          apply Finset.sum_le_sum; intro x hx
          calc (L : ℝ) ^ m = 1 * (L : ℝ) ^ m := (one_mul _).symm
            _ ≤ _ := mul_le_mul (hWT x hx) (hΦT x hx) (by positivity) (hW _)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hTS
          (fun x _ _ => mul_nonneg (hW _) (hΦ0 x))
  have hexp := sum_periodic_weight (fun y => (W y : ℂ)) S (fun x => (Φ x : ℂ))
  have hR : ((∑ x ∈ S, W (fun i => (x i : ZMod N)) * Φ x : ℝ) : ℂ) =
      ∑ h, fhat (fun y => (W y : ℂ)) h * ∏ i, ((‖geomZ M (h i)‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    rw [hexp]
    apply Finset.sum_congr rfl; intro h _
    congr 1
    have := sum_fej_prod (N := N) M h
    push_cast at this
    rw [← this]
    apply Finset.sum_congr rfl; intro x _
    simp only [Φ]; push_cast; rfl
  have hnorm : ∑ x ∈ S, W (fun i => (x i : ZMod N)) * Φ x ≤
      ∑ h, ‖fhat (fun y => (W y : ℂ)) h‖ * ∏ i, ‖geomZ M (h i)‖ ^ 2 := by
    have := congrArg norm hR
    rw [Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun x _ =>
      mul_nonneg (hW _) (hΦ0 x))] at this
    rw [this]
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    apply Finset.sum_congr rfl; intro h _
    rw [norm_mul, norm_prod]
    congr 1
    apply Finset.prod_congr rfl; intro i _
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  refine hlow.trans (hnorm.trans ?_)
  apply Finset.sum_le_sum; intro h _
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply Finset.prod_le_prod₀ (fun _ _ => by positivity)
  intro i _
  exact norm_geomZ_sq_le M (h i)

/-! ### Products over primes -/

lemma cast_cast_dvd {n k d : ℕ} (hn : n ∣ k) (hk : k ∣ d) (x : ZMod d) :
    (ZMod.cast (ZMod.cast x : ZMod k) : ZMod n) = ZMod.cast x := by
  have := congrArg (fun φ : ZMod d →+* ZMod n => φ x) (ZMod.castHom_comp hn hk)
  simp only [RingHom.comp_apply, ZMod.castHom_apply] at this
  exact this

lemma isUnit_gcdB {a b : ℕ} (hab : a.Coprime b) : IsUnit (Nat.gcdB a b : ZMod a) := by
  have h : ((a.gcd b : ℕ) : ℤ) = a * Nat.gcdA a b + b * Nat.gcdB a b := Nat.gcd_eq_gcd_ab a b
  rw [hab.gcd_eq_one] at h
  have h' := congrArg (fun z : ℤ => (z : ZMod a)) h
  push_cast at h'
  rw [ZMod.natCast_self, zero_mul, zero_add] at h'
  exact isUnit_iff_exists_inv.2 ⟨(b : ZMod a), by rw [mul_comm]; exact h'.symm⟩

lemma isUnit_gcdA {a b : ℕ} (hab : a.Coprime b) : IsUnit (Nat.gcdA a b : ZMod b) := by
  have h : ((a.gcd b : ℕ) : ℤ) = a * Nat.gcdA a b + b * Nat.gcdB a b := Nat.gcd_eq_gcd_ab a b
  rw [hab.gcd_eq_one] at h
  have h' := congrArg (fun z : ℤ => (z : ZMod b)) h
  push_cast at h'
  rw [ZMod.natCast_self, zero_mul, add_zero] at h'
  exact isUnit_iff_exists_inv.2 ⟨(a : ZMod b), by rw [mul_comm]; exact h'.symm⟩

/-- **Factorization of Fourier bounds over the primes of a squarefree modulus.** -/
theorem fhat_prod_bound (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (w : ∀ p : ℕ, (Fin m → ZMod p) → ℂ) (B : ∀ p : ℕ, (Fin m → ZMod p) → ℝ)
    (hB : ∀ p (hp : p ∈ P), haveI : NeZero p := ⟨(hP p hp).ne_zero⟩;
      ∀ y, ‖fhat (N := p) (w p) y‖ ≤ B p y)
    (hBu : ∀ p ∈ P, ∀ u : ZMod p, IsUnit u → ∀ y, B p (fun i => u * y i) = B p y) :
    ∀ (N : ℕ) [NeZero N], N = ∏ p ∈ P, p → ∀ h : Fin m → ZMod N,
      ‖fhat (fun y : Fin m → ZMod N => ∏ p ∈ P, w p (fun i => ZMod.cast (y i))) h‖ ≤
        ∏ p ∈ P, B p (fun i => ZMod.cast (h i)) := by
  classical
  induction P using Finset.induction_on with
  | empty =>
    intro N _ hN h
    simp only [Finset.prod_empty] at hN ⊢
    subst hN
    have : h = 0 := Subsingleton.elim _ _
    subst this
    simp only [fhat, Nat.cast_one, one_pow, inv_one, one_mul]
    rw [Fintype.sum_unique]
    simp
  | insert q P hq ih =>
    intro N _ hN h
    have hq' : q.Prime := hP q (Finset.mem_insert_self q P)
    have hP' : ∀ p ∈ P, p.Prime := fun p hp => hP p (Finset.mem_insert_of_mem hp)
    rw [Finset.prod_insert hq] at hN
    set N' := ∏ p ∈ P, p
    haveI : NeZero q := ⟨hq'.ne_zero⟩
    haveI : NeZero N' := ⟨Finset.prod_ne_zero_iff.2 fun p hp => (hP' p hp).ne_zero⟩
    have hcop : q.Coprime N' := by
      apply Nat.Coprime.prod_right
      intro p hp
      exact (Nat.coprime_primes hq' (hP' p hp)).2 (fun h => hq (h ▸ hp))
    subst hN
    have hdvd : ∀ p ∈ P, p ∣ N' := fun p hp => Finset.dvd_prod_of_mem _ hp
    have hfun : (fun y : Fin m → ZMod (q * N') =>
        ∏ p ∈ insert q P, w p (fun i => ZMod.cast (y i))) =
        fun y => w q (fun i => ZMod.cast (y i)) *
          (fun z : Fin m → ZMod N' => ∏ p ∈ P, w p (fun i => ZMod.cast (z i)))
            (fun i => ZMod.cast (y i)) := by
      funext y
      rw [Finset.prod_insert hq]
      congr 1
      apply Finset.prod_congr rfl; intro p hp
      congr 1; funext i
      exact (cast_cast_dvd (hdvd p hp) (dvd_mul_left N' q) (y i)).symm
    rw [hfun]
    erw [fhat_crt hcop (w q) (fun z : Fin m → ZMod N' => ∏ p ∈ P, w p (fun i => ZMod.cast (z i)))]
    rw [norm_mul, Finset.prod_insert hq]
    have hB1 := hB q (Finset.mem_insert_self q P) (fun i => (Nat.gcdB q N' : ZMod q) * ZMod.cast (h i))
    rw [hBu q (Finset.mem_insert_self q P) _ (isUnit_gcdB hcop)] at hB1
    have hB2 := ih hP' (fun p hp => hB p (Finset.mem_insert_of_mem hp))
      (fun p hp => hBu p (Finset.mem_insert_of_mem hp)) N' rfl
      (fun i => (Nat.gcdA q N' : ZMod N') * ZMod.cast (h i))
    have e2 : ∏ p ∈ P, B p (fun i => ZMod.cast ((Nat.gcdA q N' : ZMod N') * ZMod.cast (h i))) =
        ∏ p ∈ P, B p (fun i => ZMod.cast (h i)) := by
      apply Finset.prod_congr rfl; intro p hp
      have hu : IsUnit (ZMod.cast (Nat.gcdA q N' : ZMod N') : ZMod p) :=
        (isUnit_gcdA hcop).map (ZMod.castHom (hdvd p hp) (ZMod p))
      have : (fun i => (ZMod.cast ((Nat.gcdA q N' : ZMod N') * ZMod.cast (h i)) : ZMod p)) =
          fun i => (ZMod.cast (Nat.gcdA q N' : ZMod N') : ZMod p) *
            ZMod.cast (h i) := by
        funext i
        rw [show (ZMod.cast ((Nat.gcdA q N' : ZMod N') * ZMod.cast (h i)) : ZMod p) =
          ZMod.castHom (hdvd p hp) (ZMod p) ((Nat.gcdA q N' : ZMod N') * ZMod.cast (h i)) from rfl,
          map_mul, ZMod.castHom_apply, ZMod.castHom_apply,
          cast_cast_dvd (hdvd p hp) (dvd_mul_left N' q)]
      rw [this, hBu p (Finset.mem_insert_of_mem hp) _ hu]
    rw [e2] at hB2
    have hBq0 : 0 ≤ B q (fun i => ZMod.cast (h i)) := (norm_nonneg _).trans hB1
    exact mul_le_mul hB1 hB2 (norm_nonneg _) hBq0

/-! ### Linear changes of variables -/

open Matrix in

lemma dotZ_eq_dotProduct (x h : Fin m → ZMod N) : dotZ x h = x ⬝ᵥ h := rfl

open Matrix in

/-- `\widehat{w ∘ A}(h) = ŵ(A⁻ᵀ h)` for `A` invertible over `ℤ/N`. -/
theorem fhat_comp_mulVec (A : Matrix (Fin m) (Fin m) (ZMod N)) (hA : IsUnit A.det)
    (w : (Fin m → ZMod N) → ℂ) (h : Fin m → ZMod N) :
    fhat (fun x => w (A *ᵥ x)) h = fhat w ((A⁻¹).transpose *ᵥ h) := by
  classical
  simp only [fhat]
  congr 1
  have hAinv : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hA
  have hinvA : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hA
  let e : (Fin m → ZMod N) ≃ (Fin m → ZMod N) :=
    { toFun := fun x => A *ᵥ x, invFun := fun y => A⁻¹ *ᵥ y,
      left_inv := fun x => by simp [Matrix.mulVec_mulVec, hinvA],
      right_inv := fun y => by simp [Matrix.mulVec_mulVec, hAinv] }
  rw [← Fintype.sum_equiv e (fun x => w (A *ᵥ x) * ZMod.stdAddChar (-(dotZ x h)))
    (fun y => w y * ZMod.stdAddChar (-(dotZ y ((A⁻¹).transpose *ᵥ h))))]
  intro x
  simp only [e, Equiv.coe_fn_mk]
  congr 3
  rw [dotZ_eq_dotProduct, dotZ_eq_dotProduct, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose, Matrix.mulVec_mulVec, hinvA, Matrix.one_mulVec]

end BTwisted
