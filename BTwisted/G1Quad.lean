import BTwisted.G1Ellipsoid

/-!
# The norm coordinates in terms of the coefficients of `f = τ_b g`

For `f = τ_b g` (`deg g ≤ n`), with `uᵢ = f_{n+i}`:

* `X = evenC g = u₀ + 2 ∑_{k≥1} bᵏ u_{2k}` (`evenC_eq_Xf`),
* `Y = oddC g = ∑_{k≥0} bᵏ u_{2k+1}` (`oddC_eq_Yf`),
* `htQ g = |b|ⁿ u₀² + 2 ∑_{i≥1} |b|^{n+i} uᵢ²` (`htQ_eq_upper`).

Proof of the first two: evaluate at `s = ±√b`, where `f(s) = sⁿ g(2s) = sⁿ (X + 2sY)` and,
by reciprocity, `f(s) = sⁿ (X_f + 2s Y_f)`.
-/

open Polynomial

namespace BTwisted

section Ring

variable {R : Type*} [CommRing R]

/-- `X_f = f_n + 2 ∑_{k ≥ 1} bᵏ f_{n+2k}`. -/
noncomputable def Xf (n : ℕ) (b : R) (f : R[X]) : R :=
  ∑ k ∈ Finset.range (n / 2 + 1), (if k = 0 then 1 else 2) * b ^ k * f.coeff (n + 2 * k)

/-- `Y_f = ∑_{k ≥ 0} bᵏ f_{n+2k+1}`. -/
noncomputable def Yf (n : ℕ) (b : R) (f : R[X]) : R :=
  ∑ k ∈ Finset.range (n / 2 + 1), b ^ k * f.coeff (n + 2 * k + 1)

lemma sum_range_two_mul (F : ℕ → R) (N : ℕ) :
    ∑ i ∈ Finset.range (2 * N), F i =
      ∑ k ∈ Finset.range N, F (2 * k) + ∑ k ∈ Finset.range N, F (2 * k + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, Finset.sum_range_succ, Finset.sum_range_succ]
    ring

lemma eval_two_mul_of_sq {n : ℕ} {b : R} {g : R[X]} (hg : g.natDegree ≤ n) {s : R}
    (hs : s ^ 2 = b) : g.eval (2 * s) = evenC n b g + 2 * s * oddC n b g := by
  rw [eval_eq_sum_range' (n := 2 * (n + 1)) (by omega), sum_range_two_mul]
  simp only [evenC, oddC, Finset.mul_sum]
  rw [← hs]
  congr 1
  · apply Finset.sum_congr rfl; intro j _; rw [pow_mul]; ring
  · apply Finset.sum_congr rfl; intro j _; rw [pow_succ, pow_mul]; ring

lemma eval_tau_of_sq {n : ℕ} {b : R} {g : R[X]} (hg : g.natDegree ≤ n) {s : R}
    (hs : s ^ 2 = b) : (tau n b g).eval s = s ^ n * g.eval (2 * s) := by
  rw [tau_eq_sum, eval_finsetSum, eval_eq_sum_range' (n := n + 1) (by omega), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  simp only [tauBasis, eval_mul, eval_C, eval_pow, eval_X, eval_add, ← hs]
  have : s ^ n = s ^ (n - i) * s ^ i := by rw [← pow_add]; congr 1; omega
  rw [this]; ring

lemma eval_recipC {n : ℕ} {b : R} {f : R[X]} (hf : RecipC n b f) {s : R} (hs : s ^ 2 = b) :
    f.eval s = s ^ n * (Xf n b f + 2 * s * Yf n b f) := by
  obtain ⟨hdeg, hrec⟩ := hf
  set F : ℕ → R := fun j => f.coeff j * s ^ j
  have h1 : f.eval s = ∑ j ∈ Finset.range (n + (n + 1)), F j := by
    rw [eval_eq_sum_range' (n := n + (n + 1)) (by omega)]
  rw [h1, Finset.sum_range_add, ← Finset.sum_range_reflect]
  -- the lower half, by reciprocity
  have hlow : ∀ i ∈ Finset.range n, F (n - 1 - i) = F (n + (i + 1)) := by
    intro i hi
    rw [Finset.mem_range] at hi
    simp only [F]
    have := hrec (i + 1) (by omega)
    rw [show n - 1 - i = n - (i + 1) by omega, this, ← hs, ← pow_mul]
    have : s ^ (n + (i + 1)) = s ^ (n - (i + 1)) * s ^ (2 * (i + 1)) := by
      rw [← pow_add]; congr 1; omega
    rw [this]; ring
  rw [Finset.sum_congr rfl hlow]
  -- `∑_{i<n} F(n+i+1) = ∑_{i<n+1} F(n+i) - F n`
  have h2 : ∑ i ∈ Finset.range n, F (n + (i + 1)) =
      ∑ i ∈ Finset.range (n + 1), F (n + i) - F n := by
    rw [Finset.sum_range_succ']; simp
  rw [h2]
  -- the upper half, split by parity
  set N := n / 2 + 1
  have hext : ∑ i ∈ Finset.range (n + 1), F (n + i) = ∑ i ∈ Finset.range (2 * N), F (n + i) := by
    apply Finset.sum_subset (Finset.range_subset_range.2 (by omega))
    intro i hi hni
    rw [Finset.mem_range] at hi hni
    simp only [F]
    rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
  rw [hext, sum_range_two_mul]
  have he : ∀ k, F (n + 2 * k) = s ^ n * (b ^ k * f.coeff (n + 2 * k)) := by
    intro k; simp only [F]; rw [pow_add, pow_mul, hs]; ring
  have ho : ∀ k, F (n + (2 * k + 1)) = s ^ n * (s * (b ^ k * f.coeff (n + 2 * k + 1))) := by
    intro k; simp only [F]; rw [pow_add, pow_succ, pow_mul, hs, ← add_assoc]; ring
  simp only [he, ho, ← Finset.mul_sum]
  have hX : Xf n b f = 2 * ∑ k ∈ Finset.range N, b ^ k * f.coeff (n + 2 * k) - f.coeff n := by
    unfold Xf
    rw [Finset.sum_range_succ', Finset.sum_range_succ' (fun k => b ^ k * _), mul_add,
      Finset.mul_sum]
    simp
    ring_nf
    rw [add_comm]; congr 1
    apply Finset.sum_congr rfl; intro x _
    rw [show 2 + x * 2 + n = 2 + n + x * 2 by omega]
  rw [hX]
  simp only [F, Yf, pow_zero, mul_one, add_zero]
  ring

end Ring

/-! ### Real polynomials -/

lemma Xf_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (n : ℕ) (b : R) (f : R[X]) :
    Xf n (φ b) (f.map φ) = φ (Xf n b f) := by
  unfold Xf; rw [map_sum]
  apply Finset.sum_congr rfl; intro k _; split_ifs <;> simp [coeff_map, map_ofNat]

lemma Yf_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (n : ℕ) (b : R) (f : R[X]) :
    Yf n (φ b) (f.map φ) = φ (Yf n b f) := by
  simp [Yf, map_sum, coeff_map]

/-- `X = X_f`, `Y = Y_f` for `f = τ_b g` (real `b ≠ 0`). -/
theorem evenC_oddC_eq {n : ℕ} {b : ℝ} (hb : b ≠ 0) {g : ℝ[X]} (hg : g.natDegree ≤ n) :
    evenC n b g = Xf n b (tau n b g) ∧ oddC n b g = Yf n b (tau n b g) := by
  set φ := algebraMap ℝ ℂ
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (φ b) (by norm_num : 0 < 2)
  have hs0 : s ≠ 0 := by
    rintro rfl
    have : φ b = 0 := by rw [← hs]; ring
    exact hb (φ.injective (by rw [this, map_zero]))
  have hgC : (g.map φ).natDegree ≤ n := (natDegree_map_le).trans hg
  have hrec : RecipC n (φ b) ((tau n b g).map φ) := by
    rw [tau_map]; exact recipC_tau _ _ _
  have key : ∀ t : ℂ, t ^ 2 = φ b → t ≠ 0 →
      φ (evenC n b g) + 2 * t * φ (oddC n b g) =
        φ (Xf n b (tau n b g)) + 2 * t * φ (Yf n b (tau n b g)) := by
    intro t ht ht0
    have h1 := eval_tau_of_sq hgC ht
    rw [eval_two_mul_of_sq hgC ht, ← tau_map, eval_recipC hrec ht, ← map_evenC, ← map_oddC,
      Xf_map, Yf_map] at h1
    exact (mul_left_cancel₀ (pow_ne_zero _ ht0) h1).symm
  have k1 := key s hs hs0
  have k2 := key (-s) (by rw [neg_sq, hs]) (neg_ne_zero.2 hs0)
  have hY : φ (oddC n b g) = φ (Yf n b (tau n b g)) := by
    have : 4 * s * (φ (oddC n b g) - φ (Yf n b (tau n b g))) = 0 := by linear_combination k1 - k2
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h (mul_ne_zero (by norm_num) hs0)
    · exact sub_eq_zero.1 h
  have hX : φ (evenC n b g) = φ (Xf n b (tau n b g)) := by linear_combination k1 - 2 * s * hY
  exact ⟨φ.injective hX, φ.injective hY⟩

/-- `htQ g = |b|ⁿ f_n² + 2 ∑_{i<n} |b|^{n+i+1} f_{n+i+1}²`. -/
theorem htQ_eq_upper (n : ℕ) (b : ℝ) (g : ℝ[X]) :
    htQ n b g = |b| ^ n * (tau n b g).coeff n ^ 2 +
      2 * ∑ i ∈ Finset.range n, |b| ^ (n + (i + 1)) * (tau n b g).coeff (n + (i + 1)) ^ 2 := by
  obtain ⟨-, hrec⟩ := recipC_tau n b g
  set f := tau n b g
  set F : ℕ → ℝ := fun j => |b| ^ j * f.coeff j ^ 2
  have h1 : htQ n b g = ∑ j ∈ Finset.range (n + (n + 1)), F j := by
    unfold htQ; rw [show 2 * n + 1 = n + (n + 1) by ring]
  rw [h1, Finset.sum_range_add, ← Finset.sum_range_reflect, Finset.sum_range_succ']
  have hlow : ∀ i ∈ Finset.range n, F (n - 1 - i) = F (n + (i + 1)) := by
    intro i hi
    rw [Finset.mem_range] at hi
    simp only [F]
    rw [show n - 1 - i = n - (i + 1) by omega, hrec (i + 1) (by omega), mul_pow, ← pow_mul,
      show b ^ ((i + 1) * 2) = |b| ^ ((i + 1) * 2) by rw [pow_mul', pow_mul', sq_abs]]
    have : |b| ^ (n + (i + 1)) = |b| ^ (n - (i + 1)) * |b| ^ ((i + 1) * 2) := by
      rw [← pow_add]; congr 1; omega
    rw [this]; ring
  rw [Finset.sum_congr rfl hlow]
  simp only [F, add_zero]
  ring

/-! ### The minimum of the height on a fibre -/

/-- `A = 2⌊n/2⌋ + 1`. -/
noncomputable def qA (n : ℕ) : ℝ := 2 * ((n / 2 : ℕ) : ℝ) + 1

/-- `m = ⌈n/2⌉`. -/
noncomputable def qM (n : ℕ) : ℝ := (((n + 1) / 2 : ℕ) : ℝ)

/-- `q(x, y) = |b|ⁿ x²/A + 2|b|^{n+1} y²/⌈n/2⌉`: the minimum of `htQ` on the fibre over
`(x, y)`. -/
noncomputable def qform (n : ℕ) (b x y : ℝ) : ℝ :=
  |b| ^ n * x ^ 2 / qA n + 2 * |b| ^ (n + 1) * y ^ 2 / qM n

lemma qA_pos (n : ℕ) : 0 < qA n := by unfold qA; positivity

lemma qM_pos {n : ℕ} (hn : 1 ≤ n) : 0 < qM n := by
  unfold qM; have : 1 ≤ (n + 1) / 2 := by omega
  exact_mod_cast this

lemma weighted_cs {ι : Type*} (s : Finset ι) (a v c : ι → ℝ) (hc : ∀ i ∈ s, 0 < c i) :
    (∑ i ∈ s, a i * v i) ^ 2 ≤ (∑ i ∈ s, a i ^ 2 / c i) * ∑ i ∈ s, c i * v i ^ 2 := by
  have := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => a i / Real.sqrt (c i))
    (fun i => Real.sqrt (c i) * v i)
  convert this using 2
  · apply Finset.sum_congr rfl; intro i hi
    have := Real.sqrt_pos.2 (hc i hi); field_simp
  · apply Finset.sum_congr rfl; intro i hi; rw [div_pow, Real.sq_sqrt (hc i hi).le]
  · apply Finset.sum_congr rfl; intro i hi; rw [mul_pow, Real.sq_sqrt (hc i hi).le]

/-- The weights `c₀ = |b|ⁿ`, `cᵢ = 2|b|^{n+i}`. -/
noncomputable def cw (n : ℕ) (b : ℝ) (i : ℕ) : ℝ := if i = 0 then |b| ^ n else 2 * |b| ^ (n + i)

lemma cw_pos {n : ℕ} {b : ℝ} (hb : b ≠ 0) (i : ℕ) : 0 < cw n b i := by
  unfold cw; have := abs_pos.2 hb; split_ifs <;> positivity

/-- `htQ g = ∑_{i ≤ n} cᵢ uᵢ²`, split by parity. -/
lemma htQ_eq_parity (n : ℕ) (b : ℝ) (g : ℝ[X]) :
    htQ n b g = ∑ k ∈ Finset.range (n / 2 + 1), cw n b (2 * k) * (tau n b g).coeff (n + 2 * k) ^ 2 +
      ∑ k ∈ Finset.range (n / 2 + 1),
        cw n b (2 * k + 1) * (tau n b g).coeff (n + (2 * k + 1)) ^ 2 := by
  set f := tau n b g
  have hdeg : f.natDegree ≤ 2 * n := (recipC_tau n b g).1
  set F : ℕ → ℝ := fun i => cw n b i * f.coeff (n + i) ^ 2
  have h1 : htQ n b g = ∑ i ∈ Finset.range (n + 1), F i := by
    rw [htQ_eq_upper, Finset.sum_range_succ', Finset.mul_sum]
    simp only [F, cw, if_pos, add_zero]
    rw [add_comm]; congr 1
    apply Finset.sum_congr rfl; intro i _
    rw [if_neg (by omega)]; ring
  have h2 : ∑ i ∈ Finset.range (n + 1), F i = ∑ i ∈ Finset.range (2 * (n / 2 + 1)), F i := by
    apply Finset.sum_subset (Finset.range_subset_range.2 (by omega))
    intro i hi hni
    rw [Finset.mem_range] at hi hni
    simp only [F]
    rw [coeff_eq_zero_of_natDegree_lt (by omega)]; ring
  rw [h1, h2, sum_range_two_mul]

/-- **Lower bound**: `q(X, Y) ≤ htQ g`. -/
theorem qform_le_htQ {n : ℕ} (hn : 1 ≤ n) {b : ℝ} (hb : b ≠ 0) {g : ℝ[X]}
    (hg : g.natDegree ≤ n) : qform n b (evenC n b g) (oddC n b g) ≤ htQ n b g := by
  obtain ⟨hX, hY⟩ := evenC_oddC_eq hb hg
  set f := tau n b g
  have hdeg : f.natDegree ≤ 2 * n := (recipC_tau n b g).1
  have hb0 : 0 < |b| := abs_pos.2 hb
  set N := n / 2 + 1
  set m := (n + 1) / 2
  rw [htQ_eq_parity, hX, hY]
  unfold qform
  -- even part
  have hE : |b| ^ n * Xf n b f ^ 2 / qA n ≤
      ∑ k ∈ Finset.range N, cw n b (2 * k) * f.coeff (n + 2 * k) ^ 2 := by
    have hcs := weighted_cs (Finset.range N) (fun k => (if k = 0 then 1 else 2) * b ^ k)
      (fun k => f.coeff (n + 2 * k)) (fun k => cw n b (2 * k)) (fun k _ => cw_pos hb _)
    have hsum : ∑ k ∈ Finset.range N, ((if k = 0 then (1 : ℝ) else 2) * b ^ k) ^ 2 /
        cw n b (2 * k) = qA n / |b| ^ n := by
      rw [Finset.sum_range_succ']
      have : ∀ k ∈ Finset.range (n / 2), ((if k + 1 = 0 then (1 : ℝ) else 2) * b ^ (k + 1)) ^ 2 /
          cw n b (2 * (k + 1)) = 2 / |b| ^ n := by
        intro k _
        simp only [cw, if_neg (show k + 1 ≠ 0 by omega), if_neg (show 2 * (k + 1) ≠ 0 by omega)]
        rw [mul_pow, ← pow_mul, show b ^ ((k + 1) * 2) = |b| ^ ((k + 1) * 2) by
          rw [pow_mul', pow_mul', sq_abs], pow_add, show 2 * (k + 1) = (k + 1) * 2 by ring]
        field_simp; try ring
      rw [Finset.sum_congr rfl this]
      simp [cw, qA]; field_simp; try ring
    have hXf : Xf n b f = ∑ k ∈ Finset.range N, (if k = 0 then 1 else 2) * b ^ k *
        f.coeff (n + 2 * k) := rfl
    rw [hsum] at hcs
    rw [hXf, div_le_iff₀ (qA_pos n)]
    calc |b| ^ n * (∑ k ∈ Finset.range N, (if k = 0 then 1 else 2) * b ^ k *
          f.coeff (n + 2 * k)) ^ 2
        ≤ |b| ^ n * (qA n / |b| ^ n * ∑ k ∈ Finset.range N, cw n b (2 * k) *
          f.coeff (n + 2 * k) ^ 2) := mul_le_mul_of_nonneg_left hcs (by positivity)
      _ = _ := by field_simp
  -- odd part
  have hO : 2 * |b| ^ (n + 1) * Yf n b f ^ 2 / qM n ≤
      ∑ k ∈ Finset.range N, cw n b (2 * k + 1) * f.coeff (n + (2 * k + 1)) ^ 2 := by
    have hYm : Yf n b f = ∑ k ∈ Finset.range m, b ^ k * f.coeff (n + (2 * k + 1)) := by
      unfold Yf
      symm
      apply Finset.sum_subset (Finset.range_subset_range.2 (by omega))
      intro k hk hkm
      rw [Finset.mem_range] at hk hkm
      rw [coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
    have hsub : ∑ k ∈ Finset.range m, cw n b (2 * k + 1) * f.coeff (n + (2 * k + 1)) ^ 2 ≤
        ∑ k ∈ Finset.range N, cw n b (2 * k + 1) * f.coeff (n + (2 * k + 1)) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by omega))
        (fun k _ _ => mul_nonneg (cw_pos hb _).le (sq_nonneg _))
    have hcs := weighted_cs (Finset.range m) (fun k => b ^ k)
      (fun k => f.coeff (n + (2 * k + 1))) (fun k => cw n b (2 * k + 1)) (fun k _ => cw_pos hb _)
    have hsum : ∑ k ∈ Finset.range m, (b ^ k) ^ 2 / cw n b (2 * k + 1) =
        qM n / (2 * |b| ^ (n + 1)) := by
      have : ∀ k ∈ Finset.range m, (b ^ k) ^ 2 / cw n b (2 * k + 1) = 1 / (2 * |b| ^ (n + 1)) := by
        intro k _
        simp only [cw, if_neg (show 2 * k + 1 ≠ 0 by omega)]
        rw [← pow_mul, show b ^ (k * 2) = |b| ^ (k * 2) by rw [pow_mul', pow_mul', sq_abs],
          show n + (2 * k + 1) = (n + 1) + k * 2 by ring, pow_add]
        field_simp
      rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      unfold qM; field_simp; try rfl
    rw [hYm, div_le_iff₀ (qM_pos hn)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hsub (qM_pos hn).le)
    rw [hsum] at hcs
    calc 2 * |b| ^ (n + 1) * (∑ k ∈ Finset.range m, b ^ k * f.coeff (n + (2 * k + 1))) ^ 2
        ≤ 2 * |b| ^ (n + 1) * (qM n / (2 * |b| ^ (n + 1)) * ∑ k ∈ Finset.range m,
          cw n b (2 * k + 1) * f.coeff (n + (2 * k + 1)) ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (by positivity)
      _ = _ := by field_simp
  linarith

/-- The minimizing upper coefficients `u_{2k} = x b^{-k}/A`, `u_{2k+1} = y b^{-k}/⌈n/2⌉`. -/
noncomputable def uopt (n : ℕ) (b x y : ℝ) (i : ℕ) : ℝ :=
  if n < i then 0 else if i % 2 = 0 then x * b⁻¹ ^ (i / 2) / qA n else y * b⁻¹ ^ (i / 2) / qM n

/-- The `b`-reciprocal polynomial with upper coefficients `uopt`. -/
noncomputable def fopt (n : ℕ) (b x y : ℝ) : ℝ[X] :=
  ∑ j ∈ Finset.range (2 * n + 1),
    C (if n ≤ j then uopt n b x y (j - n) else b ^ (n - j) * uopt n b x y (n - j)) * X ^ j

lemma coeff_fopt (n : ℕ) (b x y : ℝ) {j : ℕ} (hj : j ≤ 2 * n) :
    (fopt n b x y).coeff j =
      if n ≤ j then uopt n b x y (j - n) else b ^ (n - j) * uopt n b x y (n - j) := by
  unfold fopt
  rw [finsetSum_coeff, Finset.sum_eq_single j]
  · rw [coeff_C_mul_X_pow, if_pos rfl]
  · intro i _ hij; rw [coeff_C_mul_X_pow, if_neg (Ne.symm hij)]
  · intro h; exact absurd (Finset.mem_range.2 (by omega)) h

lemma recipC_fopt (n : ℕ) (b x y : ℝ) : RecipC n b (fopt n b x y) := by
  refine ⟨?_, fun k hk => ?_⟩
  · unfold fopt
    apply natDegree_sum_le_of_forall_le
    intro j hj
    rw [Finset.mem_range] at hj
    exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)
  · rw [coeff_fopt n b x y (j := n - k) (by omega), coeff_fopt n b x y (j := n + k) (by omega),
      if_pos (show n ≤ n + k by omega)]
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simp
    · rw [if_neg (show ¬ n ≤ n - k by omega), show n - (n - k) = k by omega,
        show n + k - n = k by omega]

lemma coeff_fopt_upper (n : ℕ) (b x y : ℝ) (i : ℕ) :
    (fopt n b x y).coeff (n + i) = uopt n b x y i := by
  by_cases hi : i ≤ n
  · rw [coeff_fopt n b x y (by omega), if_pos (by omega), show n + i - n = i by omega]
  · rw [coeff_eq_zero_of_natDegree_lt ((recipC_fopt n b x y).1.trans_lt (by omega))]
    unfold uopt; rw [if_pos (show n < i by omega)]

/-- **Attainment**: the minimum `q(x, y)` is achieved on the fibre over `(x, y)`. -/
theorem exists_htQ_eq_qform {n : ℕ} (hn : 1 ≤ n) {b : ℝ} (hb : b ≠ 0) (x y : ℝ) :
    ∃ g : ℝ[X], g.natDegree ≤ n ∧ evenC n b g = x ∧ oddC n b g = y ∧
      htQ n b g = qform n b x y := by
  obtain ⟨g, hg, hfg⟩ := exists_tau_of_recipC' (recipC_fopt n b x y)
  obtain ⟨hX, hY⟩ := evenC_oddC_eq hb hg
  have hb0 : 0 < |b| := abs_pos.2 hb
  have hA := qA_pos n
  have hM := qM_pos hn
  set N := n / 2 + 1
  set m := (n + 1) / 2
  have hbinv : ∀ k : ℕ, b ^ k * b⁻¹ ^ k = 1 := fun k => by
    rw [← mul_pow, mul_inv_cancel₀ hb, one_pow]
  have hbinv2 : ∀ k : ℕ, |b| ^ (2 * k) * (b⁻¹ ^ k) ^ 2 = 1 := fun k => by
    rw [← pow_mul, show |b| ^ (2 * k) = b ^ (2 * k) by rw [pow_mul, pow_mul, sq_abs],
      mul_comm k 2, ← mul_pow, mul_inv_cancel₀ hb, one_pow]
  -- odd coefficients vanish beyond `m`
  have hodd : ∀ k ∈ Finset.range N, m ≤ k → uopt n b x y (2 * k + 1) = 0 := by
    intro k hk hkm; unfold uopt; rw [if_pos (show n < 2 * k + 1 by omega)]
  refine ⟨g, hg, ?_, ?_, ?_⟩
  · rw [hX, hfg]
    unfold Xf
    simp only [coeff_fopt_upper]
    have : ∀ k ∈ Finset.range N, (if k = 0 then (1 : ℝ) else 2) * b ^ k * uopt n b x y (2 * k) =
        (if k = 0 then (1 : ℝ) else 2) * (x / qA n) := by
      intro k hk
      rw [Finset.mem_range] at hk
      unfold uopt
      rw [if_neg (show ¬ n < 2 * k by omega), if_pos (show 2 * k % 2 = 0 by omega),
        show 2 * k / 2 = k by omega]
      rw [show ∀ c : ℝ, c * b ^ k * (x * b⁻¹ ^ k / qA n) = c * (b ^ k * b⁻¹ ^ k) * (x / qA n)
        from fun c => by ring, hbinv k, mul_one]
    rw [Finset.sum_congr rfl this, Finset.sum_range_succ']
    simp only [if_neg (Nat.succ_ne_zero _), if_pos, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
    unfold qA; field_simp; try ring
  · rw [hY, hfg]
    unfold Yf
    have hsplit : ∑ k ∈ Finset.range N, b ^ k * uopt n b x y (2 * k + 1) =
        ∑ k ∈ Finset.range m, b ^ k * uopt n b x y (2 * k + 1) := by
      symm
      apply Finset.sum_subset (Finset.range_subset_range.2 (by omega))
      intro k hk hkm
      rw [Finset.mem_range] at hkm
      rw [hodd k hk (by omega), mul_zero]
    have hsplit' : ∑ k ∈ Finset.range N, b ^ k * (fopt n b x y).coeff (n + 2 * k + 1) =
        ∑ k ∈ Finset.range N, b ^ k * uopt n b x y (2 * k + 1) := by
      apply Finset.sum_congr rfl; intro k _; rw [add_assoc, coeff_fopt_upper]
    rw [hsplit', hsplit]
    have : ∀ k ∈ Finset.range m, b ^ k * uopt n b x y (2 * k + 1) = y / qM n := by
      intro k hk
      rw [Finset.mem_range] at hk
      unfold uopt
      rw [if_neg (show ¬ n < 2 * k + 1 by omega), if_neg (show ¬ (2 * k + 1) % 2 = 0 by omega),
        show (2 * k + 1) / 2 = k by omega]
      rw [show b ^ k * (y * b⁻¹ ^ k / qM n) = (b ^ k * b⁻¹ ^ k) * (y / qM n) by ring, hbinv k,
        one_mul]
    rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [show qM n = (m : ℝ) from rfl]
    have : (0 : ℝ) < m := hM
    field_simp
  · rw [htQ_eq_parity, hfg]
    simp only [coeff_fopt_upper]
    have he : ∀ k ∈ Finset.range N, cw n b (2 * k) * uopt n b x y (2 * k) ^ 2 =
        (if k = 0 then 1 else 2) * (|b| ^ n * x ^ 2 / qA n ^ 2) := by
      intro k hk
      rw [Finset.mem_range] at hk
      unfold uopt cw
      rw [if_neg (show ¬ n < 2 * k by omega), if_pos (show 2 * k % 2 = 0 by omega),
        show 2 * k / 2 = k by omega]
      have := hbinv2 k
      split_ifs with h0 h0'
      · subst h0'; simp
        ring
      · omega
      · omega
      · rw [pow_add, show 2 * (|b| ^ n * |b| ^ (2 * k)) * (x * b⁻¹ ^ k / qA n) ^ 2 =
          2 * (|b| ^ n * x ^ 2 / qA n ^ 2) * (|b| ^ (2 * k) * (b⁻¹ ^ k) ^ 2) by ring, this,
          mul_one]
    have ho : ∑ k ∈ Finset.range N, cw n b (2 * k + 1) * uopt n b x y (2 * k + 1) ^ 2 =
        ∑ k ∈ Finset.range m, 2 * |b| ^ (n + 1) * y ^ 2 / qM n ^ 2 := by
      rw [← Finset.sum_subset (Finset.range_subset_range.2 (show m ≤ N by omega))
        (fun k hk hkm => by
          rw [Finset.mem_range] at hkm
          rw [hodd k hk (by omega)]; ring)]
      apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.mem_range] at hk
      unfold uopt cw
      rw [if_neg (show ¬ 2 * k + 1 = 0 by omega), if_neg (show ¬ n < 2 * k + 1 by omega),
        if_neg (show ¬ (2 * k + 1) % 2 = 0 by omega), show (2 * k + 1) / 2 = k by omega]
      have := hbinv2 k
      rw [show n + (2 * k + 1) = (n + 1) + 2 * k by ring, pow_add,
        show 2 * (|b| ^ (n + 1) * |b| ^ (2 * k)) * (y * b⁻¹ ^ k / qM n) ^ 2 =
          2 * |b| ^ (n + 1) * y ^ 2 / qM n ^ 2 * (|b| ^ (2 * k) * (b⁻¹ ^ k) ^ 2) by ring, this,
          mul_one]
    rw [Finset.sum_congr rfl he, ho, Finset.sum_range_succ', Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
    simp only [if_neg (Nat.succ_ne_zero _), if_pos, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
    rw [show qM n = (m : ℝ) from rfl]
    have : (0 : ℝ) < m := hM
    unfold qform; rw [show qM n = (m : ℝ) from rfl]; unfold qA; field_simp; try ring

end BTwisted
