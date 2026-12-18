import BTwisted.G1Lattice

/-!
# The coprime weighted lattice sum

`TS(R) = ∑_{gcd(s,t) = 1} gcd(s, b) F_R(s, t) = 2 c∞ A_b log R + O(1)`, by Möbius inversion and
`gcd(s, b) = ∑_{d ∣ gcd(s,b)} φ(d)`, reducing to the lattice sums `L_k` of `G1Lattice`.
-/

open Real Finset

namespace BTwisted

/-! ### Reindexing sums over multiples -/

lemma mem_Icc_mul_iff {m : ℕ} (hm : 1 ≤ m) (N : ℕ) (j : ℤ) :
    (m : ℤ) * j ∈ Finset.Icc (-(N : ℤ)) N ↔ j ∈ Finset.Icc (-((N / m : ℕ) : ℤ)) (N / m : ℕ) := by
  have hm0 : (0 : ℤ) < m := by exact_mod_cast hm
  simp only [Finset.mem_Icc]
  rw [Int.natCast_div]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, (Int.le_ediv_iff_mul_le hm0).2 (by linarith)⟩
    have : -j ≤ (N : ℤ) / m := (Int.le_ediv_iff_mul_le hm0).2 (by linarith)
    linarith
  · rintro ⟨h1, h2⟩
    have a1 := (Int.le_ediv_iff_mul_le hm0).1 h2
    have a2 := (Int.le_ediv_iff_mul_le hm0).1 (show -j ≤ (N : ℤ) / m by linarith)
    constructor <;> linarith

lemma sum_dvd_reindex {m : ℕ} (hm : 1 ≤ m) (N : ℕ) (h : ℤ → ℝ) :
    ∑ s ∈ Finset.Icc (-(N : ℤ)) N, (if (m : ℤ) ∣ s then h s else 0) =
      ∑ j ∈ Finset.Icc (-((N / m : ℕ) : ℤ)) (N / m : ℕ), h (m * j) := by
  rw [← Finset.sum_filter]
  have hinj : Set.InjOn (fun j : ℤ => (m : ℤ) * j) ↑(Finset.Icc (-((N / m : ℕ) : ℤ)) (N / m : ℕ)) :=
    fun a _ c _ hac => by
      have hm0 : (m : ℤ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
      exact mul_left_cancel₀ hm0 hac
  rw [← Finset.sum_image hinj]
  congr 1
  ext s
  simp only [Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨hs, j, rfl⟩
    exact ⟨j, (mem_Icc_mul_iff hm N j).1 hs, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨(mem_Icc_mul_iff hm N j).2 hj, j, rfl⟩

lemma sum_divisors_moebius_real (n : ℕ) :
    ∑ e ∈ n.divisors, (ArithmeticFunction.moebius e : ℝ) = if n = 1 then 1 else 0 := by
  have := congrArg (fun f => f n)
    (ArithmeticFunction.coe_moebius_mul_coe_zeta (R := ℝ))
  simp only [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply,
    ArithmeticFunction.intCoe_apply] at this
  exact this

lemma int_dvd_mul_iff {d e : ℕ} (hd : 1 ≤ d) (s : ℤ) :
    (d : ℤ) ∣ (e : ℤ) * s ↔ ((d / Nat.gcd d e : ℕ) : ℤ) ∣ s := by
  have hg : 0 < Nat.gcd d e := Nat.gcd_pos_of_pos_left _ hd
  obtain ⟨g, d', e', hg', hcop, rfl, rfl⟩ := Nat.exists_coprime' hg
  have hg0 : 0 < g := hg'
  rw [show Nat.gcd (d' * g) (e' * g) = g by
      rw [Nat.gcd_mul_right, hcop, one_mul],
    Nat.mul_div_cancel _ hg0]
  push_cast
  constructor
  · intro h
    have h' : (d' : ℤ) ∣ (e' : ℤ) * s := by
      have hg0' : (g : ℤ) ≠ 0 := by exact_mod_cast hg0.ne'
      obtain ⟨c, hc⟩ := h
      exact ⟨c, by apply mul_right_cancel₀ hg0'; linarith [hc]⟩
    exact Int.dvd_of_dvd_mul_right_of_gcd_one h' (by
      rw [Int.gcd_natCast_natCast]; exact hcop)
  · intro h
    obtain ⟨c, rfl⟩ := h
    exact ⟨e' * c, by ring⟩

lemma natCast_dvd_and_iff (e : ℕ) (s t : ℤ) :
    ((e : ℤ) ∣ s ∧ (e : ℤ) ∣ t) ↔ e ∣ Int.gcd s t := by
  rw [← Int.natCast_dvd_natCast, Int.gcd_eq_natAbs_gcd_natAbs, Int.natCast_dvd_natCast,
    Nat.dvd_gcd_iff, ← Int.natCast_dvd, ← Int.natCast_dvd]

lemma sum_comm4 {α β γ δ : Type*} (A : Finset α) (B : Finset β) (C : Finset γ) (D : Finset δ)
    (f : α → β → γ → δ → ℝ) :
    ∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C, ∑ d ∈ D, f a b c d =
      ∑ c ∈ C, ∑ d ∈ D, ∑ a ∈ A, ∑ b ∈ B, f a b c d := by
  calc _ = ∑ a ∈ A, ∑ c ∈ C, ∑ d ∈ D, ∑ b ∈ B, f a b c d := by
        apply Finset.sum_congr rfl; intro a _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro c _
        rw [Finset.sum_comm]
    _ = ∑ c ∈ C, ∑ a ∈ A, ∑ d ∈ D, ∑ b ∈ B, f a b c d := Finset.sum_comm
    _ = _ := by
        apply Finset.sum_congr rfl; intro c _
        rw [Finset.sum_comm]

namespace QParams

variable (P : QParams)

lemma F_zero_zero (R : ℝ) : P.F R 0 0 = 0 := by
  unfold F Q; simp

lemma F_mul (R : ℝ) {e : ℝ} (he : 0 < e) (x y : ℝ) :
    P.F R (e * x) (e * y) = P.F (R / e) x y / e ^ 2 := by
  unfold F
  rw [P.Q_smul]
  have he4 : 0 < e ^ 4 := by positivity
  have e4 : (R / e) ^ 4 = R ^ 4 / e ^ 4 := div_pow R e 4
  rw [e4]
  by_cases h : P.Q x y ≤ R ^ 4 / e ^ 4
  · rw [if_pos h, if_pos (by rw [le_div_iff₀ he4] at h; linarith),
      Real.sqrt_mul he4.le, show e ^ 4 = (e ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    field_simp
  · rw [if_neg h, if_neg (by rw [le_div_iff₀ he4] at h; linarith), zero_div]

/-- The coprime weighted sum. -/
noncomputable def TS (b : ℤ) (R : ℝ) (N : ℕ) : ℝ :=
  ∑ s ∈ Icc (-(N : ℤ)) N, ∑ t ∈ Icc (-(N : ℤ)) N,
    if Int.gcd s t = 1 then (Int.gcd s b : ℝ) * P.F R s t else 0

/-- The `(d, e)` piece. -/
noncomputable def W (R : ℝ) (N d e : ℕ) : ℝ :=
  ∑ s ∈ Icc (-(N : ℤ)) N, ∑ t ∈ Icc (-(N : ℤ)) N,
    if (e : ℤ) ∣ s ∧ (e : ℤ) ∣ t ∧ (d : ℤ) ∣ s then P.F R s t else 0

lemma pointwise {b : ℤ} (hb : b ≠ 0) (R : ℝ) {N : ℕ} {s t : ℤ}
    (hs : s ∈ Icc (-(N : ℤ)) N) (ht : t ∈ Icc (-(N : ℤ)) N) :
    (if Int.gcd s t = 1 then (Int.gcd s b : ℝ) * P.F R s t else 0) =
      ∑ d ∈ b.natAbs.divisors, ∑ e ∈ Icc 1 N,
        (ArithmeticFunction.moebius e : ℝ) * (Nat.totient d : ℝ) *
          (if (e : ℤ) ∣ s ∧ (e : ℤ) ∣ t ∧ (d : ℤ) ∣ s then P.F R s t else 0) := by
  by_cases h0 : s = 0 ∧ t = 0
  · obtain ⟨rfl, rfl⟩ := h0
    simp [P.F_zero_zero]
  -- factor the right side
  have hsplit : ∀ d e : ℕ, (ArithmeticFunction.moebius e : ℝ) * (Nat.totient d : ℝ) *
      (if (e : ℤ) ∣ s ∧ (e : ℤ) ∣ t ∧ (d : ℤ) ∣ s then P.F R s t else 0) =
      ((Nat.totient d : ℝ) * if (d : ℤ) ∣ s then 1 else 0) *
        ((ArithmeticFunction.moebius e : ℝ) * (if (e : ℤ) ∣ s ∧ (e : ℤ) ∣ t then 1 else 0)) *
          P.F R s t := by
    intro d e
    by_cases h1 : (e : ℤ) ∣ s ∧ (e : ℤ) ∣ t <;> by_cases h2 : (d : ℤ) ∣ s
    · rw [if_pos ⟨h1.1, h1.2, h2⟩, if_pos h2, if_pos h1]; ring
    · rw [if_neg (fun h => h2 h.2.2), if_neg h2]; ring
    · rw [if_neg (fun h => h1 ⟨h.1, h.2.1⟩), if_neg h1]; ring
    · rw [if_neg (fun h => h2 h.2.2), if_neg h2]; ring
  simp_rw [hsplit, ← Finset.sum_mul, ← Finset.sum_mul_sum]
  -- the Möbius sum
  set g := Int.gcd s t
  have hg0 : 0 < g := by
    rcases not_and_or.1 h0 with h | h
    · exact Int.gcd_pos_of_ne_zero_left _ h
    · exact Int.gcd_pos_of_ne_zero_right _ h
  have hgN : g ≤ N := by
    rw [Finset.mem_Icc] at hs ht
    rcases not_and_or.1 h0 with h | h
    · have := Nat.le_of_dvd (Int.natAbs_pos.2 h) (Int.gcd_dvd_natAbs_left s t)
      omega
    · have := Nat.le_of_dvd (Int.natAbs_pos.2 h) (Int.gcd_dvd_natAbs_right s t)
      omega
  have hμ : ∑ e ∈ Icc 1 N, (ArithmeticFunction.moebius e : ℝ) *
      (if (e : ℤ) ∣ s ∧ (e : ℤ) ∣ t then 1 else 0) = if g = 1 then 1 else 0 := by
    rw [← sum_divisors_moebius_real g]
    simp_rw [mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_filter]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext e
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors, natCast_dvd_and_iff]
    constructor
    · rintro ⟨-, h⟩; exact ⟨h, hg0.ne'⟩
    · rintro ⟨h, -⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos h hg0, (Nat.le_of_dvd hg0 h).trans hgN⟩, h⟩
  -- the totient sum
  have hφ : ∑ d ∈ b.natAbs.divisors, (Nat.totient d : ℝ) * (if (d : ℤ) ∣ s then 1 else 0) =
      (Int.gcd s b : ℝ) := by
    simp_rw [mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_filter]
    have : (b.natAbs.divisors.filter fun d : ℕ => (d : ℤ) ∣ s) = (Int.gcd s b).divisors := by
      ext d
      have hgb : Int.gcd s b ≠ 0 := (Int.gcd_pos_of_ne_zero_right _ hb).ne'
      simp only [Finset.mem_filter, Nat.mem_divisors, ← natCast_dvd_and_iff, Int.natCast_dvd]
      have hB : b.natAbs ≠ 0 := Int.natAbs_ne_zero.2 hb
      exact ⟨fun ⟨⟨h1, _⟩, h2⟩ => ⟨⟨h2, h1⟩, hgb⟩, fun ⟨⟨h1, h2⟩, _⟩ => ⟨⟨h2, hB⟩, h1⟩⟩
    rw [this]
    exact_mod_cast Nat.sum_totient _
  rw [hφ, hμ]
  split_ifs <;> ring

lemma TS_decomp {b : ℤ} (hb : b ≠ 0) (R : ℝ) (N : ℕ) :
    P.TS b R N = ∑ d ∈ b.natAbs.divisors, ∑ e ∈ Icc 1 N,
      (ArithmeticFunction.moebius e : ℝ) * (Nat.totient d : ℝ) * P.W R N d e := by
  unfold TS W
  rw [Finset.sum_congr rfl fun s hs => Finset.sum_congr rfl fun t ht => P.pointwise hb R hs ht]
  simp_rw [Finset.mul_sum]
  exact sum_comm4 _ _ _ _ _

lemma LS_eq_sum (k : ℕ) (R : ℝ) (M N : ℕ) :
    P.LS k R M N = ∑ j ∈ Icc (-(M : ℤ)) M, ∑ t ∈ Icc (-(N : ℤ)) N, P.F R (k * j) t := by
  unfold LS
  apply Finset.sum_congr rfl; intro j _
  apply Finset.sum_congr rfl; intro t _
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h; simp [P.F_zero_zero]
  · rfl

lemma W_eq (R : ℝ) (N : ℕ) {d e : ℕ} (hd : 1 ≤ d) (he : 1 ≤ e) :
    P.W R N d e = (1 / (e : ℝ) ^ 2) *
      P.LS (d / Nat.gcd d e) (R / e) (N / e / (d / Nat.gcd d e)) (N / e) := by
  set d' := d / Nat.gcd d e
  have hd' : 1 ≤ d' := Nat.div_pos (Nat.gcd_le_left _ hd) (Nat.gcd_pos_of_pos_left _ hd)
  have he0 : (0 : ℝ) < e := by exact_mod_cast he
  unfold W
  -- step 1: separate the conditions
  have h1 : ∀ s : ℤ, (∑ t ∈ Icc (-(N : ℤ)) N,
      if (e : ℤ) ∣ s ∧ (e : ℤ) ∣ t ∧ (d : ℤ) ∣ s then P.F R s t else 0) =
      if (e : ℤ) ∣ s then (∑ t ∈ Icc (-(N : ℤ)) N,
        if (e : ℤ) ∣ t then (if (d : ℤ) ∣ s then P.F R s t else 0) else 0) else 0 := by
    intro s
    by_cases hes : (e : ℤ) ∣ s
    · rw [if_pos hes]
      apply Finset.sum_congr rfl; intro t _
      by_cases het : (e : ℤ) ∣ t <;> by_cases hds : (d : ℤ) ∣ s <;> simp [hes, het, hds]
    · rw [if_neg hes]
      exact Finset.sum_eq_zero fun t _ => by rw [if_neg (fun h => hes h.1)]
  simp_rw [h1]
  -- step 2: reindex `s = e s'`
  rw [sum_dvd_reindex he N]
  -- step 3: reindex `t = e t'`
  have h3 : ∀ s' : ℤ, (∑ t ∈ Icc (-(N : ℤ)) N, if (e : ℤ) ∣ t then
      (if (d : ℤ) ∣ (e : ℤ) * s' then P.F R (((e : ℤ) * s' : ℤ) : ℝ) t else 0) else 0) =
      if (d' : ℤ) ∣ s' then ∑ t' ∈ Icc (-((N / e : ℕ) : ℤ)) (N / e : ℕ),
        P.F R (e * s') (e * t') else 0 := by
    intro s'
    rw [sum_dvd_reindex he N]
    by_cases hds : (d' : ℤ) ∣ s'
    · rw [if_pos hds]
      apply Finset.sum_congr rfl; intro t' _
      rw [if_pos ((int_dvd_mul_iff hd s').2 hds)]; push_cast; rfl
    · rw [if_neg hds]
      exact Finset.sum_eq_zero fun t' _ => by rw [if_neg (fun h => hds ((int_dvd_mul_iff hd s').1 h))]
  simp_rw [h3]
  -- step 4: reindex `s' = d' j`
  rw [sum_dvd_reindex hd' (N / e)]
  rw [P.LS_eq_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro j _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro t' _
  push_cast
  rw [show (e : ℝ) * ((d' : ℝ) * (j : ℝ)) = e * (d' * j) from rfl, P.F_mul R he0]
  ring

end QParams

/-! ### Sums against `log⁺ (R/e)` -/

/-- `∑ log e / e²`. -/
noncomputable def Clog : ℝ := ∑' e : ℕ, Real.log e / (e : ℝ) ^ 2

lemma log_div_sq_le (e : ℕ) : Real.log e / (e : ℝ) ^ 2 ≤ 2 * ((e : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
  rcases Nat.eq_zero_or_pos e with rfl | he
  · simp
  have he0 : (0 : ℝ) < e := by exact_mod_cast he
  have h1 := Real.log_le_rpow_div he0.le (show (0 : ℝ) < 1 / 2 by norm_num)
  rw [div_le_iff₀ (by positivity)]
  calc Real.log e ≤ (e : ℝ) ^ (1 / 2 : ℝ) / (1 / 2) := h1
    _ = 2 * ((e : ℝ) ^ (3 / 2 : ℝ))⁻¹ * (e : ℝ) ^ 2 := by
      rw [show (e : ℝ) ^ 2 = (e : ℝ) ^ (2 : ℝ) by norm_cast]
      rw [show (e : ℝ) ^ (2 : ℝ) = (e : ℝ) ^ (3 / 2 : ℝ) * (e : ℝ) ^ (1 / 2 : ℝ) by
        rw [← Real.rpow_add he0]; norm_num]
      have : 0 < (e : ℝ) ^ (3 / 2 : ℝ) := by positivity
      field_simp

lemma log_div_sq_nonneg (e : ℕ) : 0 ≤ Real.log e / (e : ℝ) ^ 2 := by
  rcases Nat.eq_zero_or_pos e with rfl | he
  · simp
  · exact div_nonneg (Real.log_natCast_nonneg e) (by positivity)

lemma summable_log_div_sq : Summable fun e : ℕ => Real.log e / (e : ℝ) ^ 2 := by
  refine Summable.of_nonneg_of_le log_div_sq_nonneg log_div_sq_le ?_
  exact (Real.summable_nat_rpow_inv.2 (by norm_num : (1 : ℝ) < 3 / 2)).mul_left 2

lemma tail_inv_sq_le (n : ℕ) :
    ∑' i : ℕ, ((((i + (n + 1) : ℕ) : ℝ)) ^ 2)⁻¹ ≤ 2 / ((n : ℝ) + 1) := by
  apply Real.tsum_le_of_sum_range_le (fun i => by positivity)
  intro m
  have h := sum_Ioo_inv_sq_le (α := ℝ) n (n + 1 + m)
  have e1 := Finset.sum_Ico_eq_sum_range (fun j : ℕ => (((j : ℕ) : ℝ) ^ 2)⁻¹) (n + 1) (n + 1 + m)
  have e2 : Finset.Ico (n + 1) (n + 1 + m) = Finset.Ioo n (n + 1 + m) := by
    ext j; simp only [Finset.mem_Ico, Finset.mem_Ioo]; omega
  rw [e2, show n + 1 + m - (n + 1) = m by omega] at e1
  calc ∑ i ∈ Finset.range m, ((((i + (n + 1) : ℕ) : ℝ)) ^ 2)⁻¹
      = ∑ k ∈ Finset.range m, ((((n + 1 + k : ℕ) : ℝ)) ^ 2)⁻¹ := by
        apply Finset.sum_congr rfl; intro k _; rw [add_comm k]
    _ = _ := e1.symm
    _ ≤ _ := h

/-- **Weighted log sums**: for `|aₑ| ≤ A/e²`,
`∑_{e ≤ N} aₑ log⁺(R/e) = log R · ∑' aₑ + O(A)`. -/
theorem log_sum_estimate {a : ℕ → ℝ} {A : ℝ} (hA : 0 ≤ A) (ha : ∀ e, |a e| ≤ A / (e : ℝ) ^ 2)
    {R : ℝ} (hR : 1 ≤ R) {N : ℕ} (hN : R ≤ N) :
    |∑ e ∈ Icc 1 N, a e * max (Real.log (R / e)) 0 - Real.log R * ∑' e, a e| ≤ A * (2 + Clog) := by
  set n := ⌊R⌋₊
  have hR0 : 0 < R := by linarith
  have hnR : (n : ℝ) ≤ R := Nat.floor_le hR0.le
  have hRn : R < n + 1 := Nat.lt_floor_add_one R
  have hn1 : 1 ≤ n := Nat.le_floor (by simpa using hR)
  have hnN : n ≤ N := by exact_mod_cast hnR.trans hN
  have ha0 : a 0 = 0 := by have := ha 0; simpa using this
  have hsumA : Summable fun e : ℕ => A * (1 / (e : ℝ) ^ 2) :=
    (Real.summable_one_div_nat_pow.2 (by norm_num)).mul_left A
  have hsum : Summable a := Summable.of_norm_bounded hsumA (fun e => by
    rw [Real.norm_eq_abs, mul_one_div]; exact ha e)
  -- the finite sum
  have hIcc : Icc 1 N = Finset.Ioc 0 N := by ext e; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
  have hS : ∑ e ∈ Icc 1 N, a e * max (Real.log (R / e)) 0 =
      ∑ e ∈ Finset.Ioc 0 n, a e * (Real.log R - Real.log e) := by
    rw [hIcc, ← Finset.sum_Ioc_consecutive _ (Nat.zero_le n) hnN]
    have h2 : ∑ e ∈ Finset.Ioc n N, a e * max (Real.log (R / e)) 0 = 0 := by
      apply Finset.sum_eq_zero; intro e he
      rw [Finset.mem_Ioc] at he
      have he' : (n : ℝ) + 1 ≤ e := by exact_mod_cast he.1
      have he0 : (0 : ℝ) < e := by linarith
      rw [max_eq_right (Real.log_nonpos (by positivity) (by rw [div_le_one he0]; linarith)),
        mul_zero]
    rw [h2, add_zero]
    apply Finset.sum_congr rfl; intro e he
    rw [Finset.mem_Ioc] at he
    have he0 : (0 : ℝ) < e := by exact_mod_cast he.1
    have heR : (e : ℝ) ≤ R := (Nat.cast_le.2 he.2).trans hnR
    rw [max_eq_left (Real.log_nonneg (by rw [le_div_iff₀ he0]; linarith)),
      Real.log_div hR0.ne' he0.ne']
  -- the tail of the series
  have htsum : ∑' e, a e = ∑ e ∈ Finset.Ioc 0 n, a e + ∑' i, a (i + (n + 1)) := by
    rw [← hsum.sum_add_tsum_nat_add (n + 1), Finset.sum_range_succ', ha0, add_zero,
      sum_Ioc_zero_eq]
  have hT : |∑' i, a (i + (n + 1))| ≤ A * (2 / ((n : ℝ) + 1)) := by
    have h2 : Summable (fun e : ℕ => 1 / (e : ℝ) ^ 2) := Real.summable_one_div_nat_pow.2 (by norm_num)
    have h2' : Summable (fun e : ℕ => ((e : ℝ) ^ 2)⁻¹) := by simpa only [one_div] using h2
    have hg : Summable fun i : ℕ => A * ((((i + (n + 1) : ℕ) : ℝ)) ^ 2)⁻¹ :=
      ((summable_nat_add_iff (n + 1)).2 h2').mul_left A
    have := tsum_of_norm_bounded hg.hasSum (fun i => by
      rw [Real.norm_eq_abs]; have := ha (i + (n + 1)); rw [div_eq_mul_inv] at this; exact this)
    refine this.trans ?_
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left (tail_inv_sq_le n) hA
  -- the log-weighted partial sum
  have hL : |∑ e ∈ Finset.Ioc 0 n, a e * Real.log e| ≤ A * Clog := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ e ∈ Finset.Ioc 0 n, |a e * Real.log e|
        ≤ ∑ e ∈ Finset.Ioc 0 n, A * (Real.log e / (e : ℝ) ^ 2) := by
          apply Finset.sum_le_sum; intro e _
          rw [abs_mul, abs_of_nonneg (Real.log_natCast_nonneg e)]
          calc |a e| * Real.log e ≤ A / (e : ℝ) ^ 2 * Real.log e :=
                mul_le_mul_of_nonneg_right (ha e) (Real.log_natCast_nonneg e)
            _ = _ := by ring
      _ = A * ∑ e ∈ Finset.Ioc 0 n, Real.log e / (e : ℝ) ^ 2 := by rw [Finset.mul_sum]
      _ ≤ A * Clog := mul_le_mul_of_nonneg_left
          (summable_log_div_sq.sum_le_tsum _ (fun e _ => log_div_sq_nonneg e)) hA
  have hlogR : 0 ≤ Real.log R := Real.log_nonneg hR
  have hlogR' : Real.log R ≤ R := (Real.log_le_sub_one_of_pos hR0).trans (by linarith)
  have hkey : ∑ e ∈ Icc 1 N, a e * max (Real.log (R / e)) 0 - Real.log R * ∑' e, a e =
      -(∑ e ∈ Finset.Ioc 0 n, a e * Real.log e) - Real.log R * ∑' i, a (i + (n + 1)) := by
    have e1 : ∑ e ∈ Finset.Ioc 0 n, a e * (Real.log R - Real.log e) =
        Real.log R * ∑ e ∈ Finset.Ioc 0 n, a e - ∑ e ∈ Finset.Ioc 0 n, a e * Real.log e := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro e _; ring
    rw [hS, htsum, e1]; ring
  rw [hkey]
  have hT2 : Real.log R * |∑' i, a (i + (n + 1))| ≤ 2 * A := by
    calc Real.log R * |∑' i, a (i + (n + 1))| ≤ Real.log R * (A * (2 / ((n : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_left hT hlogR
      _ = 2 * A * (Real.log R / ((n : ℝ) + 1)) := by ring
      _ ≤ 2 * A * 1 := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [div_le_one (by positivity)]; linarith
      _ = 2 * A := by ring
  calc _ ≤ |∑ e ∈ Finset.Ioc 0 n, a e * Real.log e| +
        |Real.log R * ∑' i, a (i + (n + 1))| := by
        refine (abs_sub _ _).trans ?_
        rw [abs_neg]
    _ = |∑ e ∈ Finset.Ioc 0 n, a e * Real.log e| +
        Real.log R * |∑' i, a (i + (n + 1))| := by rw [abs_mul, abs_of_nonneg hlogR]
    _ ≤ _ := by nlinarith

/-- `a_d(e) = μ(e) gcd(d,e) / e²`. -/
noncomputable def ad (d e : ℕ) : ℝ :=
  (ArithmeticFunction.moebius e : ℝ) * (Nat.gcd d e : ℝ) / (e : ℝ) ^ 2

/-- The arithmetic constant `A_b = ∑_{d ∣ b} φ(d)/d ∑_e μ(e) gcd(d,e)/e²`. -/
noncomputable def Ab (b : ℤ) : ℝ :=
  ∑ d ∈ b.natAbs.divisors, (Nat.totient d : ℝ) / d * ∑' e, ad d e

lemma abs_ad_le {d : ℕ} (hd : 1 ≤ d) (e : ℕ) : |ad d e| ≤ d / (e : ℝ) ^ 2 := by
  unfold ad
  rw [abs_div, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (e : ℝ) ^ 2)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have h1 : |(ArithmeticFunction.moebius e : ℝ)| ≤ 1 := by
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  have h2 : |(Nat.gcd d e : ℝ)| ≤ d := by
    rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast Nat.gcd_le_left _ hd
  calc |(ArithmeticFunction.moebius e : ℝ)| * |(Nat.gcd d e : ℝ)| ≤ 1 * d :=
        mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
    _ = d := one_mul _

lemma nat_div_gt (N m : ℕ) (hm : 1 ≤ m) : (N : ℝ) / m - 1 < ((N / m : ℕ) : ℝ) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have h := Nat.div_add_mod N m
  have h2 := Nat.mod_lt N (show 0 < m by omega)
  have h3 : (N : ℝ) < m * ((N / m : ℕ) : ℝ) + m := by
    have : N < m * (N / m) + m := by omega
    exact_mod_cast this
  rw [div_sub_one hm0.ne', div_lt_iff₀ hm0]; linarith

namespace QParams

variable (P : QParams)

lemma LS_eq_zero {k : ℕ} (hk : 1 ≤ k) {R : ℝ} (hR4 : R ^ 4 < P.cL) (M N : ℕ) :
    P.LS k R M N = 0 := by
  unfold LS
  apply Finset.sum_eq_zero; intro j _
  apply Finset.sum_eq_zero; intro t _
  split_ifs with h
  · rfl
  apply P.F_eq_zero
  have h1 := P.Q_lower (k * j) t
  have hsq : ∀ z : ℤ, z ≠ 0 → (1 : ℝ) ≤ (z : ℝ) ^ 2 := by
    intro z hz
    have h' : (1 : ℝ) ≤ |(z : ℝ)| := by
      have := Int.one_le_abs hz
      rw [← Int.cast_abs]; exact_mod_cast this
    nlinarith [sq_abs (z : ℝ), abs_nonneg (z : ℝ)]
  have h2 : (1 : ℝ) ≤ ((k : ℝ) * j) ^ 2 + (t : ℝ) ^ 2 := by
    rcases not_and_or.1 h with hj | ht
    · have hj1 := hsq j hj
      have hk1 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hk)
      have : (1 : ℝ) ≤ ((k : ℝ) * j) ^ 2 := by rw [mul_pow]; nlinarith
      nlinarith [sq_nonneg (t : ℝ)]
    · have := hsq t ht
      nlinarith [sq_nonneg ((k : ℝ) * j)]
  have h3 : P.cL ≤ P.cL * (((k : ℝ) * j) ^ 2 + (t : ℝ) ^ 2) ^ 2 := by
    have hX : (1 : ℝ) ≤ (((k : ℝ) * j) ^ 2 + (t : ℝ) ^ 2) ^ 2 := one_le_pow₀ h2
    have := mul_le_mul_of_nonneg_left hX P.cL_pos.le
    linarith
  linarith

lemma v0_le_one : P.v0 ≤ 1 := min_le_left _ _

lemma v0_pow_four_le : P.v0 ^ 4 ≤ P.cL := by
  have h1 : P.v0 ≤ Real.sqrt (Real.sqrt P.cL) := min_le_right _ _
  have h0 := P.v0_pos.le
  have h2 := pow_le_pow_left₀ h0 h1 4
  have e : Real.sqrt (Real.sqrt P.cL) ^ 4 = P.cL := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _),
      Real.sq_sqrt P.cL_pos.le]
  rwa [e] at h2

lemma CLS_nonneg : 0 ≤ P.CLS := by
  unfold CLS
  have := P.cInf_nonneg
  have := P.KT_nonneg
  have hl : 0 ≤ Real.log (1 / P.v0) :=
    Real.log_nonneg (by rw [le_div_iff₀ P.v0_pos]; linarith [P.v0_le_one])
  have := Real.sqrt_pos.2 P.cL_pos
  positivity

/-- **The coprime weighted sum**: `TS(R) = 2 c∞ A_b log R + O(1)`. -/
theorem TS_estimate {b : ℤ} (hb : b ≠ 0) : ∃ C κ : ℝ, ∀ R : ℝ, 1 ≤ R → ∀ N : ℕ, κ * R ≤ N →
    |P.TS b R N - 2 * P.cInf * Ab b * Real.log R| ≤ C := by
  set B := b.natAbs
  have hB1 : 1 ≤ B := Int.natAbs_pos.2 hb
  have hv0 := P.v0_pos
  have hv01 := P.v0_le_one
  set κ : ℝ := B * (1 + 1 / P.v0) + 3 / P.v0
  refine ⟨2 * B * P.CLS + 2 * P.cInf * B * (2 + Clog), κ, fun R hR N hN => ?_⟩
  have hR0 : 0 < R := by linarith
  have hiv : 1 ≤ 1 / P.v0 := by rw [le_div_iff₀ hv0]; linarith
  have hBr : (1 : ℝ) ≤ B := by exact_mod_cast hB1
  have hκ1 : 1 ≤ κ := by
    have : 0 ≤ (B : ℝ) * (1 + 1 / P.v0) := by positivity
    have h3 : 3 ≤ 3 / P.v0 := by rw [le_div_iff₀ hv0]; linarith
    simp only [κ]; linarith
  have hNR : R ≤ N := (le_mul_of_one_le_left hR0.le hκ1).trans hN
  -- per-term decomposition
  set ε : ℕ → ℕ → ℝ := fun d e =>
    P.LS (d / Nat.gcd d e) (R / e) (N / e / (d / Nat.gcd d e)) (N / e) -
      2 * P.cInf / ((d / Nat.gcd d e : ℕ) : ℝ) * max (Real.log (R / e)) 0
  have hdivs : ∀ d ∈ B.divisors, 1 ≤ d := fun d hd => Nat.pos_of_mem_divisors hd
  have hterm : ∀ d ∈ B.divisors, ∀ e ∈ Icc 1 N,
      (ArithmeticFunction.moebius e : ℝ) * (Nat.totient d : ℝ) * P.W R N d e =
        2 * P.cInf * ((Nat.totient d : ℝ) / d) * (ad d e * max (Real.log (R / e)) 0) +
          (ArithmeticFunction.moebius e : ℝ) * (Nat.totient d : ℝ) / (e : ℝ) ^ 2 * ε d e := by
    intro d hd e he
    have hd1 := hdivs d hd
    have he1 : 1 ≤ e := (Finset.mem_Icc.1 he).1
    have he0 : (0 : ℝ) < e := by exact_mod_cast he1
    have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
    rw [P.W_eq R N hd1 he1]
    have hg : Nat.gcd d e ∣ d := Nat.gcd_dvd_left d e
    have hg0 : (0 : ℝ) < Nat.gcd d e := by exact_mod_cast Nat.gcd_pos_of_pos_left _ hd1
    have hcast : ((d / Nat.gcd d e : ℕ) : ℝ) = d / Nat.gcd d e := Nat.cast_div hg hg0.ne'
    simp only [ε, ad]
    rw [hcast]
    field_simp
    ring
  -- per-term error
  have hε : ∀ d ∈ B.divisors, ∀ e ∈ Icc 1 N, |ε d e| ≤ P.CLS := by
    intro d hd e he
    have hd1 := hdivs d hd
    have he1 : 1 ≤ e := (Finset.mem_Icc.1 he).1
    have he0 : (0 : ℝ) < e := by exact_mod_cast he1
    have hdB : d ≤ B := Nat.divisor_le hd
    set d' := d / Nat.gcd d e
    have hd'1 : 1 ≤ d' := Nat.div_pos (Nat.gcd_le_left _ hd1) (Nat.gcd_pos_of_pos_left _ hd1)
    have hd'B : (d' : ℝ) ≤ B := by exact_mod_cast (Nat.div_le_self _ _).trans hdB
    rcases le_or_gt (e : ℝ) (R / P.v0) with heR | heR
    · -- the main range
      have hRe : 0 < R / e := by positivity
      have hM : R / e ≤ ((N / e / d' : ℕ) : ℝ) := by
        rw [Nat.div_div_eq_div_mul]
        have hm1 : 1 ≤ e * d' := Nat.mul_le_mul he1 hd'1
        have := nat_div_gt N (e * d') hm1
        push_cast at this
        have hκ : (d' : ℝ) * R + e * d' ≤ N := by
          have h1 : (e : ℝ) * d' ≤ R / P.v0 * B := mul_le_mul heR hd'B (Nat.cast_nonneg _)
            (by positivity)
          have h2 : (d' : ℝ) * R ≤ B * R := mul_le_mul_of_nonneg_right hd'B hR0.le
          have h3 : R / P.v0 * B + B * R ≤ κ * R := by
            simp only [κ]; rw [div_mul_eq_mul_div, add_mul]
            have : 0 ≤ 3 / P.v0 * R := by positivity
            have e1 : (B : ℝ) * (1 + 1 / P.v0) * R = B * R + R * B / P.v0 := by ring
            rw [e1]; linarith
          linarith
        have hpos : (0 : ℝ) < e * d' := by positivity
        have hd'0 : (0 : ℝ) < d' := by exact_mod_cast hd'1
        have e1 : R / e = (d' * R) / (e * d') := by field_simp
        have e2 : (d' * R) / (e * d') ≤ (N : ℝ) / (e * d') - 1 := by
          rw [div_sub_one hpos.ne']
          exact div_le_div_of_nonneg_right (by linarith) hpos.le
        rw [e1]; linarith
      have hNe : (R / e) ^ 4 < P.cL * ((N / e : ℕ) : ℝ) ^ 4 := by
        have h1 := nat_div_gt N e he1
        have hRv : 1 ≤ R / (P.v0 * e) := by
          rw [le_div_iff₀ (by positivity)]; rw [le_div_iff₀ hv0] at heR; linarith
        have h3R : 3 * R / P.v0 ≤ N := by
          have : 3 * R / P.v0 ≤ κ * R := by
            simp only [κ]
            have : 0 ≤ (B : ℝ) * (1 + 1 / P.v0) * R := by positivity
            rw [add_mul, div_mul_eq_mul_div]; linarith
          linarith
        have h2 : 2 * R / (P.v0 * e) ≤ ((N / e : ℕ) : ℝ) := by
          have : (N : ℝ) / e - 1 ≥ 2 * R / (P.v0 * e) := by
            have : 3 * R / (P.v0 * e) ≤ (N : ℝ) / e := by
              rw [← div_div]; exact div_le_div_of_nonneg_right h3R he0.le
            have e3 : 3 * R / (P.v0 * e) = 2 * R / (P.v0 * e) + R / (P.v0 * e) := by ring
            linarith
          linarith
        have h4 : 2 * (R / e) ≤ P.v0 * ((N / e : ℕ) : ℝ) := by
          have := mul_le_mul_of_nonneg_left h2 hv0.le
          rw [show P.v0 * (2 * R / (P.v0 * e)) = 2 * (R / e) by field_simp] at this
          exact this
        have h5 : (R / e) ^ 4 < (P.v0 * ((N / e : ℕ) : ℝ)) ^ 4 := by
          apply pow_lt_pow_left₀ _ hRe.le (by norm_num)
          linarith
        rw [mul_pow] at h5
        have h6 := P.v0_pow_four_le
        have h7 : 0 ≤ ((N / e : ℕ) : ℝ) ^ 4 := by positivity
        nlinarith
      exact P.LS_estimate hd'1 hRe hM hNe
    · -- `R / e < v₀`: everything vanishes
      have hRe : R / e < P.v0 := by
        rw [div_lt_iff₀ he0]; rw [div_lt_iff₀ hv0] at heR; linarith
      have hRe0 : 0 < R / e := by positivity
      have h4 : (R / e) ^ 4 < P.cL :=
        (pow_lt_pow_left₀ hRe hRe0.le (by norm_num)).trans_le P.v0_pow_four_le
      have hlog : max (Real.log (R / e)) 0 = 0 :=
        max_eq_right (Real.log_nonpos hRe0.le (hRe.le.trans hv01))
      simp only [ε]
      rw [P.LS_eq_zero hd'1 h4, hlog]
      simp only [mul_zero, sub_zero, abs_zero]
      exact P.CLS_nonneg
  -- assemble
  have hc := P.cInf_nonneg
  have hCLS := P.CLS_nonneg
  rw [P.TS_decomp hb R N]
  rw [Finset.sum_congr rfl fun d hd => Finset.sum_congr rfl fun e he => hterm d hd e he]
  simp_rw [Finset.sum_add_distrib]
  have hAb : 2 * P.cInf * Ab b * Real.log R = ∑ d ∈ B.divisors,
      2 * P.cInf * ((Nat.totient d : ℝ) / d) * (Real.log R * ∑' e, ad d e) := by
    unfold Ab; rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro d _; ring
  rw [hAb]
  have hsplit : ∀ d ∈ B.divisors, ∑ e ∈ Icc 1 N,
      2 * P.cInf * ((Nat.totient d : ℝ) / d) * (ad d e * max (Real.log (R / e)) 0) =
      2 * P.cInf * ((Nat.totient d : ℝ) / d) * ∑ e ∈ Icc 1 N, ad d e * max (Real.log (R / e)) 0 :=
    fun d _ => by rw [Finset.mul_sum]
  rw [Finset.sum_congr rfl hsplit]
  have hrearr : ∀ X Y Z : ℝ, X + Y - Z = (X - Z) + Y := fun X Y Z => by ring
  rw [hrearr, ← Finset.sum_sub_distrib]
  have hfirst : |∑ d ∈ B.divisors, (2 * P.cInf * ((Nat.totient d : ℝ) / d) *
      ∑ e ∈ Icc 1 N, ad d e * max (Real.log (R / e)) 0 -
      2 * P.cInf * ((Nat.totient d : ℝ) / d) * (Real.log R * ∑' e, ad d e))| ≤
      2 * P.cInf * B * (2 + Clog) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ d ∈ B.divisors, |2 * P.cInf * ((Nat.totient d : ℝ) / d) *
          ∑ e ∈ Icc 1 N, ad d e * max (Real.log (R / e)) 0 -
          2 * P.cInf * ((Nat.totient d : ℝ) / d) * (Real.log R * ∑' e, ad d e)|
        ≤ ∑ d ∈ B.divisors, 2 * P.cInf * (2 + Clog) * (Nat.totient d : ℝ) := by
          apply Finset.sum_le_sum; intro d hd
          have hd1 := hdivs d hd
          have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
          rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
          have := log_sum_estimate (a := ad d) (A := d) (Nat.cast_nonneg d) (abs_ad_le hd1)
            hR hNR
          calc 2 * P.cInf * ((Nat.totient d : ℝ) / d) *
                |∑ e ∈ Icc 1 N, ad d e * max (Real.log (R / e)) 0 - Real.log R * ∑' e, ad d e|
              ≤ 2 * P.cInf * ((Nat.totient d : ℝ) / d) * (d * (2 + Clog)) :=
                mul_le_mul_of_nonneg_left this (by positivity)
            _ = _ := by field_simp
      _ = 2 * P.cInf * (2 + Clog) * B := by
          rw [← Finset.mul_sum]; congr 1; exact_mod_cast Nat.sum_totient B
      _ = _ := by ring
  have hsecond : |∑ d ∈ B.divisors, ∑ e ∈ Icc 1 N,
      (ArithmeticFunction.moebius e : ℝ) * (Nat.totient d : ℝ) / (e : ℝ) ^ 2 * ε d e| ≤
      2 * B * P.CLS := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ d ∈ B.divisors, |∑ e ∈ Icc 1 N,
          (ArithmeticFunction.moebius e : ℝ) * (Nat.totient d : ℝ) / (e : ℝ) ^ 2 * ε d e|
        ≤ ∑ d ∈ B.divisors, (Nat.totient d : ℝ) * (2 * P.CLS) := by
          apply Finset.sum_le_sum; intro d hd
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          calc ∑ e ∈ Icc 1 N, |(ArithmeticFunction.moebius e : ℝ) * (Nat.totient d : ℝ) /
                (e : ℝ) ^ 2 * ε d e|
              ≤ ∑ e ∈ Icc 1 N, (Nat.totient d : ℝ) * P.CLS * ((e : ℝ) ^ 2)⁻¹ := by
                apply Finset.sum_le_sum; intro e he
                have h1 : |(ArithmeticFunction.moebius e : ℝ)| ≤ 1 := by
                  exact_mod_cast ArithmeticFunction.abs_moebius_le_one
                have h3 : 0 ≤ (Nat.totient d : ℝ) := Nat.cast_nonneg _
                have h5 : 0 ≤ (e : ℝ) ^ 2 := by positivity
                rw [abs_mul, abs_div, abs_mul, abs_of_nonneg h3, abs_of_nonneg h5]
                have h2 := hε d hd e he
                rw [div_eq_mul_inv]
                have h4 : 0 ≤ ((e : ℝ) ^ 2)⁻¹ := by positivity
                calc |(ArithmeticFunction.moebius e : ℝ)| * (Nat.totient d : ℝ) * ((e : ℝ) ^ 2)⁻¹ *
                      |ε d e| ≤ 1 * (Nat.totient d : ℝ) * ((e : ℝ) ^ 2)⁻¹ * P.CLS := by gcongr
                  _ = _ := by ring
            _ = (Nat.totient d : ℝ) * P.CLS * ∑ e ∈ Icc 1 N, ((e : ℝ) ^ 2)⁻¹ := by
                rw [Finset.mul_sum]
            _ ≤ (Nat.totient d : ℝ) * P.CLS * 2 := by
                apply mul_le_mul_of_nonneg_left _ (by positivity)
                have hI : Icc 1 N = Finset.Ioc 0 N := by
                  ext e; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
                rw [hI]; exact sum_inv_sq_le N
            _ = _ := by ring
      _ = 2 * P.CLS * B := by
          rw [← Finset.sum_mul]; rw [show (∑ d ∈ B.divisors, (Nat.totient d : ℝ)) = B by
            exact_mod_cast Nat.sum_totient B]; ring
      _ = _ := by ring
  calc _ ≤ _ := abs_add_le _ _
    _ ≤ 2 * P.cInf * B * (2 + Clog) + 2 * B * P.CLS := add_le_add hfirst hsecond
    _ = _ := by ring

end QParams

end BTwisted
