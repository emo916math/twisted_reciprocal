import BTwisted.G2ExcAlg
import BTwisted.G2Sieve1
import Mathlib.Analysis.PSeries

/-!
# Lemma 4.4: exceptional polynomials

Write `g = g₀ + s (X - a)²` (`a = ±2√b`, `s = g₂`, `g₀` with no `X²` term). Then `g(a), g'(a)`
depend only on `g₀`, which therefore lies in `O(H^{m-1-7/8})` classes (`pair_gcd_count`), and for
each such `g₀` off a Schwartz–Zippel exceptional set, `s` is restricted to the `O(H^{7/8})`
values where `F(s) = lc² ν(g_s) Disc(g_s)` is a square (`sieve_count`).
-/

open Polynomial Finset Classical

namespace BTwisted

/-! ### Pairs with a large common divisor -/

lemma pair_gcd_count (R' : ℕ) (T : ℝ) (hT : 1 ≤ T) :
    (((Icc (-(R' : ℤ)) R' ×ˢ Icc (-(R' : ℤ)) R').filter
      (fun AB : ℤ × ℤ => T < (Int.gcd AB.1 AB.2 : ℝ))).card : ℝ) ≤ 18 * (R' : ℝ) ^ 2 / T := by
  set I := Icc (-(R' : ℤ)) R'
  set D := Ioc ⌊T⌋₊ R'
  set Mu : ℕ → Finset ℤ := fun d => I.filter (fun t : ℤ => (d : ℤ) ∣ t)
  have hsub : (I ×ˢ I).filter (fun AB : ℤ × ℤ => T < (Int.gcd AB.1 AB.2 : ℝ)) ⊆
      D.biUnion (fun d => Mu d ×ˢ Mu d) := by
    intro AB h
    obtain ⟨hAB, hT'⟩ := Finset.mem_filter.1 h
    obtain ⟨hA, hB⟩ := Finset.mem_product.1 hAB
    set g := Int.gcd AB.1 AB.2
    have hg1 : (1 : ℝ) < g := lt_of_le_of_lt hT hT'
    have hg0 : 0 < g := by exact_mod_cast (show (0 : ℝ) < g by linarith)
    have hgR : g ≤ R' := by
      rcases Int.gcd_pos_iff.1 hg0 with h0 | h0
      · have := Int.gcd_le_natAbs_left AB.2 h0
        have := Finset.mem_Icc.1 hA; omega
      · have := Int.gcd_le_natAbs_right AB.1 h0
        have := Finset.mem_Icc.1 hB; omega
    refine Finset.mem_biUnion.2 ⟨g, Finset.mem_Ioc.2 ⟨Nat.floor_lt (by linarith) |>.2 hT', hgR⟩,
      Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨hA, Int.gcd_dvd_left _ _⟩,
        Finset.mem_filter.2 ⟨hB, Int.gcd_dvd_right _ _⟩⟩⟩
  have hcard := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hT0 : 0 < T := by linarith
  calc _ ≤ ((∑ d ∈ D, (Mu d ×ˢ Mu d).card : ℕ) : ℝ) := by exact_mod_cast hcard
    _ = ∑ d ∈ D, ((Mu d).card : ℝ) ^ 2 := by
        push_cast; refine Finset.sum_congr rfl fun d _ => ?_
        rw [Finset.card_product]; push_cast; ring
    _ ≤ ∑ d ∈ D, 9 * (R' : ℝ) ^ 2 * ((d : ℝ) ^ 2)⁻¹ := by
        refine Finset.sum_le_sum fun d hd => ?_
        obtain ⟨hd1, hd2⟩ := Finset.mem_Ioc.1 hd
        have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
        have hdR : (d : ℝ) ≤ R' := by exact_mod_cast hd2
        have h1 := card_filter_dvd_le R' d (by omega)
        have h2 : ((Mu d).card : ℝ) ≤ 3 * R' / d := by
          refine h1.trans ?_
          rw [div_add_one hd0.ne', div_le_div_iff_of_pos_right hd0]; linarith
        have h3 : ((Mu d).card : ℝ) ^ 2 ≤ (3 * R' / d) ^ 2 := by gcongr
        refine h3.trans (le_of_eq ?_)
        field_simp; ring
    _ = 9 * (R' : ℝ) ^ 2 * ∑ d ∈ D, ((d : ℝ) ^ 2)⁻¹ := by rw [Finset.mul_sum]
    _ ≤ 9 * (R' : ℝ) ^ 2 * (2 / (⌊T⌋₊ + 1)) := by
        gcongr
        refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (t := Ioo ⌊T⌋₊ (R' + 1)) ?_
          (fun _ _ _ => by positivity)) (sum_Ioo_inv_sq_le _ _)
        intro d hd
        obtain ⟨h1, h2⟩ := Finset.mem_Ioc.1 hd
        exact Finset.mem_Ioo.2 ⟨h1, by omega⟩
    _ ≤ 9 * (R' : ℝ) ^ 2 * (2 / T) := by
        gcongr
        exact (Nat.lt_floor_add_one T).le
    _ = 18 * (R' : ℝ) ^ 2 / T := by ring

/-! ### The box without its first two coordinates -/

lemma card_tailBox (k R : ℕ) (hk : 2 ≤ k) :
    (Fintype.piFinset (fun i : Fin k => if (i : ℕ) < 2 then ({0} : Finset ℤ)
      else Icc (-(R : ℤ)) R)).card = (2 * R + 1) ^ (k - 2) := by
  rw [Fintype.card_piFinset]
  have : ∀ i : Fin k, (if (i : ℕ) < 2 then ({0} : Finset ℤ) else Icc (-(R : ℤ)) R).card =
      if (i : ℕ) < 2 then 1 else 2 * R + 1 := by
    intro i
    split_ifs
    · rfl
    · rw [Int.card_Icc, show (R : ℤ) + 1 - -R = ((2 * R + 1 : ℕ) : ℤ) by push_cast; ring,
        Int.toNat_natCast]
  simp only [this]
  rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
  congr 1
  have h1 : (univ.filter (fun i : Fin k => ¬ (i : ℕ) < 2)).card +
      (univ.filter (fun i : Fin k => (i : ℕ) < 2)).card = k := by
    rw [add_comm, Finset.card_filter_add_card_filter_not]; simp
  have h2 : (univ.filter (fun i : Fin k => (i : ℕ) < 2)).card = 2 := by
    have : (univ.filter (fun i : Fin k => (i : ℕ) < 2)) =
        (Finset.range 2).attachFin (fun m hm => by simp at hm; omega) := by
      ext i; simp
    rw [this, Finset.card_attachFin]; simp
  omega


/-! ### `g₀` with `gcd(g₀(a), g₀'(a))` large -/

lemma natDegree_g0x_le {n : ℕ} {mon : Bool} {k : ℕ} (hkn : k ≤ n) (y : Fin k → ℤ) :
    (g0x n mon y).natDegree ≤ n := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro j hj
  have hj' : n < j := by exact_mod_cast hj
  rw [coeff_g0x, if_neg (by omega), dif_neg (by simp only [jdx2]; split_ifs <;> omega)]
  simp

lemma abs_coeff_g0x_le {n : ℕ} {mon : Bool} {k R : ℕ} (hR : 1 ≤ R) (y : Fin k → ℤ)
    (hy : ∀ i, |(y i : ℝ)| ≤ R) (j : ℕ) : |((g0x n mon y).coeff j : ℝ)| ≤ 2 * R := by
  rw [coeff_g0x]
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  push_cast
  refine (abs_add_le _ _).trans ?_
  have h1 : |(if mon = true ∧ j = n then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> simp
  have h2 : |((if h : j ≠ 2 ∧ jdx2 j < k then y ⟨jdx2 j, h.2⟩ else 0 : ℤ) : ℝ)| ≤ R := by
    split_ifs
    · exact hy _
    · simp
  have h1' : |((if mon = true ∧ j = n then (1 : ℤ) else 0 : ℤ) : ℝ)| ≤ 1 := by
    split_ifs <;> simp
  linarith [h1', h2]

lemma g0x_sub {n : ℕ} {mon : Bool} {k : ℕ} (hk : 2 ≤ k) (y y' : Fin k → ℤ)
    (ht : ∀ i : Fin k, 2 ≤ (i : ℕ) → y i = y' i) :
    g0x n mon y - g0x n mon y' = C (y ⟨0, by omega⟩ - y' ⟨0, by omega⟩) +
      C (y ⟨1, by omega⟩ - y' ⟨1, by omega⟩) * X := by
  ext j
  rw [coeff_sub, coeff_g0x, coeff_g0x, coeff_add, coeff_C, coeff_C_mul_X]
  obtain rfl | rfl | rfl | hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ 3 ≤ j := by omega
  · rw [dif_pos (by simp [jdx2]; omega), dif_pos (by simp [jdx2]; omega)]
    simp [jdx2]
  · rw [dif_pos (by simp [jdx2]; omega), dif_pos (by simp [jdx2]; omega)]
    simp [jdx2]
  · simp
  · rw [if_neg (show j ≠ 0 by omega), if_neg (show j ≠ 1 by omega)]
    by_cases h : j ≠ 2 ∧ jdx2 j < k
    · rw [dif_pos h, dif_pos h, ht _ (by simp only [jdx2]; split_ifs <;> omega)]
      ring
    · rw [dif_neg h, dif_neg h]; ring

/-- The bound `L` with `|g₀(a)|, |g₀'(a)| ≤ L R` on the box of radius `R`. -/
noncomputable def Lbd (n : ℕ) (a : ℤ) : ℕ :=
  ⌈(∑ i ∈ range (n + 1), |(a : ℝ)| ^ i) * (2 * (n + 1))⌉₊

lemma abs_evals_le {n : ℕ} {mon : Bool} {k R : ℕ} (hkn : k ≤ n) (hR : 1 ≤ R) (a : ℤ)
    (y : Fin k → ℤ) (hy : ∀ i, |(y i : ℝ)| ≤ R) :
    |(((g0x n mon y).eval a : ℤ) : ℝ)| ≤ (Lbd n a * R : ℕ) ∧
      |(((g0x n mon y).derivative.eval a : ℤ) : ℝ)| ≤ (Lbd n a * R : ℕ) := by
  set Sa := ∑ i ∈ range (n + 1), |(a : ℝ)| ^ i
  have hSa : 0 ≤ Sa := Finset.sum_nonneg fun _ _ => by positivity
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hL : Sa * (2 * (n + 1)) * R ≤ (Lbd n a * R : ℕ) := by
    push_cast
    exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by linarith)
  have hd := natDegree_g0x_le (mon := mon) hkn y
  constructor
  · refine (abs_eval_le hd a (2 * R) (abs_coeff_g0x_le hR y hy)).trans (le_trans ?_ hL)
    have : (2 : ℝ) * R ≤ 2 * (n + 1) * R := by nlinarith
    calc Sa * (2 * R) = Sa * (2 * R) := rfl
      _ ≤ Sa * (2 * (n + 1) * R) := by gcongr
      _ = _ := by ring
  · have hd' : (g0x n mon y).derivative.natDegree ≤ n :=
      (natDegree_derivative_le _).trans (by omega)
    refine (abs_eval_le hd' a (2 * (n + 1) * R) ?_).trans (le_of_eq_of_le ?_ hL)
    · intro j
      rw [coeff_derivative]
      push_cast
      rw [abs_mul]
      by_cases hj : j + 1 ≤ n
      · have h1 := abs_coeff_g0x_le (n := n) (mon := mon) hR y hy (j + 1)
        have h2 : |((j : ℝ) + 1)| ≤ n + 1 := by
          rw [abs_of_nonneg (by positivity)]
          have : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
          linarith
        calc |((g0x n mon y).coeff (j + 1) : ℝ)| * |((j : ℝ) + 1)| ≤ (2 * R) * (n + 1) :=
              mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
          _ = _ := by ring
      · rw [coeff_eq_zero_of_natDegree_lt (by omega)]; simp; positivity
    · ring

lemma goodY_count {n : ℕ} (mon : Bool) {k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) (a : ℤ) (R : ℕ)
    (hR : 1 ≤ R) (T : ℝ) (hT : 1 ≤ T) :
    (((Fintype.piFinset (fun _ : Fin k => Icc (-(R : ℤ)) R)).filter (fun y =>
      T < (Int.gcd ((g0x n mon y).eval a) ((g0x n mon y).derivative.eval a) : ℝ))).card : ℝ) ≤
      (2 * R + 1 : ℝ) ^ (k - 2) * (18 * ((Lbd n a * R : ℕ) : ℝ) ^ 2 / T) := by
  set R' := Lbd n a * R
  set I := Icc (-(R : ℤ)) R
  set I' := Icc (-(R' : ℤ)) R'
  set TB := Fintype.piFinset (fun i : Fin k => if (i : ℕ) < 2 then ({0} : Finset ℤ) else I)
  set GP := (I' ×ˢ I').filter (fun AB : ℤ × ℤ => T < (Int.gcd AB.1 AB.2 : ℝ))
  set tl : (Fin k → ℤ) → (Fin k → ℤ) := fun y i => if (i : ℕ) < 2 then 0 else y i
  set Φ : (Fin k → ℤ) → (Fin k → ℤ) × (ℤ × ℤ) := fun y =>
    (tl y, ((g0x n mon y).eval a, (g0x n mon y).derivative.eval a))
  have hmaps : Set.MapsTo Φ ↑((Fintype.piFinset (fun _ : Fin k => I)).filter (fun y =>
      T < (Int.gcd ((g0x n mon y).eval a) ((g0x n mon y).derivative.eval a) : ℝ)))
      ↑(TB ×ˢ GP) := by
    intro y hy
    obtain ⟨hyB, hyg⟩ := Finset.mem_filter.1 hy
    have hyR : ∀ i, |(y i : ℝ)| ≤ R := by
      intro i
      have := Finset.mem_Icc.1 (Fintype.mem_piFinset.1 hyB i)
      rw [abs_le]; constructor <;> exact_mod_cast (by omega : _)
    obtain ⟨hA, hB⟩ := abs_evals_le (mon := mon) hkn hR a y hyR
    have toI' : ∀ z : ℤ, |(z : ℝ)| ≤ (R' : ℕ) → z ∈ I' := by
      intro z hz
      rw [← Int.cast_abs] at hz
      have : |z| ≤ (R' : ℤ) := by exact_mod_cast hz
      rw [abs_le] at this
      exact Finset.mem_Icc.2 this
    refine Finset.mem_product.2 ⟨Fintype.mem_piFinset.2 fun i => ?_, Finset.mem_filter.2
      ⟨Finset.mem_product.2 ⟨toI' _ hA, toI' _ hB⟩, hyg⟩⟩
    show (if (i : ℕ) < 2 then 0 else y i) ∈ _
    split_ifs
    · simp
    · exact Fintype.mem_piFinset.1 hyB i
  have hinj : Set.InjOn Φ ↑((Fintype.piFinset (fun _ : Fin k => I)).filter (fun y =>
      T < (Int.gcd ((g0x n mon y).eval a) ((g0x n mon y).derivative.eval a) : ℝ))) := by
    intro y _ y' _ he
    simp only [Φ, Prod.mk.injEq] at he
    obtain ⟨htl, hA, hB⟩ := he
    have ht : ∀ i : Fin k, 2 ≤ (i : ℕ) → y i = y' i := by
      intro i hi
      have := congrFun htl i
      simp only [tl, if_neg (show ¬ (i : ℕ) < 2 by omega)] at this
      exact this
    have hD := g0x_sub (n := n) (mon := mon) hk y y' ht
    have e1 := congrArg (fun P => P.eval a) hD
    have e2 := congrArg (fun P => P.derivative.eval a) hD
    simp only [eval_sub, eval_add, eval_C, eval_mul, eval_X, derivative_sub, derivative_add,
      derivative_C, derivative_mul, derivative_X, zero_add, zero_mul, mul_one] at e1 e2
    rw [hA, sub_self] at e1
    rw [hB, sub_self] at e2
    funext i
    by_cases hi : (i : ℕ) < 2
    · rcases (by omega : (i : ℕ) = 0 ∨ (i : ℕ) = 1) with h | h
      · have : i = ⟨0, by omega⟩ := Fin.ext h
        rw [this]
        rw [← e2, zero_mul, add_zero] at e1
        linarith
      · have : i = ⟨1, by omega⟩ := Fin.ext h
        rw [this]
        linarith
    · exact ht i (by omega)
  have hc := Finset.card_le_card_of_injOn Φ hmaps hinj
  rw [Finset.card_product, card_tailBox k R hk] at hc
  have hGP := pair_gcd_count R' T hT
  calc _ ≤ (((2 * R + 1) ^ (k - 2) * GP.card : ℕ) : ℝ) := by exact_mod_cast hc
    _ = (2 * R + 1 : ℝ) ^ (k - 2) * (GP.card : ℝ) := by push_cast; ring
    _ ≤ _ := by gcongr


/-! ### The generic polynomials -/

/-- The generic `g₀`. -/
noncomputable def G0gen (n : ℕ) (mon : Bool) (k : ℕ) : (MvPolynomial (Fin k) ℤ)[X] :=
  g0x n mon (fun i : Fin k => MvPolynomial.X i)

lemma map_G0gen (n : ℕ) (mon : Bool) {k : ℕ} (y : Fin k → ℤ) :
    (G0gen n mon k).map (MvPolynomial.eval y) = g0x n mon y := by
  unfold G0gen; rw [map_g0x]; simp

/-- `g₀(a)`, generically. -/
noncomputable def Lgen (n : ℕ) (mon : Bool) (a : ℤ) (k : ℕ) : MvPolynomial (Fin k) ℤ :=
  (G0gen n mon k).eval (MvPolynomial.C a)

lemma eval_Lgen (n : ℕ) (mon : Bool) (a : ℤ) {k : ℕ} (y : Fin k → ℤ) :
    MvPolynomial.eval y (Lgen n mon a k) = (g0x n mon y).eval a := by
  unfold Lgen
  rw [← eval_map_hom, map_G0gen, MvPolynomial.eval_C]

/-- `4a² · lc · g₀(a) · E(g₀)`, generically. -/
noncomputable def Mgen (n : ℕ) (mon : Bool) (a : ℤ) (k : ℕ) : MvPolynomial (Fin k) ℤ :=
  MvPolynomial.C (4 * a ^ 2) * (G0gen n mon k).coeff n * Lgen n mon a k * Egen n mon a k

lemma eval_Mgen (n : ℕ) (mon : Bool) (a : ℤ) {k : ℕ} (y : Fin k → ℤ) :
    MvPolynomial.eval y (Mgen n mon a k) =
      4 * a ^ 2 * (g0x n mon y).coeff n * (g0x n mon y).eval a * Eres n a (g0x n mon y) := by
  unfold Mgen
  rw [map_mul, map_mul, map_mul, MvPolynomial.eval_C, eval_Lgen, eval_Egen, ← coeff_map,
    map_G0gen]

lemma Lgen_ne_zero (n : ℕ) (mon : Bool) (a : ℤ) {k : ℕ} (hk : 2 ≤ k) : Lgen n mon a k ≠ 0 := by
  intro h0
  set y1 : Fin k → ℤ := fun i => if (i : ℕ) = 0 then 1 else 0
  have hD := g0x_sub (n := n) (mon := mon) hk y1 0 (fun i hi => by
    simp only [y1, Pi.zero_apply]; rw [if_neg (by omega)])
  have e := congrArg (fun P => P.eval a) hD
  simp only [y1, Pi.zero_apply, eval_sub, eval_add, eval_C, eval_mul, eval_X] at e
  have h1 := eval_Lgen n mon a y1
  have h2 := eval_Lgen n mon a (0 : Fin k → ℤ)
  rw [h0, map_zero] at h1 h2
  simp only [y1] at h1
  rw [← h1, ← h2] at e
  simp at e

lemma abs_coeff_q_le (a : ℤ) (ha : 1 ≤ |a|) (j : ℕ) :
    |(((X - C a) ^ 2 : ℤ[X]).coeff j : ℝ)| ≤ 2 * |(a : ℝ)| + (a : ℝ) ^ 2 := by
  have e : ((X - C a) ^ 2 : ℤ[X]) = X ^ 2 + C (-2 * a) * X + C (a ^ 2) := by
    simp only [C_mul, C_neg, C_pow]; ring_nf; try simp; try ring
  have ha' : (1 : ℝ) ≤ |(a : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast ha
  have hsq : (0 : ℝ) ≤ (a : ℝ) ^ 2 := sq_nonneg _
  rw [e, coeff_add, coeff_add, coeff_X_pow, coeff_C_mul_X, coeff_C]
  obtain rfl | rfl | rfl | hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ 3 ≤ j := by omega
  · simp <;> nlinarith [abs_nonneg (a : ℝ)]
  · simp <;> nlinarith [abs_nonneg (a : ℝ)]
  · simp <;> nlinarith [abs_nonneg (a : ℝ)]
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; simp; positivity

/-! ### The count for fixed `a` -/

theorem exc_bound_a (n : ℕ) (hn : 4 ≤ n) {b : ℤ} (hb : b ≠ 0) (mon : Bool) {r a : ℤ}
    (hbr : b = r ^ 2) (har : a = 2 * r ∨ a = -2 * r) (ha : 2 ≤ |a|) :
    ∃ C : ℝ, ∀ H : ℝ, 2 ≤ H →
      (({g | g ∈ G2Sub n b H mon ∧
        H ^ ((7 : ℝ) / 8) < (Int.gcd (g.eval a) (g.derivative.eval a) : ℝ)}.ncard : ℕ) : ℝ) ≤
        C * H ^ (mdim n mon - 1) := by
  obtain ⟨K, hK1, hKg⟩ := coeff_bound_G2 n hb
  set k := mdim n mon - 1 with hk
  have hk3 : 3 ≤ k := by simp only [hk, mdim]; split_ifs <;> omega
  have hkn : k ≤ n := by simp only [hk, mdim]; split_ifs <;> omega
  set Pb := Lgen n mon a k * Egen n mon a k
  have hPb : Pb ≠ 0 := mul_ne_zero (Lgen_ne_zero n mon a (by omega)) (Egen_ne_zero hn mon ha)
  set D := Pb.totalDegree
  set Mg := Mgen n mon a k
  set Am : ℝ := ∑ s ∈ Mg.support, |(Mg.coeff s : ℝ)|
  have hAm : 0 ≤ Am := Finset.sum_nonneg fun _ _ => abs_nonneg _
  set e := ⌈Am⌉₊ + Mg.totalDegree
  obtain ⟨Cs, hCs0, hCs⟩ := sieve_count (2 * n + 1) e
  set L := Lbd n a
  set K' : ℝ := K * (1 + |(a : ℝ)|) ^ 2
  have hK'1 : 1 ≤ K' := by
    have : (1 : ℝ) ≤ (1 + |(a : ℝ)|) ^ 2 := one_le_pow₀ (by linarith [abs_nonneg (a : ℝ)])
    nlinarith
  set C₀ : ℝ := (D * 3 ^ k + 3 ^ (k - 2) * 18 * (L : ℝ) ^ 2 * Cs * K') * K' ^ k
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  have hC₀ : 0 ≤ C₀ := by positivity
  refine ⟨C₀, fun H hH => ?_⟩
  have hH1 : (1 : ℝ) ≤ H := by linarith
  have hH0 : (0 : ℝ) < H := by linarith
  set R : ℕ := ⌊K' * H⌋₊
  have hKH : 2 ≤ K' * H := by nlinarith
  have hR2 : 2 ≤ R := Nat.le_floor (by push_cast; linarith)
  have hR1 : 1 ≤ R := by omega
  have hRKH : (R : ℝ) ≤ K' * H := Nat.floor_le (by positivity)
  have hR1r : (1 : ℝ) ≤ R := by exact_mod_cast hR1
  have hR2r : (2 : ℝ) ≤ R := by exact_mod_cast hR2
  set T : ℝ := H ^ ((7 : ℝ) / 8)
  have hT1 : 1 ≤ T := Real.one_le_rpow hH1 (by norm_num)
  have hT0 : 0 < T := by linarith
  set S := {g | g ∈ G2Sub n b H mon ∧ T < (Int.gcd (g.eval a) (g.derivative.eval a) : ℝ)}
  set I := Icc (-(R : ℤ)) R
  set Box := Fintype.piFinset (fun _ : Fin k => I)
  set q : ℤ[X] := (X - C a) ^ 2
  have hqd : q.natDegree = 2 := by rw [natDegree_pow, natDegree_X_sub_C]
  set Ψ : (Fin k → ℤ) × ℤ → ℤ[X] := fun ys => g0x n mon ys.1 + C ys.2 * q
  have hΨa : ∀ y s, (Ψ (y, s)).eval a = (g0x n mon y).eval a := by
    intro y s; simp [Ψ, q]
  have hΨd : ∀ y s, (Ψ (y, s)).derivative.eval a = (g0x n mon y).derivative.eval a := by
    intro y s; simp [Ψ, q, derivative_pow]
  have hΨn : ∀ y s, (Ψ (y, s)).coeff n = (g0x n mon y).coeff n := by
    intro y s
    simp only [Ψ, coeff_add, coeff_C_mul]
    rw [coeff_eq_zero_of_natDegree_lt (p := q) (by omega)]; ring
  have toI : ∀ z : ℤ, |(z : ℝ)| ≤ K' * H → z ∈ I := by
    intro z hz
    have : z.natAbs ≤ R := by
      apply Nat.le_floor; rw [Nat.cast_natAbs, Int.cast_abs]; exact hz
    rw [Finset.mem_Icc]; constructor <;> omega
  -- every element of `S` is some `Ψ (y, s)`
  have hdecomp : ∀ g ∈ S, ∃ y ∈ Box, ∃ s ∈ I, Ψ (y, s) = g := by
    intro g hg
    have hgn : g.natDegree = n := hg.1.1.1
    have hc := hKg H mon g hg.1
    set s := g.coeff 2
    set g₀ := g - C s * q
    have hlt : (C s * q).natDegree < g.natDegree :=
      (natDegree_C_mul_le _ _).trans_lt (by omega)
    have hg₀d : g₀.natDegree = n := by rw [natDegree_sub_eq_left_of_natDegree_lt hlt, hgn]
    have hg₀n : g₀.coeff n = g.coeff n := by
      simp only [g₀, coeff_sub, coeff_C_mul]
      rw [coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree < n)]; ring
    have hmon : mon = true → g₀.Monic := by
      intro hm
      have := hg.1.2 hm
      rw [Monic, leadingCoeff, hgn] at this
      rw [Monic, leadingCoeff, hg₀d, hg₀n]; exact this
    have hg₀2 : g₀.coeff 2 = 0 := by
      simp only [g₀, coeff_sub, coeff_C_mul]
      have : q.coeff 2 = 1 := by
        have h := ((monic_X_sub_C a).pow 2).coeff_natDegree
        rwa [hqd] at h
      rw [this]; ring
    have he := eq_g0x (by omega) hg₀d hmon hg₀2
    have hcoef : ∀ j, |(g₀.coeff j : ℝ)| ≤ K' * H := by
      intro j
      simp only [g₀, coeff_sub, coeff_C_mul]
      push_cast
      have h1 := hc j
      have h2 := hc 2
      have h3 := abs_coeff_q_le a (by linarith) j
      have hKH0 : 0 ≤ K * H := by positivity
      calc |(g.coeff j : ℝ) - (s : ℝ) * (q.coeff j : ℝ)|
          ≤ |(g.coeff j : ℝ)| + |(s : ℝ)| * |(q.coeff j : ℝ)| := by
            rw [← abs_mul]; exact abs_sub _ _
        _ ≤ K * H + K * H * (2 * |(a : ℝ)| + (a : ℝ) ^ 2) := by
            gcongr
        _ = K' * H := by
            simp only [K']; rw [show (a : ℝ) ^ 2 = |(a : ℝ)| ^ 2 from (sq_abs _).symm]; ring
    refine ⟨fun i => g₀.coeff (idx2 i), Fintype.mem_piFinset.2 fun i => toI _ (hcoef _), s,
      toI _ ((hc 2).trans (by
        have : (1 : ℝ) ≤ (1 + |(a : ℝ)|) ^ 2 := one_le_pow₀ (by linarith [abs_nonneg (a : ℝ)])
        have : K * H ≤ K * (1 + |(a : ℝ)|) ^ 2 * H := by nlinarith
        exact this)), ?_⟩
    show g0x n mon _ + C s * q = g
    rw [← he]; simp [g₀]
  apply ncard_le_of_finset _ _ (by positivity)
  intro F hF
  set Fp := (Box ×ˢ I).filter (fun ys => Ψ ys ∈ S)
  have hFsub : F ⊆ Fp.image Ψ := by
    intro g hg
    obtain ⟨y, hy, s, hs, he⟩ := hdecomp g (hF hg)
    refine Finset.mem_image.2 ⟨(y, s), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hy, hs⟩, ?_⟩, he⟩
    rw [he]; exact hF hg
  set cnt : (Fin k → ℤ) → ℕ := fun y => (I.filter (fun s => Ψ (y, s) ∈ S)).card
  have hFp : Fp.card = ∑ y ∈ Box, cnt y := by
    rw [Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [cnt]
    rw [Finset.card_filter]
  have hcntI : ∀ y, cnt y ≤ 2 * R + 1 := by
    intro y
    refine (Finset.card_filter_le _ _).trans ?_
    rw [Int.card_Icc, show (R : ℤ) + 1 - -R = ((2 * R + 1 : ℕ) : ℤ) by push_cast; ring,
      Int.toNat_natCast]
  set good : (Fin k → ℤ) → Prop := fun y =>
    T < (Int.gcd ((g0x n mon y).eval a) ((g0x n mon y).derivative.eval a) : ℝ)
  -- the fiber bound off the exceptional set
  have hcnt : ∀ y ∈ Box, MvPolynomial.eval y Pb ≠ 0 →
      (cnt y : ℝ) ≤ if good y then Cs * (R : ℝ) ^ ((7 : ℝ) / 8) else 0 := by
    intro y hy hPy
    split_ifs with hgood
    · by_cases hlc : (g0x n mon y).coeff n = 0
      · have : cnt y = 0 := by
          simp only [cnt]
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro s _ hs
          have h1 : (Ψ (y, s)).natDegree = n := hs.1.1.1
          have h2 : (Ψ (y, s)).coeff n ≠ 0 := by
            rw [← h1]
            exact leadingCoeff_ne_zero.2 (by intro h; rw [h, natDegree_zero] at h1; omega)
          rw [hΨn, hlc] at h2; exact h2 rfl
        rw [this]; simp only [Nat.cast_zero]; positivity
      · set g0 := g0x n mon y
        have hsub : I.filter (fun s => Ψ (y, s) ∈ S) ⊆
            I.filter (fun s => IsSquare ((Fline n a g0).eval s)) := by
          intro s hs
          obtain ⟨hsI, hsS⟩ := Finset.mem_filter.1 hs
          exact Finset.mem_filter.2 ⟨hsI, isSquare_Fline (by omega) hbr har hsS.1.1.1
            hsS.1.1.2.2.2.2⟩
        have hyR : ∀ i, |(y i : ℝ)| ≤ R := by
          intro i
          have := Finset.mem_Icc.1 (Fintype.mem_piFinset.1 hy i)
          rw [abs_le]; constructor <;> exact_mod_cast (by omega : _)
        rw [map_mul, eval_Lgen, eval_Egen] at hPy
        obtain ⟨hA0, hE0⟩ := mul_ne_zero_iff.1 hPy
        set M := MvPolynomial.eval y Mg
        have hM : M = 4 * a ^ 2 * g0.coeff n * g0.eval a * Eres n a g0 := eval_Mgen n mon a y
        have ha0 : a ≠ 0 := by intro h; rw [h] at ha; simp at ha
        have h4 : (4 : ℤ) * a ^ 2 ≠ 0 := by positivity
        have hM0 : M ≠ 0 := by
          rw [hM]; exact mul_ne_zero (mul_ne_zero (mul_ne_zero h4 hlc) hA0) hE0
        have hMR : |(M : ℝ)| ≤ (R : ℝ) ^ e := by
          have h := abs_mvEval_le Mg y hR1r hyR
          have hA2 : Am ≤ (R : ℝ) ^ ⌈Am⌉₊ := by
            calc Am ≤ (⌈Am⌉₊ : ℝ) := Nat.le_ceil _
              _ ≤ (2 : ℝ) ^ ⌈Am⌉₊ := by exact_mod_cast (Nat.lt_two_pow_self).le
              _ ≤ (R : ℝ) ^ ⌈Am⌉₊ := by gcongr
          calc |(M : ℝ)| ≤ Am * (R : ℝ) ^ Mg.totalDegree := h
            _ ≤ (R : ℝ) ^ ⌈Am⌉₊ * (R : ℝ) ^ Mg.totalDegree := by gcongr
            _ = (R : ℝ) ^ e := by rw [← pow_add]
        have hsimple : ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ M → ∃ s₀ : ZMod p,
            ((Fline n a g0).map (Int.castRingHom (ZMod p))).eval s₀ = 0 ∧
            ((Fline n a g0).map (Int.castRingHom (ZMod p))).derivative.eval s₀ ≠ 0 := by
          intro p hp hpM
          haveI := Fact.mk hp
          set φ := Int.castRingHom (ZMod p)
          have hMp : φ M ≠ 0 := by
            rw [eq_intCast, Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]; exact hpM
          rw [hM, map_mul, map_mul, map_mul, map_mul] at hMp
          obtain ⟨hMp', hEp⟩ := mul_ne_zero_iff.1 hMp
          obtain ⟨hMp'', hAp⟩ := mul_ne_zero_iff.1 hMp'
          obtain ⟨h4p, hlp⟩ := mul_ne_zero_iff.1 hMp''
          obtain ⟨s₀, h0, h1⟩ := Fline_simple_root (F := ZMod p) (n := n) (a := φ a)
            (g₀ := g0.map φ) (by rw [map_pow, map_ofNat] at h4p; exact h4p)
            (by rw [coeff_map]; exact hlp) (by rw [eval_map_hom]; exact hAp)
            (by rw [← map_Eres]; exact hEp)
          exact ⟨s₀, by rw [map_Fline]; exact h0, by rw [map_Fline]; exact h1⟩
        have hsv := hCs R hR1 (Fline n a g0) M (natDegree_Fline_le n a g0) hM0 hMR hsimple
        calc (cnt y : ℝ) ≤ ((I.filter (fun s => IsSquare ((Fline n a g0).eval s))).card : ℝ) := by
              exact_mod_cast Finset.card_le_card hsub
          _ ≤ _ := hsv
    · have : cnt y = 0 := by
        simp only [cnt]
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro s _ hs
        have h2 := hs.2
        rw [hΨa, hΨd] at h2
        exact hgood h2
      rw [this]; simp
  set Z := Box.filter (fun y => MvPolynomial.eval y Pb = 0)
  have hZ : Z.card ≤ D * (2 * R + 1) ^ (k - 1) := sz_count (by omega) Pb hPb R
  have hsplit := Finset.sum_filter_add_sum_filter_not Box
    (fun y => MvPolynomial.eval y Pb = 0) (fun y => (cnt y : ℝ))
  have hpart1 : ∑ y ∈ Z, (cnt y : ℝ) ≤ D * (3 * R : ℝ) ^ k := by
    calc ∑ y ∈ Z, (cnt y : ℝ) ≤ ∑ y ∈ Z, ((2 * R + 1 : ℕ) : ℝ) :=
          Finset.sum_le_sum fun y _ => by exact_mod_cast hcntI y
      _ = Z.card * ((2 * R + 1 : ℕ) : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (D * (2 * R + 1) ^ (k - 1) : ℕ) * ((2 * R + 1 : ℕ) : ℝ) := by gcongr
      _ = D * ((2 * R + 1 : ℕ) : ℝ) ^ k := by
          push_cast
          rw [mul_assoc, ← pow_succ, show k - 1 + 1 = k by omega]
      _ ≤ D * (3 * R : ℝ) ^ k := by
          gcongr; push_cast; linarith
  have hG := goodY_count (n := n) mon (by omega : 2 ≤ k) hkn a R hR1 T hT1
  have hR78 : (R : ℝ) ^ ((7 : ℝ) / 8) ≤ K' * T := by
    calc (R : ℝ) ^ ((7 : ℝ) / 8) ≤ (K' * H) ^ ((7 : ℝ) / 8) :=
          Real.rpow_le_rpow (by positivity) hRKH (by norm_num)
      _ = K' ^ ((7 : ℝ) / 8) * T := Real.mul_rpow (by positivity) hH0.le
      _ ≤ K' ^ (1 : ℝ) * T :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hK'1 (by norm_num)) hT0.le
      _ = K' * T := by rw [Real.rpow_one]
  have hpart2 : ∑ y ∈ Box.filter (fun y => ¬ MvPolynomial.eval y Pb = 0), (cnt y : ℝ) ≤
      3 ^ (k - 2) * 18 * (L : ℝ) ^ 2 * Cs * K' * (R : ℝ) ^ k := by
    calc ∑ y ∈ Box.filter (fun y => ¬ MvPolynomial.eval y Pb = 0), (cnt y : ℝ)
        ≤ ∑ y ∈ Box.filter (fun y => ¬ MvPolynomial.eval y Pb = 0),
            (if good y then Cs * (R : ℝ) ^ ((7 : ℝ) / 8) else 0) := by
          refine Finset.sum_le_sum fun y hy => ?_
          obtain ⟨hyB, hy0⟩ := Finset.mem_filter.1 hy
          exact hcnt y hyB hy0
      _ ≤ ∑ y ∈ Box, (if good y then Cs * (R : ℝ) ^ ((7 : ℝ) / 8) else 0) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun y _ _ => by split_ifs <;> positivity
      _ = ((Box.filter good).card : ℝ) * (Cs * (R : ℝ) ^ ((7 : ℝ) / 8)) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((2 * R + 1 : ℝ) ^ (k - 2) * (18 * ((L * R : ℕ) : ℝ) ^ 2 / T)) *
            (Cs * (K' * T)) :=
          mul_le_mul hG (mul_le_mul_of_nonneg_left hR78 hCs0) (by positivity) (by positivity)
      _ = (2 * R + 1 : ℝ) ^ (k - 2) * 18 * (L : ℝ) ^ 2 * Cs * K' * (R : ℝ) ^ 2 := by
          push_cast; field_simp
      _ ≤ (3 * R : ℝ) ^ (k - 2) * 18 * (L : ℝ) ^ 2 * Cs * K' * (R : ℝ) ^ 2 := by
          gcongr; linarith
      _ = 3 ^ (k - 2) * 18 * (L : ℝ) ^ 2 * Cs * K' * (R : ℝ) ^ k := by
          rw [mul_pow]
          have : (R : ℝ) ^ k = (R : ℝ) ^ (k - 2) * (R : ℝ) ^ 2 := by
            rw [← pow_add]; congr 1; omega
          rw [this]; ring
  calc (F.card : ℝ) ≤ (Fp.image Ψ).card := by exact_mod_cast Finset.card_le_card hFsub
    _ ≤ Fp.card := by exact_mod_cast Finset.card_image_le
    _ = ∑ y ∈ Box, (cnt y : ℝ) := by rw [hFp]; push_cast; rfl
    _ = ∑ y ∈ Z, (cnt y : ℝ) +
        ∑ y ∈ Box.filter (fun y => ¬ MvPolynomial.eval y Pb = 0), (cnt y : ℝ) := hsplit.symm
    _ ≤ D * (3 * R : ℝ) ^ k + 3 ^ (k - 2) * 18 * (L : ℝ) ^ 2 * Cs * K' * (R : ℝ) ^ k :=
        add_le_add hpart1 hpart2
    _ = (D * 3 ^ k + 3 ^ (k - 2) * 18 * (L : ℝ) ^ 2 * Cs * K') * (R : ℝ) ^ k := by ring
    _ ≤ (D * 3 ^ k + 3 ^ (k - 2) * 18 * (L : ℝ) ^ 2 * Cs * K') * (K' * H) ^ k := by gcongr
    _ = C₀ * H ^ k := by simp only [C₀]; ring

end BTwisted
