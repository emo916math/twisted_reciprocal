import Mathlib

/-!
# Elementary counting lemmas for Case III

* `card_residue_le`: integers in `[-R, R]` with prescribed residues modulo a set of primes;
* `abs_mvEval_le`: the size of an integer polynomial at an integer point;
* `card_filter_dvd_le`, `sum_triple_dvd_le`: the average of `gcd(a, b, c)` over a box is bounded.
-/

open Finset

namespace BTwisted

/-- Integers `c ∈ [-R, R]` whose residues modulo the primes of `L` lie in prescribed sets of
size `≤ k`: at most `k^{|L|} (2R / ∏ L + 1)` of them (blocks of length `∏ L`, no CRT needed). -/
lemma card_residue_le (R : ℕ) (L : Finset ℕ) (hL : ∀ p ∈ L, p.Prime)
    (T : ∀ p : ℕ, Finset (ZMod p)) (k : ℕ) (hT : ∀ p ∈ L, (T p).card ≤ k) :
    ((((Icc (-(R : ℤ)) R).filter (fun c : ℤ => ∀ p ∈ L, (c : ZMod p) ∈ T p)).card : ℕ) : ℝ) ≤
      (k : ℝ) ^ L.card * (2 * R / (∏ p ∈ L, (p : ℝ)) + 1) := by
  classical
  set M : ℕ := ∏ p ∈ L, p with hM
  have hM0 : 0 < M := Finset.prod_pos fun p hp => (hL p hp).pos
  have hMz : (0 : ℤ) < M := by exact_mod_cast hM0
  set A := (Icc (-(R : ℤ)) R).filter (fun c : ℤ => ∀ p ∈ L, (c : ZMod p) ∈ T p)
  let φ : ℤ → ℤ × ((p : L) → ZMod p.1) := fun c => ((c + R) / M, fun p => (c : ZMod p.1))
  set B := Icc (0 : ℤ) ((2 * R : ℤ) / M) ×ˢ Fintype.piFinset (fun p : L => T p.1)
  have hmaps : ∀ c ∈ A, φ c ∈ B := by
    intro c hc
    obtain ⟨hc1, hc2⟩ := Finset.mem_filter.1 hc
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hc1
    refine Finset.mem_product.2 ⟨Finset.mem_Icc.2 ⟨Int.ediv_nonneg (by omega) hMz.le, ?_⟩, ?_⟩
    · exact Int.ediv_le_ediv hMz (by omega)
    · exact Fintype.mem_piFinset.2 fun p => hc2 p.1 p.2
  have hinj : Set.InjOn φ A := by
    intro c hc c' hc' h
    simp only [φ, Prod.mk.injEq] at h
    obtain ⟨hq, hr⟩ := h
    have hdvd : ∀ p ∈ L, p ∣ (c - c').natAbs := by
      intro p hp
      have := congrFun hr ⟨p, hp⟩
      simp only at this
      rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at this
      have h' : (p : ℤ) ∣ c - c' := by rw [← neg_sub]; exact (dvd_neg).2 this
      exact Int.natCast_dvd.1 h'
    have hMd : M ∣ (c - c').natAbs :=
      Finset.prod_primes_dvd _ (fun p hp => (hL p hp).prime) hdvd
    have hMd' : (M : ℤ) ∣ c - c' := Int.natCast_dvd.2 hMd
    have e1 := Int.emod_add_ediv_mul (c + R) M
    have e2 := Int.emod_add_ediv_mul (c' + R) M
    have r1 := Int.emod_nonneg (c + R) hMz.ne'
    have r2 := Int.emod_nonneg (c' + R) hMz.ne'
    have r1' := Int.emod_lt_of_pos (c + R) hMz
    have r2' := Int.emod_lt_of_pos (c' + R) hMz
    rw [hq] at e1
    have hlt : (c - c').natAbs < (M : ℤ).natAbs := by
      have : |c - c'| < (M : ℤ) := by rw [abs_lt]; constructor <;> nlinarith
      zify; rwa [abs_of_pos hMz]
    have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hMd' hlt
    omega
  have hcard : A.card ≤ B.card := Finset.card_le_card_of_injOn φ hmaps hinj
  have hB1 : ((Fintype.piFinset (fun p : L => T p.1)).card : ℝ) ≤ (k : ℝ) ^ L.card := by
    rw [Fintype.card_piFinset]
    have := Finset.prod_le_pow_card (univ : Finset L) (fun p => (T p.1).card) k
      (fun p _ => hT p.1 p.2)
    rw [Finset.card_univ, Fintype.card_coe] at this
    exact_mod_cast this
  have hB2 : ((Icc (0 : ℤ) ((2 * R : ℤ) / M)).card : ℝ) ≤ 2 * R / (M : ℝ) + 1 := by
    rw [Int.card_Icc]
    · have hq : ((2 * R : ℤ) / M) * M ≤ 2 * R := Int.ediv_mul_le _ hMz.ne'
      have hq0 : 0 ≤ (2 * R : ℤ) / M := Int.ediv_nonneg (by positivity) hMz.le
      rw [show (2 * R : ℤ) / M + 1 - 0 = (2 * R : ℤ) / M + 1 by ring, ← Int.cast_natCast (R := ℝ),
        Int.toNat_of_nonneg (by omega)]
      push_cast
      have hMr : (0 : ℝ) < M := by exact_mod_cast hM0
      have : (((2 * R : ℤ) / M : ℤ) : ℝ) ≤ 2 * R / M := by
        rw [le_div_iff₀ hMr]; exact_mod_cast hq
      linarith
  have hB : (B.card : ℝ) ≤ (2 * R / (M : ℝ) + 1) * (k : ℝ) ^ L.card := by
    rw [Finset.card_product, Nat.cast_mul]
    exact mul_le_mul hB2 hB1 (by positivity) (by positivity)
  have hMcast : (M : ℝ) = ∏ p ∈ L, (p : ℝ) := by rw [hM]; push_cast; rfl
  rw [← hMcast]
  calc (A.card : ℝ) ≤ B.card := by exact_mod_cast hcard
    _ ≤ _ := hB
    _ = _ := by ring

/-- `|P(x)| ≤ (∑ |coeffs|) R^{deg P}` for `|xᵢ| ≤ R`, `R ≥ 1`. -/
lemma abs_mvEval_le {k : ℕ} (P : MvPolynomial (Fin k) ℤ) (x : Fin k → ℤ) {R : ℝ} (hR : 1 ≤ R)
    (hx : ∀ i, |(x i : ℝ)| ≤ R) :
    |((MvPolynomial.eval x P : ℤ) : ℝ)| ≤
      (∑ s ∈ P.support, |(P.coeff s : ℝ)|) * R ^ P.totalDegree := by
  rw [MvPolynomial.eval_eq', Finset.sum_mul]
  push_cast
  refine (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s hs => ?_)
  rw [abs_mul]
  gcongr
  rw [Finset.abs_prod]
  calc ∏ i, |((x i : ℝ) ^ s i)| ≤ ∏ i, R ^ s i := by
        gcongr with i
        rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hx i) _
    _ = R ^ (∑ i, s i) := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ R ^ P.totalDegree := by
        apply pow_le_pow_right₀ hR
        have := MvPolynomial.le_totalDegree hs
        rwa [Finsupp.sum_fintype _ _ (by simp)] at this

/-- Multiples of `d` in `[-R, R]`: at most `2R/d + 1`. -/
lemma card_filter_dvd_le (R d : ℕ) (hd : 0 < d) :
    ((((Icc (-(R : ℤ)) R).filter (fun t : ℤ => (d : ℤ) ∣ t)).card : ℕ) : ℝ) ≤ 2 * R / d + 1 := by
  have hdz : (0 : ℤ) < d := by exact_mod_cast hd
  set q : ℤ := (R : ℤ) / d
  have hsub : ((Icc (-(R : ℤ)) R).filter (fun t : ℤ => (d : ℤ) ∣ t)).image
      (fun t : ℤ => t / (d : ℤ)) ⊆
      Icc (-q) q := by
    intro u hu
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hu
    obtain ⟨ht1, ⟨w, rfl⟩⟩ := Finset.mem_filter.1 ht
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 ht1
    rw [Int.mul_ediv_cancel_left _ hdz.ne']
    refine Finset.mem_Icc.2 ⟨?_, ?_⟩
    · have : -w ≤ q := (Int.le_ediv_iff_mul_le hdz).2 (by nlinarith)
      omega
    · exact (Int.le_ediv_iff_mul_le hdz).2 (by nlinarith)
  have hinj : Set.InjOn (fun t : ℤ => t / (d : ℤ))
      ((Icc (-(R : ℤ)) R).filter (fun t : ℤ => (d : ℤ) ∣ t) : Set ℤ) := by
    intro t ht t' ht' h
    obtain ⟨-, ⟨w, rfl⟩⟩ := Finset.mem_filter.1 ht
    obtain ⟨-, ⟨w', rfl⟩⟩ := Finset.mem_filter.1 ht'
    simp only [Int.mul_ediv_cancel_left _ hdz.ne'] at h
    rw [h]
  rw [← Finset.card_image_of_injOn hinj]
  have hc := Finset.card_le_card hsub
  rw [Int.card_Icc] at hc
  have hq0 : 0 ≤ q := Int.ediv_nonneg (by positivity) hdz.le
  rw [show q + 1 - -q = 2 * q + 1 by ring] at hc
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  have hqr : (q : ℝ) ≤ R / d := by
    rw [le_div_iff₀ hdr]; exact_mod_cast Int.ediv_mul_le _ hdz.ne'
  have : ((Finset.image (fun t : ℤ => t / (d : ℤ))
      ((Icc (-(R : ℤ)) R).filter (fun t : ℤ => (d : ℤ) ∣ t))).card : ℝ) ≤
      ((2 * q + 1 : ℤ) : ℝ) := by
    rw [show ((2 * q + 1 : ℤ) : ℝ) = (((2 * q + 1).toNat : ℕ) : ℝ) by
      rw [← Int.cast_natCast (R := ℝ), Int.toNat_of_nonneg (by omega)]]
    exact_mod_cast hc
  push_cast at this
  have e : 2 * (R : ℝ) / d = 2 * (R / d) := by ring
  rw [e]
  linarith

/-- **The average of `gcd(xₐ, x_b, x_c)` is bounded**, in the form used: summing
`∑_{d ≤ R, d ∣ xₐ, x_b, x_c} d` over the box `[-R, R]^k` gives `≤ 2 (3R)^k`. -/
lemma sum_triple_dvd_le (R k : ℕ) (hR : 1 ≤ R) (a b c : Fin k) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) :
    ∑ x ∈ Fintype.piFinset (fun _ : Fin k => Icc (-(R : ℤ)) R),
      ∑ d ∈ Icc 1 R, (if (d : ℤ) ∣ x a ∧ (d : ℤ) ∣ x b ∧ (d : ℤ) ∣ x c then (d : ℝ) else 0) ≤
      2 * (3 * R : ℝ) ^ k := by
  classical
  rw [Finset.sum_comm]
  set T : Finset (Fin k) := {a, b, c}
  have hT : T.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]
  have hRr : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have key : ∀ d ∈ Icc 1 R,
      ∑ x ∈ Fintype.piFinset (fun _ : Fin k => Icc (-(R : ℤ)) R),
        (if (d : ℤ) ∣ x a ∧ (d : ℤ) ∣ x b ∧ (d : ℤ) ∣ x c then (d : ℝ) else 0) ≤
      (d : ℝ) * ((1 / (d : ℝ)) ^ 3 * (3 * R : ℝ) ^ k) := by
    intro d hd
    obtain ⟨hd1, hdR⟩ := Finset.mem_Icc.1 hd
    have hdr : (0 : ℝ) < d := by exact_mod_cast hd1
    let f : Fin k → ℤ → ℝ := fun i t => if i ∈ T ∧ ¬ (d : ℤ) ∣ t then 0 else 1
    have hprod : ∀ x : Fin k → ℤ, (if (d : ℤ) ∣ x a ∧ (d : ℤ) ∣ x b ∧ (d : ℤ) ∣ x c then
        (d : ℝ) else 0) = d * ∏ i, f i (x i) := by
      intro x
      by_cases h : (d : ℤ) ∣ x a ∧ (d : ℤ) ∣ x b ∧ (d : ℤ) ∣ x c
      · rw [if_pos h, Finset.prod_eq_one, mul_one]
        intro i _
        simp only [f]
        rw [if_neg]
        rintro ⟨hi, hn⟩
        simp only [T, Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl | rfl
        · exact hn h.1
        · exact hn h.2.1
        · exact hn h.2.2
      · rw [if_neg h]
        push_neg at h
        have : ∃ i ∈ T, ¬ (d : ℤ) ∣ x i := by
          by_cases ha : (d : ℤ) ∣ x a
          · by_cases hb : (d : ℤ) ∣ x b
            · exact ⟨c, by simp [T], h ha hb⟩
            · exact ⟨b, by simp [T], hb⟩
          · exact ⟨a, by simp [T], ha⟩
        obtain ⟨i, hi, hn⟩ := this
        rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [f, hi, hn]), mul_zero]
    simp_rw [hprod]
    rw [← Finset.mul_sum, ← Finset.prod_univ_sum]
    gcongr
    calc ∏ i, ∑ t ∈ Icc (-(R : ℤ)) R, f i t ≤
        ∏ i : Fin k, (3 * R : ℝ) * (if i ∈ T then 1 / (d : ℝ) else 1) := by
          refine Finset.prod_le_prod₀ (fun i _ => Finset.sum_nonneg fun t _ => by
            simp only [f]; split_ifs <;> norm_num) fun i _ => ?_
          by_cases hi : i ∈ T
          · rw [if_pos hi]
            have : ∑ t ∈ Icc (-(R : ℤ)) R, f i t =
                (((Icc (-(R : ℤ)) R).filter (fun t : ℤ => (d : ℤ) ∣ t)).card : ℝ) := by
              rw [Finset.card_filter, Nat.cast_sum]
              refine Finset.sum_congr rfl fun t _ => ?_
              simp only [f, hi, true_and]
              split_ifs <;> simp_all
            rw [this]
            refine (card_filter_dvd_le R d hd1).trans ?_
            have hdR' : (d : ℝ) ≤ R := by exact_mod_cast hdR
            rw [div_add_one hdr.ne', mul_one_div, div_le_div_iff_of_pos_right hdr]
            linarith
          · rw [if_neg hi, mul_one]
            have : ∑ t ∈ Icc (-(R : ℤ)) R, f i t = ((Icc (-(R : ℤ)) R).card : ℝ) := by
              simp [f, hi]
            rw [this, Int.card_Icc, show (R : ℤ) + 1 - -R = 2 * R + 1 by ring]
            rw [show ((2 * (R : ℤ) + 1).toNat : ℝ) = 2 * R + 1 by
              rw [show 2 * (R : ℤ) + 1 = ((2 * R + 1 : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast]
              push_cast; ring]
            linarith
      _ = (1 / (d : ℝ)) ^ 3 * (3 * R : ℝ) ^ k := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const, hT]
          ring
  refine (Finset.sum_le_sum key).trans ?_
  have hs : ∑ d ∈ Icc 1 R, (d : ℝ) * ((1 / (d : ℝ)) ^ 3 * (3 * R : ℝ) ^ k) =
      (∑ d ∈ Icc 1 R, ((d : ℝ) ^ 2)⁻¹) * (3 * R : ℝ) ^ k := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun d hd => ?_
    have : (d : ℝ) ≠ 0 := by
      have := (Finset.mem_Icc.1 hd).1; positivity
    field_simp
  rw [hs]
  gcongr
  have h := sum_Ioo_inv_sq_le (α := ℝ) 0 (R + 1)
  have e : Finset.Ioo 0 (R + 1) = Finset.Icc 1 R := by
    ext i; simp only [Finset.mem_Ioo, Finset.mem_Icc]; omega
  rw [e] at h
  simpa using h

end BTwisted
