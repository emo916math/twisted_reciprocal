import BTwisted.LiteratureSieve
import BTwisted.G2Aux
import Mathlib.NumberTheory.Chebyshev

/-!
# A one-variable square sieve

If `f ∈ ℤ[X]` has a simple root modulo every prime not dividing `M ≠ 0`, then
`#{s ∈ [-R, R] : f(s) = □} ≤ C R^{7/8}`, uniformly for `|M| ≤ R^e` (Weil's bound and the large
sieve, `LiteratureSieve.lean`; the number of primes from Chebyshev's bound in Mathlib).
-/

open Polynomial Finset Classical

namespace BTwisted

/-! ### Many primes -/

lemma primeCounting_ge_sqrt {Q : ℕ} (hQ : 7 ≤ Q) :
    Real.log 2 / 2 * Real.sqrt Q ≤ (Nat.primeCounting Q : ℝ) := by
  have h1 := Chebyshev.psi_ge_of_seven_le hQ
  have h2 := Chebyshev.psi_le_primeCounting_mul_log Q
  have hQ1 : (1 : ℝ) < Q := by exact_mod_cast (by omega : 1 < Q)
  have hlog : Real.log Q ≤ 2 * Real.sqrt Q := by
    have hs : 0 < Real.sqrt Q := Real.sqrt_pos.2 (by linarith)
    have := Real.log_le_sub_one_of_pos hs
    rw [Real.log_sqrt (by linarith)] at this
    linarith
  have hlp : 0 < Real.log Q := Real.log_pos hQ1
  have hsq : Real.sqrt Q * Real.sqrt Q = Q := Real.mul_self_sqrt (by linarith)
  have hs0 : 0 < Real.sqrt Q := Real.sqrt_pos.2 (by linarith)
  have hπ : (Q : ℝ) * Real.log 2 ≤ Nat.primeCounting Q * (2 * Real.sqrt Q) :=
    (h1.trans h2).trans (mul_le_mul_of_nonneg_left hlog (by positivity))
  have : Real.sqrt Q * (Real.log 2 / 2 * Real.sqrt Q) ≤
      Real.sqrt Q * (Nat.primeCounting Q : ℝ) := by
    have e : Real.sqrt Q * (Real.log 2 / 2 * Real.sqrt Q) =
        Real.log 2 / 2 * (Real.sqrt Q * Real.sqrt Q) := by ring
    rw [e, hsq]; linarith
  exact le_of_mul_le_mul_left this hs0

lemma card_primeFactors_le_log (M : ℕ) (hM : M ≠ 0) :
    (M.primeFactors.card : ℝ) * Real.log 2 ≤ Real.log M := by
  have h2 : 2 ^ M.primeFactors.card ≤ M := by
    calc 2 ^ M.primeFactors.card = ∏ _p ∈ M.primeFactors, 2 := by rw [Finset.prod_const]
      _ ≤ ∏ p ∈ M.primeFactors, p :=
          Finset.prod_le_prod' fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
      _ ≤ M := Nat.le_of_dvd (Nat.pos_of_ne_zero hM) (Nat.prod_primeFactors_dvd M)
  rw [← Real.log_pow]
  exact Real.log_le_log (by positivity) (by exact_mod_cast h2)

/-- **Enough sieving primes**: for `R ≥ R₀(p₀, e)` and `0 < |M| ≤ R^e` there are at least
`R^{1/8}` primes `p ∈ (p₀, √R]` not dividing `M`. -/
lemma many_primes (p₀ e : ℕ) :
    ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ R : ℝ, R₀ ≤ R → ∀ M : ℤ, M ≠ 0 → |(M : ℝ)| ≤ R ^ e →
      R ^ ((1 : ℝ) / 8) ≤ (((Nat.primesLE ⌊Real.sqrt R⌋₊).filter
        (fun p => p₀ < p ∧ ¬ (p : ℤ) ∣ M)).card : ℝ) := by
  set c : ℝ := 1 / 6
  set B : ℝ := 1 + 8 * e / Real.log 2
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hB : 0 ≤ B := by positivity
  set y₀ : ℝ := max 2 ((p₀ + B + 1) / c)
  refine ⟨max (y₀ ^ 8) 81, le_trans (by norm_num) (le_max_right _ _), fun R hR M hM hMR => ?_⟩
  have hR81 : 81 ≤ R := le_trans (le_max_right _ _) hR
  have hR0 : 0 < R := by linarith
  set y := R ^ ((1 : ℝ) / 8)
  have hy0 : 0 < y := Real.rpow_pos_of_pos hR0 _
  have hy8 : y ^ 8 = R := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hR0.le]; norm_num
  have hyy₀ : y₀ ≤ y := by
    by_contra h; push_neg at h
    have : y ^ 8 < y₀ ^ 8 := pow_lt_pow_left₀ h hy0.le (by norm_num)
    linarith [le_max_left (y₀ ^ 8) 81]
  have hy2 : 2 ≤ y := le_trans (le_max_left _ _) hyy₀
  have hyc : (p₀ + B + 1) / c ≤ y := le_trans (le_max_right _ _) hyy₀
  -- `Q = ⌊√R⌋`
  set Q := ⌊Real.sqrt R⌋₊
  have hsR : Real.sqrt R = y ^ 4 := by
    rw [← hy8, show y ^ 8 = (y ^ 4) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have hQ9 : 9 ≤ Q := by
    apply Nat.le_floor
    rw [show ((9 : ℕ) : ℝ) = Real.sqrt 81 by
      rw [show (81 : ℝ) = 9 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num]
    exact Real.sqrt_le_sqrt hR81
  have hQge : y ^ 4 / 2 ≤ Q := by
    have h0 := Nat.lt_floor_add_one (Real.sqrt R)
    have h9 : (9 : ℝ) ≤ Q := by exact_mod_cast hQ9
    have : y ^ 4 < Q + 1 := by rw [← hsR]; exact h0
    linarith
  have hπ := primeCounting_ge_sqrt (by omega : 7 ≤ Q)
  have hsqQ : y ^ 2 / 2 ≤ Real.sqrt Q := by
    rw [show y ^ 2 / 2 = Real.sqrt ((y ^ 2 / 2) ^ 2) by rw [Real.sqrt_sq (by positivity)]]
    apply Real.sqrt_le_sqrt
    nlinarith
  have hl2' : (0.69 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hπ' : c * y ^ 2 ≤ (Nat.primeCounting Q : ℝ) := by
    refine le_trans ?_ hπ
    have : Real.log 2 / 2 * (y ^ 2 / 2) ≤ Real.log 2 / 2 * Real.sqrt Q :=
      mul_le_mul_of_nonneg_left hsqQ (by positivity)
    refine le_trans ?_ this
    simp only [c]; nlinarith
  -- prime factors of `M`
  have hMf : (M.natAbs.primeFactors.card : ℝ) ≤ 8 * e / Real.log 2 * y := by
    have h := card_primeFactors_le_log M.natAbs (Int.natAbs_ne_zero.2 hM)
    have hlog : Real.log (M.natAbs : ℝ) ≤ e * (8 * y) := by
      rw [Nat.cast_natAbs, Int.cast_abs]
      calc Real.log |(M : ℝ)| ≤ Real.log (R ^ e) :=
            Real.log_le_log (by positivity) hMR
        _ = e * Real.log R := by rw [Real.log_pow]
        _ ≤ e * (8 * y) := by
            gcongr
            rw [← hy8, Real.log_pow]
            have := Real.log_le_sub_one_of_pos hy0
            push_cast; linarith
    calc (M.natAbs.primeFactors.card : ℝ) ≤ Real.log (M.natAbs : ℝ) / Real.log 2 := by
          rw [le_div_iff₀ hl2]; exact h
      _ ≤ e * (8 * y) / Real.log 2 := by gcongr
      _ = 8 * e / Real.log 2 * y := by ring
  -- the count
  set P := (Nat.primesLE Q).filter (fun p => p₀ < p ∧ ¬ (p : ℤ) ∣ M)
  have hsub : Nat.primesLE Q ⊆ P ∪ (Finset.range (p₀ + 1) ∪ M.natAbs.primeFactors) := by
    intro p hp
    by_cases h : p₀ < p ∧ ¬ (p : ℤ) ∣ M
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hp, h⟩)
    · refine Finset.mem_union_right _ ?_
      rw [not_and_or, not_not] at h
      rcases h with h | h
      · exact Finset.mem_union_left _ (Finset.mem_range.2 (by omega))
      · refine Finset.mem_union_right _ (Nat.mem_primeFactors.2 ⟨Nat.prime_of_mem_primesLE hp,
          Int.natCast_dvd.1 h, Int.natAbs_ne_zero.2 hM⟩)
  have hcard := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left (Finset.card_union_le _ _) _))
  rw [Nat.primesLE_card_eq_primeCounting, Finset.card_range] at hcard
  have hcard' : (Nat.primeCounting Q : ℝ) ≤ P.card + (p₀ + 1) + M.natAbs.primeFactors.card := by
    exact_mod_cast (by omega : Nat.primeCounting Q ≤ P.card + (p₀ + 1) +
      M.natAbs.primeFactors.card)
  have hyc' : p₀ + B + 1 ≤ c * y := by
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < c)] at hyc; linarith
  have : c * y ^ 2 ≥ (p₀ + B + 1) * y := by nlinarith
  simp only [B] at this
  nlinarith


/-! ### The local density of squares -/

lemma quadChar_ge {F : Type*} [Field F] [Fintype F] [DecidableEq F] (a : F) :
    2 * (if IsSquare a then (1 : ℝ) else 0) - 1 - (if a = 0 then 1 else 0) ≤
      ((quadraticChar F a : ℤ) : ℝ) := by
  by_cases h0 : a = 0
  · subst h0; simp; norm_num
  · by_cases hs : IsSquare a
    · rw [(quadraticChar_one_iff_isSquare h0).2 hs]; simp only [hs, h0, if_true, if_false]
      push_cast; linarith
    · rw [quadraticChar_neg_one_iff_not_isSquare.2 hs]; simp only [hs, h0, if_true, if_false]
      push_cast; linarith

/-- Modulo a large prime, a polynomial with a simple root takes square values on at most
`3/4` of the residues (Weil). -/
lemma card_sqVals_le (p : ℕ) [hp : Fact p.Prime] (d : ℕ) (hpd : (8 * d + 4) ^ 2 ≤ p)
    (f : (ZMod p)[X]) (hd : f.natDegree ≤ d) (s₀ : ZMod p) (h0 : f.eval s₀ = 0)
    (h1 : f.derivative.eval s₀ ≠ 0) :
    ((univ.filter (fun x : ZMod p => IsSquare (f.eval x))).card : ℝ) ≤ 3 / 4 * p := by
  have h16 : 16 ≤ (8 * d + 4) ^ 2 := by
    calc 16 = 4 ^ 2 := by norm_num
      _ ≤ (8 * d + 4) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hp2 : p ≠ 2 := by omega
  have hf0 : f ≠ 0 := by rintro rfl; simp at h1
  have W := weil_quadratic_char p hp2 f s₀ h0 h1
  set Sq := univ.filter (fun x : ZMod p => IsSquare (f.eval x))
  set Z := univ.filter (fun x : ZMod p => f.eval x = 0)
  have hZ : (Z.card : ℝ) ≤ d := by
    have hsub : Z ⊆ f.roots.toFinset := by
      intro x hx
      rw [Multiset.mem_toFinset, mem_roots hf0]
      exact (Finset.mem_filter.1 hx).2
    have := (Finset.card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans
      ((card_roots' f).trans hd))
    exact_mod_cast this
  have hsum : 2 * (Sq.card : ℝ) - p - Z.card ≤
      ∑ x : ZMod p, ((quadraticChar (ZMod p) (f.eval x) : ℤ) : ℝ) := by
    calc 2 * (Sq.card : ℝ) - p - Z.card =
        ∑ x : ZMod p, (2 * (if IsSquare (f.eval x) then (1 : ℝ) else 0) - 1 -
          (if f.eval x = 0 then 1 else 0)) := by
          rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
            Finset.sum_boole, Finset.sum_boole, Finset.sum_const, Finset.card_univ, ZMod.card]
          simp [Sq, Z]
      _ ≤ _ := Finset.sum_le_sum fun x _ => quadChar_ge _
  have hW : ∑ x : ZMod p, ((quadraticChar (ZMod p) (f.eval x) : ℤ) : ℝ) ≤
      d * Real.sqrt p := by
    refine (le_abs_self _).trans (W.trans ?_)
    have : ((f.natDegree : ℝ) - 1) ≤ d := by
      have : (f.natDegree : ℝ) ≤ d := by exact_mod_cast hd
      linarith
    exact mul_le_mul_of_nonneg_right this (Real.sqrt_nonneg _)
  have hsp : (8 * d + 4 : ℝ) ≤ Real.sqrt p := by
    rw [Real.le_sqrt (by positivity) (by positivity)]
    exact_mod_cast hpd
  have hpp : Real.sqrt p * Real.sqrt p = p := Real.mul_self_sqrt (by positivity)
  have hd0 : (0 : ℝ) ≤ d := by positivity
  nlinarith

/-! ### The sieve -/

/-- **The one-variable square sieve.** -/
lemma sieve_count (d e : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℕ, 1 ≤ R → ∀ (f : ℤ[X]) (M : ℤ), f.natDegree ≤ d → M ≠ 0 →
      |(M : ℝ)| ≤ (R : ℝ) ^ e →
      (∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ M → ∃ s₀ : ZMod p,
        (f.map (Int.castRingHom (ZMod p))).eval s₀ = 0 ∧
        (f.map (Int.castRingHom (ZMod p))).derivative.eval s₀ ≠ 0) →
      (((Icc (-(R : ℤ)) R).filter (fun s => IsSquare (f.eval s))).card : ℝ) ≤
        C * (R : ℝ) ^ ((7 : ℝ) / 8) := by
  set p₀ := (8 * d + 4) ^ 2
  obtain ⟨R₀, hR₀1, hR₀⟩ := many_primes p₀ e
  refine ⟨max 12 (3 * R₀ ^ ((1 : ℝ) / 8)), by positivity, fun R hR1 f M hfd hM hMR hsimple => ?_⟩
  have hR : (1 : ℝ) ≤ R := by exact_mod_cast hR1
  have hR0 : (0 : ℝ) < R := by linarith
  set S := (Icc (-(R : ℤ)) R).filter (fun s => IsSquare (f.eval s))
  have hSI : (S.card : ℝ) ≤ 3 * R := by
    have h1 := Finset.card_filter_le (Icc (-(R : ℤ)) R) (fun s => IsSquare (f.eval s))
    rw [Int.card_Icc, show (R : ℤ) + 1 - -R = ((2 * R + 1 : ℕ) : ℤ) by push_cast; ring,
      Int.toNat_natCast] at h1
    have : (S.card : ℝ) ≤ ((2 * R + 1 : ℕ) : ℝ) := by exact_mod_cast h1
    push_cast at this; linarith
  have hsplit : (R : ℝ) = (R : ℝ) ^ ((1 : ℝ) / 8) * (R : ℝ) ^ ((7 : ℝ) / 8) := by
    rw [← Real.rpow_add hR0, show (1 : ℝ) / 8 + 7 / 8 = 1 by norm_num, Real.rpow_one]
  by_cases hRR : (R : ℝ) < R₀
  · -- small `R`: the trivial bound
    calc (S.card : ℝ) ≤ 3 * R := hSI
      _ = 3 * (R : ℝ) ^ ((1 : ℝ) / 8) * (R : ℝ) ^ ((7 : ℝ) / 8) := by
          linear_combination 3 * hsplit
      _ ≤ 3 * R₀ ^ ((1 : ℝ) / 8) * (R : ℝ) ^ ((7 : ℝ) / 8) := by
          gcongr
      _ ≤ max 12 (3 * R₀ ^ ((1 : ℝ) / 8)) * (R : ℝ) ^ ((7 : ℝ) / 8) := by
          gcongr; exact le_max_right _ _
  push_neg at hRR
  set Q := ⌊Real.sqrt R⌋₊
  set P := (Nat.primesLE Q).filter (fun p => p₀ < p ∧ ¬ (p : ℤ) ∣ M)
  have hP := hR₀ R hRR M hM hMR
  have hQ2 : (Q : ℝ) ^ 2 ≤ (R : ℝ) := by
    have := Nat.floor_le (Real.sqrt_nonneg (R : ℝ))
    calc (Q : ℝ) ^ 2 ≤ (Real.sqrt (R : ℝ)) ^ 2 := by gcongr
      _ = (R : ℝ) := Real.sq_sqrt hR0.le
  by_cases hS0 : S = ∅
  · rw [hS0, Finset.card_empty, Nat.cast_zero]; positivity
  have hSne : S.Nonempty := Finset.nonempty_iff_ne_empty.2 hS0
  -- each sieving prime
  have hterm : ∀ p ∈ P, (1 : ℝ) / 3 ≤ (((p - (S.image (fun s : ℤ => (s : ZMod p))).card : ℕ) : ℝ) /
      ((S.image (fun s : ℤ => (s : ZMod p))).card : ℝ)) := by
    intro p hp
    obtain ⟨hpQ, hp₀, hpM⟩ := Finset.mem_filter.1 hp
    have hpp := Nat.prime_of_mem_primesLE hpQ
    haveI := Fact.mk hpp
    obtain ⟨s₀, h0, h1⟩ := hsimple p hpp hpM
    have hloc := card_sqVals_le p d hp₀.le (f.map (Int.castRingHom (ZMod p)))
      ((natDegree_map_le).trans hfd) s₀ h0 h1
    set Im := S.image (fun s : ℤ => (s : ZMod p))
    have hsub : Im ⊆ univ.filter (fun x : ZMod p =>
        IsSquare ((f.map (Int.castRingHom (ZMod p))).eval x)) := by
      intro x hx
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hx
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      obtain ⟨z, hz⟩ := (Finset.mem_filter.1 hs).2
      refine ⟨(z : ZMod p), ?_⟩
      rw [eval_intCast_map, Int.cast_id, hz, map_mul, eq_intCast]
    have hIm : (Im.card : ℝ) ≤ 3 / 4 * p :=
      le_trans (by exact_mod_cast Finset.card_le_card hsub) hloc
    have hIm0 : (0 : ℝ) < Im.card := by
      exact_mod_cast Finset.card_pos.2 (hSne.image _)
    have hImp : Im.card ≤ p := by
      calc Im.card ≤ (univ : Finset (ZMod p)).card := Finset.card_le_univ _
        _ = p := ZMod.card p
    rw [Nat.cast_sub hImp, le_div_iff₀ hIm0]
    linarith
  have hLS := large_sieve S (-(R : ℤ) - 1) (2 * R + 1) (by
    intro s hs
    have := Finset.mem_Icc.1 (Finset.mem_filter.1 hs).1
    constructor <;> push_cast <;> omega) Q P (fun p hp => by
      obtain ⟨hpQ, -, -⟩ := Finset.mem_filter.1 hp
      exact ⟨Nat.prime_of_mem_primesLE hpQ, by
        have := Nat.mem_primesLE.1 hpQ; omega⟩)
  have hsum : (P.card : ℝ) / 3 ≤ ∑ p ∈ P, (((p - (S.image (fun s : ℤ => (s : ZMod p))).card : ℕ) :
      ℝ) / ((S.image (fun s : ℤ => (s : ZMod p))).card : ℝ)) := by
    calc (P.card : ℝ) / 3 = ∑ _p ∈ P, (1 : ℝ) / 3 := by rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ _ := Finset.sum_le_sum hterm
  have hy0 : 0 < (R : ℝ) ^ ((1 : ℝ) / 8) := Real.rpow_pos_of_pos hR0 _
  have h1 : (S.card : ℝ) * ((R : ℝ) ^ ((1 : ℝ) / 8) / 3) ≤ 4 * (R : ℝ) := by
    have hc0 : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
    calc (S.card : ℝ) * ((R : ℝ) ^ ((1 : ℝ) / 8) / 3) ≤ (S.card : ℝ) * ((P.card : ℝ) / 3) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hP (by norm_num)) hc0
      _ ≤ _ := mul_le_mul_of_nonneg_left hsum hc0
      _ ≤ ((2 * R + 1 : ℕ) : ℝ) + (Q : ℝ) ^ 2 := hLS
      _ ≤ 4 * (R : ℝ) := by push_cast; linarith
  have h2 : (S.card : ℝ) ≤ 12 * (R : ℝ) ^ ((7 : ℝ) / 8) := by
    have : (S.card : ℝ) * (R : ℝ) ^ ((1 : ℝ) / 8) ≤
        12 * (R : ℝ) ^ ((7 : ℝ) / 8) * (R : ℝ) ^ ((1 : ℝ) / 8) := by
      have e : 12 * (R : ℝ) ^ ((7 : ℝ) / 8) * (R : ℝ) ^ ((1 : ℝ) / 8) = 12 * (R : ℝ) := by
        linear_combination (-12) * hsplit
      rw [e]; linarith
    exact le_of_mul_le_mul_right this hy0
  exact h2.trans (by gcongr; exact le_max_left _ _)

end BTwisted
