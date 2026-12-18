import BTwisted.G2
import BTwisted.G2Coord

/-!
# The local covering lemma (Lemma 4.2)

For `g ∈ G₂` and a prime `p > n`, `p ∤ 2b`, with `p^e ∣ Disc K_g` (`e ≥ 1`), the reduction
`ḡ = g mod p` either has index `≥ max(2, e)` (so an unpointed weight of that index applies), or
`e = 1`, `b ≡ s² (mod p)` and `ḡ` has a double root together with the marked root `2s` (or a
double root at infinity), so one of the pointed weights `w_{•1 1²}`, `w_{•1²}` at `2s` is `≥ 1`.

The inputs are the index inequality `v_p(Disc K_g) ≤ ind(ḡ)` (`abo_index`), the square-ratio
`disc g / Disc K_g ∈ ℚ^{×2}` (`disc_ratio_square`) and the elementary fact that an odd valuation
of `A² - 4bB²` forces `b` to be a square modulo `p`.
-/

open Polynomial

namespace BTwisted

/-! ### Odd valuations of `A² - 4bB²` -/

theorem qr_of_odd_val {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) (b : ℤ) :
    ∀ A B : ℤ, A ^ 2 - 4 * b * B ^ 2 ≠ 0 → Odd (padicValInt p (A ^ 2 - 4 * b * B ^ 2)) →
      ∃ s : ZMod p, s ^ 2 = (b : ZMod p) ∧ (A : ZMod p) + 2 * s * B = 0 := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp.out
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have := (ZMod.natCast_eq_zero_iff 2 p).1 (by exact_mod_cast h)
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1 this)
  intro A B
  induction h : (A ^ 2 - 4 * b * B ^ 2).natAbs using Nat.strong_induction_on generalizing A B with
  | _ N ih =>
  intro hne hodd
  by_cases hAB : (p : ℤ) ∣ A ∧ (p : ℤ) ∣ B
  · obtain ⟨⟨A', rfl⟩, ⟨B', rfl⟩⟩ := hAB
    have e : (↑p * A') ^ 2 - 4 * b * (↑p * B') ^ 2 = (p : ℤ) ^ 2 * (A' ^ 2 - 4 * b * B' ^ 2) := by
      ring
    have hp0 : (p : ℤ) ^ 2 ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.out.ne_zero)
    have hne' : A' ^ 2 - 4 * b * B' ^ 2 ≠ 0 := by
      intro h0; apply hne; rw [e, h0, mul_zero]
    have hlt : (A' ^ 2 - 4 * b * B' ^ 2).natAbs < N := by
      rw [← h, e, Int.natAbs_mul]
      have : 1 < ((p : ℤ) ^ 2).natAbs := by
        rw [Int.natAbs_pow, Int.natAbs_natCast]
        have := hp.out.two_le; nlinarith
      have : 0 < (A' ^ 2 - 4 * b * B' ^ 2).natAbs := Int.natAbs_pos.2 hne'
      nlinarith
    have hv : padicValInt p ((↑p * A') ^ 2 - 4 * b * (↑p * B') ^ 2) =
        2 + padicValInt p (A' ^ 2 - 4 * b * B' ^ 2) := by
      rw [e, padicValInt.mul hp0 hne']
      congr 1
      rw [show ((p : ℤ) ^ 2) = ((p ^ 2 : ℕ) : ℤ) by push_cast; rfl, padicValInt.of_nat,
        padicValNat.prime_pow]
    rw [hv] at hodd
    have hodd' : Odd (padicValInt p (A' ^ 2 - 4 * b * B' ^ 2)) := by
      rcases hodd with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
    obtain ⟨s, hs, -⟩ := ih _ hlt A' B' rfl hne' hodd'
    exact ⟨s, hs, by push_cast; simp⟩
  · -- `p` divides `A² - 4bB²` but not both `A`, `B`
    have hdvd : (p : ℤ) ∣ A ^ 2 - 4 * b * B ^ 2 := by
      have : 1 ≤ padicValInt p (A ^ 2 - 4 * b * B ^ 2) := by
        rcases hodd with ⟨k, hk⟩; omega
      have := (padicValInt_dvd_iff 1 (A ^ 2 - 4 * b * B ^ 2)).2 (Or.inr this)
      simpa using this
    have hB : ¬ (p : ℤ) ∣ B := by
      intro hB
      apply hAB
      refine ⟨?_, hB⟩
      have : (p : ℤ) ∣ A ^ 2 := by
        have h1 : (p : ℤ) ∣ 4 * b * B ^ 2 := dvd_mul_of_dvd_right (dvd_pow hB (by norm_num)) _
        have := dvd_add hdvd h1
        simpa using this
      exact hpZ.dvd_of_dvd_pow this
    have hB0 : (B : ZMod p) ≠ 0 := by
      rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hcong : (A : ZMod p) ^ 2 = 4 * b * (B : ZMod p) ^ 2 := by
      have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 hdvd
      push_cast at this
      linear_combination this
    refine ⟨-(A : ZMod p) / (2 * B), ?_, ?_⟩
    · field_simp
      linear_combination hcong
    · field_simp
      ring

/-! ### Coefficient vectors -/

/-- The free-coefficient vector `g⁻` of `g`. -/
def gvec (m : ℕ) (g : ℤ[X]) : Fin m → ℤ := fun i => g.coeff i

lemma polyOf_gvec {n : ℕ} {mon : Bool} {g : ℤ[X]} (hg : g.natDegree = n)
    (hmon : mon = true → g.Monic) : polyOf n mon (gvec (mdim n mon) g) = g := by
  ext j
  simp only [polyOf, coeff_add, coeff_polyLin, gvec]
  cases mon
  · simp only [Bool.false_eq_true, if_false, coeff_zero, zero_add, mdim]
    split_ifs with h
    · rfl
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
  · simp only [if_true, coeff_X_pow, mdim]
    have hm := hmon rfl
    split_ifs with h1 h2 h2
    · omega
    · subst h1; rw [← hg]; simp [hm.leadingCoeff]
    · simp
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]; simp

lemma polyOf_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (n : ℕ) (mon : Bool)
    {m : ℕ} (v : Fin m → R) : polyOf n mon (fun i => φ (v i)) = (polyOf n mon v).map φ := by
  simp only [polyOf, Polynomial.map_add, polyLin_map]
  cases mon <;> simp

lemma polyOf_gvec_map {S : Type*} [CommRing S] (φ : ℤ →+* S) {n : ℕ} {mon : Bool} {g : ℤ[X]}
    (hg : g.natDegree = n) (hmon : mon = true → g.Monic) :
    polyOf n mon (fun i => φ (gvec (mdim n mon) g i)) = g.map φ := by
  rw [polyOf_map, polyOf_gvec hg hmon]

/-! ### The covering lemma -/

lemma wInf_nonneg {p : ℕ} [Fact p.Prime] {m : ℕ} (n : ℕ) (c : ZMod p) (v : Fin m → ZMod p) :
    0 ≤ wInf n c v := by unfold wInf; split_ifs <;> norm_num

lemma divW_nonneg {p : ℕ} [Fact p.Prime] {m : ℕ} (n : ℕ) (mon : Bool) (D : (ZMod p)[X])
    (v : Fin m → ZMod p) : 0 ≤ divW n mon D v := by unfold divW; split_ifs <;> norm_num

/-- **Lemma 4.2 (local covering).** -/
theorem local_cover {n : ℕ} (hn : 4 ≤ n) {b : ℤ} {H : ℝ} {mon : Bool} {g : ℤ[X]}
    (hg : g ∈ G2Sub n b H mon) {p : ℕ} [hp : Fact p.Prime] (hpn : n < p) (hp2 : p ≠ 2)
    (e : ℕ) (he1 : 1 ≤ e) (he : e ≤ padicValInt p (fdisc (rootField g))) :
    IndexGE n (max 2 e)
        (polyOf n mon (fun i => ((gvec (mdim n mon) g i : ℤ) : ZMod p))) ∨
      (e = 1 ∧ ∃ s : ZMod p, s ^ 2 = (b : ZMod p) ∧
        (1 ≤ wPt1 n mon (2 * s) (fun i => ((gvec (mdim n mon) g i : ℤ) : ZMod p)) ∨
         1 ≤ wPt2 n mon (2 * s) (fun i => ((gvec (mdim n mon) g i : ℤ) : ZMod p)))) := by
  classical
  obtain ⟨⟨hgn, -, hS, hnu, hsq⟩, hmon⟩ := hg
  set v : Fin (mdim n mon) → ZMod p := fun i => ((gvec (mdim n mon) g i : ℤ) : ZMod p)
  set gb : (ZMod p)[X] := g.map (Int.castRingHom (ZMod p))
  have hv : polyOf n mon v = gb := polyOf_gvec_map (Int.castRingHom (ZMod p)) hgn hmon
  rw [hv]
  have hdegQ : (toQ g).natDegree = n := by
    rw [← hgn]; exact natDegree_map_eq_of_injective (RingHom.injective_int _) _
  have hirr : Irreducible (g.map (Int.castRingHom ℚ)) :=
    irreducible_of_card_gal (by rw [hdegQ]; omega) (by rw [hdegQ]; exact hS)
  have hα : aeval (rootOf g) g = 0 := by
    have h := rootOf_isRoot (g := g) (by omega)
    rw [IsRoot, eval_map] at h
    rw [aeval_def]
    convert h using 2
  have hab := abo_index hgn hirr hα p hpn
  change IndexGE n (padicValInt p (fdisc (rootField g))) gb at hab
  set v₀ := padicValInt p (fdisc (rootField g))
  by_cases h2 : IndexGE n 2 gb
  · left
    rcases hab with h0 | hk
    · exact Or.inl h0
    rcases h2 with h0 | h2'
    · exact Or.inl h0
    exact Or.inr (max_le h2' (he.trans hk))
  right
  have hv1 : v₀ ≤ 1 := by
    by_contra hc; push_neg at hc; exact h2 (hab.mono hc)
  have he' : e = 1 := by omega
  have hv₀ : v₀ = 1 := by omega
  refine ⟨he', ?_⟩
  have hidx1 : IndexGE n 1 gb := hab.mono (by omega)
  have hdr := double_root_of_index_one hidx1 h2
  -- the valuation of `ν` is odd
  have hK : FiniteDimensional ℚ (rootField g) := by
    have hint : IsIntegral ℚ (rootOf g) := by
      refine ⟨(toQ g) * C (toQ g).leadingCoeff⁻¹, ?_, ?_⟩
      · apply Polynomial.monic_mul_leadingCoeff_inv
        exact hirr.ne_zero
      · rw [eval₂_mul]
        have : eval₂ (algebraMap ℚ ℂ) (rootOf g) (toQ g) = 0 := by
          rw [toQ, eval₂_map]; rw [aeval_def] at hα; convert hα using 2
          exact RingHom.ext_int _ _
        rw [this, zero_mul]
    exact IntermediateField.adjoin.finiteDimensional hint
  have hDK : fdisc (rootField g) ≠ 0 := fdisc_ne_zero hK
  obtain ⟨q, hq0, hq⟩ := disc_ratio_square (by omega) hirr hα
  change (g.discr : ℚ) = fdisc (rootField g) * q ^ 2 at hq
  obtain ⟨z, hz⟩ := hsq
  have hodd : Odd (padicValInt p (nu n b g)) := by
    have hprod : ((nu n b g : ℚ) * fdisc (rootField g)) = ((z : ℚ) / q) ^ 2 := by
      have hz' : (nu n b g : ℚ) * g.discr = (z : ℚ) * z := by exact_mod_cast hz
      rw [hq] at hz'
      field_simp
      linear_combination hz'
    have hne : ((nu n b g : ℚ) * fdisc (rootField g)) ≠ 0 :=
      mul_ne_zero (by exact_mod_cast hnu) (by exact_mod_cast hDK)
    have hzq : (z : ℚ) / q ≠ 0 := by
      intro h0; apply hne; rw [hprod, h0]; ring
    have hval := congrArg (padicValRat p) hprod
    rw [padicValRat.mul (by exact_mod_cast hnu) (by exact_mod_cast hDK), padicValRat.pow _,
      padicValRat.of_int, padicValRat.of_int] at hval
    change (padicValInt p (nu n b g) : ℤ) + (v₀ : ℤ) = _ at hval
    rw [hv₀] at hval
    refine ⟨((padicValRat p ((z : ℚ) / q)) - 1).toNat, ?_⟩
    have hnn : 0 ≤ (padicValInt p (nu n b g) : ℤ) := by positivity
    omega
  obtain ⟨s, hs, hroot⟩ := qr_of_odd_val hp2 b (evenC n b g) (oddC n b g) hnu hodd
  refine ⟨s, hs, ?_⟩
  -- `ḡ(2s) = 0`
  have hgb_deg : gb.natDegree ≤ n := natDegree_map_le.trans hgn.le
  have hgb2s : gb.eval (2 * s) = 0 := by
    have e1 := map_evenC (Int.castRingHom (ZMod p)) n b g
    have e2 := map_oddC (Int.castRingHom (ZMod p)) n b g
    simp only [eq_intCast] at e1 e2
    rw [eval_two_mul_of_sq hgb_deg hs, ← e1, ← e2]
    exact hroot
  have hdvd1 : (X - C (2 * s)) ∣ gb := dvd_iff_isRoot.2 hgb2s
  rcases hdr with ⟨β, hβ⟩ | hdeg
  · by_cases hβs : β = 2 * s
    · right
      subst hβs
      unfold wPt2 divW
      rw [hv, if_pos hβ]
    · left
      have hcop : IsCoprime (X - C (2 * s)) ((X - C β) ^ 2) := by
        apply IsCoprime.pow_right
        apply isCoprime_X_sub_C_of_isUnit_sub
        rw [isUnit_iff_ne_zero, sub_ne_zero]; exact fun h => hβs h.symm
      have hmul : (X - C (2 * s)) * (X - C β) ^ 2 ∣ gb := hcop.mul_dvd hdvd1 hβ
      have hterm : divW n mon ((X - C (2 * s)) * (X - C β) ^ 2) v = 1 := by
        unfold divW; rw [hv, if_pos hmul]
      have hinf : 0 ≤ (if mon then 0 else wInf n (2 * s) v) := by
        split_ifs
        · exact le_refl _
        · exact wInf_nonneg _ _ _
      unfold wPt1
      refine le_trans ?_ (le_add_of_nonneg_right hinf)
      rw [← hterm]
      have hnn : ∀ b' : ZMod p, 0 ≤ divW n mon ((X - C (2 * s)) * (X - C b') ^ 2) v :=
        fun b' => divW_nonneg _ _ _ _
      exact Finset.single_le_sum (fun b' _ => hnn b') (Finset.mem_univ β)
  · left
    have hmonF : mon = false := by
      cases mon
      · rfl
      · exfalso
        have hm := hmon rfl
        have : gb.natDegree = n := by
          rw [← hgn]; exact hm.natDegree_map _
        omega
    subst hmonF
    have hinf : wInf n (2 * s) v = 1 := by
      unfold wInf
      rw [if_pos]
      have hv' : polyOf n false v = gb := hv
      rw [hv']
      refine ⟨hdvd1, coeff_eq_zero_of_natDegree_lt (by omega),
        coeff_eq_zero_of_natDegree_lt (by omega)⟩
    unfold wPt1
    rw [if_neg (by simp), hinf]
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun b' _ => divW_nonneg _ _ _ _)

end BTwisted
