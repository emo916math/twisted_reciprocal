import BTwisted.G2DD
import BTwisted.G2Count
import BTwisted.G2Cover

/-!
# Case III, second part: the large primes have product `> H`

Write `g = G + c₀` with `G` the nonconstant part. Every large prime `p ∣ D₀(g)` divides
`N(G) = Γ₁(G) Γ₂(G)` (`prime_info`), and, unless `p ∣ g_n, g_{n-1}, g_{n-2}`, pins `c₀ mod p`
to a set of size `≤ n + 1`. `N` is a nonzero polynomial in the coefficients of `G`.
-/

open Polynomial Finset Classical

namespace BTwisted

/-- **The information carried by a large prime** `p ∣ D₀(G + c₀)`. -/
lemma prime_info {n : ℕ} (hn : 4 ≤ n) {b : ℤ} {H : ℝ} {mon : Bool} {G : ℤ[X]} {c0 : ℤ}
    (hg : G + C c0 ∈ G2Sub n b H mon) (p : ℕ) [hp : Fact p.Prime] (hpn : n < p)
    (hpD : p ∈ (D0 (G + C c0)).primeFactors) :
    (p : ℤ) ∣ Gam1 n G * Gam2 n b G ∧
      (((p : ℤ) ∣ G.coeff n ∧ (p : ℤ) ∣ G.coeff (n - 1) ∧ (p : ℤ) ∣ G.coeff (n - 2)) ∨
        ((c0 : ℤ) : ZMod p) ∈ Tp (G.map (Int.castRingHom (ZMod p))) (b : ZMod p)) := by
  set g := G + C c0 with hgdef
  have hgn : g.natDegree = n := hg.1.1
  have hmon : mon = true → g.Monic := hg.2
  set φ := Int.castRingHom (ZMod p)
  set Gb := G.map φ
  have hgmap : g.map φ = Gb + C (c0 : ZMod p) := by simp [g, Gb, φ]
  have hp2 : p ≠ 2 := by omega
  obtain ⟨-, hpD', hD0⟩ := Nat.mem_primeFactors.1 hpD
  have hv : 1 ≤ padicValInt p (fdisc (rootField g)) := by
    have h1 : (p : ℤ) ^ 1 ∣ fdisc (rootField g) := by
      rw [pow_one]; exact Int.natCast_dvd.2 hpD'
    rcases (padicValInt_dvd_iff 1 _).1 h1 with h0 | h0
    · exfalso; apply hD0; simp [D0, h0]
    · exact h0
  have hcov := local_cover hn hg hpn hp2 1 le_rfl hv
  have hpoly : polyOf n mon (fun i => ((gvec (mdim n mon) g i : ℤ) : ZMod p)) = g.map φ :=
    polyOf_gvec_map φ hgn hmon
  rw [hpoly] at hcov
  have hcoef : ∀ j, 1 ≤ j → (Gb + C (c0 : ZMod p)).coeff j = ((G.coeff j : ℤ) : ZMod p) := by
    intro j hj
    rw [coeff_add, coeff_map, coeff_C, if_neg (by omega), add_zero]; rfl
  rcases hcov with hi | ⟨-, s, hs, hw⟩
  · rw [show max 2 1 = 2 from rfl] at hi
    refine ⟨dvd_mul_of_dvd_left (dvd_Gam1 (by omega) hgn p hpn hi) _, ?_⟩
    by_cases hJ : (p : ℤ) ∣ G.coeff n ∧ (p : ℤ) ∣ G.coeff (n - 1) ∧ (p : ℤ) ∣ G.coeff (n - 2)
    · exact Or.inl hJ
    right
    rw [hgmap] at hi
    refine mem_Tp_of_index (by omega) hpn (b : ZMod p) ?_ hi ?_
    · rw [← hgmap, ← hgn]; exact natDegree_map_le
    · rw [hcoef n (by omega), hcoef (n - 1) (by omega), hcoef (n - 2) (by omega)]
      simp only [ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact hJ
  · -- type (ii): a root at `2s` and a double root (possibly at infinity)
    have key : (g.map φ).eval (2 * s) = 0 ∧
        ((∃ β, (X - C β) ^ 2 ∣ g.map φ) ∨
          ((g.map φ).coeff n = 0 ∧ (g.map φ).coeff (n - 1) = 0)) := by
      rcases hw with h1 | h2
      · by_cases hex : ∃ β, (X - C (2 * s)) * (X - C β) ^ 2 ∣
            polyOf n mon (fun i => ((gvec (mdim n mon) g i : ℤ) : ZMod p))
        · obtain ⟨β, hβ⟩ := hex
          rw [hpoly] at hβ
          refine ⟨?_, Or.inl ⟨β, (dvd_mul_left _ _).trans hβ⟩⟩
          exact (dvd_iff_isRoot.1 ((dvd_mul_right _ _).trans hβ))
        · push_neg at hex
          have hsum : ∑ β : ZMod p, divW n mon ((X - C (2 * s)) * (X - C β) ^ 2)
              (fun i => ((gvec (mdim n mon) g i : ℤ) : ZMod p)) = 0 :=
            Finset.sum_eq_zero fun β _ => by unfold divW; rw [if_neg (hex β)]
          unfold wPt1 at h1
          rw [hsum, zero_add] at h1
          cases mon
          · simp only [Bool.false_eq_true, if_false] at h1
            unfold wInf at h1
            split_ifs at h1 with hc
            · rw [hpoly] at hc
              exact ⟨dvd_iff_isRoot.1 hc.1, Or.inr ⟨hc.2.1, hc.2.2⟩⟩
            · norm_num at h1
          · simp only [if_true] at h1; norm_num at h1
      · unfold wPt2 divW at h2
        split_ifs at h2 with hc
        · rw [hpoly] at hc
          exact ⟨dvd_iff_isRoot.1 ((dvd_pow_self _ two_ne_zero).trans hc),
            Or.inl ⟨2 * s, hc⟩⟩
        · norm_num at h2
    obtain ⟨hroot, hdbl⟩ := key
    refine ⟨dvd_mul_of_dvd_right (dvd_Gam2 (by omega) hgn p hs hroot hdbl) _, Or.inr ?_⟩
    refine Finset.mem_filter.2 ⟨mem_univ _, Or.inl ⟨s, hs, ?_⟩⟩
    rw [← hgmap]; exact hroot

/-! ### The nonconstant part as a function of its coefficients -/

/-- `G(x) = [Xⁿ] + ∑ᵢ xᵢ X^{i+1}`. -/
noncomputable def Gx {R : Type*} [CommRing R] (n : ℕ) (mon : Bool) {k : ℕ} (x : Fin k → R) : R[X] :=
  (if mon then X ^ n else 0) + ∑ i : Fin k, C (x i) * X ^ ((i : ℕ) + 1)

lemma map_Gx {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (n : ℕ) (mon : Bool) {k : ℕ}
    (x : Fin k → R) : (Gx n mon x).map φ = Gx n mon (fun i => φ (x i)) := by
  unfold Gx
  cases mon <;> simp [Polynomial.map_sum]

lemma coeff_Gx {R : Type*} [CommRing R] (n : ℕ) (mon : Bool) {k : ℕ} (x : Fin k → R) (j : ℕ) :
    (Gx n mon x).coeff j = (if mon = true ∧ j = n then 1 else 0) +
      if h : 0 < j ∧ j - 1 < k then x ⟨j - 1, h.2⟩ else 0 := by
  unfold Gx
  rw [coeff_add, finsetSum_coeff]
  congr 1
  · cases mon <;> simp [coeff_X_pow]
  · simp only [coeff_C_mul_X_pow]
    split_ifs with h
    · rw [Finset.sum_eq_single ⟨j - 1, h.2⟩]
      · rw [if_pos (by simp; omega)]
      · intro i _ hi
        rw [if_neg]
        intro e; apply hi; ext; simp; omega
      · simp
    · refine Finset.sum_eq_zero fun i _ => ?_
      rw [if_neg]
      intro e; apply h; constructor <;> omega

/-- Every `g` of degree `n` (monic if `mon`) is `G(x) + c₀`. -/
lemma eq_Gx_add_C {n : ℕ} (hn : 1 ≤ n) {mon : Bool} {g : ℤ[X]} (hg : g.natDegree = n)
    (hmon : mon = true → g.Monic) :
    g = Gx n mon (k := mdim n mon - 1) (fun i => g.coeff ((i : ℕ) + 1)) + C (g.coeff 0) := by
  ext j
  rw [coeff_add, coeff_Gx, coeff_C]
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [if_pos rfl, if_neg (by omega), dif_neg (by omega), zero_add, zero_add]
  rw [if_neg (show j ≠ 0 by omega), add_zero]
  cases mon
  · simp only [Bool.false_eq_true, false_and, if_false, zero_add, mdim]
    split_ifs with h
    · show g.coeff j = g.coeff ((j - 1) + 1); congr 1; omega
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
  · simp only [true_and, mdim, if_true]
    have hm := hmon rfl
    by_cases hjn : j = n
    · subst hjn
      rw [if_pos rfl, dif_neg (by omega), add_zero, ← hg]
      exact hm
    · rw [if_neg hjn, zero_add]
      split_ifs with h
      · show g.coeff j = g.coeff ((j - 1) + 1); congr 1; omega
      · rw [coeff_eq_zero_of_natDegree_lt (by omega)]

/-- `N(G) = Γ₁(G) Γ₂(G)`. -/
noncomputable def Nx (n : ℕ) (b : ℤ) (G : ℤ[X]) : ℤ := Gam1 n G * Gam2 n b G

/-- The generic `N` as a polynomial in the coefficients. -/
noncomputable def Ngen (n : ℕ) (mon : Bool) (b : ℤ) (k : ℕ) : MvPolynomial (Fin k) ℤ :=
  Gam1 n (Gx n mon (fun i : Fin k => MvPolynomial.X i)) *
    Gam2 n (MvPolynomial.C b) (Gx n mon (fun i : Fin k => MvPolynomial.X i))

lemma eval_Ngen (n : ℕ) (mon : Bool) (b : ℤ) {k : ℕ} (x : Fin k → ℤ) :
    MvPolynomial.eval x (Ngen n mon b k) = Nx n b (Gx n mon x) := by
  unfold Ngen Nx
  simp only [map_mul, map_Gam1, map_Gam2, map_Gx, MvPolynomial.eval_X, MvPolynomial.eval_C]

lemma Ngen_ne_zero {n : ℕ} (hn : 4 ≤ n) (mon : Bool) {b : ℤ} (hb : b ≠ 0) :
    Ngen n mon b (mdim n mon - 1) ≠ 0 := by
  have hn1 : 1 ≤ n := by omega
  set k := mdim n mon - 1
  have hmon_of : ∀ W : ℤ[X], W.Monic → mon = true → W.Monic := fun W h _ => h
  -- the first witness `Xⁿ - nX`
  set W1 : ℤ[X] := X ^ n - C (n : ℤ) * X
  have hW1m : W1.Monic := by
    apply Monic.sub_of_left (monic_X_pow n)
    apply degree_lt_degree
    rw [natDegree_X_pow]
    exact (natDegree_C_mul_le _ _).trans_lt (by rw [natDegree_X]; omega)
  have hW1d : W1.natDegree = n := by
    rw [natDegree_sub_eq_left_of_natDegree_lt] <;> rw [natDegree_X_pow]
    exact (natDegree_C_mul_le _ _).trans_lt (by rw [natDegree_X]; omega)
  set x1 : Fin k → ℤ := fun i => W1.coeff ((i : ℕ) + 1)
  have hx1 : Gx n mon x1 = W1 := by
    have h := eq_Gx_add_C hn1 hW1d (hmon_of W1 hW1m)
    have h0 : W1.coeff 0 = 0 := by
      simp only [W1, coeff_sub, coeff_X_pow, coeff_C_mul, coeff_X_zero, mul_zero, sub_zero]
      rw [if_neg (by omega)]
    rw [h0, C_0, add_zero] at h
    exact h.symm
  -- the second witness `Xⁿ`
  set x2 : Fin k → ℤ := fun i => ((X : ℤ[X]) ^ n).coeff ((i : ℕ) + 1)
  have hx2 : Gx n mon x2 = X ^ n := by
    have h := eq_Gx_add_C hn1 (natDegree_X_pow n) (hmon_of _ (monic_X_pow n))
    rw [coeff_X_pow, if_neg (show (0 : ℕ) ≠ n by omega), C_0, add_zero] at h
    exact h.symm
  have hι := RingHom.injective_int (Int.castRingHom ℂ)
  have h1 : Gam1 n (Gx n mon x1) ≠ 0 := by
    intro h0
    have := map_Gam1 (Int.castRingHom ℂ) n (Gx n mon x1)
    rw [h0, map_zero, hx1] at this
    apply Gam1_witness (K := ℂ) (n := n) (by omega)
    rw [this]; simp [W1]
  have h2 : Gam2 n b (Gx n mon x2) ≠ 0 := by
    intro h0
    have := map_Gam2 (Int.castRingHom ℂ) n b (Gx n mon x2)
    rw [h0, map_zero, hx2] at this
    apply Gam2_witness (K := ℂ) (n := n) hn1 (b := (b : ℂ)) (by exact_mod_cast hb)
    rw [this]; simp
  unfold Ngen
  refine mul_ne_zero ?_ ?_
  · intro h0
    apply h1
    have := map_Gam1 (MvPolynomial.eval x1) n (Gx n mon (fun i : Fin k => MvPolynomial.X i))
    rw [h0, map_zero, map_Gx] at this
    simpa using this.symm
  · intro h0
    apply h2
    have := map_Gam2 (MvPolynomial.eval x2) n (MvPolynomial.C b)
      (Gx n mon (fun i : Fin k => MvPolynomial.X i))
    rw [h0, map_zero, map_Gx] at this
    simpa using this.symm

/-! ### Counting -/

/-- Schwartz–Zippel on the box `[-R, R]^k`. -/
lemma sz_count {k : ℕ} (hk : 1 ≤ k) (P : MvPolynomial (Fin k) ℤ) (hP : P ≠ 0) (R : ℕ) :
    ((Fintype.piFinset (fun _ : Fin k => Icc (-(R : ℤ)) R)).filter
      (fun x => MvPolynomial.eval x P = 0)).card ≤ P.totalDegree * (2 * R + 1) ^ (k - 1) := by
  have h := MvPolynomial.schwartz_zippel_totalDegree hP (Icc (-(R : ℤ)) R)
  have hS : (Icc (-(R : ℤ)) R).card = 2 * R + 1 := by
    rw [Int.card_Icc, show (R : ℤ) + 1 - -R = ((2 * R + 1 : ℕ) : ℤ) by push_cast; ring,
      Int.toNat_natCast]
  rw [hS] at h
  set Z := ((Fintype.piFinset (fun _ : Fin k => Icc (-(R : ℤ)) R)).filter
      (fun x => MvPolynomial.eval x P = 0)).card
  have hs0 : (0 : NNRat) < ((2 * R + 1 : ℕ) : NNRat) := by positivity
  rw [div_le_div_iff₀ (pow_pos hs0 _) hs0] at h
  have hk' : ((2 * R + 1 : ℕ) : NNRat) ^ k = ((2 * R + 1 : ℕ) : NNRat) ^ (k - 1) * (2 * R + 1 : ℕ) := by
    rw [← pow_succ]; congr 1; omega
  rw [hk', ← mul_assoc] at h
  have h' := le_of_mul_le_mul_right h hs0
  exact_mod_cast h'

/-- The large prime factors of `N`. -/
noncomputable def bigQ (n : ℕ) (H : ℝ) (N : ℤ) : Finset ℕ :=
  N.natAbs.primeFactors.filter (fun p => H ^ (g2δ n / 4) < (p : ℝ))

/-- The weight `∑_{d ≤ R, d ∣ G_n, G_{n-1}, G_{n-2}} d` (`≥ gcd` when the gcd is `≤ R`). -/
noncomputable def jg (n R : ℕ) (G : ℤ[X]) : ℝ :=
  ∑ d ∈ Icc 1 R, if (d : ℤ) ∣ G.coeff n ∧ (d : ℤ) ∣ G.coeff (n - 1) ∧ (d : ℤ) ∣ G.coeff (n - 2)
    then (d : ℝ) else 0

lemma jg_nonneg (n R : ℕ) (G : ℤ[X]) : 0 ≤ jg n R G :=
  Finset.sum_nonneg fun d _ => by split_ifs <;> positivity

/-- **The fiber count**: for fixed nonconstant part `G` with `N(G) ≠ 0`, the admissible `c₀`
number `O(jg)`. -/
lemma fiber_count {n : ℕ} (hn : 4 ≤ n) {b : ℤ} {H K : ℝ} (hH : 1 ≤ H) (hK : 0 ≤ K)
    {mon : Bool} {R : ℕ} (hR : (R : ℝ) ≤ K * H) (G : ℤ[X]) (hN : Nx n b G ≠ 0) {q₀ : ℕ}
    (hq : (bigQ n H (Nx n b G)).card ≤ q₀) (hY : (n : ℝ) ≤ H ^ (g2δ n / 4)) (S : Set ℤ[X])
    (hS : ∀ g ∈ S, g ∈ G2Sub n b H mon ∧ H < ((∏ p ∈ bigPF n H g, p : ℕ) : ℝ))
    (hSc : ∀ g ∈ S, ∀ j, (g.coeff j).natAbs ≤ R) :
    ((((Icc (-(R : ℤ)) R).filter (fun c => G + C c ∈ S)).card : ℕ) : ℝ) ≤
      2 ^ q₀ * ((n : ℝ) + 1) ^ q₀ * (2 * K + 1) * jg n R G := by
  set I := Icc (-(R : ℤ)) R
  set fib := I.filter (fun c => G + C c ∈ S)
  rcases fib.eq_empty_or_nonempty with he | ⟨c₁, hc₁⟩
  · rw [he, Finset.card_empty, Nat.cast_zero]
    have := jg_nonneg n R G
    positivity
  have hg₁ : G + C c₁ ∈ S := (Finset.mem_filter.1 hc₁).2
  have hgn₁ : (G + C c₁).natDegree = n := (hS _ hg₁).1.1.1
  have hcoefG : ∀ c : ℤ, ∀ j, 1 ≤ j → (G + C c).coeff j = G.coeff j := by
    intro c j hj; rw [coeff_add, coeff_C, if_neg (by omega), add_zero]
  have hGdeg : G.natDegree ≤ n := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro j hj
    have hj' : n < j := by exact_mod_cast hj
    rw [← hcoefG c₁ j (by omega)]
    exact coeff_eq_zero_of_natDegree_lt (by omega)
  have hcn : G.coeff n ≠ 0 := by
    rw [← hcoefG c₁ n (by omega)]
    have h0 : G + C c₁ ≠ 0 := by intro h; rw [h, natDegree_zero] at hgn₁; omega
    rw [← hgn₁]; exact leadingCoeff_ne_zero.2 h0
  set Q := bigQ n H (Nx n b G)
  have hQ : ∀ p ∈ Q, p.Prime ∧ n < p := by
    intro p hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_filter.1 hp
    refine ⟨Nat.prime_of_mem_primeFactors hp1, ?_⟩
    exact_mod_cast hY.trans_lt hp2
  set Jp : ℕ → Prop := fun p =>
    (p : ℤ) ∣ G.coeff n ∧ (p : ℤ) ∣ G.coeff (n - 1) ∧ (p : ℤ) ∣ G.coeff (n - 2)
  set J := Q.filter Jp
  set d₀ := ∏ p ∈ J, p
  have hJdvd : ∀ j ∈ ({n, n - 1, n - 2} : Finset ℕ), d₀ ∣ (G.coeff j).natAbs := by
    intro j hj
    apply Finset.prod_primes_dvd _ (fun p hp => (hQ p (Finset.mem_filter.1 hp).1).1.prime)
    intro p hp
    have h := (Finset.mem_filter.1 hp).2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl
    · exact Int.natCast_dvd.1 h.1
    · exact Int.natCast_dvd.1 h.2.1
    · exact Int.natCast_dvd.1 h.2.2
  have hd₀pos : 1 ≤ d₀ := Finset.prod_pos fun p hp => (hQ p (Finset.mem_filter.1 hp).1).1.pos
  have hd₀R : d₀ ≤ R := by
    refine (Nat.le_of_dvd (Int.natAbs_pos.2 hcn) (hJdvd n (by simp))).trans ?_
    rw [← hcoefG c₁ n (by omega)]; exact hSc _ hg₁ n
  have hd₀ : (d₀ : ℝ) ≤ jg n R G := by
    unfold jg
    have hmem : d₀ ∈ Icc 1 R := Finset.mem_Icc.2 ⟨hd₀pos, hd₀R⟩
    refine le_trans ?_ (Finset.single_le_sum (f := fun d : ℕ => if (d : ℤ) ∣ G.coeff n ∧
      (d : ℤ) ∣ G.coeff (n - 1) ∧ (d : ℤ) ∣ G.coeff (n - 2) then (d : ℝ) else 0)
      (fun d _ => by split_ifs <;> positivity) hmem)
    rw [if_pos ⟨Int.natCast_dvd.2 (hJdvd n (by simp)), Int.natCast_dvd.2 (hJdvd (n - 1) (by simp)),
      Int.natCast_dvd.2 (hJdvd (n - 2) (by simp))⟩]
  have hjg1 : (1 : ℝ) ≤ jg n R G := le_trans (by exact_mod_cast hd₀pos) hd₀
  -- the residue sets
  let T : ∀ p : ℕ, Finset (ZMod p) := fun p =>
    if hp : p.Prime then @Tp p ⟨hp⟩ (G.map (Int.castRingHom (ZMod p))) (b : ZMod p) else ∅
  set Lset := Q.powerset.filter (fun L => H < ((∏ p ∈ L, p : ℕ) : ℝ))
  have hsub : fib ⊆ Lset.biUnion (fun L => I.filter (fun c =>
      ∀ p ∈ L.filter (fun p => p ∉ J), (c : ZMod p) ∈ T p)) := by
    intro c hc
    obtain ⟨hcI, hcS⟩ := Finset.mem_filter.1 hc
    obtain ⟨hg2, hgP⟩ := hS _ hcS
    have info : ∀ p ∈ bigPF n H (G + C c), p ∈ Q ∧ (p ∉ J → (c : ZMod p) ∈ T p) := by
      intro p hp
      obtain ⟨hpD, hpY⟩ := Finset.mem_filter.1 hp
      have hpp := Nat.prime_of_mem_primeFactors hpD
      have hpn : n < p := by exact_mod_cast hY.trans_lt hpY
      haveI : Fact p.Prime := ⟨hpp⟩
      obtain ⟨h1, h2⟩ := prime_info hn hg2 p hpn hpD
      have hpQ : p ∈ Q := by
        refine Finset.mem_filter.2 ⟨Nat.mem_primeFactors.2 ⟨hpp, Int.natCast_dvd.1 h1, ?_⟩, hpY⟩
        exact Int.natAbs_ne_zero.2 hN
      refine ⟨hpQ, fun hpJ => ?_⟩
      rcases h2 with hJ | hT
      · exact absurd (Finset.mem_filter.2 ⟨hpQ, hJ⟩) hpJ
      · simp only [T, dif_pos hpp]; exact hT
    refine Finset.mem_biUnion.2 ⟨bigPF n H (G + C c), ?_, ?_⟩
    · exact Finset.mem_filter.2 ⟨Finset.mem_powerset.2 fun p hp => (info p hp).1, hgP⟩
    · refine Finset.mem_filter.2 ⟨hcI, fun p hp => ?_⟩
      obtain ⟨hp1, hp2⟩ := Finset.mem_filter.1 hp
      exact (info p hp1).2 hp2
  have hterm : ∀ L ∈ Lset, (((I.filter (fun c =>
      ∀ p ∈ L.filter (fun p => p ∉ J), (c : ZMod p) ∈ T p)).card : ℕ) : ℝ) ≤
      ((n : ℝ) + 1) ^ q₀ * (2 * K + 1) * jg n R G := by
    intro L hL
    obtain ⟨hLQ, hLH⟩ := Finset.mem_filter.1 hL
    have hLQ' := Finset.mem_powerset.1 hLQ
    set L' := L.filter (fun p => p ∉ J)
    have hL'Q : ∀ p ∈ L', p ∈ Q ∧ p ∉ J := fun p hp =>
      ⟨hLQ' (Finset.mem_filter.1 hp).1, (Finset.mem_filter.1 hp).2⟩
    have hT : ∀ p ∈ L', (T p).card ≤ n + 1 := by
      intro p hp
      obtain ⟨hpQ, hpJ⟩ := hL'Q p hp
      obtain ⟨hpp, hpn⟩ := hQ p hpQ
      haveI : Fact p.Prime := ⟨hpp⟩
      simp only [T, dif_pos hpp]
      have hnJ : ¬ Jp p := fun h => hpJ (Finset.mem_filter.2 ⟨hpQ, h⟩)
      set Gb := G.map (Int.castRingHom (ZMod p))
      have hGb : Gb.natDegree ≤ n := natDegree_map_le.trans hGdeg
      have hcf : ∀ j, (Gb.coeff j = 0 ↔ (p : ℤ) ∣ G.coeff j) := by
        intro j; rw [coeff_map]; exact ZMod.intCast_zmod_eq_zero_iff_dvd _ _
      obtain ⟨-, -, hder⟩ := derivative_ne_zero_of_not_J (by omega) hpn hGb (by
        rw [hcf, hcf, hcf]; exact hnJ)
      refine (card_Tp_le Gb _ hder).trans ?_
      have := natDegree_derivative_le Gb
      omega
    have hres := card_residue_le R L' (fun p hp => (hQ p (hL'Q p hp).1).1) T (n + 1) hT
    refine hres.trans ?_
    push_cast
    have hcard : L'.card ≤ q₀ :=
      (Finset.card_filter_le _ _).trans ((Finset.card_le_card hLQ').trans hq)
    have hpow : ((n : ℝ) + 1) ^ L'.card ≤ ((n : ℝ) + 1) ^ q₀ :=
      pow_le_pow_right₀ (by linarith) hcard
    have hP'pos : (0 : ℝ) < ∏ p ∈ L', (p : ℝ) :=
      Finset.prod_pos fun p hp => by exact_mod_cast (hQ p (hL'Q p hp).1).1.pos
    -- `H < ∏ L ≤ ∏ L' · d₀`
    have hsplit : ((∏ p ∈ L, p : ℕ) : ℝ) ≤ (∏ p ∈ L', (p : ℝ)) * d₀ := by
      rw [← Finset.prod_filter_mul_prod_filter_not L (fun p => p ∉ J)]
      push_cast
      gcongr
      have hsubJ : L.filter (fun p => ¬ p ∉ J) ⊆ J := fun p hp => by
        simpa using (Finset.mem_filter.1 hp).2
      have : ∏ p ∈ L.filter (fun p => ¬ p ∉ J), p ≤ d₀ :=
        Finset.prod_le_prod_of_subset_of_one_le' hsubJ fun p hp _ =>
          (hQ p (Finset.mem_filter.1 hp).1).1.one_lt.le
      have h2 : ((∏ p ∈ L.filter (fun p => ¬ p ∉ J), p : ℕ) : ℝ) ≤ (d₀ : ℝ) := by
        exact_mod_cast this
      push_cast at h2
      exact h2
    have hHP : H ≤ (∏ p ∈ L', (p : ℝ)) * jg n R G := by
      refine hLH.le.trans (hsplit.trans ?_)
      exact mul_le_mul_of_nonneg_left hd₀ hP'pos.le
    have hfrac : 2 * (R : ℝ) / ∏ p ∈ L', (p : ℝ) ≤ 2 * K * jg n R G := by
      rw [div_le_iff₀ hP'pos]
      calc 2 * (R : ℝ) ≤ 2 * (K * H) := by linarith
        _ ≤ 2 * (K * ((∏ p ∈ L', (p : ℝ)) * jg n R G)) := by gcongr
        _ = _ := by ring
    calc ((n : ℝ) + 1) ^ L'.card * (2 * R / ∏ p ∈ L', (p : ℝ) + 1)
        ≤ ((n : ℝ) + 1) ^ q₀ * (2 * K * jg n R G + jg n R G) := by
          gcongr
      _ = _ := by ring
  have hLcard : (Lset.card : ℝ) ≤ 2 ^ q₀ := by
    have h1 : Lset.card ≤ 2 ^ Q.card :=
      (Finset.card_filter_le _ _).trans (Finset.card_powerset Q).le
    have h2 : 2 ^ Q.card ≤ 2 ^ q₀ := Nat.pow_le_pow_right (by norm_num) hq
    exact_mod_cast h1.trans h2
  calc ((fib.card : ℕ) : ℝ) ≤ ((Lset.biUnion (fun L => I.filter (fun c =>
        ∀ p ∈ L.filter (fun p => p ∉ J), (c : ZMod p) ∈ T p))).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
    _ ≤ ∑ L ∈ Lset, (((I.filter (fun c =>
        ∀ p ∈ L.filter (fun p => p ∉ J), (c : ZMod p) ∈ T p)).card : ℕ) : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ L ∈ Lset, ((n : ℝ) + 1) ^ q₀ * (2 * K + 1) * jg n R G := Finset.sum_le_sum hterm
    _ = Lset.card * (((n : ℝ) + 1) ^ q₀ * (2 * K + 1) * jg n R G) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 2 ^ q₀ * (((n : ℝ) + 1) ^ q₀ * (2 * K + 1) * jg n R G) := by
        have := jg_nonneg n R G
        gcongr
    _ = _ := by ring

lemma jg_sum_nonmonic {n k : ℕ} (hk : k = n) (hn : 4 ≤ n) (R : ℕ) (hR : 1 ≤ R) :
    ∑ x ∈ Fintype.piFinset (fun _ : Fin k => Icc (-(R : ℤ)) R), jg n R (Gx n false x) ≤
      2 * (3 * R : ℝ) ^ k := by
  subst hk
  have e : ∀ x : Fin k → ℤ, jg k R (Gx k false x) =
      ∑ d ∈ Icc 1 R, (if (d : ℤ) ∣ x ⟨k - 1, by omega⟩ ∧ (d : ℤ) ∣ x ⟨k - 2, by omega⟩ ∧
        (d : ℤ) ∣ x ⟨k - 3, by omega⟩ then (d : ℝ) else 0) := by
    intro x
    unfold jg
    refine Finset.sum_congr rfl fun d _ => ?_
    have h1 : (Gx k false x).coeff k = x ⟨k - 1, by omega⟩ := by
      rw [coeff_Gx, dif_pos (by omega)]; simp
    have h2 : (Gx k false x).coeff (k - 1) = x ⟨k - 2, by omega⟩ := by
      rw [coeff_Gx, dif_pos (by omega)]; simp; congr 1
    have h3 : (Gx k false x).coeff (k - 2) = x ⟨k - 3, by omega⟩ := by
      rw [coeff_Gx, dif_pos (by omega)]; simp; congr 1
    rw [h1, h2, h3]
  simp_rw [e]
  exact sum_triple_dvd_le R k hR _ _ _ (by simp [Fin.ext_iff]; omega)
    (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega)

lemma jg_sum_monic {n k : ℕ} (hn : 4 ≤ n) (R : ℕ) (hR : 1 ≤ R) (hk : k = n - 1) :
    ∑ x ∈ Fintype.piFinset (fun _ : Fin k => Icc (-(R : ℤ)) R), jg n R (Gx n true x) ≤
      2 * (3 * R : ℝ) ^ k := by
  have hle : ∀ x : Fin k → ℤ, jg n R (Gx n true x) ≤ 1 := by
    intro x
    have h1 : (Gx n true x).coeff n = 1 := by
      rw [coeff_Gx, dif_neg (by omega)]; simp
    unfold jg
    rw [h1]
    calc ∑ d ∈ Icc 1 R, (if (d : ℤ) ∣ 1 ∧ (d : ℤ) ∣ (Gx n true x).coeff (n - 1) ∧
          (d : ℤ) ∣ (Gx n true x).coeff (n - 2) then (d : ℝ) else 0)
        ≤ ∑ d ∈ Icc 1 R, (if d = 1 then (1 : ℝ) else 0) := by
          refine Finset.sum_le_sum fun d _ => ?_
          split_ifs with h h'
          · subst h'; simp
          · exfalso; apply h'
            have := Int.eq_one_of_dvd_one (by positivity) h.1
            exact_mod_cast this
          · positivity
          · rfl
      _ ≤ 1 := by
          rw [Finset.sum_ite_eq']; split_ifs <;> norm_num
  calc ∑ x ∈ Fintype.piFinset (fun _ : Fin k => Icc (-(R : ℤ)) R), jg n R (Gx n true x)
      ≤ ∑ x ∈ Fintype.piFinset (fun _ : Fin k => Icc (-(R : ℤ)) R), (1 : ℝ) :=
        Finset.sum_le_sum fun x _ => hle x
    _ = ((2 * R + 1 : ℕ) : ℝ) ^ k := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one, Fintype.card_piFinset_const, Int.card_Icc,
          show (R : ℤ) + 1 - -R = ((2 * R + 1 : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast]
        push_cast; ring
    _ ≤ (3 * R : ℝ) ^ k := by
        gcongr; push_cast
        have : (1 : ℝ) ≤ R := by exact_mod_cast hR
        linarith
    _ ≤ 2 * (3 * R : ℝ) ^ k := by
        have : 0 ≤ (3 * R : ℝ) ^ k := by positivity
        linarith

/-- **Case III, `A > H`**: the double-discriminant count. -/
theorem caseIIIb_bound (n : ℕ) (hn : 4 ≤ n) {b : ℤ} (hb : b ≠ 0) (mon : Bool) :
    ∃ C H₀ : ℝ, 1 ≤ H₀ ∧ ∀ H : ℝ, H₀ ≤ H →
      (({g | g ∈ G2Sub n b H mon ∧ H < ((∏ p ∈ bigPF n H g, p : ℕ) : ℝ)}.ncard : ℕ) : ℝ) ≤
        C * H ^ (mdim n mon - 1) := by
  obtain ⟨K, hK1, hbox⟩ := baseSet_subset_rbox n hb
  set k := mdim n mon - 1 with hk
  have hk3 : 3 ≤ k := by simp only [hk, mdim]; split_ifs <;> omega
  set Ng := Ngen n mon b k
  have hNg : Ng ≠ 0 := Ngen_ne_zero hn mon hb
  set D := Ng.totalDegree
  set A : ℝ := ∑ s ∈ Ng.support, |(Ng.coeff s : ℝ)|
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hδ0 := g2δ_pos (n := n) (by omega)
  set δ := g2δ n with hδ
  set q₀ : ℕ := ⌊4 * ((D : ℝ) + 1) / δ⌋₊
  set C₁ : ℝ := 2 ^ q₀ * ((n : ℝ) + 1) ^ q₀ * (2 * K + 1)
  have hC₁ : 0 ≤ C₁ := by positivity
  set H₀ : ℝ := max (max 2 (A * K ^ D)) ((n : ℝ) ^ (4 / δ))
  refine ⟨(D + 2 * C₁) * (3 * K) ^ k, H₀, le_trans (by norm_num) (le_max_left _ _ |>.trans'
    (le_max_left _ _)), fun H hH => ?_⟩
  have hH2 : 2 ≤ H := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hH
  have hHA : A * K ^ D ≤ H := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hH
  have hHn : (n : ℝ) ^ (4 / δ) ≤ H := le_trans (le_max_right _ _) hH
  have hH1 : (1 : ℝ) ≤ H := by linarith
  have hY : (n : ℝ) ≤ H ^ (δ / 4) := by
    calc (n : ℝ) = ((n : ℝ) ^ (4 / δ)) ^ (δ / 4) := by
          rw [← Real.rpow_mul (by positivity), show 4 / δ * (δ / 4) = 1 by field_simp,
            Real.rpow_one]
      _ ≤ H ^ (δ / 4) := Real.rpow_le_rpow (by positivity) hHn (by positivity)
  set R : ℕ := ⌊K * H⌋₊
  have hKH : 1 ≤ K * H := by nlinarith
  have hR1 : 1 ≤ R := Nat.le_floor (by simpa using hKH)
  have hRKH : (R : ℝ) ≤ K * H := Nat.floor_le (by linarith)
  have hR1r : (1 : ℝ) ≤ R := by exact_mod_cast hR1
  set S := {g | g ∈ G2Sub n b H mon ∧ H < ((∏ p ∈ bigPF n H g, p : ℕ) : ℝ)}
  have hSc : ∀ g ∈ S, ∀ j, (g.coeff j).natAbs ≤ R := by
    intro g hg j
    have := (hbox H (g2Sub_subset_baseSet hg.1)).2 j
    apply Nat.le_floor
    rw [Nat.cast_natAbs, Int.cast_abs]; exact this
  set I := Icc (-(R : ℤ)) R
  set Box := Fintype.piFinset (fun _ : Fin k => I)
  -- the size of `N` and the number of its large prime factors
  have hQ : ∀ x ∈ Box, Nx n b (Gx n mon x) ≠ 0 → (bigQ n H (Nx n b (Gx n mon x))).card ≤ q₀ := by
    intro x hx hN
    set N := Nx n b (Gx n mon x)
    set Q := bigQ n H N
    have hxR : ∀ i, |(x i : ℝ)| ≤ R := by
      intro i
      have := Finset.mem_Icc.1 (Fintype.mem_piFinset.1 hx i)
      rw [abs_le]; constructor <;> exact_mod_cast (by omega : _)
    have hNsize : |(N : ℝ)| ≤ H ^ (D + 1) := by
      have h := abs_mvEval_le Ng x hR1r hxR
      rw [eval_Ngen] at h
      calc |(N : ℝ)| ≤ A * (R : ℝ) ^ D := h
        _ ≤ A * (K * H) ^ D := by gcongr
        _ = (A * K ^ D) * H ^ D := by ring
        _ ≤ H * H ^ D := by gcongr
        _ = H ^ (D + 1) := by ring
    have hprod : ∏ p ∈ Q, (p : ℝ) ≤ |(N : ℝ)| := by
      have hdvd : ∏ p ∈ Q, p ∣ N.natAbs :=
        Finset.prod_primes_dvd _ (fun p hp => (Nat.prime_of_mem_primeFactors
          (Finset.mem_filter.1 hp).1).prime) (fun p hp => Nat.dvd_of_mem_primeFactors
          (Finset.mem_filter.1 hp).1)
      have := Nat.le_of_dvd (Int.natAbs_pos.2 hN) hdvd
      rw [← Int.cast_abs, ← Nat.cast_natAbs]
      have h' : ((∏ p ∈ Q, p : ℕ) : ℝ) ≤ (N.natAbs : ℝ) := by exact_mod_cast this
      push_cast at h'
      exact h'
    have hlow : (H ^ (δ / 4)) ^ Q.card ≤ ∏ p ∈ Q, (p : ℝ) := by
      rw [← Finset.prod_const]
      exact Finset.prod_le_prod₀ (fun _ _ => by positivity)
        (fun p hp => (Finset.mem_filter.1 hp).2.le)
    have h1 : H ^ (δ / 4 * Q.card) ≤ H ^ ((D : ℝ) + 1) := by
      rw [Real.rpow_mul (by linarith), Real.rpow_natCast]
      have := hlow.trans (hprod.trans hNsize)
      rw [show ((D : ℝ) + 1) = ((D + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
      exact this
    have h2 := (Real.rpow_le_rpow_left_iff (by linarith : (1 : ℝ) < H)).1 h1
    apply Nat.le_floor
    rw [le_div_iff₀ hδ0]
    linarith
  -- the count
  apply ncard_le_of_finset _ _ (by positivity)
  intro F hF
  set Ψ : (Fin k → ℤ) × ℤ → ℤ[X] := fun xc => Gx n mon xc.1 + C xc.2
  set Fp := (Box ×ˢ I).filter (fun xc => Ψ xc ∈ S)
  have hFsub : F ⊆ Fp.image Ψ := by
    intro g hg
    have hgS := hF hg
    refine Finset.mem_image.2 ⟨(fun i => g.coeff ((i : ℕ) + 1), g.coeff 0), ?_, ?_⟩
    · have hbd : ∀ j, g.coeff j ∈ I := by
        intro j
        have := hSc g hgS j
        rw [Finset.mem_Icc]; constructor <;> omega
      refine Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Fintype.mem_piFinset.2 fun i => hbd _,
        hbd 0⟩, ?_⟩
      have e := eq_Gx_add_C (n := n) (by omega) hgS.1.1.1 hgS.1.2
      show Gx n mon _ + C _ ∈ S
      rw [← e]; exact hgS
    · exact (eq_Gx_add_C (n := n) (by omega) hgS.1.1.1 hgS.1.2).symm
  set cnt : (Fin k → ℤ) → ℕ := fun x => (I.filter (fun c => Gx n mon x + C c ∈ S)).card
  have hFp : Fp.card = ∑ x ∈ Box, cnt x := by
    rw [Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [cnt]
    rw [Finset.card_filter]
  have hcntI : ∀ x, cnt x ≤ 2 * R + 1 := by
    intro x
    refine (Finset.card_filter_le _ _).trans ?_
    rw [Int.card_Icc, show (R : ℤ) + 1 - -R = ((2 * R + 1 : ℕ) : ℤ) by push_cast; ring,
      Int.toNat_natCast]
  set Z := Box.filter (fun x => MvPolynomial.eval x Ng = 0)
  have hZ : Z.card ≤ D * (2 * R + 1) ^ (k - 1) := sz_count (by omega) Ng hNg R
  have hsplit := Finset.sum_filter_add_sum_filter_not Box
    (fun x => MvPolynomial.eval x Ng = 0) (fun x => (cnt x : ℝ))
  have hpart1 : ∑ x ∈ Z, (cnt x : ℝ) ≤ D * (3 * R : ℝ) ^ k := by
    calc ∑ x ∈ Z, (cnt x : ℝ) ≤ ∑ x ∈ Z, ((2 * R + 1 : ℕ) : ℝ) :=
          Finset.sum_le_sum fun x _ => by exact_mod_cast hcntI x
      _ = Z.card * ((2 * R + 1 : ℕ) : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (D * (2 * R + 1) ^ (k - 1) : ℕ) * ((2 * R + 1 : ℕ) : ℝ) := by gcongr
      _ = D * ((2 * R + 1 : ℕ) : ℝ) ^ k := by
          push_cast
          rw [mul_assoc, ← pow_succ, show k - 1 + 1 = k by omega]
      _ ≤ D * (3 * R : ℝ) ^ k := by
          gcongr; push_cast; linarith
  have hpart2 : ∑ x ∈ Box.filter (fun x => ¬ MvPolynomial.eval x Ng = 0), (cnt x : ℝ) ≤
      C₁ * (2 * (3 * R : ℝ) ^ k) := by
    calc ∑ x ∈ Box.filter (fun x => ¬ MvPolynomial.eval x Ng = 0), (cnt x : ℝ)
        ≤ ∑ x ∈ Box.filter (fun x => ¬ MvPolynomial.eval x Ng = 0), C₁ * jg n R (Gx n mon x) := by
          refine Finset.sum_le_sum fun x hx => ?_
          obtain ⟨hxB, hx0⟩ := Finset.mem_filter.1 hx
          rw [eval_Ngen] at hx0
          have hfc := fiber_count (mon := mon) hn (by linarith) (by linarith) hRKH (Gx n mon x) hx0
            (hQ x hxB hx0) hY S (fun g hg => hg) hSc
          convert hfc using 3
          ext c; simp [I]
      _ ≤ ∑ x ∈ Box, C₁ * jg n R (Gx n mon x) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun x _ _ => mul_nonneg hC₁ (jg_nonneg _ _ _)
      _ = C₁ * ∑ x ∈ Box, jg n R (Gx n mon x) := by rw [Finset.mul_sum]
      _ ≤ C₁ * (2 * (3 * R : ℝ) ^ k) := by
          gcongr
          cases mon
          · exact jg_sum_nonmonic (by simp [hk, mdim]) hn R hR1
          · exact jg_sum_monic hn R hR1 (by simp [hk, mdim])
  calc (F.card : ℝ) ≤ (Fp.image Ψ).card := by exact_mod_cast Finset.card_le_card hFsub
    _ ≤ Fp.card := by exact_mod_cast Finset.card_image_le
    _ = ∑ x ∈ Box, (cnt x : ℝ) := by rw [hFp]; push_cast; rfl
    _ = ∑ x ∈ Z, (cnt x : ℝ) +
        ∑ x ∈ Box.filter (fun x => ¬ MvPolynomial.eval x Ng = 0), (cnt x : ℝ) := hsplit.symm
    _ ≤ D * (3 * R : ℝ) ^ k + C₁ * (2 * (3 * R : ℝ) ^ k) := add_le_add hpart1 hpart2
    _ = (D + 2 * C₁) * (3 * R : ℝ) ^ k := by ring
    _ ≤ (D + 2 * C₁) * (3 * (K * H)) ^ k := by gcongr
    _ = (D + 2 * C₁) * (3 * K) ^ k * H ^ k := by ring

end BTwisted
