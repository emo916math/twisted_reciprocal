import BTwisted.G2CaseIII
import BTwisted.G1Fiber
import BTwisted.G1Quad

/-!
# The double discriminant (Case III, `A > H`)

For `g = G + c₀` (`G` the nonconstant part), put
* `V(c₀) = Res_{n,n-1}(G + c₀, G') = ± c_n Disc(g)` (`Vp`),
* `W(c₀) = ν_b(g)` (`Wp`),
* `Γ₁ = Res(V, V')`, `Γ₂ = Res(W, V)`: polynomials in the nonconstant coefficients.

A large prime `p ∣ D₀(g)` divides `Γ₁` (index `≥ 2` mod `p`, via `p² ∣ Disc` "for mod `p`
reasons" and Bhargava's Proposition 34) or `Γ₂` (`ḡ(±2√b) = 0` and a double root).
-/

open Polynomial Finset Classical

namespace BTwisted

section Defs

variable {R S : Type*} [CommRing R] [CommRing S]

/-- `V(c₀) = Res_{n,n-1}(G + c₀, G')`, a polynomial in `c₀`. -/
noncomputable def Vp (n : ℕ) (G : R[X]) : R[X] :=
  resultant (G.map C + C X) (G.derivative.map C) n (n - 1)

/-- `W(c₀) = (X(G) + c₀)² - 4b Y(G)²`, i.e. `ν_b(G + c₀)`. -/
noncomputable def Wp (n : ℕ) (b : R) (G : R[X]) : R[X] :=
  (X + C (evenC n b G)) ^ 2 - C (4 * b * oddC n b G ^ 2)

/-- `Γ₁ = Res_{n-1,n-2}(V, V')`. -/
noncomputable def Gam1 (n : ℕ) (G : R[X]) : R :=
  resultant (Vp n G) (Vp n G).derivative (n - 1) (n - 2)

/-- `Γ₂ = Res_{2,n-1}(W, V)`. -/
noncomputable def Gam2 (n : ℕ) (b : R) (G : R[X]) : R :=
  resultant (Wp n b G) (Vp n G) 2 (n - 1)

lemma map_Vp (φ : R →+* S) (n : ℕ) (G : R[X]) :
    (Vp n G).map φ = Vp n (G.map φ) := by
  unfold Vp
  rw [← coe_mapRingHom, ← resultant_map_map]
  congr 1
  · simp [Polynomial.map_map]
    ext i j
    simp [coeff_map]
  · show (G.derivative.map C).map (mapRingHom φ) = (G.map φ).derivative.map C
    rw [derivative_map, Polynomial.map_map, Polynomial.map_map]
    congr 1
    ext a i
    simp [coeff_C]

lemma map_Wp (φ : R →+* S) (n : ℕ) (b : R) (G : R[X]) :
    (Wp n b G).map φ = Wp n (φ b) (G.map φ) := by
  unfold Wp
  rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_add, map_X, map_C, map_C, map_mul,
    map_pow, map_evenC, map_oddC]
  congr 1
  rw [map_mul]
  congr 2
  have : φ 4 = 4 := map_ofNat φ 4
  simp [this]

lemma map_Gam1 (φ : R →+* S) (n : ℕ) (G : R[X]) : φ (Gam1 n G) = Gam1 n (G.map φ) := by
  unfold Gam1
  rw [← resultant_map_map, ← derivative_map, map_Vp]

lemma map_Gam2 (φ : R →+* S) (n : ℕ) (b : R) (G : R[X]) :
    φ (Gam2 n b G) = Gam2 n (φ b) (G.map φ) := by
  unfold Gam2
  rw [← resultant_map_map, map_Vp, map_Wp]

lemma eval_Vp (n : ℕ) (G : R[X]) (x : R) :
    (Vp n G).eval x = resultant (G + C x) G.derivative n (n - 1) := by
  unfold Vp
  rw [← coe_evalRingHom, ← resultant_map_map]
  have hid : (evalRingHom x).comp (C : R →+* R[X]) = RingHom.id R := by ext; simp
  congr 1
  · simp [Polynomial.map_map, hid]
  · simp [Polynomial.map_map, hid]

lemma eval_Wp (n : ℕ) (b : R) (G : R[X]) (x : R) :
    (Wp n b G).eval x = evenC n b (G + C x) ^ 2 - 4 * b * oddC n b (G + C x) ^ 2 := by
  simp [Wp, evenC_add, oddC_add]
  ring

lemma nuC_eq_eval_mul {n : ℕ} {b : R} {g : R[X]} (hg : g.natDegree ≤ n) {s : R}
    (hs : s ^ 2 = b) :
    evenC n b g ^ 2 - 4 * b * oddC n b g ^ 2 = g.eval (2 * s) * g.eval (2 * (-s)) := by
  rw [eval_two_mul_of_sq hg hs, eval_two_mul_of_sq hg ((neg_sq s).trans hs), ← hs]
  ring

lemma natDegree_Wp_le (n : ℕ) (b : R) (G : R[X]) : (Wp n b G).natDegree ≤ 2 := by
  unfold Wp
  refine (natDegree_sub_le _ _).trans (max_le ?_ (by rw [natDegree_C]; omega))
  refine (natDegree_pow_le).trans ?_
  have : (X + C (evenC n b G)).natDegree ≤ 1 :=
    (natDegree_add_le _ _).trans (max_le natDegree_X_le (by simp))
  omega

end Defs

/-! ### Over an algebraically closed field -/

section Closed

variable {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]

/-- `V = lc(G')ⁿ ∏_{G'(β) = 0} (X + G(β))`. -/
lemma Vp_eq_prod {n : ℕ} {G : K[X]} (hG : G.natDegree = n) :
    Vp n G = C (G.derivative.leadingCoeff ^ n) *
      (G.derivative.roots.map (fun β => X + C (G.eval β))).prod := by
  unfold Vp
  set f : K[X][X] := G.map C + C X
  set g : K[X][X] := G.derivative.map C
  have hdg : g.natDegree = n - 1 := by
    rw [natDegree_map_eq_of_injective (C_injective), natDegree_derivative, hG]
  have hdf : f.natDegree ≤ n := by
    refine (natDegree_add_le _ _).trans (max_le ?_ (by simp))
    rw [natDegree_map_eq_of_injective (C_injective), hG]
  have hsp : g.Splits := (IsAlgClosed.splits G.derivative).map C
  rw [resultant_comm, ← hdg, resultant_eq_prod_eval g f n hdf hsp,
    show g.roots = G.derivative.roots.map C from (IsAlgClosed.splits G.derivative).roots_map C]
  rw [show (-1 : K[X]) ^ (n * g.natDegree) = 1 by
    rw [hdg]; exact (Nat.even_mul_pred_self n).neg_one_pow, one_mul]
  have hlc : g.leadingCoeff = C G.derivative.leadingCoeff :=
    leadingCoeff_map_of_injective (C_injective) _
  rw [hlc, ← C_pow, Multiset.map_map]
  congr 2
  refine Multiset.map_congr rfl fun β _ => ?_
  simp [f, eval_map, eval₂_at_apply, add_comm]

lemma natDegree_Vp_closed {n : ℕ} {G : K[X]} (hG : G.natDegree = n) :
    (Vp n G).natDegree ≤ n - 1 := by
  rw [Vp_eq_prod hG]
  refine (natDegree_C_mul_le _ _).trans ((natDegree_multiset_prod_le _).trans ?_)
  rw [Multiset.map_map]
  have : ∀ β ∈ G.derivative.roots, (natDegree ∘ fun β => X + C (G.eval β)) β = 1 :=
    fun β _ => by simp
  rw [Multiset.map_congr rfl this, Multiset.map_const', Multiset.sum_replicate, smul_eq_mul,
    mul_one]
  refine (card_roots' _).trans ?_
  rw [natDegree_derivative, hG]

/-- `Γ₁ ≠ 0` as soon as `G'` has distinct roots on which `G` is injective. -/
lemma Gam1_ne_zero_of {n : ℕ} (hn : 3 ≤ n) {G : K[X]} (hG : G.natDegree = n)
    (hnd : G.derivative.roots.Nodup)
    (hinj : ∀ β ∈ G.derivative.roots, ∀ γ ∈ G.derivative.roots, G.eval β = G.eval γ → β = γ) :
    Gam1 n G ≠ 0 := by
  classical
  set R := G.derivative.roots
  have hG' : G.derivative ≠ 0 := by
    intro h; have := natDegree_derivative G; rw [h, natDegree_zero, hG] at this; omega
  have hcard : R.card = n - 1 := by
    rw [← (IsAlgClosed.splits G.derivative).natDegree_eq_card_roots, natDegree_derivative, hG]
  set s := R.toFinset
  have hRs : R = s.val := (Multiset.toFinset_val R).symm ▸ (Multiset.dedup_eq_self.2 hnd).symm
  set P : K[X] := ∏ β ∈ s, (X - C (-G.eval β))
  have hV : Vp n G = C (G.derivative.leadingCoeff ^ n) * P := by
    rw [Vp_eq_prod hG]
    change C _ * (Multiset.map _ R).prod = _
    rw [hRs]
    congr 1
    change _ = (s.val.map _).prod
    congr 1
    refine Multiset.map_congr rfl fun β _ => ?_
    simp [sub_eq_add_neg]
  have hκ : G.derivative.leadingCoeff ^ n ≠ 0 := pow_ne_zero _ (leadingCoeff_ne_zero.2 hG')
  have hPsep : P.Separable := by
    rw [separable_prod_X_sub_C_iff']
    intro x hx y hy hxy
    exact hinj x (Multiset.mem_toFinset.1 hx) y (Multiset.mem_toFinset.1 hy) (neg_inj.1 hxy)
  have hVsep : (Vp n G).Separable := by
    rw [hV, mul_comm]; exact hPsep.mul_unit (isUnit_C.2 (Ne.isUnit hκ))
  have hPdeg : P.natDegree = n - 1 := by
    rw [natDegree_prod_of_monic _ _ (fun β _ => monic_X_sub_C _)]
    simp only [natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]
    rw [← hcard, hRs]; rfl
  have hVdeg : (Vp n G).natDegree = n - 1 := by
    rw [hV, natDegree_C_mul hκ, hPdeg]
  have hV'deg : (Vp n G).derivative.natDegree = n - 2 := by
    rw [natDegree_derivative, hVdeg]; omega
  unfold Gam1
  have := resultant_ne_zero _ _ hVsep
  rwa [hVdeg, hV'deg] at this

/-- The witness `G = Xⁿ - nX` for `Γ₁ ≠ 0`. -/
lemma Gam1_witness {n : ℕ} (hn : 3 ≤ n) : Gam1 n ((X : K[X]) ^ n - C (n : K) * X) ≠ 0 := by
  have hn0 : (n : K) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hG : ((X : K[X]) ^ n - C (n : K) * X).natDegree = n := by
    rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_C_mul_X _ hn0, natDegree_X_pow]; omega),
      natDegree_X_pow]
  have hder : ((X : K[X]) ^ n - C (n : K) * X).derivative = C (n : K) * (X ^ (n - 1) - C 1) := by
    simp [derivative_X_pow, mul_sub]
  have hsep : ((X : K[X]) ^ (n - 1) - C 1).Separable :=
    separable_X_pow_sub_C 1 (by exact_mod_cast (show n - 1 ≠ 0 by omega)) one_ne_zero
  have hroots : ∀ β ∈ ((X : K[X]) ^ n - C (n : K) * X).derivative.roots, β ^ (n - 1) = 1 := by
    intro β hβ
    rw [hder, mem_roots (mul_ne_zero (C_ne_zero.2 hn0) hsep.ne_zero)] at hβ
    simpa [hn0, sub_eq_zero] using hβ
  apply Gam1_ne_zero_of hn hG
  · rw [hder, roots_C_mul _ hn0]; exact nodup_roots hsep
  · intro β hβ γ hγ h
    have e : ∀ δ, δ ^ (n - 1) = 1 →
        eval δ ((X : K[X]) ^ n - C (n : K) * X) = (1 - (n : K)) * δ := by
      intro δ hδ
      have : δ ^ n = δ := by
        rw [show n = (n - 1) + 1 by omega, pow_succ, hδ, one_mul]
      simp [this]; ring
    rw [e β (hroots β hβ), e γ (hroots γ hγ)] at h
    have h1 : (1 - (n : K)) ≠ 0 := by
      rw [sub_ne_zero]; exact_mod_cast (show 1 ≠ n by omega)
    exact mul_left_cancel₀ h1 h

lemma Vp_X_pow {n : ℕ} (hn : 1 ≤ n) :
    Vp n ((X : K[X]) ^ n) = C ((n : K) ^ n) * X ^ (n - 1) := by
  have hn0 : (n : K) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  rw [Vp_eq_prod (natDegree_X_pow n)]
  have hder : ((X : K[X]) ^ n).derivative = C (n : K) * X ^ (n - 1) := by
    rw [derivative_X_pow]
  rw [hder, roots_C_mul _ hn0, roots_X_pow, Multiset.nsmul_singleton, Multiset.map_replicate,
    Multiset.prod_replicate, leadingCoeff_C_mul_X_pow]
  simp [zero_pow (show n ≠ 0 by omega)]

/-- The witness `G = Xⁿ` for `Γ₂ ≠ 0`. -/
lemma Gam2_witness {n : ℕ} (hn : 1 ≤ n) {b : K} (hb : b ≠ 0) : Gam2 n b ((X : K[X]) ^ n) ≠ 0 := by
  have hn0 : (n : K) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq b two_pos
  have hs0 : s ≠ 0 := by rintro rfl; apply hb; rw [← hs]; ring
  unfold Gam2
  rw [Vp_X_pow hn, resultant_C_mul_right, resultant_X_pow_right _ _ _ (natDegree_Wp_le _ _ _),
    coeff_zero_eq_eval_zero, eval_Wp, map_zero, add_zero,
    nuC_eq_eval_mul (natDegree_X_pow n).le hs]
  simp [hn0, hs0]

end Closed

/-! ### Divisibility of `Γ₁`, `Γ₂` by large primes -/

section Field

variable {F : Type*} [Field F]

lemma eval_derivative_of_sq_dvd {f : F[X]} {β : F} (h : (X - C β) ^ 2 ∣ f) :
    f.eval β = 0 ∧ f.derivative.eval β = 0 := by
  obtain ⟨q, rfl⟩ := h
  constructor
  · simp
  · simp [derivative_mul, derivative_pow]

/-- `Res_{n,n-1}(f, f') = 0` if `f` has a double root, or a double root at infinity. -/
lemma resultant_deriv_eq_zero {n : ℕ} (hn : 2 ≤ n) {f : F[X]} (hf : f.natDegree ≤ n)
    (h : (∃ β, (X - C β) ^ 2 ∣ f) ∨ (f.coeff n = 0 ∧ f.coeff (n - 1) = 0)) :
    resultant f f.derivative n (n - 1) = 0 := by
  rcases h with ⟨β, hβ⟩ | ⟨h1, h2⟩
  · obtain ⟨u, w, -, -, e⟩ := exists_mul_add_mul_eq_C_resultant (m := n) (n := n - 1) f f.derivative hf
      (by have := natDegree_derivative_le f; omega) (Or.inl (by omega))
    have := congrArg (eval β) e
    obtain ⟨h0, h1⟩ := eval_derivative_of_sq_dvd hβ
    simpa [h0, h1] using this.symm
  · have hd : f.natDegree ≤ n - 2 := by
      rw [natDegree_le_iff_coeff_eq_zero]
      intro i hi'
      rcases (show i = n - 1 ∨ i = n ∨ n < i by omega) with rfl | rfl | hi''
      · exact h2
      · exact h1
      · exact coeff_eq_zero_of_natDegree_lt (by omega)
    exact resultant_eq_zero_of_lt_lt _ _ _ _ (by omega)
      (by have := natDegree_derivative_le f; omega)

end Field

lemma natDegree_Vp_int {n : ℕ} {G : ℤ[X]} (hG : G.natDegree = n) :
    (Vp n G).natDegree ≤ n - 1 := by
  have h := natDegree_Vp_closed (K := ℂ) (G := G.map (Int.castRingHom ℂ))
    (by rw [natDegree_map_eq_of_injective (RingHom.injective_int _), hG])
  rwa [← map_Vp, natDegree_map_eq_of_injective (RingHom.injective_int _)] at h

/-- **Bhargava's Proposition 34** (the Taylor step): if `p² ∣ h(x + pt)` for all `t`, then
`p ∣ h'(x)`. -/
lemma dvd_derivative_of_sq_dvd {h : ℤ[X]} {x p : ℤ} (hp : p ≠ 0)
    (H : ∀ t : ℤ, p ^ 2 ∣ h.eval (x + p * t)) : p ∣ h.derivative.eval x := by
  obtain ⟨k, hk⟩ := binomExpansion h x p
  have h0 := H 0
  have h1 := H 1
  rw [mul_zero, add_zero] at h0
  rw [mul_one, hk] at h1
  have : p ^ 2 ∣ h.derivative.eval x * p := by
    have := (dvd_sub h1 h0)
    have e : h.eval x + h.derivative.eval x * p + k * p ^ 2 - h.eval x =
      h.derivative.eval x * p + k * p ^ 2 := by ring
    rw [e] at this
    exact (dvd_add_left (dvd_mul_left _ _)).1 this
  rw [pow_two] at this
  exact Int.dvd_of_mul_dvd_mul_right hp this

lemma natDegree_add_C_eq {G : ℤ[X]} {c : ℤ} {n : ℕ} (hn : 1 ≤ n) (h : (G + C c).natDegree = n)
    (c' : ℤ) : (G + C c').natDegree = n := by
  have e : G + C c' = (G + C c) + C (c' - c) := by rw [add_assoc, ← C_add]; ring_nf
  rw [e, natDegree_add_C, h]

/-- **Type (i) primes divide `Γ₁`.** -/
lemma dvd_Gam1 {n : ℕ} (hn : 3 ≤ n) {G : ℤ[X]} {c0 : ℤ} (hg : (G + C c0).natDegree = n)
    (p : ℕ) [hp : Fact p.Prime] (hpn : n < p)
    (hidx : IndexGE n 2 ((G + C c0).map (Int.castRingHom (ZMod p)))) :
    (p : ℤ) ∣ Gam1 n G := by
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hG : G.natDegree = n := by
    have := natDegree_add_C_eq (by omega) hg 0; simpa using this
  set V := Vp n G
  have hV : ∀ t : ℤ, (p : ℤ) ^ 2 ∣ V.eval (c0 + p * t) := by
    intro t
    have hh : (G + C (c0 + p * t)).natDegree = n := natDegree_add_C_eq (by omega) hg _
    have hmap : (G + C (c0 + p * t)).map (Int.castRingHom (ZMod p)) =
        (G + C c0).map (Int.castRingHom (ZMod p)) := by simp
    have hdisc := bhargava_disc_sq hh p hpn (hmap ▸ hidx)
    rw [eval_Vp]
    have hder : G.derivative = (G + C (c0 + p * t)).derivative := by simp
    have hpos : 0 < (G + C (c0 + p * t)).degree := by
      rw [degree_eq_natDegree (by intro h0; rw [h0, natDegree_zero] at hh; omega), hh]
      exact_mod_cast (by omega : 0 < n)
    rw [hder, ← hh, resultant_deriv hpos]
    exact Dvd.dvd.mul_left hdisc _
  have h1 := dvd_derivative_of_sq_dvd hp0 hV
  have h0 : (p : ℤ) ∣ V.eval c0 := by
    have := hV 0; rw [mul_zero, add_zero] at this; exact (dvd_pow_self _ two_ne_zero).trans this
  obtain ⟨u, w, -, -, e⟩ := exists_mul_add_mul_eq_C_resultant (m := n - 1) (n := n - 2) V V.derivative
    (natDegree_Vp_int hG) (by
      have h1 := natDegree_derivative_le V; have h2 : V.natDegree ≤ n - 1 := natDegree_Vp_int hG
      omega)
    (Or.inl (by omega))
  have := congrArg (eval c0) e
  simp only [eval_add, eval_mul, eval_C] at this
  unfold Gam1
  rw [← this]
  exact dvd_add (h0.mul_right _) (h1.mul_right _)

/-- **Type (ii) primes divide `Γ₂`.** -/
lemma dvd_Gam2 {n : ℕ} (hn : 2 ≤ n) {b : ℤ} {G : ℤ[X]} {c0 : ℤ} (hg : (G + C c0).natDegree = n)
    (p : ℕ) [hp : Fact p.Prime] {s : ZMod p} (hs : s ^ 2 = (b : ZMod p))
    (hroot : ((G + C c0).map (Int.castRingHom (ZMod p))).eval (2 * s) = 0)
    (hdbl : (∃ β, (X - C β) ^ 2 ∣ (G + C c0).map (Int.castRingHom (ZMod p))) ∨
      (((G + C c0).map (Int.castRingHom (ZMod p))).coeff n = 0 ∧
        ((G + C c0).map (Int.castRingHom (ZMod p))).coeff (n - 1) = 0)) :
    (p : ℤ) ∣ Gam2 n b G := by
  have hG : G.natDegree = n := by
    have := natDegree_add_C_eq (by omega) hg 0; simpa using this
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hm : ((Gam2 n b G : ℤ) : ZMod p) = Gam2 n (b : ZMod p) (G.map (Int.castRingHom _)) :=
    map_Gam2 (Int.castRingHom (ZMod p)) n b G
  rw [hm]
  set φ := Int.castRingHom (ZMod p)
  set Gb := G.map φ
  have hgb : (G + C c0).map φ = Gb + C (c0 : ZMod p) := by simp [Gb, φ]
  rw [hgb] at hroot hdbl
  have hgdeg : (Gb + C (c0 : ZMod p)).natDegree ≤ n := by
    rw [← hgb, ← hg]; exact natDegree_map_le
  have hVdeg : (Vp n Gb).natDegree ≤ n - 1 := by
    rw [← map_Vp]; exact natDegree_map_le.trans (natDegree_Vp_int hG)
  obtain ⟨u, w, -, -, e⟩ := exists_mul_add_mul_eq_C_resultant (m := 2) (n := n - 1) (Wp n (b : ZMod p) Gb) (Vp n Gb)
    (natDegree_Wp_le _ _ _) hVdeg (Or.inl two_ne_zero)
  have := congrArg (eval (c0 : ZMod p)) e
  simp only [eval_add, eval_mul, eval_C] at this
  unfold Gam2
  rw [← this, eval_Wp, eval_Vp, nuC_eq_eval_mul hgdeg hs, hroot,
    show Gb.derivative = (Gb + C (c0 : ZMod p)).derivative by simp,
    resultant_deriv_eq_zero hn hgdeg hdbl]
  ring

/-! ### The residues of `c₀` modulo a large prime -/

section Residues

variable {p : ℕ} [hp : Fact p.Prime]

lemma dvd_derivative_of_sq_dvd' {F : Type*} [CommRing F] {P f : F[X]} (h : P ^ 2 ∣ f) :
    P ∣ f.derivative := by
  obtain ⟨q, rfl⟩ := h
  rw [derivative_mul, derivative_pow]
  exact dvd_add (Dvd.intro (C (2 : F) * P.derivative * q) (by simp; ring))
    (Dvd.intro (P * q.derivative) (by ring))

open UniqueFactorizationMonoid in
/-- Index `≥ 2` with `deg ≥ n - 2`: a repeated irreducible factor. -/
lemma exists_sq_dvd_of_index {n : ℕ} {f : (ZMod p)[X]} (h : IndexGE n 2 f) (hf : f ≠ 0)
    (hd : n - 2 ≤ f.natDegree) : ∃ P : (ZMod p)[X], Irreducible P ∧ P ^ 2 ∣ f := by
  have h2 := h.resolve_left hf
  have h1 : indAff f ≠ 0 := by omega
  unfold indAff at h1
  obtain ⟨P, hP, hP0⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
  have hPm : P ∈ normalizedFactors f := Multiset.mem_toFinset.1 hP
  have hc : 2 ≤ (normalizedFactors f).count P := by
    have : (normalizedFactors f).count P - 1 ≠ 0 := fun e => hP0 (by rw [e, zero_mul])
    omega
  refine ⟨P, irreducible_of_normalized_factor P hPm, ?_⟩
  have hle := Multiset.le_count_iff_replicate_le.1 hc
  have := (Multiset.prod_dvd_prod_of_le hle).trans (prod_normalizedFactors hf).dvd
  rwa [Multiset.prod_replicate] at this

/-- The admissible residues of `c₀` modulo `p`. -/
noncomputable def Tp (Gb : (ZMod p)[X]) (bb : ZMod p) : Finset (ZMod p) :=
  univ.filter fun c => (∃ s, s ^ 2 = bb ∧ (Gb + C c).eval (2 * s) = 0) ∨
    ∃ P : (ZMod p)[X], Irreducible P ∧ P ∣ Gb + C c ∧ P ∣ Gb.derivative

lemma card_Tp_le (Gb : (ZMod p)[X]) (bb : ZMod p) (hG : Gb.derivative ≠ 0) :
    (Tp Gb bb).card ≤ 2 + Gb.derivative.natDegree := by
  set A := univ.filter fun c : ZMod p => ∃ s, s ^ 2 = bb ∧ (Gb + C c).eval (2 * s) = 0
  set B := univ.filter fun c : ZMod p =>
    ∃ P : (ZMod p)[X], Irreducible P ∧ P ∣ Gb + C c ∧ P ∣ Gb.derivative
  have hTp : Tp Gb bb = A ∪ B := by ext c; simp [Tp, A, B]
  have hA : A.card ≤ 2 := by
    have hne : (X ^ 2 - C bb : (ZMod p)[X]) ≠ 0 := X_pow_sub_C_ne_zero two_pos bb
    have hsub : A ⊆ (X ^ 2 - C bb).roots.toFinset.image (fun s => -Gb.eval (2 * s)) := by
      intro c hc
      obtain ⟨s, hs, h0⟩ := (Finset.mem_filter.1 hc).2
      refine Finset.mem_image.2 ⟨s, Multiset.mem_toFinset.2 ((mem_roots hne).2 ?_), ?_⟩
      · simp [hs]
      · simp at h0; linear_combination -h0
    refine (card_le_card hsub).trans (card_image_le.trans ?_)
    refine (Multiset.toFinset_card_le _).trans ((card_roots' _).trans ?_)
    rw [natDegree_X_pow_sub_C]
  have hB : B.card ≤ Gb.derivative.natDegree := by
    let Pc : ZMod p → (ZMod p)[X] := fun c =>
      if h : ∃ P : (ZMod p)[X], Irreducible P ∧ P ∣ Gb + C c ∧ P ∣ Gb.derivative then h.choose
      else 1
    have hPc : ∀ c ∈ B, Irreducible (Pc c) ∧ Pc c ∣ Gb + C c ∧ Pc c ∣ Gb.derivative := by
      intro c hc
      have h := (Finset.mem_filter.1 hc).2
      simp only [Pc, dif_pos h]
      exact h.choose_spec
    have hcop : (B : Set (ZMod p)).Pairwise (Function.onFun IsCoprime Pc) := by
      intro c hc d hd hcd
      obtain ⟨hi, hc1, -⟩ := hPc c hc
      obtain ⟨-, hd1, -⟩ := hPc d hd
      show IsCoprime (Pc c) (Pc d)
      rw [hi.coprime_iff_not_dvd]
      intro hdiv
      have h1 : Pc c ∣ Gb + C d := hdiv.trans hd1
      have h2 : Pc c ∣ C (c - d) := by
        have := dvd_sub hc1 h1
        rwa [show Gb + C c - (Gb + C d) = C (c - d) by rw [C_sub]; ring] at this
      have hu : IsUnit (C (c - d)) := isUnit_C.2 (sub_ne_zero.2 hcd).isUnit
      exact hi.not_isUnit (isUnit_of_dvd_unit h2 hu)
    have hdvd := Finset.prod_dvd_of_coprime hcop (fun c hc => (hPc c hc).2.2)
    have hdeg := natDegree_le_of_dvd hdvd hG
    rw [natDegree_prod _ _ (fun c hc => (hPc c hc).1.ne_zero)] at hdeg
    calc B.card = ∑ c ∈ B, 1 := by simp
      _ ≤ ∑ c ∈ B, (Pc c).natDegree :=
          Finset.sum_le_sum fun c hc => (hPc c hc).1.natDegree_pos
      _ ≤ _ := hdeg
  rw [hTp]
  exact (card_union_le _ _).trans (by omega)

/-- If `p ∤ (g_n, g_{n-1}, g_{n-2})` and `p > n`, then `ḡ' ≠ 0` and `deg ḡ ≥ n - 2`. -/
lemma derivative_ne_zero_of_not_J {n : ℕ} (hn : 3 ≤ n) (hpn : n < p) {f : (ZMod p)[X]}
    (hf : f.natDegree ≤ n) (hJ : ¬ (f.coeff n = 0 ∧ f.coeff (n - 1) = 0 ∧ f.coeff (n - 2) = 0)) :
    f ≠ 0 ∧ n - 2 ≤ f.natDegree ∧ f.derivative ≠ 0 := by
  have hd : n - 2 ≤ f.natDegree := by
    by_contra h
    push_neg at h
    exact hJ ⟨coeff_eq_zero_of_natDegree_lt (by omega), coeff_eq_zero_of_natDegree_lt (by omega),
      coeff_eq_zero_of_natDegree_lt (by omega)⟩
  have hf0 : f ≠ 0 := by
    rintro rfl; exact hJ ⟨by simp, by simp, by simp⟩
  refine ⟨hf0, hd, ?_⟩
  intro h0
  have := congrArg (fun q => q.coeff (f.natDegree - 1)) h0
  simp only [coeff_derivative, coeff_zero] at this
  rw [show f.natDegree - 1 + 1 = f.natDegree by omega, coeff_natDegree] at this
  have h1 : ((f.natDegree - 1 : ℕ) : ZMod p) + 1 = (f.natDegree : ZMod p) := by
    rw [Nat.cast_sub (by omega : 1 ≤ f.natDegree), Nat.cast_one, sub_add_cancel]
  rw [h1] at this
  rcases mul_eq_zero.1 this with h | h
  · exact hf0 (leadingCoeff_eq_zero.1 h)
  · rw [ZMod.natCast_eq_zero_iff] at h
    exact absurd (Nat.le_of_dvd (by omega) h) (by omega)

/-- **Type (i)**: index `≥ 2` puts `c₀ mod p` in `Tp` (outside the degenerate primes). -/
lemma mem_Tp_of_index {n : ℕ} (hn : 3 ≤ n) (hpn : n < p) {Gb : (ZMod p)[X]} {c : ZMod p}
    (bb : ZMod p) (hf : (Gb + C c).natDegree ≤ n) (h : IndexGE n 2 (Gb + C c))
    (hJ : ¬ ((Gb + C c).coeff n = 0 ∧ (Gb + C c).coeff (n - 1) = 0 ∧
      (Gb + C c).coeff (n - 2) = 0)) : c ∈ Tp Gb bb := by
  obtain ⟨hf0, hd, -⟩ := derivative_ne_zero_of_not_J hn hpn hf hJ
  obtain ⟨P, hP, hP2⟩ := exists_sq_dvd_of_index h hf0 hd
  refine Finset.mem_filter.2 ⟨mem_univ _, Or.inr ⟨P, hP, (dvd_pow_self P two_ne_zero).trans hP2, ?_⟩⟩
  have := dvd_derivative_of_sq_dvd' hP2
  simpa using this

end Residues

end BTwisted
