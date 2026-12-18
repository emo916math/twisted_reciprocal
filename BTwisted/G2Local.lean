import BTwisted.G2Fourier

/-!
# Local weights for the `G₂` sieve (§4.1)

* the Fourier transform of the indicator of an affine subgroup of `(ℤ/N)^m`;
* the binary-form index `ind(ḡ)` and the polynomial attached to a coefficient vector.
-/

open Finset Polynomial Classical

namespace BTwisted

variable {N : ℕ} [NeZero N] {m : ℕ}

lemma dotZ_add (x y h : Fin m → ZMod N) : dotZ (x + y) h = dotZ x h + dotZ y h := by
  simp only [dotZ, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- The character `u ↦ e(-⟨u, h⟩/N)` of a subgroup `U`. -/
noncomputable def subChar (U : AddSubgroup (Fin m → ZMod N)) (h : Fin m → ZMod N) :
    AddChar U ℂ where
  toFun u := ZMod.stdAddChar (-(dotZ (u : Fin m → ZMod N) h))
  map_zero_eq_one' := by simp [dotZ]
  map_add_eq_mul' u v := by
    rw [AddSubgroup.coe_add, dotZ_add, neg_add, AddChar.map_add_eq_mul]

/-- **Fourier transform of a coset indicator**: `|1̂_{a+U}(h)| = |U| N^{-m} 1[h ⊥ U]`. -/
theorem norm_fhat_coset (U : AddSubgroup (Fin m → ZMod N)) (a h : Fin m → ZMod N) :
    ‖fhat (fun x => if x - a ∈ U then (1 : ℂ) else 0) h‖ =
      (Nat.card U : ℝ) / (N : ℝ) ^ m * (if ∀ u ∈ U, dotZ u h = 0 then 1 else 0) := by
  classical
  have hsum : ∑ x, (if x - a ∈ U then (1 : ℂ) else 0) * ZMod.stdAddChar (-(dotZ x h)) =
      ZMod.stdAddChar (-(dotZ a h)) * ∑ u : U, subChar U h u := by
    rw [Finset.mul_sum]
    simp only [ite_mul, one_mul, zero_mul]
    rw [← Fintype.sum_equiv (Equiv.addRight a) (fun y => if y ∈ U then
      (ZMod.stdAddChar (-(dotZ (y + a) h)) : ℂ) else 0) _ (fun y => by simp)]
    rw [← Finset.sum_filter, Finset.sum_subtype (Finset.univ.filter (· ∈ U)) (p := (· ∈ U))
      (by simp)]
    apply Finset.sum_congr rfl
    intro u _
    simp only [subChar, AddChar.coe_mk]
    rw [← AddChar.map_add_eq_mul, dotZ_add]
    congr 1; ring
  have hchar : ∑ u : U, subChar U h u = if ∀ u ∈ U, dotZ u h = 0 then (Nat.card U : ℂ) else 0 := by
    rw [AddChar.sum_eq_ite]
    have : (subChar U h = 0) ↔ ∀ u ∈ U, dotZ u h = 0 := by
      constructor
      · intro h0 u hu
        have := congrArg (fun χ : AddChar U ℂ => χ ⟨u, hu⟩) h0
        simp only [subChar, AddChar.coe_mk, AddChar.zero_apply] at this
        rw [← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := N))] at this
        exact neg_eq_zero.1 (ZMod.injective_stdAddChar this)
      · intro h0
        ext u
        simp [subChar, h0 u u.2]
    simp only [this, Nat.card_eq_fintype_card]
  simp only [fhat]
  rw [hsum, hchar, norm_mul, norm_mul, AddChar.norm_apply, one_mul, norm_inv, norm_pow,
    Complex.norm_natCast]
  split_ifs <;> simp [div_eq_inv_mul]

/-- The upper-bound form used later. -/
lemma norm_fhat_coset_le (U : AddSubgroup (Fin m → ZMod N)) (a h : Fin m → ZMod N) {c : ℝ}
    (hc : (Nat.card U : ℝ) ≤ c) :
    ‖fhat (fun x => if x - a ∈ U then (1 : ℂ) else 0) h‖ ≤
      c / (N : ℝ) ^ m * (if ∀ u ∈ U, dotZ u h = 0 then 1 else 0) := by
  rw [norm_fhat_coset]
  gcongr

/-! ### Coefficient vectors and polynomials -/

/-- The number `m` of free coefficients. -/
def mdim (n : ℕ) (mon : Bool) : ℕ := if mon then n else n + 1

section Poly

variable {R : Type*} [CommRing R]

/-- The polynomial `∑ vᵢ Xⁱ` with coefficient vector `v`. -/
noncomputable def polyLin (v : Fin m → R) : R[X] := ∑ i, C (v i) * X ^ (i : ℕ)

/-- The polynomial with free coefficients `v`: `Xⁿ + ∑ vᵢXⁱ` (monic) or `∑ vᵢXⁱ`. -/
noncomputable def polyOf (n : ℕ) (mon : Bool) (v : Fin m → R) : R[X] :=
  (if mon then X ^ n else 0) + polyLin v

/-- The coefficient vector of a polynomial (first `m` coefficients). -/
def vecOf (P : R[X]) : Fin m → R := fun i => P.coeff i

lemma coeff_polyLin (v : Fin m → R) (j : ℕ) :
    (polyLin v).coeff j = if h : j < m then v ⟨j, h⟩ else 0 := by
  simp only [polyLin, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨j, h⟩]
    · simp
    · intro i _ hi; rw [if_neg]; · simp
      intro hji; exact hi (Fin.ext hji.symm)
    · simp
  · apply Finset.sum_eq_zero; intro i _
    rw [if_neg]; · simp
    intro hji; exact h (hji ▸ i.2)

lemma polyLin_add (v w : Fin m → R) : polyLin (v + w) = polyLin v + polyLin w := by
  simp [polyLin, add_mul, Finset.sum_add_distrib]

lemma polyLin_sub (v w : Fin m → R) : polyLin (v - w) = polyLin v - polyLin w := by
  simp [polyLin, sub_mul, Finset.sum_sub_distrib]

lemma polyLin_vecOf {P : R[X]} (hP : P.natDegree < m) : polyLin (vecOf (m := m) P) = P := by
  ext j
  rw [coeff_polyLin]
  split_ifs with h
  · rfl
  · rw [coeff_eq_zero_of_natDegree_lt (by omega)]

lemma polyLin_injective : Function.Injective (polyLin : (Fin m → R) → R[X]) := by
  intro v w h
  funext i
  have := congrArg (fun P => P.coeff i) h
  simpa [coeff_polyLin] using this

lemma natDegree_polyLin_lt (hm : 0 < m) (v : Fin m → R) :
    (polyLin v).natDegree < m := by
  have : (polyLin v).natDegree ≤ m - 1 := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro j hj
    have h1 : m - 1 < j := by exact_mod_cast hj
    rw [coeff_polyLin, dif_neg (by omega)]
  omega

lemma dotZ_vecOf_eq {N' : ℕ} (P : (ZMod N')[X]) (h : Fin m → ZMod N') :
    dotZ (vecOf P) h = ∑ i : Fin m, P.coeff i * h i := rfl

end Poly

/-! ### Divisibility weights over `𝔽_p` -/

section DivW

variable {p : ℕ} [Fact p.Prime]

/-- The subgroup `{v : D ∣ ∑ vᵢXⁱ}`. -/
def divSub (m : ℕ) (D : (ZMod p)[X]) : AddSubgroup (Fin m → ZMod p) where
  carrier := {v | D ∣ polyLin v}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_setOf_eq, polyLin_add] at *; exact dvd_add ha hb
  zero_mem' := by simp [polyLin]
  neg_mem' {a} ha := by
    simp only [Set.mem_setOf_eq] at *
    have : polyLin (-a) = -polyLin a := by simp [polyLin, Finset.sum_neg_distrib]
    rw [this]; exact (dvd_neg).2 ha

lemma mem_divSub {D : (ZMod p)[X]} {v : Fin m → ZMod p} : v ∈ divSub m D ↔ D ∣ polyLin v :=
  Iff.rfl

lemma card_divSub_le {D : (ZMod p)[X]} (hD : D.Monic) (hdm : D.natDegree ≤ m) :
    Nat.card (divSub m D) ≤ p ^ (m - D.natDegree) := by
  classical
  have hinj : Function.Injective (fun v : divSub m D =>
      (vecOf (m := m - D.natDegree) (polyLin (v : Fin m → ZMod p) /ₘ D))) := by
    rintro ⟨v, hv⟩ ⟨w, hw⟩ hvw
    simp only at hvw
    obtain ⟨q, hq⟩ := hv
    obtain ⟨q', hq'⟩ := hw
    have hdq : ∀ (u : Fin m → ZMod p) (r : (ZMod p)[X]), polyLin u = D * r →
        r.natDegree < m - D.natDegree ∨ r = 0 := by
      intro u r hr
      by_cases hr0 : r = 0
      · exact Or.inr hr0
      left
      have h1 := natDegree_polyLin_lt (m := m) (by
        by_contra hm0; push_neg at hm0
        have : m = 0 := by omega
        subst this
        apply hr0
        have : polyLin u = 0 := by simp [polyLin]
        rw [this] at hr
        exact (mul_eq_zero.1 hr.symm).resolve_left hD.ne_zero) u
      rw [hr, hD.natDegree_mul' (by simpa using hr0)] at h1
      omega
    rw [hq, hq', mul_divByMonic_cancel_left _ hD, mul_divByMonic_cancel_left _ hD] at hvw
    have hqq : q = q' := by
      ext j
      by_cases hj : j < m - D.natDegree
      · have := congrFun hvw ⟨j, hj⟩
        simpa [vecOf] using this
      · rcases hdq v q hq with h | h
        · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
          rcases hdq w q' hq' with h' | h'
          · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
          · simp [h']
        · rw [h, coeff_zero]
          rcases hdq w q' hq' with h' | h'
          · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
          · simp [h']
    subst hqq
    apply Subtype.ext
    exact polyLin_injective (hq.trans hq'.symm)
  calc Nat.card (divSub m D) ≤ Nat.card (Fin (m - D.natDegree) → ZMod p) :=
        Nat.card_le_card_of_injective _ hinj
    _ = p ^ (m - D.natDegree) := by simp [Nat.card_eq_fintype_card, ZMod.card]

/-- The weight `1[D ∣ ḡ]`. -/
noncomputable def divW (n : ℕ) (mon : Bool) (D : (ZMod p)[X]) (v : Fin m → ZMod p) : ℝ :=
  if D ∣ polyOf n mon v then 1 else 0

lemma polyOf_sub (n : ℕ) (mon : Bool) (v w : Fin m → ZMod p) :
    polyOf n mon v - polyOf n mon w = polyLin (v - w) := by
  simp only [polyOf, polyLin_sub]; ring

/-- `|\widehat{1[D ∣ ḡ]}(h)| ≤ p^{-deg D} 1[h ⊥ {v : D ∣ ∑vᵢXⁱ}]`. -/
theorem norm_fhat_divW_le (n : ℕ) (mon : Bool) {D : (ZMod p)[X]} (hD : D.Monic)
    (hdm : D.natDegree ≤ m) (h : Fin m → ZMod p) :
    ‖fhat (fun v => (divW n mon D v : ℂ)) h‖ ≤
      (p : ℝ)⁻¹ ^ D.natDegree * (if ∀ u ∈ divSub m D, dotZ u h = 0 then 1 else 0) := by
  classical
  by_cases hex : ∃ a : Fin m → ZMod p, D ∣ polyOf n mon a
  · obtain ⟨a, ha⟩ := hex
    have hfun : (fun v => (divW n mon D v : ℂ)) =
        fun v => if v - a ∈ divSub m D then (1 : ℂ) else 0 := by
      funext v
      simp only [divW, mem_divSub, ← polyOf_sub]
      have key : D ∣ polyOf n mon v - polyOf n mon a ↔ D ∣ polyOf n mon v :=
        dvd_sub_left ha
      by_cases hv : D ∣ polyOf n mon v
      · rw [if_pos hv, ← polyOf_sub, if_pos (key.2 hv)]; simp
      · rw [if_neg hv, ← polyOf_sub, if_neg (fun h' => hv (key.1 h'))]; simp
    rw [hfun]
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    refine (norm_fhat_coset_le _ a h (c := (p : ℝ) ^ (m - D.natDegree))
      (by exact_mod_cast card_divSub_le hD hdm)).trans (le_of_eq ?_)
    congr 1
    rw [inv_pow, div_eq_iff (by positivity), ← div_eq_inv_mul, eq_div_iff (by positivity),
      ← pow_add, Nat.sub_add_cancel hdm]
  · push_neg at hex
    have hfun : (fun v : Fin m → ZMod p => (divW n mon D v : ℂ)) = fun _ => (0 : ℂ) := by
      funext v; simp [divW, hex v]
    rw [hfun]
    simp only [fhat, zero_mul, Finset.sum_const_zero, mul_zero, norm_zero]
    positivity

/-- The functional `P ↦ ∑_{i<m} P_i hᵢ`. -/
noncomputable def Lh (h : Fin m → ZMod p) : (ZMod p)[X] →ₗ[ZMod p] ZMod p :=
  ∑ i : Fin m, h i • Polynomial.lcoeff (ZMod p) (i : ℕ)

lemma Lh_apply (h : Fin m → ZMod p) (P : (ZMod p)[X]) :
    Lh h P = ∑ i : Fin m, P.coeff i * h i := by
  simp [Lh, LinearMap.sum_apply, mul_comm]

lemma Lh_polyLin (h u : Fin m → ZMod p) : Lh h (polyLin u) = dotZ u h := by
  rw [Lh_apply, dotZ]
  apply Finset.sum_congr rfl; intro i _
  rw [coeff_polyLin, dif_pos i.2]

/-- If `h ⊥ {(X-c)(X-b)² ∣ ·}` for three values of `b`, then `h ⊥ {(X-c) ∣ ·}`. -/
theorem perp_X_sub_of_three (hp2 : p ≠ 2) (hm : 4 ≤ m) (c : ZMod p) (h : Fin m → ZMod p)
    (S : Finset (ZMod p)) (hS : 3 ≤ S.card)
    (hperp : ∀ b ∈ S, ∀ u ∈ divSub m ((X - C c) * (X - C b) ^ 2), dotZ u h = 0) :
    ∀ u ∈ divSub m (X - C c), dotZ u h = 0 := by
  classical
  -- step (a)
  have ha : ∀ b ∈ S, ∀ j : ℕ, j + 4 ≤ m → Lh h ((X - C c) * (X - C b) ^ 2 * X ^ j) = 0 := by
    intro b hb j hj
    set P := (X - C c) * (X - C b) ^ 2 * X ^ j
    have hP : P.natDegree < m := by
      have : P.natDegree = 3 + j := by
        simp only [P]
        rw [natDegree_mul (by simp [X_sub_C_ne_zero, pow_ne_zero]) (by simp),
          natDegree_mul (X_sub_C_ne_zero c) (pow_ne_zero _ (X_sub_C_ne_zero b)),
          natDegree_pow, natDegree_X_sub_C, natDegree_X_sub_C, natDegree_X_pow]
      omega
    have hmem : vecOf (m := m) P ∈ divSub m ((X - C c) * (X - C b) ^ 2) := by
      rw [mem_divSub, polyLin_vecOf hP]
      exact ⟨X ^ j, rfl⟩
    have := hperp b hb _ hmem
    rw [← Lh_polyLin, polyLin_vecOf hP] at this
    exact this
  -- step (b)
  have hb2 : ∀ j : ℕ, j + 4 ≤ m → Lh h ((X - C c) * X ^ j) = 0 ∧
      Lh h ((X - C c) * X ^ (j + 1)) = 0 ∧ Lh h ((X - C c) * X ^ (j + 2)) = 0 := by
    intro j hj
    set α := Lh h ((X - C c) * X ^ (j + 2))
    set β := Lh h ((X - C c) * X ^ (j + 1))
    set γ := Lh h ((X - C c) * X ^ j)
    have hexp : ∀ b, Lh h ((X - C c) * (X - C b) ^ 2 * X ^ j) = α - 2 * b * β + b ^ 2 * γ := by
      intro b
      have : (X - C c) * (X - C b) ^ 2 * X ^ j = (X - C c) * X ^ (j + 2) -
          C (2 * b) * ((X - C c) * X ^ (j + 1)) + C (b ^ 2) * ((X - C c) * X ^ j) := by
        simp only [map_mul, map_pow, C_ofNat]; ring
      rw [this, map_add, map_sub, ← smul_eq_C_mul, ← smul_eq_C_mul, map_smul, map_smul,
        smul_eq_mul, smul_eq_mul]
    have hQ : (C α - C (2 * β) * X + C γ * X ^ 2 : (ZMod p)[X]) = 0 := by
      apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ S
      · intro b hb
        have := ha b hb j hj
        rw [hexp] at this
        simp only [eval_add, eval_sub, eval_mul, eval_C, eval_X, eval_pow]
        linear_combination this
      · calc natDegree (C α - C (2 * β) * X + C γ * X ^ 2) ≤ 2 := by compute_degree
          _ < S.card := by omega
    have h0 := congrArg (fun P => P.coeff 0) hQ
    have h1 := congrArg (fun P => P.coeff 1) hQ
    have h2 := congrArg (fun P => P.coeff 2) hQ
    simp [coeff_X, coeff_X_pow, coeff_C] at h0 h1 h2
    have h2' : (2 : ZMod p) ≠ 0 := by
      intro h20
      have h22 := (ZMod.natCast_eq_zero_iff 2 p).1 (by exact_mod_cast h20)
      exact hp2 ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) Nat.prime_two).1 h22)
    refine ⟨h2, ?_, h0⟩
    rcases h1 with h1 | h1
    · exact absurd h1 h2'
    · exact h1
  -- step (c)
  have hc : ∀ i : ℕ, i + 2 ≤ m → Lh h ((X - C c) * X ^ i) = 0 := by
    intro i hi
    by_cases hi' : i + 4 ≤ m
    · exact (hb2 i hi').1
    · by_cases hi3 : i + 3 = m
      · have := (hb2 (i - 1) (by omega)).2.1
        rwa [show i - 1 + 1 = i by omega] at this
      · have := (hb2 (i - 2) (by omega)).2.2
        rwa [show i - 2 + 2 = i by omega] at this
  -- step (d)
  intro u hu
  rw [mem_divSub] at hu
  obtain ⟨q, hq⟩ := hu
  rw [← Lh_polyLin, hq]
  by_cases hq0 : q = 0
  · simp [hq0]
  have hdeg : q.natDegree + 2 ≤ m := by
    have h1 := natDegree_polyLin_lt (m := m) (by omega) u
    rw [hq, natDegree_mul (X_sub_C_ne_zero c) hq0, natDegree_X_sub_C] at h1
    omega
  conv_lhs => rw [q.as_sum_range_C_mul_X_pow' (Nat.lt_succ_self q.natDegree)]
  rw [Finset.mul_sum, map_sum]
  apply Finset.sum_eq_zero
  intro i hi
  rw [Finset.mem_range] at hi
  rw [← mul_assoc, mul_comm _ (C _), mul_assoc, ← smul_eq_C_mul, map_smul, hc i (by omega),
    smul_zero]

lemma fhat_add (f g : (Fin m → ZMod p) → ℂ) (h : Fin m → ZMod p) :
    fhat (fun v => f v + g v) h = fhat f h + fhat g h := by
  simp only [fhat, add_mul, Finset.sum_add_distrib, mul_add]

lemma fhat_sum {ι : Type*} (s : Finset ι) (f : ι → (Fin m → ZMod p) → ℂ) (h : Fin m → ZMod p) :
    fhat (fun v => ∑ i ∈ s, f i v) h = ∑ i ∈ s, fhat (f i) h := by
  simp only [fhat, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]

/-- Cardinality bound for sets of vectors whose polynomials are multiples of `D` of degree
`< m'`. -/
lemma card_le_of_dvd_deg {D : (ZMod p)[X]} (hD : D.Monic) {m' : ℕ} (hdm : D.natDegree ≤ m')
    (S : Set (Fin m → ZMod p)) (hS : ∀ v ∈ S, D ∣ polyLin v ∧ (polyLin v).natDegree < m') :
    Nat.card S ≤ p ^ (m' - D.natDegree) := by
  classical
  have hinj : Function.Injective (fun v : S =>
      (vecOf (m := m' - D.natDegree) (polyLin (v : Fin m → ZMod p) /ₘ D))) := by
    rintro ⟨v, hv⟩ ⟨w, hw⟩ hvw
    simp only at hvw
    obtain ⟨⟨q, hq⟩, hvd⟩ := hS v hv
    obtain ⟨⟨q', hq'⟩, hwd⟩ := hS w hw
    have hdq : ∀ (r : (ZMod p)[X]), (D * r).natDegree < m' → r.natDegree < m' - D.natDegree ∨ r = 0 := by
      intro r hr
      by_cases hr0 : r = 0
      · exact Or.inr hr0
      left
      rw [hD.natDegree_mul' (by simpa using hr0)] at hr
      omega
    rw [hq] at hvd; rw [hq'] at hwd
    rw [hq, hq', mul_divByMonic_cancel_left _ hD, mul_divByMonic_cancel_left _ hD] at hvw
    have hqq : q = q' := by
      ext j
      by_cases hj : j < m' - D.natDegree
      · have := congrFun hvw ⟨j, hj⟩
        simpa [vecOf] using this
      · have e1 : q.coeff j = 0 := by
          rcases hdq q hvd with h | h
          · exact coeff_eq_zero_of_natDegree_lt (by omega)
          · simp [h]
        have e2 : q'.coeff j = 0 := by
          rcases hdq q' hwd with h | h
          · exact coeff_eq_zero_of_natDegree_lt (by omega)
          · simp [h]
        rw [e1, e2]
    subst hqq
    apply Subtype.ext
    exact polyLin_injective (hq.trans hq'.symm)
  calc Nat.card S ≤ Nat.card (Fin (m' - D.natDegree) → ZMod p) :=
        Nat.card_le_card_of_injective _ hinj
    _ = p ^ (m' - D.natDegree) := by simp [Nat.card_eq_fintype_card, ZMod.card]

/-- The subgroup for the root at infinity: `(X - c) ∣ ∑ vᵢXⁱ` and `deg ≤ n - 2`. -/
def infSub (m n : ℕ) (c : ZMod p) : AddSubgroup (Fin m → ZMod p) where
  carrier := {v | (X - C c) ∣ polyLin v ∧ (polyLin v).coeff n = 0 ∧ (polyLin v).coeff (n - 1) = 0}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_setOf_eq, polyLin_add, coeff_add] at *
    exact ⟨dvd_add ha.1 hb.1, by rw [ha.2.1, hb.2.1, add_zero], by rw [ha.2.2, hb.2.2, add_zero]⟩
  zero_mem' := by simp [polyLin]
  neg_mem' {a} ha := by
    simp only [Set.mem_setOf_eq] at *
    have : polyLin (-a) = -polyLin a := by simp [polyLin, Finset.sum_neg_distrib]
    rw [this, coeff_neg, coeff_neg, ha.2.1, ha.2.2, neg_zero]
    exact ⟨(dvd_neg).2 ha.1, rfl, rfl⟩

/-- The weight for a double root at infinity together with the marked root `c`
(nonmonic case). -/
noncomputable def wInf (n : ℕ) (c : ZMod p) (v : Fin m → ZMod p) : ℝ :=
  if (X - C c) ∣ polyOf n false v ∧ (polyOf n false v).coeff n = 0 ∧
    (polyOf n false v).coeff (n - 1) = 0 then 1 else 0

lemma norm_fhat_wInf_le {n : ℕ} (hmn : m = n + 1) (hn : 3 ≤ n) (c : ZMod p)
    (h : Fin m → ZMod p) : ‖fhat (fun v => (wInf n c v : ℂ)) h‖ ≤ (p : ℝ)⁻¹ ^ 3 := by
  classical
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hpolyOf : ∀ v : Fin m → ZMod p, polyOf n false v = polyLin v := by
    intro v; simp [polyOf]
  have hfun : (fun v => (wInf n c v : ℂ)) =
      fun v => if v - 0 ∈ infSub m n c then (1 : ℂ) else 0 := by
    funext v
    simp only [wInf, hpolyOf, sub_zero]
    split_ifs <;> simp_all [infSub]
  rw [hfun]
  have hcard : Nat.card (infSub m n c) ≤ p ^ (m - 3) := by
    have := card_le_of_dvd_deg (monic_X_sub_C c) (m' := n - 1) (by rw [natDegree_X_sub_C]; omega)
      (infSub m n c : Set (Fin m → ZMod p)) (by
        intro v hv
        refine ⟨hv.1, ?_⟩
        have h1 := natDegree_polyLin_lt (m := m) (by omega) v
        have : (polyLin v).natDegree ≤ n - 2 := by
          rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
          intro j hj
          have hj' : n - 2 < j := by exact_mod_cast hj
          rcases (show j = n - 1 ∨ j = n ∨ n < j by omega) with rfl | rfl | hj2
          · exact hv.2.2
          · exact hv.2.1
          · exact coeff_eq_zero_of_natDegree_lt (by omega)
        omega)
    rw [natDegree_X_sub_C] at this
    rw [show m - 3 = n - 1 - 1 by omega]
    exact this
  refine (norm_fhat_coset_le _ 0 h (c := (p : ℝ) ^ (m - 3)) (by exact_mod_cast hcard)).trans ?_
  have h1 : (if ∀ u ∈ infSub m n c, dotZ u h = 0 then (1 : ℝ) else 0) ≤ 1 := by
    split_ifs <;> norm_num
  calc (p : ℝ) ^ (m - 3) / (p : ℝ) ^ m * (if ∀ u ∈ infSub m n c, dotZ u h = 0 then (1 : ℝ) else 0)
      ≤ (p : ℝ) ^ (m - 3) / (p : ℝ) ^ m * 1 := by gcongr
    _ = (p : ℝ)⁻¹ ^ 3 := by
      rw [mul_one, div_eq_iff (by positivity), inv_pow, ← div_eq_inv_mul, eq_div_iff (by positivity),
        ← pow_add, show m - 3 + 3 = m by omega]

/-- The pointed weight of type `•1²` at `c`: `1[(X - c)² ∣ ḡ]`. -/
noncomputable def wPt2 (n : ℕ) (mon : Bool) (c : ZMod p) (v : Fin m → ZMod p) : ℝ :=
  divW n mon ((X - C c) ^ 2) v

/-- The pointed weight of type `•1 1²` at `c` (an overcount):
`∑_b 1[(X - c)(X - b)² ∣ ḡ]`, plus the double root at infinity in the nonmonic case. -/
noncomputable def wPt1 (n : ℕ) (mon : Bool) (c : ZMod p) (v : Fin m → ZMod p) : ℝ :=
  ∑ b : ZMod p, divW n mon ((X - C c) * (X - C b) ^ 2) v + (if mon then 0 else wInf n c v)

lemma norm_fhat_wPt2_le (n : ℕ) (mon : Bool) (hm : 2 ≤ m) (c : ZMod p) (h : Fin m → ZMod p) :
    ‖fhat (fun v => (wPt2 n mon c v : ℂ)) h‖ ≤
      (p : ℝ)⁻¹ ^ 2 * (if ∀ u ∈ divSub m ((X - C c) ^ 2), dotZ u h = 0 then 1 else 0) := by
  have := norm_fhat_divW_le n mon (D := (X - C c) ^ 2) ((monic_X_sub_C c).pow 2)
    (by rw [natDegree_pow, natDegree_X_sub_C]; omega) h
  rwa [natDegree_pow, natDegree_X_sub_C] at this

theorem norm_fhat_wPt1_le (n : ℕ) (mon : Bool) (hmn : m = mdim n mon) (hn : 4 ≤ n)
    (hp5 : 5 ≤ p) (c : ZMod p) (h : Fin m → ZMod p) :
    ‖fhat (fun v => (wPt1 n mon c v : ℂ)) h‖ ≤
      2 * (p : ℝ)⁻¹ ^ 2 * ((if ∀ u ∈ divSub m (X - C c), dotZ u h = 0 then 1 else 0) +
        (p : ℝ) ^ (-(1 / 2 : ℝ))) := by
  classical
  have hm4 : 4 ≤ m := by rw [hmn]; unfold mdim; split_ifs <;> omega
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp2 : p ≠ 2 := by omega
  set I : ZMod p → ℝ := fun b =>
    if ∀ u ∈ divSub m ((X - C c) * (X - C b) ^ 2), dotZ u h = 0 then 1 else 0
  have hdeg3 : ∀ b : ZMod p, ((X - C c) * (X - C b) ^ 2).natDegree = 3 := by
    intro b
    rw [natDegree_mul (X_sub_C_ne_zero c) (pow_ne_zero _ (X_sub_C_ne_zero b)), natDegree_pow,
      natDegree_X_sub_C, natDegree_X_sub_C]
  have hterm : ∀ b : ZMod p, ‖fhat (fun v => (divW n mon ((X - C c) * (X - C b) ^ 2) v : ℂ)) h‖
      ≤ (p : ℝ)⁻¹ ^ 3 * I b := by
    intro b
    have := norm_fhat_divW_le n mon (D := (X - C c) * (X - C b) ^ 2)
      ((monic_X_sub_C c).mul ((monic_X_sub_C b).pow 2)) (by rw [hdeg3]; omega) h
    rwa [hdeg3] at this
  have hinf : ‖fhat (fun v => ((if mon then 0 else wInf n c v : ℝ) : ℂ)) h‖ ≤ (p : ℝ)⁻¹ ^ 3 := by
    cases mon
    · simpa using norm_fhat_wInf_le (n := n) (by simpa [mdim] using hmn) (by omega) c h
    · simp only [if_true, Complex.ofReal_zero]
      simp [fhat]
  have hsplit : fhat (fun v => (wPt1 n mon c v : ℂ)) h =
      ∑ b : ZMod p, fhat (fun v => (divW n mon ((X - C c) * (X - C b) ^ 2) v : ℂ)) h +
        fhat (fun v => ((if mon then 0 else wInf n c v : ℝ) : ℂ)) h := by
    rw [← fhat_sum, ← fhat_add]
    congr 1; funext v
    simp [wPt1]
  have hsum : ‖fhat (fun v => (wPt1 n mon c v : ℂ)) h‖ ≤
      (p : ℝ)⁻¹ ^ 3 * (∑ b : ZMod p, I b) + (p : ℝ)⁻¹ ^ 3 := by
    rw [hsplit]
    refine (norm_add_le _ _).trans (add_le_add ?_ hinf)
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun b _ => hterm b
  have hI01 : ∀ b, I b ≤ 1 := fun b => by simp only [I]; split_ifs <;> norm_num
  have hI0 : ∀ b, 0 ≤ I b := fun b => by simp only [I]; split_ifs <;> norm_num
  have hpinv : (p : ℝ)⁻¹ ^ 3 = (p : ℝ)⁻¹ ^ 2 * (p : ℝ)⁻¹ := by ring
  have hsqrt : (p : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / Real.sqrt p := by
    rw [Real.rpow_neg hp0.le, Real.sqrt_eq_rpow, one_div, one_div]
  have hsq : Real.sqrt (p : ℝ) ≤ p / 2 := by
    have h5 : (5 : ℝ) ≤ p := by exact_mod_cast hp5
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  have hsqpos : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.2 hp0
  by_cases hperp : ∀ u ∈ divSub m (X - C c), dotZ u h = 0
  · rw [if_pos hperp]
    refine hsum.trans ?_
    have : ∑ b : ZMod p, I b ≤ p := by
      calc ∑ b : ZMod p, I b ≤ ∑ _b : ZMod p, (1 : ℝ) := Finset.sum_le_sum fun b _ => hI01 b
        _ = p := by simp [ZMod.card]
    have hp1 : (p : ℝ)⁻¹ ^ 3 * p = (p : ℝ)⁻¹ ^ 2 := by field_simp
    have hr : 0 ≤ (p : ℝ) ^ (-(1 / 2 : ℝ)) := by positivity
    calc (p : ℝ)⁻¹ ^ 3 * (∑ b : ZMod p, I b) + (p : ℝ)⁻¹ ^ 3
        ≤ (p : ℝ)⁻¹ ^ 3 * p + (p : ℝ)⁻¹ ^ 3 := by gcongr
      _ ≤ (p : ℝ)⁻¹ ^ 2 + (p : ℝ)⁻¹ ^ 2 := by
          rw [hp1]
          have : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [show (5:ℝ) ≤ p by exact_mod_cast hp5])
          have := pow_le_pow_of_le_one (by positivity) this (show 2 ≤ 3 by norm_num)
          linarith
      _ ≤ _ := by nlinarith [show 0 ≤ (p : ℝ)⁻¹ ^ 2 by positivity]
  · rw [if_neg hperp, zero_add]
    -- at most two `b` have `I b ≠ 0`
    have hfew : (Finset.univ.filter (fun b : ZMod p => I b = 1)).card ≤ 2 := by
      by_contra hc
      push_neg at hc
      apply hperp
      apply perp_X_sub_of_three hp2 hm4 c h (Finset.univ.filter (fun b : ZMod p => I b = 1))
        (by omega)
      intro b hb
      simp only [Finset.mem_filter, I] at hb
      split_ifs at hb with hh
      · exact hh
      · norm_num at hb
    have hsumI : ∑ b : ZMod p, I b ≤ 2 := by
      calc ∑ b : ZMod p, I b = ∑ b ∈ Finset.univ.filter (fun b : ZMod p => I b = 1), I b := by
            rw [Finset.sum_filter_of_ne]
            intro b _ hb
            simp only [I] at hb ⊢; split_ifs at hb ⊢ <;> simp_all
        _ ≤ ∑ b ∈ Finset.univ.filter (fun b : ZMod p => I b = 1), (1 : ℝ) :=
            Finset.sum_le_sum fun b _ => hI01 b
        _ ≤ 2 := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]; exact_mod_cast hfew
    refine hsum.trans ?_
    rw [hsqrt]
    calc (p : ℝ)⁻¹ ^ 3 * (∑ b : ZMod p, I b) + (p : ℝ)⁻¹ ^ 3 ≤ (p : ℝ)⁻¹ ^ 3 * 2 + (p : ℝ)⁻¹ ^ 3 := by
          gcongr
      _ = 3 * (p : ℝ)⁻¹ ^ 2 * (p : ℝ)⁻¹ := by ring
      _ ≤ 2 * (p : ℝ)⁻¹ ^ 2 * (1 / Real.sqrt p) := by
          have hpi : 3 * (p : ℝ)⁻¹ ≤ 2 * (1 / Real.sqrt p) := by
            rw [div_eq_mul_inv, one_mul, ← div_eq_mul_inv, ← div_eq_mul_inv, div_le_div_iff₀ hp0 hsqpos]
            nlinarith [Real.sq_sqrt hp0.le]
          have : 0 ≤ (p : ℝ)⁻¹ ^ 2 := by positivity
          nlinarith

/-! ### The index of a binary form -/

open UniqueFactorizationMonoid in
/-- The affine part of the index: `∑ (eᵢ - 1) dᵢ` over the distinct monic irreducible factors. -/
noncomputable def indAff (F : (ZMod p)[X]) : ℕ :=
  ∑ P ∈ (normalizedFactors F).toFinset, ((normalizedFactors F).count P - 1) * P.natDegree

/-- `ind(Fʰᵒᵐ) ≥ k` for the binary form of degree `n` attached to `F` (the root at infinity has
multiplicity `n - deg F`); the zero form has infinite index. -/
def IndexGE (n k : ℕ) (F : (ZMod p)[X]) : Prop :=
  F = 0 ∨ k ≤ indAff F + (n - F.natDegree - 1)

lemma IndexGE.mono {n k k' : ℕ} {F : (ZMod p)[X]} (h : IndexGE n k F) (hk : k' ≤ k) :
    IndexGE n k' F := h.imp id (le_trans hk)

open UniqueFactorizationMonoid in
/-- Index exactly one: a double root in `𝔽_p`, or at infinity. -/
theorem double_root_of_index_one {n : ℕ} {F : (ZMod p)[X]} (h1 : IndexGE n 1 F)
    (h2 : ¬ IndexGE n 2 F) : (∃ b : ZMod p, (X - C b) ^ 2 ∣ F) ∨ F.natDegree + 2 ≤ n := by
  classical
  have hF : F ≠ 0 := fun h => h2 (Or.inl h)
  have hi1 : 1 ≤ indAff F + (n - F.natDegree - 1) := h1.resolve_left hF
  have hi2 : indAff F + (n - F.natDegree - 1) < 2 := by
    by_contra h; push_neg at h; exact h2 (Or.inr h)
  by_cases hinf : 1 ≤ n - F.natDegree - 1
  · right; omega
  · left
    have hA : indAff F = 1 := by omega
    obtain ⟨P, hP, hPne⟩ : ∃ P ∈ (normalizedFactors F).toFinset,
        ((normalizedFactors F).count P - 1) * P.natDegree ≠ 0 := by
      by_contra hc; push_neg at hc
      rw [indAff, Finset.sum_eq_zero hc] at hA
      exact absurd hA (by norm_num)
    have hle : ((normalizedFactors F).count P - 1) * P.natDegree ≤ 1 := by
      calc _ ≤ indAff F := by
            rw [indAff]
            exact Finset.single_le_sum (f := fun P => ((normalizedFactors F).count P - 1) * P.natDegree)
              (fun _ _ => Nat.zero_le _) hP
        _ = 1 := hA
    have hcnt : 2 ≤ (normalizedFactors F).count P := by
      rcases Nat.lt_or_ge ((normalizedFactors F).count P) 2 with h | h
      · exfalso; apply hPne; rw [show (normalizedFactors F).count P - 1 = 0 by omega, zero_mul]
      · exact h
    have hdeg : P.natDegree = 1 := by
      have h0 : P.natDegree ≠ 0 := fun h0 => hPne (by rw [h0, mul_zero])
      have : 1 * P.natDegree ≤ 1 := le_trans (Nat.mul_le_mul_right _ (by omega)) hle
      omega
    have hPmem : P ∈ normalizedFactors F := Multiset.mem_toFinset.1 hP
    have hmonic : P.Monic := by
      have hn := normalize_normalized_factor P hPmem
      have hP0 : P ≠ 0 := (prime_of_normalized_factor P hPmem).ne_zero
      rw [← hn]
      exact Polynomial.monic_normalize hP0
    obtain ⟨b, hb⟩ : ∃ b, P = X - C b := by
      refine ⟨-P.coeff 0, ?_⟩
      rw [hmonic.as_sum, hdeg]
      simp [sub_eq_add_neg]
    refine ⟨b, ?_⟩
    rw [← hb]
    have hrep : Multiset.replicate 2 P ≤ normalizedFactors F :=
      Multiset.le_count_iff_replicate_le.1 hcnt
    have := Multiset.prod_dvd_prod_of_le hrep
    rw [Multiset.prod_replicate] at this
    exact this.trans (prod_normalizedFactors hF).dvd

end DivW

end BTwisted
