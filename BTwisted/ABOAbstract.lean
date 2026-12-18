import BTwisted.ABOGroup
import BTwisted.ABODisc

/-!
# The group theory of [ABO], in a Galois extension

Let `L/ℚ` be a finite Galois extension containing `n` distinct elements `βᵢ` permuted by
`Gal(L/ℚ)` through a surjection `π : Gal(L/ℚ) →* Sₙ`, and let `sᵢ ∈ L` be square roots of
`δᵢ = βᵢ² - 4b`. Write `InE y` for "`y` is fixed by `ker π`" (i.e. `y ∈ ℚ(β₁, …, βₙ)`).

* `step_pairs`: if `∏_{i ∈ S} sᵢ` is fixed by `ker π` for some nonempty `S`, then either
  `D = ∏ᵢ sᵢ` is, or every `sᵢ sⱼ` is.
* `caseA`: if `w ≠ 0` is fixed by `ker π` and `w²` is rational, then `w` or `w · V` is rational,
  where `V` is the Vandermonde determinant of the `βᵢ` (so `V² · lc(g)^{2n-2} = disc g`).
* `caseB`: if every `sᵢ sⱼ` is fixed by `ker π` (and `n` is odd), there are square roots `tᵢ` of
  `δᵢ` and an element `z` with `z²` rational such that every `σ` fixing `z` sends `tᵢ` to
  `t_{π σ i}`.
-/

open Polynomial IntermediateField Module Finset

namespace BTwisted

set_option linter.unusedSectionVars false

section Sign

variable {L : Type*} [Field L] [CharZero L] [Algebra ℚ L]

/-- The sign by which `σ` acts on `w` (meaningful when `σ w = ± w`). -/
noncomputable def sgnOf (σ : L ≃ₐ[ℚ] L) (w : L) : ℤˣ := by
  classical exact if σ w = w then 1 else -1

lemma sgnOf_spec {σ : L ≃ₐ[ℚ] L} {w : L} (h : σ w = w ∨ σ w = -w) :
    σ w = ((sgnOf σ w : ℤ) : L) * w := by
  classical
  unfold sgnOf
  split_ifs with h1
  · simp [h1]
  · rcases h with h | h
    · exact absurd h h1
    · simp [h]

lemma sgnOf_eq_one {σ : L ≃ₐ[ℚ] L} {w : L} (h : σ w = w) : sgnOf σ w = 1 := by
  classical
  unfold sgnOf; simp [h]

lemma units_eq_of_mul {u v : ℤˣ} {w : L} (hw : w ≠ 0)
    (h : ((u : ℤ) : L) * w = ((v : ℤ) : L) * w) : u = v := by
  have h1 := mul_right_cancel₀ hw h
  have h2 : (u : ℤ) = v := by exact_mod_cast h1
  exact Units.ext h2

lemma sq_eq_sq_or {x y : L} (h : x ^ 2 = y ^ 2) : x = y ∨ x = -y :=
  sq_eq_sq_iff_eq_or_eq_neg.1 h

lemma sgnOf_mul {σ τ : L ≃ₐ[ℚ] L} {w : L} (hw : w ≠ 0) (hσ : σ w = w ∨ σ w = -w)
    (hτ : τ w = w ∨ τ w = -w) (hστ : (σ * τ) w = w ∨ (σ * τ) w = -w) :
    sgnOf (σ * τ) w = sgnOf σ w * sgnOf τ w := by
  apply units_eq_of_mul hw
  rw [← sgnOf_spec hστ, AlgEquiv.mul_apply, sgnOf_spec hτ, map_mul, map_intCast, sgnOf_spec hσ]
  push_cast; ring

/-- A character from an element on which every automorphism acts by `±1`. -/
noncomputable def signChar (w : L) (hw : w ≠ 0) (h : ∀ σ : L ≃ₐ[ℚ] L, σ w = w ∨ σ w = -w) :
    (L ≃ₐ[ℚ] L) →* ℤˣ where
  toFun σ := sgnOf σ w
  map_one' := sgnOf_eq_one rfl
  map_mul' σ τ := sgnOf_mul hw (h σ) (h τ) (h _)

lemma signChar_apply (w : L) (hw : w ≠ 0) (h : ∀ σ : L ≃ₐ[ℚ] L, σ w = w ∨ σ w = -w)
    (σ : L ≃ₐ[ℚ] L) : signChar w hw h σ = sgnOf σ w := rfl

/-- `σ w = ±w` when `w²` is fixed by `σ`. -/
lemma pm_of_sq_fixed {σ : L ≃ₐ[ℚ] L} {w : L} (h : σ (w ^ 2) = w ^ 2) : σ w = w ∨ σ w = -w :=
  sq_eq_sq_or (by rw [← map_pow, h])

end Sign

section Abstract

variable {L : Type*} [Field L] [CharZero L] [Algebra ℚ L] [FiniteDimensional ℚ L] [IsGalois ℚ L]
variable {n : ℕ} (π : (L ≃ₐ[ℚ] L) →* Equiv.Perm (Fin n))

/-- `y` is fixed by the kernel of `π`. -/
def InE (y : L) : Prop := ∀ κ : L ≃ₐ[ℚ] L, π κ = 1 → κ y = y

variable {π}

lemma InE.mul {x y : L} (hx : InE π x) (hy : InE π y) : InE π (x * y) := fun κ hκ => by
  rw [map_mul, hx κ hκ, hy κ hκ]

lemma InE.div {x y : L} (hx : InE π x) (hy : InE π y) : InE π (x / y) := fun κ hκ => by
  rw [map_div₀, hx κ hκ, hy κ hκ]

lemma InE.neg {x : L} (hx : InE π x) : InE π (-x) := fun κ hκ => by
  rw [map_neg, hx κ hκ]

lemma InE.of_neg {x : L} (hx : InE π (-x)) : InE π x := by
  simpa using hx.neg

lemma InE.pow {x : L} (hx : InE π x) (k : ℕ) : InE π (x ^ k) := fun κ hκ => by
  rw [map_pow, hx κ hκ]

lemma InE.prod {ι : Type*} (S : Finset ι) {f : ι → L} (hf : ∀ i ∈ S, InE π (f i)) :
    InE π (∏ i ∈ S, f i) := fun κ hκ => by
  rw [map_prod]
  exact Finset.prod_congr rfl fun i hi => hf i hi κ hκ

lemma InE.map (σ : L ≃ₐ[ℚ] L) {y : L} (hy : InE π y) : InE π (σ y) := fun κ hκ => by
  have h1 : π (σ⁻¹ * κ * σ) = 1 := by simp [hκ]
  have h2 := hy _ h1
  calc κ (σ y) = σ ((σ⁻¹ * κ * σ) y) := by
        rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, AlgEquiv.aut_inv, AlgEquiv.apply_symm_apply]
    _ = σ y := by rw [h2]

variable (β : Fin n → L) (b : ℤ)

/-- `δᵢ = βᵢ² - 4b`. -/
def dl (i : Fin n) : L := β i ^ 2 - 4 * b

variable {β b}
variable (hβ : ∀ σ i, σ (β i) = β (π σ i))
include hβ

lemma map_dl (σ : L ≃ₐ[ℚ] L) (i : Fin n) : σ (dl β b i) = dl β b (π σ i) := by
  simp [dl, hβ, map_ofNat]

lemma InE_dl (i : Fin n) : InE π (dl β b i) := fun κ hκ => by
  rw [map_dl hβ, hκ]; rfl

lemma map_prod_dl (σ : L ≃ₐ[ℚ] L) : σ (∏ i, dl β b i) = ∏ i, dl β b i := by
  rw [map_prod]
  simp_rw [map_dl hβ]
  exact Equiv.prod_comp (π σ) _

variable {s : Fin n → L} (hs : ∀ i, s i ^ 2 = dl β b i)
include hs

lemma map_s (σ : L ≃ₐ[ℚ] L) (i : Fin n) : σ (s i) = s (π σ i) ∨ σ (s i) = -s (π σ i) :=
  sq_eq_sq_or (by rw [← map_pow, hs, hs, map_dl hβ])

lemma map_prod_s (σ : L ≃ₐ[ℚ] L) (S : Finset (Fin n)) :
    σ (∏ i ∈ S, s i) = ∏ i ∈ S, s (π σ i) ∨ σ (∏ i ∈ S, s i) = -∏ i ∈ S, s (π σ i) := by
  apply sq_eq_sq_or
  rw [← map_pow, ← Finset.prod_pow, ← Finset.prod_pow, map_prod]
  apply Finset.prod_congr rfl
  intro i _
  rw [hs, hs, map_dl hβ]

lemma InE_of_map_prod (σ : L ≃ₐ[ℚ] L) (S : Finset (Fin n)) (h : InE π (∏ i ∈ S, s i)) :
    InE π (∏ i ∈ S, s (π σ i)) := by
  rcases map_prod_s hβ hs σ S with e | e
  · rw [← e]; exact h.map σ
  · apply InE.of_neg; rw [← e]; exact h.map σ

variable (hs0 : ∀ i, s i ≠ 0)
include hs0

lemma dl_ne_zero (i : Fin n) : dl β b i ≠ 0 := by
  rw [← hs]; exact pow_ne_zero 2 (hs0 i)

omit hs0 in
lemma InE_pair_of_swap {i j : Fin n} (hij : i ≠ j) (k l : Fin n) (hkl : k ≠ l)
    (hπ : Function.Surjective π) (h : InE π (s i * s j)) : InE π (s k * s l) := by
  classical
  set j' := Equiv.swap i k j
  set p : Equiv.Perm (Fin n) := Equiv.swap j' l * Equiv.swap i k
  have hj'k : k ≠ j' := by
    intro e
    apply hij
    have : Equiv.swap i k j = k := e.symm
    rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_right] at this
    exact this.symm
  have hpi : p i = k := by
    simp only [p, Equiv.Perm.mul_apply, Equiv.swap_apply_left]
    exact Equiv.swap_apply_of_ne_of_ne hj'k hkl
  have hpj : p j = l := by
    simp only [p, Equiv.Perm.mul_apply]
    exact Equiv.swap_apply_left _ _
  obtain ⟨σ, hσ⟩ := hπ p
  have := InE_of_map_prod hβ hs σ {i, j} (by rwa [Finset.prod_pair hij])
  rwa [Finset.prod_pair hij, hσ, hpi, hpj] at this

lemma step_pairs (hπ : Function.Surjective π) (S : Finset (Fin n)) (hS : S.Nonempty)
    (hSE : InE π (∏ i ∈ S, s i)) :
    InE π (∏ i, s i) ∨ ∀ i j, InE π (s i * s j) := by
  classical
  by_cases hSu : S = univ
  · exact Or.inl (hSu ▸ hSE)
  right
  obtain ⟨i, hi⟩ := hS
  obtain ⟨j, hj⟩ : ∃ j, j ∉ S := by
    by_contra h; push Not at h; exact hSu (Finset.eq_univ_of_forall h)
  have hij : i ≠ j := fun e => hj (e ▸ hi)
  obtain ⟨σ, hσ⟩ := hπ (Equiv.swap i j)
  have h1 := InE_of_map_prod hβ hs σ S hSE
  rw [hσ] at h1
  have hprod : (∏ k ∈ S, s k) * ∏ k ∈ S, s (Equiv.swap i j k) =
      (s i * s j) * ∏ k ∈ S.erase i, dl β b k := by
    rw [← Finset.prod_mul_distrib, ← Finset.mul_prod_erase S _ hi, Equiv.swap_apply_left]
    congr 1
    apply Finset.prod_congr rfl
    intro k hk
    have hki : k ≠ i := Finset.ne_of_mem_erase hk
    have hkj : k ≠ j := fun e => hj (e ▸ Finset.mem_of_mem_erase hk)
    rw [Equiv.swap_apply_of_ne_of_ne hki hkj, ← hs, sq]
  have hpair : InE π (s i * s j) := by
    have hD : InE π (∏ k ∈ S.erase i, dl β b k) := InE.prod _ fun k _ => InE_dl hβ k
    have hD0 : ∏ k ∈ S.erase i, dl β b k ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun k _ => dl_ne_zero hβ hs hs0 k
    have e : s i * s j = ((∏ k ∈ S, s k) * ∏ k ∈ S, s (Equiv.swap i j k)) /
        ∏ k ∈ S.erase i, dl β b k := by
      rw [hprod, mul_div_assoc, div_self hD0, mul_one]
    rw [e]
    exact (hSE.mul h1).div hD
  intro k l
  by_cases hkl : k = l
  · subst hkl
    rw [← sq, hs]; exact InE_dl hβ k
  · exact InE_pair_of_swap hβ hs hij k l hkl hπ hpair

/-- If every `sᵢ sⱼ` is fixed by `ker π` and `n` is even, so is `D = ∏ sᵢ`. -/
lemma InE_prod_of_pairs_even (heven : Even n) (h : ∀ i j, InE π (s i * s j)) :
    InE π (∏ i, s i) := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; intro κ _; simp
  set i₀ : Fin n := ⟨0, hn⟩
  obtain ⟨m, hm⟩ := heven
  have hpow : s i₀ ^ n = dl β b i₀ ^ m := by rw [← hs, ← pow_mul, hm]; ring_nf
  have e : ∏ i, s i = (∏ i, (s i₀ * s i)) / dl β b i₀ ^ m := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hpow,
      mul_div_cancel_left₀ _ (pow_ne_zero _ (dl_ne_zero hβ hs hs0 i₀))]
  rw [e]
  exact (InE.prod _ fun i _ => h i₀ i).div ((InE_dl hβ i₀).pow m)

/-- For odd `n`: `q = ∏_{i ≠ i₀} sᵢ` is fixed by `ker π`. -/
lemma InE_prod_erase_of_pairs_odd (hodd : Odd n) (h : ∀ i j, InE π (s i * s j)) (i₀ : Fin n) :
    InE π (∏ i ∈ univ.erase i₀, s i) := by
  obtain ⟨m, hm⟩ := hodd
  have hcard : (univ.erase i₀).card = 2 * m := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; omega
  have hpow : s i₀ ^ (2 * m) = dl β b i₀ ^ m := by rw [← hs, ← pow_mul]
  have e : ∏ i ∈ univ.erase i₀, s i = (∏ i ∈ univ.erase i₀, (s i₀ * s i)) / dl β b i₀ ^ m := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, hcard, hpow,
      mul_div_cancel_left₀ _ (pow_ne_zero _ (dl_ne_zero hβ hs hs0 i₀))]
  rw [e]
  exact (InE.prod _ fun i _ => h i₀ i).div ((InE_dl hβ i₀).pow m)

end Abstract

section Vandermonde

variable {L : Type*} [Field L] [CharZero L] [Algebra ℚ L]
variable {n : ℕ} {π : (L ≃ₐ[ℚ] L) →* Equiv.Perm (Fin n)} {β : Fin n → L}

/-- `σ V = sign(π σ) V`. -/
lemma map_vandermonde (hβ : ∀ σ i, σ (β i) = β (π σ i)) (σ : L ≃ₐ[ℚ] L) :
    σ (Matrix.vandermonde β).det =
      ((Equiv.Perm.sign (π σ) : ℤ) : L) * (Matrix.vandermonde β).det := by
  rw [AlgEquiv.map_det, ← det_vandermonde_comp_perm]
  congr 1
  ext i j
  simp [Matrix.vandermonde, hβ]

lemma vandermonde_ne_zero (hinj : Function.Injective β) : (Matrix.vandermonde β).det ≠ 0 :=
  Matrix.det_vandermonde_ne_zero_iff.2 hinj

end Vandermonde

section Cases

variable {L : Type*} [Field L] [CharZero L] [Algebra ℚ L] [FiniteDimensional ℚ L] [IsGalois ℚ L]
variable {n : ℕ} {π : (L ≃ₐ[ℚ] L) →* Equiv.Perm (Fin n)} {β : Fin n → L}

/-- **Case A** (`G_f ⊆ G₁` or `G₂`). -/
lemma caseA (hβ : ∀ σ i, σ (β i) = β (π σ i)) (hπ : Function.Surjective π) {w : L} (hw : w ≠ 0)
    (hwE : InE π w) (hw2 : w ^ 2 ∈ (⊥ : IntermediateField ℚ L)) :
    w ∈ (⊥ : IntermediateField ℚ L) ∨
      w * (Matrix.vandermonde β).det ∈ (⊥ : IntermediateField ℚ L) := by
  have hpm : ∀ σ : L ≃ₐ[ℚ] L, σ w = w ∨ σ w = -w := fun σ =>
    pm_of_sq_fixed ((IsGalois.mem_bot_iff_fixed _).1 hw2 σ)
  rcases char_dichotomy π hπ (signChar w hw hpm) (fun κ hκ => sgnOf_eq_one (hwE κ hκ)) with h | h
  · left
    rw [IsGalois.mem_bot_iff_fixed]
    intro σ
    rw [sgnOf_spec (hpm σ), ← signChar_apply w hw hpm, h σ]; simp
  · right
    rw [IsGalois.mem_bot_iff_fixed]
    intro σ
    rw [map_mul, sgnOf_spec (hpm σ), ← signChar_apply w hw hpm, h σ, map_vandermonde hβ]
    have hsq : ((Equiv.Perm.sign (π σ) : ℤ) : L) * ((Equiv.Perm.sign (π σ) : ℤ) : L) = 1 := by
      rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]; simp
    calc _ = (((Equiv.Perm.sign (π σ) : ℤ) : L) * ((Equiv.Perm.sign (π σ) : ℤ) : L)) *
          (w * (Matrix.vandermonde β).det) := by ring
      _ = _ := by rw [hsq, one_mul]

/-- **Case B** (`G_f ⊆ G₃`): from the pair condition, a coherent choice of square roots. -/
lemma caseB (hβ : ∀ σ i, σ (β i) = β (π σ i)) (hinj : Function.Injective β)
    (hπ : Function.Surjective π) {b : ℤ} {s : Fin n → L} (hs : ∀ i, s i ^ 2 = dl β b i)
    (hs0 : ∀ i, s i ≠ 0) (i₀ : Fin n) (hq : InE π (∏ i ∈ univ.erase i₀, s i)) :
    ∃ t : Fin n → L, (∀ i, t i ^ 2 = dl β b i) ∧ ∃ z : L, z ^ 2 ∈ (⊥ : IntermediateField ℚ L) ∧
      ∀ σ : L ≃ₐ[ℚ] L, σ z = z → ∀ i, σ (t i) = t (π σ i) := by
  classical
  set D := ∏ i, s i with hDdef
  set q := ∏ i ∈ univ.erase i₀, s i with hqdef
  set P := ∏ i, dl β b i with hPdef
  have hdl0 := dl_ne_zero hβ hs hs0
  have hP0 : P ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hdl0 i
  have hD2 : D ^ 2 = P := by rw [hDdef, ← Finset.prod_pow]; exact Finset.prod_congr rfl fun i _ => hs i
  have hDq : D = s i₀ * q := (Finset.mul_prod_erase _ _ (Finset.mem_univ i₀)).symm
  have hq0 : q ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hs0 i
  have hq2 : q ^ 2 = P / dl β b i₀ := by
    rw [← hD2, hDq, mul_pow, hs, mul_div_cancel_left₀ _ (hdl0 i₀)]
  have hfixP : ∀ σ : L ≃ₐ[ℚ] L, σ P = P := map_prod_dl hβ
  -- the stabilizer character on `q`
  have hpmq : ∀ σ : L ≃ₐ[ℚ] L, π σ i₀ = i₀ → σ q = q ∨ σ q = -q := by
    intro σ hσ
    apply pm_of_sq_fixed
    rw [hq2, map_div₀, hfixP, map_dl hβ, hσ]
  have hdich := stab_char_dichotomy π hπ i₀ (fun σ => sgnOf σ q)
    (fun σ τ hσ hτ => sgnOf_mul hq0 (hpmq σ hσ) (hpmq τ hτ)
      (hpmq _ (by rw [map_mul, Equiv.Perm.mul_apply, hτ, hσ])))
    (fun σ hσ => sgnOf_eq_one (hq σ hσ))
  -- the correcting factor `u`
  obtain ⟨u, hu0, hu2, hr⟩ : ∃ u : L, u ≠ 0 ∧ (∀ σ : L ≃ₐ[ℚ] L, σ (u ^ 2) = u ^ 2) ∧
      ∀ σ : L ≃ₐ[ℚ] L, π σ i₀ = i₀ → σ (q / u) = q / u := by
    rcases hdich with h | h
    · refine ⟨1, one_ne_zero, fun σ => by simp, fun σ hσ => ?_⟩
      rw [div_one, sgnOf_spec (hpmq σ hσ), h σ hσ]; simp
    · set V := (Matrix.vandermonde β).det
      have hV0 : V ≠ 0 := vandermonde_ne_zero hinj
      have hsq : ∀ σ : L ≃ₐ[ℚ] L,
          ((Equiv.Perm.sign (π σ) : ℤ) : L) * ((Equiv.Perm.sign (π σ) : ℤ) : L) = 1 := by
        intro σ
        rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]; simp
      refine ⟨V, hV0, fun σ => ?_, fun σ hσ => ?_⟩
      · rw [map_pow, map_vandermonde hβ, mul_pow, sq ((Equiv.Perm.sign (π σ) : ℤ) : L), hsq,
          one_mul]
      · rw [map_div₀, sgnOf_spec (hpmq σ hσ), h σ hσ, map_vandermonde hβ,
          mul_div_mul_left _ _ (by intro h0; simpa [h0] using hsq σ)]
  set r := q / u with hrdef
  have hr0 : r ≠ 0 := div_ne_zero hq0 hu0
  -- transport `r` to every index
  have hρ : ∀ i : Fin n, ∃ ρ : L ≃ₐ[ℚ] L, π ρ i₀ = i := fun i => by
    obtain ⟨ρ, hρ⟩ := hπ (Equiv.swap i₀ i)
    exact ⟨ρ, by rw [hρ, Equiv.swap_apply_left]⟩
  choose ρ hρ using hρ
  set w : Fin n → L := fun i => ρ i r with hwdef
  have hw : ∀ σ i, σ (w i) = w (π σ i) := by
    intro σ i
    set τ := (ρ (π σ i))⁻¹ * σ * ρ i
    have hτ : π τ i₀ = i₀ := by
      simp only [τ, map_mul, map_inv, Equiv.Perm.mul_apply, hρ]
      exact (Equiv.Perm.inv_eq_iff_eq).2 (hρ _).symm
    have h1 := hr τ hτ
    have h2 : ρ (π σ i) (τ r) = σ (ρ i r) := by
      simp only [τ, AlgEquiv.mul_apply, AlgEquiv.aut_inv, AlgEquiv.apply_symm_apply]
    rw [hwdef]; simp only
    rw [← h2, h1]
  have hw0 : ∀ i, w i ≠ 0 := fun i => by
    rw [hwdef]; simp only; exact (_root_.map_ne_zero _).2 hr0
  have hw2 : ∀ i, u ^ 2 * w i ^ 2 = P / dl β b i := by
    intro i
    have : w i ^ 2 = ρ i (r ^ 2) := by rw [hwdef, map_pow]
    rw [this, hrdef, div_pow, map_div₀, hu2, hq2, map_div₀, hfixP, map_dl hβ, hρ]
    field_simp
  -- the coherent square roots
  refine ⟨fun i => D * u / (u ^ 2 * w i), fun i => ?_, D * u, ?_, ?_⟩
  · have h1 : u ^ 2 * w i ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero _ hu0) (pow_ne_zero _ (hw0 i))
    calc (D * u / (u ^ 2 * w i)) ^ 2 = D ^ 2 / (u ^ 2 * w i ^ 2) := by
          field_simp
      _ = dl β b i := by rw [hw2, hD2]; field_simp [hP0, hdl0 i]
  · rw [IsGalois.mem_bot_iff_fixed]
    intro σ
    rw [mul_pow, map_mul, hD2, hfixP, hu2]
  · intro σ hσ i
    simp only
    rw [map_div₀, hσ, map_mul, hu2, hw]

end Cases

end BTwisted
