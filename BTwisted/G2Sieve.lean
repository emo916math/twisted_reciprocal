import BTwisted.G2Local
import BTwisted.G2Dual

/-!
# The sieve for a fixed choice of local weights

Given local weights `w_p` on `𝔽_p^m` with Fourier bounds
`|ŵ_p(y)| ≤ C p^{-t_p} (1[y ⊥ U_p] + p^{-1/2})`, and additive maps `Φ_p` (a change of
coordinates, applied to the weights by pushing forward), we bound the number of integer points
in a box at which every pushed-forward weight is `≥ 1`. The result is a sum over the subsets
`ℓ ⊆ P` (primes where the main term `1[y ⊥ U_p]` is taken) of dual sums over the frequencies
satisfying the corresponding orthogonality conditions.
-/

open Finset Classical

namespace BTwisted

section Push

variable {N : ℕ} [NeZero N] {m : ℕ}

/-- The adjoint of an additive map with respect to `dotZ`. -/
def adjv (Φ : (Fin m → ZMod N) →+ (Fin m → ZMod N)) (h : Fin m → ZMod N) : Fin m → ZMod N :=
  fun j => dotZ (Φ (Pi.single j 1)) h

lemma dotZ_sum_left {ι : Type*} (s : Finset ι) (x : ι → Fin m → ZMod N) (h : Fin m → ZMod N) :
    dotZ (∑ k ∈ s, x k) h = ∑ k ∈ s, dotZ (x k) h := by
  simp only [dotZ, Finset.sum_apply, Finset.sum_mul]
  exact Finset.sum_comm

lemma dotZ_nsmul (n : ℕ) (x h : Fin m → ZMod N) : dotZ (n • x) h = n * dotZ x h := by
  simp [dotZ, Finset.mul_sum, mul_assoc]

lemma dotZ_map_eq (Φ : (Fin m → ZMod N) →+ (Fin m → ZMod N)) (v h : Fin m → ZMod N) :
    dotZ (Φ v) h = dotZ v (adjv Φ h) := by
  have hv : v = ∑ j, (v j).val • (Pi.single j 1 : Fin m → ZMod N) := by
    funext i
    rw [Finset.sum_apply, Finset.sum_eq_single i (fun j _ hj => by
      simp [Pi.single_apply, Ne.symm hj]) (by simp)]
    simp only [Pi.smul_apply, Pi.single_eq_same, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
  conv_lhs => rw [hv]
  rw [map_sum, dotZ_sum_left]
  simp only [map_nsmul, dotZ_nsmul, ZMod.natCast_zmod_val]
  rfl

/-- The pushforward of a weight along `Φ`: `(Φ_* w)(y) = ∑_{Φ v = y} w(v)`. -/
noncomputable def pushW (Φ : (Fin m → ZMod N) →+ (Fin m → ZMod N)) (w : (Fin m → ZMod N) → ℝ)
    (y : Fin m → ZMod N) : ℝ :=
  ∑ v ∈ univ.filter (fun v => Φ v = y), w v

lemma pushW_nonneg (Φ : (Fin m → ZMod N) →+ (Fin m → ZMod N)) {w : (Fin m → ZMod N) → ℝ}
    (hw : ∀ v, 0 ≤ w v) (y : Fin m → ZMod N) : 0 ≤ pushW Φ w y :=
  sum_nonneg fun v _ => hw v

lemma le_pushW (Φ : (Fin m → ZMod N) →+ (Fin m → ZMod N)) {w : (Fin m → ZMod N) → ℝ}
    (hw : ∀ v, 0 ≤ w v) (v : Fin m → ZMod N) : w v ≤ pushW Φ w (Φ v) :=
  single_le_sum (f := w) (fun v _ => hw v) (by simp)

/-- `\widehat{Φ_* w}(h) = ŵ(Φᵀ h)`. -/
theorem fhat_pushW (Φ : (Fin m → ZMod N) →+ (Fin m → ZMod N)) (w : (Fin m → ZMod N) → ℝ)
    (h : Fin m → ZMod N) :
    fhat (fun y => (pushW Φ w y : ℂ)) h = fhat (fun v => (w v : ℂ)) (adjv Φ h) := by
  classical
  unfold fhat pushW
  congr 1
  push_cast
  simp_rw [Finset.sum_mul]
  have : ∀ y, ∑ v ∈ univ.filter (fun v => Φ v = y),
      (w v : ℂ) * ZMod.stdAddChar (-(dotZ y h)) =
      ∑ v ∈ univ.filter (fun v => Φ v = y), (w v : ℂ) * ZMod.stdAddChar (-(dotZ (Φ v) h)) := by
    intro y
    apply sum_congr rfl
    intro v hv
    rw [(mem_filter.1 hv).2]
  simp_rw [this]
  rw [Finset.sum_fiberwise univ Φ (fun v => (w v : ℂ) * ZMod.stdAddChar (-(dotZ (Φ v) h)))]
  simp_rw [dotZ_map_eq Φ]

end Push

/-! ### The sieve for a fixed choice -/

section Choice

variable {m : ℕ}

/-- The dual sum for the subset `ℓ`: frequencies `h ∈ (ℤ/R)^m` with `Φ_pᵀ h ⊥ U_p` for `p ∈ ℓ`. -/
noncomputable def dualSum (R : ℕ) [NeZero R] (L : ℕ) (Φ : ∀ p : ℕ, (Fin m → ZMod p) →+ (Fin m → ZMod p))
    (U : ∀ p : ℕ, AddSubgroup (Fin m → ZMod p)) (ℓ : Finset ℕ) : ℝ :=
  ∑ h ∈ univ.filter (fun h : Fin m → ZMod R =>
      ∀ p ∈ ℓ, ∀ u ∈ U p, dotZ (Φ p u) (fun i => (ZMod.cast (h i) : ZMod p)) = 0),
    ∏ i, (1 / (1 + (2 * L : ℕ) * ((cabs (h i) : ℝ) / R)) ^ 2)

theorem sieve_choice (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (C : ℝ) (hC : 0 ≤ C) (t : ℕ → ℕ)
    (w : ∀ p : ℕ, (Fin m → ZMod p) → ℝ) (hw : ∀ p y, 0 ≤ w p y)
    (Φ : ∀ p : ℕ, (Fin m → ZMod p) →+ (Fin m → ZMod p))
    (U : ∀ p : ℕ, AddSubgroup (Fin m → ZMod p))
    (hB : ∀ p (hp : p ∈ P), haveI : NeZero p := ⟨(hP p hp).ne_zero⟩;
      ∀ y, ‖fhat (fun v => (w p v : ℂ)) y‖ ≤
        C * ((p : ℝ)⁻¹ ^ t p) * ((if ∀ u ∈ U p, dotZ u y = 0 then 1 else 0) +
          (p : ℝ) ^ (-(1 / 2 : ℝ))))
    (T : Finset (Fin m → ℤ)) (L : ℕ) (hT : ∀ x ∈ T, ∀ i, |x i| ≤ L)
    (hWT : ∀ x ∈ T, ∀ p ∈ P, ∃ v, Φ p v = (fun i => (x i : ZMod p)) ∧ 1 ≤ w p v)
    (R : ℕ) [NeZero R] (hR : R = ∏ p ∈ P, p) :
    (T.card : ℝ) * (L : ℝ) ^ m ≤ (16 * (L : ℝ) ^ 2) ^ m * C ^ P.card *
      (∏ p ∈ P, (p : ℝ)⁻¹ ^ t p) *
      ∑ ℓ ∈ P.powerset, (∏ p ∈ P \ ℓ, (p : ℝ) ^ (-(1 / 2 : ℝ))) * dualSum R L Φ U ℓ := by
  classical
  have hP0 : ∀ p ∈ P, p ≠ 0 := fun p hp => (hP p hp).ne_zero
  -- pushed-forward local weights
  let w' : ∀ p : ℕ, (Fin m → ZMod p) → ℝ := fun p y =>
    if hp : p = 0 then 0 else @pushW p ⟨hp⟩ m (Φ p) (w p) y
  have hw'0 : ∀ p y, 0 ≤ w' p y := by
    intro p y
    simp only [w']
    split_ifs with hp
    · exact le_refl _
    · exact @pushW_nonneg p ⟨hp⟩ m (Φ p) (w p) (hw p) y
  -- the local Fourier bounds
  let B : ∀ p : ℕ, (Fin m → ZMod p) → ℝ := fun p y =>
    C * ((p : ℝ)⁻¹ ^ t p) * ((if ∀ u ∈ U p, dotZ (Φ p u) y = 0 then 1 else 0) +
      (p : ℝ) ^ (-(1 / 2 : ℝ)))
  have hB' : ∀ p (hp : p ∈ P), haveI : NeZero p := ⟨hP0 p hp⟩;
      ∀ y, ‖fhat (N := p) (fun v => (w' p v : ℂ)) y‖ ≤ B p y := by
    intro p hp
    haveI : NeZero p := ⟨hP0 p hp⟩
    intro y
    have e : (fun v => (w' p v : ℂ)) = fun v => (pushW (Φ p) (w p) v : ℂ) := by
      funext v; simp only [w', dif_neg (hP0 p hp)]
    rw [e, fhat_pushW]
    refine (hB p hp _).trans (le_of_eq ?_)
    simp only [B, dotZ_map_eq]
  have hBu : ∀ p ∈ P, ∀ u : ZMod p, IsUnit u → ∀ y, B p (fun i => u * y i) = B p y := by
    intro p hp u hu y
    simp only [B]
    congr 3
    apply propext
    have hlin : ∀ x : Fin m → ZMod p, dotZ x (fun i => u * y i) = u * dotZ x y := by
      intro x; simp only [dotZ, Finset.mul_sum]; apply sum_congr rfl; intro i _; ring
    constructor
    · intro H x hx
      have := H x hx
      rw [hlin] at this
      exact (hu.mul_right_eq_zero).1 this
    · intro H x hx
      rw [hlin, H x hx, mul_zero]
  have hprod := fhat_prod_bound P hP (fun p y => (w' p y : ℂ)) B hB' hBu R hR
  -- the global weight
  let W : (Fin m → ZMod R) → ℝ := fun y => ∏ p ∈ P, w' p (fun i => ZMod.cast (y i))
  have hW0 : ∀ y, 0 ≤ W y := fun y => prod_nonneg fun p _ => hw'0 p _
  have hWT' : ∀ x ∈ T, 1 ≤ W (fun i => (x i : ZMod R)) := by
    intro x hx
    calc (1 : ℝ) = ∏ p ∈ P, (1 : ℝ) := by simp
      _ ≤ W (fun i => (x i : ZMod R)) := by
        apply Finset.prod_le_prod₀ (fun _ _ => zero_le_one)
        intro p hp
        haveI : NeZero p := ⟨hP0 p hp⟩
        have hdvd : p ∣ R := hR ▸ Finset.dvd_prod_of_mem _ hp
        have hc : (fun i => (ZMod.cast ((x i : ℤ) : ZMod R) : ZMod p)) = fun i => (x i : ZMod p) := by
          funext i; exact ZMod.cast_intCast hdvd (x i)
        obtain ⟨v, hv, hv1⟩ := hWT x hx p hp
        simp only [w', dif_neg (hP0 p hp)]
        rw [hc, ← hv]
        exact hv1.trans (le_pushW (Φ p) (hw p) v)
  have hsieve := sieve_bound W hW0 T L hT hWT'
  refine hsieve.trans ?_
  -- bound the Fourier transform of `W`
  have hWhat : ∀ h : Fin m → ZMod R, ‖fhat (fun y => (W y : ℂ)) h‖ ≤
      ∏ p ∈ P, B p (fun i => ZMod.cast (h i)) := by
    intro h
    have e : (fun y => (W y : ℂ)) = fun y => ∏ p ∈ P, (w' p (fun i => ZMod.cast (y i)) : ℂ) := by
      funext y; simp only [W]; push_cast; rfl
    rw [e]; exact hprod h
  set f : (Fin m → ZMod R) → ℝ := fun h =>
    ∏ i, (1 / (1 + (2 * L : ℕ) * ((cabs (h i) : ℝ) / R)) ^ 2) with hf
  have hf0 : ∀ h, 0 ≤ f h := fun h => prod_nonneg fun i _ => by positivity
  have hF : ∀ h : Fin m → ZMod R,
      ∏ i, (4 * ((2 * L : ℕ) : ℝ) ^ 2 / (1 + (2 * L : ℕ) * ((cabs (h i) : ℝ) / R)) ^ 2) =
        (16 * (L : ℝ) ^ 2) ^ m * f h := by
    intro h
    simp only [f]
    rw [show (16 * (L : ℝ) ^ 2) ^ m = ∏ _i : Fin m, (16 * (L : ℝ) ^ 2) by simp,
      ← Finset.prod_mul_distrib]
    apply prod_congr rfl; intro i _
    push_cast; ring
  -- expand the product of local bounds
  have hexp : ∀ h : Fin m → ZMod R, ∏ p ∈ P, B p (fun i => ZMod.cast (h i)) =
      C ^ P.card * (∏ p ∈ P, (p : ℝ)⁻¹ ^ t p) *
        ∑ ℓ ∈ P.powerset, (∏ p ∈ P \ ℓ, (p : ℝ) ^ (-(1 / 2 : ℝ))) *
          (if ∀ p ∈ ℓ, ∀ u ∈ U p, dotZ (Φ p u) (fun i => (ZMod.cast (h i) : ZMod p)) = 0
            then 1 else 0) := by
    intro h
    simp only [B]
    rw [Finset.prod_congr rfl (fun (p : ℕ) _ => mul_add (C * ((p : ℝ)⁻¹ ^ t p)) _ _), Finset.prod_add,
      Finset.mul_sum]
    apply sum_congr rfl
    intro ℓ hℓ
    have hsub := mem_powerset.1 hℓ
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_boole]
    have h1 : (∏ p ∈ ℓ, C * ((p : ℝ)⁻¹ ^ t p)) * ∏ p ∈ P \ ℓ, C * ((p : ℝ)⁻¹ ^ t p) =
        C ^ P.card * ∏ p ∈ P, (p : ℝ)⁻¹ ^ t p := by
      rw [← Finset.prod_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hsub,
        Finset.prod_mul_distrib, Finset.prod_const]
    rw [← h1]
    simp only [Finset.prod_mul_distrib]
    ring
  calc ∑ h, ‖fhat (fun y => (W y : ℂ)) h‖ *
        ∏ i, (4 * ((2 * L : ℕ) : ℝ) ^ 2 / (1 + (2 * L : ℕ) * ((cabs (h i) : ℝ) / R)) ^ 2)
      ≤ ∑ h, (∏ p ∈ P, B p (fun i => ZMod.cast (h i))) * ((16 * (L : ℝ) ^ 2) ^ m * f h) := by
        apply sum_le_sum; intro h _
        rw [hF]
        exact mul_le_mul_of_nonneg_right (hWhat h) (by have := hf0 h; positivity)
    _ = (16 * (L : ℝ) ^ 2) ^ m * C ^ P.card * (∏ p ∈ P, (p : ℝ)⁻¹ ^ t p) *
        ∑ ℓ ∈ P.powerset, (∏ p ∈ P \ ℓ, (p : ℝ) ^ (-(1 / 2 : ℝ))) * dualSum R L Φ U ℓ := by
        simp only [hexp, dualSum, Finset.sum_filter]
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        apply sum_congr rfl; intro ℓ _
        apply sum_congr rfl; intro h _
        split_ifs <;> simp only [hf] <;> ring

/-- The dual sum is bounded via the separation of the allowed frequencies. -/
theorem dualSum_le (R : ℕ) [NeZero R] (L : ℕ) (hL : 1 ≤ L)
    (Φ : ∀ p : ℕ, (Fin m → ZMod p) →+ (Fin m → ZMod p)) (U : ∀ p : ℕ, AddSubgroup (Fin m → ZMod p))
    (ℓ : Finset ℕ) (hℓ : ∀ p ∈ ℓ, p ∣ R) (s : Fin m → ℕ) (hs : ∀ i, 1 ≤ s i)
    (hsep : ∀ h : Fin m → ZMod R,
      (∀ p ∈ ℓ, ∀ u ∈ U p, dotZ (Φ p u) (fun i => (ZMod.cast (h i) : ZMod p)) = 0) →
      h ≠ 0 → ∃ i, s i ≤ cabs (h i)) :
    dualSum R L Φ U ℓ ≤ ∏ i, (4 + (R : ℝ) / (L * s i)) := by
  have hLR : (0 : ℝ) < L := by exact_mod_cast hL
  have hR : (0 : ℝ) < R := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne R)
  set ρ : ℝ := R / (2 * L)
  have hρ : 0 < ρ := by positivity
  have hterm : ∀ h : Fin m → ZMod R, ∏ i, (1 / (1 + (2 * L : ℕ) * ((cabs (h i) : ℝ) / R)) ^ 2) =
      ∏ i, (1 / (1 + (cabs (h i) : ℝ) / ρ) ^ 2) := by
    intro h; apply prod_congr rfl; intro i _
    congr 3
    simp only [ρ]; push_cast; field_simp
  unfold dualSum
  simp_rw [hterm]
  have hsub : ∀ x y : Fin m → ZMod R, ∀ p, p ∣ R →
      (fun i => (ZMod.cast ((x - y) i) : ZMod p)) =
        (fun i => (ZMod.cast (x i) : ZMod p)) - (fun i => (ZMod.cast (y i) : ZMod p)) := by
    intro x y p hp; funext i; simp only [Pi.sub_apply]; exact ZMod.cast_sub hp _ _
  have hdot_sub : ∀ {p : ℕ} (z a b : Fin m → ZMod p), dotZ z (a - b) = dotZ z a - dotZ z b := by
    intro p z a b; simp only [dotZ, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  refine (sep_sum_zmod _ hs hρ ?_).trans (le_of_eq ?_)
  · intro x hx y hy hne
    rw [mem_filter] at hx hy
    apply hsep (x - y)
    · intro p hp u hu
      rw [hsub x y p (hℓ p hp), hdot_sub, hx.2 p hp u hu, hy.2 p hp u hu, sub_zero]
    · exact sub_ne_zero.2 hne
  · apply prod_congr rfl; intro i _
    congr 1
    simp only [ρ]; field_simp

end Choice

end BTwisted
