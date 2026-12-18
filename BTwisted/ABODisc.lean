import Mathlib

/-!
# The discriminant in terms of roots

If `g ∈ ℤ[X]` has degree `n ≥ 1` and splits over a field `L` of characteristic `0` as
`lc(g) ∏ᵢ (X - βᵢ)`, then `disc g = lc(g)^{2n-2} V²` with `V = ∏_{i<j} (βⱼ - βᵢ)` the Vandermonde
determinant; and `V` changes by `sign p` when the roots are permuted by `p`.
-/

open Polynomial Finset

namespace BTwisted

/-- `V(v ∘ p) = sign p · V(v)`. -/
lemma det_vandermonde_comp_perm {R : Type*} [CommRing R] {n : ℕ} (v : Fin n → R)
    (p : Equiv.Perm (Fin n)) :
    (Matrix.vandermonde (v ∘ p)).det = (Equiv.Perm.sign p : ℤ) * (Matrix.vandermonde v).det := by
  rw [← Matrix.det_permute]
  congr 1

/-- `∑_{i < n} #{j : i < j} = n(n-1)/2`. -/
lemma sum_card_Ioi (n : ℕ) : ∑ i : Fin n, (Ioi i).card = n * (n - 1) / 2 := by
  simp only [Fin.card_Ioi]
  rw [Fin.sum_univ_eq_sum_range (fun i => n - 1 - i) n, ← Finset.sum_range_id]
  exact Finset.sum_range_reflect (fun i => i) n

/-- `∏_{i ≠ j} (βᵢ - βⱼ) = (-1)^{n(n-1)/2} V²`. -/
lemma prod_offDiag_eq {R : Type*} [CommRing R] {n : ℕ} (β : Fin n → R) :
    ∏ i : Fin n, ∏ j ∈ univ.erase i, (β i - β j) =
      (-1) ^ (n * (n - 1) / 2) * (Matrix.vandermonde β).det ^ 2 := by
  rw [Matrix.det_vandermonde]
  have hsplit : ∀ i : Fin n, ∏ j ∈ univ.erase i, (β i - β j) =
      (∏ j ∈ Ioi i, (β i - β j)) * ∏ j ∈ Iio i, (β i - β j) := by
    intro i
    rw [← Finset.prod_union]
    · congr 1
      ext j; simp [ne_comm]
    · rw [Finset.disjoint_left]; intro j h1 h2; simp at h1 h2; exact absurd (h1.trans h2) (lt_irrefl _)
  simp_rw [hsplit]
  rw [Finset.prod_mul_distrib]
  have h1 : ∏ i : Fin n, ∏ j ∈ Ioi i, (β i - β j) =
      (-1) ^ (n * (n - 1) / 2) * ∏ i : Fin n, ∏ j ∈ Ioi i, (β j - β i) := by
    rw [← sum_card_Ioi, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    rw [Finset.pow_card_mul_prod]
    apply Finset.prod_congr rfl
    intro j _; ring
  have h2 : ∏ i : Fin n, ∏ j ∈ Iio i, (β i - β j) = ∏ i : Fin n, ∏ j ∈ Ioi i, (β j - β i) := by
    apply Finset.prod_comm'
    intro i j
    simp
  rw [h1, h2]; ring

/-- **Discriminant via roots.** -/
lemma discr_eq_lc_pow_mul_vandermonde_sq {L : Type*} [Field L] [CharZero L] {n : ℕ} (hn : 1 ≤ n)
    {g : ℤ[X]} (hg : g.natDegree = n) (β : Fin n → L) (hβ : Function.Injective β)
    (hfac : g.map (Int.castRingHom L) = C (g.leadingCoeff : L) * ∏ i, (X - C (β i))) :
    (g.discr : L) = (g.leadingCoeff : L) ^ (2 * n - 2) * (Matrix.vandermonde β).det ^ 2 := by
  classical
  set φ := Int.castRingHom L
  set gL := g.map φ with hgL
  have hinj : Function.Injective φ := RingHom.injective_int φ
  have hgL_deg : gL.natDegree = n := by rw [hgL, natDegree_map_eq_of_injective hinj, hg]
  have hlc : (g.leadingCoeff : L) ≠ 0 := by
    have : g.leadingCoeff ≠ 0 := by
      rw [Ne, leadingCoeff_eq_zero]; rintro rfl; simp at hg; omega
    exact_mod_cast this
  set S : Multiset L := (univ : Finset (Fin n)).val.map β with hS
  have hprod : ∏ i, (X - C (β i)) = (S.map fun a => X - C a).prod := by
    rw [hS, Multiset.map_map]; rfl
  have hroots : gL.roots = S := by
    rw [hfac, roots_C_mul _ hlc, hprod, roots_multiset_prod_X_sub_C]
  have hsplit : gL.Splits := by
    rw [splits_iff_card_roots, hroots, hgL_deg, hS, Multiset.card_map]; simp
  -- the resultant, two ways
  have hres := resultant_deriv (f := g) (by rw [degree_eq_natDegree (by rintro rfl; simp at hg; omega), hg]; exact_mod_cast hn)
  have hmap := congrArg φ hres
  rw [← resultant_map_map, ← derivative_map, hg] at hmap
  have hev := resultant_eq_prod_eval gL (derivative gL) (n - 1)
    (natDegree_derivative_le gL |>.trans (by rw [hgL_deg])) hsplit
  rw [hgL_deg] at hev
  rw [hev, leadingCoeff_map_of_injective hinj, hroots] at hmap
  have hder : ∀ i, eval (β i) (derivative gL) =
      (g.leadingCoeff : L) * ∏ j ∈ univ.erase i, (β i - β j) := by
    intro i
    have hmem : β i ∈ S := Multiset.mem_map_of_mem _ (Finset.mem_univ_val i)
    rw [hfac, hprod, derivative_C_mul, eval_mul, eval_C,
      eval_multiset_prod_X_sub_C_derivative hmem, hS, ← Multiset.map_erase β hβ,
      Multiset.map_map, Finset.prod_eq_multiset_prod, Finset.erase_val,
      Finset.univ.nodup.erase_eq_filter]
    rfl
  have hP : (S.map fun x => eval x (derivative gL)).prod =
      (g.leadingCoeff : L) ^ n * ((-1) ^ (n * (n - 1) / 2) * (Matrix.vandermonde β).det ^ 2) := by
    rw [hS, Multiset.map_map, ← prod_offDiag_eq]
    have : ((univ : Finset (Fin n)).val.map ((fun x => eval x (derivative gL)) ∘ β)).prod =
        ∏ i, eval (β i) (derivative gL) := rfl
    rw [this]
    simp_rw [hder]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hP] at hmap
  simp only [map_mul, map_pow, map_neg, map_one, eq_intCast, φ] at hmap
  set c : L := (g.leadingCoeff : L)
  set N := n * (n - 1) / 2
  have hsgn : ((-1 : L) ^ N) ≠ 0 := pow_ne_zero _ (by norm_num)
  have e : (2 * n - 2) + 1 = (n - 1) + n := by omega
  apply mul_left_cancel₀ (mul_ne_zero hsgn hlc)
  calc (-1) ^ N * c * (g.discr : L) = c ^ (n - 1) * (c ^ n * ((-1) ^ N * (Matrix.vandermonde β).det ^ 2)) := hmap.symm
    _ = (-1) ^ N * c * (c ^ (2 * n - 2) * (Matrix.vandermonde β).det ^ 2) := by
      rw [show (-1 : L) ^ N * c * (c ^ (2 * n - 2) * (Matrix.vandermonde β).det ^ 2) =
        (-1) ^ N * c ^ ((2 * n - 2) + 1) * (Matrix.vandermonde β).det ^ 2 by ring, e, pow_add]
      ring

end BTwisted
