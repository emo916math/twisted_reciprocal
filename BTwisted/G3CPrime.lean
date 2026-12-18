import BTwisted.G3Frame

/-!
# Section 5: the finitely many normalized values of `c'`
-/

open Polynomial NumberField

namespace BTwisted

variable {K : IntermediateField ℚ ℂ}

section Valid

variable (σ : K ≃ₐ[ℚ] K) (e₁ e₂ : K) (B : ℕ)

lemma latPt_add (z w : Fin 2 → ℤ) : latPt e₁ e₂ (z + w) = latPt e₁ e₂ z + latPt e₁ e₂ w := by
  simp [latPt]; ring

lemma latPt_sub (z w : Fin 2 → ℤ) : latPt e₁ e₂ (z - w) = latPt e₁ e₂ z - latPt e₁ e₂ w := by
  simp [latPt]; ring

lemma latPt_smul (a : ℤ) (z : Fin 2 → ℤ) : latPt e₁ e₂ (a • z) = (a : K) * latPt e₁ e₂ z := by
  simp [latPt]; ring

/-- `c' σΛ ⊆ Λ` and `B Λ ⊆ c' σΛ`. -/
def Valid (c' : K) : Prop :=
  (∀ z, ∃ w, c' * σ (latPt e₁ e₂ z) = latPt e₁ e₂ w) ∧
    (∀ z, ∃ w, (B : K) * latPt e₁ e₂ z = c' * σ (latPt e₁ e₂ w))

/-- The box `[0, B)²`. -/
def box : Finset (Fin 2 → ℤ) := Fintype.piFinset fun _ => Finset.Ico (0 : ℤ) B

lemma card_box : (box B).card = B ^ 2 := by
  simp [box, Fintype.card_piFinset]

open Classical in
/-- The trace of `c' σΛ` on the box. -/
noncomputable def sel (c' : K) : Finset (Fin 2 → ℤ) :=
  (box B).filter fun z => ∃ w, latPt e₁ e₂ z = c' * σ (latPt e₁ e₂ w)

lemma sel_sub {c' c'' : K} (hB : 0 < B) (h' : Valid σ e₁ e₂ B c') (h'' : Valid σ e₁ e₂ B c'')
    (hS : sel σ e₁ e₂ B c' = sel σ e₁ e₂ B c'') (w : Fin 2 → ℤ) :
    ∃ w', c' * σ (latPt e₁ e₂ w) = c'' * σ (latPt e₁ e₂ w') := by
  classical
  obtain ⟨z, hz⟩ := h'.1 w
  set z' : Fin 2 → ℤ := fun i => z i % B
  set q : Fin 2 → ℤ := fun i => z i / B
  have hzq : z = z' + (B : ℤ) • q := by
    funext i; simp only [z', q, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact (Int.emod_add_mul_ediv (z i) B).symm
  have hlat : latPt e₁ e₂ z = latPt e₁ e₂ z' + (B : K) * latPt e₁ e₂ q := by
    rw [hzq, latPt_add, latPt_smul]; push_cast; ring
  obtain ⟨w₂, hw₂⟩ := h'.2 q
  have hz'mem : z' ∈ sel σ e₁ e₂ B c' := by
    simp only [sel, Finset.mem_filter, box, Fintype.mem_piFinset, Finset.mem_Ico]
    refine ⟨fun i => ⟨Int.emod_nonneg _ (by exact_mod_cast hB.ne'),
      Int.emod_lt_of_pos _ (by exact_mod_cast hB)⟩, w - w₂, ?_⟩
    rw [latPt_sub, map_sub, mul_sub, ← hw₂, hz, hlat]; ring
  rw [hS] at hz'mem
  obtain ⟨v, hv⟩ := (Finset.mem_filter.1 hz'mem).2
  obtain ⟨w₃, hw₃⟩ := h''.2 q
  refine ⟨v + w₃, ?_⟩
  rw [hz, hlat, hv, hw₃, latPt_add, map_add]; ring

lemma ne_zero_of_valid {c' : K} (hB : 0 < B) (he : e₁ ≠ 0) (h : Valid σ e₁ e₂ B c') : c' ≠ 0 := by
  rintro rfl
  obtain ⟨w, hw⟩ := h.2 ![1, 0]
  simp [latPt] at hw
  rcases hw with hw | hw
  · exact absurd hw (by exact_mod_cast hB.ne')
  · exact he hw

lemma integral_of_sel {c' c'' : K} (hB : 0 < B) (he : e₁ ≠ 0) (h' : Valid σ e₁ e₂ B c')
    (h'' : Valid σ e₁ e₂ B c'') (hS : sel σ e₁ e₂ B c' = sel σ e₁ e₂ B c'') :
    IsIntegral ℤ (c' / c'') := by
  have hc'' := ne_zero_of_valid σ e₁ e₂ B hB he h''
  set N : Submodule ℤ K := Submodule.span ℤ {c'' * σ e₁, c'' * σ e₂}
  have hmem : ∀ x, x ∈ N ↔ ∃ w, x = c'' * σ (latPt e₁ e₂ w) := by
    intro x
    rw [Submodule.mem_span_pair]
    constructor
    · rintro ⟨a, b, rfl⟩
      exact ⟨![a, b], by simp [latPt, zsmul_eq_mul]; ring⟩
    · rintro ⟨w, rfl⟩
      exact ⟨w 0, w 1, by simp [latPt, zsmul_eq_mul]; ring⟩
  refine isIntegral_of_smul_mem_submodule N ?_ (Submodule.fg_span (Set.toFinite _)) _ ?_
  · intro hN
    have : c'' * σ e₁ ∈ N := Submodule.subset_span (by simp)
    rw [hN, Submodule.mem_bot] at this
    exact mul_ne_zero hc'' (by rwa [_root_.map_ne_zero]) this
  · intro x hx
    obtain ⟨w, rfl⟩ := (hmem x).1 hx
    obtain ⟨w', hw'⟩ := sel_sub σ e₁ e₂ B hB h' h'' hS w
    rw [hmem, smul_eq_mul]
    exact ⟨w', by rw [← hw']; field_simp⟩

variable [NumberField K]

noncomputable instance : Fintype (Units.torsion K) := Fintype.ofFinite _

open Classical in
/-- A chosen valid `c'` with a given trace on the box. -/
noncomputable def selRep (S : Finset (Fin 2 → ℤ)) : K :=
  if h : ∃ c', Valid σ e₁ e₂ B c' ∧ sel σ e₁ e₂ B c' = S then h.choose else 0

lemma unit_of_valid (hB : 0 < B) (he : e₁ ≠ 0) {c' : K} (h : Valid σ e₁ e₂ B c') :
    ∃ u : (𝓞 K)ˣ, c' = selRep σ e₁ e₂ B (sel σ e₁ e₂ B c') * ((u : 𝓞 K) : K) := by
  classical
  have hex : ∃ c'', Valid σ e₁ e₂ B c'' ∧ sel σ e₁ e₂ B c'' = sel σ e₁ e₂ B c' := ⟨c', h, rfl⟩
  have hrep : selRep σ e₁ e₂ B (sel σ e₁ e₂ B c') = hex.choose := by
    simp only [selRep, dif_pos hex]
  obtain ⟨h'', hS⟩ := hex.choose_spec
  set c'' := hex.choose
  have hc' := ne_zero_of_valid σ e₁ e₂ B hB he h
  have hc'' := ne_zero_of_valid σ e₁ e₂ B hB he h''
  have i1 := integral_of_sel σ e₁ e₂ B hB he h h'' hS.symm
  have i2 := integral_of_sel σ e₁ e₂ B hB he h'' h hS
  let a : 𝓞 K := ⟨c' / c'', i1⟩
  let a' : 𝓞 K := ⟨c'' / c', i2⟩
  have haa : a * a' = 1 := by
    apply RingOfIntegers.ext; simp only [a, a', map_mul, map_one]
    change c' / c'' * (c'' / c') = 1
    field_simp
  refine ⟨⟨a, a', haa, by rw [mul_comm]; exact haa⟩, ?_⟩
  rw [hrep]
  change c' = c'' * (c' / c'')
  field_simp

/-- The finite set of normalized values of `c'`. -/
noncomputable def cands (η : (𝓞 K)ˣ) : Finset K :=
  ((box B).powerset ×ˢ (Finset.univ : Finset (Units.torsion K)) ×ˢ
      (Finset.univ : Finset (Fin 2)) ×ˢ (Finset.univ : Finset Bool)).image
    fun p => (if p.2.2.2 then 1 else -1) * selRep σ e₁ e₂ B p.1 *
      ((((p.2.1 : (𝓞 K)ˣ) * η ^ (p.2.2.1 : ℕ) : (𝓞 K)ˣ) : 𝓞 K) : K)

lemma card_cands_le (η : (𝓞 K)ˣ) :
    (cands σ e₁ e₂ B η).card ≤ 2 ^ (B ^ 2) * Fintype.card (Units.torsion K) * 4 := by
  refine Finset.card_image_le.trans ?_
  simp only [Finset.card_product, Finset.card_powerset, card_box, Finset.card_univ,
    Fintype.card_fin, Fintype.card_bool]
  ring_nf; rfl

/-- **Unit normalization of `c'`.** -/
lemma normalize_unit (hfix : ∀ x : K, σ x = x → ∃ q : ℚ, x = algebraMap ℚ K q)
    (hσσ : ∀ x : K, σ (σ x) = x) (hB : 0 < B) (he : e₁ ≠ 0) {η : (𝓞 K)ˣ}
    (hη : ∀ u : (𝓞 K)ˣ, ∃ ζ ∈ Units.torsion K, ∃ k : ℤ, u = ζ * η ^ k) {c' : K}
    (h : Valid σ e₁ e₂ B c') :
    ∃ ε : (𝓞 K)ˣ, c' * ((ε : 𝓞 K) : K) / σ ((ε : 𝓞 K) : K) ∈ cands σ e₁ e₂ B η := by
  classical
  obtain ⟨u, hu⟩ := unit_of_valid σ e₁ e₂ B hB he h
  obtain ⟨ζ, hζ, k, rfl⟩ := hη u
  set ε : (𝓞 K)ˣ := η ^ (-(k / 2))
  have hk : 0 ≤ k % 2 ∧ k % 2 < 2 := ⟨Int.emod_nonneg _ (by norm_num), Int.emod_lt_of_pos _ (by norm_num)⟩
  set e : Fin 2 := ⟨(k % 2).toNat, by omega⟩
  have hue : ζ * η ^ k * ε * ε = ζ * η ^ (e : ℕ) := by
    simp only [ε, e, mul_assoc, ← zpow_add]
    congr 1
    rw [← zpow_natCast, Int.toNat_of_nonneg hk.1]
    congr 1
    have := Int.emod_add_mul_ediv k 2
    omega
  set ē : K := ((ε : 𝓞 K) : K)
  have hē : ē ≠ 0 := by
    intro h0
    have : ((ε : 𝓞 K) : K) * (((ε⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) = 1 := by
      rw [← map_mul]; simp
    rw [← show ē = ((ε : 𝓞 K) : K) from rfl, h0, zero_mul] at this
    exact zero_ne_one this
  have hσē : σ ē ≠ 0 := by rwa [_root_.map_ne_zero]
  set S := sel σ e₁ e₂ B c'
  set r := selRep σ e₁ e₂ B S
  have key : ((((ζ * η ^ (e : ℕ) : (𝓞 K)ˣ)) : 𝓞 K) : K) =
      ((((ζ * η ^ k : (𝓞 K)ˣ)) : 𝓞 K) : K) * ē * ē := by
    rw [← hue]; simp only [ē, Units.val_mul, map_mul]
  have hSmem : S ∈ (box B).powerset := Finset.mem_powerset.2 (Finset.filter_subset _ _)
  rcases norm_unit σ hfix hσσ ε with hn | hn
  · refine ⟨ε, Finset.mem_image.2 ⟨⟨S, ⟨ζ, hζ⟩, e, true⟩, by simp [hSmem], ?_⟩⟩
    simp only [if_true, one_mul]
    rw [eq_div_iff hσē, key, hu]
    linear_combination (r * ((((ζ * η ^ k : (𝓞 K)ˣ)) : 𝓞 K) : K) * ē) * hn
  · refine ⟨ε, Finset.mem_image.2 ⟨⟨S, ⟨ζ, hζ⟩, e, false⟩, by simp [hSmem], ?_⟩⟩
    simp only [Bool.false_eq_true, if_false]
    rw [eq_div_iff hσē, key, hu]
    linear_combination (-(r * ((((ζ * η ^ k : (𝓞 K)ˣ)) : 𝓞 K) : K) * ē)) * hn

end Valid

end BTwisted
