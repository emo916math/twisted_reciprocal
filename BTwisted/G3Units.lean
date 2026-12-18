import BTwisted.G3Region
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
import Mathlib.NumberTheory.NumberField.FractionalIdeal

/-!
# Section 5: units and lattices of a quadratic field
-/

open Polynomial NumberField

namespace BTwisted

variable {K : IntermediateField ℚ ℂ}

/-- A `ℚ`-basis indexed by a two-element type gives two `ℤ`-generators of its `ℤ`-span. -/
lemma two_gens {ι : Type*} [Fintype ι] (hι : Fintype.card ι = 2) (B : Module.Basis ι ℚ K)
    (σ : K ≃ₐ[ℚ] K) (hfix : ∀ x : K, σ x = x → ∃ q : ℚ, x = algebraMap ℚ K q) :
    ∃ e₁ e₂ : K, (∀ x, x ∈ Submodule.span ℤ (Set.range B) ↔ ∃ z : Fin 2 → ℤ, x = latPt e₁ e₂ z) ∧
      e₁ * σ e₂ - e₂ * σ e₁ ≠ 0 := by
  classical
  set eq := Fintype.equivFinOfCardEq hι
  set e₁ := B (eq.symm 0)
  set e₂ := B (eq.symm 1)
  have hrange : Set.range B = {e₁, e₂} := by
    ext x
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, rfl⟩
      have : eq i = 0 ∨ eq i = 1 := by
        rcases Fin.exists_fin_two.1 ⟨eq i, rfl⟩ with h | h <;> simp_all
      rcases this with h | h
      · left; simp only [e₁, ← h, Equiv.symm_apply_apply]
      · right; simp only [e₂, ← h, Equiv.symm_apply_apply]
    · rintro (rfl | rfl) <;> exact ⟨_, rfl⟩
  refine ⟨e₁, e₂, fun x => ?_, ?_⟩
  · rw [hrange, Submodule.mem_span_pair]
    constructor
    · rintro ⟨c, d, rfl⟩
      exact ⟨![c, d], by simp [latPt, zsmul_eq_mul]⟩
    · rintro ⟨z, rfl⟩
      exact ⟨z 0, z 1, by simp [latPt, zsmul_eq_mul]⟩
  · intro hδ
    have hne : eq.symm 0 ≠ eq.symm 1 := by simp
    have he₁ : e₁ ≠ 0 := B.ne_zero _
    have hσe₁ : σ e₁ ≠ 0 := by rwa [_root_.map_ne_zero]
    obtain ⟨r, hr⟩ := hfix (e₂ / e₁) (by
      rw [map_div₀, div_eq_div_iff hσe₁ he₁]; linear_combination hδ)
    have hdep : e₂ = algebraMap ℚ K r * e₁ := by
      rw [← hr]; field_simp
    have hinj : Function.Injective (eq.symm ∘ ![(1 : Fin 2), 0]) :=
      eq.symm.injective.comp (by decide)
    have hli : LinearIndependent ℚ ![e₂, e₁] := by
      have := B.linearIndependent.comp _ hinj
      convert this using 1
      funext i; fin_cases i <;> rfl
    have := LinearIndependent.pair_iff.1 hli 1 (-r) (by
      rw [hdep, Algebra.smul_def, Algebra.smul_def]; simp)
    exact one_ne_zero this.1

variable [NumberField K]

lemma rank_le_one (hK : Module.finrank ℚ K = 2) : Units.rank K ≤ 1 := by
  have h1 := InfinitePlace.card_add_two_mul_card_eq_rank K
  have h2 := InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces K
  unfold Units.rank; omega

/-- Every unit is a root of unity times a power of a fixed unit. -/
lemma unit_decomp (hK : Module.finrank ℚ K = 2) :
    ∃ η : (𝓞 K)ˣ, ∀ u : (𝓞 K)ˣ, ∃ ζ ∈ Units.torsion K, ∃ k : ℤ, u = ζ * η ^ k := by
  rcases Nat.lt_or_ge (Units.rank K) 1 with h | h
  · refine ⟨1, fun u => ?_⟩
    obtain ⟨⟨ζ, e⟩, hu, -⟩ := Units.exist_unique_eq_mul_prod K u
    refine ⟨ζ, ζ.2, 0, ?_⟩
    rw [hu, Finset.prod_eq_one (fun i _ => absurd i.2 (by omega))]
    simp
  · have hr : Units.rank K = 1 := le_antisymm (rank_le_one hK) h
    refine ⟨Units.fundSystem K ⟨0, by omega⟩, fun u => ?_⟩
    obtain ⟨⟨ζ, e⟩, hu, -⟩ := Units.exist_unique_eq_mul_prod K u
    refine ⟨ζ, ζ.2, e ⟨0, by omega⟩, ?_⟩
    rw [hu, Finset.prod_eq_single (⟨0, by omega⟩ : Fin (Units.rank K))]
    · intro i _ hi; exact absurd (Fin.ext (by omega)) hi
    · intro h; exact absurd (Finset.mem_univ _) h

/-- The norm of a unit is `±1`. -/
lemma norm_unit (σ : K ≃ₐ[ℚ] K) (hfix : ∀ x : K, σ x = x → ∃ q : ℚ, x = algebraMap ℚ K q)
    (hσσ : ∀ x : K, σ (σ x) = x) (u : (𝓞 K)ˣ) :
    (u : K) * σ (u : K) = 1 ∨ (u : K) * σ (u : K) = -1 := by
  have hint : ∀ v : (𝓞 K)ˣ, ∃ m : ℤ, (v : K) * σ (v : K) = (m : K) := by
    intro v
    obtain ⟨r, hr⟩ := hfix ((v : K) * σ (v : K)) (by rw [map_mul, hσσ, mul_comm])
    have hI : IsIntegral ℤ ((v : K) * σ (v : K)) :=
      (v : 𝓞 K).2.mul ((v : 𝓞 K).2.map ((σ : K →ₐ[ℚ] K).restrictScalars ℤ))
    rw [hr] at hI
    obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.1 (isIntegral_algebraMap_iff.1 hI)
    exact ⟨m, by rw [hr, ← hm]; simp⟩
  obtain ⟨m, hm⟩ := hint u
  obtain ⟨m', hm'⟩ := hint u⁻¹
  have h1 : (m : K) * (m' : K) = 1 := by
    rw [← hm, ← hm']
    have : ((u : 𝓞 K) : K) * ((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) = 1 := by
      rw [← map_mul]; simp
    calc _ = (((u : 𝓞 K) : K) * ((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K)) *
          σ (((u : 𝓞 K) : K) * ((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K)) := by rw [map_mul]; ring
      _ = 1 := by rw [this, map_one, one_mul]
  have h2 : m * m' = 1 := by exact_mod_cast h1
  rcases Int.eq_one_or_neg_one_of_mul_eq_one h2 with h | h
  · left; rw [hm, h]; simp
  · right; rw [hm, h]; simp

/-- `ℤ`-generators of `𝓞 K`. -/
lemma int_gens (hK : Module.finrank ℚ K = 2) (σ : K ≃ₐ[ℚ] K)
    (hfix : ∀ x : K, σ x = x → ∃ q : ℚ, x = algebraMap ℚ K q) :
    ∃ e₁ e₂ : K, (∀ x : K, IsIntegral ℤ x ↔ ∃ z : Fin 2 → ℤ, x = latPt e₁ e₂ z) ∧
      e₁ * σ e₂ - e₂ * σ e₁ ≠ 0 := by
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex ℤ (𝓞 K)) = 2 := by
    rw [← Module.finrank_eq_card_chooseBasisIndex, RingOfIntegers.rank, hK]
  obtain ⟨e₁, e₂, he, hδ⟩ := two_gens hcard (integralBasis K) σ hfix
  refine ⟨e₁, e₂, fun x => ?_, hδ⟩
  rw [← he, mem_span_integralBasis]
  constructor
  · intro hx; exact ⟨⟨x, hx⟩, rfl⟩
  · rintro ⟨y, rfl⟩; exact RingOfIntegers.isIntegral_coe y

lemma norm_torsion (σ : K ≃ₐ[ℚ] K) {ζ : (𝓞 K)ˣ} (hζ : ζ ∈ Units.torsion K) :
    ‖(((ζ : 𝓞 K) : K) : ℂ)‖ = 1 ∧ ‖((σ ((ζ : 𝓞 K) : K) : K) : ℂ)‖ = 1 := by
  rw [Units.mem_torsion] at hζ
  constructor
  · have := hζ (InfinitePlace.mk (algebraMap K ℂ))
    rw [InfinitePlace.apply] at this
    simpa using this
  · have := hζ (InfinitePlace.mk ((algebraMap K ℂ).comp (σ : K →+* K)))
    rw [InfinitePlace.apply] at this
    simpa using this

/-- **Roots of unity**: at most `24` in a quadratic field. -/
lemma card_torsion_le (hK : Module.finrank ℚ K = 2) (σ : K ≃ₐ[ℚ] K)
    (hfix : ∀ x : K, σ x = x → ∃ q : ℚ, x = algebraMap ℚ K q) (hσσ : ∀ x : K, σ (σ x) = x)
    (huniq : ∀ τ : K ≃ₐ[ℚ] K, τ = 1 ∨ τ = σ) : Nat.card (Units.torsion K) ≤ 24 := by
  classical
  obtain ⟨e₁, e₂, he, hδ⟩ := int_gens hK σ hfix
  have hz : ∀ ζ : Units.torsion K, ∃ z : Fin 2 → ℤ, (((ζ : (𝓞 K)ˣ) : 𝓞 K) : K) = latPt e₁ e₂ z :=
    fun ζ => (he _).1 (RingOfIntegers.isIntegral_coe _)
  choose f hf using hz
  have hfinj : Function.Injective f := by
    intro a c hac
    have : (((a : (𝓞 K)ˣ) : 𝓞 K) : K) = (((c : (𝓞 K)ˣ) : 𝓞 K) : K) := by rw [hf, hf, hac]
    exact Subtype.ext (Units.ext (RingOfIntegers.ext this))
  have hfR : ∀ ζ, f ζ ∈ regionSet σ e₁ e₂ 1 1 := by
    intro ζ
    obtain ⟨h1, h2⟩ := norm_torsion σ ζ.2
    rw [hf] at h1 h2
    exact ⟨h1.le, h2.le⟩
  have hfin := finite_regionSet σ e₁ e₂ hδ 1 1
  have hcard : Nat.card (Units.torsion K) ≤ (regionSet σ e₁ e₂ 1 1).ncard := by
    rw [← Nat.card_coe_set_eq]
    haveI := hfin.to_subtype
    exact Nat.card_le_card_of_injective (fun ζ => ⟨f ζ, hfR ζ⟩)
      (fun a c hac => hfinj (congrArg Subtype.val hac))
  by_cases hA : ∃ v ∈ regionSet σ e₁ e₂ 1 1, ∃ w ∈ regionSet σ e₁ e₂ 1 1, v 0 * w 1 - v 1 * w 0 ≠ 0
  · obtain ⟨v, hv, w, hw, hind⟩ := hA
    have hc := card_region_le hK σ huniq e₁ e₂ hδ 1 1 v w hv hw hind
    -- `|δ| ≥ 1`
    have hδint : IsIntegral ℤ (algebraMap ℚ K 1 * (e₁ * σ e₂ - e₂ * σ e₁)) := by
      have i₁ : IsIntegral ℤ e₁ := (he e₁).2 ⟨![1, 0], by simp [latPt]⟩
      have i₂ : IsIntegral ℤ e₂ := (he e₂).2 ⟨![0, 1], by simp [latPt]⟩
      have hσi : ∀ x : K, IsIntegral ℤ x → IsIntegral ℤ (σ x) := fun x hx =>
        hx.map ((σ : K →ₐ[ℚ] K).restrictScalars ℤ)
      rw [map_one, one_mul]
      exact (i₁.mul (hσi _ i₂)).sub (i₂.mul (hσi _ i₁))
    obtain ⟨t, ht, htn⟩ := radicand_of_covol σ hσσ hfix e₁ e₂ hδ 1 one_ne_zero hδint
    have ht1 : (1 : ℝ) ≤ t.natAbs := by exact_mod_cast Int.natAbs_pos.2 ht.ne_zero
    rw [htn] at ht1
    simp only [Rat.cast_one, one_pow, one_mul] at ht1
    have hδ1 : 1 ≤ ‖((e₁ * σ e₂ - e₂ * σ e₁ : K) : ℂ)‖ := by
      by_contra hlt; push_neg at hlt
      nlinarith [norm_nonneg ((e₁ * σ e₂ - e₂ * σ e₁ : K) : ℂ)]
    have : (24 * 1 * 1 / ‖((e₁ * σ e₂ - e₂ * σ e₁ : K) : ℂ)‖ : ℝ) ≤ 24 := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    have : ((regionSet σ e₁ e₂ 1 1).ncard : ℝ) ≤ 24 := hc.trans this
    exact hcard.trans (by exact_mod_cast this)
  · push_neg at hA
    -- every root of unity is rational, hence `±1`
    have hpm : ∀ ζ : Units.torsion K, (((ζ : (𝓞 K)ˣ) : 𝓞 K) : K) = 1 ∨
        (((ζ : (𝓞 K)ˣ) : 𝓞 K) : K) = -1 := by
      intro ζ
      set z₁ := f 1
      have hz₁ : latPt e₁ e₂ z₁ = 1 := by rw [← hf]; simp
      have hdet := hA (f ζ) (hfR ζ) z₁ (hfR 1)
      have hrat : ∃ r : ℚ, (((ζ : (𝓞 K)ˣ) : 𝓞 K) : K) = algebraMap ℚ K r := by
        have hlin : ∀ (a : ℤ) (z : Fin 2 → ℤ), (a : K) * latPt e₁ e₂ z =
            latPt e₁ e₂ (fun i => a * z i) := by
          intro a z; simp [latPt]; ring
        by_cases h0 : z₁ 0 = 0
        · have h1 : z₁ 1 ≠ 0 := by
            intro h1
            have : latPt e₁ e₂ z₁ = 0 := by simp [latPt, h0, h1]
            rw [hz₁] at this; exact one_ne_zero this
          refine ⟨(f ζ 1 : ℚ) / z₁ 1, ?_⟩
          have key : (z₁ 1 : K) * latPt e₁ e₂ (f ζ) = (f ζ 1 : K) * latPt e₁ e₂ z₁ := by
            rw [hlin, hlin]; congr 1; funext i; fin_cases i
            · simp only [Fin.zero_eta]; rw [h0] at hdet ⊢; linear_combination hdet
            · simp only [Fin.mk_one]; ring
          rw [hz₁, mul_one, ← hf] at key
          have hz1K : (z₁ 1 : K) ≠ 0 := by exact_mod_cast h1
          simp only [map_div₀, map_intCast]; rw [eq_div_iff hz1K]; linear_combination key
        · refine ⟨(f ζ 0 : ℚ) / z₁ 0, ?_⟩
          have key : (z₁ 0 : K) * latPt e₁ e₂ (f ζ) = (f ζ 0 : K) * latPt e₁ e₂ z₁ := by
            rw [hlin, hlin]; congr 1; funext i; fin_cases i
            · simp only [Fin.zero_eta]; ring
            · simp only [Fin.mk_one]; linear_combination -hdet
          rw [hz₁, mul_one, ← hf] at key
          have hz0K : (z₁ 0 : K) ≠ 0 := by exact_mod_cast h0
          simp only [map_div₀, map_intCast]; rw [eq_div_iff hz0K]; linear_combination key
      obtain ⟨r, hr⟩ := hrat
      have hn := (norm_torsion σ ζ.2).1
      rw [hr] at hn
      have : |(r : ℝ)| = 1 := by
        have e : ((algebraMap ℚ K r : K) : ℂ) = ((r : ℝ) : ℂ) := by simp
        rwa [e, Complex.norm_real, Real.norm_eq_abs] at hn
      rcases abs_eq (zero_le_one) |>.1 this with h | h
      · left; rw [hr]; have : r = 1 := by exact_mod_cast h
        rw [this, map_one]
      · right; rw [hr]; have : r = -1 := by exact_mod_cast h
        rw [this, map_neg, map_one]
    have hinj : Function.Injective (fun ζ : Units.torsion K => (((ζ : (𝓞 K)ˣ) : 𝓞 K) : K)) := by
      intro a c hac
      exact Subtype.ext (Units.ext (RingOfIntegers.ext hac))
    let g : Units.torsion K → ({1, -1} : Set K) := fun ζ => ⟨(((ζ : (𝓞 K)ˣ) : 𝓞 K) : K), by
        rcases hpm ζ with h | h
        · exact Or.inl h
        · exact Or.inr h⟩
    have : Nat.card (Units.torsion K) ≤ Nat.card ({1, -1} : Set K) :=
      Nat.card_le_card_of_injective g (fun a c hac => hinj (by simpa [g] using congrArg Subtype.val hac))
    have h2 : Nat.card ({1, -1} : Set K) ≤ 2 := by
      rw [Nat.card_coe_set_eq]; exact (Set.ncard_insert_le _ _).trans (by simp)
    omega

end BTwisted
