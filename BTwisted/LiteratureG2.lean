import Mathlib.NumberTheory.Height.NumberField
import Mathlib.Analysis.Polynomial.MahlerMeasure
import Mathlib.NumberTheory.NumberField.Discriminant.Defs

/-!
# Results from the literature used in §4, assumed as axioms

A companion to `BTwisted/Literature.lean` (kept separate only to avoid rebuilding the whole
development when §4 inputs are added). Every axiom here is a published result cited by the
paper, stated as close to the source as practical.

`Height.mulHeight₁` on a number field `K` is Mathlib's *relative* multiplicative Weil height
`H_K(x) = ∏_v max(1, ‖x‖_v)` (normalized absolute values), so `H_K(x) = H(x)^{[K:ℚ]}`.
-/

open Polynomial NumberField

namespace BTwisted

/-- **Mahler measure and height** [E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*,
Prop. 1.6.6; M. Mahler, Mathematika 7 (1960)]: if `α` generates `K` and `P ∈ ℤ[X]` is its
(primitive, irreducible) minimal polynomial over `ℤ`, then `H(α)^{[K:ℚ]} = M(P)`, the Mahler
measure of `P`. -/
axiom mahler_eq_mulHeight {K : Type*} [Field K] [NumberField K] (α : K) (P : ℤ[X])
    (hP : Irreducible P) (hα : aeval α P = 0) (hdeg : P.natDegree = Module.finrank ℚ K) :
    Height.mulHeight₁ α = (P.map (Int.castRingHom ℂ)).mahlerMeasure

/-- **Silverman's height–discriminant inequality** [J. H. Silverman, *Lower bounds for height
functions*, Duke Math. J. 51 (1984), Theorem 2; in the form of M. Widmer, *Counting primitive
points of bounded height*, Trans. AMS 362 (2010), Lemma 4.2 (cited as [Widmer11])]: if `α`
generates a number field `K` of degree `d`, then `|Disc K| ≤ C_d · H_K(α)^{2d-2}`
(Silverman gives `C_d = d^d`). -/
axiom silverman_disc (d : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ (K : Type) [Field K] [NumberField K],
    Module.finrank ℚ K = d → ∀ α : K, IntermediateField.adjoin ℚ {α} = ⊤ →
      (|(NumberField.discr K : ℝ)|) ≤ C * Height.mulHeight₁ α ^ (2 * d - 2)

end BTwisted
