import BTwisted.Defs

/-!
# The trace polynomial `g` of a `b`-reciprocal polynomial `f`

Section 2 of the paper: `f(x) = xⁿ g(x + b/x)`. We write `tau n b g` for
`∑_{i ≤ n} gᵢ x^{n-i} (x² + b)^i`, and `nu b g = X² - 4bY²` for the norm of `g(2√b)`, where
`X = ∑ g_{2j} (4b)^j`, `Y = ∑ g_{2j+1} (4b)^j` (proof of Theorem 3.1).
-/

open Polynomial

namespace BTwisted

/-- `τ_b(g) = xⁿ g(x + b/x) = ∑_{i ≤ n} gᵢ x^{n-i} (x² + b)ⁱ`. -/
noncomputable def tau {R : Type*} [CommRing R] (n : ℕ) (b : R) (g : R[X]) : R[X] :=
  ∑ i ∈ Finset.range (n + 1), C (g.coeff i) * X ^ (n - i) * (X ^ 2 + C b) ^ i

/-- The even norm coordinate `X(g) = ∑_j g_{2j} (4b)^j`. -/
def evenC {R : Type*} [CommRing R] (n : ℕ) (b : R) (g : R[X]) : R :=
  ∑ j ∈ Finset.range (n + 1), g.coeff (2 * j) * (4 * b) ^ j

/-- The odd norm coordinate `Y(g) = ∑_j g_{2j+1} (4b)^j`. -/
def oddC {R : Type*} [CommRing R] (n : ℕ) (b : R) (g : R[X]) : R :=
  ∑ j ∈ Finset.range (n + 1), g.coeff (2 * j + 1) * (4 * b) ^ j

/-- `ν_b(g) = g(2√b) g(-2√b) = X² - 4bY²`. -/
def nu (n : ℕ) (b : ℤ) (g : ℤ[X]) : ℤ :=
  evenC n b g ^ 2 - 4 * b * oddC n b g ^ 2

/-- The integer polynomials `g` of degree at most `n` with `Ht_b(τ_b g) ≤ H`. -/
def baseSet (n : ℕ) (b : ℤ) (H : ℝ) : Set ℤ[X] :=
  {g | g.natDegree ≤ n ∧ htB n b (tau n b g) ≤ H}

end BTwisted
