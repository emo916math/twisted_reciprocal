import Mathlib

/-!
# Galois groups of twisted reciprocal polynomials — definitions and the main statement

This file contains the definitions needed to *state* Theorem 1.1 of
E. O'Dorney, "Galois groups of twisted reciprocal polynomials: a uniform asymptotic"
(`b_twisted_49.tex`), and the statement itself (as a `def` of a `Prop`, so that the proof
can live elsewhere).

Conventions.
* Polynomials `f` are integer polynomials `ℤ[X]`; their Galois group is the Galois group over `ℚ`
  of the image in `ℚ[X]`.
* For a separable `b`-reciprocal `f` of degree `2n` with `b ≠ 0`, the Galois group embeds into the
  hyperoctahedral group `S₂ ≀ Sₙ` of order `2ⁿ n!`, so "the Galois group is not `S₂ ≀ Sₙ`" is
  equivalent to "the Galois group has order `≠ 2ⁿ n!`". We use the latter formulation.
* `ζ(2) = π² / 6` is written out explicitly.
-/

open Polynomial

namespace BTwisted

/-- The image in `ℚ[X]` of an integer polynomial. -/
noncomputable abbrev toQ (f : ℤ[X]) : ℚ[X] := f.map (Int.castRingHom ℚ)

/-- `f = ∑ aᵢ xⁱ` is `b`-reciprocal of degree `2n`:
`deg f = 2n` and `a_{n-i} = bⁱ a_{n+i}` for `i = 0, …, n`. -/
def IsBRecip (n : ℕ) (b : ℤ) (f : ℤ[X]) : Prop :=
  f.natDegree = 2 * n ∧ ∀ i ≤ n, f.coeff (n - i) = b ^ i * f.coeff (n + i)

/-- The `b`-scaled height `Ht_b(f) = (∑_{i=0}^{2n} |b|ⁱ aᵢ²)^{1/2}` (equation (1.2)). -/
noncomputable def htB (n : ℕ) (b : ℤ) (f : ℤ[X]) : ℝ :=
  Real.sqrt (∑ i ∈ Finset.range (2 * n + 1), (|(b : ℝ)|) ^ i * ((f.coeff i : ℤ) : ℝ) ^ 2)

/-- `E_{n,b}(H)`: the separable `b`-reciprocal integer polynomials of degree `2n` and height
at most `H` whose Galois group is not `S₂ ≀ Sₙ`. -/
def ExcSet (n : ℕ) (b : ℤ) (H : ℝ) : Set ℤ[X] :=
  {f | IsBRecip n b f ∧ (toQ f).Separable ∧ htB n b f ≤ H ∧
    Nat.card (toQ f).Gal ≠ 2 ^ n * n.factorial}

/-- `E^monic_{n,b}(H)`: the monic members of `ExcSet n b H`. -/
def ExcSetMonic (n : ℕ) (b : ℤ) (H : ℝ) : Set ℤ[X] :=
  {f | f ∈ ExcSet n b H ∧ f.Monic}

/-- Volume of the unit ball in `ℝⁿ`: `Vₙ = π^{n/2} / Γ(n/2 + 1)`. -/
noncomputable def ballVol (n : ℕ) : ℝ :=
  Real.pi ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2 + 1)

/-- Legendre's complete elliptic integral of the first kind,
`K(m) = ∫₀^{π/2} dφ / √(1 - m sin² φ)` (for `m < 1`). -/
noncomputable def ellipticK (m : ℝ) : ℝ :=
  ∫ φ in (0 : ℝ)..(Real.pi / 2), 1 / Real.sqrt (1 - m * Real.sin φ ^ 2)

/-- The archimedean constant `κ_{n,ι}` of equation (1.5):
`Vₙ / (2^{n/2} ζ(2) √(2⌈n/2⌉)) · K((1-ι)/2 - (2⌊n/2⌋+1)/(2⌈n/2⌉))`. -/
noncomputable def kappa (n : ℕ) (ι : ℤ) : ℝ :=
  ballVol n / (2 ^ ((n : ℝ) / 2) * (Real.pi ^ 2 / 6) * Real.sqrt (2 * (((n + 1) / 2 : ℕ) : ℝ))) *
    ellipticK ((1 - (ι : ℝ)) / 2 -
      (2 * ((n / 2 : ℕ) : ℝ) + 1) / (2 * (((n + 1) / 2 : ℕ) : ℝ)))

/-- The nonarchimedean constant `ρ(B) = ∏_{p^e ∥ B} (1 + e (p-1)/(p+1))` of equation (1.6). -/
noncomputable def rho (B : ℕ) : ℝ :=
  ∏ p ∈ B.primeFactors, (1 + (B.factorization p : ℝ) * ((p : ℝ) - 1) / ((p : ℝ) + 1))

/-- **Theorem 1.1, equation (1.3)** (nonmonic count). -/
def MainTheoremNonmonic (n : ℕ) (b : ℤ) : Prop :=
  ∃ C : ℝ, ∀ H : ℝ, 2 ≤ H →
    |((ExcSet n b H).ncard : ℝ) -
        kappa n b.sign * rho b.natAbs * (|(b : ℝ)|) ^ (-((n : ℝ) * (3 * n + 1) / 4)) *
          H ^ n * Real.log H| ≤ C * H ^ n

/-- **Theorem 1.1, equation (1.4)** (monic count). -/
def MainTheoremMonic (n : ℕ) (b : ℤ) : Prop :=
  ∃ C : ℝ, ∀ H : ℝ, 2 ≤ H →
    |((ExcSetMonic n b H).ncard : ℝ) -
        kappa (n - 1) b.sign * rho b.natAbs * (|(b : ℝ)|) ^ (-(3 * (n : ℝ) * (n - 1) / 4)) *
          H ^ (n - 1) * Real.log H| ≤ C * H ^ (n - 1)

end BTwisted
