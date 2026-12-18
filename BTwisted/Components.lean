import BTwisted.Literature

/-!
# Statements of the components of the proof

The main theorem is assembled (in `BTwisted.Main`) from the following statements. Each is proved
in its own file; this file only fixes the statements, so that the assembly can be checked
independently.
-/

open Polynomial

namespace BTwisted

/-- The `G₁`-locus (all degrees `≤ n`): `ν_b(g)` is a nonzero square. -/
def G1Set (n : ℕ) (b : ℤ) (H : ℝ) : Set ℤ[X] :=
  {g | g.natDegree ≤ n ∧ htB n b (tau n b g) ≤ H ∧ nu n b g ≠ 0 ∧ IsSquare (nu n b g)}

/-- The monic `G₁`-locus. -/
def G1SetMonic (n : ℕ) (b : ℤ) (H : ℝ) : Set ℤ[X] :=
  {g | g.Monic ∧ g.natDegree = n ∧ htB n b (tau n b g) ≤ H ∧ nu n b g ≠ 0 ∧ IsSquare (nu n b g)}

/-- The `G₂`-locus: `G_g = Sₙ` and `ν_b(g) disc g` is a square. -/
def G2Set (n : ℕ) (b : ℤ) (H : ℝ) : Set ℤ[X] :=
  {g | g.natDegree = n ∧ htB n b (tau n b g) ≤ H ∧ Nat.card (toQ g).Gal = n.factorial ∧
    nu n b g ≠ 0 ∧ IsSquare (nu n b g * g.discr)}

/-- The `G₃`-locus: `f = τ_b(g)` factors as `c · h · xⁿh(b/x)` over a field of degree `≤ 2`. -/
def G3Set (n : ℕ) (b : ℤ) (H : ℝ) : Set ℤ[X] :=
  {g | g.natDegree = n ∧ htB n b (tau n b g) ≤ H ∧ Nat.card (toQ g).Gal = n.factorial ∧
    (toQ (tau n b g)).Separable ∧ G3Factorization n b (tau n b g)}

/-- Statement of **Theorem 3.1, (3.1)**: asymptotic count of the `G₁`-locus. -/
def G1Asymptotic (n : ℕ) (b : ℤ) : Prop :=
  ∃ C : ℝ, ∀ H : ℝ, 2 ≤ H →
    |((G1Set n b H).ncard : ℝ) -
        kappa n b.sign * rho b.natAbs * (|(b : ℝ)|) ^ (-((n : ℝ) * (3 * n + 1) / 4)) *
          H ^ n * Real.log H| ≤ C * H ^ n

/-- Statement of **Theorem 3.1, (3.2)**: asymptotic count of the monic `G₁`-locus. -/
def G1AsymptoticMonic (n : ℕ) (b : ℤ) : Prop :=
  ∃ C : ℝ, ∀ H : ℝ, 2 ≤ H →
    |((G1SetMonic n b H).ncard : ℝ) -
        kappa (n - 1) b.sign * rho b.natAbs * (|(b : ℝ)|) ^ (-(3 * (n : ℝ) * (n - 1) / 4)) *
          H ^ (n - 1) * Real.log H| ≤ C * H ^ (n - 1)

/-- Statement of **Theorem 4.1** (nonmonic). -/
def G2Bound (n : ℕ) (b : ℤ) : Prop :=
  ∃ C : ℝ, ∀ H : ℝ, 2 ≤ H → ((G2Set n b H).ncard : ℝ) ≤ C * H ^ n

/-- Statement of **Theorem 4.1** (monic). -/
def G2BoundMonic (n : ℕ) (b : ℤ) : Prop :=
  ∃ C : ℝ, ∀ H : ℝ, 2 ≤ H → (({g | g ∈ G2Set n b H ∧ g.Monic}).ncard : ℝ) ≤ C * H ^ (n - 1)

/-- Statement of **Theorem 5.1**, in the weak form needed for Theorem 1.1 (nonmonic). -/
def G3Bound (n : ℕ) (b : ℤ) : Prop :=
  ∃ C : ℝ, ∀ H : ℝ, 2 ≤ H → ((G3Set n b H).ncard : ℝ) ≤ C * H ^ n

/-- Statement of **Theorem 5.1**, in the weak form needed for Theorem 1.1 (monic). -/
def G3BoundMonic (n : ℕ) (b : ℤ) : Prop :=
  ∃ C : ℝ, ∀ H : ℝ, 2 ≤ H → (({g | g ∈ G3Set n b H ∧ g.Monic}).ncard : ℝ) ≤ C * H ^ (n - 1)

end BTwisted
