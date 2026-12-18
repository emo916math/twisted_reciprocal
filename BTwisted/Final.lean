import BTwisted.Main
import BTwisted.G1Monic
import BTwisted.G2Assembly
import BTwisted.G3Final

/-!
# Theorem 1.1

The three counting theorems of the paper (§§3–5) are assembled here from their files. There are
no `sorry`s left: `#print axioms BTwisted.mainTheorem` shows only Lean's standard axioms and the
cited literature axioms of `BTwisted.Literature`, `BTwisted.LiteratureG2` and
`BTwisted.LiteratureSieve`.
-/

namespace BTwisted

/-- **Theorem 3.1** (`BTwisted.G1`). -/
theorem g1Asymptotic (n : ℕ) (hn : 4 ≤ n) (b : ℤ) (hb : b ≠ 0) : G1Asymptotic n b :=
  g1Asymptotic_of n (by omega) hb

/-- **Theorem 3.1, monic** (`BTwisted.G1Monic`). -/
theorem g1AsymptoticMonic (n : ℕ) (hn : 4 ≤ n) (b : ℤ) (hb : b ≠ 0) :
    G1AsymptoticMonic n b :=
  g1AsymptoticMonic_of n hn hb

/-- **Theorem 4.1** (`BTwisted.G2`). -/
theorem g2Bound (n : ℕ) (hn : 4 ≤ n) (b : ℤ) (hb : b ≠ 0) : G2Bound n b :=
  g2Bound_of n hn hb

/-- **Theorem 4.1, monic** (`BTwisted.G2`). -/
theorem g2BoundMonic (n : ℕ) (hn : 4 ≤ n) (b : ℤ) (hb : b ≠ 0) : G2BoundMonic n b :=
  g2BoundMonic_of n hn hb

/-- **Theorem 5.1** (`BTwisted.G3`). -/
theorem g3Bound (n : ℕ) (hn : 5 ≤ n) (hodd : Odd n) (b : ℤ) (hb : b ≠ 0) : G3Bound n b :=
  g3Bound_of n hn hodd hb

/-- **Theorem 5.1, monic** (`BTwisted.G3`). -/
theorem g3BoundMonic (n : ℕ) (hn : 5 ≤ n) (hodd : Odd n) (b : ℤ) (hb : b ≠ 0) :
    G3BoundMonic n b :=
  g3BoundMonic_of n hn hodd hb

/-- **Theorem 1.1.** For `n ≥ 4` and `b ≠ 0`, both asymptotic formulas (1.3) and (1.4) hold. -/
theorem mainTheorem (n : ℕ) (hn : 4 ≤ n) (b : ℤ) (hb : b ≠ 0) :
    MainTheoremNonmonic n b ∧ MainTheoremMonic n b := by
  have h5 : Odd n → 5 ≤ n := fun h => by obtain ⟨k, rfl⟩ := h; omega
  exact ⟨mainTheorem_nonmonic n hn b hb (g1Asymptotic n hn b hb) (g2Bound n hn b hb)
      (fun h => g3Bound n (h5 h) h b hb),
    mainTheorem_monic n hn b hb (g1AsymptoticMonic n hn b hb) (g2BoundMonic n hn b hb)
      (fun h => g3BoundMonic n (h5 h) h b hb)⟩

end BTwisted
