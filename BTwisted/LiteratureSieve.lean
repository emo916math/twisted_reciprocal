import BTwisted.G2Local
import BTwisted.Literature

/-!
# Results from the literature used in the sieve of §4, assumed as axioms

Each axiom is a published result cited by the paper (Lemmas 4.1–4.6), stated in the coordinates
of `BTwisted/G2Local.lean`: `polyOf n mon v` is the polynomial (binary form of degree `n`) with
free coefficients `v ∈ 𝔽_p^m`, `IndexGE n k F` says `ind(F) ≥ k`, and `fhat` is the Fourier
transform on `𝔽_p^m`.
-/

open Polynomial

namespace BTwisted

/-- **Bhargava's local Fourier estimate** [M. Bhargava, *Galois groups of random integer
polynomials and van der Waerden's Conjecture*, Ann. of Math. (2025), Propositions 26 and 30;
the nonmonic (binary form) version is the one used in [Anderson–Bhargava–O., §5]].
For a partial splitting type `σ` of index `k` the divisor-counting weight `w_{p,σ}` has
`ŵ(0) = p^{-k}/#Aut σ + O(p^{-k-1})` and `ŵ(h) = O(p^{-k-1/2})` for `h ≠ 0`. Summing over the
`O_n(1)` splitting types of degree `≤ n` and index `≥ k` gives a weight that is `≥ 1` wherever
`ind ≥ k` (every form of index `≥ k` has its own splitting type among them). -/
axiom bhargava_weight (n : ℕ) (mon : Bool) : ∃ C : ℝ, 0 < C ∧ ∀ (p : ℕ) [Fact p.Prime], n < p →
    ∀ k ≤ n, ∃ w : (Fin (mdim n mon) → ZMod p) → ℝ, (∀ v, 0 ≤ w v) ∧
      (∀ v, IndexGE n k (polyOf n mon v) → 1 ≤ w v) ∧
      ∀ h, ‖fhat (fun v => (w v : ℂ)) h‖ ≤
        C * (p : ℝ)⁻¹ ^ k * (if h = 0 then 1 else (p : ℝ) ^ (-(1 / 2 : ℝ)))

/-- **The index inequality** [Anderson–Bhargava–O., Lemma 5.3; Bhargava, op. cit., §2]:
if `g` is irreducible of degree `n`, `α` a root, and `p > n`, then
`v_p(Disc ℚ(α)) ≤ ind(g mod p)` (the binary form of degree `n`; vacuous if `g ≡ 0`). -/
axiom abo_index {n : ℕ} {g : ℤ[X]} (hg : g.natDegree = n)
    (hirr : Irreducible (g.map (Int.castRingHom ℚ))) {α : ℂ} (hα : aeval α g = 0)
    (p : ℕ) [Fact p.Prime] (hpn : n < p) :
    IndexGE n (padicValInt p (fdisc (IntermediateField.adjoin ℚ {α})))
      (g.map (Int.castRingHom (ZMod p)))

/-- **Discriminant of a defining polynomial** [J. Nakagawa, *Binary forms and orders of algebraic
number fields*, Invent. Math. 97 (1989), §1; D. Simon, *The index of nonmonic polynomials*,
Indag. Math. 12 (2001)]: for `g ∈ ℤ[X]` irreducible with root `α`, `disc g = Disc(ℚ(α))·[𝒪 : R_g]²`
times `c^{2n-2}` (`c` the content), so `disc g / Disc ℚ(α)` is a nonzero rational square. -/
axiom disc_ratio_square {g : ℤ[X]} (hdeg : 1 ≤ g.natDegree)
    (hirr : Irreducible (g.map (Int.castRingHom ℚ))) {α : ℂ} (hα : aeval α g = 0) :
    ∃ q : ℚ, q ≠ 0 ∧ (g.discr : ℚ) = fdisc (IntermediateField.adjoin ℚ {α}) * q ^ 2

/-- **Bound for discriminant exponents** [J.-P. Serre, *Local Fields*, Ch. III, §6, Remark 1
following Prop. 13 (Ore's bound)]: for a number field of degree `n`,
`v_p(Disc K) ≤ n - 1 + n·v_p(n)`. -/
axiom serre_disc_bound {n : ℕ} (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    (hK : Module.finrank ℚ K = n) (p : ℕ) (hp : p.Prime) :
    padicValInt p (fdisc K) ≤ n - 1 + n * padicValNat p n

/-- **Discriminants divisible by `p²` "for mod `p` reasons"** [M. Bhargava, *The geometric sieve
and the density of squarefree values of invariant polynomials*, arXiv:1402.0031, §§4–5;
M. Bhargava, A. Shankar, X. Wang, *Squarefree values of polynomial discriminants I*, Invent. Math.
228 (2022), §3; M. Bhargava, *Galois groups of random integer polynomials and van der Waerden's
Conjecture*, Ann. of Math. 201 (2025), §5, Case III]: if the reduction modulo a prime `p > n` of an
integral binary form of degree `n` has index at least `2` (a triple root, or two double roots, over
`𝔽̄_p`, the root at infinity included), then `p² ∣ Disc`. -/
axiom bhargava_disc_sq {n : ℕ} {g : ℤ[X]} (hg : g.natDegree = n) (p : ℕ) [Fact p.Prime]
    (hpn : n < p) (h : IndexGE n 2 (g.map (Int.castRingHom (ZMod p)))) :
    (p : ℤ) ^ 2 ∣ g.discr

/-- **Weil's bound for quadratic character sums** [A. Weil, *On some exponential sums*,
Proc. Nat. Acad. Sci. USA 34 (1948), 204–207; W. M. Schmidt, *Equations over Finite Fields*,
LNM 536 (1976), Ch. II, Theorem 2C′]: if `p` is an odd prime and `f ∈ 𝔽_p[x]` is not a constant
times a square in `𝔽̄_p[x]`, then `|∑_{x ∈ 𝔽_p} χ(f(x))| ≤ (deg f - 1) √p`, `χ` the quadratic
character. Stated for `f` with a simple root in `𝔽_p` (which is then not `c · h²`). -/
axiom weil_quadratic_char (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (f : (ZMod p)[X]) (s₀ : ZMod p)
    (h0 : f.eval s₀ = 0) (h1 : f.derivative.eval s₀ ≠ 0) :
    |∑ x : ZMod p, ((quadraticChar (ZMod p) (f.eval x) : ℤ) : ℝ)| ≤
      ((f.natDegree : ℝ) - 1) * Real.sqrt p

/-- **The arithmetic large sieve** [H. L. Montgomery, *The analytic principle of the large sieve*,
Bull. AMS 84 (1978), Theorem 5; H. L. Montgomery and R. C. Vaughan, *The large sieve*,
Mathematika 20 (1973); H. Iwaniec and E. Kowalski, *Analytic Number Theory*, Theorem 7.14]:
if `S` is a set of integers in an interval of length `N` and, for each prime `p ≤ Q`, the
reduction of `S` modulo `p` misses `ω(p)` classes, then `|S| ≤ (N + Q²)/L` with
`L = ∑_{q ≤ Q} μ²(q) ∏_{p ∣ q} ω(p)/(p - ω(p)) ≥ ∑_{p ∈ P} ω(p)/(p - ω(p))`. Here
`p - ω(p) = #(S mod p)`. -/
axiom large_sieve (S : Finset ℤ) (M : ℤ) (N : ℕ) (hS : ∀ s ∈ S, M < s ∧ s ≤ M + N) (Q : ℕ)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ p ≤ Q) :
    (S.card : ℝ) * ∑ p ∈ P, (((p - (S.image (fun s : ℤ => (s : ZMod p))).card : ℕ) : ℝ) /
      ((S.image (fun s : ℤ => (s : ZMod p))).card : ℝ)) ≤ N + (Q : ℝ) ^ 2

end BTwisted
