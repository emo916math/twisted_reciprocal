# Galois groups of twisted reciprocal polynomials — Lean 4 formalization

This repository is a Lean 4 / Mathlib formalization of the main theorem (Theorem 1.1) of

> Evan M. O'Dorney, *Galois groups of twisted reciprocal polynomials: a uniform asymptotic*,
> [arXiv:2609.31613](https://arxiv.org/abs/2609.31613).

The proof is formalized in full, apart from **19 published results from prior literature**, which
are stated as Lean `axiom`s with citations (listed [below](#literature-results-assumed-as-axioms)).
There are no `sorry`s. Running `#print axioms BTwisted.mainTheorem` lists only Lean's three
standard axioms (`propext`, `Classical.choice`, `Quot.sound`) and these literature axioms.

## The main theorem

Fix integers $`n \ge 4`$ and $`b \ne 0`$. A polynomial $`f(x) = \sum_{i=0}^{2n} a_i x^i \in \mathbb{Z}[x]`$
of degree $`2n`$ is **$`b`$-reciprocal** if

```math
a_{n-i} = b^i a_{n+i} \quad (i = 0, 1, \dots, n), \qquad\text{equivalently}\qquad f(x) = \frac{x^{2n}}{b^n} f\!\left(\frac{b}{x}\right).
```

The roots of such an $`f`$ come in pairs $`\{\alpha, b/\alpha\}`$. So if $`f`$ is separable, its Galois
group $`G_f`$ over $`\mathbb{Q}`$ lies in the hyperoctahedral group $`S_2 \wr S_n`$, of order $`2^n n!`$.
Order the polynomials by the **$`b`$-scaled height**

```math
\mathrm{Ht}_b(f) = \Bigl(\sum_{i=0}^{2n} |b|^i a_i^2\Bigr)^{1/2}.
```

Let $`E_{n,b}(H)`$ count the separable $`b`$-reciprocal $`f \in \mathbb{Z}[x]`$ of degree $`2n`$ with
$`\mathrm{Ht}_b(f) \le H`$ and $`G_f \ne S_2 \wr S_n`$. Let $`E^{\mathrm{monic}}_{n,b}(H)`$ count the monic
ones among them.

**Theorem 1.1.** As $`H \to \infty`$,

```math
\begin{aligned}
E_{n,b}(H) &= \kappa_{n,\operatorname{sgn} b}\,\rho(|b|)\,|b|^{-n(3n+1)/4}\,H^{n}\log H + O(H^{n}),\\
E^{\mathrm{monic}}_{n,b}(H) &= \kappa_{n-1,\operatorname{sgn} b}\,\rho(|b|)\,|b|^{-3n(n-1)/4}\,H^{n-1}\log H + O(H^{n-1}),
\end{aligned}
```

where the implied constants depend on $`n`$ and $`b`$. The constants are

```math
\kappa_{n,\iota} = \frac{V_n}{2^{n/2}\,\zeta(2)\,\sqrt{2\lceil n/2\rceil}}\;
K\!\left(\frac{1-\iota}{2} - \frac{2\lfloor n/2\rfloor + 1}{2\lceil n/2\rceil}\right),
\qquad
\rho(B) = \prod_{p^e \,\|\, B}\left(1 + e\,\frac{p-1}{p+1}\right),
```

with $`V_n = \pi^{n/2}/\Gamma(n/2+1)`$ the volume of the unit $`n`$-ball and
$`K(m) = \int_0^{\pi/2} (1 - m\sin^2\phi)^{-1/2}\,d\phi`$ Legendre's complete elliptic integral of
the first kind.

### In Lean

The statement lives in [`BTwisted/Defs.lean`](BTwisted/Defs.lean), using only Mathlib
definitions. The theorem is in [`BTwisted/Final.lean`](BTwisted/Final.lean):

```lean
theorem BTwisted.mainTheorem (n : ℕ) (hn : 4 ≤ n) (b : ℤ) (hb : b ≠ 0) :
    MainTheoremNonmonic n b ∧ MainTheoremMonic n b
```

`MainTheoremNonmonic n b` unfolds to (with numeric casts abbreviated)

```lean
∃ C : ℝ, ∀ H : ℝ, 2 ≤ H →
  |((ExcSet n b H).ncard : ℝ) -
      kappa n b.sign * rho b.natAbs * |(b : ℝ)| ^ (-(n * (3 * n + 1) / 4)) *
        H ^ n * Real.log H| ≤ C * H ^ n
```

`MainTheoremMonic` is the same with `ExcSetMonic`, `kappa (n - 1)` and the exponents of (1.4).
The Lean statement differs from the paper's in a few conventions:

* The condition $`G_f \ne S_2 \wr S_n`$ is stated as `Nat.card (toQ f).Gal ≠ 2 ^ n * n.factorial`. This is
  equivalent, because $`G_f`$ always embeds in $`S_2 \wr S_n`$.
* $`\zeta(2)`$ is written out as $`\pi^2/6`$.
* $`\lceil n/2 \rceil`$ and $`\lfloor n/2 \rfloor`$ are the natural-number divisions `(n + 1) / 2` and
  `n / 2`.

## Building and checking

```sh
lake exe cache get   # fetch prebuilt Mathlib, if not already present
lake build           # builds the root module BTwisted.lean
```

To confirm the trust base, check a file containing

```lean
import BTwisted
#print axioms BTwisted.mainTheorem
```

with `lake env lean <file>`.

Toolchain: `leanprover/lean4:v4.36.0-rc1` (see `lean-toolchain`), with Mathlib pinned to commit
[`9d4a3c9c`](https://github.com/leanprover-community/mathlib4/commit/9d4a3c9c8492f2aec22f28e3a881deec3ce825fb)
(`master`, 27 October 2026) in `lakefile.toml` and `lake-manifest.json`.

## Layout

The files follow the structure of the paper:

| Files | Content |
| --- | --- |
| `Defs` | Definitions and the statement of Theorem 1.1 |
| `Basic`, `TauAlg`, `Bounds`, `Galois`, `GalAux`, `Kummer`, `Reduction`, `Components`, `Main` | §2: reduction to the subgroups $`G_1, G_2, G_3`$. Theorem 1.1 is derived from Theorems 3.1, 4.1 and 5.1 |
| `ABO*` | §2, Proposition 2.2 and Lemma 2.4 (the group theory of Anderson–Bertelli–O'Dorney): if $`G_g = S_n`$ and $`G_f \ne S_2 \wr S_n`$, then $`G_f \subseteq G_1`$, $`G_2`$ or ($`n`$ odd) $`G_3`$. Proved via multiquadratic Kummer theory, characters of $`S_n`$ and of point stabilizers, and $`\operatorname{disc} g = \operatorname{lc}(g)^{2n-2} V^2`$ |
| `G1*` | §3, Theorem 3.1: the $`H^n \log H`$ asymptotic for $`G_1`$ (geometry of numbers on a conic fibration, Möbius sums, elliptic-integral constants) |
| `G2*` | §4, Theorem 4.1: the $`O(H^n)`$ bound for $`G_2`$ (field multiplicity, Fourier sieve, square sieve, exceptional cases) |
| `G3*` | §5, Theorem 5.1: the $`O(H^n)`$ bound for $`G_3`$ when $`n`$ is odd (factorizations over quadratic fields) |
| `Literature`, `LiteratureG2`, `LiteratureSieve` | **All** `axiom`s of the development |
| `Final` | Assembly of `mainTheorem` |

## Literature results assumed as axioms

Each axiom is a published result that the paper cites, not one of the paper's own arguments. Each
is stated as close to its source as practical, and its docstring gives the full citation.
Constants $`C`$ depend only on the fixed parameters shown.

### Counting polynomials and number fields

1. **`bhargava_monic`**: Bhargava's proof of van der Waerden's conjecture (2023, 2025). Among monic integer
   polynomials of degree $`n \ge 3`$ with coefficients in $`[-H,H]`$, those with Galois group
   $`\ne S_n`$ number $`O(H^{n-1})`$.
2. **`bhargava_nonmonic`**: the non-monic version of the same result, with bound $`O(H^n)`$.
3. **`schmidt_field_count`** (Schmidt 1995): there are $`O(X^{(n+2)/4})`$ degree-$`n`$ ($`S_n`$-)fields
   with $`|\mathrm{Disc}\,K| \le X`$.
4. **`bhargava_field_count`** (Bhargava 2005, 2010): for $`n = 4, 5`$ there are $`O(X)`$ $`S_n`$-fields
   with $`|\mathrm{Disc}\,K| \le X`$.
5. **`lot_monic_field_multiplicity`** (Lemke Oliver–Thorne 2020): monic integer polynomials of
   degree $`n`$ with coefficients in $`[-H,H]`$ that have a root generating a fixed $`S_n`$-field $`K`$
   number $`O\bigl(H(\log H)^{n-1}|\mathrm{Disc}\,K|^{-1/(n(n-1))}\bigr)`$, uniformly in $`K`$.

### Geometry of numbers

6. **`davenport_convex`** (Davenport 1951): for a compact convex $`K \subseteq \mathbb{R}^m`$ of
   diameter $`\le D`$ in each coordinate, $`\bigl|\#(K \cap \mathbb{Z}^m) - \mathrm{vol}\,K\bigr| \le C_m (1+D)^{m-1}`$.
7. **`blichfeldt_plane`** (Blichfeldt 1921): a compact convex $`S \subseteq \mathbb{R}^2`$
   containing three affinely independent lattice points contains at most $`2\,\mathrm{vol}(S) + 2`$
   lattice points.

### Heights, polynomials and algebraic integers

8. **`gelfond_height_complex`** (Gelfond's lemma): for $`P, Q \in \mathbb{C}[x]`$ with
   $`\deg P + \deg Q \le d`$, each product of a coefficient of $`P`$ and a coefficient of $`Q`$ is at most
   $`2^d(d+1)\,H(PQ)`$ in absolute value, where $`H`$ is the maximum coefficient size. (The rational
   case `gelfond_height` is derived from it.)
9. **`dedekind_prague`** (Dedekind's Prague theorem): if $`P, Q`$ have algebraic coefficients and
    $`PQ`$ has algebraic-integer coefficients, then every product $`P_i Q_j`$ is an algebraic integer.
10. **`mahler_eq_mulHeight`** (Mahler; Bombieri–Gubler 1.6.6): if $`\alpha`$ generates $`K`$ and has
    minimal polynomial $`P \in \mathbb{Z}[x]`$, then $`H(\alpha)^{[K:\mathbb{Q}]} = M(P)`$, the Mahler
    measure.
11. **`silverman_disc`** (Silverman 1984, Thm. 2): if $`\alpha`$ generates a degree-$`d`$ field $`K`$,
    then $`|\mathrm{Disc}\,K| \le C_d\,H_K(\alpha)^{2d-2}`$.

### Algebraic number theory

12. **`classNumber_quadratic_le`** (class number formula with $`L(1,\chi) \ll \log|d|`$):
    $`h(\mathbb{Q}(\sqrt{s})) \ll \sqrt{|s|}\,(1 + \log|s|)`$.
13. **`disc_ratio_square`** (Nakagawa 1989; Simon 2001): for irreducible $`g \in \mathbb{Z}[x]`$
    with root $`\alpha`$, $`\mathrm{disc}\,g / \mathrm{Disc}\,\mathbb{Q}(\alpha)`$ is a nonzero rational
    square.
14. **`serre_disc_bound`** (Serre, *Local Fields* III §6; Ore's bound): for a degree-$`n`$ number
    field, $`v_p(\mathrm{Disc}\,K) \le n - 1 + n\,v_p(n)`$.

### Local inputs to the sieves

15. **`bhargava_weight`** (Bhargava, Props. 26 and 30): for $`p \gt n`$ and each $`k \le n`$, there is a
    nonnegative weight on degree-$`n`$ forms over $`\mathbb{F}_p`$ that is $`\ge 1`$ on forms of index
    $`\ge k`$. Its Fourier transform is $`O(p^{-k})`$ at $`0`$ and $`O(p^{-k-1/2})`$ elsewhere.
16. **`abo_index`** (Anderson–Bhargava–O'Dorney, Lemma 5.3): for irreducible $`g`$ with root
    $`\alpha`$ and $`p \gt n`$, $`v_p(\mathrm{Disc}\,\mathbb{Q}(\alpha)) \le \mathrm{ind}(g \bmod p)`$.
17. **`bhargava_disc_sq`** (Bhargava; Bhargava–Shankar–Wang): if $`p \gt n`$ and $`g \bmod p`$ has index
    $`\ge 2`$ (a triple root or two double roots over $`\overline{\mathbb{F}}_p`$, counting the root at
    infinity), then $`p^2 \mid \mathrm{disc}\,g`$.

### Analytic number theory

18. **`weil_quadratic_char`** (Weil 1948): if $`p`$ is odd and $`f \in \mathbb{F}_p[x]`$ has a simple
    root in $`\mathbb{F}_p`$, then
    $`\bigl|\sum_{x \in \mathbb{F}_p} \chi(f(x))\bigr| \le (\deg f - 1)\sqrt{p}`$, where $`\chi`$ is the
    quadratic character.
19. **`large_sieve`** (Montgomery 1978; Montgomery–Vaughan 1973): if $`S \subseteq \mathbb{Z}`$ lies
    in an interval of length $`N`$ and $`P`$ is a set of primes $`\le Q`$, then
    $`|S| \cdot \sum_{p \in P} \omega(p)/(p - \omega(p)) \le N + Q^2`$, where $`p - \omega(p)`$ is the
    number of residue classes mod $`p`$ that $`S`$ occupies.
