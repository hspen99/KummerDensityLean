# KummerDensityLean

A Lean 4 formalisation of *On the $p$-adic density of rational points on split Kummer surfaces* by Alexandros Konstantinou, Giorgio Navone, and Harry Spencer.

## Main Results

Standalone statements of the main theorems live in [`Challenge.lean`](Challenge.lean) (under `namespace KummerChallenge`, without importing `Kummer`) and are proved in [`Solution.lean`](Solution.lean) from [`Kummer/MainResults.lean`](Kummer/MainResults.lean).

| Declaration | Paper Result | External Assumptions |
|---|---|---|
| `KummerChallenge.theorem_1_1` | For non-CM $E/\mathbb{Q}$, $\mathrm{Kum}(E \times E)(\mathbb{Q})$ is $p$-adically dense for all sufficiently large $p$ with $a_p(E) \neq \pm 1$. | None |
| `KummerChallenge.theorem_1_1_density_one` | The set of primes $p$ where $\mathrm{Kum}(E \times E)(\mathbb{Q})$ is $p$-adically dense has natural density $1$. | None |
| `KummerChallenge.theorem_1_2` | For non-CM $E/\mathbb{Q}$ with nontrivial rational $2$-torsion, $\mathrm{Kum}(E \times E)(\mathbb{Q})$ is $p$-adically dense for all sufficiently large $p$. | None |
| `KummerChallenge.theorem_1_3` | For non-CM $E/\mathbb{Q}$ with trivial rational $2$-torsion, there is an infinite set $S$ of good-reduction primes with simultaneous density in $\prod_{p \in S_{\mathrm{fin}}} \mathrm{Kum}(E \times E)(\mathbb{Q}_p)$ for every finite $S_{\mathrm{fin}} \subseteq S$. | None |
| `KummerChallenge.theorem_1_4` | For $E : y^2 = x^3 - x$, $\mathrm{Kum}(E \times E)(\mathbb{Q})$ is $p$-adically dense for every prime $p$. | `MagmaCMFiniteCheckProp` (see below) |
| `KummerChallenge.theorem_1_6` | Reduction of multi-prime density on $\mathrm{Kum}(E \times E)$ to density on quadratic twists representing all local square classes. | None |
| `KummerChallenge.theorem_1_7` | General hyperelliptic-to-elliptic generation criterion `(H0)–(H3)` implying $p$-adic density on $\mathrm{Kum}(E \times E)$ for all sufficiently large $p$ with $a_p(E) \neq \pm 1$. | None |
| `KummerChallenge.theorem_1_8` | Quantitative lower bound $\gg_{E,p} T^{1/7} / (\log T)^2$ on squarefree twists $0 < \lvert D \rvert < T$ with $\operatorname{rank} E_D(\mathbb{Q}) \ge 2$ and $E_D(\mathbb{Q})$ dense in $E_D(\mathbb{Q}_p)$. | None |

### External Assumption for Theorem 1.4

Theorems 1.1, 1.2, 1.3, 1.6, 1.7, and 1.8 are completely unconditional. Only `theorem_1_4` takes an explicit hypothesis (`MagmaCMFiniteCheckProp` in `Challenge.lean` / `Kummer.MagmaCMFiniteCheck` in [`Kummer/External.lean`](Kummer/External.lean)) corresponding to the finite Magma computation over primes $7 < p < 10^{10}$ with $p \equiv 1 \pmod 4$, $n_1 = \#E_d(\mathbb{F}_p) / \exp(E_d(\mathbb{F}_p)) > 2$, and $(p, d) \notin \{(17, 1), (37, 2), (41, 1)\}$ up to squares. All other cases ($p \ge 10^{10}$, the three exceptional pairs, $n_1 = 2$, $p \equiv 3 \pmod 4$, and $p \in \{2, 3, 5, 7\}$) are proved directly in [`Kummer/Section8/ExplicitCM.lean`](Kummer/Section8/ExplicitCM.lean).

## Repository Layout

- `Challenge.lean` — Standalone specification of the main theorems (uses `sorry` by design as the Comparator challenge file).
- `Solution.lean` — Proof of every theorem in `Challenge.lean`, bridged from `Kummer.MainResults`.
- `comparator.json` — Configuration for independent verification with Lean Comparator.
- `Kummer.lean` — Root library module importing all submodules.
- `Kummer/` — Full Lean 4 formalisation:
  - `External.lean` — Shared short-Weierstrass models, $p$-adic topology, explicit curve formulas, and `MagmaCMFiniteCheck`.
  - `Preliminaries/` — Analytic estimates, $p$-adic elliptic curves and formal groups, $2$-descent and CM, function-field place counts, Weil reciprocity, zeta functions, relative Weil bounds, Stepanov's method, and curves/covers.
  - `Schoof/` — Class polynomials, modular polynomials, Vélu isogenies, complex endomorphisms, mod-$p$ lifts, and exponent bounds.
  - `Serre/` — Serre's open image theorem (mod-$\ell$ surjectivity, Dickson classification, Borel/Cartan/Tate/local inertia, isogeny finiteness, and $S$-unit / subspace bounds).
  - `AppendixA.lean` — Abelian covers of curves and Frobenius.
  - `Section2/`–`Section8/` — Formalisation of Sections 2–8 of the paper.
  - `MainResults.lean` — Aggregates the main theorems in `namespace Kummer`.

## Building and Verifying

Requires Lean `v4.36.0` (managed automatically by [`elan`](https://github.com/leanprover/elan) via [`lean-toolchain`](lean-toolchain)). Dependencies (`TauCeti` and `mathlib`) are pinned in [`lake-manifest.json`](lake-manifest.json).

```bash
# Build the Kummer library and verified Solution module
lake build
```

To check that all main theorems depend only on the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

```bash
lake env lean --stdin <<'EOF'
import Solution
#print axioms KummerChallenge.theorem_1_1
#print axioms KummerChallenge.theorem_1_1_density_one
#print axioms KummerChallenge.theorem_1_2
#print axioms KummerChallenge.theorem_1_3
#print axioms KummerChallenge.theorem_1_4
#print axioms KummerChallenge.theorem_1_6
#print axioms KummerChallenge.theorem_1_7
#print axioms KummerChallenge.theorem_1_8
EOF
```

`comparator.json` is included so `Solution.lean` can also be verified directly against `Challenge.lean` using Lean Comparator.

## License

Released under the Apache License 2.0. See [`LICENSE`](LICENSE) for details.
