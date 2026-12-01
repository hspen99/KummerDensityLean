/-
Copyright (c) 2026 Kummer Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Kummer.Section2.KummerSurface
public import Kummer.Section7.Mestre
public import Kummer.Section7.SimultaneousPrimes
public import Kummer.Section8.ExplicitCM

/-!
# Main Theorems of "On the p-adic density of rational points on split Kummer surfaces"

This module aggregates and exposes all main results in `namespace Kummer`, preserving strict
isolation of the sole remaining approved external assumption from `Kummer.External`:

1. `Kummer.theorem_1_1` (no external classes):
   Density of `Kum(E × E)(ℚ)` in `Kum(E × E)(ℚ_p)` for non-CM `E/ℚ` and `p ≫_E 1` with
   `a_p(E) ≠ ±1`.
2. `Kummer.theorem_1_1_density_one` (no external classes):
   Natural density `1` among primes for `theorem_1_1`.
3. `Kummer.theorem_1_2` (no external classes):
   Unconditional `p`-adic density for all sufficiently large
   primes `p` when `E/ℚ` is non-CM with a nontrivial rational `2`-torsion point.
4. `Kummer.theorem_1_3` (no external classes):
   Multi-prime product density `DenseInKummerProd E S_fin hS` on arbitrary finite subsets `S_fin`
   of an infinite good-reduction prime set `S`, for non-CM `E/ℚ` with trivial `E(ℚ)[2]`.
5. `Kummer.theorem_1_4` (`[MagmaCMFiniteCheck]` only):
   `p`-adic density of `Kum(E × E)(ℚ)` in `Kum(E × E)(ℚ_p)` for EVERY prime `p` when
   `E = cmCurve : y² = x³ - x`.
6. `Kummer.theorem_1_6` (no external classes):
   Alias of `Kummer.thm_1_6`: reduction from multi-prime Kummer density to density on
   quadratic twists across all local square classes.
7. `Kummer.theorem_1_7` (no external classes):
   General hyperelliptic-to-elliptic generation (`(H0)–(H3)`) yielding `p`-adic density on
   `Kum(E × E)` for `p ≫_{E,C} 1` with `a_p(E) ≠ ±1`.
8. `Kummer.theorem_1_8` (no external classes):
   For non-CM `E/ℚ` and `p ≫_E 1` with `a_p(E) ≠ 1`, quantitative lower bound
   `≫_{E,p} T^{1/7} / (log T)²` on squarefree twists `D` with `0 < |D| < T`,
   `rank(E^(D)(ℚ)) ≥ 2`, and `E^(D)(ℚ)` dense in `E^(D)(ℚ_p)`.
-/

@[expose] public section

open scoped Classical WeierstrassCurve

namespace Kummer

/-- **Theorem 1.6 (`[16, Thm. 3.20]`)** (re-export of `Kummer.thm_1_6`, zero external classes):
If for every `(d_p)_{p ∈ S} ∈ ∏_{p ∈ S} ℚ_p^×` there exists `D ∈ ℚ^×` with
`d_p / D ∈ ℚ_p^{× 2}` for all `p ∈ S` and `E_D(ℚ)` dense in `∏_{p ∈ S} E_D(ℚ_p)`, then
`Kum(E × E)(ℚ)` is dense in `∏_{p ∈ S} Kum(E × E)(ℚ_p)`. -/
theorem theorem_1_6 (E : EllipticModelℤ) (S : Finset ℕ) (hS : ∀ p ∈ S, Fact p.Prime)
    (h : haveI : ∀ p : S, Fact p.1.Prime := fun p ↦ hS p.1 p.2
      ∀ (d : ∀ p : S, ℚ_[p.1]), (∀ p, d p ≠ 0) →
      ∃ (D : ℚ) (_hD : D ≠ 0),
        (∀ p : S, IsSquare (d p / (D : ℚ_[p.1]))) ∧
        Dense (Set.range fun P : ((E.twistCurve D) ⁄ ℚ).toAffine.Point ↦
          fun p : S ↦ WeierstrassCurve.Affine.Point.baseChange (W' := E.twistCurve D) ℚ ℚ_[p.1] P)) :
    DenseInKummerProd E S hS :=
  thm_1_6 E S hS h

end Kummer
