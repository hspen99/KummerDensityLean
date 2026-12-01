/-
Copyright (c) 2026 Kummer Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Module.ZMod
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Topology.Algebra.Projectivization
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.ComplexMultiplication
public import TauCeti.AlgebraicGeometry.EllipticCurve.PointCount

/-!
# Shared models and minimal external assumptions

This file defines:
1. Integral short-Weierstrass models `EllipticModelℤ : y² = x³ + ax + b` (`a, b ∈ ℤ`,
   `4a³ + 27b² ≠ 0`) and their quadratic twists `E_d : y² = x³ + ad²x + bd³`.
2. Canonical `p`-adic projective topology on `WeierstrassCurve.Affine.Point ℚ_[p]`,
   rational-point density, prime natural density, and algebraic rank `≥ 2`.
3. Explicit polynomials and point formulas for Mestre's curve and Rubin–Silverberg's curve.
4. ONLY the sole remaining approved external research/computational assumption, packaged as
   an explicit `Prop`-valued class (`SchoofDiscriminantBound` has been proved in
   `Kummer.Schoof.ExponentBound`, and `SerreOpenImage` has been proved in
   `Kummer.Serre.ModLSurjective` / `ChebotarevPrimes`):
   * `MagmaCMFiniteCheck` (`[10]`, strictly restricted to `7 < p < 10^10`, `p ≡ 1 (mod 4)`,
     `n₁ > 2`, and `(p, d) ∉ {(17, 1), (37, 2), (41, 1)}`)
-/

@[expose] public section

open Filter Polynomial
open scoped Topology LinearAlgebra.Projectivization WeierstrassCurve

namespace Kummer

/-! ## Integral short-Weierstrass models and quadratic twists -/

/-- A short-Weierstrass integral model `y² = x³ + ax + b` over `ℤ` defining an elliptic curve. -/
@[ext]
structure EllipticModelℤ where
  /-- Linear coefficient `a` of the short-Weierstrass model `y² = x³ + ax + b`. -/
  a : ℤ
  /-- Constant coefficient `b` of the short-Weierstrass model `y² = x³ + ax + b`. -/
  b : ℤ
  discr_ne_zero : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0

namespace EllipticModelℤ

/-- The Weierstrass discriminant `-16(4a³ + 27b²)` of `E`. -/
def discr (E : EllipticModelℤ) : ℤ :=
  -16 * (4 * E.a ^ 3 + 27 * E.b ^ 2)

theorem discr_ne_zero' (E : EllipticModelℤ) : E.discr ≠ 0 :=
  mul_ne_zero (by decide) E.discr_ne_zero

/-- The Weierstrass curve over any commutative ring `R` associated with `E`. -/
def toWeierstrassCurve (E : EllipticModelℤ) (R : Type*) [CommRing R] : WeierstrassCurve R :=
  ⟨0, 0, 0, E.a, E.b⟩

/-- The quadratic twist `E_d : y² = x³ + a d² x + b d³` over any commutative ring `R`. -/
def twistCurve (E : EllipticModelℤ) {R : Type*} [CommRing R] (d : R) : WeierstrassCurve R :=
  ⟨0, 0, 0, E.a * d ^ 2, E.b * d ^ 3⟩

@[simp]
theorem twistCurve_one (E : EllipticModelℤ) (R : Type*) [CommRing R] :
    E.twistCurve (1 : R) = E.toWeierstrassCurve R := by
  simp [twistCurve, toWeierstrassCurve]

theorem toWeierstrassCurve_Δ (E : EllipticModelℤ) (R : Type*) [CommRing R] :
    (E.toWeierstrassCurve R).Δ = (E.discr : R) := by
  simp [toWeierstrassCurve, discr, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

theorem twistCurve_Δ (E : EllipticModelℤ) {R : Type*} [CommRing R] (d : R) :
    (E.twistCurve d).Δ = d ^ 6 * (E.discr : R) := by
  simp [twistCurve, discr, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

@[simp]
theorem toWeierstrassCurve_map (E : EllipticModelℤ) {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) : (E.toWeierstrassCurve R).map f = E.toWeierstrassCurve S := by
  ext <;> simp [toWeierstrassCurve]

@[simp]
theorem toWeierstrassCurve_baseChange (E : EllipticModelℤ) (R S : Type*) [CommRing R] [CommRing S]
    [Algebra R S] : (E.toWeierstrassCurve R) ⁄ S = E.toWeierstrassCurve S :=
  E.toWeierstrassCurve_map (algebraMap R S)

@[simp]
theorem twistCurve_map (E : EllipticModelℤ) {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (d : R) : (E.twistCurve d).map f = E.twistCurve (f d) := by
  ext <;> simp [twistCurve]

@[simp]
theorem twistCurve_baseChange (E : EllipticModelℤ) (R S : Type*) [CommRing R] [CommRing S]
    [Algebra R S] (d : R) : (E.twistCurve d) ⁄ S = E.twistCurve (algebraMap R S d) :=
  E.twistCurve_map (algebraMap R S) d

/-- The model `E` has good reduction at prime `p` iff `p` does not divide `E.discr`. -/
def HasGoodReductionAt (E : EllipticModelℤ) (p : ℕ) : Prop :=
  p.Prime ∧ ¬ ((p : ℤ) ∣ E.discr)

theorem isElliptic_of_charZero (E : EllipticModelℤ) {K : Type*} [Field K] [CharZero K] :
    (E.toWeierstrassCurve K).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, E.toWeierstrassCurve_Δ, isUnit_iff_ne_zero, Int.cast_ne_zero]
  exact E.discr_ne_zero'

instance (E : EllipticModelℤ) : (E.toWeierstrassCurve ℚ).IsElliptic :=
  E.isElliptic_of_charZero

instance (E : EllipticModelℤ) (p : ℕ) [Fact p.Prime] : (E.toWeierstrassCurve ℚ_[p]).IsElliptic :=
  E.isElliptic_of_charZero

instance (E : EllipticModelℤ) : (E.toWeierstrassCurve (AlgebraicClosure ℚ)).IsElliptic :=
  E.isElliptic_of_charZero

theorem isElliptic_twist_of_charZero (E : EllipticModelℤ) {K : Type*} [Field K] [CharZero K]
    {d : K} (hd : d ≠ 0) : (E.twistCurve d).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, E.twistCurve_Δ, isUnit_iff_ne_zero]
  exact mul_ne_zero (pow_ne_zero 6 hd) (Int.cast_ne_zero.mpr E.discr_ne_zero')

theorem isElliptic_zmod (E : EllipticModelℤ) {p : ℕ} [Fact p.Prime]
    (hp : E.HasGoodReductionAt p) : (E.toWeierstrassCurve (ZMod p)).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, E.toWeierstrassCurve_Δ, isUnit_iff_ne_zero,
    Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact hp.2

theorem isElliptic_twist_zmod (E : EllipticModelℤ) {p : ℕ} [Fact p.Prime]
    (hp : E.HasGoodReductionAt p) {d : ZMod p} (hd : d ≠ 0) :
    (E.twistCurve d).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, E.twistCurve_Δ, isUnit_iff_ne_zero]
  exact mul_ne_zero (pow_ne_zero 6 hd) (by rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]; exact hp.2)

open scoped Classical in
/-- The Frobenius trace `a_p(E) = p + 1 - #E(𝔽_p)` at a prime `p` of good reduction. -/
noncomputable def frobeniusTrace (E : EllipticModelℤ) (p : ℕ) : ℤ :=
  if hp : p.Prime then
    haveI : Fact p.Prime := ⟨hp⟩
    if hgood : E.HasGoodReductionAt p then
      haveI : (E.toWeierstrassCurve (ZMod p)).IsElliptic := E.isElliptic_zmod hgood
      (E.toWeierstrassCurve (ZMod p)).frobeniusTrace
    else 0
  else 0

/-- `E` is non-CM iff its geometric endomorphism ring is `ℤ` (negation of `HasGeometricCM`). -/
def IsNonCM (E : EllipticModelℤ) : Prop :=
  ¬ (E.toWeierstrassCurve ℚ).HasGeometricCM

end EllipticModelℤ

/-! ## p-adic topology on elliptic curves, density, and rank -/

theorem vec_010_ne_zero (K : Type*) [Field K] : (![0, 1, 0] : Fin 3 → K) ≠ 0 :=
  fun h ↦ by simpa using congr_fun h 1

theorem vec_xy1_ne_zero {K : Type*} [Field K] (x y : K) : (![x, y, 1] : Fin 3 → K) ≠ 0 :=
  fun h ↦ by simpa using congr_fun h 2

/-- Embedding of `W.toAffine.Point` into `ℙ²(ℚ_p)` sending `O` to `[0 : 1 : 0]`
and `(x, y)` to `[x : y : 1]`. -/
noncomputable def pointToProj {p : ℕ} [Fact p.Prime] (W : WeierstrassCurve ℚ_[p]) :
    W.toAffine.Point → ℙ ℚ_[p] (Fin 3 → ℚ_[p])
  | 0 => Projectivization.mk ℚ_[p] ![0, 1, 0] (vec_010_ne_zero ℚ_[p])
  | .some x y _ => Projectivization.mk ℚ_[p] ![x, y, 1] (vec_xy1_ne_zero x y)

/-- Canonical `p`-adic topology on `W(ℚ_p)` induced from `ℙ²(ℚ_p)`. -/
noncomputable instance instTopologicalSpacePadicPoint {p : ℕ} [Fact p.Prime]
    (W : WeierstrassCurve ℚ_[p]) : TopologicalSpace W.toAffine.Point :=
  TopologicalSpace.induced (pointToProj W) inferInstance

open scoped Classical in
/-- `E_D(ℚ)` is dense in `E_D(ℚ_p)`. -/
def IsPadicDenseTwist (E : EllipticModelℤ) (p : ℕ) [Fact p.Prime] (D : ℚ) : Prop :=
  Dense (Set.range (WeierstrassCurve.Affine.Point.baseChange (W' := E.twistCurve D) ℚ ℚ_[p]))

/-- Natural density `δ` for a set `S : Set ℕ` of rational primes. -/
noncomputable def HasPrimeNaturalDensity (S : Set ℕ) (δ : ℝ) : Prop :=
  letI := Classical.propDecidable
  Tendsto (fun N : ℕ ↦ (((Nat.primesLE N).filter (· ∈ S)).card : ℝ) / ((Nat.primesLE N).card : ℝ))
    atTop (𝓝 δ)

/-- `W(ℚ)` has Mordell–Weil rank at least `2` (two `ℤ`-linearly independent rational points). -/
def HasRankAtLeastTwo (W : WeierstrassCurve ℚ) : Prop :=
  ∃ P Q : W.toAffine.Point, LinearIndependent ℤ ![P, Q]

/-! ## Torsion subgroup helper for Serre's open image theorem -/

open scoped Classical in
/-- The `M`-torsion subgroup `W(K)[M]` of a Weierstrass curve over a field `K`. -/
def torsionSubgroup {K : Type*} [Field K] (W : WeierstrassCurve K) (M : ℕ) :
    AddSubgroup W.toAffine.Point where
  carrier := {P | M • P = 0}
  zero_mem' := by simp
  add_mem' {P Q} hP hQ := by simp only [Set.mem_ofPred_eq, smul_add] at hP hQ ⊢; rw [hP, hQ, add_zero]
  neg_mem' {P} hP := by simp only [Set.mem_ofPred_eq, smul_neg] at hP ⊢; rw [hP, neg_zero]

/-- Promote an additive equivalence between `ZMod n`-modules to a `ZMod n`-linear equivalence. -/
def addEquivToZModLinearEquiv {n : ℕ} {M₁ M₂ : Type*}
    [AddCommGroup M₁] [Module (ZMod n) M₁] [AddCommGroup M₂] [Module (ZMod n) M₂]
    (e : M₁ ≃+ M₂) : M₁ ≃ₗ[ZMod n] M₂ where
  __ := e
  map_smul' := ZMod.map_smul e

/-- For a prime `p ≠ 2`, `(2 : ZMod p) ≠ 0`. -/
theorem two_ne_zero_zmod {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) : (2 : ZMod p) ≠ 0 := fun h ↦
  absurd (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)))
    (by have := (Fact.out : p.Prime).two_le; omega)

/-! ## Mestre and Rubin–Silverberg auxiliary curve formulas -/

noncomputable section CurveFormulas

/-- Mestre's auxiliary polynomial `h(t) = t² + 1`. -/
def mestreH : Polynomial ℤ := X ^ 2 + 1

/-- Mestre's auxiliary polynomial `N(t) = t⁴ + t² + 1`. -/
def mestreN : Polynomial ℤ := X ^ 4 + X ^ 2 + 1

/-- Mestre's degree-14 hyperelliptic polynomial `g(t) = -ab(t²+1)(b²(t⁴+t²+1)³ + a³t⁴(t²+1)²)`. -/
def mestreG (E : EllipticModelℤ) : Polynomial ℤ :=
  C (-E.a * E.b) * mestreH * (C (E.b ^ 2) * mestreN ^ 3 + C (E.a ^ 3) * X ^ 4 * mestreH ^ 2)

/-- Homogenized degree-14 binary form `F(u, v) = v¹⁴ g(u/v)` for Mestre's curve. -/
def mestreBinaryForm (E : EllipticModelℤ) (u v : ℤ) : ℤ :=
  -E.a * E.b * (u ^ 2 + v ^ 2) *
    (E.b ^ 2 * (u ^ 4 + u ^ 2 * v ^ 2 + v ^ 4) ^ 3 + E.a ^ 3 * u ^ 4 * v ^ 4 * (u ^ 2 + v ^ 2) ^ 2)

/-- The CM elliptic curve `E : y² = x³ - x`. -/
def cmCurve : EllipticModelℤ where
  a := -1
  b := 0
  discr_ne_zero := by decide

/-- Rubin–Silverberg auxiliary factor `A₀(t) = t⁴ - 6t² + 1`. -/
def rsA0 : Polynomial ℤ := X ^ 4 - 6 * X ^ 2 + 1

/-- Rubin–Silverberg auxiliary factor `A₁(t) = t⁴ + 1`. -/
def rsA1 : Polynomial ℤ := X ^ 4 + 1

/-- Rubin–Silverberg auxiliary factor `A₋₁(t) = t⁴ + 6t² + 1`. -/
def rsAm1 : Polynomial ℤ := X ^ 4 + 6 * X ^ 2 + 1

/-- Rubin–Silverberg degree-12 polynomial `g(t) = 6 A₀(t) A₁(t) A₋₁(t)`. -/
def rubinSilverbergG : Polynomial ℤ := 6 * rsA0 * rsA1 * rsAm1

theorem rs_curve_eq₁ {K : Type*} [Field K] (_h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    {d t w : K} (ht : t ^ 2 + 1 ≠ 0)
    (hw : d * w ^ 2 = (rubinSilverbergG.map (Int.castRingHom K)).eval t) :
    let x := -d * ((t ^ 4 - 6 * t ^ 2 + 1) / (3 * (t ^ 2 + 1) ^ 2))
    let y := 2 * d ^ 2 * w / (9 * (t ^ 2 + 1) ^ 3)
    (cmCurve.twistCurve d).toAffine.Equation x y := by
  have hw' : d * w ^ 2 = 6 * (t ^ 4 - 6 * t ^ 2 + 1) * (t ^ 4 + 1) * (t ^ 4 + 6 * t ^ 2 + 1) := by
    simpa [rubinSilverbergG, rsA0, rsA1, rsAm1] using hw
  rw [cmCurve, EllipticModelℤ.twistCurve, WeierstrassCurve.Affine.equation_iff]
  dsimp only [Int.cast_neg, Int.cast_one, Int.cast_zero]
  have h9 : (9 : K) ≠ 0 := fun h ↦ mul_ne_zero h3 h3 (by linear_combination h)
  field_simp [mul_ne_zero h3 (pow_ne_zero 2 ht), mul_ne_zero h9 (pow_ne_zero 3 ht)]
  linear_combination 108 * d ^ 3 * hw'

theorem rs_curve_eq₂ {K : Type*} [Field K] (_h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    {d t w : K} (ht : t ^ 2 - 1 ≠ 0)
    (hw : d * w ^ 2 = (rubinSilverbergG.map (Int.castRingHom K)).eval t) :
    let x := -d * ((t ^ 4 + 6 * t ^ 2 + 1) / (3 * (t ^ 2 - 1) ^ 2))
    let y := 2 * d ^ 2 * w / (9 * (t ^ 2 - 1) ^ 3)
    (cmCurve.twistCurve d).toAffine.Equation x y := by
  have hw' : d * w ^ 2 = 6 * (t ^ 4 - 6 * t ^ 2 + 1) * (t ^ 4 + 1) * (t ^ 4 + 6 * t ^ 2 + 1) := by
    simpa [rubinSilverbergG, rsA0, rsA1, rsAm1] using hw
  rw [cmCurve, EllipticModelℤ.twistCurve, WeierstrassCurve.Affine.equation_iff]
  dsimp only [Int.cast_neg, Int.cast_one, Int.cast_zero]
  have h9 : (9 : K) ≠ 0 := fun h ↦ mul_ne_zero h3 h3 (by linear_combination h)
  field_simp [mul_ne_zero h3 (pow_ne_zero 2 ht), mul_ne_zero h9 (pow_ne_zero 3 ht)]
  linear_combination 108 * d ^ 3 * hw'

theorem rs_curve_eq₃ {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    {d t w : K} (ht : t ≠ 0)
    (hw : d * w ^ 2 = (rubinSilverbergG.map (Int.castRingHom K)).eval t) :
    let x := d * ((t ^ 4 + 1) / (6 * t ^ 2))
    let y := d ^ 2 * w / (36 * t ^ 3)
    (cmCurve.twistCurve d).toAffine.Equation x y := by
  have hw' : d * w ^ 2 = 6 * (t ^ 4 - 6 * t ^ 2 + 1) * (t ^ 4 + 1) * (t ^ 4 + 6 * t ^ 2 + 1) := by
    simpa [rubinSilverbergG, rsA0, rsA1, rsAm1] using hw
  rw [cmCurve, EllipticModelℤ.twistCurve, WeierstrassCurve.Affine.equation_iff]
  dsimp only [Int.cast_neg, Int.cast_one, Int.cast_zero]
  have h6 : (6 : K) ≠ 0 := fun h ↦ mul_ne_zero h2 h3 (by linear_combination h)
  have h36 : (36 : K) ≠ 0 := fun h ↦ mul_ne_zero h6 h6 (by linear_combination h)
  field_simp [mul_ne_zero h6 (pow_ne_zero 2 ht), mul_ne_zero h36 (pow_ne_zero 3 ht)]
  linear_combination 216 * d ^ 3 * hw'

section RSPoints

variable {K : Type*} [Field K] (d : K) [(cmCurve.twistCurve d).IsElliptic]
  (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) {t w : K} (ht : t * (t ^ 4 - 1) ≠ 0)
  (hw : d * w ^ 2 = (rubinSilverbergG.map (Int.castRingHom K)).eval t)

/-- First Rubin–Silverberg point morphism `ϕ₁(t, w)` mapped into `y² = x³ - d² x`. -/
def rsPoint₁ : (cmCurve.twistCurve d).toAffine.Point :=
  WeierstrassCurve.Affine.Point.mk
    (rs_curve_eq₁ h2 h3 (fun h ↦ (mul_ne_zero_iff.mp ht).2 (by linear_combination (t ^ 2 - 1) * h)) hw)

/-- Second Rubin–Silverberg point morphism `ϕ₂(t, w)` mapped into `y² = x³ - d² x`. -/
def rsPoint₂ : (cmCurve.twistCurve d).toAffine.Point :=
  WeierstrassCurve.Affine.Point.mk
    (rs_curve_eq₂ h2 h3 (fun h ↦ (mul_ne_zero_iff.mp ht).2 (by linear_combination (t ^ 2 + 1) * h)) hw)

/-- Third Rubin–Silverberg point morphism `ϕ₃(t, w)` mapped into `y² = x³ - d² x`. -/
def rsPoint₃ : (cmCurve.twistCurve d).toAffine.Point :=
  WeierstrassCurve.Affine.Point.mk (rs_curve_eq₃ h2 h3 (mul_ne_zero_iff.mp ht).1 hw)

end RSPoints

end CurveFormulas

/-! ## The Sole Remaining Approved External Assumption -/

/-- **Citation 6: Magma finite check `[10]`**.
Strictly limited to primes `7 < p < 10¹⁰` with `p ≡ 1 (mod 4)`, twists `d ∈ 𝔽_pˣ` having
`n₁ = #G / exp(G) > 2`, excluding `(p, d) ∈ {(17, 1), (37, 2), (41, 1)}` (up to squares).
Asserts existence of a parameter `(t, w)` on Rubin–Silverberg's curve `C_d` with `t(t⁴ - 1)w ≠ 0`
whose images together with `E_d(𝔽_p)[2]` generate `E_d(𝔽_p)`.
All remaining cases (`p ≥ 10¹⁰`, `(17,1)/(37,2)/(41,1)`, `n₁ = 2`, `p ≡ 3 (mod 4)`, `p ∈ {2,3,5,7}`)
are proved directly in `Kummer/Section8/ExplicitCM.lean`. -/
class MagmaCMFiniteCheck : Prop where
  cm_finite_range_generation :
    ∀ (p : ℕ) [Fact p.Prime] (hp7 : 7 < p),
      p < 10 ^ 10 → p % 4 = 1 →
      ∀ d : (ZMod p)ˣ,
        have hp_good : cmCurve.HasGoodReductionAt p := by
          refine ⟨Fact.out, ?_⟩
          intro hdvd
          have hd64 : p ∣ 2 ^ 6 := by
            have : (p : ℤ) ∣ ((2 ^ 6 : ℕ) : ℤ) := by
              simpa [cmCurve, EllipticModelℤ.discr] using hdvd
            exact Int.ofNat_dvd.mp this
          have hd2 : p ∣ 2 := (Fact.out : p.Prime).dvd_of_dvd_pow hd64
          have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hd2
          omega
        haveI : (cmCurve.twistCurve (d : ZMod p)).IsElliptic :=
          cmCurve.isElliptic_twist_zmod hp_good d.ne_zero
        2 < Nat.card (cmCurve.twistCurve (d : ZMod p)).toAffine.Point /
              AddMonoid.exponent (cmCurve.twistCurve (d : ZMod p)).toAffine.Point →
        ¬ (p = 17 ∧ IsSquare (d : ZMod p)) →
        ¬ (p = 37 ∧ IsSquare ((d : ZMod p) / 2)) →
        ¬ (p = 41 ∧ IsSquare (d : ZMod p)) →
        ∃ (t w : ZMod p) (ht : t * (t ^ 4 - 1) ≠ 0)
          (hw : (d : ZMod p) * w ^ 2 = (rubinSilverbergG.map (Int.castRingHom (ZMod p))).eval t),
          have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod (by omega)
          have h3 : (3 : ZMod p) ≠ 0 := by
            intro h
            have h3' : ((3 : ℕ) : ZMod p) = 0 := by simpa using h
            have hdvd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp h3'
            have hle : p ≤ 3 := Nat.le_of_dvd (by decide) hdvd
            omega
          AddSubgroup.closure
            ({rsPoint₁ (d : ZMod p) h2 h3 ht hw,
              rsPoint₂ (d : ZMod p) h2 h3 ht hw,
              rsPoint₃ (d : ZMod p) h2 h3 ht hw} ∪
              {P : (cmCurve.twistCurve (d : ZMod p)).toAffine.Point | 2 • P = 0}) = ⊤

end Kummer
