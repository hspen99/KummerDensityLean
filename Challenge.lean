/-
Copyright (c) 2026 Kummer Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Topology.Algebra.Projectivization
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Divisor.Sum
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.ComplexMultiplication
public import TauCeti.AlgebraicGeometry.EllipticCurve.PointCount
public import TauCeti.FieldTheory.FunctionField.Divisor.Conorm

/-!
# Main Theorem Statements

Standalone statements of the main theorems from Konstantinou–Navone–Spencer (*On the $p$-adic
density of rational points on split Kummer surfaces*), stated without importing `Kummer`.
-/

@[expose] public section

namespace KummerChallenge

open Filter Polynomial Topology
open scoped Classical LinearAlgebra.Projectivization WeierstrassCurve

/-! ## Elliptic curves -/

/-- Short Weierstrass discriminant condition `4a³ + 27b² ≠ 0` over `ℚ`. -/
def IsEllipticDiscr (a b : ℤ) : Prop :=
  4 * a ^ 3 + 27 * b ^ 2 ≠ 0

/-- Discriminant `-16(4a³ + 27b²)` of the short Weierstrass model `y² = x³ + ax + b`. -/
def discrInt (a b : ℤ) : ℤ :=
  -16 * (4 * a ^ 3 + 27 * b ^ 2)

/-- The short Weierstrass curve `y² = x³ + ax + b` over a commutative ring `R`. -/
def shortWeierstrass (R : Type*) [CommRing R] (a b : ℤ) : WeierstrassCurve R :=
  ⟨0, 0, 0, a, b⟩

/-- The quadratic twist `y² = x³ + a d² x + b d³` of `y² = x³ + ax + b` by `d`. -/
def twistWeierstrass {R : Type*} [CommRing R] (a b : ℤ) (d : R) : WeierstrassCurve R :=
  ⟨0, 0, 0, (a : R) * d ^ 2, (b : R) * d ^ 3⟩

/-- `y² = x³ + ax + b` has good reduction at the prime `p`. -/
def HasGoodReductionAt (a b : ℤ) (p : ℕ) : Prop :=
  p.Prime ∧ ¬ ((p : ℤ) ∣ discrInt a b)

/-- `y² = x³ + ax + b` has no geometric complex multiplication over `ℚ`. -/
def IsNonCM (a b : ℤ) : Prop :=
  ∀ [(shortWeierstrass ℚ a b).IsElliptic], ¬ (shortWeierstrass ℚ a b).HasGeometricCM

/-- Trace of Frobenius `a_p(E)` at a prime `p` of good reduction (and `0` otherwise). -/
noncomputable def frobeniusTrace (a b : ℤ) (p : ℕ) : ℤ :=
  if hp : p.Prime then
    haveI : Fact p.Prime := ⟨hp⟩
    if _hgood : HasGoodReductionAt a b p then
      if hell : (shortWeierstrass (ZMod p) a b).IsElliptic then
        haveI : (shortWeierstrass (ZMod p) a b).IsElliptic := hell
        (shortWeierstrass (ZMod p) a b).frobeniusTrace
      else 0
    else 0
  else 0

/-! ## Projective Topology, Density, Rank, and Torsion -/

/-- Map an affine `ℚ_p`-point of `W` to `ℙ²(ℚ_p)` via `(x, y) ↦ [x : y : 1]` and
`0 ↦ [0 : 1 : 0]`. -/
noncomputable def pointToProj {p : ℕ} [Fact p.Prime] (W : WeierstrassCurve ℚ_[p]) :
    W.toAffine.Point → ℙ ℚ_[p] (Fin 3 → ℚ_[p]) :=
  fun P ↦
    @WeierstrassCurve.Affine.Point.recOn ℚ_[p] _ W.toAffine
      (fun _ ↦ ℙ ℚ_[p] (Fin 3 → ℚ_[p])) P
      (Projectivization.mk ℚ_[p] (![0, 1, 0] : Fin 3 → ℚ_[p])
        (fun h ↦ one_ne_zero (congrFun h 1 : (1 : ℚ_[p]) = 0)))
      (fun x y _ ↦ Projectivization.mk ℚ_[p] (![x, y, 1] : Fin 3 → ℚ_[p])
        (fun h ↦ one_ne_zero (congrFun h 2 : (1 : ℚ_[p]) = 0)))

/-- The `p`-adic topology on `W(ℚ_p)` induced from `ℙ²(ℚ_p)`. -/
@[instance_reducible]
noncomputable def topologicalSpacePadicPoint {p : ℕ} [Fact p.Prime]
    (W : WeierstrassCurve ℚ_[p]) : TopologicalSpace W.toAffine.Point :=
  TopologicalSpace.induced (pointToProj W) inferInstance

/-- `E_D(ℚ)` is dense in `E_D(ℚ_p)`. -/
def IsPadicDenseTwist (a b : ℤ) (p : ℕ) [Fact p.Prime] (D : ℚ) : Prop :=
  @Dense _ (topologicalSpacePadicPoint ((twistWeierstrass (R := ℚ) a b D) ⁄ ℚ_[p]))
    (Set.range (WeierstrassCurve.Affine.Point.baseChange
      (W' := twistWeierstrass (R := ℚ) a b D) ℚ ℚ_[p]))

/-- `E_D(ℚ)` is dense in `∏_{p ∈ S} E_D(ℚ_p)`. -/
def IsPadicDenseTwistProd (a b : ℤ) (S : Finset ℕ) [∀ p : S, Fact p.1.Prime] (D : ℚ) :
    Prop :=
  @Dense _ (Pi.topologicalSpace (t₂ := fun q : S ↦
      topologicalSpacePadicPoint ((twistWeierstrass (R := ℚ) a b D) ⁄ ℚ_[q.1])))
    (Set.range fun P : ((twistWeierstrass (R := ℚ) a b D) ⁄ ℚ).toAffine.Point ↦
      fun p : S ↦ WeierstrassCurve.Affine.Point.baseChange
        (W' := twistWeierstrass (R := ℚ) a b D) ℚ ℚ_[p.1] P)

/-- The set `S` of primes has natural density `δ`. -/
def HasPrimeNaturalDensity (S : Set ℕ) (δ : ℝ) : Prop :=
  Tendsto (fun N : ℕ ↦ (((Nat.primesLE N).filter (· ∈ S)).card : ℝ) / ((Nat.primesLE N).card : ℝ))
    atTop (𝓝 δ)

/-- The Mordell–Weil group `W(ℚ)` contains two `ℤ`-linearly independent points. -/
def HasRankAtLeastTwo (W : WeierstrassCurve ℚ) : Prop :=
  ∃ P Q : W.toAffine.Point, LinearIndependent ℤ ![P, Q]

/-! ## Smooth Minimal Desingularisation `Kum(E × E)` -/

/-- Homogenised cubic `F(u, v) = v (u³ + a u v² + b v³)` associated to `y² = x³ + ax + b`. -/
def homogCubic (a b : ℤ) (K : Type*) [CommRing K] (u v : K) : K :=
  v * (u ^ 3 + (a : K) * u * v ^ 2 + (b : K) * v ^ 3)

/-- Validity predicate for a homogeneous representative `((u₁, v₁), (u₂, v₂), (s₁, s₂))` of
`Kum(E × E)`. -/
def IsValidKumRep (a b : ℤ) (K : Type*) [CommRing K]
    (x : (K × K) × (K × K) × (K × K)) : Prop :=
  x.1 ≠ 0 ∧ x.2.1 ≠ 0 ∧ x.2.2 ≠ 0 ∧
    x.2.2.2 ^ 2 * homogCubic a b K x.1.1 x.1.2 =
      x.2.2.1 ^ 2 * homogCubic a b K x.2.1.1 x.2.1.2

/-- A representative `((u₁, v₁), (u₂, v₂), (s₁, s₂))` with `(uᵢ : vᵢ), (s₁ : s₂) ∈ ℙ¹` and
`s₂² F(u₁, v₁) = s₁² F(u₂, v₂)`, where `F(u, v) = v (u³ + a u v² + b v³)`. -/
def KumRep (a b : ℤ) (K : Type*) [CommRing K] : Type _ :=
  {x : (K × K) × (K × K) × (K × K) // IsValidKumRep a b K x}

/-- Equivalence relation on `KumRep` given by `(c₁, c₂, μ)`-scaling:
`(u₁, v₁) ↦ c₁(u₁, v₁)`, `(u₂, v₂) ↦ c₂(u₂, v₂)`, and `(s₁, s₂) ↦ (c₁² μ s₁, c₂² μ s₂)`
for `c₁, c₂, μ ∈ Kˣ`. -/
def kumRel (a b : ℤ) (K : Type*) [Field K] (x y : KumRep a b K) : Prop :=
  ∃ (c₁ c₂ μ : Kˣ),
    y.1.1.1 = (c₁ : K) * x.1.1.1 ∧ y.1.1.2 = (c₁ : K) * x.1.1.2 ∧
    y.1.2.1.1 = (c₂ : K) * x.1.2.1.1 ∧ y.1.2.1.2 = (c₂ : K) * x.1.2.1.2 ∧
    y.1.2.2.1 = (c₁ : K) ^ 2 * (μ : K) * x.1.2.2.1 ∧
    y.1.2.2.2 = (c₂ : K) ^ 2 * (μ : K) * x.1.2.2.2

/-- The smooth minimal desingularisation `Kum(E × E)` over a field `K`. -/
def KumPoint (a b : ℤ) (K : Type*) [Field K] : Type _ :=
  Quot (kumRel a b K)

/-- The `p`-adic subspace topology on `KumRep a b ℚ_[p]`. -/
noncomputable instance instTopologicalSpaceKumRep (a b : ℤ) (p : ℕ) [Fact p.Prime] :
    TopologicalSpace (KumRep a b ℚ_[p]) :=
  TopologicalSpace.induced
    (Subtype.val : KumRep a b ℚ_[p] → (ℚ_[p] × ℚ_[p]) × (ℚ_[p] × ℚ_[p]) × (ℚ_[p] × ℚ_[p]))
    inferInstance

/-- The `p`-adic quotient topology on `KumPoint a b ℚ_[p]`. -/
noncomputable instance instTopologicalSpaceKumPoint (a b : ℤ) (p : ℕ) [Fact p.Prime] :
    TopologicalSpace (KumPoint a b ℚ_[p]) :=
  TopologicalSpace.coinduced (Quot.mk (kumRel a b ℚ_[p])) inferInstance

/-- Apply `f` to all six coordinates of a representative. -/
def mapCoords {K L : Type*} (f : K → L) (x : (K × K) × (K × K) × (K × K)) :
    (L × L) × (L × L) × (L × L) :=
  ((f x.1.1, f x.1.2), (f x.2.1.1, f x.2.1.2), (f x.2.2.1, f x.2.2.2))

/-- The image of `Kum(E × E)(ℚ)` in `Kum(E × E)(ℚ_p)`: the classes having a representative
with rational coordinates. -/
def rationalKumPoints (a b : ℤ) (p : ℕ) [Fact p.Prime] : Set (KumPoint a b ℚ_[p]) :=
  {Q | ∃ (x : KumRep a b ℚ)
      (hx : IsValidKumRep a b ℚ_[p] (mapCoords (algebraMap ℚ ℚ_[p]) x.1)),
    Quot.mk (kumRel a b ℚ_[p]) ⟨mapCoords (algebraMap ℚ ℚ_[p]) x.1, hx⟩ = Q}

/-- `Kum(E × E)(ℚ)` is dense in `∏_{p ∈ S} Kum(E × E)(ℚ_p)`. -/
def DenseInKummerProd (a b : ℤ) (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) : Prop :=
  haveI : ∀ p : S, Fact p.1.Prime := fun p ↦ ⟨hS p.1 p.2⟩
  Dense {Q : ∀ p : S, KumPoint a b ℚ_[p.1] | ∃ x : KumRep a b ℚ, ∀ p : S,
    ∃ hx : IsValidKumRep a b ℚ_[p.1] (mapCoords (algebraMap ℚ ℚ_[p.1]) x.1),
      Quot.mk (kumRel a b ℚ_[p.1]) ⟨mapCoords (algebraMap ℚ ℚ_[p.1]) x.1, hx⟩ = Q p}

/-! ## Explicit Curve Polynomials & Pure-Term External Assumption Propositions -/

noncomputable section CurveFormulas

/-- First Rubin–Silverberg quartic factor `t⁴ - 6t² + 1`. -/
def rsA0 : Polynomial ℤ := X ^ 4 - 6 * X ^ 2 + 1

/-- Second Rubin–Silverberg quartic factor `t⁴ + 1`. -/
def rsA1 : Polynomial ℤ := X ^ 4 + 1

/-- Third Rubin–Silverberg quartic factor `t⁴ + 6t² + 1`. -/
def rsAm1 : Polynomial ℤ := X ^ 4 + 6 * X ^ 2 + 1

/-- Rubin–Silverberg hyperelliptic polynomial `6 (t⁴ - 6t² + 1)(t⁴ + 1)(t⁴ + 6t² + 1)`. -/
def rubinSilverbergG : Polynomial ℤ := 6 * rsA0 * rsA1 * rsAm1

/-- Defining polynomial `w² - d · g(t)` of the quadratic twist `C_d` over `K(t)`. -/
def twistCurvePoly (K : Type*) [Field K] (gK : K[X]) (d : K) : Polynomial (RatFunc K) :=
  Polynomial.X ^ 2 -
    Polynomial.C (algebraMap K (RatFunc K) d * algebraMap K[X] (RatFunc K) gK)

end CurveFormulas

/-- **Magma finite check `[10]`** (pure `Prop`, strictly restricted to
`7 < p < 10^10`, `p % 4 = 1`, `n₁ > 2`, excluding `(17, 1), (37, 2), (41, 1)`). -/
def MagmaCMFiniteCheckProp : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 7 < p → p < 10 ^ 10 → p % 4 = 1 →
    ∀ d : (ZMod p)ˣ,
      ∀ [(twistWeierstrass (R := ZMod p) (-1) 0 (d : ZMod p)).IsElliptic],
      2 < Nat.card (twistWeierstrass (R := ZMod p) (-1) 0 (d : ZMod p)).toAffine.Point /
            AddMonoid.exponent (twistWeierstrass (R := ZMod p) (-1) 0 (d : ZMod p)).toAffine.Point →
      ¬ (p = 17 ∧ IsSquare (d : ZMod p)) →
      ¬ (p = 37 ∧ IsSquare ((d : ZMod p) / 2)) →
      ¬ (p = 41 ∧ IsSquare (d : ZMod p)) →
      ∃ (t w : ZMod p)
        (P₁ P₂ P₃ : (twistWeierstrass (R := ZMod p) (-1) 0 (d : ZMod p)).toAffine.Point),
        t * (t ^ 4 - 1) ≠ 0 ∧
        (d : ZMod p) * w ^ 2 = (rubinSilverbergG.map (Int.castRingHom (ZMod p))).eval t ∧
        (∃ hns₁, P₁ = WeierstrassCurve.Affine.Point.some
          (-(d : ZMod p) * ((t ^ 4 - 6 * t ^ 2 + 1) / (3 * (t ^ 2 + 1) ^ 2)))
          (2 * (d : ZMod p) ^ 2 * w / (9 * (t ^ 2 + 1) ^ 3)) hns₁) ∧
        (∃ hns₂, P₂ = WeierstrassCurve.Affine.Point.some
          (-(d : ZMod p) * ((t ^ 4 + 6 * t ^ 2 + 1) / (3 * (t ^ 2 - 1) ^ 2)))
          (2 * (d : ZMod p) ^ 2 * w / (9 * (t ^ 2 - 1) ^ 3)) hns₂) ∧
        (∃ hns₃, P₃ = WeierstrassCurve.Affine.Point.some
          ((d : ZMod p) * ((t ^ 4 + 1) / (6 * t ^ 2)))
          ((d : ZMod p) ^ 2 * w / (36 * t ^ 3)) hns₃) ∧
        AddSubgroup.closure
          ({P₁, P₂, P₃} ∪
            {P : (twistWeierstrass (R := ZMod p) (-1) 0 (d : ZMod p)).toAffine.Point |
              2 • P = 0}) = ⊤

/-! ## Hypotheses (H0)–(H3) -/

/-- The rational function `num / den ∈ K(t)` for integer polynomials `num`, `den`. -/
noncomputable def intRatFunc (K : Type*) [Field K] (num den : ℤ[X]) : RatFunc K :=
  algebraMap K[X] (RatFunc K) (num.map (Int.castRingHom K)) /
    algebraMap K[X] (RatFunc K) (den.map (Int.castRingHom K))

/-- `(H0)`: the hyperelliptic curve `C : w² = g(t)` over `ℚ`, of genus `≥ 2`. -/
structure HyperellipticData where
  g : ℤ[X]
  genus : ℕ
  two_le_genus : 2 ≤ genus
  squarefree : Squarefree (g.map (Int.castRingHom ℚ))
  natDegree_eq : g.natDegree = 2 * genus + 1 ∨ g.natDegree = 2 * genus + 2

/-- `C` has good reduction at `p`. -/
def HyperellipticData.GoodReductionAt (C : HyperellipticData) (p : ℕ) : Prop :=
  p.Prime ∧ 2 < p ∧ ¬ (p : ℤ) ∣ C.g.leadingCoeff ∧
    Squarefree (C.g.map (Int.castRingHom (ZMod p)))

/-- `(H1)`: an odd non-constant morphism `C → E`, `(t, w) ↦ (x(t), r(t) · w)`. -/
structure OddMorphism (a b : ℤ) (g : ℤ[X]) where
  xNum : ℤ[X]
  xDen : ℤ[X]
  rNum : ℤ[X]
  rDen : ℤ[X]
  xDen_ne_zero : xDen ≠ 0
  rDen_ne_zero : rDen ≠ 0
  x_ne_const : ∀ c : ℚ, intRatFunc ℚ xNum xDen ≠ RatFunc.C c
  eqn : intRatFunc ℚ xNum xDen ^ 3 + RatFunc.C (a : ℚ) * intRatFunc ℚ xNum xDen +
      RatFunc.C (b : ℚ) =
    algebraMap ℚ[X] (RatFunc ℚ) (g.map (Int.castRingHom ℚ)) * intRatFunc ℚ rNum rDen ^ 2

/-- `ϕ` has good reduction at `p`: its denominators stay nonzero and the reduction of `x(t)`
keeps its degree. -/
def OddMorphism.GoodReductionAt {a b : ℤ} {g : ℤ[X]} (ϕ : OddMorphism a b g) (p : ℕ) : Prop :=
  ¬ (p : ℤ) ∣ ϕ.xDen.leadingCoeff ∧ ¬ (p : ℤ) ∣ ϕ.rDen.leadingCoeff ∧
  IsCoprime (ϕ.xNum.map (Int.castRingHom ℚ)) (ϕ.xDen.map (Int.castRingHom ℚ)) ∧
  IsCoprime (ϕ.xNum.map (Int.castRingHom (ZMod p))) (ϕ.xDen.map (Int.castRingHom (ZMod p))) ∧
  max (ϕ.xNum.map (Int.castRingHom (ZMod p))).natDegree
      (ϕ.xDen.map (Int.castRingHom (ZMod p))).natDegree =
    max (ϕ.xNum.map (Int.castRingHom ℚ)).natDegree (ϕ.xDen.map (Int.castRingHom ℚ)).natDegree

/-- Technical hypotheses on the cover `φ : k(E) → F` needed to define pullback and pushforward:
`F / k(E)` is finite, and the integral closure of `k[E]` in `F` is a finite, torsion-free
Dedekind domain with fraction field `F`. -/
def CoverHyps {k F : Type*} [Field k] [Field F] [Algebra k F]
    (W : WeierstrassCurve.Affine k) [W.IsElliptic] (φ : W.FunctionField →ₐ[k] F) : Prop :=
  (letI : Algebra W.FunctionField F := φ.toRingHom.toAlgebra;
    FiniteDimensional W.FunctionField F) ∧
  (letI : Algebra W.CoordinateRing F :=
      (φ.toRingHom.comp (algebraMap W.CoordinateRing W.FunctionField)).toAlgebra;
    IsDedekindDomain (integralClosure W.CoordinateRing F) ∧
      Module.Finite W.CoordinateRing (integralClosure W.CoordinateRing F) ∧
      Module.IsTorsionFree W.CoordinateRing (integralClosure W.CoordinateRing F) ∧
      IsFractionRing (integralClosure W.CoordinateRing F) F)

/-- Pullback `E(k) →+ Cl(F)` along `φ : k(E) →ₐ[k] F`. -/
noncomputable def oddPullbackHom {k F : Type*} [Field k] [Field F] [Algebra k F]
    (W : WeierstrassCurve.Affine k) [W.IsElliptic]
    (hF : TauCeti.IsFunctionField k F)
    (φ : W.FunctionField →ₐ[k] F)
    (h : CoverHyps W φ) :
    W.Point →+ (TauCeti.Place.orderSystem hF).ClassGroup :=
  letI : Algebra W.FunctionField F := φ.toRingHom.toAlgebra
  haveI : IsScalarTower k W.FunctionField F :=
    IsScalarTower.of_algebraMap_eq fun x ↦ (φ.commutes x).symm
  haveI : FiniteDimensional W.FunctionField F := h.1
  haveI : Algebra.IsIntegral W.FunctionField F := Algebra.IsIntegral.of_finite _ _
  (TauCeti.Divisor.conormClassGroup k F W.isFunctionField hF).comp
    ((TauCeti.Divisor.degreeClass W.isFunctionField).ker.subtype.comp
      W.pointEquivDegreeZeroDivisorClass.toAddMonoidHom)

/-- Pushforward `Cl⁰(F) →+ E(k)` along `φ : k(E) →ₐ[k] F`. -/
noncomputable def oddPushforwardHom {k F : Type*} [Field k] [Field F] [Algebra k F]
    (W : WeierstrassCurve.Affine k) [W.IsElliptic]
    (hF : TauCeti.IsFunctionField k F)
    (φ : W.FunctionField →ₐ[k] F)
    (h : CoverHyps W φ) :
    (TauCeti.Divisor.degreeClass hF).ker →+ W.Point :=
  letI : Algebra W.FunctionField F := φ.toRingHom.toAlgebra
  letI : Algebra W.CoordinateRing F :=
    (φ.toRingHom.comp (algebraMap W.CoordinateRing W.FunctionField)).toAlgebra
  haveI : IsScalarTower W.CoordinateRing W.FunctionField F :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let S := integralClosure W.CoordinateRing F
  let kS : k →+* S := (algebraMap W.CoordinateRing S).comp (algebraMap k W.CoordinateRing)
  letI : Algebra k S := kS.toAlgebra
  haveI : IsDedekindDomain S := h.2.1
  haveI : Module.Finite W.CoordinateRing S := h.2.2.1
  haveI : Module.IsTorsionFree W.CoordinateRing S := h.2.2.2.1
  haveI : IsFractionRing S F := h.2.2.2.2
  haveI : IsScalarTower k W.FunctionField F :=
    IsScalarTower.of_algebraMap_eq fun x ↦ (φ.commutes x).symm
  haveI : IsScalarTower k S F :=
    IsScalarTower.of_algebraMap_eq fun x ↦
      calc
        algebraMap k F x
          = algebraMap W.FunctionField F (algebraMap k W.FunctionField x) :=
              IsScalarTower.algebraMap_apply k W.FunctionField F x
        _ = algebraMap W.FunctionField F
              (algebraMap W.CoordinateRing W.FunctionField (algebraMap k W.CoordinateRing x)) :=
              congrArg (algebraMap W.FunctionField F)
                (IsScalarTower.algebraMap_apply k W.CoordinateRing W.FunctionField x)
        _ = algebraMap W.CoordinateRing F (algebraMap k W.CoordinateRing x) :=
              (IsScalarTower.algebraMap_apply W.CoordinateRing W.FunctionField F
                (algebraMap k W.CoordinateRing x)).symm
        _ = algebraMap S F (algebraMap W.CoordinateRing S (algebraMap k W.CoordinateRing x)) :=
              IsScalarTower.algebraMap_apply W.CoordinateRing S F
                (algebraMap k W.CoordinateRing x)
  (WeierstrassCurve.Affine.Point.toClassEquiv (W := W)).symm.toAddMonoidHom.comp
    ((ClassGroup.relNorm W.CoordinateRing).toAdditive.comp
      ((TauCeti.Divisor.classGroupHom S hF).comp (TauCeti.Divisor.degreeClass hF).ker.subtype))

/-- `(H2)`+`(H3)` at `p`: over `k = 𝔽̄_p` with `F = k(C)`, for the reductions `φ₁, φ₂` of
`ϕ₁, ϕ₂`, the pushforward `(v₁, v₂) : Cl⁰(F) → E(k)²` is surjective and the pullback
`u₁ + u₂ : E(k)² → Cl(F)` is injective. (`E` is written `twistWeierstrass a b 1` to match
`Kummer.EllipticModelℤ.twistCurve 1`.) -/
def JacobianCondition (a b : ℤ) (C : HyperellipticData) (ϕ₁ ϕ₂ : OddMorphism a b C.g)
    (p : ℕ) [Fact p.Prime] : Prop :=
  let k := AlgebraicClosure (ZMod p)
  let f := twistCurvePoly k (C.g.map (Int.castRingHom k)) 1
  let F := AdjoinRoot f
  let W := (twistWeierstrass (R := k) a b (1 : k)).toAffine
  ∀ [W.IsElliptic] [Fact (Irreducible f)] (hF : TauCeti.IsFunctionField k F)
    (φ₁ φ₂ : W.FunctionField →ₐ[k] F),
    φ₁ W.genericX = algebraMap (RatFunc k) F (intRatFunc k ϕ₁.xNum ϕ₁.xDen) →
    φ₁ W.genericY = algebraMap (RatFunc k) F (intRatFunc k ϕ₁.rNum ϕ₁.rDen) * AdjoinRoot.root f →
    φ₂ W.genericX = algebraMap (RatFunc k) F (intRatFunc k ϕ₂.xNum ϕ₂.xDen) →
    φ₂ W.genericY = algebraMap (RatFunc k) F (intRatFunc k ϕ₂.rNum ϕ₂.rDen) * AdjoinRoot.root f →
    ∀ (h₁ : CoverHyps W φ₁) (h₂ : CoverHyps W φ₂),
      Function.Surjective
          ((oddPushforwardHom W hF φ₁ h₁).prod (oddPushforwardHom W hF φ₂ h₂)) ∧
        Function.Injective ((oddPullbackHom W hF φ₁ h₁).coprod (oddPullbackHom W hF φ₂ h₂))

/-! ## Main Theorem Statements (`theorem_1_1` .. `theorem_1_8`) -/

/-- **Theorem 1.1.** For a non-CM elliptic curve `E : y² = x³ + ax + b`, `Kum(E × E)(ℚ)` is
`p`-adically dense in `Kum(E × E)(ℚ_p)` for all sufficiently large primes `p` with
`a_p(E) ≠ ±1`. -/
theorem theorem_1_1
    (a b : ℤ) (hdiscr : IsEllipticDiscr a b) (hnoncm : IsNonCM a b) :
    ∃ P₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], P₀ ≤ p →
      frobeniusTrace a b p ≠ 1 → frobeniusTrace a b p ≠ -1 →
      Dense (rationalKumPoints a b p) := sorry

/-- **Theorem 1.1 (density one).** For a non-CM elliptic curve `E : y² = x³ + ax + b`, the set of
primes `p` at which `Kum(E × E)(ℚ)` is `p`-adically dense has natural density `1`. -/
theorem theorem_1_1_density_one
    (a b : ℤ) (hdiscr : IsEllipticDiscr a b) (hnoncm : IsNonCM a b) :
    HasPrimeNaturalDensity
      {p : ℕ | p.Prime ∧ ∀ [Fact p.Prime],
        Dense (rationalKumPoints a b p)} 1 := sorry

/-- **Theorem 1.2.** If `E : y² = x³ + ax + b` is non-CM and has a nontrivial rational `2`-torsion
point, then `Kum(E × E)(ℚ)` is `p`-adically dense in `Kum(E × E)(ℚ_p)` for all sufficiently large
primes `p`. -/
theorem theorem_1_2
    (a b : ℤ) (hdiscr : IsEllipticDiscr a b) (hnoncm : IsNonCM a b)
    (h2T : ∃ T : (shortWeierstrass ℚ a b).toAffine.Point, T ≠ 0 ∧ (2 : ℕ) • T = 0) :
    ∃ P₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], P₀ ≤ p →
      Dense (rationalKumPoints a b p) := sorry

/-- **Theorem 1.3.** If `E : y² = x³ + ax + b` is non-CM with trivial rational `2`-torsion, there
is an infinite set `S` of primes of good reduction such that `Kum(E × E)(ℚ)` is dense in
`∏_{p ∈ S_fin} Kum(E × E)(ℚ_p)` for every finite subset `S_fin ⊆ S`. -/
theorem theorem_1_3
    (a b : ℤ) (hdiscr : IsEllipticDiscr a b) (hnoncm : IsNonCM a b)
    (h2tor : ∀ T : (shortWeierstrass ℚ a b).toAffine.Point, (2 : ℕ) • T = 0 → T = 0) :
    ∃ S : Set ℕ, S.Infinite ∧ (∀ p ∈ S, HasGoodReductionAt a b p) ∧
      ∀ (S_fin : Finset ℕ), (S_fin : Set ℕ) ⊆ S →
        ∀ (hS : ∀ p ∈ S_fin, p.Prime), DenseInKummerProd a b S_fin hS := sorry

/-- **Theorem 1.4 (`[MagmaCMFiniteCheck]` only).** For `E : y² = x³ - x`, `Kum(E × E)(ℚ)` is
`p`-adically dense in `Kum(E × E)(ℚ_p)` for every prime `p`. -/
theorem theorem_1_4
    (hMagma : MagmaCMFiniteCheckProp) :
    ∀ (p : ℕ) [Fact p.Prime],
      Dense (rationalKumPoints (-1) 0 p) := sorry

/-- **Theorem 1.6.** Multi-prime density on `Kum(E × E)` follows if every tuple of local square
classes `(d_p)_{p ∈ S}` is represented by a rational `D ≠ 0` whose twist `E_D(ℚ)` is dense in
`∏_{p ∈ S} E_D(ℚ_p)`. -/
theorem theorem_1_6
    (a b : ℤ) (hdiscr : IsEllipticDiscr a b)
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (h : haveI : ∀ p : S, Fact p.1.Prime := fun p ↦ ⟨hS p.1 p.2⟩
      ∀ (d : ∀ p : S, ℚ_[p.1]), (∀ p, d p ≠ 0) →
      ∃ D : ℚ, D ≠ 0 ∧
        (∀ p : S, IsSquare (d p / (D : ℚ_[p.1]))) ∧
        IsPadicDenseTwistProd a b S D) :
    DenseInKummerProd a b S hS := sorry

/-- **Theorem 1.7.** Let `E : y² = x³ + ax + b` be an elliptic curve without CM, `C` a
hyperelliptic curve `(H0)`, and `ϕ₁, ϕ₂ : C → E` odd morphisms `(H1)`, such that for all primes
`p ≥ P₀`, `C` and the `ϕᵢ` have good reduction `(H2)` and the Jacobian condition `(H2)`+`(H3)`
holds over `𝔽̄_p`. Then `Kum(E × E)(ℚ)` is dense in `Kum(E × E)(ℚ_p)` for all sufficiently
large `p` with `a_p(E) ≠ ±1`. -/
theorem theorem_1_7
    (a b : ℤ) (hdiscr : IsEllipticDiscr a b) (hnoncm : IsNonCM a b)
    (C : HyperellipticData) (ϕ₁ ϕ₂ : OddMorphism a b C.g) (P₀ : ℕ)
    (hgood : ∀ p ≥ P₀, p.Prime →
      C.GoodReductionAt p ∧ ϕ₁.GoodReductionAt p ∧ ϕ₂.GoodReductionAt p)
    (hjac : ∀ p ≥ P₀, ∀ [Fact p.Prime], JacobianCondition a b C ϕ₁ ϕ₂ p) :
    ∃ P₁ : ℕ, ∀ (p : ℕ) [Fact p.Prime], P₁ ≤ p →
      frobeniusTrace a b p ≠ 1 → frobeniusTrace a b p ≠ -1 →
      Dense (rationalKumPoints a b p) := sorry

/-- **Theorem 1.8.** For a non-CM elliptic curve `E : y² = x³ + ax + b` and all sufficiently large
primes `p` with `a_p(E) ≠ 1`, the count of squarefree `D` with `0 < |D| < T`,
`rank E_D(ℚ) ≥ 2`, and `E_D(ℚ)` dense in `E_D(ℚ_p)` is `≫_{E, p} T^{1/7} / (log T)²`. -/
theorem theorem_1_8
    (a b : ℤ) (hdiscr : IsEllipticDiscr a b) (hnoncm : IsNonCM a b) :
    ∃ P₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], P₀ ≤ p → frobeniusTrace a b p ≠ 1 →
      ∃ C : ℝ, 0 < C ∧ ∃ T₀ : ℝ, 2 ≤ T₀ ∧ ∀ T : ℝ, T₀ ≤ T →
        ∃ S : Finset ℤ,
          (∀ D ∈ S, Squarefree D ∧ 0 < |D| ∧ (|D| : ℝ) < T ∧
            HasRankAtLeastTwo (twistWeierstrass (R := ℚ) a b (D : ℚ)) ∧
            IsPadicDenseTwist a b p (D : ℚ)) ∧
          C * T ^ ((1 : ℝ) / 7) / (Real.log T) ^ 2 ≤ (S.card : ℝ) := sorry

end KummerChallenge
