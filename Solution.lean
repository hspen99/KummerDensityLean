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
import Kummer.MainResults

/-!
# Verified Main Theorems

Proves all main theorem statements from `Challenge.lean` (`namespace KummerChallenge`) by
bridging to the formalisation in `Kummer.MainResults`.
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

/-! ## Private Bridges (`KummerChallenge` ↔ `Kummer`) -/

section SolutionBridges

private def mkModel (a b : ℤ) (hdiscr : IsEllipticDiscr a b) : Kummer.EllipticModelℤ :=
  ⟨a, b, hdiscr⟩

private lemma ofChallengeNonCM (a b : ℤ) (hdiscr : IsEllipticDiscr a b) (h : IsNonCM a b) :
    (mkModel a b hdiscr).IsNonCM := by
  have : (shortWeierstrass ℚ a b).IsElliptic :=
    (mkModel a b hdiscr).isElliptic_of_charZero
  exact h

private lemma frobeniusTrace_eq (a b : ℤ) (hdiscr : IsEllipticDiscr a b) (p : ℕ) :
    Kummer.EllipticModelℤ.frobeniusTrace (mkModel a b hdiscr) p = frobeniusTrace a b p := by
  unfold Kummer.EllipticModelℤ.frobeniusTrace frobeniusTrace
  by_cases hp : p.Prime
  · have : Fact p.Prime := ⟨hp⟩
    by_cases hgood : HasGoodReductionAt a b p
    · have hgood' : (mkModel a b hdiscr).HasGoodReductionAt p := hgood
      have hell' : ((mkModel a b hdiscr).toWeierstrassCurve (ZMod p)).IsElliptic :=
        (mkModel a b hdiscr).isElliptic_zmod hgood'
      have hell : (shortWeierstrass (ZMod p) a b).IsElliptic := hell'
      simp only [dite_eq_left hp, dite_eq_left hgood, dite_eq_left hgood', dite_eq_left hell]
      rfl
    · have hgood' : ¬ (mkModel a b hdiscr).HasGoodReductionAt p := hgood
      simp [dite_eq_left hp, dite_eq_right hgood, dite_eq_right hgood']
  · simp [dite_eq_right hp]

private lemma topologicalSpacePadicPoint_eq {p : ℕ} [Fact p.Prime] (W : WeierstrassCurve ℚ_[p]) :
    Kummer.instTopologicalSpacePadicPoint W = topologicalSpacePadicPoint W := by
  have h : Kummer.pointToProj W = pointToProj W := by
    funext P
    cases P <;> rfl
  unfold Kummer.instTopologicalSpacePadicPoint topologicalSpacePadicPoint
  rw [h]

private lemma isPadicDenseTwist_iff (a b : ℤ) (hdiscr : IsEllipticDiscr a b)
    (p : ℕ) [Fact p.Prime] (D : ℚ) :
    Kummer.IsPadicDenseTwist (mkModel a b hdiscr) p D ↔ IsPadicDenseTwist a b p D := by
  dsimp [Kummer.IsPadicDenseTwist, IsPadicDenseTwist]
  rw [topologicalSpacePadicPoint_eq]
  rfl

private def toKumRep {E : Kummer.EllipticModelℤ} {K : Type*} [Field K]
    (x : Kummer.KumRep E K) : KumRep E.a E.b K :=
  ⟨x.1, x.2⟩

private def ofKumRep {E : Kummer.EllipticModelℤ} {K : Type*} [Field K]
    (x : KumRep E.a E.b K) : Kummer.KumRep E K :=
  ⟨x.1, x.2⟩

private def kumPointEquiv (E : Kummer.EllipticModelℤ) (K : Type*) [Field K] :
    Kummer.KumPoint E K ≃ KumPoint E.a E.b K where
  toFun := Quotient.lift (fun x ↦ Quot.mk (kumRel E.a E.b K) (toKumRep x)) fun _ _ h ↦
    Quot.sound (Kummer.kumSetoid_iff.mp h)
  invFun := Quot.lift (fun x ↦ Quotient.mk (Kummer.kumSetoid E K) (ofKumRep x)) fun _ _ h ↦
    Quotient.sound (Kummer.kumSetoid_iff.mpr h)
  left_inv R := Quotient.inductionOn R fun _ ↦ rfl
  right_inv R := Quot.inductionOn R fun _ ↦ rfl

private noncomputable def kumPointHomeo (E : Kummer.EllipticModelℤ) (p : ℕ) [Fact p.Prime] :
    Kummer.KumPoint E ℚ_[p] ≃ₜ KumPoint E.a E.b ℚ_[p] where
  toEquiv := kumPointEquiv E ℚ_[p]
  continuous_toFun := (Kummer.KumPoint.continuous_iff E p).mpr (by
    have hcomp : ((kumPointEquiv E ℚ_[p]).toFun ∘ Kummer.KumPoint.mk' E ℚ_[p]) =
        Quot.mk (kumRel E.a E.b ℚ_[p]) ∘ toKumRep := rfl
    rw [hcomp]
    exact continuous_quot_mk.comp (continuous_induced_dom.subtype_mk _))
  continuous_invFun := continuous_coinduced_dom.mpr (by
    have hcomp : ((kumPointEquiv E ℚ_[p]).invFun ∘ Quot.mk (kumRel E.a E.b ℚ_[p])) =
        Kummer.KumPoint.mk' E ℚ_[p] ∘ ofKumRep := rfl
    rw [hcomp]
    exact (Kummer.KumPoint.continuous_mk' E p).comp (continuous_induced_dom.subtype_mk _))

private lemma dense_rationalKumPoints_iff (E : Kummer.EllipticModelℤ) (p : ℕ) [Fact p.Prime] :
    Dense (Set.range (Kummer.KumPoint.map (E := E) (algebraMap ℚ ℚ_[p]))) ↔
      Dense (rationalKumPoints E.a E.b p) := by
  let h := kumPointHomeo E p
  have himg : h '' Set.range (Kummer.KumPoint.map (E := E) (algebraMap ℚ ℚ_[p])) =
      rationalKumPoints E.a E.b p := by
    ext Q
    constructor
    · rintro ⟨_, ⟨R, rfl⟩, rfl⟩
      induction R using Quotient.inductionOn with
      | _ x => exact ⟨⟨x.1, x.2⟩, _, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨_, ⟨Quotient.mk _ ⟨x.1, x.2⟩, rfl⟩, rfl⟩
  rw [← himg]
  refine ⟨fun hd ↦ h.surjective.denseRange.dense_of_mapsTo h.continuous hd (Set.mapsTo_image _ _),
    fun hd ↦ ?_⟩
  have hback : h.symm '' (h '' Set.range (Kummer.KumPoint.map (E := E) (algebraMap ℚ ℚ_[p]))) =
      Set.range (Kummer.KumPoint.map (E := E) (algebraMap ℚ ℚ_[p])) := by
    ext y
    simp [h]
  rw [← hback]
  exact h.symm.surjective.denseRange.dense_of_mapsTo h.symm.continuous hd (Set.mapsTo_image _ _)

private lemma denseInKummerProd_of_kummer (E : Kummer.EllipticModelℤ) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime)
    (hd : Kummer.DenseInKummerProd E S (fun p hp ↦ ⟨hS p hp⟩)) :
    DenseInKummerProd E.a E.b S hS := by
  have : ∀ p : S, Fact p.1.Prime := fun p ↦ ⟨hS p.1 p.2⟩
  let h : (∀ p : S, Kummer.KumPoint E ℚ_[p.1]) ≃ₜ (∀ p : S, KumPoint E.a E.b ℚ_[p.1]) :=
    Homeomorph.piCongrRight fun p ↦ kumPointHomeo E p.1
  have himg : h '' Set.range (fun Q : Kummer.KumPoint E ℚ ↦ fun p : S ↦
        Kummer.KumPoint.map (algebraMap ℚ ℚ_[p.1]) Q) =
      {Q : ∀ p : S, KumPoint E.a E.b ℚ_[p.1] | ∃ x : KumRep E.a E.b ℚ, ∀ p : S,
        ∃ hx : IsValidKumRep E.a E.b ℚ_[p.1] (mapCoords (algebraMap ℚ ℚ_[p.1]) x.1),
          Quot.mk (kumRel E.a E.b ℚ_[p.1]) ⟨mapCoords (algebraMap ℚ ℚ_[p.1]) x.1, hx⟩ = Q p} := by
    ext y
    constructor
    · rintro ⟨_, ⟨R, rfl⟩, rfl⟩
      induction R using Quotient.inductionOn with
      | _ x => exact ⟨⟨x.1, x.2⟩, fun p ↦ ⟨_, rfl⟩⟩
    · rintro ⟨x, hx⟩
      refine ⟨fun p ↦ Kummer.KumPoint.map (algebraMap ℚ ℚ_[p.1])
          (Quotient.mk (Kummer.kumSetoid E ℚ) ⟨x.1, x.2⟩),
        ⟨Quotient.mk (Kummer.kumSetoid E ℚ) ⟨x.1, x.2⟩, rfl⟩, funext fun p ↦ ?_⟩
      rcases hx p with ⟨_, hp⟩
      exact hp
  change Dense _
  rw [← himg]
  exact h.surjective.denseRange.dense_of_mapsTo h.continuous hd (Set.mapsTo_image _ _)

private lemma toMagma (hM : MagmaCMFiniteCheckProp) : Kummer.MagmaCMFiniteCheck :=
  ⟨fun p _ hp7 hp10 hp41 d hratio hex17 hex37 hex41 ↦ by
    have hp_good : Kummer.cmCurve.HasGoodReductionAt p := by
      refine ⟨Fact.out, fun hdvd ↦ ?_⟩
      have hd64 : p ∣ 2 ^ 6 := by
        have : (p : ℤ) ∣ ((2 ^ 6 : ℕ) : ℤ) := by
          simpa [Kummer.cmCurve, Kummer.EllipticModelℤ.discr] using hdvd
        exact Int.ofNat_dvd.mp this
      have hd2 : p ∣ 2 := (Fact.out : p.Prime).dvd_of_dvd_pow hd64
      have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hd2
      omega
    have hell : (Kummer.cmCurve.twistCurve (d : ZMod p)).IsElliptic :=
      Kummer.cmCurve.isElliptic_twist_zmod hp_good d.ne_zero
    have : (twistWeierstrass (R := ZMod p) (-1) 0 (d : ZMod p)).IsElliptic := hell
    obtain ⟨t, w, P₁, P₂, P₃, ht4, hweq, ⟨hns₁, hP₁⟩, ⟨hns₂, hP₂⟩, ⟨hns₃, hP₃⟩, hgen⟩ :=
      hM p hp7 hp10 hp41 d hratio hex17 hex37 hex41
    have hweq' : (d : ZMod p) * w ^ 2 =
        (Kummer.rubinSilverbergG.map (Int.castRingHom (ZMod p))).eval t := hweq
    refine ⟨t, w, ht4, hweq', ?_⟩
    have he1 : ∀ h2' h3', Kummer.rsPoint₁ (d : ZMod p) h2' h3' ht4 hweq' = P₁ := fun _ _ ↦ by
      rw [hP₁]; rfl
    have he2 : ∀ h2' h3', Kummer.rsPoint₂ (d : ZMod p) h2' h3' ht4 hweq' = P₂ := fun _ _ ↦ by
      rw [hP₂]; rfl
    have he3 : ∀ h2' h3', Kummer.rsPoint₃ (d : ZMod p) h2' h3' ht4 hweq' = P₃ := fun _ _ ↦ by
      rw [hP₃]; rfl
    dsimp only
    rw [he1 _ _, he2 _ _, he3 _ _]
    exact hgen⟩

end SolutionBridges

/-! ## Verified Main Theorems (`theorem_1_1` .. `theorem_1_8`) -/

/-- **Theorem 1.1.** For a non-CM elliptic curve `E : y² = x³ + ax + b`, `Kum(E × E)(ℚ)` is
`p`-adically dense in `Kum(E × E)(ℚ_p)` for all sufficiently large primes `p` with
`a_p(E) ≠ ±1`. -/
theorem theorem_1_1
    (a b : ℤ) (hdiscr : IsEllipticDiscr a b) (hnoncm : IsNonCM a b) :
    ∃ P₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], P₀ ≤ p →
      frobeniusTrace a b p ≠ 1 → frobeniusTrace a b p ≠ -1 →
      Dense (rationalKumPoints a b p) := by
  obtain ⟨P₀, hP₀⟩ := Kummer.theorem_1_1 (mkModel a b hdiscr) (ofChallengeNonCM a b hdiscr hnoncm)
  refine ⟨P₀, fun p _ hp ht1 ht_neg1 ↦ ?_⟩
  rw [← frobeniusTrace_eq a b hdiscr p] at ht1 ht_neg1
  exact (dense_rationalKumPoints_iff (mkModel a b hdiscr) p).mp (hP₀ p hp ht1 ht_neg1)

/-- **Theorem 1.1 (density one).** For a non-CM elliptic curve `E : y² = x³ + ax + b`, the set of
primes `p` at which `Kum(E × E)(ℚ)` is `p`-adically dense has natural density `1`. -/
theorem theorem_1_1_density_one
    (a b : ℤ) (hdiscr : IsEllipticDiscr a b) (hnoncm : IsNonCM a b) :
    HasPrimeNaturalDensity
      {p : ℕ | p.Prime ∧ ∀ [Fact p.Prime],
        Dense (rationalKumPoints a b p)} 1 := by
  have hd :=
    Kummer.theorem_1_1_density_one (mkModel a b hdiscr) (ofChallengeNonCM a b hdiscr hnoncm)
  refine hd.congr' (Eventually.of_forall fun N ↦ ?_)
  have hsub : (Nat.primesLE N).filter
      (fun p ↦ p.Prime ∧ ∀ [Fact p.Prime],
        Dense (Set.range (Kummer.KumPoint.map (E := mkModel a b hdiscr) (algebraMap ℚ ℚ_[p])))) =
      (Nat.primesLE N).filter
        (fun p ↦ p.Prime ∧ ∀ [Fact p.Prime],
          Dense (rationalKumPoints a b p)) := by
    ext p
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hp_mem, hp, hd⟩
      refine ⟨hp_mem, hp, ?_⟩
      intro _
      exact (dense_rationalKumPoints_iff (mkModel a b hdiscr) p).mp hd
    · rintro ⟨hp_mem, hp, hd⟩
      refine ⟨hp_mem, hp, ?_⟩
      intro _
      exact (dense_rationalKumPoints_iff (mkModel a b hdiscr) p).mpr hd
  simp [hsub]

/-- **Theorem 1.2.** If `E : y² = x³ + ax + b` is non-CM and has a nontrivial rational `2`-torsion
point, then `Kum(E × E)(ℚ)` is `p`-adically dense in `Kum(E × E)(ℚ_p)` for all sufficiently large
primes `p`. -/
theorem theorem_1_2
    (a b : ℤ) (hdiscr : IsEllipticDiscr a b) (hnoncm : IsNonCM a b)
    (h2T : ∃ T : (shortWeierstrass ℚ a b).toAffine.Point, T ≠ 0 ∧ (2 : ℕ) • T = 0) :
    ∃ P₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], P₀ ≤ p →
      Dense (rationalKumPoints a b p) := by
  obtain ⟨P₀, hP₀⟩ :=
    Kummer.theorem_1_2 (mkModel a b hdiscr) (ofChallengeNonCM a b hdiscr hnoncm) h2T
  exact ⟨P₀, fun p _ hp ↦ (dense_rationalKumPoints_iff (mkModel a b hdiscr) p).mp (hP₀ p hp)⟩

/-- **Theorem 1.3.** If `E : y² = x³ + ax + b` is non-CM with trivial rational `2`-torsion, there
is an infinite set `S` of primes of good reduction such that `Kum(E × E)(ℚ)` is dense in
`∏_{p ∈ S_fin} Kum(E × E)(ℚ_p)` for every finite subset `S_fin ⊆ S`. -/
theorem theorem_1_3
    (a b : ℤ) (hdiscr : IsEllipticDiscr a b) (hnoncm : IsNonCM a b)
    (h2tor : ∀ T : (shortWeierstrass ℚ a b).toAffine.Point, (2 : ℕ) • T = 0 → T = 0) :
    ∃ S : Set ℕ, S.Infinite ∧ (∀ p ∈ S, HasGoodReductionAt a b p) ∧
      ∀ (S_fin : Finset ℕ), (S_fin : Set ℕ) ⊆ S →
        ∀ (hS : ∀ p ∈ S_fin, p.Prime), DenseInKummerProd a b S_fin hS := by
  obtain ⟨S, hS_inf, hS_good, hdense⟩ :=
    Kummer.theorem_1_3 (mkModel a b hdiscr) (ofChallengeNonCM a b hdiscr hnoncm) h2tor
  exact ⟨S, hS_inf, fun p hp ↦ (hS_good p hp).2, fun S_fin hsub hS ↦
    denseInKummerProd_of_kummer (mkModel a b hdiscr) S_fin hS
      (hdense S_fin hsub fun p hp ↦ ⟨hS p hp⟩)⟩

/-- **Theorem 1.4 (`[MagmaCMFiniteCheck]` only).** For `E : y² = x³ - x`, `Kum(E × E)(ℚ)` is
`p`-adically dense in `Kum(E × E)(ℚ_p)` for every prime `p`. -/
theorem theorem_1_4
    (hMagma : MagmaCMFiniteCheckProp) :
    ∀ (p : ℕ) [Fact p.Prime],
      Dense (rationalKumPoints (-1) 0 p) := by
  have := toMagma hMagma
  intro p _
  exact (dense_rationalKumPoints_iff Kummer.cmCurve p).mp (Kummer.theorem_1_4 p)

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
    DenseInKummerProd a b S hS := by
  have : ∀ p : S, Fact p.1.Prime := fun p ↦ ⟨hS p.1 p.2⟩
  have hk := Kummer.theorem_1_6 (mkModel a b hdiscr) S (fun p hp ↦ ⟨hS p hp⟩) fun d hd ↦ by
    obtain ⟨D, hD, hsq, hd_range⟩ := h d hd
    refine ⟨D, hD, hsq, ?_⟩
    have hpi : @Pi.topologicalSpace S
        (fun q : S ↦ (((mkModel a b hdiscr).twistCurve D) ⁄ ℚ_[q.1]).toAffine.Point)
        (fun q ↦ Kummer.instTopologicalSpacePadicPoint _) =
        @Pi.topologicalSpace S
          (fun q : S ↦ ((twistWeierstrass (R := ℚ) a b D) ⁄ ℚ_[q.1]).toAffine.Point)
          (fun q ↦ topologicalSpacePadicPoint _) := by
      congr 1
      funext q
      exact topologicalSpacePadicPoint_eq _
    rw [hpi]
    exact hd_range
  exact denseInKummerProd_of_kummer (mkModel a b hdiscr) S hS hk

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
      Dense (rationalKumPoints a b p) := by
  let E := mkModel a b hdiscr
  let C_k : Kummer.HyperellipticCurveData :=
    ⟨C.g, C.genus, C.two_le_genus, C.squarefree, C.natDegree_eq⟩
  let ϕ₁_k : Kummer.OddMorphismData E C_k.g :=
    ⟨ϕ₁.xNum, ϕ₁.xDen, ϕ₁.rNum, ϕ₁.rDen, ϕ₁.xDen_ne_zero, ϕ₁.rDen_ne_zero,
      ϕ₁.x_ne_const, by dsimp [E, C_k, mkModel, intRatFunc]; exact ϕ₁.eqn⟩
  let ϕ₂_k : Kummer.OddMorphismData E C_k.g :=
    ⟨ϕ₂.xNum, ϕ₂.xDen, ϕ₂.rNum, ϕ₂.rDen, ϕ₂.xDen_ne_zero, ϕ₂.rDen_ne_zero,
      ϕ₂.x_ne_const, by dsimp [E, C_k, mkModel, intRatFunc]; exact ϕ₂.eqn⟩
  let P₀' : ℕ := max P₀ ((discrInt a b).natAbs + 3)
  have hP₀_gt : 2 < P₀' := by
    have : 2 < (discrInt a b).natAbs + 3 := by omega
    exact lt_of_lt_of_le this (le_max_right _ _)
  have hdiscr_ne : discrInt a b ≠ 0 := by
    intro h0
    apply hdiscr
    unfold discrInt at h0
    omega
  have hE_good : ∀ p, P₀' ≤ p → p.Prime → HasGoodReductionAt a b p := fun p hp₀ hp ↦ by
    refine ⟨hp, fun hdvd ↦ ?_⟩
    have hle := Int.natAbs_le_of_dvd_ne_zero hdvd hdiscr_ne
    have hgt : (discrInt a b).natAbs + 3 ≤ p := (le_max_right _ _).trans hp₀
    simp only [Int.natAbs_natCast] at hle
    omega
  have hgood₁ : ∀ p, P₀' ≤ p → p.Prime → ϕ₁_k.HasGoodReductionAt p := fun p hp₀ hp ↦
    have hg := hgood p ((le_max_left _ _).trans hp₀) hp
    ⟨hE_good p hp₀ hp, hg.1, hg.2.1.1, hg.2.1.2.1, hg.2.1.2.2.1, hg.2.1.2.2.2.1, hg.2.1.2.2.2.2⟩
  have hgood₂ : ∀ p, P₀' ≤ p → p.Prime → ϕ₂_k.HasGoodReductionAt p := fun p hp₀ hp ↦
    have hg := hgood p ((le_max_left _ _).trans hp₀) hp
    ⟨hE_good p hp₀ hp, hg.1, hg.2.2.1, hg.2.2.2.1, hg.2.2.2.2.1, hg.2.2.2.2.2.1, hg.2.2.2.2.2.2⟩
  have hJac : ∀ (p : ℕ) (hp₀ : P₀' ≤ p) (hp : p.Prime) [Fact p.Prime]
      [Fact (Irreducible (Kummer.twistCurvePoly (AlgebraicClosure (ZMod p))
        (C_k.g.map (Int.castRingHom (AlgebraicClosure (ZMod p)))) (1 : AlgebraicClosure (ZMod p))))]
      [(E.twistCurve (1 : AlgebraicClosure (ZMod p))).IsElliptic],
      Function.Surjective (Kummer.goodPrimeVProd (hgood₁ p hp₀ hp) (hgood₂ p hp₀ hp)) ∧
      (Kummer.goodPrimeUSum (hgood₁ p hp₀ hp) (hgood₂ p hp₀ hp)).ker = ⊥ := by
    intro p hp₀ hp hfp hirr hell
    let k := AlgebraicClosure (ZMod p)
    let gK := C.g.map (Int.castRingHom k)
    let W := (twistWeierstrass (R := k) a b (1 : k)).toAffine
    have : Fact (Irreducible (twistCurvePoly k gK 1)) := hirr
    have : W.IsElliptic := hell
    let F := AdjoinRoot (twistCurvePoly k gK 1)
    have hF : TauCeti.IsFunctionField k F :=
      Kummer.HyperellipticField.isFunctionField (K := k) (gK := gK) (d := (1 : k))
    have hx₁ : ϕ₁_k.xDenK k ≠ 0 := (hgood₁ p hp₀ hp).xDenK_ne_zero_of_algebra k
    have hr₁ : ϕ₁_k.rDenK k ≠ 0 := (hgood₁ p hp₀ hp).rDenK_ne_zero_of_algebra k
    have hnc₁k := ϕ₁_k.twistXRat_ne_C_of_xRat_ne_C (one_ne_zero (α := k))
      ((hgood₁ p hp₀ hp).xRat_ne_C_of_algebra k)
    have hx₂ : ϕ₂_k.xDenK k ≠ 0 := (hgood₂ p hp₀ hp).xDenK_ne_zero_of_algebra k
    have hr₂ : ϕ₂_k.rDenK k ≠ 0 := (hgood₂ p hp₀ hp).rDenK_ne_zero_of_algebra k
    have hnc₂k := ϕ₂_k.twistXRat_ne_C_of_xRat_ne_C (one_ne_zero (α := k))
      ((hgood₂ p hp₀ hp).xRat_ne_C_of_algebra k)
    let φ₁ : W.FunctionField →ₐ[k] F := ϕ₁_k.pullbackAlgHom k 1 hx₁ hr₁ hnc₁k
    let φ₂ : W.FunctionField →ₐ[k] F := ϕ₂_k.pullbackAlgHom k 1 hx₂ hr₂ hnc₂k
    have hfinW₁ := Kummer.finiteDimensional_of_algHom_functionField W hF φ₁
    have hfinW₂ := Kummer.finiteDimensional_of_algHom_functionField W hF φ₂
    have hc₁ := Kummer.coordinateClosure_props W hF φ₁
    have hc₂ := Kummer.coordinateClosure_props W hF φ₂
    have hgX₁ : φ₁ W.genericX = algebraMap (RatFunc k) F (intRatFunc k ϕ₁.xNum ϕ₁.xDen) := by
      change (ϕ₁_k.pullbackAlgHom k 1 hx₁ hr₁ hnc₁k) ((E.twistCurve (1 : k)).toAffine).genericX =
        algebraMap (RatFunc k) (Kummer.HyperellipticField k (C_k.g.map (Int.castRingHom k)) 1)
          (intRatFunc k ϕ₁.xNum ϕ₁.xDen)
      rw [ϕ₁_k.pullbackAlgHom_genericX]
      simp [Kummer.OddMorphismData.twistXRat, Kummer.OddMorphismData.xRat,
        Kummer.OddMorphismData.xNumK, Kummer.OddMorphismData.xDenK, intRatFunc, ϕ₁_k]
    have hgY₁ : φ₁ W.genericY =
        algebraMap (RatFunc k) F (intRatFunc k ϕ₁.rNum ϕ₁.rDen) *
          AdjoinRoot.root (twistCurvePoly k gK 1) := by
      change (ϕ₁_k.pullbackAlgHom k 1 hx₁ hr₁ hnc₁k) ((E.twistCurve (1 : k)).toAffine).genericY =
        algebraMap (RatFunc k) (Kummer.HyperellipticField k (C_k.g.map (Int.castRingHom k)) 1)
          (intRatFunc k ϕ₁.rNum ϕ₁.rDen) *
          Kummer.HyperellipticField.genW k (C_k.g.map (Int.castRingHom k)) 1
      rw [ϕ₁_k.pullbackAlgHom_genericY]
      simp [Kummer.OddMorphismData.rRat, Kummer.OddMorphismData.rNumK,
        Kummer.OddMorphismData.rDenK, intRatFunc, ϕ₁_k]
    have hgX₂ : φ₂ W.genericX = algebraMap (RatFunc k) F (intRatFunc k ϕ₂.xNum ϕ₂.xDen) := by
      change (ϕ₂_k.pullbackAlgHom k 1 hx₂ hr₂ hnc₂k) ((E.twistCurve (1 : k)).toAffine).genericX =
        algebraMap (RatFunc k) (Kummer.HyperellipticField k (C_k.g.map (Int.castRingHom k)) 1)
          (intRatFunc k ϕ₂.xNum ϕ₂.xDen)
      rw [ϕ₂_k.pullbackAlgHom_genericX]
      simp [Kummer.OddMorphismData.twistXRat, Kummer.OddMorphismData.xRat,
        Kummer.OddMorphismData.xNumK, Kummer.OddMorphismData.xDenK, intRatFunc, ϕ₂_k]
    have hgY₂ : φ₂ W.genericY =
        algebraMap (RatFunc k) F (intRatFunc k ϕ₂.rNum ϕ₂.rDen) *
          AdjoinRoot.root (twistCurvePoly k gK 1) := by
      change (ϕ₂_k.pullbackAlgHom k 1 hx₂ hr₂ hnc₂k) ((E.twistCurve (1 : k)).toAffine).genericY =
        algebraMap (RatFunc k) (Kummer.HyperellipticField k (C_k.g.map (Int.castRingHom k)) 1)
          (intRatFunc k ϕ₂.rNum ϕ₂.rDen) *
          Kummer.HyperellipticField.genW k (C_k.g.map (Int.castRingHom k)) 1
      rw [ϕ₂_k.pullbackAlgHom_genericY]
      simp [Kummer.OddMorphismData.rRat, Kummer.OddMorphismData.rNumK,
        Kummer.OddMorphismData.rDenK, intRatFunc, ϕ₂_k]
    obtain ⟨hv_surj, hu_inj⟩ :=
      hjac p ((le_max_left _ _).trans hp₀) hF φ₁ φ₂ hgX₁ hgY₁ hgX₂ hgY₂
        ⟨hfinW₁, hc₁⟩ ⟨hfinW₂, hc₂⟩
    refine ⟨?_, ?_⟩
    · have hv_eq : (oddPushforwardHom W hF φ₁ ⟨hfinW₁, hc₁⟩).prod
          (oddPushforwardHom W hF φ₂ ⟨hfinW₂, hc₂⟩) =
          Kummer.goodPrimeVProd (hgood₁ p hp₀ hp) (hgood₂ p hp₀ hp) := by
        ext c <;> rfl
      rwa [← hv_eq]
    · rw [AddMonoidHom.ker_eq_bot_iff]
      intro P Q hPQ
      apply hu_inj
      exact congrArg Subtype.val hPQ
  let H : Kummer.HypothesesH0ToH2 :=
    { E := E
      C := C_k
      ϕ₁ := ϕ₁_k
      ϕ₂ := ϕ₂_k
      P₀ := P₀'
      P₀_gt_two := hP₀_gt
      c_ker := 1
      c_ker_pos := Nat.one_pos
      good₁ := hgood₁
      good₂ := hgood₂
      coprime_c_ker := fun p _ _ ↦ Nat.coprime_one_right p
      v_surjective := fun p hp₀ hp _ _ _ ↦ (hJac p hp₀ hp).1
      ker_u_finite := fun p hp₀ hp _ _ _ ↦ by
        have hbot := (hJac p hp₀ hp).2
        exact Set.Subsingleton.finite fun x hx y hy ↦ by
          have hx0 : x = 0 := AddSubgroup.mem_bot.mp (hbot ▸ hx)
          have hy0 : y = 0 := AddSubgroup.mem_bot.mp (hbot ▸ hy)
          exact hx0.trans hy0.symm
      ker_u_card_dvd := fun p hp₀ hp _ _ _ ↦ by
        have hbot := (hJac p hp₀ hp).2
        rw [hbot, Nat.card_unique] }
  have h3 : Kummer.HypothesisH3 H := rfl
  obtain ⟨P₁, hP₁⟩ := Kummer.theorem_1_7 H h3 (ofChallengeNonCM a b hdiscr hnoncm)
  refine ⟨P₁, fun p _ hp ht1 ht_neg1 ↦ ?_⟩
  rw [← frobeniusTrace_eq a b hdiscr p] at ht1 ht_neg1
  exact (dense_rationalKumPoints_iff E p).mp (hP₁ p hp ht1 ht_neg1)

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
          C * T ^ ((1 : ℝ) / 7) / (Real.log T) ^ 2 ≤ (S.card : ℝ) := by
  obtain ⟨P₀, hP₀⟩ := Kummer.theorem_1_8 (mkModel a b hdiscr) (ofChallengeNonCM a b hdiscr hnoncm)
  refine ⟨P₀, fun p _ hp ht1 ↦ ?_⟩
  rw [← frobeniusTrace_eq a b hdiscr p] at ht1
  obtain ⟨C, hC, T₀, hT₀, hS⟩ := hP₀ p hp ht1
  refine ⟨C, hC, T₀, hT₀, fun T hT ↦ ?_⟩
  obtain ⟨S, hmem, hcard⟩ := hS T hT
  refine ⟨S, fun D hD ↦ ?_, hcard⟩
  rcases hmem D hD with ⟨hsq, hpos, hlt, hrk, hdense⟩
  exact ⟨hsq, hpos, hlt, hrk, (isPadicDenseTwist_iff a b hdiscr p (D : ℚ)).mp hdense⟩

end KummerChallenge
