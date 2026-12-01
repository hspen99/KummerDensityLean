/-
Copyright (c) 2026 Kummer Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Kummer contributors
-/
module

public import Kummer.External
public import Kummer.Preliminaries.PlaceCounts
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Divisor.Class
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Divisor.Sum
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Lift
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.TorsionDivisor
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.VariableChange
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Neg
public import TauCeti.FieldTheory.FunctionField.Divisor.AffineModel
public import TauCeti.FieldTheory.FunctionField.Divisor.ProductFormula
public import TauCeti.RingTheory.ClassGroup.RelNorm
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.RatFunc.IntermediateField
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.Localization.FractionRing
import TauCeti.FieldTheory.FunctionField.AffineModel.Extension
import TauCeti.FieldTheory.FunctionField.AffineModel.IntegralClosure
import TauCeti.FieldTheory.FunctionField.AffineModel.Place
import TauCeti.FieldTheory.FunctionField.AffineModel.Prime
import TauCeti.FieldTheory.FunctionField.Basic
import TauCeti.FieldTheory.FunctionField.ConstantField
import TauCeti.FieldTheory.FunctionField.Different.Basic
import TauCeti.FieldTheory.FunctionField.Different.Complementary
import TauCeti.FieldTheory.FunctionField.Different.Divisor
import TauCeti.FieldTheory.FunctionField.Different.Hurwitz
import TauCeti.FieldTheory.FunctionField.Different.Tame
import TauCeti.FieldTheory.FunctionField.Divisor.Conorm
import TauCeti.FieldTheory.FunctionField.Divisor.Principal
import TauCeti.FieldTheory.FunctionField.Place.Extension.Fundamental
import TauCeti.FieldTheory.FunctionField.Place.Extension.Galois
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Basic
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order
import TauCeti.FieldTheory.FunctionField.RiemannRoch.Genus
import TauCeti.RingTheory.DedekindDomain.IntegralClosure
import TauCeti.RingTheory.IntegralClosure.MvPolynomial
import TauCeti.RingTheory.IntegralClosure.Transfer

/-!
# Hyperelliptic Curves, Odd Morphisms, Kummer Squareness, and Jacobian Maps

This module formalizes the geometric and function-field preliminaries for `(H0)–(H3)` and
Lemma 3.1 of the paper:

1. **Hyperelliptic curve data `(H0)` & twist function fields**:
   `HyperellipticCurveData`, `HyperellipticCurveData.HasGoodReductionAt`, quadratic twists
   `HyperellipticField K gK d` (`w² = d * g(t)` over `RatFunc K`), genus verification via
   `TauCeti.genus_eq_of_sq_eq`, the hyperelliptic involution `hyperellipticInv` (`w ↦ -w`),
   and affine points `HyperellipticAffinePoint` / `AffinePoint`.
2. **Odd morphisms `C → E` `(H1)` and Lemma 3.1 helpers**:
   `OddMorphismData`, function-field embeddings `(E.twistCurve d).toAffine.FunctionField →ₐ[K] F`,
   the degree formula `[K(C_d) : im K(E_d)] = [K(t) : K(x_d(t))]`, hyperelliptic involution
   anti-commutation `ι ∘ ϕ^* = ϕ^* ∘ [-1]^*`, rational-point evaluation `evalAffinePoint`,
   twist scaling `d' = d * λ²`, reduction compatibility `red_p ∘ ϕ_i = ϕ_i ∘ red_p`, and
   degree preservation modulo good reduction primes `p`.
3. **Kummer squareness and Jacobian `Cl⁰` pullback `u` / pushforward `v`**:
   Squareness criterion in `k(t)(√g)` (`isSquare_algebraMap_iff_of_sq_eq`), `pointPullback` (`u`)
   and `pointPushforward` (`v`) on `Cl⁰`, 2-torsion characterization of `ker u` in terms of
   `x(ϕ) - e_i` squareness, and the norm identity `v (u P) = deg(ϕ) • P`.
4. **Degree pairings and Hypotheses `(H0)–(H3)`**:
   `morphismDeg`, `bilinearDegPairing`, `HypothesesH0ToH2`, and `HypothesisH3`.
-/

@[expose] public section

namespace Kummer

open scoped nonZeroDivisors IntermediateField
open Polynomial TauCeti AlgebraicGeometry

/-! ## Section 1: Hyperelliptic Curve Data `(H0)` and Twist Function Fields -/

/-- Integral hyperelliptic curve data `(H0)`: a polynomial `g ∈ ℤ[X]` defining
`C : w² = g(t)` of genus `g_C ≥ 2`, squarefree over `ℚ`, of degree `2 g_C + 1` or
`2 g_C + 2`. -/
structure HyperellipticCurveData where
  /-- Defining polynomial `g ∈ ℤ[X]` for `w² = g(t)`. -/
  g : Polynomial ℤ
  /-- Genus `g_C` of the hyperelliptic curve. -/
  genus : ℕ
  /-- Assumption `(H0)`: genus is at least `2`. -/
  genus_ge_two : 2 ≤ genus
  /-- `g` is squarefree over `ℚ`. -/
  sqfree_rat : Squarefree (g.map (Int.castRingHom ℚ))
  /-- Degree of `g` is `2 * genus + 1` or `2 * genus + 2`. -/
  deg_range : g.natDegree = 2 * genus + 1 ∨ g.natDegree = 2 * genus + 2

namespace HyperellipticCurveData

section HyperellipticCurveDataBasic
variable (C : HyperellipticCurveData)

/-- Cast `C.g` to `Polynomial R` for any commutative ring `R`. -/
noncomputable def polyK (R : Type*) [CommRing R] : Polynomial R :=
  C.g.map (Int.castRingHom R)

private theorem polyK_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) : (C.polyK R).map f = C.polyK S := by
  rw [polyK, polyK, Polynomial.map_map]; congr 1; ext; simp

theorem deg_pos : 0 < C.g.natDegree := by
  have hg := C.genus_ge_two
  rcases C.deg_range with h | h <;> omega

theorem g_ne_zero : C.g ≠ 0 :=
  Polynomial.ne_zero_of_natDegree_gt C.deg_pos

private theorem genus_eq_natDegree_sub_one : C.genus = (C.g.natDegree - 1) / 2 := by
  rcases C.deg_range with h | h <;> omega

end HyperellipticCurveDataBasic

/-- Good reduction predicate for `C` at a prime `p > 2`: `p` does not divide the
leading coefficient of `g`, and the reduction `g mod p` is squarefree in `𝔽_p[X]`. -/
def HasGoodReductionAt (C : HyperellipticCurveData) (p : ℕ) : Prop :=
  p.Prime ∧ 2 < p ∧ ¬ ((p : ℤ) ∣ C.g.leadingCoeff) ∧ Squarefree (C.polyK (ZMod p))

namespace HasGoodReductionAt

variable {C : HyperellipticCurveData} {p : ℕ}

theorem two_ne_zero (hp : C.HasGoodReductionAt p) : (2 : ZMod p) ≠ 0 := by
  have : Fact p.Prime := ⟨hp.1⟩
  have h2p : 2 < p := hp.2.1
  intro h
  have hdvd : p ∣ 2 := (CharP.cast_eq_zero_iff (ZMod p) p 2).mp (by simpa using h)
  have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  omega

theorem natDegree_polyK_zmod (hp : C.HasGoodReductionAt p) :
    (C.polyK (ZMod p)).natDegree = C.g.natDegree := by
  have : Fact p.Prime := ⟨hp.1⟩
  have hlc : (Int.castRingHom (ZMod p)) C.g.leadingCoeff ≠ 0 := fun h0 ↦
    hp.2.2.1 ((CharP.intCast_eq_zero_iff (ZMod p) p C.g.leadingCoeff).mp h0)
  exact Polynomial.natDegree_map_eq_iff.mpr (Or.inl hlc)

theorem deg_pos_zmod (hp : C.HasGoodReductionAt p) : 0 < (C.polyK (ZMod p)).natDegree := by
  rw [hp.natDegree_polyK_zmod]; exact C.deg_pos

theorem squarefree_of_algebra (hp : C.HasGoodReductionAt p) (k : Type*) [Field k]
    [Algebra (ZMod p) k] : Squarefree (C.polyK k) := by
  have : Fact p.Prime := ⟨hp.1⟩
  have hsep : (C.polyK (ZMod p)).Separable := PerfectField.separable_iff_squarefree.mpr hp.2.2.2
  rw [← C.polyK_map (algebraMap (ZMod p) k)]
  exact hsep.map.squarefree

theorem natDegree_polyK_of_algebra (hp : C.HasGoodReductionAt p) (k : Type*) [Field k]
    [Algebra (ZMod p) k] : (C.polyK k).natDegree = C.g.natDegree := by
  have : Fact p.Prime := ⟨hp.1⟩
  rw [← C.polyK_map (algebraMap (ZMod p) k),
    Polynomial.natDegree_map_eq_of_injective (algebraMap (ZMod p) k).injective,
    hp.natDegree_polyK_zmod]

end HasGoodReductionAt

end HyperellipticCurveData

section HyperellipticFunctionField

theorem algebraMap_ne_zero {R S : Type*} [Ring R] [Ring S] {f : R →+* S}
    (hf : Function.Injective f) {x : R} (hx : x ≠ 0) : f x ≠ 0 :=
  fun h ↦ hx (hf (h.trans f.map_zero.symm))

/-- Defining quadratic polynomial `w² - d * g(t)` over `RatFunc K`. -/
noncomputable def twistCurvePoly (K : Type*) [Field K] (gK : K[X]) (d : K) :
    Polynomial (RatFunc K) :=
  Polynomial.X ^ 2 -
    Polynomial.C (algebraMap K (RatFunc K) d * algebraMap K[X] (RatFunc K) gK)

theorem twistCurvePoly_eq (K : Type*) [Field K] (gK : K[X]) (d : K) :
    twistCurvePoly K gK d =
      Polynomial.X ^ 2 - Polynomial.C (algebraMap K[X] (RatFunc K) (Polynomial.C d * gK)) := by
  simp only [twistCurvePoly, map_mul, RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]

private theorem twistCurvePoly_ne_zero (K : Type*) [Field K] (gK : K[X]) (d : K) :
    twistCurvePoly K gK d ≠ 0 := by
  intro h0
  have h := congrArg Polynomial.natDegree h0
  rw [twistCurvePoly, Polynomial.natDegree_X_pow_sub_C, Polynomial.natDegree_zero] at h
  omega

theorem squarefree_C_mul {K : Type*} [Field K] {gK : K[X]} (hg : Squarefree gK)
    {d : K} (hd : d ≠ 0) : Squarefree (Polynomial.C d * gK) := by
  rintro x ⟨c, hc⟩
  apply hg x
  refine ⟨Polynomial.C d⁻¹ * c, ?_⟩
  calc gK = Polynomial.C d⁻¹ * (Polynomial.C d * gK) := by
        rw [← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hd, Polynomial.C_1, one_mul]
    _ = x * x * (Polynomial.C d⁻¹ * c) := by rw [hc]; ring

private theorem not_isSquare_algebraMap_of_squarefree {K : Type*} [Field K] {f : K[X]}
    (hf : Squarefree f) (hdeg : 0 < f.natDegree) :
    ¬ IsSquare (algebraMap K[X] (RatFunc K) f) := by
  rintro ⟨r, hr⟩
  have hden0 : r.denom ≠ 0 := RatFunc.denom_ne_zero r
  have hden_alg : algebraMap K[X] (RatFunc K) r.denom ≠ 0 :=
    algebraMap_ne_zero (IsFractionRing.injective K[X] (RatFunc K)) hden0
  have hrmul : r * algebraMap K[X] (RatFunc K) r.denom = algebraMap K[X] (RatFunc K) r.num := by
    conv_lhs => arg 1; rw [← RatFunc.num_div_denom r]
    exact div_mul_cancel₀ _ hden_alg
  have heq : f * r.denom ^ 2 = r.num ^ 2 := IsFractionRing.injective K[X] (RatFunc K) <| by
    rw [map_mul, map_pow, hr, ← sq, ← mul_pow, hrmul, map_pow]
  have hdvd : r.denom ^ 2 ∣ r.num ^ 2 := ⟨f, by rw [← heq, mul_comm]⟩
  have hunit_den : IsUnit r.denom := by
    obtain ⟨u, hu⟩ := (RatFunc.isCoprime_num_denom r).pow.symm.isUnit_of_dvd' dvd_rfl hdvd
    exact isUnit_of_mul_isUnit_left (by rw [← sq, ← hu]; exact u.isUnit)
  obtain ⟨u, hu⟩ := hunit_den
  have hsq : f = (r.num * (u⁻¹ : K[X]ˣ)) ^ 2 := mul_right_cancel₀ (pow_ne_zero 2 hden0) <| by
    calc f * r.denom ^ 2 = r.num ^ 2 := heq
      _ = r.num ^ 2 * ((u : K[X]) * (u⁻¹ : K[X]ˣ)) ^ 2 := by simp
      _ = (r.num * (u⁻¹ : K[X]ˣ)) ^ 2 * r.denom ^ 2 := by rw [← hu]; ring
  have hunit_f : IsUnit f := by
    have hu' := hf _ (by rw [← sq, ← hsq]); rw [hsq, sq]; exact hu'.mul hu'
  have hdeg0 := Polynomial.natDegree_eq_zero_of_isUnit hunit_f
  omega

private theorem irreducible_X_sq_sub_C_of_not_isSquare {L : Type*} [Field L] {c : L}
    (hc : ¬ IsSquare c) : Irreducible (Polynomial.X ^ 2 - Polynomial.C c) := by
  refine _root_.irreducible_iff.mpr ⟨fun hunit ↦ ?_, fun a b hab ↦ ?_⟩
  · have h0 := Polynomial.natDegree_eq_zero_of_isUnit hunit
    rw [Polynomial.natDegree_X_pow_sub_C] at h0; omega
  · have hne : (Polynomial.X ^ 2 - Polynomial.C c : L[X]) ≠ 0 := by
      intro h0; have h := congrArg Polynomial.natDegree h0
      rw [Polynomial.natDegree_X_pow_sub_C, Polynomial.natDegree_zero] at h; omega
    have ha0 : a ≠ 0 := by rintro rfl; exact hne (by simpa using hab)
    have hb0 : b ≠ 0 := by rintro rfl; exact hne (by simpa using hab)
    have hdeg : a.natDegree + b.natDegree = 2 := by
      have h := congrArg Polynomial.natDegree hab
      rw [Polynomial.natDegree_X_pow_sub_C, Polynomial.natDegree_mul ha0 hb0] at h; exact h.symm
    by_cases ha : a.natDegree = 0
    · exact Or.inl (Polynomial.isUnit_iff_degree_eq_zero.mpr (by rw [Polynomial.degree_eq_natDegree ha0, ha]; rfl))
    · by_cases hb : b.natDegree = 0
      · exact Or.inr (Polynomial.isUnit_iff_degree_eq_zero.mpr (by rw [Polynomial.degree_eq_natDegree hb0, hb]; rfl))
      · exfalso
        have ha1 : a.natDegree = 1 := by omega
        have hc1 : a.coeff 1 ≠ 0 := by rw [← ha1]; exact Polynomial.leadingCoeff_ne_zero.mpr ha0
        let r : L := -(a.coeff 0) / a.coeff 1
        have ha_eval : a = Polynomial.C (a.coeff 1) * Polynomial.X + Polynomial.C (a.coeff 0) := by
          simpa [ha1] using Polynomial.eq_X_add_C_of_natDegree_le_one (by omega : a.natDegree ≤ 1)
        have hroot : (Polynomial.X ^ 2 - Polynomial.C c).eval r = 0 := by
          rw [hab, Polynomial.eval_mul, ha_eval]; simp [r, mul_div_cancel₀ _ hc1]
        simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
          Polynomial.eval_C, sub_eq_zero] at hroot
        exact hc ⟨r, by simpa [sq] using hroot.symm⟩

theorem irreducible_twistCurvePoly (K : Type*) [Field K] {gK : K[X]} (hg : Squarefree gK)
    (hdeg : 0 < gK.natDegree) {d : K} (hd : d ≠ 0) :
    Irreducible (twistCurvePoly K gK d) := by
  rw [twistCurvePoly_eq]
  exact irreducible_X_sq_sub_C_of_not_isSquare <|
    not_isSquare_algebraMap_of_squarefree (squarefree_C_mul hg hd) (by rwa [Polynomial.natDegree_C_mul hd])

theorem fact_irreducible_twistCurvePoly (K : Type*) [Field K] {gK : K[X]} (hg : Squarefree gK)
    (hdeg : 0 < gK.natDegree) {d : K} (hd : d ≠ 0) :
    Fact (Irreducible (twistCurvePoly K gK d)) :=
  ⟨irreducible_twistCurvePoly K hg hdeg hd⟩

/-- The quadratic twist function field `K(t)(w)` with `w² = d * g(t)`. -/
abbrev HyperellipticField (K : Type*) [Field K] (gK : K[X]) (d : K) : Type _ :=
  AdjoinRoot (twistCurvePoly K gK d)

namespace HyperellipticField

section Basic

variable {K : Type*} [Field K] {gK : K[X]} {d : K}

/-- Generator `w` satisfying `w² = d * g(t)`. -/
noncomputable def genW (K : Type*) [Field K] (gK : K[X]) (d : K) :
    HyperellipticField K gK d :=
  AdjoinRoot.root (twistCurvePoly K gK d)

@[simp]
theorem genW_sq :
    (genW K gK d) ^ 2 =
      algebraMap (RatFunc K) (HyperellipticField K gK d)
        (algebraMap K (RatFunc K) d * algebraMap K[X] (RatFunc K) gK) := by
  have h := AdjoinRoot.eval₂_root (twistCurvePoly K gK d)
  rw [twistCurvePoly] at h
  simp only [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X,
    Polynomial.eval₂_C] at h
  exact sub_eq_zero.mp h

theorem genW_sq_eq_C_mul :
    (genW K gK d) ^ 2 =
      algebraMap (RatFunc K) (HyperellipticField K gK d)
        (algebraMap K[X] (RatFunc K) (Polynomial.C d * gK)) := by
  simp only [genW_sq, map_mul, RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]

/-- `AdjoinRoot` generated over `RatFunc K` by `genW` equals `⊤`. -/
theorem adjoin_genW_eq_top [Fact (Irreducible (twistCurvePoly K gK d))] :
    IntermediateField.adjoin (RatFunc K) {genW K gK d} = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have hx : x ∈ (⊤ : Subalgebra (RatFunc K) (HyperellipticField K gK d)) := trivial
  rw [← AdjoinRoot.adjoinRoot_eq_top (f := twistCurvePoly K gK d)] at hx
  exact Algebra.adjoin_le (Set.singleton_subset_iff.mpr
    (IntermediateField.subset_adjoin (RatFunc K) {genW K gK d} (Set.mem_singleton _))) hx

theorem finrank_ratFunc [Fact (Irreducible (twistCurvePoly K gK d))] :
    Module.finrank (RatFunc K) (HyperellipticField K gK d) = 2 := by
  rw [(AdjoinRoot.powerBasis (twistCurvePoly_ne_zero K gK d)).finrank, AdjoinRoot.powerBasis_dim,
    twistCurvePoly, Polynomial.natDegree_X_pow_sub_C]

theorem finiteDimensional_ratFunc [Fact (Irreducible (twistCurvePoly K gK d))] :
    FiniteDimensional (RatFunc K) (HyperellipticField K gK d) :=
  Module.finite_of_finrank_pos (by rw [finrank_ratFunc]; decide)

theorem isFunctionField [Fact (Irreducible (twistCurvePoly K gK d))] :
    IsFunctionField K (HyperellipticField K gK d) :=
  have : FiniteDimensional (RatFunc K) (HyperellipticField K gK d) := finiteDimensional_ratFunc
  IsFunctionField.finite_extension (k := K) (F := RatFunc K)
    (E := HyperellipticField K gK d) (IsFunctionField.ratFunc K)

/-- The hyperelliptic involution `ι : K(t)(w) ≃ₐ[RatFunc K] K(t)(w)` sending `w ↦ -w`. -/
noncomputable def hyperellipticInv (K : Type*) [Field K] (gK : K[X]) (d : K) :
    HyperellipticField K gK d ≃ₐ[RatFunc K] HyperellipticField K gK d :=
  let σ := AdjoinRoot.liftAlgHom (twistCurvePoly K gK d)
    (Algebra.ofId (RatFunc K) (HyperellipticField K gK d)) (-genW K gK d) (by
      dsimp only [twistCurvePoly]; simp [genW_sq])
  have hinv : σ.comp σ = AlgHom.id _ _ := AdjoinRoot.algHom_ext <| by
    have h1 : σ (AdjoinRoot.root (twistCurvePoly K gK d)) = -genW K gK d :=
      AdjoinRoot.liftAlgHom_root _ _ _ _
    simp only [AlgHom.coe_comp, Function.comp_apply, AlgHom.coe_id, id_eq]
    rw [h1, map_neg]
    change -σ (AdjoinRoot.root _) = AdjoinRoot.root _
    rw [h1, neg_neg]; rfl
  AlgEquiv.ofAlgHom σ σ hinv hinv

@[simp]
theorem hyperellipticInv_genW (K : Type*) [Field K] (gK : K[X]) (d : K) :
    hyperellipticInv K gK d (genW K gK d) = -genW K gK d :=
  AdjoinRoot.liftAlgHom_root (twistCurvePoly K gK d)
    (Algebra.ofId (RatFunc K) (HyperellipticField K gK d)) (-genW K gK d)
    (by dsimp only [twistCurvePoly]; simp [genW_sq])

@[simp]
theorem hyperellipticInv_symm (K : Type*) [Field K] (gK : K[X]) (d : K) :
    (hyperellipticInv K gK d).symm = hyperellipticInv K gK d := rfl

theorem isIntegrallyClosedIn [Fact (Irreducible (twistCurvePoly K gK d))]
    (h2 : (2 : K) ≠ 0) (hg : Squarefree gK) (hdeg : 0 < gK.natDegree) (hd : d ≠ 0) :
    IsIntegrallyClosedIn K (HyperellipticField K gK d) :=
  TauCeti.isIntegrallyClosedIn_of_sq_eq h2 (squarefree_C_mul hg hd)
    (by rwa [Polynomial.natDegree_C_mul hd]) adjoin_genW_eq_top genW_sq_eq_C_mul

theorem genus_eq [Fact (Irreducible (twistCurvePoly K gK d))]
    (h2 : (2 : K) ≠ 0) (hg : Squarefree gK) (hdeg : 0 < gK.natDegree) (hd : d ≠ 0) :
    TauCeti.genus K (HyperellipticField K gK d) = (gK.natDegree - 1) / 2 := by
  rw [TauCeti.genus_eq_of_sq_eq h2 (squarefree_C_mul hg hd)
    (by rwa [Polynomial.natDegree_C_mul hd]) adjoin_genW_eq_top genW_sq_eq_C_mul,
    Polynomial.natDegree_C_mul hd]

theorem genus_eq_curve_genus (C : HyperellipticCurveData) {K : Type*} [Field K]
    {d : K} [Fact (Irreducible (twistCurvePoly K (C.polyK K) d))]
    (h2 : (2 : K) ≠ 0) (hg : Squarefree (C.polyK K))
    (hdeg : (C.polyK K).natDegree = C.g.natDegree) (hd : d ≠ 0) :
    TauCeti.genus K (HyperellipticField K (C.polyK K) d) = C.genus := by
  rw [genus_eq h2 hg (by rw [hdeg]; exact C.deg_pos) hd, hdeg, ← C.genus_eq_natDegree_sub_one]

/-- Twist isomorphism `K(t)(w') ≃ₐ[RatFunc K] K(t)(w)` for `d' = d * lam²`, sending `w' ↦ lam * w`. -/
noncomputable def twistScaleEquiv {K : Type*} [Field K] (gK : K[X]) (d : K) (lam : Kˣ) :
    HyperellipticField K gK (d * (lam : K) ^ 2) ≃ₐ[RatFunc K] HyperellipticField K gK d :=
  let φ := AdjoinRoot.liftAlgHom (twistCurvePoly K gK (d * (lam : K) ^ 2))
    (Algebra.ofId (RatFunc K) (HyperellipticField K gK d))
    (algebraMap K (HyperellipticField K gK d) (lam : K) * genW K gK d) (by
      dsimp only [twistCurvePoly]
      rw [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C]
      change (algebraMap K (HyperellipticField K gK d) (lam : K) * genW K gK d) ^ 2 -
          algebraMap (RatFunc K) (HyperellipticField K gK d)
            (algebraMap K (RatFunc K) (d * (lam : K) ^ 2) * algebraMap K[X] (RatFunc K) gK) = 0
      rw [mul_pow, genW_sq, IsScalarTower.algebraMap_apply K (RatFunc K) (HyperellipticField K gK d)]
      simp only [map_mul, map_pow]; ring)
  let ψ := AdjoinRoot.liftAlgHom (twistCurvePoly K gK d)
    (Algebra.ofId (RatFunc K) (HyperellipticField K gK (d * (lam : K) ^ 2)))
    (algebraMap K (HyperellipticField K gK (d * (lam : K) ^ 2)) ((lam⁻¹ : Kˣ) : K) *
      genW K gK (d * (lam : K) ^ 2)) (by
      let F' := HyperellipticField K gK (d * (lam : K) ^ 2)
      dsimp only [twistCurvePoly]
      rw [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C]
      change (algebraMap K F' ((lam⁻¹ : Kˣ) : K) * genW K gK (d * (lam : K) ^ 2)) ^ 2 -
          algebraMap (RatFunc K) F' (algebraMap K (RatFunc K) d * algebraMap K[X] (RatFunc K) gK) = 0
      rw [mul_pow, genW_sq, IsScalarTower.algebraMap_apply K (RatFunc K) F']
      simp only [map_mul, map_pow]
      have hinv : algebraMap (RatFunc K) F' (algebraMap K (RatFunc K) ((lam⁻¹ : Kˣ) : K)) *
          algebraMap (RatFunc K) F' (algebraMap K (RatFunc K) (lam : K)) = 1 := by
        rw [← map_mul, ← map_mul, Units.inv_mul, map_one, map_one]
      linear_combination (algebraMap (RatFunc K) F' (algebraMap K (RatFunc K) d) *
        algebraMap (RatFunc K) F' (algebraMap K[X] (RatFunc K) gK)) *
        (algebraMap (RatFunc K) F' (algebraMap K (RatFunc K) ((lam⁻¹ : Kˣ) : K)) *
          algebraMap (RatFunc K) F' (algebraMap K (RatFunc K) (lam : K)) + 1) * hinv)
  AlgEquiv.ofAlgHom φ ψ
    (AdjoinRoot.algHom_ext <| by
      simp only [AlgHom.coe_comp, Function.comp_apply, AlgHom.coe_id, id_eq]
      change φ (ψ (AdjoinRoot.root _)) = AdjoinRoot.root _
      have hψ : ψ (AdjoinRoot.root (twistCurvePoly K gK d)) =
          algebraMap K _ ((lam⁻¹ : Kˣ) : K) * genW K gK (d * (lam : K) ^ 2) :=
        AdjoinRoot.liftAlgHom_root _ _ _ _
      have hφ : φ (genW K gK (d * (lam : K) ^ 2)) = algebraMap K _ (lam : K) * genW K gK d :=
        AdjoinRoot.liftAlgHom_root _ _ _ _
      rw [hψ, map_mul, IsScalarTower.algebraMap_apply K (RatFunc K)
        (HyperellipticField K gK (d * (lam : K) ^ 2)), AlgHom.commutes, hφ,
        ← IsScalarTower.algebraMap_apply K (RatFunc K) (HyperellipticField K gK d),
        ← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]; rfl)
    (AdjoinRoot.algHom_ext <| by
      simp only [AlgHom.coe_comp, Function.comp_apply, AlgHom.coe_id, id_eq]
      change ψ (φ (AdjoinRoot.root _)) = AdjoinRoot.root _
      have hφ : φ (AdjoinRoot.root (twistCurvePoly K gK (d * (lam : K) ^ 2))) =
          algebraMap K _ (lam : K) * genW K gK d := AdjoinRoot.liftAlgHom_root _ _ _ _
      have hψ : ψ (genW K gK d) =
          algebraMap K _ ((lam⁻¹ : Kˣ) : K) * genW K gK (d * (lam : K) ^ 2) :=
        AdjoinRoot.liftAlgHom_root _ _ _ _
      rw [hφ, map_mul, IsScalarTower.algebraMap_apply K (RatFunc K)
        (HyperellipticField K gK d), AlgHom.commutes, hψ,
        ← IsScalarTower.algebraMap_apply K (RatFunc K)
          (HyperellipticField K gK (d * (lam : K) ^ 2)),
        ← mul_assoc, ← map_mul, Units.mul_inv, map_one, one_mul]; rfl)

@[simp]
theorem twistScaleEquiv_genW {K : Type*} [Field K] (gK : K[X]) (d : K) (lam : Kˣ) :
    twistScaleEquiv gK d lam (genW K gK (d * (lam : K) ^ 2)) =
      algebraMap K (HyperellipticField K gK d) (lam : K) * genW K gK d :=
  AdjoinRoot.liftAlgHom_root (twistCurvePoly K gK (d * (lam : K) ^ 2))
    (Algebra.ofId (RatFunc K) (HyperellipticField K gK d))
    (algebraMap K (HyperellipticField K gK d) (lam : K) * genW K gK d) (by
      dsimp only [twistCurvePoly]
      rw [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C]
      change (algebraMap K (HyperellipticField K gK d) (lam : K) * genW K gK d) ^ 2 -
          algebraMap (RatFunc K) (HyperellipticField K gK d)
            (algebraMap K (RatFunc K) (d * (lam : K) ^ 2) * algebraMap K[X] (RatFunc K) gK) = 0
      rw [mul_pow, genW_sq, IsScalarTower.algebraMap_apply K (RatFunc K) (HyperellipticField K gK d)]
      simp only [map_mul, map_pow]; ring)

end Basic

end HyperellipticField

end HyperellipticFunctionField

section AffinePoints

/-- An affine point `(t, w)` on the twist `d * w² = g_K(t)`. -/
@[ext]
structure HyperellipticAffinePoint {K : Type*} [CommRing K] (gK : K[X]) (d : K) where
  /-- `t`-coordinate on `ℙ¹`. -/
  t : K
  /-- `w`-coordinate satisfying `d * w² = g_K(t)`. -/
  w : K
  /-- Curve equation `d * w² = g_K(t)`. -/
  eq : d * w ^ 2 = gK.eval t

namespace HyperellipticAffinePoint

/-- Hyperelliptic involution `(t, w) ↦ (t, -w)` on affine points. -/
def inv {K : Type*} [CommRing K] {gK : K[X]} {d : K}
    (P : HyperellipticAffinePoint gK d) : HyperellipticAffinePoint gK d where
  t := P.t
  w := -P.w
  eq := by simpa [neg_sq] using P.eq

@[simp]
theorem inv_inv {K : Type*} [CommRing K] {gK : K[X]} {d : K}
    (P : HyperellipticAffinePoint gK d) : P.inv.inv = P := by
  ext <;> simp [inv]

/-- Push forward an affine point along a ring homomorphism `π : R →+* S`. -/
def map {R S : Type*} [CommRing R] [CommRing S] (π : R →+* S) {gR : R[X]} {d : R}
    (P : HyperellipticAffinePoint gR d) :
    HyperellipticAffinePoint (gR.map π) (π d) where
  t := π P.t
  w := π P.w
  eq := by
    rw [← map_pow, ← map_mul, P.eq, Polynomial.eval_map]
    exact Polynomial.hom_eval₂ gR (RingHom.id R) π P.t

@[simp]
theorem map_t {R S : Type*} [CommRing R] [CommRing S] (π : R →+* S) {gR : R[X]} {d : R}
    (P : HyperellipticAffinePoint gR d) : (P.map π).t = π P.t := rfl

@[simp]
theorem map_w {R S : Type*} [CommRing R] [CommRing S] (π : R →+* S) {gR : R[X]} {d : R}
    (P : HyperellipticAffinePoint gR d) : (P.map π).w = π P.w := rfl

/-- Twist isomorphism on affine points for `d' = d * lam²`: `(t, w') ↦ (t, lam * w')`. -/
def twistScale {K : Type*} [Field K] (gK : K[X]) (d : K) (lam : Kˣ) :
    HyperellipticAffinePoint gK (d * (lam : K) ^ 2) ≃ HyperellipticAffinePoint gK d where
  toFun P := ⟨P.t, (lam : K) * P.w, by
    calc d * ((lam : K) * P.w) ^ 2 = (d * (lam : K) ^ 2) * P.w ^ 2 := by ring
      _ = gK.eval P.t := P.eq⟩
  invFun P := ⟨P.t, (lam⁻¹ : Kˣ) * P.w, by
    calc (d * (lam : K) ^ 2) * ((lam⁻¹ : Kˣ) * P.w) ^ 2 =
          d * ((lam : K) * (lam⁻¹ : Kˣ)) ^ 2 * P.w ^ 2 := by ring
      _ = gK.eval P.t := by simp [P.eq]⟩
  left_inv P := by ext <;> simp
  right_inv P := by ext <;> simp

@[simp]
theorem twistScale_t {K : Type*} [Field K] (gK : K[X]) (d : K) (lam : Kˣ)
    (P : HyperellipticAffinePoint gK (d * (lam : K) ^ 2)) :
    (twistScale gK d lam P).t = P.t := rfl

@[simp]
theorem twistScale_w {K : Type*} [Field K] (gK : K[X]) (d : K) (lam : Kˣ)
    (P : HyperellipticAffinePoint gK (d * (lam : K) ^ 2)) :
    (twistScale gK d lam P).w = (lam : K) * P.w := rfl

/-- Equivalence between `HyperellipticAffinePoint gK d` and `{ p : K × K // d * p.2 ^ 2 = gK.eval p.1 }`. -/
def equivProd {K : Type*} [CommRing K] (gK : K[X]) (d : K) :
    HyperellipticAffinePoint gK d ≃ { p : K × K // d * p.2 ^ 2 = gK.eval p.1 } where
  toFun P := ⟨(P.t, P.w), P.eq⟩
  invFun p := ⟨p.1.1, p.1.2, p.2⟩
  left_inv P := by cases P; rfl
  right_inv p := by rcases p with ⟨⟨t, w⟩, h⟩; rfl

/-- Over a field with `d ≠ 0`, `(t, w) ↦ (t, d * w)` identifies `d * w² = g_K(t)`
with `w_new² = d * g_K(t)`. -/
def equivSqProd {K : Type*} [Field K] (gK : K[X]) {d : K} (hd : d ≠ 0) :
    HyperellipticAffinePoint gK d ≃ { p : K × K // p.2 ^ 2 = d * gK.eval p.1 } where
  toFun P := ⟨(P.t, d * P.w), by
    calc (d * P.w) ^ 2 = d * (d * P.w ^ 2) := by ring
      _ = d * gK.eval P.t := by rw [P.eq]⟩
  invFun p := ⟨p.1.1, d⁻¹ * p.1.2, by
    calc d * (d⁻¹ * p.1.2) ^ 2 = d * d⁻¹ ^ 2 * p.1.2 ^ 2 := by ring
      _ = d * d⁻¹ ^ 2 * (d * gK.eval p.1.1) := by rw [p.2]
      _ = gK.eval p.1.1 := by field_simp [hd]⟩
  left_inv P := by ext <;> simp [inv_mul_cancel_left₀ hd]
  right_inv p := by rcases p with ⟨⟨t, w⟩, h⟩; ext <;> simp [mul_inv_cancel_left₀ hd]

end HyperellipticAffinePoint

end AffinePoints

/-! ## Section 2: Odd Morphisms `C → E` `(H1)` and Lemma 3.1 Helpers -/

/-- Integral data `(H1)` for an odd non-constant morphism `ϕ : C → E`, given by
`ϕ(t, w) = (x(t), r(t) * w)` where `x(t) = xNum / xDen`, `r(t) = rNum / rDen`, and
`x(t)³ + a x(t) + b = g(t) * r(t)²` in `ℚ(t)`. -/
structure OddMorphismData (E : EllipticModelℤ) (g : Polynomial ℤ) where
  /-- Numerator of `x(t) ∈ ℚ(t)`. -/
  xNum : Polynomial ℤ
  /-- Denominator of `x(t) ∈ ℚ(t)`. -/
  xDen : Polynomial ℤ
  /-- Numerator of `r(t) ∈ ℚ(t)`. -/
  rNum : Polynomial ℤ
  /-- Denominator of `r(t) ∈ ℚ(t)`. -/
  rDen : Polynomial ℤ
  /-- Nonzero denominator `xDen`. -/
  xDen_ne_zero : xDen ≠ 0
  /-- Nonzero denominator `rDen`. -/
  rDen_ne_zero : rDen ≠ 0
  /-- Non-constancy of `x(t)` in `RatFunc ℚ`. -/
  x_nonconst : ∀ c : ℚ,
    algebraMap ℚ[X] (RatFunc ℚ) (xNum.map (Int.castRingHom ℚ)) /
      algebraMap ℚ[X] (RatFunc ℚ) (xDen.map (Int.castRingHom ℚ)) ≠ RatFunc.C c
  /-- Rational identity `x³ + a x + b = g * r²` in `RatFunc ℚ`. -/
  mor_eq :
    let x := algebraMap ℚ[X] (RatFunc ℚ) (xNum.map (Int.castRingHom ℚ)) /
      algebraMap ℚ[X] (RatFunc ℚ) (xDen.map (Int.castRingHom ℚ))
    let r := algebraMap ℚ[X] (RatFunc ℚ) (rNum.map (Int.castRingHom ℚ)) /
      algebraMap ℚ[X] (RatFunc ℚ) (rDen.map (Int.castRingHom ℚ))
    x ^ 3 + RatFunc.C (E.a : ℚ) * x + RatFunc.C (E.b : ℚ) =
      algebraMap ℚ[X] (RatFunc ℚ) (g.map (Int.castRingHom ℚ)) * r ^ 2

namespace OddMorphismData

section OddMorphismDataBasic
variable {E : EllipticModelℤ} {g : Polynomial ℤ} (ϕ : OddMorphismData E g)

/-- Cast numerator of `x` to `R[X]`. -/
noncomputable def xNumK (R : Type*) [CommRing R] : Polynomial R :=
  ϕ.xNum.map (Int.castRingHom R)

/-- Cast denominator of `x` to `R[X]`. -/
noncomputable def xDenK (R : Type*) [CommRing R] : Polynomial R :=
  ϕ.xDen.map (Int.castRingHom R)

/-- Cast numerator of `r` to `R[X]`. -/
noncomputable def rNumK (R : Type*) [CommRing R] : Polynomial R :=
  ϕ.rNum.map (Int.castRingHom R)

/-- Cast denominator of `r` to `R[X]`. -/
noncomputable def rDenK (R : Type*) [CommRing R] : Polynomial R :=
  ϕ.rDen.map (Int.castRingHom R)

theorem xNumK_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    (ϕ.xNumK R).map f = ϕ.xNumK S := by
  rw [xNumK, xNumK, Polynomial.map_map]; congr 1; ext; simp

theorem xDenK_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    (ϕ.xDenK R).map f = ϕ.xDenK S := by
  rw [xDenK, xDenK, Polynomial.map_map]; congr 1; ext; simp

theorem rDenK_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    (ϕ.rDenK R).map f = ϕ.rDenK S := by
  rw [rDenK, rDenK, Polynomial.map_map]; congr 1; ext; simp

/-- Rational function `x(t)` in `RatFunc K`. -/
noncomputable def xRat (K : Type*) [Field K] : RatFunc K :=
  algebraMap K[X] (RatFunc K) (ϕ.xNumK K) / algebraMap K[X] (RatFunc K) (ϕ.xDenK K)

/-- Rational function `r(t)` in `RatFunc K`. -/
noncomputable def rRat (K : Type*) [Field K] : RatFunc K :=
  algebraMap K[X] (RatFunc K) (ϕ.rNumK K) / algebraMap K[X] (RatFunc K) (ϕ.rDenK K)

/-- Twisted `x`-coordinate `d * x(t)` in `RatFunc K`. -/
noncomputable def twistXRat (K : Type*) [Field K] (d : K) : RatFunc K :=
  algebraMap K (RatFunc K) d * ϕ.xRat K

/-- Cleared-denominator polynomial identity in `ℤ[X]`. -/
theorem poly_eq_int :
    ϕ.xNum ^ 3 * ϕ.rDen ^ 2 + Polynomial.C E.a * ϕ.xNum * ϕ.xDen ^ 2 * ϕ.rDen ^ 2 +
      Polynomial.C E.b * ϕ.xDen ^ 3 * ϕ.rDen ^ 2 =
    g * ϕ.rNum ^ 2 * ϕ.xDen ^ 3 := by
  have hx0 : ϕ.xDenK ℚ ≠ 0 := by
    rw [xDenK, Polynomial.map_ne_zero_iff Int.cast_injective]; exact ϕ.xDen_ne_zero
  have hr0 : ϕ.rDenK ℚ ≠ 0 := by
    rw [rDenK, Polynomial.map_ne_zero_iff Int.cast_injective]; exact ϕ.rDen_ne_zero
  have hx_alg : algebraMap ℚ[X] (RatFunc ℚ) (ϕ.xDenK ℚ) ≠ 0 :=
    algebraMap_ne_zero (IsFractionRing.injective ℚ[X] (RatFunc ℚ)) hx0
  have hr_alg : algebraMap ℚ[X] (RatFunc ℚ) (ϕ.rDenK ℚ) ≠ 0 :=
    algebraMap_ne_zero (IsFractionRing.injective ℚ[X] (RatFunc ℚ)) hr0
  apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
  apply IsFractionRing.injective ℚ[X] (RatFunc ℚ)
  have hmor := ϕ.mor_eq
  change (algebraMap ℚ[X] (RatFunc ℚ) (ϕ.xNumK ℚ) /
      algebraMap ℚ[X] (RatFunc ℚ) (ϕ.xDenK ℚ)) ^ 3 +
    RatFunc.C (E.a : ℚ) * (algebraMap ℚ[X] (RatFunc ℚ) (ϕ.xNumK ℚ) /
      algebraMap ℚ[X] (RatFunc ℚ) (ϕ.xDenK ℚ)) + RatFunc.C (E.b : ℚ) =
    algebraMap ℚ[X] (RatFunc ℚ) (g.map (Int.castRingHom ℚ)) *
      (algebraMap ℚ[X] (RatFunc ℚ) (ϕ.rNumK ℚ) /
        algebraMap ℚ[X] (RatFunc ℚ) (ϕ.rDenK ℚ)) ^ 2 at hmor
  field_simp [hx_alg, hr_alg] at hmor
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_C, Int.coe_castRingHom]
  change algebraMap ℚ[X] (RatFunc ℚ) (ϕ.xNumK ℚ ^ 3 * ϕ.rDenK ℚ ^ 2 +
      Polynomial.C (E.a : ℚ) * ϕ.xNumK ℚ * ϕ.xDenK ℚ ^ 2 * ϕ.rDenK ℚ ^ 2 +
      Polynomial.C (E.b : ℚ) * ϕ.xDenK ℚ ^ 3 * ϕ.rDenK ℚ ^ 2) =
    algebraMap ℚ[X] (RatFunc ℚ) (g.map (Int.castRingHom ℚ) * ϕ.rNumK ℚ ^ 2 * ϕ.xDenK ℚ ^ 3)
  simp only [map_add, map_mul, map_pow, RatFunc.algebraMap_C]
  linear_combination hmor

/-- Pushed cleared-denominator polynomial identity over any commutative ring `R`. -/
theorem poly_eq_ring (R : Type*) [CommRing R] :
    ϕ.xNumK R ^ 3 * ϕ.rDenK R ^ 2 +
      Polynomial.C (E.a : R) * ϕ.xNumK R * ϕ.xDenK R ^ 2 * ϕ.rDenK R ^ 2 +
      Polynomial.C (E.b : R) * ϕ.xDenK R ^ 3 * ϕ.rDenK R ^ 2 =
    g.map (Int.castRingHom R) * ϕ.rNumK R ^ 2 * ϕ.xDenK R ^ 3 := by
  simpa [xNumK, xDenK, rNumK, rDenK, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_C] using congrArg (Polynomial.map (Int.castRingHom R)) ϕ.poly_eq_int

/-- In `RatFunc K`, `x(t)³ + a x(t) + b = g_K(t) * r(t)²` whenever `xDenK ≠ 0` and `rDenK ≠ 0`. -/
theorem rat_eq_of_ne_zero (K : Type*) [Field K] (hx : ϕ.xDenK K ≠ 0) (hr : ϕ.rDenK K ≠ 0) :
    ϕ.xRat K ^ 3 + algebraMap K (RatFunc K) (E.a : K) * ϕ.xRat K +
      algebraMap K (RatFunc K) (E.b : K) =
      algebraMap K[X] (RatFunc K) (g.map (Int.castRingHom K)) * ϕ.rRat K ^ 2 := by
  have hx_alg := algebraMap_ne_zero (IsFractionRing.injective K[X] (RatFunc K)) hx
  have hr_alg := algebraMap_ne_zero (IsFractionRing.injective K[X] (RatFunc K)) hr
  have hpoly := congrArg (algebraMap K[X] (RatFunc K)) (ϕ.poly_eq_ring K)
  simp only [map_add, map_mul, map_pow, RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C] at hpoly
  rw [xRat, rRat]; field_simp [hx_alg, hr_alg]; linear_combination hpoly

private theorem twist_rat_eq_of_ne_zero (K : Type*) [Field K] (d : K)
    (hx : ϕ.xDenK K ≠ 0) (hr : ϕ.rDenK K ≠ 0) :
    (ϕ.twistXRat K d) ^ 3 +
      algebraMap K (RatFunc K) (E.a * d ^ 2) * ϕ.twistXRat K d +
      algebraMap K (RatFunc K) (E.b * d ^ 3) =
      algebraMap K (RatFunc K) d * algebraMap K[X] (RatFunc K) (g.map (Int.castRingHom K)) *
        (algebraMap K (RatFunc K) d * ϕ.rRat K) ^ 2 := by
  have hmul := congrArg (· * algebraMap K (RatFunc K) d ^ 3) (ϕ.rat_eq_of_ne_zero K hx hr)
  rw [twistXRat]; simp only [map_mul, map_pow] at hmul ⊢; linear_combination hmul

end OddMorphismDataBasic

end OddMorphismData

section EllipticTwistAndPullback

private theorem twistCurve_discr (E : EllipticModelℤ) (R : Type*) [CommRing R] (d : R) :
    (E.twistCurve d).Δ = d ^ 6 * (E.toWeierstrassCurve R).Δ := by
  simp only [EllipticModelℤ.twistCurve, EllipticModelℤ.toWeierstrassCurve,
    WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]
  ring

/-- `E.twistCurve 1` equals `E.toWeierstrassCurve`. -/
theorem twistCurve_one (E : EllipticModelℤ) (R : Type*) [CommRing R] :
    E.twistCurve (1 : R) = E.toWeierstrassCurve R := by
  ext <;> simp [EllipticModelℤ.twistCurve, EllipticModelℤ.toWeierstrassCurve]

/-- If `E.toWeierstrassCurve K` is elliptic and `d ≠ 0` in a field `K`, then `E.twistCurve d`
is elliptic. -/
theorem isElliptic_twist_of_isElliptic (E : EllipticModelℤ) {K : Type*} [Field K]
    [W : (E.toWeierstrassCurve K).IsElliptic] {d : K} (hd : d ≠ 0) :
    (E.twistCurve d).IsElliptic :=
  ⟨by rw [twistCurve_discr]; exact ((IsUnit.mk0 d hd).pow 6).mul W.isUnit⟩

/-- Transfer `IsElliptic` of `E.toWeierstrassCurve` from `ZMod p` to any algebra over `ZMod p`. -/
theorem isElliptic_of_goodReduction_algebra (E : EllipticModelℤ) {p : ℕ}
    (hp : E.HasGoodReductionAt p) (k : Type*) [Field k] [Algebra (ZMod p) k] :
    (E.toWeierstrassCurve k).IsElliptic := by
  have : Fact p.Prime := ⟨hp.1⟩
  have hΔ_zmod : (E.toWeierstrassCurve (ZMod p)).Δ ≠ 0 :=
    (E.isElliptic_zmod hp).isUnit.ne_zero
  have hΔ_map : algebraMap (ZMod p) k (E.toWeierstrassCurve (ZMod p)).Δ =
      (E.toWeierstrassCurve k).Δ := by
    simp only [EllipticModelℤ.toWeierstrassCurve, WeierstrassCurve.Δ,
      WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
      WeierstrassCurve.b₈, map_add, map_sub, map_mul, map_pow, map_neg,
      map_ofNat, map_zero, map_intCast]
  exact ⟨IsUnit.mk0 _ (hΔ_map ▸ algebraMap_ne_zero (algebraMap (ZMod p) k).injective hΔ_zmod)⟩

/-- Twist curve equation for the pullback point `(ϕ.twistXRat K d, d * ϕ.rRat K * genW)`
in `HyperellipticField K gK d`. -/
theorem OddMorphismData.equation_twist {E : EllipticModelℤ} {g : Polynomial ℤ}
    (ϕ : OddMorphismData E g) (K : Type*) [Field K] (d : K)
    (hx : ϕ.xDenK K ≠ 0) (hr : ϕ.rDenK K ≠ 0) :
    let gK := g.map (Int.castRingHom K)
    let F := HyperellipticField K gK d
    let xF : F := algebraMap (RatFunc K) F (ϕ.twistXRat K d)
    let yF : F := algebraMap (RatFunc K) F (algebraMap K (RatFunc K) d * ϕ.rRat K) *
      HyperellipticField.genW K gK d
    ((E.twistCurve d).toAffine.baseChange F).Equation xF yF := by
  intro gK F xF yF
  rw [WeierstrassCurve.Affine.equation_iff]
  simp only [WeierstrassCurve.Affine.baseChange_a₁, WeierstrassCurve.Affine.baseChange_a₂,
    WeierstrassCurve.Affine.baseChange_a₃, WeierstrassCurve.Affine.baseChange_a₄,
    WeierstrassCurve.Affine.baseChange_a₆, EllipticModelℤ.twistCurve,
    map_zero, zero_mul, add_zero]
  have h := congrArg (algebraMap (RatFunc K) F) (ϕ.twist_rat_eq_of_ne_zero K d hx hr)
  simp only [map_add, map_mul, map_pow, ← IsScalarTower.algebraMap_apply K (RatFunc K) F] at h
  have h' : algebraMap (RatFunc K) F (algebraMap K (RatFunc K) d * ϕ.rRat K) ^ 2 *
      algebraMap (RatFunc K) F (algebraMap K (RatFunc K) d * algebraMap K[X] (RatFunc K) gK) =
      algebraMap K F d * algebraMap (RatFunc K) F (algebraMap K[X] (RatFunc K) gK) *
        (algebraMap K F d * algebraMap (RatFunc K) F (ϕ.rRat K)) ^ 2 := by
    simp only [map_mul, ← IsScalarTower.algebraMap_apply K (RatFunc K) F]; ring
  calc yF ^ 2 = algebraMap (RatFunc K) F (algebraMap K (RatFunc K) d * ϕ.rRat K) ^ 2 *
          algebraMap (RatFunc K) F (algebraMap K (RatFunc K) d * algebraMap K[X] (RatFunc K) gK) := by
        dsimp [yF]; rw [mul_pow, HyperellipticField.genW_sq]; rfl
    _ = xF ^ 3 + algebraMap K F (E.a * d ^ 2) * xF + algebraMap K F (E.b * d ^ 3) := by
        dsimp only [xF, gK]
        rw [h', ← h]
        simp only [map_mul, map_pow]

/-- Function field embedding `K(E_d) →ₐ[K] K(C_d)` induced by `OddMorphismData`. -/
noncomputable def OddMorphismData.pullbackAlgHom {E : EllipticModelℤ} {g : Polynomial ℤ}
    (ϕ : OddMorphismData E g) (K : Type*) [Field K] (d : K)
    [Fact (Irreducible (twistCurvePoly K (g.map (Int.castRingHom K)) d))]
    (hx : ϕ.xDenK K ≠ 0) (hr : ϕ.rDenK K ≠ 0)
    (hnc : ∀ c : K, ϕ.twistXRat K d ≠ RatFunc.C c) :
    (E.twistCurve d).toAffine.FunctionField →ₐ[K]
      HyperellipticField K (g.map (Int.castRingHom K)) d :=
  let gK := g.map (Int.castRingHom K)
  let F := HyperellipticField K gK d
  have htr : Transcendental K (algebraMap (RatFunc K) F (ϕ.twistXRat K d)) :=
    (transcendental_algebraMap_iff (IsScalarTower.toAlgHom K (RatFunc K) F).injective).mpr
      (RatFunc.transcendental_of_ne_C (ϕ.twistXRat K d) fun ⟨c, hc⟩ ↦ hnc c hc)
  WeierstrassCurve.Affine.functionFieldLift (ϕ.equation_twist K d hx hr) htr

@[simp]
theorem OddMorphismData.pullbackAlgHom_genericX {E : EllipticModelℤ} {g : Polynomial ℤ}
    (ϕ : OddMorphismData E g) (K : Type*) [Field K] (d : K)
    [Fact (Irreducible (twistCurvePoly K (g.map (Int.castRingHom K)) d))]
    (hx : ϕ.xDenK K ≠ 0) (hr : ϕ.rDenK K ≠ 0)
    (hnc : ∀ c : K, ϕ.twistXRat K d ≠ RatFunc.C c) :
    ϕ.pullbackAlgHom K d hx hr hnc ((E.twistCurve d).toAffine).genericX =
      algebraMap (RatFunc K) _ (ϕ.twistXRat K d) := by
  dsimp only [OddMorphismData.pullbackAlgHom]
  exact WeierstrassCurve.Affine.functionFieldLift_genericX _ _

@[simp]
theorem OddMorphismData.pullbackAlgHom_genericY {E : EllipticModelℤ} {g : Polynomial ℤ}
    (ϕ : OddMorphismData E g) (K : Type*) [Field K] (d : K)
    [Fact (Irreducible (twistCurvePoly K (g.map (Int.castRingHom K)) d))]
    (hx : ϕ.xDenK K ≠ 0) (hr : ϕ.rDenK K ≠ 0)
    (hnc : ∀ c : K, ϕ.twistXRat K d ≠ RatFunc.C c) :
    ϕ.pullbackAlgHom K d hx hr hnc ((E.twistCurve d).toAffine).genericY =
      algebraMap (RatFunc K) _ (algebraMap K (RatFunc K) d * ϕ.rRat K) *
        HyperellipticField.genW K (g.map (Int.castRingHom K)) d := by
  dsimp only [OddMorphismData.pullbackAlgHom]
  exact WeierstrassCurve.Affine.functionFieldLift_genericY _ _

theorem OddMorphismData.twistXRat_ne_C_of_xRat_ne_C {E : EllipticModelℤ} {g : Polynomial ℤ}
    (ϕ : OddMorphismData E g) {K : Type*} [Field K] {d : K} (hd : d ≠ 0)
    (hnc : ∀ c : K, ϕ.xRat K ≠ RatFunc.C c) :
    ∀ c : K, ϕ.twistXRat K d ≠ RatFunc.C c := by
  intro c hc
  apply hnc (d⁻¹ * c)
  have hd_rat : algebraMap K (RatFunc K) d ≠ 0 :=
    algebraMap_ne_zero (algebraMap K (RatFunc K)).injective hd
  rw [OddMorphismData.twistXRat] at hc
  calc ϕ.xRat K = (algebraMap K (RatFunc K) d)⁻¹ * (algebraMap K (RatFunc K) d * ϕ.xRat K) := by
        rw [← mul_assoc, inv_mul_cancel₀ hd_rat, one_mul]
    _ = RatFunc.C (d⁻¹ * c) := by
        rw [hc]; simp [RatFunc.algebraMap_eq_C, ← map_inv₀, ← map_mul]

/-- The hyperelliptic involution `ι` anti-commutes with the pullback of an odd morphism:
`ι ∘ ϕ^* = ϕ^* ∘ [-1]^*`. -/
theorem OddMorphismData.hyperellipticInv_comp_pullbackAlgHom {E : EllipticModelℤ} {g : Polynomial ℤ}
    (ϕ : OddMorphismData E g) (K : Type*) [Field K] (d : K)
    (hx : ϕ.xDenK K ≠ 0) (hr : ϕ.rDenK K ≠ 0)
    (hnc : ∀ c : K, ϕ.twistXRat K d ≠ RatFunc.C c)
    [Fact (Irreducible (twistCurvePoly K (g.map (Int.castRingHom K)) d))] :
    let gK := g.map (Int.castRingHom K)
    let W := (E.twistCurve d).toAffine
    let φ := ϕ.pullbackAlgHom K d hx hr hnc
    ((HyperellipticField.hyperellipticInv K gK d).toAlgHom.restrictScalars K).comp φ =
      φ.comp (TauCeti.Isogeny.negIsogeny W).fieldPullback := by
  intro gK W φ
  apply AlgHom.toRingHom_injective
  apply WeierstrassCurve.Affine.FunctionField.ringHom_ext
  · intro a
    change (HyperellipticField.hyperellipticInv K gK d) (φ (algebraMap K W.FunctionField a)) =
      φ ((TauCeti.Isogeny.negIsogeny W).fieldPullback (algebraMap K W.FunctionField a))
    rw [φ.commutes a, (TauCeti.Isogeny.negIsogeny W).fieldPullback.commutes a, φ.commutes a,
      IsScalarTower.algebraMap_apply K (RatFunc K) (HyperellipticField K gK d), AlgEquiv.commutes]
  · change (HyperellipticField.hyperellipticInv K gK d) (φ W.genericX) =
      φ ((TauCeti.Isogeny.negIsogeny W).fieldPullback W.genericX)
    rw [TauCeti.Isogeny.fieldPullback_negIsogeny_genericX,
      show φ W.genericX = algebraMap (RatFunc K) _ (ϕ.twistXRat K d) from
        ϕ.pullbackAlgHom_genericX K d hx hr hnc,
      AlgEquiv.commutes]
  · change (HyperellipticField.hyperellipticInv K gK d) (φ W.genericY) =
      φ ((TauCeti.Isogeny.negIsogeny W).fieldPullback W.genericY)
    have hneg_y : (TauCeti.Isogeny.negIsogeny W).fieldPullback W.genericY = -W.genericY := by
      have ha₁ : (W.baseChange W.FunctionField).a₁ = 0 := by
        change algebraMap K W.FunctionField W.a₁ = 0; rw [show W.a₁ = 0 from rfl, map_zero]
      have ha₃ : (W.baseChange W.FunctionField).a₃ = 0 := by
        change algebraMap K W.FunctionField W.a₃ = 0; rw [show W.a₃ = 0 from rfl, map_zero]
      rw [TauCeti.Isogeny.fieldPullback_negIsogeny_genericY, WeierstrassCurve.Affine.negY,
        ha₁, ha₃, zero_mul, sub_zero, sub_zero]
    rw [hneg_y, map_neg, show φ W.genericY = _ from ϕ.pullbackAlgHom_genericY K d hx hr hnc,
      map_mul, AlgEquiv.commutes, HyperellipticField.hyperellipticInv_genW, mul_neg]

private theorem adjoin_C_mul_eq {K L : Type*} [Field K] [Field L] [Algebra K L]
    {d : K} (hd : d ≠ 0) (x : L) :
    K⟮algebraMap K L d * x⟯ = K⟮x⟯ := by
  refine le_antisymm (IntermediateField.adjoin_le_iff.mpr fun z hz ↦ ?_)
      (IntermediateField.adjoin_le_iff.mpr fun z hz ↦ ?_)
  · rw [Set.mem_singleton_iff.mp hz]
    exact mul_mem (IntermediateField.algebraMap_mem _ d) (IntermediateField.mem_adjoin_simple_self _ x)
  · rw [Set.mem_singleton_iff.mp hz]
    have hmul : algebraMap K L d⁻¹ * (algebraMap K L d * x) = x := by
      rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hd, map_one, one_mul]
    exact Eq.subst (motive := fun z ↦ z ∈ K⟮algebraMap K L d * x⟯) hmul
      (mul_mem (IntermediateField.algebraMap_mem _ d⁻¹)
        (IntermediateField.mem_adjoin_simple_self _ _))

/-- Degree identity `[K(C_d) : im K(E_d)] = [K(t) : K(x(t))]` for any twist `d ≠ 0`. -/
theorem OddMorphismData.finrank_pullbackAlgHom {E : EllipticModelℤ} {g : Polynomial ℤ}
    (ϕ : OddMorphismData E g) (K : Type*) [Field K] {d : K} (hd : d ≠ 0)
    (hx : ϕ.xDenK K ≠ 0) (hr : ϕ.rDenK K ≠ 0)
    (hnc : ∀ c : K, ϕ.xRat K ≠ RatFunc.C c)
    [Fact (Irreducible (twistCurvePoly K (g.map (Int.castRingHom K)) d))] :
    Module.finrank (AlgHom.fieldRange
      (ϕ.pullbackAlgHom K d hx hr (ϕ.twistXRat_ne_C_of_xRat_ne_C hd hnc)))
      (HyperellipticField K (g.map (Int.castRingHom K)) d) =
      Module.finrank K⟮ϕ.xRat K⟯ (RatFunc K) := by
  let gK := g.map (Int.castRingHom K)
  let F := HyperellipticField K gK d
  let W := (E.twistCurve d).toAffine
  let φ := ϕ.pullbackAlgHom K d hx hr (ϕ.twistXRat_ne_C_of_xRat_ne_C hd hnc)
  have hφX : φ W.genericX = algebraMap (RatFunc K) F (ϕ.twistXRat K d) :=
    ϕ.pullbackAlgHom_genericX K d hx hr _
  have hrat_map : (W.ratFuncRange).map φ = K⟮algebraMap (RatFunc K) F (ϕ.twistXRat K d)⟯ := by
    rw [WeierstrassCurve.Affine.ratFuncRange_eq_map, ← RatFunc.adjoin_X,
      IntermediateField.adjoin_map, Set.image_singleton,
      IntermediateField.adjoin_map, Set.image_singleton]
    congr 1; ext z; simp only [Set.mem_singleton_iff]
    rw [WeierstrassCurve.Affine.toAlgHom_ratFuncX, ← WeierstrassCurve.Affine.genericX_eq_algebraMap, hφX]
  have h1 : Module.finrank K⟮algebraMap (RatFunc K) F (ϕ.twistXRat K d)⟯ F =
      2 * Module.finrank (AlgHom.fieldRange φ) F := by
    rw [← hrat_map]; exact W.finrank_map_ratFuncRange φ
  let e_rat : RatFunc K →ₐ[K] F := IsScalarTower.toAlgHom K (RatFunc K) F
  let B : IntermediateField K F := e_rat.fieldRange
  let equivB : RatFunc K ≃+* B := (AlgEquiv.ofInjectiveField e_rat).toRingEquiv
  have hle : K⟮algebraMap (RatFunc K) F (ϕ.twistXRat K d)⟯ ≤ B :=
    IntermediateField.adjoin_le_iff.mpr fun z hz ↦ (Set.mem_singleton_iff.mp hz) ▸ ⟨ϕ.twistXRat K d, rfl⟩
  let _ : Algebra K⟮algebraMap (RatFunc K) F (ϕ.twistXRat K d)⟯ B :=
    (IntermediateField.inclusion hle).toRingHom.toAlgebra
  have : IsScalarTower K⟮algebraMap (RatFunc K) F (ϕ.twistXRat K d)⟯ B F :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hBF : Module.finrank B F = 2 := by
    rw [← Algebra.finrank_eq_of_equiv_equiv equivB (RingEquiv.refl F) (RingHom.ext fun _ ↦ rfl)]
    exact HyperellipticField.finrank_ratFunc
  have hadj_map : K⟮ϕ.twistXRat K d⟯.map e_rat = K⟮algebraMap (RatFunc K) F (ϕ.twistXRat K d)⟯ := by
    rw [IntermediateField.adjoin_map, Set.image_singleton]; rfl
  have hKB : Module.finrank K⟮ϕ.twistXRat K d⟯ (RatFunc K) =
      Module.finrank K⟮algebraMap (RatFunc K) F (ϕ.twistXRat K d)⟯ B :=
    Algebra.finrank_eq_of_equiv_equiv
      ((IntermediateField.equivMap K⟮ϕ.twistXRat K d⟯ e_rat).trans
        (IntermediateField.equivOfEq hadj_map)).toRingEquiv
      equivB (RingHom.ext fun _ ↦ Subtype.ext rfl)
  have hmul_eq : 2 * Module.finrank (AlgHom.fieldRange φ) F =
      Module.finrank K⟮ϕ.twistXRat K d⟯ (RatFunc K) * 2 := by
    rw [← h1, ← Module.finrank_mul_finrank _ B F, hBF, hKB]
  rw [OddMorphismData.twistXRat, adjoin_C_mul_eq hd (ϕ.xRat K)] at hmul_eq
  exact Nat.eq_of_mul_eq_mul_right zero_lt_two (by rw [mul_comm] at hmul_eq; exact hmul_eq)

/-- Rational-point evaluation `ϕ_d(t, w) = (d * x(t), d² * r(t) * w)` from `d * w² = g_K(t)`
to `E_d : y² = x³ + a d² x + b d³`. -/
theorem OddMorphismData.equation_evalAffinePoint {E : EllipticModelℤ} {g : Polynomial ℤ}
    (ϕ : OddMorphismData E g) {K : Type*} [Field K] {d : K}
    (pt : HyperellipticAffinePoint (g.map (Int.castRingHom K)) d)
    (hx : (ϕ.xDenK K).eval pt.t ≠ 0) (hr : (ϕ.rDenK K).eval pt.t ≠ 0) :
    let x_pt := d * ((ϕ.xNumK K).eval pt.t / (ϕ.xDenK K).eval pt.t)
    let y_pt := d ^ 2 * ((ϕ.rNumK K).eval pt.t / (ϕ.rDenK K).eval pt.t) * pt.w
    (E.twistCurve d).toAffine.Equation x_pt y_pt := by
  intro x_pt y_pt
  rw [WeierstrassCurve.Affine.equation_iff]
  simp only [EllipticModelℤ.twistCurve, zero_mul, add_zero]
  have heval := congrArg (Polynomial.eval pt.t) (ϕ.poly_eq_ring K)
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C] at heval
  calc y_pt ^ 2 = d ^ 3 * ((ϕ.rNumK K).eval pt.t / (ϕ.rDenK K).eval pt.t) ^ 2 * (d * pt.w ^ 2) := by
        dsimp [y_pt]; ring
    _ = d ^ 3 * ((ϕ.rNumK K).eval pt.t / (ϕ.rDenK K).eval pt.t) ^ 2 *
          (g.map (Int.castRingHom K)).eval pt.t := by rw [pt.eq]
    _ = x_pt ^ 3 + (E.a : K) * d ^ 2 * x_pt + (E.b : K) * d ^ 3 := by
        dsimp [x_pt]; field_simp [hx, hr]; linear_combination d ^ 3 * heval.symm

/-- Evaluate an affine point `(t, w)` on `d * w² = g_K(t)` under `ϕ_d` to `(E.twistCurve d)(K)`. -/
noncomputable def OddMorphismData.evalAffinePoint {E : EllipticModelℤ} {g : Polynomial ℤ}
    (ϕ : OddMorphismData E g) {K : Type*} [Field K]
    [(E.toWeierstrassCurve K).IsElliptic] {d : K} (hd : d ≠ 0)
    (pt : HyperellipticAffinePoint (g.map (Int.castRingHom K)) d)
    (hx : (ϕ.xDenK K).eval pt.t ≠ 0) (hr : (ϕ.rDenK K).eval pt.t ≠ 0) :
    (E.twistCurve d).toAffine.Point :=
  haveI := isElliptic_twist_of_isElliptic E hd
  WeierstrassCurve.Affine.Point.some _ _ <|
    WeierstrassCurve.Affine.equation_iff_nonsingular.mp (ϕ.equation_evalAffinePoint pt hx hr)

/-- Lemma 3.1(i): Twist variable change relating `E_{d * lam²}` to `E_d`. -/
theorem twistCurve_variableChange_mul_sq (E : EllipticModelℤ) {K : Type*} [Field K]
    (d : K) (lam : Kˣ) :
    WeierstrassCurve.VariableChange.mk lam 0 0 0 • (E.twistCurve (d * (lam : K) ^ 2)) =
      E.twistCurve d := by
  ext <;> simp [WeierstrassCurve.variableChange_def, EllipticModelℤ.twistCurve] <;>
    field_simp [lam.ne_zero]

/-- Twist scaling isomorphism `(E.twistCurve (d * lam²)).toAffine.Point ≃+ (E.twistCurve d).toAffine.Point`
sending `(x', y') ↦ (lam⁻² x', lam⁻³ y')`. -/
noncomputable def twistScaleEllipticPoint (E : EllipticModelℤ) {K : Type*} [Field K]
    [DecidableEq K] (d : K) (lam : Kˣ) :
    (E.twistCurve (d * (lam : K) ^ 2)).toAffine.Point ≃+ (E.twistCurve d).toAffine.Point :=
  (WeierstrassCurve.Affine.Point.addEquivVariableChange
    (W := E.twistCurve (d * (lam : K) ^ 2))
    (C := WeierstrassCurve.VariableChange.mk lam 0 0 0)).symm.trans
    (AddEquiv.cast (M := fun V : WeierstrassCurve K ↦ V.toAffine.Point)
      (twistCurve_variableChange_mul_sq E d lam))

/-- Lemma 3.1(iii) algebraic degree helper: if `a, b ∈ K[X]` are coprime with `b ≠ 0` and
`0 < max a.natDegree b.natDegree`, then `[K(t) : K(a/b)] = max a.natDegree b.natDegree`. -/
theorem finrank_ratFunc_div_eq_max_natDegree {K : Type*} [Field K] {a b : K[X]}
    (hb : b ≠ 0) (hcop : IsCoprime a b) (_hmax : 0 < max a.natDegree b.natDegree) :
    Module.finrank K⟮algebraMap K[X] (RatFunc K) a / algebraMap K[X] (RatFunc K) b⟯
      (RatFunc K) = max a.natDegree b.natDegree := by
  set r : RatFunc K := algebraMap K[X] (RatFunc K) a / algebraMap K[X] (RatFunc K) b
  have hb_alg := algebraMap_ne_zero (IsFractionRing.injective K[X] (RatFunc K)) hb
  have hden_alg := algebraMap_ne_zero (IsFractionRing.injective K[X] (RatFunc K)) (RatFunc.denom_ne_zero r)
  have heq : r.num * b = a * r.denom := IsFractionRing.injective K[X] (RatFunc K) <| by
    simpa [map_mul] using (div_eq_div_iff hden_alg hb_alg).mp (RatFunc.num_div_denom r)
  have hcop_r := RatFunc.isCoprime_num_denom r
  have hassoc_num : Associated r.num a := associated_of_dvd_dvd
    (hcop_r.dvd_of_dvd_mul_right ⟨b, by rw [← heq]⟩)
    (hcop.dvd_of_dvd_mul_right ⟨r.denom, by rw [heq]⟩)
  have hassoc_den : Associated r.denom b := associated_of_dvd_dvd
    (hcop_r.symm.dvd_of_dvd_mul_left ⟨a, by rw [mul_comm r.denom a, heq]⟩)
    (hcop.symm.dvd_of_dvd_mul_left ⟨r.num, by rw [mul_comm b r.num, ← heq]⟩)
  have hdeg_num : r.num.natDegree = a.natDegree := by
    rcases eq_or_ne a 0 with rfl | ha0
    · rw [zero_mul] at heq
      rw [(mul_eq_zero.mp heq).resolve_right hb, Polynomial.natDegree_zero]
    · have hnum0 : r.num ≠ 0 := fun h0 ↦ by
        rw [h0, zero_mul] at heq; exact mul_ne_zero ha0 (RatFunc.denom_ne_zero r) heq.symm
      exact le_antisymm (Polynomial.natDegree_le_of_dvd hassoc_num.dvd ha0)
        (Polynomial.natDegree_le_of_dvd hassoc_num.symm.dvd hnum0)
  have hdeg_den : r.denom.natDegree = b.natDegree :=
    le_antisymm (Polynomial.natDegree_le_of_dvd hassoc_den.dvd hb)
      (Polynomial.natDegree_le_of_dvd hassoc_den.symm.dvd (RatFunc.denom_ne_zero r))
  rw [RatFunc.finrank_eq_max_natDegree r, hdeg_num, hdeg_den]

theorem finrank_ratFunc_div_ne_C_of_max_pos {K : Type*} [Field K] {a b : K[X]}
    (hb : b ≠ 0) (hcop : IsCoprime a b) (hmax : 0 < max a.natDegree b.natDegree) :
    ∀ c : K, algebraMap K[X] (RatFunc K) a / algebraMap K[X] (RatFunc K) b ≠ RatFunc.C c := by
  intro c hc
  have hb_alg := algebraMap_ne_zero (IsFractionRing.injective K[X] (RatFunc K)) hb
  have ha_eq : a = Polynomial.C c * b := IsFractionRing.injective K[X] (RatFunc K) <| by
    rw [map_mul, RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C]; exact (div_eq_iff hb_alg).mp hc
  have hdeg_b := Polynomial.natDegree_eq_zero_of_isUnit (hcop.symm.isUnit_of_dvd' dvd_rfl ⟨Polynomial.C c, by rw [ha_eq, mul_comm]⟩)
  have hdeg_a : a.natDegree = 0 :=
    Nat.eq_zero_of_le_zero (by simpa [ha_eq, hdeg_b] using Polynomial.natDegree_C_mul_le c b)
  omega

/-- Good reduction predicate `(H2)` for a morphism `ϕ : C → E` at prime `p`:
both `E` and `C` have good reduction at `p`, the denominators of `ϕ` stay nonzero mod `p`,
and the reduced rational map `x_p(t)` retains the same degree as `x_ℚ(t)`. -/
structure OddMorphismData.HasGoodReductionAt {E : EllipticModelℤ} {C : HyperellipticCurveData}
    (ϕ : OddMorphismData E C.g) (p : ℕ) : Prop where
  elliptic_good : E.HasGoodReductionAt p
  curve_good : C.HasGoodReductionAt p
  xDen_lc_not_dvd : ¬ ((p : ℤ) ∣ ϕ.xDen.leadingCoeff)
  rDen_lc_not_dvd : ¬ ((p : ℤ) ∣ ϕ.rDen.leadingCoeff)
  coprime_rat : IsCoprime (ϕ.xNumK ℚ) (ϕ.xDenK ℚ)
  coprime_zmod : IsCoprime (ϕ.xNumK (ZMod p)) (ϕ.xDenK (ZMod p))
  max_natDegree_eq :
    max (ϕ.xNumK (ZMod p)).natDegree (ϕ.xDenK (ZMod p)).natDegree =
      max (ϕ.xNumK ℚ).natDegree (ϕ.xDenK ℚ).natDegree

theorem finrank_ratFunc_rat_alg_congr (a₁ a₂ : Algebra ℚ (RatFunc ℚ)) (x : RatFunc ℚ) :
    (let _ : Algebra ℚ (RatFunc ℚ) := a₁; Module.finrank ℚ⟮x⟯ (RatFunc ℚ)) =
      (let _ : Algebra ℚ (RatFunc ℚ) := a₂; Module.finrank ℚ⟮x⟯ (RatFunc ℚ)) := by
  cases Subsingleton.elim a₁ a₂; rfl

namespace OddMorphismData.HasGoodReductionAt

variable {E : EllipticModelℤ} {C : HyperellipticCurveData} {ϕ : OddMorphismData E C.g} {p : ℕ}

theorem xDenK_ne_zero_zmod (hp : ϕ.HasGoodReductionAt p) : ϕ.xDenK (ZMod p) ≠ 0 := by
  have : Fact p.Prime := ⟨hp.curve_good.1⟩
  intro h0; apply hp.xDen_lc_not_dvd
  rw [← CharP.intCast_eq_zero_iff (ZMod p) p]
  have hlc : (ϕ.xDenK (ZMod p)).coeff ϕ.xDen.natDegree = 0 := by rw [h0, Polynomial.coeff_zero]
  simpa [OddMorphismData.xDenK, Polynomial.coeff_map] using hlc

theorem rDenK_ne_zero_zmod (hp : ϕ.HasGoodReductionAt p) : ϕ.rDenK (ZMod p) ≠ 0 := by
  have : Fact p.Prime := ⟨hp.curve_good.1⟩
  intro h0; apply hp.rDen_lc_not_dvd
  rw [← CharP.intCast_eq_zero_iff (ZMod p) p]
  have hlc : (ϕ.rDenK (ZMod p)).coeff ϕ.rDen.natDegree = 0 := by rw [h0, Polynomial.coeff_zero]
  simpa [OddMorphismData.rDenK, Polynomial.coeff_map] using hlc

theorem xDenK_ne_zero_of_algebra (hp : ϕ.HasGoodReductionAt p) (k : Type*) [Field k]
    [Algebra (ZMod p) k] : ϕ.xDenK k ≠ 0 := by
  have : Fact p.Prime := ⟨hp.curve_good.1⟩
  rw [← ϕ.xDenK_map (algebraMap (ZMod p) k),
    Polynomial.map_ne_zero_iff (algebraMap (ZMod p) k).injective]
  exact hp.xDenK_ne_zero_zmod

theorem rDenK_ne_zero_of_algebra (hp : ϕ.HasGoodReductionAt p) (k : Type*) [Field k]
    [Algebra (ZMod p) k] : ϕ.rDenK k ≠ 0 := by
  have : Fact p.Prime := ⟨hp.curve_good.1⟩
  rw [← ϕ.rDenK_map (algebraMap (ZMod p) k),
    Polynomial.map_ne_zero_iff (algebraMap (ZMod p) k).injective]
  exact hp.rDenK_ne_zero_zmod

theorem max_natDegree_rat_pos (_hp : ϕ.HasGoodReductionAt p) :
    0 < max (ϕ.xNumK ℚ).natDegree (ϕ.xDenK ℚ).natDegree := by
  by_contra hle
  have hnum0 : (ϕ.xNumK ℚ).natDegree = 0 := by omega
  have hden0 : (ϕ.xDenK ℚ).natDegree = 0 := by omega
  have hxeq : algebraMap ℚ[X] (RatFunc ℚ) (ϕ.xNum.map (Int.castRingHom ℚ)) /
      algebraMap ℚ[X] (RatFunc ℚ) (ϕ.xDen.map (Int.castRingHom ℚ)) =
      RatFunc.C ((ϕ.xNumK ℚ).coeff 0 / (ϕ.xDenK ℚ).coeff 0) := by
    rw [← OddMorphismData.xNumK, ← OddMorphismData.xDenK]
    conv_lhs =>
      rw [Polynomial.eq_C_of_natDegree_eq_zero hnum0, Polynomial.eq_C_of_natDegree_eq_zero hden0]
    rw [RatFunc.algebraMap_C, RatFunc.algebraMap_C, ← map_div₀ RatFunc.C]
  exact ϕ.x_nonconst _ hxeq

theorem xRat_ne_C_zmod [Fact p.Prime] (hp : ϕ.HasGoodReductionAt p) :
    ∀ c : ZMod p, ϕ.xRat (ZMod p) ≠ RatFunc.C c :=
  finrank_ratFunc_div_ne_C_of_max_pos hp.xDenK_ne_zero_zmod hp.coprime_zmod
    (hp.max_natDegree_eq ▸ hp.max_natDegree_rat_pos)

theorem xRat_ne_C_of_algebra (hp : ϕ.HasGoodReductionAt p) (k : Type*) [Field k]
    [Algebra (ZMod p) k] : ∀ c : k, ϕ.xRat k ≠ RatFunc.C c := by
  have : Fact p.Prime := ⟨hp.curve_good.1⟩
  have hcop : IsCoprime (ϕ.xNumK k) (ϕ.xDenK k) := by
    rw [← ϕ.xNumK_map (algebraMap (ZMod p) k), ← ϕ.xDenK_map (algebraMap (ZMod p) k)]
    exact hp.coprime_zmod.map (Polynomial.mapRingHom (algebraMap (ZMod p) k))
  have hmax : 0 < max (ϕ.xNumK k).natDegree (ϕ.xDenK k).natDegree := by
    rw [← ϕ.xNumK_map (algebraMap (ZMod p) k), ← ϕ.xDenK_map (algebraMap (ZMod p) k),
      Polynomial.natDegree_map_eq_of_injective (algebraMap (ZMod p) k).injective,
      Polynomial.natDegree_map_eq_of_injective (algebraMap (ZMod p) k).injective,
      hp.max_natDegree_eq]
    exact hp.max_natDegree_rat_pos
  exact finrank_ratFunc_div_ne_C_of_max_pos (hp.xDenK_ne_zero_of_algebra k) hcop hmax

/-- Lemma 3.1(iii): reduction modulo a good prime `p` preserves the morphism degree
`[𝔽_p(t) : 𝔽_p(x(t))] = [ℚ(t) : ℚ(x(t))]`. -/
theorem finrank_xRat_zmod_eq_rat [Fact p.Prime] (hp : ϕ.HasGoodReductionAt p) :
    Module.finrank (ZMod p)⟮ϕ.xRat (ZMod p)⟯ (RatFunc (ZMod p)) =
      Module.finrank ℚ⟮ϕ.xRat ℚ⟯ (RatFunc ℚ) := by
  have hxden0 : ϕ.xDenK ℚ ≠ 0 := by
    rw [OddMorphismData.xDenK, Polynomial.map_ne_zero_iff Int.cast_injective]; exact ϕ.xDen_ne_zero
  have h1 := finrank_ratFunc_div_eq_max_natDegree hp.xDenK_ne_zero_zmod hp.coprime_zmod
    (hp.max_natDegree_eq ▸ hp.max_natDegree_rat_pos)
  have h2 := finrank_ratFunc_div_eq_max_natDegree hxden0 hp.coprime_rat hp.max_natDegree_rat_pos
  exact h1.trans (hp.max_natDegree_eq.trans
    (h2.symm.trans (finrank_ratFunc_rat_alg_congr _ _ (ϕ.xRat ℚ))))

end OddMorphismData.HasGoodReductionAt

end EllipticTwistAndPullback

/-! ## Section 3: Kummer Squareness in `k(t)(√g)` and Jacobian Pullback `u` / Pushforward `v` -/

section KummerSquareness

private theorem exists_add_mul_of_sq_mem {R F : Type*} [Field R] [Field F] [Algebra R F]
    {w : F} (hgen : R⟮w⟯ = ⊤) {c : R} (hw : w ^ 2 = algebraMap R F c) (s : F) :
    ∃ a b : R, s = algebraMap R F a + algebraMap R F b * w := by
  have hint : IsIntegral R w := ⟨Polynomial.X ^ 2 - Polynomial.C c,
    Polynomial.monic_X_pow_sub_C c (by norm_num), by simp [hw]⟩
  have hadj : Algebra.adjoin R {w} = ⊤ := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic, hgen,
      IntermediateField.top_toSubalgebra]
  have hs_mem : s ∈ (Polynomial.aeval (R := R) w).range := by
    rw [← Algebra.adjoin_singleton_eq_range_aeval, hadj]; trivial
  obtain ⟨p, hp⟩ := hs_mem
  have hpoly : ∀ q : R[X], ∃ a b : R,
      Polynomial.aeval w q = algebraMap R F a + algebraMap R F b * w := by
    intro q
    induction q using Polynomial.induction_on' with
    | add p q hpq hqq =>
      obtain ⟨a₁, b₁, h₁⟩ := hpq
      obtain ⟨a₂, b₂, h₂⟩ := hqq
      exact ⟨a₁ + a₂, b₁ + b₂, by simp only [map_add, h₁, h₂]; ring⟩
    | monomial n a =>
      induction n with
      | zero => exact ⟨a, 0, by simp⟩
      | succ n ih =>
        obtain ⟨a₀, b₀, h₀⟩ := ih
        have hpow : Polynomial.monomial (n + 1) a = Polynomial.X * Polynomial.monomial n a := by
          ext k; cases k <;> simp
        rw [hpow, map_mul, Polynomial.aeval_X, h₀]
        refine ⟨c * b₀, a₀, ?_⟩
        calc w * (algebraMap R F a₀ + algebraMap R F b₀ * w) =
              algebraMap R F b₀ * w ^ 2 + algebraMap R F a₀ * w := by ring
          _ = algebraMap R F (c * b₀) + algebraMap R F a₀ * w := by rw [hw, map_mul]; ring
  rcases hpoly p with ⟨a, b, hab⟩
  exact ⟨a, b, hp.symm.trans hab⟩

private theorem isSquare_algebraMap_iff_of_sq_eq {k F : Type*} [Field k] [Field F]
    [Algebra (RatFunc k) F]
    (h2 : (2 : k) ≠ 0) {gK : k[X]} (hg : Squarefree gK) (hdeg : 0 < gK.natDegree)
    {w : F} (hgen : (RatFunc k)⟮w⟯ = ⊤)
    (hw : w ^ 2 = algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) gK))
    (r : RatFunc k) :
    IsSquare (algebraMap (RatFunc k) F r) ↔
      IsSquare r ∨ IsSquare (r * algebraMap k[X] (RatFunc k) gK) := by
  have hg_ne0 := algebraMap_ne_zero (IsFractionRing.injective k[X] (RatFunc k))
    (Polynomial.ne_zero_of_natDegree_gt hdeg)
  constructor
  · rintro ⟨s, hs⟩
    obtain ⟨a, b, rfl⟩ := exists_add_mul_of_sq_mem hgen hw s
    have hsq : algebraMap (RatFunc k) F r =
        algebraMap (RatFunc k) F (a ^ 2 + b ^ 2 * algebraMap k[X] (RatFunc k) gK) +
          algebraMap (RatFunc k) F (2 * a * b) * w := by
      rw [hs]; simp only [map_add, map_mul, map_pow, map_ofNat]
      calc (algebraMap (RatFunc k) F a + algebraMap (RatFunc k) F b * w) *
            (algebraMap (RatFunc k) F a + algebraMap (RatFunc k) F b * w) =
            algebraMap (RatFunc k) F a ^ 2 + algebraMap (RatFunc k) F b ^ 2 * w ^ 2 +
              2 * algebraMap (RatFunc k) F a * algebraMap (RatFunc k) F b * w := by ring
        _ = _ := by rw [hw]
    have hcoeff : 2 * a * b = 0 := by
      by_contra hne
      have hz : w = algebraMap (RatFunc k) F
          ((r - (a ^ 2 + b ^ 2 * algebraMap k[X] (RatFunc k) gK)) / (2 * a * b)) := by
        apply mul_left_cancel₀ (algebraMap_ne_zero (algebraMap (RatFunc k) F).injective hne)
        rw [← map_mul, mul_div_cancel₀ _ hne, map_sub]; linear_combination -hsq
      have hz2 : algebraMap (RatFunc k) F (((r - (a ^ 2 + b ^ 2 * algebraMap k[X] (RatFunc k) gK)) /
          (2 * a * b)) ^ 2) = algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) gK) := by
        rw [map_pow, ← hz, hw]
      exact not_isSquare_algebraMap_of_squarefree hg hdeg
        ⟨_, by simpa [sq] using ((algebraMap (RatFunc k) F).injective hz2).symm⟩
    have h2_rat : (2 : RatFunc k) ≠ 0 := by
      intro h0; apply h2; apply (algebraMap k (RatFunc k)).injective
      rw [map_ofNat, map_zero]; exact h0
    rcases mul_eq_zero.mp hcoeff with h2a | hb0
    · rcases mul_eq_zero.mp h2a with h20 | ha0
      · exact absurd h20 h2_rat
      · right
        have hr' : r = b ^ 2 * algebraMap k[X] (RatFunc k) gK :=
          (algebraMap (RatFunc k) F).injective (by rw [ha0] at hsq; simpa using hsq)
        exact ⟨b * algebraMap k[X] (RatFunc k) gK, by rw [hr']; ring⟩
    · left
      have hr' : r = a ^ 2 :=
        (algebraMap (RatFunc k) F).injective (by rw [hb0] at hsq; simpa using hsq)
      exact ⟨a, by rw [hr', sq]⟩
  · rintro (⟨u, rfl⟩ | ⟨u, hu⟩)
    · exact ⟨algebraMap (RatFunc k) F u, by rw [map_mul]⟩
    · refine ⟨algebraMap (RatFunc k) F u * w⁻¹, symm ?_⟩
      calc (algebraMap (RatFunc k) F u * w⁻¹) * (algebraMap (RatFunc k) F u * w⁻¹) =
            algebraMap (RatFunc k) F (u * u) * (w ^ 2)⁻¹ := by rw [map_mul]; ring
        _ = algebraMap (RatFunc k) F r := by
            rw [← hu, hw, map_mul]
            field_simp [algebraMap_ne_zero (algebraMap (RatFunc k) F).injective hg_ne0]

/-- Specialization of Kummer squareness to `HyperellipticField K gK d` (`w² = d * g(t)`). -/
theorem isSquare_algebraMap_hyperellipticField_iff {K : Type*} [Field K]
    (h2 : (2 : K) ≠ 0) {gK : K[X]} (hg : Squarefree gK) (hdeg : 0 < gK.natDegree)
    {d : K} (hd : d ≠ 0) [Fact (Irreducible (twistCurvePoly K gK d))] (r : RatFunc K) :
    IsSquare (algebraMap (RatFunc K) (HyperellipticField K gK d) r) ↔
      IsSquare r ∨
        IsSquare (r * (algebraMap K (RatFunc K) d * algebraMap K[X] (RatFunc K) gK)) := by
  have h := isSquare_algebraMap_iff_of_sq_eq (k := K) (F := HyperellipticField K gK d) h2
    (squarefree_C_mul hg hd) (by rw [Polynomial.natDegree_C_mul hd]; exact hdeg)
    HyperellipticField.adjoin_genW_eq_top HyperellipticField.genW_sq_eq_C_mul r
  simpa only [map_mul, RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C] using h

end KummerSquareness

section JacobianMaps

variable {k : Type*} [Field k] [DecidableEq k] (W : WeierstrassCurve.Affine k) [W.IsElliptic]
variable {F : Type*} [Field F] [Algebra k F]

omit [DecidableEq k] [W.IsElliptic] in
/-- Auxiliary: any `k`-algebra morphism `φ : W.FunctionField →ₐ[k] F` makes `F` finite over
`W.FunctionField` whenever `F` is a function field over `k`. -/
theorem finiteDimensional_of_algHom_functionField (hF : IsFunctionField k F)
    (φ : W.FunctionField →ₐ[k] F) :
    letI : Algebra W.FunctionField F := φ.toRingHom.toAlgebra
    FiniteDimensional W.FunctionField F := by
  let _ : Algebra W.FunctionField F := φ.toRingHom.toAlgebra
  have : IsScalarTower k W.FunctionField F :=
    IsScalarTower.of_algebraMap_eq fun x ↦ (φ.commutes x).symm
  have htr : Transcendental k (φ W.genericX) :=
    (transcendental_algebraMap_iff φ.injective).mpr (WeierstrassCurve.Affine.transcendental_genericX W)
  have hfin_adjoin : FiniteDimensional k⟮φ W.genericX⟯ F :=
    IsFunctionField.finiteDimensional_adjoin hF htr
  have hle : k⟮φ W.genericX⟯ ≤ AlgHom.fieldRange φ :=
    IntermediateField.adjoin_le_iff.mpr fun z hz ↦ (Set.mem_singleton_iff.mp hz) ▸ ⟨W.genericX, rfl⟩
  let _ : Algebra k⟮φ W.genericX⟯ (AlgHom.fieldRange φ) :=
    RingHom.toAlgebra (IntermediateField.inclusion hle).toRingHom
  have : IsScalarTower k⟮φ W.genericX⟯ (AlgHom.fieldRange φ) F :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hfin_range : FiniteDimensional (AlgHom.fieldRange φ) F :=
    Module.Finite.of_restrictScalars_finite k⟮φ W.genericX⟯ (AlgHom.fieldRange φ) F
  let e : W.FunctionField ≃+* AlgHom.fieldRange φ := (AlgEquiv.ofInjectiveField φ).toRingEquiv
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' (AlgHom.fieldRange φ) F
  let g : (Fin n → W.FunctionField) →ₗ[W.FunctionField] F :=
    { toFun := fun v ↦ ∑ i, (v i) • f (Pi.single i 1)
      map_add' := fun u v ↦ by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c v ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply] }
  refine Module.Finite.of_surjective g fun y ↦ ?_
  obtain ⟨c, rfl⟩ := hf y
  refine ⟨fun i ↦ e.symm (c i), ?_⟩
  have hc_eq : c = ∑ i, c i • Pi.single i (1 : AlgHom.fieldRange φ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  have hfc : f c = ∑ i, (c i : AlgHom.fieldRange φ) • f (Pi.single i 1) := by
    conv_lhs => rw [hc_eq]
    simp [map_sum, map_smul]
  dsimp only [g, LinearMap.coe_mk, AddHom.coe_mk]
  rw [hfc]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change φ (e.symm (c i)) * f (Pi.single i 1) = (c i : F) * f (Pi.single i 1)
  exact congrArg (· * f (Pi.single i 1)) (congrArg Subtype.val (e.apply_symm_apply (c i)))

/-- Pullback on degree-zero divisor classes `u : W.Point →+ Cl⁰(F)` induced by
`φ : W.FunctionField →ₐ[k] F`. -/
noncomputable def pointPullback (hF : IsFunctionField k F) (φ : W.FunctionField →ₐ[k] F) :
    W.Point →+ (Divisor.degreeClass hF).ker :=
  letI : Algebra W.FunctionField F := φ.toRingHom.toAlgebra
  have : IsScalarTower k W.FunctionField F :=
    IsScalarTower.of_algebraMap_eq fun x ↦ (φ.commutes x).symm
  have : FiniteDimensional W.FunctionField F :=
    finiteDimensional_of_algHom_functionField W hF φ
  let conormZero : (Divisor.degreeClass W.isFunctionField).ker →+
      (Divisor.degreeClass hF).ker :=
    { toFun := fun ⟨c, hc⟩ ↦ ⟨Divisor.conormClassGroup k F W.isFunctionField hF c, by
        obtain ⟨D, rfl⟩ := (Place.orderSystem W.isFunctionField).divisorClass_surjective c
        rw [Divisor.conormClassGroup_divisorClass]
        rw [AddMonoidHom.mem_ker, Divisor.degreeClass_divisorClass] at hc ⊢
        rw [Divisor.degree_conorm_of_finrank_eq_one k F W.isFunctionField (Module.finrank_self k),
          hc, mul_zero]⟩
      map_zero' := Subtype.ext (map_zero (Divisor.conormClassGroup k F W.isFunctionField hF))
      map_add' := fun _ _ ↦
        Subtype.ext (map_add (Divisor.conormClassGroup k F W.isFunctionField hF) _ _) }
  conormZero.comp W.pointEquivDegreeZeroDivisorClass.toAddMonoidHom

theorem coe_pointPullback (hF : IsFunctionField k F) (φ : W.FunctionField →ₐ[k] F)
    (P : W.Point) :
    letI : Algebra W.FunctionField F := φ.toRingHom.toAlgebra
    have : IsScalarTower k W.FunctionField F :=
      IsScalarTower.of_algebraMap_eq fun x ↦ (φ.commutes x).symm
    have : FiniteDimensional W.FunctionField F :=
      finiteDimensional_of_algHom_functionField W hF φ
    ((pointPullback W hF φ P : (Place.orderSystem hF).ClassGroup)) =
      Divisor.conormClassGroup k F W.isFunctionField hF
        (W.pointEquivDegreeZeroDivisorClass P : (Place.orderSystem W.isFunctionField).ClassGroup) :=
  rfl

open scoped Polynomial.Bivariate in
omit [DecidableEq k] [W.IsElliptic] in
private theorem finiteDimensional_fractionRing_poly_functionField :
    FiniteDimensional (FractionRing k[X]) W.FunctionField := by
  let b := WeierstrassCurve.Affine.CoordinateRing.basis W
  have hspan : Submodule.span (FractionRing k[X])
      ({1, algebraMap W.CoordinateRing W.FunctionField (WeierstrassCurve.Affine.CoordinateRing.mk W Y)} :
        Set W.FunctionField) = ⊤ := by
    rw [eq_top_iff]
    intro z _
    obtain ⟨n, d, hd, hnd⟩ := IsFractionRing.div_surjective (A := W.CoordinateRing) z
    have hd0 : d ≠ 0 := nonZeroDivisors.ne_zero hd
    let cd := WeierstrassCurve.Affine.CoordinateRing.conj W d
    let normd : k[X] := Algebra.norm k[X] d
    have hnorm_ne0 : normd ≠ 0 := by
      intro h0
      have hmul : d * cd = algebraMap k[X] W.CoordinateRing normd :=
        WeierstrassCurve.Affine.CoordinateRing.mul_conj W d
      rw [h0, map_zero] at hmul
      rcases mul_eq_zero.mp hmul with rfl | hcd0
      · exact hd0 rfl
      · exact hd0 (by simpa [cd] using congrArg (WeierstrassCurve.Affine.CoordinateRing.conj W).symm hcd0)
    let p : k[X] := b.repr (n * cd) 0
    let q : k[X] := b.repr (n * cd) 1
    have hncd : n * cd = p • (1 : W.CoordinateRing) +
        q • WeierstrassCurve.Affine.CoordinateRing.mk W Y := by
      have hsum := b.sum_repr (n * cd)
      rw [Fin.sum_univ_two, WeierstrassCurve.Affine.CoordinateRing.basis_zero,
        WeierstrassCurve.Affine.CoordinateRing.basis_one] at hsum
      exact hsum.symm
    have hnorm_alg : algebraMap W.CoordinateRing W.FunctionField (d * cd) =
        algebraMap k[X] W.FunctionField normd := by
      rw [WeierstrassCurve.Affine.CoordinateRing.mul_conj W d,
        ← IsScalarTower.algebraMap_apply k[X] W.CoordinateRing W.FunctionField]
    have hmul_cd : z = algebraMap W.CoordinateRing W.FunctionField (n * cd) /
        algebraMap k[X] W.FunctionField normd := by
      have hcd_F : algebraMap W.CoordinateRing W.FunctionField cd ≠ 0 := fun h0 ↦ hd0 <|
        (WeierstrassCurve.Affine.CoordinateRing.conj W).injective
          ((IsFractionRing.injective W.CoordinateRing W.FunctionField
            ((show algebraMap W.CoordinateRing W.FunctionField
                (WeierstrassCurve.Affine.CoordinateRing.conj W d) =
                algebraMap W.CoordinateRing W.FunctionField 0 from
              h0.trans (map_zero _).symm))).trans (map_zero _).symm)
      have hdF0 := algebraMap_ne_zero (IsFractionRing.injective W.CoordinateRing W.FunctionField) hd0
      rw [← hnd, ← hnorm_alg, map_mul, map_mul]; field_simp [hcd_F, hdF0]
    have hp_smul : algebraMap W.CoordinateRing W.FunctionField (p • (1 : W.CoordinateRing)) =
        algebraMap k[X] W.FunctionField p := by
      rw [Algebra.smul_def, mul_one, ← IsScalarTower.algebraMap_apply k[X] W.CoordinateRing W.FunctionField]
    have hq_smul : algebraMap W.CoordinateRing W.FunctionField
          (q • WeierstrassCurve.Affine.CoordinateRing.mk W Y) =
        algebraMap k[X] W.FunctionField q *
          algebraMap W.CoordinateRing W.FunctionField (WeierstrassCurve.Affine.CoordinateRing.mk W Y) := by
      rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply k[X] W.CoordinateRing W.FunctionField]
    rw [hncd, map_add, hp_smul, hq_smul] at hmul_cd
    have hfrac_hom (a : k[X]) :
        algebraMap (FractionRing k[X]) W.FunctionField
          (algebraMap k[X] (FractionRing k[X]) a / algebraMap k[X] (FractionRing k[X]) normd) =
        algebraMap k[X] W.FunctionField a / algebraMap k[X] W.FunctionField normd := by
      rw [map_div₀, ← IsScalarTower.algebraMap_apply k[X] (FractionRing k[X]) W.FunctionField,
        ← IsScalarTower.algebraMap_apply k[X] (FractionRing k[X]) W.FunctionField]
    have hz_eq : z =
        (algebraMap k[X] (FractionRing k[X]) p / algebraMap k[X] (FractionRing k[X]) normd) •
          (1 : W.FunctionField) +
        (algebraMap k[X] (FractionRing k[X]) q / algebraMap k[X] (FractionRing k[X]) normd) •
          algebraMap W.CoordinateRing W.FunctionField (WeierstrassCurve.Affine.CoordinateRing.mk W Y) := by
      simp only [Algebra.smul_def, mul_one, hfrac_hom]; rw [hmul_cd]; ring
    rw [hz_eq]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  exact Module.Finite.equiv (LinearEquiv.ofTop _ hspan)

omit [DecidableEq k] in
/-- Helper: integral closure `S` of `W.CoordinateRing` in `F` along `φ` is Dedekind,
module-finite over `W.CoordinateRing`, torsion-free, and has fraction field `F`. -/
theorem coordinateClosure_props (hF : IsFunctionField k F)
    (φ : W.FunctionField →ₐ[k] F) :
    letI : Algebra W.FunctionField F := φ.toRingHom.toAlgebra
    letI : Algebra W.CoordinateRing F :=
      (φ.toRingHom.comp (algebraMap W.CoordinateRing W.FunctionField)).toAlgebra
    have : IsScalarTower W.CoordinateRing W.FunctionField F :=
      IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    let S := integralClosure W.CoordinateRing F
    IsDedekindDomain S ∧ Module.Finite W.CoordinateRing S ∧
      Module.IsTorsionFree W.CoordinateRing S ∧ IsFractionRing S F := by
  let _ : Algebra W.FunctionField F := φ.toRingHom.toAlgebra
  let _ : Algebra W.CoordinateRing F :=
    (φ.toRingHom.comp (algebraMap W.CoordinateRing W.FunctionField)).toAlgebra
  have : IsScalarTower W.CoordinateRing W.FunctionField F := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower k W.FunctionField F := .of_algebraMap_eq fun x ↦ (φ.commutes x).symm
  have : FiniteDimensional W.FunctionField F := finiteDimensional_of_algHom_functionField W hF φ
  let S := integralClosure W.CoordinateRing F
  have hded : IsDedekindDomain S :=
    TauCeti.IsIntegralClosure.isDedekindDomain W.CoordinateRing W.FunctionField F S
  have hfrac : IsFractionRing S F :=
    IsIntegralClosure.isFractionRing_of_finite_extension W.CoordinateRing W.FunctionField F S
  have htf : Module.IsTorsionFree W.CoordinateRing S :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr fun a b hab ↦ by
      apply IsFractionRing.injective W.CoordinateRing W.FunctionField
      apply φ.injective
      have h := congrArg (algebraMap S F) hab
      rw [← IsScalarTower.algebraMap_apply W.CoordinateRing S F,
        ← IsScalarTower.algebraMap_apply W.CoordinateRing S F,
        IsScalarTower.algebraMap_apply W.CoordinateRing W.FunctionField F,
        IsScalarTower.algebraMap_apply W.CoordinateRing W.FunctionField F] at h
      exact h
  have hfin : Module.Finite W.CoordinateRing S := by
    let _ : Algebra k[X] F := Algebra.restrictScalars k[X] W.CoordinateRing F
    have : IsScalarTower k[X] W.CoordinateRing F := .of_algebraMap_eq fun _ ↦ rfl
    let _ : Algebra k[X] S := Algebra.restrictScalars k[X] W.CoordinateRing S
    have : IsScalarTower k[X] W.CoordinateRing S := .of_algebraMap_eq fun _ ↦ rfl
    have : IsScalarTower k[X] S F := .of_algebraMap_eq fun x ↦ by
      rw [IsScalarTower.algebraMap_apply k[X] W.CoordinateRing F,
        IsScalarTower.algebraMap_apply k[X] W.CoordinateRing S,
        IsScalarTower.algebraMap_apply W.CoordinateRing S F]
    let _ : Algebra (FractionRing k[X]) F := Algebra.restrictScalars (FractionRing k[X]) W.FunctionField F
    have : IsScalarTower (FractionRing k[X]) W.FunctionField F := .of_algebraMap_eq fun _ ↦ rfl
    have : IsScalarTower k[X] (FractionRing k[X]) F := .of_algebraMap_eq fun x ↦ by
      rw [IsScalarTower.algebraMap_apply k[X] W.CoordinateRing F,
        IsScalarTower.algebraMap_apply W.CoordinateRing W.FunctionField F,
        ← IsScalarTower.algebraMap_apply k[X] W.CoordinateRing W.FunctionField,
        IsScalarTower.algebraMap_apply k[X] (FractionRing k[X]) W.FunctionField,
        IsScalarTower.algebraMap_apply (FractionRing k[X]) W.FunctionField F]
    have : FiniteDimensional (FractionRing k[X]) W.FunctionField :=
      finiteDimensional_fractionRing_poly_functionField W
    have : FiniteDimensional (FractionRing k[X]) F :=
      FiniteDimensional.trans (FractionRing k[X]) W.FunctionField F
    have : Module.Finite k[X] W.CoordinateRing :=
      Module.Finite.of_basis (WeierstrassCurve.Affine.CoordinateRing.basis W)
    have : Algebra.IsIntegral k[X] W.CoordinateRing := Algebra.IsIntegral.of_finite k[X] _
    have : IsIntegralClosure S W.CoordinateRing F := integralClosure.isIntegralClosure W.CoordinateRing F
    have : IsIntegralClosure S k[X] F := TauCeti.IsIntegralClosure.tower_bot (A := W.CoordinateRing)
    have : Module.Finite k[X] S := TauCeti.IsIntegralClosure.finite_polynomial k (FractionRing k[X]) F S
    exact Module.Finite.of_restrictScalars_finite k[X] W.CoordinateRing S
  exact ⟨hded, hfin, htf, hfrac⟩

/-- Pushforward on degree-zero divisor classes `v : Cl⁰(F) →+ W.Point` via the relative norm
of `S = integralClosure W.CoordinateRing F` down to `W.CoordinateRing`. -/
noncomputable def pointPushforward (hF : IsFunctionField k F)
    (φ : W.FunctionField →ₐ[k] F) :
    (Divisor.degreeClass hF).ker →+ W.Point :=
  letI : Algebra W.FunctionField F := φ.toRingHom.toAlgebra
  letI : Algebra W.CoordinateRing F :=
    (φ.toRingHom.comp (algebraMap W.CoordinateRing W.FunctionField)).toAlgebra
  have : IsScalarTower W.CoordinateRing W.FunctionField F :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let S := integralClosure W.CoordinateRing F
  let kS : k →+* S := (algebraMap W.CoordinateRing S).comp (algebraMap k W.CoordinateRing)
  letI : Algebra k S := kS.toAlgebra
  have : IsScalarTower k W.FunctionField F :=
    IsScalarTower.of_algebraMap_eq fun x ↦ (φ.commutes x).symm
  have : IsScalarTower k S F := .of_algebraMap_eq fun x ↦ by
    change algebraMap k F x = algebraMap S F (kS x)
    dsimp only [kS]
    rw [RingHom.comp_apply, ← IsScalarTower.algebraMap_apply W.CoordinateRing S F,
      IsScalarTower.algebraMap_apply W.CoordinateRing W.FunctionField F,
      ← IsScalarTower.algebraMap_apply k W.CoordinateRing W.FunctionField,
      ← IsScalarTower.algebraMap_apply k W.FunctionField F]
  have hprops := coordinateClosure_props W hF φ
  have : IsDedekindDomain S := hprops.1
  have : Module.Finite W.CoordinateRing S := hprops.2.1
  have : Module.IsTorsionFree W.CoordinateRing S := hprops.2.2.1
  have : IsFractionRing S F := hprops.2.2.2
  (WeierstrassCurve.Affine.Point.toClassEquiv (W := W)).symm.toAddMonoidHom.comp
    ((ClassGroup.relNorm W.CoordinateRing).toAdditive.comp
      ((Divisor.classGroupHom S hF).comp (Divisor.degreeClass hF).ker.subtype))

section ConormHelpers

variable [Algebra W.FunctionField F] [Algebra W.CoordinateRing F]
variable [IsScalarTower W.CoordinateRing W.FunctionField F] [IsScalarTower k W.FunctionField F]
variable [FiniteDimensional W.FunctionField F]
variable [Algebra k (integralClosure W.CoordinateRing F)]
variable [IsScalarTower k (integralClosure W.CoordinateRing F) F]
variable [IsDedekindDomain (integralClosure W.CoordinateRing F)]
variable [IsFractionRing (integralClosure W.CoordinateRing F) F]

omit [DecidableEq k] [W.IsElliptic] in
private theorem classGroupHom_conorm_infinity (hF : IsFunctionField k F) :
    Divisor.classGroupHom (integralClosure W.CoordinateRing F) hF
      (Divisor.conormClassGroup k F W.isFunctionField hF
        ((Place.orderSystem W.isFunctionField).divisorClass
          (WeilDivisor.ofPoint (Place.infinity W)))) = 0 := by
  let S := integralClosure W.CoordinateRing F
  let O_pl : Place k W.FunctionField := Place.infinity W
  rw [Divisor.conormClassGroup_divisorClass, Divisor.conorm_ofPoint,
    WeilDivisor.ofFinsetWithMultiplicity_eq_sum, map_sum, map_sum]
  refine Finset.sum_eq_zero fun Q' hQ' ↦ ?_
  rw [map_zsmul, map_zsmul]
  have hres : Q'.restrict k W.FunctionField = O_pl := (Set.Finite.mem_toFinset _).mp hQ'
  obtain ⟨r, hr⟩ : ∃ r : W.CoordinateRing,
      algebraMap W.CoordinateRing W.FunctionField r ∉ O_pl.integers := by
    change O_pl ∈ {Q : Place k W.FunctionField | ∃ r : W.CoordinateRing,
        algebraMap W.CoordinateRing W.FunctionField r ∉ Q.integers}
    rw [W.setOf_exists_notMem_integers_eq_singleton_infinity]; exact Set.mem_singleton O_pl
  have hs_not : algebraMap S F (algebraMap W.CoordinateRing S r) ∉ Q'.integers := by
    rw [← IsScalarTower.algebraMap_apply W.CoordinateRing S F,
      IsScalarTower.algebraMap_apply W.CoordinateRing W.FunctionField F]
    intro hmem; apply hr; rw [← hres]
    exact (Place.mem_integers_restrict_iff k W.FunctionField Q' _).mpr hmem
  rw [Divisor.classGroupHom_divisorClass_ofPoint_of_exists_notMem_integers hF ⟨_, hs_not⟩, smul_zero]

variable [Module.Finite W.CoordinateRing (integralClosure W.CoordinateRing F)]
variable [Module.IsTorsionFree W.CoordinateRing (integralClosure W.CoordinateRing F)]

omit [DecidableEq k] in
private theorem classGroupHom_conorm_ofPrime (hF : IsFunctionField k F)
    (𝔭 : IsDedekindDomain.HeightOneSpectrum W.CoordinateRing) :
    Divisor.classGroupHom (integralClosure W.CoordinateRing F) hF
      (Divisor.conormClassGroup k F W.isFunctionField hF
        ((Place.orderSystem W.isFunctionField).divisorClass
          (WeilDivisor.ofPoint (Place.ofPrime k W.FunctionField 𝔭)))) =
      Additive.ofMul (ClassGroup.extendedHom W.CoordinateRing (integralClosure W.CoordinateRing F)
        (ClassGroup.mk0 ⟨𝔭.asIdeal, mem_nonZeroDivisors_of_ne_zero 𝔭.ne_bot⟩)) := by
  let S := integralClosure W.CoordinateRing F
  let P_pl : Place k W.FunctionField := Place.ofPrime k W.FunctionField 𝔭
  let 𝔭0 : (Ideal W.CoordinateRing)⁰ := ⟨𝔭.asIdeal, mem_nonZeroDivisors_of_ne_zero 𝔭.ne_bot⟩
  let fibP := (Place.finite_setOf_restrict_eq (k' := k) (F' := F) k W.FunctionField P_pl).toFinset
  rw [Divisor.conormClassGroup_divisorClass, Divisor.conorm_ofPoint,
    WeilDivisor.ofFinsetWithMultiplicity_eq_sum, map_sum, map_sum,
    ClassGroup.extendedHom_mk0 W.CoordinateRing S 𝔭0]
  have hmem_int (Q' : Place k F) (hQ' : Q' ∈ fibP) (s : S) : algebraMap S F s ∈ Q'.integers :=
    Place.algebraMap_mem_integers_of_restrict_eq_ofPrime k W.FunctionField 𝔭
      ((Place.finite_setOf_restrict_eq (k' := k) (F' := F) k W.FunctionField P_pl).mem_toFinset.mp hQ') s
  have hlies_of_res {Q' : Place k F} (hQ' : Q' ∈ fibP) :
      (Q'.center (hmem_int Q' hQ')).asIdeal.LiesOver 𝔭.asIdeal := by
    rw [Ideal.liesOver_iff, Ideal.under_def]
    refine 𝔭.isMaximal.eq_of_le (fun htop ↦ (Q'.center (hmem_int Q' hQ')).isPrime.ne_top <| by
      rw [Ideal.eq_top_iff_one] at htop ⊢; simp at htop) fun r hr ↦ ?_
    rw [Ideal.mem_comap, Place.mem_center_asIdeal]
    have hres : Q'.restrict k W.FunctionField = P_pl :=
      (Place.finite_setOf_restrict_eq (k' := k) (F' := F) k W.FunctionField P_pl).mem_toFinset.mp hQ'
    have hval_lt : P_pl.valuation (algebraMap W.CoordinateRing W.FunctionField r) < 1 := by
      dsimp only [P_pl]; rw [Place.valuation_ofPrime]; exact (𝔭.valuation_lt_one_iff_mem r).mpr hr
    rw [← IsScalarTower.algebraMap_apply W.CoordinateRing S F,
      IsScalarTower.algebraMap_apply W.CoordinateRing W.FunctionField F,
      Place.valuation_algebraMap_restrict k W.FunctionField Q', hres]
    exact pow_lt_one₀ zero_le hval_lt (Place.ramificationIdx_pos W.FunctionField Q').ne'
  let g_ideal : { 𝔓 : Ideal S // 𝔓 ∈ 𝔭.asIdeal.primesOver S } → (Ideal S)⁰ := fun 𝔓 ↦
    ⟨𝔓.1 ^ 𝔓.1.ramificationIdx W.CoordinateRing,
      mem_nonZeroDivisors_of_ne_zero (pow_ne_zero _ (Ideal.ne_bot_of_mem_primesOver 𝔭.ne_bot 𝔓.2))⟩
  let g_sp : { 𝔓 : Ideal S // 𝔓 ∈ 𝔭.asIdeal.primesOver S } →
      IsDedekindDomain.HeightOneSpectrum S :=
    fun 𝔓 ↦ ⟨𝔓.1, 𝔓.2.1, Ideal.ne_bot_of_mem_primesOver 𝔭.ne_bot 𝔓.2⟩
  have hprod_eq :
      Additive.toMul (∑ Q' ∈ fibP.attach, Place.ramificationIdx W.FunctionField Q'.1 •
        Divisor.classGroupHom S hF ((Place.orderSystem hF).divisorClass (WeilDivisor.ofPoint Q'.1))) =
      ∏ 𝔓 ∈ (𝔭.asIdeal.primesOver S).toFinset.attach,
        (g_sp ⟨𝔓.1, Set.mem_toFinset.mp 𝔓.2⟩).classGroupMk ^
          𝔓.1.ramificationIdx W.CoordinateRing := by
    classical
    let e : { Q' : Place k F // Q' ∈ fibP } ≃
        { 𝔓 : Ideal S // 𝔓 ∈ (𝔭.asIdeal.primesOver S).toFinset } :=
      { toFun := fun Q' ↦ ⟨(Q'.1.center (hmem_int Q'.1 Q'.2)).asIdeal,
          Set.mem_toFinset.mpr ⟨(Q'.1.center (hmem_int Q'.1 Q'.2)).isPrime, hlies_of_res Q'.2⟩⟩
        invFun := fun 𝔓 ↦
          have h𝔓 := Set.mem_toFinset.mp 𝔓.2
          have : (g_sp ⟨𝔓.1, h𝔓⟩).asIdeal.LiesOver 𝔭.asIdeal := h𝔓.2
          ⟨Place.ofPrime k F (g_sp ⟨𝔓.1, h𝔓⟩),
            (Place.finite_setOf_restrict_eq (k' := k) (F' := F) k W.FunctionField P_pl).mem_toFinset.mpr <|
              Place.restrict_ofPrime k W.FunctionField 𝔭 (g_sp ⟨𝔓.1, h𝔓⟩)⟩
        left_inv := fun ⟨Q', hQ'⟩ ↦ Subtype.ext <| Place.ofPrime_center k F Q' (hmem_int Q' hQ')
        right_inv := fun ⟨𝔓, h𝔓⟩ ↦ Subtype.ext <|
          congrArg IsDedekindDomain.HeightOneSpectrum.asIdeal (Place.center_ofPrime k F _) }
    simp only [toMul_sum, toMul_nsmul]
    refine Finset.prod_bij (fun Q' _ ↦ e Q') (fun _ _ ↦ Finset.mem_attach _ _)
      (fun _ _ _ _ h ↦ e.injective h) (fun 𝔓 _ ↦ ⟨e.symm 𝔓, Finset.mem_attach _ _,
        e.apply_symm_apply 𝔓⟩) fun Q' _ ↦ ?_
    let 𝔓_sp := Q'.1.center (hmem_int Q'.1 Q'.2)
    have hofP : Place.ofPrime k F 𝔓_sp = Q'.1 := Place.ofPrime_center k F Q'.1 (hmem_int Q'.1 Q'.2)
    have hram : Place.ramificationIdx W.FunctionField Q'.1 =
        𝔓_sp.asIdeal.ramificationIdx W.CoordinateRing := by
      nth_rw 1 [← hofP]; exact Place.ramificationIdx_ofPrime (R := W.CoordinateRing) k W.FunctionField 𝔓_sp
    have hcg : Divisor.classGroupHom S hF
        ((Place.orderSystem hF).divisorClass (WeilDivisor.ofPoint Q'.1)) =
        Additive.ofMul 𝔓_sp.classGroupMk := by
      nth_rw 1 [← hofP]; exact Divisor.classGroupHom_divisorClass_ofPoint_ofPrime hF 𝔓_sp
    rw [hcg, hram]; rfl
  have hmk_prod :
      (∏ 𝔓 ∈ (𝔭.asIdeal.primesOver S).toFinset.attach,
        (g_sp ⟨𝔓.1, Set.mem_toFinset.mp 𝔓.2⟩).classGroupMk ^
          𝔓.1.ramificationIdx W.CoordinateRing) =
      ClassGroup.mk0 (ClassGroup.extendedIdeal W.CoordinateRing S 𝔭0) := by
    have hpow_each (𝔓 : { I : Ideal S // I ∈ (𝔭.asIdeal.primesOver S).toFinset }) :
        (g_sp ⟨𝔓.1, Set.mem_toFinset.mp 𝔓.2⟩).classGroupMk ^ 𝔓.1.ramificationIdx W.CoordinateRing =
          ClassGroup.mk0 (g_ideal ⟨𝔓.1, Set.mem_toFinset.mp 𝔓.2⟩) := by
      rw [IsDedekindDomain.HeightOneSpectrum.classGroupMk_eq_mk0, ← map_pow]; rfl
    simp_rw [hpow_each, ← map_prod]
    congr 1; apply Subtype.ext
    change (nonZeroDivisors (Ideal S)).subtype
        (∏ 𝔓 ∈ (𝔭.asIdeal.primesOver S).toFinset.attach,
          g_ideal ⟨𝔓.1, Set.mem_toFinset.mp 𝔓.2⟩) = _
    rw [map_prod]
    exact (Finset.prod_attach (𝔭.asIdeal.primesOver S).toFinset
      fun 𝔓 ↦ 𝔓 ^ 𝔓.ramificationIdx W.CoordinateRing).trans
      (Ideal.map_algebraMap_eq_finsetProd_pow (R := S) 𝔭.ne_bot).symm
  have hsum_eq :
      (∑ Q' ∈ fibP, Divisor.classGroupHom S hF ((Place.orderSystem hF).divisorClass
        ((Place.ramificationIdx W.FunctionField Q' : ℤ) • WeilDivisor.ofPoint Q'))) =
      ∑ Q' ∈ fibP.attach, Place.ramificationIdx W.FunctionField Q'.1 •
        Divisor.classGroupHom S hF ((Place.orderSystem hF).divisorClass (WeilDivisor.ofPoint Q'.1)) := by
    rw [Finset.sum_attach fibP fun Q' ↦ Place.ramificationIdx W.FunctionField Q' •
      Divisor.classGroupHom S hF ((Place.orderSystem hF).divisorClass (WeilDivisor.ofPoint Q'))]
    refine Finset.sum_congr rfl fun Q' _ ↦ ?_
    rw [map_zsmul, map_zsmul, natCast_zsmul]
  rw [hsum_eq]
  exact congrArg Additive.ofMul (hprod_eq.trans hmk_prod)

end ConormHelpers

/-- Norm-conorm identity: `v (u P) = deg(φ) • P` on `W.Point`. -/
theorem pointPushforward_pointPullback (hF : IsFunctionField k F)
    (φ : W.FunctionField →ₐ[k] F) (P : W.Point) :
    pointPushforward W hF φ (pointPullback W hF φ P) = Module.finrank (AlgHom.fieldRange φ) F • P := by
  let _ : Algebra W.FunctionField F := φ.toRingHom.toAlgebra
  let _ : Algebra W.CoordinateRing F :=
    (φ.toRingHom.comp (algebraMap W.CoordinateRing W.FunctionField)).toAlgebra
  have : IsScalarTower W.CoordinateRing W.FunctionField F := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower k W.FunctionField F := .of_algebraMap_eq fun x ↦ (φ.commutes x).symm
  have : FiniteDimensional W.FunctionField F := finiteDimensional_of_algHom_functionField W hF φ
  let S := integralClosure W.CoordinateRing F
  let kS : k →+* S := (algebraMap W.CoordinateRing S).comp (algebraMap k W.CoordinateRing)
  let _ : Algebra k S := kS.toAlgebra
  have : IsScalarTower k S F := .of_algebraMap_eq fun x ↦ by
    change algebraMap k F x = algebraMap S F (kS x)
    dsimp only [kS]
    rw [RingHom.comp_apply, ← IsScalarTower.algebraMap_apply W.CoordinateRing S F,
      IsScalarTower.algebraMap_apply W.CoordinateRing W.FunctionField F,
      ← IsScalarTower.algebraMap_apply k W.CoordinateRing W.FunctionField,
      ← IsScalarTower.algebraMap_apply k W.FunctionField F]
  obtain ⟨_, _, _, _⟩ := coordinateClosure_props W hF φ
  cases P with
  | zero => rw [← WeierstrassCurve.Affine.Point.zero_def, map_zero, map_zero, smul_zero]
  | some x₀ y₀ h₀ =>
    let 𝔭 := WeierstrassCurve.Affine.CoordinateRing.pointPlace h₀.left
    let 𝔭0 : (Ideal W.CoordinateRing)⁰ := ⟨𝔭.asIdeal, mem_nonZeroDivisors_of_ne_zero 𝔭.ne_bot⟩
    have hfin_eq : Module.finrank W.CoordinateRing S = Module.finrank (AlgHom.fieldRange φ) F :=
      (IsFractionRing.finrank_eq W.CoordinateRing W.FunctionField S F).symm.trans <|
        Algebra.finrank_eq_of_equiv_equiv (AlgEquiv.ofInjectiveField φ).toRingEquiv
          (RingEquiv.refl F) (RingHom.ext fun _ ↦ rfl)
    change (WeierstrassCurve.Affine.Point.toClassEquiv (W := W)).symm
      (Additive.ofMul (ClassGroup.relNorm W.CoordinateRing
        (Additive.toMul (Divisor.classGroupHom S hF
          (pointPullback W hF φ (.some x₀ y₀ h₀) : (Place.orderSystem hF).ClassGroup))))) = _
    rw [coe_pointPullback, W.val_pointEquivDegreeZeroDivisorClass_some h₀, map_sub, map_sub, map_sub,
      classGroupHom_conorm_infinity W hF, sub_zero, classGroupHom_conorm_ofPrime W hF 𝔭,
      toMul_ofMul, ClassGroup.relNorm_extendedHom]
    change (WeierstrassCurve.Affine.Point.toClassEquiv (W := W)).symm
        (Additive.ofMul (ClassGroup.mk0 𝔭0 ^ Module.finrank W.CoordinateRing S)) = _
    have hpow : Additive.ofMul (ClassGroup.mk0 𝔭0 ^ Module.finrank W.CoordinateRing S) =
        Module.finrank W.CoordinateRing S • Additive.ofMul (ClassGroup.mk0 𝔭0) := rfl
    have hmk_pt : Additive.ofMul (ClassGroup.mk0 𝔭0) =
        WeierstrassCurve.Affine.Point.toClass (.some x₀ y₀ h₀) := by
      rw [WeierstrassCurve.Affine.Point.toClass_some_eq_ofMul_mk0 h₀]
      congr 2; exact Subtype.ext (WeierstrassCurve.Affine.CoordinateRing.pointPlace_asIdeal h₀.left)
    rw [hpow, hfin_eq, map_nsmul, hmk_pt, ← WeierstrassCurve.Affine.Point.toClassEquiv_apply,
      AddEquiv.symm_apply_apply]

/-! ### Characterization of 2-Torsion Points in `ker(u)` via Squareness of `x(ϕ) - e_i` -/

omit [DecidableEq k] [W.IsElliptic] in
private theorem genericX_sub_ne_zero (e : k) :
    W.genericX - algebraMap k W.FunctionField e ≠ 0 := by
  intro h0
  apply WeierstrassCurve.Affine.transcendental_genericX W
  exact ⟨Polynomial.X - Polynomial.C e, Polynomial.X_sub_C_ne_zero e,
    by simpa [sub_eq_zero] using sub_eq_zero.mp h0⟩

omit [DecidableEq k] in
private theorem principal_genericX_sub_of_twoTorsion {e y : k} (hT : W.Nonsingular e y)
    (hneg : W.negY e y = y) :
    Divisor.principal W.isFunctionField
        (Units.mk0 (W.genericX - algebraMap k W.FunctionField e) (genericX_sub_ne_zero W e)) =
      2 • (WeilDivisor.ofPoint (Place.ofPrime k W.FunctionField
        (WeierstrassCurve.Affine.CoordinateRing.pointPlace hT.left)) -
        WeilDivisor.ofPoint (Place.infinity W)) := by
  classical
  have hne := genericX_sub_ne_zero W e
  let 𝔭 := WeierstrassCurve.Affine.CoordinateRing.pointPlace hT.left
  let P₀ : Place k W.FunctionField := Place.ofPrime k W.FunctionField 𝔭
  let O : Place k W.FunctionField := Place.infinity W
  let xc := WeierstrassCurve.Affine.CoordinateRing.XClass W e
  have hxc_alg : algebraMap W.CoordinateRing W.FunctionField xc =
      W.genericX - algebraMap k W.FunctionField e := WeierstrassCurve.Affine.algebraMap_XClass W e
  have hspan_sq : Ideal.span ({xc} : Set W.CoordinateRing) = 𝔭.asIdeal ^ 2 := by
    have hmul := WeierstrassCurve.Affine.CoordinateRing.XYIdeal_neg_mul hT
    rw [hneg, ← sq, ← WeierstrassCurve.Affine.CoordinateRing.pointPlace_asIdeal hT.left] at hmul
    exact hmul.symm
  have hcoeff_prime (𝔮 : IsDedekindDomain.HeightOneSpectrum W.CoordinateRing) :
      (Divisor.principal W.isFunctionField (Units.mk0 _ hne)).coeff
          (Place.ofPrime k W.FunctionField 𝔮) = if 𝔮 = 𝔭 then 2 else 0 := by
    rw [Divisor.coeff_principal, Units.val_mk0, ← hxc_alg]
    have hxc0 : xc ≠ 0 := fun h0 ↦ hne (by rw [← hxc_alg, h0, map_zero])
    have hof_int := Place.algebraMap_mem_integers_ofPrime k W.FunctionField 𝔮
    rw [Place.ord_algebraMap_eq_multiplicity_center (Place.ofPrime k W.FunctionField 𝔮) hof_int hxc0,
      Place.center_ofPrime, hspan_sq]
    by_cases hqp : 𝔮 = 𝔭
    · subst hqp
      have := multiplicity_pow_self 𝔭.ne_bot 𝔭.irreducible.not_isUnit 2
      simp; norm_cast
    · have hnot : ¬ (𝔮.asIdeal ∣ 𝔭.asIdeal ^ 2) := fun hdvd ↦ hqp <|
        IsDedekindDomain.HeightOneSpectrum.ext
          (𝔭.isMaximal.eq_of_le 𝔮.isPrime.ne_top (𝔮.isPrime.le_of_pow_le (Ideal.le_of_dvd hdvd))).symm
      have := multiplicity_eq_zero_of_not_dvd hnot
      simp only [hqp, ↓reduceIte]; norm_cast
  let D := Divisor.principal W.isFunctionField (Units.mk0 (W.genericX - algebraMap k W.FunctionField e) hne)
  have hP₀_ne_O : P₀ ≠ O := fun heq ↦ by
    obtain ⟨r, hr⟩ : ∃ r : W.CoordinateRing,
        algebraMap W.CoordinateRing W.FunctionField r ∉ O.integers := by
      change O ∈ {Q : Place k W.FunctionField | ∃ r : W.CoordinateRing,
          algebraMap W.CoordinateRing W.FunctionField r ∉ Q.integers}
      rw [W.setOf_exists_notMem_integers_eq_singleton_infinity]; exact Set.mem_singleton O
    exact hr (heq ▸ Place.algebraMap_mem_integers_ofPrime k W.FunctionField 𝔭 r)
  have hcoeff_other (Q : Place k W.FunctionField) (hQO : Q ≠ O) (hQP₀ : Q ≠ P₀) :
      D.coeff Q = 0 := by
    have hmem : ∀ r : W.CoordinateRing, algebraMap W.CoordinateRing W.FunctionField r ∈ Q.integers := by
      by_contra hnot; push Not at hnot
      exact hQO <| Set.mem_singleton_iff.mp <|
        (W.setOf_exists_notMem_integers_eq_singleton_infinity ▸ hnot : Q ∈ ({O} : Set (Place k W.FunctionField)))
    obtain ⟨𝔮, rfl⟩ := (Place.exists_eq_ofPrime_iff k W.FunctionField Q).mpr hmem
    have hne_p : 𝔮 ≠ 𝔭 := fun h ↦ hQP₀ (congrArg (Place.ofPrime k W.FunctionField) h)
    simpa [D, hne_p] using hcoeff_prime 𝔮
  have hcoeff_P₀ : D.coeff P₀ = 2 := by simpa [D, P₀] using hcoeff_prime 𝔭
  have hsub_supp : D.support ⊆ ({P₀, O} : Finset (Place k W.FunctionField)) := fun Q hQ ↦ by
    rw [WeilDivisor.mem_support_iff] at hQ
    by_cases h1 : Q = P₀; · simp [h1]
    by_cases h2 : Q = O; · simp [h2]
    exact absurd (hcoeff_other Q h2 h1) hQ
  have hdeg0 : (D.degree : ℤ) = 0 := Divisor.degree_principal _ _
  rw [Divisor.degree_eq_sum_support, Finset.sum_subset hsub_supp fun Q _ hQn ↦ by
      rw [WeilDivisor.mem_support_iff, not_not] at hQn
      rw [show D Q = 0 from hQn, zero_mul],
    Finset.sum_pair hP₀_ne_O] at hdeg0
  have hdegP₀ : P₀.degree = 1 := by
    dsimp only [P₀]; rw [Place.degree_ofPrime]
    exact WeierstrassCurve.Affine.CoordinateRing.pointPlace.finrank_residueField_eq_one hT.left
  change D.coeff P₀ * (P₀.degree : ℤ) + D.coeff O * (O.degree : ℤ) = 0 at hdeg0
  have hcoeff_O : D.coeff O = -2 := by rw [hcoeff_P₀, hdegP₀, Place.degree_infinity] at hdeg0; omega
  ext Q
  simp only [WeilDivisor.coeff_nsmul, WeilDivisor.coeff_sub]
  by_cases h1 : Q = P₀
  · subst h1; rw [WeilDivisor.coeff_ofPoint_self, WeilDivisor.coeff_ofPoint_of_ne hP₀_ne_O, hcoeff_P₀]; ring
  · by_cases h2 : Q = O
    · subst h2; rw [WeilDivisor.coeff_ofPoint_of_ne (Ne.symm hP₀_ne_O), WeilDivisor.coeff_ofPoint_self, hcoeff_O]; ring
    · rw [WeilDivisor.coeff_ofPoint_of_ne h1, WeilDivisor.coeff_ofPoint_of_ne h2, hcoeff_other Q h2 h1]; ring

private theorem conorm_twoTorsion_data (hF : IsFunctionField k F)
    (φ : W.FunctionField →ₐ[k] F) {e y : k} (hT : W.Nonsingular e y) (hneg : W.negY e y = y) :
    ∃ (hneF : φ W.genericX - algebraMap k F e ≠ 0) (D_F : Divisor k F),
      Divisor.principal hF (Units.mk0 (φ W.genericX - algebraMap k F e) hneF) = 2 • D_F ∧
      (pointPullback W hF φ (.some e y hT) : (Place.orderSystem hF).ClassGroup) =
        (Place.orderSystem hF).divisorClass D_F := by
  let _ : Algebra W.FunctionField F := φ.toRingHom.toAlgebra
  have : IsScalarTower k W.FunctionField F := .of_algebraMap_eq fun x ↦ (φ.commutes x).symm
  have : FiniteDimensional W.FunctionField F := finiteDimensional_of_algHom_functionField W hF φ
  have hne := genericX_sub_ne_zero W e
  have hneF : φ W.genericX - algebraMap k F e ≠ 0 := fun h0 ↦ hne <| φ.injective <| by
    simpa [map_sub, φ.commutes] using h0
  let D₀ : Divisor k W.FunctionField :=
    WeilDivisor.ofPoint (Place.ofPrime k W.FunctionField
      (WeierstrassCurve.Affine.CoordinateRing.pointPlace hT.left)) -
    WeilDivisor.ofPoint (Place.infinity W)
  refine ⟨hneF, Divisor.conorm k F D₀, ?_, ?_⟩
  · have hcon := congrArg (Divisor.conorm k F) (principal_genericX_sub_of_twoTorsion W hT hneg)
    rw [map_nsmul, Divisor.conorm_principal k F W.isFunctionField hF] at hcon
    rw [← hcon]; congr 1; ext
    change φ W.genericX - algebraMap k F e = φ (W.genericX - algebraMap k W.FunctionField e)
    rw [map_sub, φ.commutes]
  · rw [coe_pointPullback, W.val_pointEquivDegreeZeroDivisorClass_some hT,
      Divisor.conormClassGroup_divisorClass]

private theorem pointPullback_twoTorsion_eq_zero_iff (hF : IsFunctionField k F)
    (φ : W.FunctionField →ₐ[k] F) (hex : IsIntegrallyClosedIn k F) {e y : k}
    (hT : W.Nonsingular e y) (hneg : W.negY e y = y) :
    pointPullback W hF φ (.some e y hT) = 0 ↔
      ∃ c : kˣ, IsSquare (algebraMap k F c * (φ W.genericX - algebraMap k F e)) := by
  obtain ⟨hneF, D_F, hconorm_prin, hpull_eq⟩ := conorm_twoTorsion_data W hF φ hT hneg
  let u_F : Fˣ := Units.mk0 (φ W.genericX - algebraMap k F e) hneF
  constructor
  · intro hzero
    obtain ⟨s, hs⟩ := (Divisor.divisorClass_eq_zero_iff hF).mp (hpull_eq ▸ congrArg Subtype.val hzero)
    have hprin_sq : Divisor.principal hF (s ^ 2) = Divisor.principal hF u_F := by
      rw [sq, Divisor.principal_mul, hs, ← two_nsmul, hconorm_prin]
    obtain ⟨c, hc⟩ := TauCeti.Divisor.exists_units_algebraMap_mul_of_principal_eq hF hex hprin_sq
    exact ⟨c, s, by simpa [u_F, sq] using hc.symm⟩
  · rintro ⟨c, s, hs⟩
    have hs0 : s ≠ 0 := fun h0 ↦ by
      rw [h0, mul_zero] at hs
      exact (mul_ne_zero (algebraMap_ne_zero (algebraMap k F).injective c.ne_zero) hneF) hs
    let s_u : Fˣ := Units.mk0 s hs0
    have hsq_u : (Units.map (algebraMap k F).toMonoidHom c * u_F : Fˣ) = s_u ^ 2 := by
      ext; simpa [s_u, u_F, sq] using hs
    have hprin_sq : 2 • Divisor.principal hF s_u = 2 • D_F := by
      rw [← hconorm_prin, two_nsmul, ← Divisor.principal_mul, ← sq, ← hsq_u, Divisor.principal_mul]
      have h0 : Divisor.principal hF (Units.map (algebraMap k F).toMonoidHom c) = 0 := by
        rw [Divisor.principal_eq_zero_iff_mem_algebraicClosure hF]
        exact _root_.mem_algebraicClosure_iff.mpr (isAlgebraic_algebraMap _)
      rw [h0, zero_add]
    have hprin_eq : D_F = Divisor.principal hF s_u := by
      ext Q; have hQ := congrArg (fun D : Divisor k F ↦ D.coeff Q) hprin_sq
      simp only [WeilDivisor.coeff_nsmul] at hQ; omega
    exact Subtype.ext <| by rw [ZeroMemClass.coe_zero, hpull_eq, Divisor.divisorClass_eq_zero_iff]; exact ⟨s_u, hprin_eq.symm⟩

/-- Over an algebraically closed field (`k = 𝔽̄_p`), `u(T_i) = 0 ↔ IsSquare (x(ϕ) - e_i)`. -/
theorem pointPullback_twoTorsion_eq_zero_iff_of_isAlgClosed [IsAlgClosed k]
    (hF : IsFunctionField k F) (φ : W.FunctionField →ₐ[k] F) (hex : IsIntegrallyClosedIn k F)
    {e y : k} (hT : W.Nonsingular e y) (hneg : W.negY e y = y) :
    pointPullback W hF φ (.some e y hT) = 0 ↔
      IsSquare (φ W.genericX - algebraMap k F e) := by
  rw [pointPullback_twoTorsion_eq_zero_iff W hF φ hex hT hneg]
  constructor
  · rintro ⟨c, sc, hsc⟩
    obtain ⟨c₀, hc₀⟩ := IsAlgClosed.exists_pow_nat_eq (c⁻¹ : k) zero_lt_two
    refine ⟨algebraMap k F c₀ * sc, ?_⟩
    have hc' : (algebraMap k F (c : k))⁻¹ = algebraMap k F c₀ ^ 2 := by rw [← map_pow, hc₀, map_inv₀]
    have hc0 := algebraMap_ne_zero (algebraMap k F).injective c.ne_zero
    calc φ W.genericX - algebraMap k F e =
          (algebraMap k F (c : k))⁻¹ * (algebraMap k F (c : k) * (φ W.genericX - algebraMap k F e)) := by
            field_simp [hc0]
      _ = (algebraMap k F c₀ * sc) * (algebraMap k F c₀ * sc) := by rw [hc', hsc]; ring
  · exact fun hs ↦ ⟨1, by simpa using hs⟩

/-- Over an algebraically closed field (`k = 𝔽̄_p`), two 2-torsion points agree in `Cl⁰(F)`,
`u₁(T₁) = u₂(T₂)`, iff `(x(ϕ₁) - e₁) * (x(ϕ₂) - e₂)` is a square in `F` (Lemma 7.4 & 8.4). -/
theorem pointPullback_twoTorsion_eq_iff [IsAlgClosed k]
    (hF : IsFunctionField k F) (φ₁ φ₂ : W.FunctionField →ₐ[k] F) (_hex : IsIntegrallyClosedIn k F)
    {e₁ y₁ e₂ y₂ : k} (hT₁ : W.Nonsingular e₁ y₁) (hneg₁ : W.negY e₁ y₁ = y₁)
    (hT₂ : W.Nonsingular e₂ y₂) (hneg₂ : W.negY e₂ y₂ = y₂) :
    pointPullback W hF φ₁ (.some e₁ y₁ hT₁) = pointPullback W hF φ₂ (.some e₂ y₂ hT₂) ↔
      IsSquare ((φ₁ W.genericX - algebraMap k F e₁) *
        (φ₂ W.genericX - algebraMap k F e₂)) := by
  obtain ⟨hneF₁, D₁, hc₁, hp₁⟩ := conorm_twoTorsion_data W hF φ₁ hT₁ hneg₁
  obtain ⟨hneF₂, D₂, hc₂, hp₂⟩ := conorm_twoTorsion_data W hF φ₂ hT₂ hneg₂
  let u₁ : Fˣ := Units.mk0 (φ₁ W.genericX - algebraMap k F e₁) hneF₁
  let u₂ : Fˣ := Units.mk0 (φ₂ W.genericX - algebraMap k F e₂) hneF₂
  have hdiff_prin : Divisor.principal hF (u₁ * u₂) = 2 • (D₁ + D₂) := by
    rw [Divisor.principal_mul hF, hc₁, hc₂, smul_add]
  have h2neg : pointPullback W hF φ₂ (.some e₂ y₂ hT₂) =
      -pointPullback W hF φ₂ (.some e₂ y₂ hT₂) := by
    rw [← map_neg]; congr 1; rw [WeierstrassCurve.Affine.Point.neg_some]; congr 1; exact hneg₂.symm
  have hsub_iff : pointPullback W hF φ₁ (.some e₁ y₁ hT₁) = pointPullback W hF φ₂ (.some e₂ y₂ hT₂) ↔
      pointPullback W hF φ₁ (.some e₁ y₁ hT₁) + pointPullback W hF φ₂ (.some e₂ y₂ hT₂) = 0 :=
    ⟨fun h ↦ by rw [h]; nth_rw 2 [h2neg]; exact add_neg_cancel _,
     fun h ↦ by rw [eq_neg_of_add_eq_zero_left h, ← h2neg]⟩
  rw [hsub_iff]
  constructor
  · intro hzero
    have hcl0 : (Place.orderSystem hF).divisorClass (D₁ + D₂) = 0 := by
      have hz := congrArg Subtype.val hzero
      rwa [AddSubgroup.coe_add, ZeroMemClass.coe_zero, hp₁, hp₂, ← map_add] at hz
    obtain ⟨s, hs⟩ := (Divisor.divisorClass_eq_zero_iff hF).mp hcl0
    have hprin_sq : Divisor.principal hF (s ^ 2) = Divisor.principal hF (u₁ * u₂) := by
      rw [sq, Divisor.principal_mul, hs, ← two_nsmul, hdiff_prin]
    obtain ⟨c, hc⟩ := TauCeti.Divisor.exists_units_algebraMap_mul_of_principal_eq_of_isAlgClosed hF hprin_sq
    obtain ⟨c₀, hc₀⟩ := IsAlgClosed.exists_pow_nat_eq (c⁻¹ : k) zero_lt_two
    refine ⟨algebraMap k F c₀ * (s : F), ?_⟩
    have hc' : (algebraMap k F (c : k))⁻¹ = algebraMap k F c₀ ^ 2 := by rw [← map_pow, hc₀, map_inv₀]
    have hc0 := algebraMap_ne_zero (algebraMap k F).injective c.ne_zero
    have hmul_eq : (u₁ : F) * (u₂ : F) = (algebraMap k F (c : k))⁻¹ * (s : F) ^ 2 := by
      have hsq' : (s : F) ^ 2 = algebraMap k F (c : k) * ((u₁ : F) * (u₂ : F)) := hc
      rw [hsq']; field_simp [hc0]
    rw [show (φ₁ W.genericX - algebraMap k F e₁) * (φ₂ W.genericX - algebraMap k F e₂) =
        (u₁ : F) * (u₂ : F) from rfl, hmul_eq, hc']
    ring
  · rintro ⟨s, hs⟩
    have hs0 : s ≠ 0 := fun h0 ↦ mul_ne_zero hneF₁ hneF₂ (by rw [h0, mul_zero] at hs; exact hs)
    let s_u : Fˣ := Units.mk0 s hs0
    have hsq_u : u₁ * u₂ = s_u ^ 2 := by ext; simpa [s_u, u₁, u₂, sq] using hs
    have hprin_sq : 2 • Divisor.principal hF s_u = 2 • (D₁ + D₂) := by
      rw [← hdiff_prin, hsq_u, sq, Divisor.principal_mul, two_nsmul]
    have hprin_eq : D₁ + D₂ = Divisor.principal hF s_u := by
      ext Q; have hQ := congrArg (fun D : Divisor k F ↦ D.coeff Q) hprin_sq
      simp only [WeilDivisor.coeff_nsmul] at hQ; omega
    exact Subtype.ext <| by
      rw [AddSubgroup.coe_add, ZeroMemClass.coe_zero, hp₁, hp₂, ← map_add, Divisor.divisorClass_eq_zero_iff]
      exact ⟨s_u, hprin_eq.symm⟩

end JacobianMaps

/-! ## Section 4: Degree Pairings and Hypotheses `(H0)–(H3)` -/

section DegreePairingsAndHypotheses

open scoped Classical in
/-- Degree of a morphism `C → E` represented by a point `P ∈ E(F)` over `F / k`. -/
noncomputable def morphismDeg {k F : Type*} [Field k] [Field F] [Algebra k F]
    {W : WeierstrassCurve.Affine k} (P : (W.baseChange F).Point) : ℕ :=
  match P with
  | 0 => 0
  | .some x _ h =>
    if hx : Transcendental k x then
      Module.finrank (WeierstrassCurve.Affine.functionFieldLift h.left hx).fieldRange F
    else 0

@[simp]
theorem morphismDeg_zero {k F : Type*} [Field k] [Field F] [Algebra k F]
    {W : WeierstrassCurve.Affine k} :
    morphismDeg (k := k) (F := F) (W := W) (0 : (W.baseChange F).Point) = 0 := rfl

open scoped Classical in
theorem morphismDeg_some_of_transcendental {k F : Type*} [Field k] [Field F] [Algebra k F]
    {W : WeierstrassCurve.Affine k} {x y : F}
    (h : (W.baseChange F).Nonsingular x y) (hx : Transcendental k x) :
    morphismDeg (k := k) (F := F) (W := W) (.some x y h) =
      Module.finrank (WeierstrassCurve.Affine.functionFieldLift h.left hx).fieldRange F := by
  dsimp only [morphismDeg]
  exact dite_eq_left hx

/-- Symmetric bilinear degree pairing `⟨ψ, η⟩ = (deg(ψ + η) - deg(ψ) - deg(η)) / 2`
used in Lemma 8.3. -/
def bilinearDegPairing {M : Type*} [Add M] (deg : M → ℤ) (ψ η : M) : ℚ :=
  ((deg (ψ + η) - deg ψ - deg η : ℤ) : ℚ) / 2

theorem bilinearDegPairing_symm {M : Type*} [AddCommSemigroup M] (deg : M → ℤ) (ψ η : M) :
    bilinearDegPairing deg ψ η = bilinearDegPairing deg η ψ := by
  unfold bilinearDegPairing; rw [add_comm ψ η]; push_cast; ring

section GoodPrimeMaps

variable {E : EllipticModelℤ} {C : HyperellipticCurveData}
variable {ϕ₁ ϕ₂ : OddMorphismData E C.g} {p : ℕ} [Fact p.Prime]
variable (hp₁ : ϕ₁.HasGoodReductionAt p) (hp₂ : ϕ₂.HasGoodReductionAt p)
variable [Fact (Irreducible (twistCurvePoly (AlgebraicClosure (ZMod p))
  (C.g.map (Int.castRingHom (AlgebraicClosure (ZMod p)))) (1 : AlgebraicClosure (ZMod p))))]
variable [(E.twistCurve (1 : AlgebraicClosure (ZMod p))).IsElliptic]

open scoped Classical in
/-- Pullback `u₁ + u₂` over `k = 𝔽̄_p` for two odd morphisms `ϕ₁, ϕ₂ : C → E` at a prime `p`
of good reduction. -/
noncomputable def goodPrimeUSum :
    ((E.twistCurve (1 : AlgebraicClosure (ZMod p))).toAffine.Point ×
      (E.twistCurve (1 : AlgebraicClosure (ZMod p))).toAffine.Point) →+
      (Divisor.degreeClass (HyperellipticField.isFunctionField
        (K := AlgebraicClosure (ZMod p))
        (gK := C.g.map (Int.castRingHom (AlgebraicClosure (ZMod p))))
        (d := (1 : AlgebraicClosure (ZMod p))))).ker :=
  let k := AlgebraicClosure (ZMod p)
  let W := (E.twistCurve (1 : k)).toAffine
  have hF := HyperellipticField.isFunctionField
    (K := k) (gK := C.g.map (Int.castRingHom k)) (d := (1 : k))
  let φ₁ := ϕ₁.pullbackAlgHom k 1 (hp₁.xDenK_ne_zero_of_algebra k)
    (hp₁.rDenK_ne_zero_of_algebra k)
    (ϕ₁.twistXRat_ne_C_of_xRat_ne_C one_ne_zero (hp₁.xRat_ne_C_of_algebra k))
  let φ₂ := ϕ₂.pullbackAlgHom k 1 (hp₂.xDenK_ne_zero_of_algebra k)
    (hp₂.rDenK_ne_zero_of_algebra k)
    (ϕ₂.twistXRat_ne_C_of_xRat_ne_C one_ne_zero (hp₂.xRat_ne_C_of_algebra k))
  (pointPullback W hF φ₁).coprod (pointPullback W hF φ₂)

open scoped Classical in
/-- Pushforward `(v₁, v₂)` over `k = 𝔽̄_p` for two odd morphisms `ϕ₁, ϕ₂ : C → E` at a prime `p`
of good reduction. -/
noncomputable def goodPrimeVProd :
    (Divisor.degreeClass (HyperellipticField.isFunctionField
      (K := AlgebraicClosure (ZMod p))
      (gK := C.g.map (Int.castRingHom (AlgebraicClosure (ZMod p))))
      (d := (1 : AlgebraicClosure (ZMod p))))).ker →+
      ((E.twistCurve (1 : AlgebraicClosure (ZMod p))).toAffine.Point ×
        (E.twistCurve (1 : AlgebraicClosure (ZMod p))).toAffine.Point) :=
  let k := AlgebraicClosure (ZMod p)
  let W := (E.twistCurve (1 : k)).toAffine
  have hF := HyperellipticField.isFunctionField
    (K := k) (gK := C.g.map (Int.castRingHom k)) (d := (1 : k))
  let φ₁ := ϕ₁.pullbackAlgHom k 1 (hp₁.xDenK_ne_zero_of_algebra k)
    (hp₁.rDenK_ne_zero_of_algebra k)
    (ϕ₁.twistXRat_ne_C_of_xRat_ne_C one_ne_zero (hp₁.xRat_ne_C_of_algebra k))
  let φ₂ := ϕ₂.pullbackAlgHom k 1 (hp₂.xDenK_ne_zero_of_algebra k)
    (hp₂.rDenK_ne_zero_of_algebra k)
    (ϕ₂.twistXRat_ne_C_of_xRat_ne_C one_ne_zero (hp₂.xRat_ne_C_of_algebra k))
  (pointPushforward W hF φ₁).prod (pointPushforward W hF φ₂)

end GoodPrimeMaps

open scoped Classical in
/-- Hypotheses `(H0)–(H2)` for a datum `(E, C, ϕ₁, ϕ₂)` above a prime threshold `P₀`,
recording good reduction of `(E, C, ϕ₁, ϕ₂)`, surjectivity of `v : Cl⁰(𝔽̄_p(C)) → E(𝔽̄_p)²`,
and finiteness of `ker(u)` with prime-to-`p` component-group bound `#(K/K⁰) ∣ c_ker`. -/
structure HypothesesH0ToH2 where
  /-- Elliptic curve `E / ℚ`. -/
  E : EllipticModelℤ
  /-- Hyperelliptic curve `C / ℚ` satisfying `(H0)`. -/
  C : HyperellipticCurveData
  /-- First odd morphism `ϕ₁ : C → E` satisfying `(H1)`. -/
  ϕ₁ : OddMorphismData E C.g
  /-- Second odd morphism `ϕ₂ : C → E` satisfying `(H1)`. -/
  ϕ₂ : OddMorphismData E C.g
  /-- Prime threshold `P₀ > 2` for good reduction and prime-to-`p` hypotheses. -/
  P₀ : ℕ
  P₀_gt_two : 2 < P₀
  /-- Uniform bound `c_ker` dividing `#(K/K⁰)` and `#ker(u)`. -/
  c_ker : ℕ
  c_ker_pos : 0 < c_ker
  /-- Good reduction of `ϕ₁` at every prime `p ≥ P₀`. -/
  good₁ : ∀ p, P₀ ≤ p → p.Prime → ϕ₁.HasGoodReductionAt p
  /-- Good reduction of `ϕ₂` at every prime `p ≥ P₀`. -/
  good₂ : ∀ p, P₀ ≤ p → p.Prime → ϕ₂.HasGoodReductionAt p
  /-- Prime-to-`p` condition on `c_ker` for `p ≥ P₀`. -/
  coprime_c_ker : ∀ p, P₀ ≤ p → p.Prime → Nat.Coprime p c_ker
  /-- Surjectivity of `v = (v₁, v₂) : Cl⁰(𝔽̄_p(C)) → E(𝔽̄_p) × E(𝔽̄_p)` over `𝔽̄_p`. -/
  v_surjective : ∀ p (hp₀ : P₀ ≤ p) (hp : p.Prime)
    [Fact p.Prime]
    [Fact (Irreducible (twistCurvePoly (AlgebraicClosure (ZMod p))
      (C.g.map (Int.castRingHom (AlgebraicClosure (ZMod p)))) (1 : AlgebraicClosure (ZMod p))))]
    [(E.twistCurve (1 : AlgebraicClosure (ZMod p))).IsElliptic],
    Function.Surjective (goodPrimeVProd (good₁ p hp₀ hp) (good₂ p hp₀ hp))
  /-- Finiteness of `ker(u : E(𝔽̄_p)² → Cl⁰(𝔽̄_p(C)))`. -/
  ker_u_finite : ∀ p (hp₀ : P₀ ≤ p) (hp : p.Prime)
    [Fact p.Prime]
    [Fact (Irreducible (twistCurvePoly (AlgebraicClosure (ZMod p))
      (C.g.map (Int.castRingHom (AlgebraicClosure (ZMod p)))) (1 : AlgebraicClosure (ZMod p))))]
    [(E.twistCurve (1 : AlgebraicClosure (ZMod p))).IsElliptic],
    Finite (goodPrimeUSum (good₁ p hp₀ hp) (good₂ p hp₀ hp)).ker
  /-- `#ker(u)` (hence `#(K/K⁰)`) divides `c_ker` over `𝔽̄_p`. -/
  ker_u_card_dvd : ∀ p (hp₀ : P₀ ≤ p) (hp : p.Prime)
    [Fact p.Prime]
    [Fact (Irreducible (twistCurvePoly (AlgebraicClosure (ZMod p))
      (C.g.map (Int.castRingHom (AlgebraicClosure (ZMod p)))) (1 : AlgebraicClosure (ZMod p))))]
    [(E.twistCurve (1 : AlgebraicClosure (ZMod p))).IsElliptic],
    Nat.card (goodPrimeUSum (good₁ p hp₀ hp) (good₂ p hp₀ hp)).ker ∣ c_ker

/-- Hypothesis `(H3)`: `K = ker(v)` is connected (`#(K/K⁰) = 1`), equivalently `c_ker = 1`
so `ker(u) = 0` on `𝔽̄_p`. -/
def HypothesisH3 (H : HypothesesH0ToH2) : Prop :=
  H.c_ker = 1

end DegreePairingsAndHypotheses

end Kummer
