/-
Copyright (c) 2026 Kummer Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.FieldTheory.Finite.Extension
public import Mathlib.FieldTheory.Normal.Closure
public import Mathlib.FieldTheory.SplittingField.Construction
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.DedekindDomain.Factorization
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Norm.Transitivity
public import Mathlib.RingTheory.TensorProduct.Free
public import Mathlib.RingTheory.WittVector.Truncated
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.PointPlace
public import TauCeti.AlgebraicGeometry.EllipticCurve.PointCount
public import TauCeti.FieldTheory.Finite.Frobenius
public import TauCeti.FieldTheory.Finite.FrobeniusFixed
public import TauCeti.FieldTheory.FunctionField.AffineModel.Extension
public import TauCeti.FieldTheory.FunctionField.Consequences.HighDegree
public import TauCeti.FieldTheory.FunctionField.ConstantField
public import TauCeti.FieldTheory.FunctionField.Different.Hurwitz
public import TauCeti.FieldTheory.FunctionField.Differential.CanonicalDivisor
public import TauCeti.FieldTheory.FunctionField.Divisor.Automorphism
public import TauCeti.FieldTheory.FunctionField.Divisor.Conorm
public import TauCeti.FieldTheory.FunctionField.Divisor.ConstantField
public import TauCeti.FieldTheory.FunctionField.Divisor.Equiv
public import TauCeti.FieldTheory.FunctionField.Divisor.ProductFormula
public import TauCeti.FieldTheory.FunctionField.Divisor.RatFunc
public import TauCeti.FieldTheory.FunctionField.Frobenius
public import TauCeti.FieldTheory.FunctionField.GeometricDegree
public import TauCeti.FieldTheory.FunctionField.Hyperelliptic.Genus.Basic
public import TauCeti.FieldTheory.FunctionField.Hyperelliptic.RationalPoint
public import TauCeti.FieldTheory.FunctionField.Place.BoundedDegree
public import TauCeti.FieldTheory.FunctionField.Place.ConstantField
public import TauCeti.FieldTheory.FunctionField.Place.Degree
public import TauCeti.FieldTheory.FunctionField.Place.Extension.Existence
public import TauCeti.FieldTheory.FunctionField.Place.Extension.Fibre
public import TauCeti.FieldTheory.FunctionField.Place.Extension.Fundamental
public import TauCeti.FieldTheory.FunctionField.Place.Extension.Galois
public import TauCeti.FieldTheory.FunctionField.Place.Extension.IntegralBasis.Basic
public import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Basic
public import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.Basic
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.ClassNumber
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.DegreeZero
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.Equiv
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.Genus
public import TauCeti.FieldTheory.FunctionField.SeparablyGenerated
public import TauCeti.FieldTheory.Galois.FixedField
public import TauCeti.FieldTheory.Galois.SquareRoot
public import TauCeti.FieldTheory.Kummer.Character
public import TauCeti.FieldTheory.Minpoly.IsIntegrallyClosedIn
public import TauCeti.FieldTheory.Normal.FixedField
public import TauCeti.RingTheory.PowerSeries.Log

/-!
# The Hasse–Weil bound and relative Weil bound for algebraic function fields

This file develops:

1. `cardDegOnePlaces` and exact identifications with rational function field points (`ℙ¹`),
   elliptic Weierstrass point counts, hyperelliptic curve models `y² = f(x)` (including points
   at infinity), and constant-field extensions.
2. `divisorEval` and `weil_reciprocity_eval`: general Weil reciprocity
   `divisorEval (div g) f = divisorEval (div f) g` on an arbitrary algebraic function field over a
   perfect field.
3. Rationality and functional equation of the zeta function / `L`-polynomial via Riemann–Roch.
4. `hasse_weil_bound`: via Bombieri/Stepanov's upper bound and Frobenius twists.
5. `relative_weil_bound`: Hurwitz genus relation, Frobenius vanishing on principal divisors for
   unramified abelian Galois extensions, Artin `L`-function factorization, divisibility
   `P_C ∣ P_Y`, and the relative Weil bound.
-/

@[expose] public section

open scoped IntermediateField Polynomial BigOperators

namespace Kummer

section PlacesAndCounts

open TauCeti

private noncomputable def degPlaceEquiv {Fq F F' : Type*} [Field Fq] [Field F] [Field F']
    [Algebra Fq F] [Algebra Fq F'] (e : F ≃ₐ[Fq] F') (d : ℕ) :
    {P : TauCeti.Place Fq F // P.degree = d} ≃ {P : TauCeti.Place Fq F' // P.degree = d} :=
  let τ := TauCeti.Place.equivOfRingEquiv (RingEquiv.refl Fq) e.toRingEquiv e.commutes
  { toFun P := ⟨τ P.1, (TauCeti.Place.degree_equivOfRingEquiv _ _ _ P.1).trans P.2⟩
    invFun Q := ⟨τ.symm Q.1,
      (TauCeti.Place.degree_equivOfRingEquiv (RingEquiv.refl Fq) e.toRingEquiv e.commutes
        (τ.symm Q.1)).symm.trans (by rw [τ.apply_symm_apply]; exact Q.2)⟩
    left_inv P := Subtype.ext (τ.left_inv P.1)
    right_inv Q := Subtype.ext (τ.right_inv Q.1) }

/-- The number of degree-one (rational) places of a function field `F / Fq`. -/
noncomputable def cardDegOnePlaces (Fq F : Type*) [Field Fq]
    [Field F] [Algebra Fq F] : ℕ :=
  Nat.card {P : TauCeti.Place Fq F // P.degree = 1}

theorem cardDegOnePlaces_def (Fq F : Type*) [Field Fq] [Field F] [Algebra Fq F] :
    cardDegOnePlaces Fq F = Nat.card {P : TauCeti.Place Fq F // P.degree = 1} :=
  rfl

theorem finite_setOf_degree_eq_one (Fq F : Type*) [Field Fq] [Finite Fq]
    [Field F] [Algebra Fq F] (hF : TauCeti.IsFunctionField Fq F) :
    {P : TauCeti.Place Fq F | P.degree = 1}.Finite :=
  (TauCeti.Place.finite_setOf_degree_le hF 1).subset fun _ h ↦ h.le

theorem cardDegOnePlaces_eq_ncard (Fq F : Type*) [Field Fq]
    [Field F] [Algebra Fq F] :
    cardDegOnePlaces Fq F = {P : TauCeti.Place Fq F | P.degree = 1}.ncard :=
  (Nat.card_coe_set_eq {P : TauCeti.Place Fq F | P.degree = 1}).symm

theorem cardDegOnePlaces_congr {Fq F F' : Type*} [Field Fq]
    [Field F] [Field F'] [Algebra Fq F] [Algebra Fq F'] (e : F ≃ₐ[Fq] F') :
    cardDegOnePlaces Fq F = cardDegOnePlaces Fq F' :=
  Nat.card_congr (degPlaceEquiv e 1)

@[simp]
theorem cardDegOnePlaces_ratFunc (Fq : Type*) [Field Fq] [Finite Fq] :
    cardDegOnePlaces Fq (RatFunc Fq) = Nat.card Fq + 1 := by
  rw [cardDegOnePlaces_def, ← Nat.card_congr (TauCeti.Place.ratFuncDegreeOneEquiv Fq),
    Finite.card_option]

section Hyperelliptic

section Helpers

variable {k F : Type*} [Field k] [Field F] [Algebra (RatFunc k) F]

private theorem not_mem_range_of_sq_eq {f : k[X]} (hf : Squarefree f) (hdeg : 0 < f.natDegree)
    {y : F} (hy : y ^ 2 = algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) f)) :
    y ∉ Set.range (algebraMap (RatFunc k) F) := by
  rintro ⟨u, rfl⟩
  have hu2 : u ^ 2 = algebraMap k[X] (RatFunc k) f :=
    (algebraMap (RatFunc k) F).injective (by simpa [map_pow] using hy)
  have hdiv' : algebraMap k[X] (RatFunc k) u.num = u * algebraMap k[X] (RatFunc k) u.denom :=
    ((eq_div_iff (RatFunc.algebraMap_ne_zero u.denom_ne_zero)).mp (RatFunc.num_div_denom u).symm).symm
  have hpoly : u.num ^ 2 = f * u.denom ^ 2 :=
    IsFractionRing.injective k[X] (RatFunc k) (by rw [map_pow, map_mul, map_pow, hdiv', mul_pow, hu2])
  obtain ⟨v, hv⟩ := (u.isCoprime_num_denom.symm.pow_right.isUnit_of_dvd' dvd_rfl
    (hpoly ▸ dvd_mul_of_dvd_right (dvd_pow_self _ two_ne_zero) f)).exists_left_inv
  have hg2 : (v * u.num) ^ 2 = f := by
    calc (v * u.num) ^ 2 = v ^ 2 * (f * u.denom ^ 2) := by rw [mul_pow, hpoly]
      _ = f * (v * u.denom) ^ 2 := by ring
      _ = f := by rw [hv, one_pow, mul_one]
  have hg0 : v * u.num ≠ 0 := fun h0 ↦ by simp [← hg2, h0] at hdeg
  have hgn : ¬ IsUnit (v * u.num) := fun hgu ↦ by
    have := Polynomial.natDegree_eq_zero_of_isUnit (hg2 ▸ hgu.pow 2); omega
  obtain ⟨p, hpirr, hpdvd⟩ := WfDvdMonoid.exists_irreducible_factor hgn hg0
  exact hpirr.not_isUnit (hf p (hg2 ▸ sq (v * u.num) ▸ mul_dvd_mul hpdvd hpdvd))

private theorem isGalois_of_finrank_eq_two [FiniteDimensional (RatFunc k) F]
    (hfin : Module.finrank (RatFunc k) F = 2) {σ : F ≃ₐ[RatFunc k] F} (hne : σ ≠ 1) :
    IsGalois (RatFunc k) F :=
  have : 2 ≤ Fintype.card (F ≃ₐ[RatFunc k] F) := Fintype.one_lt_card_iff.mpr ⟨1, σ, hne.symm⟩
  have : Fintype.card (F ≃ₐ[RatFunc k] F) ≤ Module.finrank (RatFunc k) F := AlgEquiv.card_le
  IsGalois.of_card_aut_eq_finrank (RatFunc k) F (by rw [Nat.card_eq_fintype_card]; omega)

private theorem unique_aut_case [FiniteDimensional (RatFunc k) F] [IsGalois (RatFunc k) F]
    (hfin : Module.finrank (RatFunc k) F = 2) {σ τ : F ≃ₐ[RatFunc k] F} (hσne : σ ≠ 1) :
    τ = 1 ∨ τ = σ := by
  classical
  have hcard_aut : Fintype.card (F ≃ₐ[RatFunc k] F) = 2 := by
    simpa [hfin] using IsGalois.card_aut_eq_finrank (RatFunc k) F
  by_contra hboth
  push Not at hboth
  have hfinset : ({1, σ, τ} : Finset (F ≃ₐ[RatFunc k] F)).card = 3 := by
    simp [hσne.symm, hboth.1.symm, hboth.2.symm]
  have := Finset.card_le_univ ({1, σ, τ} : Finset (F ≃ₐ[RatFunc k] F))
  omega

section AlgebraHelpers

variable [Algebra k F]

private theorem hyperelliptic_setup (h2 : (2 : k) ≠ 0)
    {f : k[X]} (hf : Squarefree f) (hdeg : 0 < f.natDegree)
    {y : F} (hgen : (RatFunc k)⟮y⟯ = ⊤)
    (hy : y ^ 2 = algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) f)) :
    Module.finrank (RatFunc k) F = 2 ∧
      Algebra.IsSeparable (RatFunc k) F ∧
      ∃ σ : F ≃ₐ[RatFunc k] F, σ y = -y ∧ σ ≠ 1 := by
  have hfin := TauCeti.finrank_ratFunc_eq_two_of_sq_eq hf hdeg hgen hy
  have ⟨_, hsep⟩ := TauCeti.finiteDimensional_and_isSeparable_of_sq_eq h2 hf hdeg hgen hy
  obtain ⟨σ, hσ⟩ := TauCeti.exists_algEquiv_apply_eq_neg_of_sq_eq hfin hgen hy
  have hy0 : y ≠ 0 := fun h0 ↦ hf.ne_zero (IsFractionRing.injective k[X] (RatFunc k)
    ((algebraMap (RatFunc k) F).injective (by simpa [h0] using hy.symm)))
  have h2F : (2 : F) ≠ 0 := by simpa [← map_ofNat (algebraMap k F) 2] using h2
  refine ⟨hfin, hsep, σ, hσ, fun h1 ↦ h2F ?_⟩
  have hsum : y + y = 0 := add_eq_zero_iff_eq_neg.mpr (by rw [← hσ, h1]; rfl)
  exact (mul_eq_zero.mp (by rw [two_mul]; exact hsum)).resolve_right hy0

private theorem ord_sub_pos_or_ord_add_pos (h2 : (2 : k) ≠ 0) {u : RatFunc k} {y : F}
    (hy : y ^ 2 = algebraMap (RatFunc k) F u) {b : k} (hb : b ≠ 0) {P : TauCeti.Place k F}
    (hpos : 0 < P.ord (algebraMap (RatFunc k) F u - algebraMap k F (b ^ 2)))
    (hprod0 : (y - algebraMap k F b) * (y + algebraMap k F b) ≠ 0) :
    (0 < P.ord (y - algebraMap k F b) ∧ ¬ 0 < P.ord (y + algebraMap k F b)) ∨
    (0 < P.ord (y + algebraMap k F b) ∧ ¬ 0 < P.ord (y - algebraMap k F b)) := by
  have hfac : (y - algebraMap k F b) * (y + algebraMap k F b) =
      algebraMap (RatFunc k) F u - algebraMap k F (b ^ 2) := by rw [← hy, map_pow]; ring
  obtain ⟨hD0, hS0⟩ := mul_ne_zero_iff.mp hprod0
  have hsum : 0 < P.ord (y - algebraMap k F b) + P.ord (y + algebraMap k F b) := by
    rw [← P.ord_mul hD0 hS0, hfac]; exact hpos
  have hdiff : (y + algebraMap k F b) + -(y - algebraMap k F b) = algebraMap k F (2 * b) := by
    simp only [map_mul, map_ofNat]; ring
  have hmin := P.min_ord_le_ord_add (f := y + algebraMap k F b) (g := -(y - algebraMap k F b))
    (hdiff ▸ (_root_.map_ne_zero _).mpr (mul_ne_zero h2 hb))
  rw [P.ord_neg, hdiff, P.ord_algebraMap] at hmin
  by_cases hDpos : 0 < P.ord (y - algebraMap k F b)
  · exact Or.inl ⟨hDpos, fun hSpos ↦ absurd hmin (by simp [hDpos, hSpos])⟩
  · exact Or.inr ⟨by omega, hDpos⟩

private theorem res_algebraMap_eq_of_ord_sub_pos {u : RatFunc k} {c : k} {P : TauCeti.Place k F}
    (hu_int : algebraMap (RatFunc k) F u ∈ P.integers)
    (hord : algebraMap (RatFunc k) F u - algebraMap k F c ≠ 0 →
      0 < P.ord (algebraMap (RatFunc k) F u - algebraMap k F c)) :
    IsLocalRing.residue P.integers ⟨algebraMap (RatFunc k) F u, hu_int⟩ =
      algebraMap k P.ResidueField c := by
  by_cases h0 : algebraMap (RatFunc k) F u - algebraMap k F c = 0
  · rw [P.algebraMap_residueField]
    exact congrArg _ (Subtype.ext (sub_eq_zero.mp h0))
  · have hmem : algebraMap (RatFunc k) F u - algebraMap k F c ∈ P.integers :=
      sub_mem hu_int (P.algebraMap_mem_integers _)
    have hres := (P.residue_eq_zero_iff_ord_pos (f := ⟨_, hmem⟩) h0).mpr (hord h0)
    change IsLocalRing.residue P.integers
      (⟨algebraMap (RatFunc k) F u, hu_int⟩ - algebraMap k P.integers c) = 0 at hres
    rwa [map_sub, ← P.algebraMap_residueField, sub_eq_zero] at hres

section TowerHelpers

variable [IsScalarTower k (RatFunc k) F]

private theorem prod_sub_add_ne_zero {y : F} (hynot : y ∉ Set.range (algebraMap (RatFunc k) F))
    (b : k) : (y - algebraMap k F b) * (y + algebraMap k F b) ≠ 0 :=
  mul_ne_zero
    (fun h0 ↦ hynot ⟨algebraMap k (RatFunc k) b, by
      rw [← IsScalarTower.algebraMap_apply, ← sub_eq_zero.mp h0]⟩)
    (fun h0 ↦ hynot ⟨-algebraMap k (RatFunc k) b, by
      rw [map_neg, ← IsScalarTower.algebraMap_apply]
      rw [add_comm] at h0
      exact neg_eq_of_add_eq_zero_right h0⟩)

private theorem ord_smul_sub_eq_add {y : F} (σ : F ≃ₐ[RatFunc k] F) (hσ : σ y = -y)
    (P : TauCeti.Place k F) (b : k) :
    (σ • P).ord (y - algebraMap k F b) = P.ord (y + algebraMap k F b) := by
  rw [IsScalarTower.algebraMap_apply k (RatFunc k) F]
  exact TauCeti.Place.ord_smul_sub_eq_ord_add σ P hσ _

private theorem ord_smul_add_eq_sub {y : F} (σ : F ≃ₐ[RatFunc k] F) (hσ : σ y = -y)
    (P : TauCeti.Place k F) (b : k) :
    (σ • P).ord (y + algebraMap k F b) = P.ord (y - algebraMap k F b) := by
  have h := ord_smul_sub_eq_add σ hσ P (-b)
  rw [map_neg, sub_neg_eq_add, ← sub_eq_add_neg] at h
  exact h

private theorem unique_place_of_ramified_deg_two [FiniteDimensional (RatFunc k) F]
    [Algebra.IsSeparable (RatFunc k) F] (hfin : Module.finrank (RatFunc k) F = 2)
    {P₀ : TauCeti.Place k (RatFunc k)} {P : TauCeti.Place k F}
    (hP : P.restrict k (RatFunc k) = P₀)
    (he2 : 2 ∣ TauCeti.Place.ramificationIdx (RatFunc k) P) :
    TauCeti.Place.ramificationIdx (RatFunc k) P = 2 ∧
      TauCeti.Place.relativeDegree k (RatFunc k) P = 1 ∧
      ∀ Q : TauCeti.Place k F, Q.restrict k (RatFunc k) = P₀ → Q = P := by
  classical
  let s := (TauCeti.Place.finite_setOf_restrict_eq (k' := k) (F' := F) k (RatFunc k) P₀).toFinset
  have hs : ∀ Q : TauCeti.Place k F, Q ∈ s ↔ Q.restrict k (RatFunc k) = P₀ := fun Q ↦ by simp [s]
  have hsum := TauCeti.Place.sum_ramificationIdx_mul_relativeDegree_eq_finrank_of_isSeparable
    k (RatFunc k) P₀ hs
  rw [hfin] at hsum
  have hPmem : P ∈ s := (hs P).mpr hP
  have he_pos := TauCeti.Place.ramificationIdx_pos (RatFunc k) P
  have hf_pos := TauCeti.Place.one_le_relativeDegree k (RatFunc k) P
  let degTerm : TauCeti.Place k F → ℕ := fun Q ↦
    TauCeti.Place.ramificationIdx (RatFunc k) Q * TauCeti.Place.relativeDegree k (RatFunc k) Q
  have hterm_le : TauCeti.Place.ramificationIdx (RatFunc k) P *
      TauCeti.Place.relativeDegree k (RatFunc k) P ≤ 2 :=
    hsum ▸ Finset.single_le_sum (f := degTerm) (fun _ _ ↦ Nat.zero_le _) hPmem
  have he_ge2 : 2 ≤ TauCeti.Place.ramificationIdx (RatFunc k) P := Nat.le_of_dvd he_pos he2
  have he_eq2 : TauCeti.Place.ramificationIdx (RatFunc k) P = 2 := by nlinarith
  have hf_eq1 : TauCeti.Place.relativeDegree k (RatFunc k) P = 1 := by nlinarith
  refine ⟨he_eq2, hf_eq1, fun Q hQ ↦ ?_⟩
  by_contra hne
  have hsum_pair : degTerm P + degTerm Q ≤ 2 :=
    hsum ▸ Finset.add_le_sum (f := degTerm) (fun _ _ ↦ Nat.zero_le _) hPmem ((hs Q).mpr hQ) (Ne.symm hne)
  have hQprod_pos := mul_pos (TauCeti.Place.ramificationIdx_pos (RatFunc k) Q)
    (TauCeti.Place.one_le_relativeDegree k (RatFunc k) Q)
  change TauCeti.Place.ramificationIdx (RatFunc k) P *
      TauCeti.Place.relativeDegree k (RatFunc k) P + degTerm Q ≤ 2 at hsum_pair
  rw [he_eq2, hf_eq1, mul_one] at hsum_pair
  change _ + (TauCeti.Place.ramificationIdx (RatFunc k) Q *
      TauCeti.Place.relativeDegree k (RatFunc k) Q) ≤ 2 at hsum_pair
  omega

private theorem ramified_of_eval_eq_zero [Algebra.IsIntegral (RatFunc k) F]
    {f : k[X]} (hf : Squarefree f) {y : F}
    (hy : y ^ 2 = algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) f))
    {a : k} {P : TauCeti.Place k F}
    (hP : P.restrict k (RatFunc k) = TauCeti.Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C a))
    (hfa : f.eval a = 0) :
    2 ∣ TauCeti.Place.ramificationIdx (RatFunc k) P ∧ 0 < P.ord y := by
  have hord_f : (TauCeti.Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C a)).ord
      (algebraMap k[X] (RatFunc k) f) = 1 := by
    simp [TauCeti.Place.ord_adicOfIrreducible_algebraMap_of_squarefree
      (Polynomial.irreducible_X_sub_C a) hf, Polynomial.dvd_iff_isRoot.mpr hfa]
  have h2y : (2 : ℤ) * P.ord y = TauCeti.Place.ramificationIdx (RatFunc k) P * 1 := by
    have : (2 : ℤ) * P.ord y = P.ord (y ^ 2) := by simp [P.ord_pow]
    rw [this, hy, TauCeti.Place.ord_algebraMap_restrict k (RatFunc k) P, hP, hord_f]
  have hpos := TauCeti.Place.ramificationIdx_pos (RatFunc k) P
  exact ⟨Int.ofNat_dvd.mp ⟨P.ord y, by omega⟩, by omega⟩

private theorem ord_algebraMap_sub_eval_pos [Algebra.IsIntegral (RatFunc k) F]
    {f : k[X]} {a : k} {P : TauCeti.Place k F}
    (hP : P.restrict k (RatFunc k) =
      TauCeti.Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C a))
    (hne : algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) f) - algebraMap k F (f.eval a) ≠ 0) :
    0 < P.ord (algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) f) -
      algebraMap k F (f.eval a)) := by
  have hsub : algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) f) - algebraMap k F (f.eval a) =
      algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) (f - Polynomial.C (f.eval a))) := by
    simp [map_sub, RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C, ← IsScalarTower.algebraMap_apply]
  rw [hsub] at hne ⊢
  have hf0 : f - Polynomial.C (f.eval a) ≠ 0 := fun h0 ↦ hne (by simp [h0])
  rw [TauCeti.Place.ord_algebraMap_restrict k (RatFunc k) P, hP]
  refine mul_pos (Int.natCast_pos.mpr (TauCeti.Place.ramificationIdx_pos (RatFunc k) P)) ?_
  rw [TauCeti.Place.ord_adicOfIrreducible_pos_iff _ (RatFunc.algebraMap_ne_zero hf0),
    RatFunc.num_algebraMap]
  exact Polynomial.X_sub_C_dvd_sub_C_eval

private theorem unique_residue_sqrt {u : RatFunc k} {y : F}
    (hy : y ^ 2 = algebraMap (RatFunc k) F u)
    (hynot : y ∉ Set.range (algebraMap (RatFunc k) F))
    {c : k} {P : TauCeti.Place k F} (hdeg1 : P.degree = 1)
    (hu_int : algebraMap (RatFunc k) F u ∈ P.integers)
    (hres_c : IsLocalRing.residue P.integers ⟨algebraMap (RatFunc k) F u, hu_int⟩ =
      algebraMap k P.ResidueField c) :
    ∃! b : k, b ^ 2 = c ∧ 0 < P.ord (y - algebraMap k F b) := by
  have hy_int : y ∈ P.integers := by
    rw [P.mem_integers_iff_ord_nonneg]
    have h2y : (2 : ℤ) * P.ord y = P.ord (algebraMap (RatFunc k) F u) := by
      rw [← hy]; simp [P.ord_pow]
    have := P.mem_integers_iff_ord_nonneg.mp hu_int
    omega
  obtain ⟨b, hb⟩ := (TauCeti.Place.degree_eq_one_iff_algebraMap_surjective P).mp hdeg1
    (IsLocalRing.residue P.integers ⟨y, hy_int⟩)
  have hyb_ne : y - algebraMap k F b ≠ 0 := fun h0 ↦
    hynot ⟨algebraMap k (RatFunc k) b, by rw [← IsScalarTower.algebraMap_apply, ← sub_eq_zero.mp h0]⟩
  have hyb_pos : 0 < P.ord (y - algebraMap k F b) := by
    rw [← P.residue_eq_zero_iff_ord_pos (f := ⟨y - algebraMap k F b,
      sub_mem hy_int (P.algebraMap_mem_integers b)⟩) hyb_ne]
    change IsLocalRing.residue P.integers (⟨y, hy_int⟩ - algebraMap k P.integers b) = 0
    rw [map_sub, ← P.algebraMap_residueField, hb, sub_self]
  have hres_sq : IsLocalRing.residue P.integers ⟨algebraMap (RatFunc k) F u, hu_int⟩ =
      algebraMap k P.ResidueField (b ^ 2) := by
    have h1 : (⟨algebraMap (RatFunc k) F u, hu_int⟩ : P.integers) = ⟨y, hy_int⟩ ^ 2 :=
      Subtype.ext hy.symm
    rw [h1, map_pow, ← hb, map_pow]
  have hbeq : b ^ 2 = c := (algebraMap k P.ResidueField).injective (hres_sq.symm.trans hres_c)
  refine ⟨b, ⟨hbeq, hyb_pos⟩, fun b' ⟨_, hb'_pos⟩ ↦ ?_⟩
  by_contra hne
  have hdiff : algebraMap k F (b' - b) = (y - algebraMap k F b) - (y - algebraMap k F b') := by
    simp [map_sub]
  have h0 : algebraMap k F (b' - b) ≠ 0 := (_root_.map_ne_zero _).mpr (sub_ne_zero.mpr hne)
  have hmin := P.min_ord_le_ord_add (f := y - algebraMap k F b) (g := -(y - algebraMap k F b'))
    (by rw [← sub_eq_add_neg, ← hdiff]; exact h0)
  rw [P.ord_neg, ← sub_eq_add_neg, ← hdiff, P.ord_algebraMap] at hmin
  omega

end TowerHelpers

end AlgebraHelpers

end Helpers

section PublicHyperelliptic

variable {Fq F : Type*} [Field Fq] [Finite Fq] (h2 : (2 : Fq) ≠ 0)
  [Field F] [Algebra Fq F] [Algebra (RatFunc Fq) F] [IsScalarTower Fq (RatFunc Fq) F]
include h2

/-- Exact degree-one place count on a hyperelliptic model `y² = f(x)` (`char Fq ≠ 2`):
affine solutions `(a, b)` plus degree-one places over `∞`. -/
theorem cardDegOnePlaces_sq_eq [Algebra.IsIntegral (RatFunc Fq) F]
    {f : Fq[X]} (hf : Squarefree f) (hdeg : 0 < f.natDegree) {y : F}
    (hgen : (RatFunc Fq)⟮y⟯ = ⊤)
    (hy : y ^ 2 = algebraMap (RatFunc Fq) F (algebraMap Fq[X] (RatFunc Fq) f)) :
    cardDegOnePlaces Fq F =
      Nat.card {p : Fq × Fq // p.2 ^ 2 = f.eval p.1} +
      Nat.card {P : TauCeti.Place Fq F // P.degree = 1 ∧
        P.restrict Fq (RatFunc Fq) = TauCeti.Place.infty Fq} := by
  classical
  obtain ⟨hfin, hsep, σ, hσ, hσne⟩ := hyperelliptic_setup h2 hf hdeg hgen hy
  have : FiniteDimensional (RatFunc Fq) F := Module.finite_of_finrank_pos (by omega)
  have : Algebra.IsSeparable (RatFunc Fq) F := hsep
  have : IsGalois (RatFunc Fq) F := isGalois_of_finrank_eq_two hfin hσne
  have hynot := not_mem_range_of_sq_eq hf hdeg hy
  have hpart :
      {P : TauCeti.Place Fq F // P.degree = 1} ≃
      {P : TauCeti.Place Fq F // P.degree = 1 ∧ P.restrict Fq (RatFunc Fq) ≠ TauCeti.Place.infty Fq} ⊕
      {P : TauCeti.Place Fq F // P.degree = 1 ∧ P.restrict Fq (RatFunc Fq) = TauCeti.Place.infty Fq} :=
    { toFun P := if h : P.1.restrict Fq (RatFunc Fq) = TauCeti.Place.infty Fq
        then Sum.inr ⟨P.1, P.2, h⟩ else Sum.inl ⟨P.1, P.2, h⟩
      invFun s := s.elim (fun P ↦ ⟨P.1, P.2.1⟩) (fun P ↦ ⟨P.1, P.2.1⟩)
      left_inv P := by by_cases h : P.1.restrict Fq (RatFunc Fq) = TauCeti.Place.infty Fq <;> simp [h]
      right_inv s := by rcases s with P | P <;> simp [P.2.2] }
  have ha_of_ne : ∀ P : TauCeti.Place Fq F, P.degree = 1 →
      P.restrict Fq (RatFunc Fq) ≠ TauCeti.Place.infty Fq →
      ∃! a : Fq, P.restrict Fq (RatFunc Fq) =
        TauCeti.Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C a) := by
    intro P hP1 hne
    have hres1 : (P.restrict Fq (RatFunc Fq)).degree = 1 := by
      have hm := TauCeti.Place.degree_eq_degree_restrict_mul_relativeDegree Fq (RatFunc Fq) P
      have := TauCeti.Place.one_le_relativeDegree Fq (RatFunc Fq) P
      nlinarith
    rcases TauCeti.Place.eq_infty_or_exists_eq_adicOfIrreducible_X_sub_C hres1 with hinf | ⟨a, ha⟩
    · exact (hne hinf).elim
    · exact ⟨a, ha, fun a' ha' ↦
        TauCeti.Place.adicOfIrreducible_X_sub_C_injective (a₁ := a') (a₂ := a) (ha'.symm.trans ha)⟩
  have hres_aff : ∀ {a : Fq} {P : TauCeti.Place Fq F},
      P.restrict Fq (RatFunc Fq) =
        TauCeti.Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C a) →
      P.degree = 1 → ∃! b : Fq, b ^ 2 = f.eval a ∧ 0 < P.ord (y - algebraMap Fq F b) := by
    intro a P hP hPdeg1
    have hfx_int : algebraMap (RatFunc Fq) F (algebraMap Fq[X] (RatFunc Fq) f) ∈ P.integers := by
      rw [P.mem_integers_iff_ord_nonneg, TauCeti.Place.ord_algebraMap_restrict Fq (RatFunc Fq) P,
        hP, TauCeti.Place.ord_adicOfIrreducible_algebraMap]
      exact mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    exact unique_residue_sqrt hy hynot hPdeg1 hfx_int
      (res_algebraMap_eq_of_ord_sub_pos hfx_int (ord_algebraMap_sub_eval_pos hP))
  have hfin_aff :
      {P : TauCeti.Place Fq F // P.degree = 1 ∧ P.restrict Fq (RatFunc Fq) ≠ TauCeti.Place.infty Fq} ≃
      {p : Fq × Fq // p.2 ^ 2 = f.eval p.1} := by
    refine Equiv.ofBijective
      (fun P ↦ let a := Classical.choose (ha_of_ne P.1 P.2.1 P.2.2).exists
        have ha := Classical.choose_spec (ha_of_ne P.1 P.2.1 P.2.2).exists
        let b := Classical.choose (hres_aff ha P.2.1).exists
        ⟨(a, b), (Classical.choose_spec (hres_aff ha P.2.1).exists).1⟩)
      ⟨?_, ?_⟩
    · intro P₁ P₂ heq
      set a₁ := Classical.choose (ha_of_ne P₁.1 P₁.2.1 P₁.2.2).exists
      set a₂ := Classical.choose (ha_of_ne P₂.1 P₂.2.1 P₂.2.2).exists
      have ha1 := Classical.choose_spec (ha_of_ne P₁.1 P₁.2.1 P₁.2.2).exists
      have ha2 := Classical.choose_spec (ha_of_ne P₂.1 P₂.2.1 P₂.2.2).exists
      set b₁ := Classical.choose (hres_aff ha1 P₁.2.1).exists
      set b₂ := Classical.choose (hres_aff ha2 P₂.2.1).exists
      have hb1 := Classical.choose_spec (hres_aff ha1 P₁.2.1).exists
      have hb2 := Classical.choose_spec (hres_aff ha2 P₂.2.1).exists
      have ha_eq : a₁ = a₂ := congrArg (fun p : {p : Fq × Fq // p.2 ^ 2 = f.eval p.1} ↦ p.1.1) heq
      have hb_eq : b₁ = b₂ := congrArg (fun p : {p : Fq × Fq // p.2 ^ 2 = f.eval p.1} ↦ p.1.2) heq
      have ha2' : P₂.1.restrict Fq (RatFunc Fq) =
          TauCeti.Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C a₁) := ha_eq ▸ ha2
      have hb2' : b₁ ^ 2 = f.eval a₁ ∧ 0 < P₂.1.ord (y - algebraMap Fq F b₁) := ha_eq ▸ hb_eq ▸ hb2
      apply Subtype.ext
      by_cases hb0 : b₁ = 0
      · have he2 := (ramified_of_eval_eq_zero hf hy ha1
          (hb1.1.symm.trans (show b₁ ^ 2 = 0 by rw [hb0, sq, mul_zero]))).1
        exact ((unique_place_of_ramified_deg_two hfin ha1 he2).2.2 P₂.1 ha2').symm
      · obtain ⟨τ, hτ⟩ := TauCeti.Place.exists_smul_eq_of_restrict_eq (ha1.trans ha2'.symm)
        rcases unique_aut_case hfin hσne (τ := τ) with rfl | hτ_eq
        · simpa using hτ
        · have hprod0 := prod_sub_add_ne_zero hynot b₁
          have hfeq0 : algebraMap (RatFunc Fq) F (algebraMap Fq[X] (RatFunc Fq) f) -
              algebraMap Fq F (f.eval a₁) ≠ 0 := by
            rw [← hy, ← hb1.1, map_pow]
            rw [show y ^ 2 - algebraMap Fq F b₁ ^ 2 =
              (y - algebraMap Fq F b₁) * (y + algebraMap Fq F b₁) by ring]
            exact hprod0
          have hpos := ord_algebraMap_sub_eval_pos ha1 hfeq0
          rcases ord_sub_pos_or_ord_add_pos h2 hy hb0 (hb1.1 ▸ hpos) hprod0 with h1 | h1
          · exact absurd (by rw [← ord_smul_sub_eq_add σ hσ P₁.1 b₁, ← hτ_eq, hτ]; exact hb2'.2) h1.2
          · exact absurd hb1.2 h1.2
    · rintro ⟨⟨a, b⟩, hb⟩
      have hPQ : ∃ P : TauCeti.Place Fq F, P.degree = 1 ∧
          P.restrict Fq (RatFunc Fq) =
            TauCeti.Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C a) ∧
          0 < P.ord (y - algebraMap Fq F b) := by
        by_cases hb0 : b = 0
        · have hF_fn : TauCeti.IsFunctionField Fq F :=
            TauCeti.isFunctionField_iff_functionField.mpr inferInstance
          obtain ⟨Q, hQ⟩ := TauCeti.Place.restrict_surjective_of_finiteDimensional
            (TauCeti.IsFunctionField.ratFunc Fq) hF_fn
            (TauCeti.Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C a))
          change Q.restrict Fq (RatFunc Fq) = _ at hQ
          obtain ⟨he2, hQy⟩ := ramified_of_eval_eq_zero hf hy hQ (by simpa [hb0] using hb.symm)
          obtain ⟨_, hf1, -⟩ := unique_place_of_ramified_deg_two hfin hQ he2
          refine ⟨Q, ?_, hQ, by simpa [hb0] using hQy⟩
          rw [TauCeti.Place.degree_eq_degree_restrict_mul_relativeDegree Fq (RatFunc Fq) Q,
            hQ, TauCeti.Place.degree_adicOfIrreducible, Polynomial.natDegree_X_sub_C, hf1, mul_one]
        · obtain ⟨P, hP, hPdeg1, -, -, hPord⟩ :=
            TauCeti.Place.exists_ord_sub_pos_of_sq_eq h2 hf hdeg hgen hy hb0 hb
          exact ⟨P, hPdeg1, hP, hPord⟩
      obtain ⟨P, hPdeg1, hPrestr, hPord⟩ := hPQ
      have hPne_inf : P.restrict Fq (RatFunc Fq) ≠ TauCeti.Place.infty Fq :=
        hPrestr ▸ TauCeti.Place.adicOfIrreducible_ne_infty _
      refine ⟨⟨P, hPdeg1, hPne_inf⟩, Subtype.ext ?_⟩
      set a' := Classical.choose (ha_of_ne P hPdeg1 hPne_inf).exists
      have ha' := Classical.choose_spec (ha_of_ne P hPdeg1 hPne_inf).exists
      have ha_eq : a' = a :=
        TauCeti.Place.adicOfIrreducible_X_sub_C_injective (a₁ := a') (a₂ := a) (ha'.symm.trans hPrestr)
      have hb' := Classical.choose_spec (hres_aff ha' hPdeg1).exists
      exact Prod.ext ha_eq ((hres_aff ha' hPdeg1).unique hb' ⟨ha_eq ▸ hb, hPord⟩)
  have hF_fn : TauCeti.IsFunctionField Fq F :=
    TauCeti.isFunctionField_iff_functionField.mpr inferInstance
  have : Finite {P : TauCeti.Place Fq F // P.degree = 1} :=
    (finite_setOf_degree_eq_one Fq F hF_fn).to_subtype
  have : Finite {P : TauCeti.Place Fq F // P.degree = 1 ∧
      P.restrict Fq (RatFunc Fq) ≠ TauCeti.Place.infty Fq} := Finite.of_equiv _ hfin_aff.symm
  have : Finite {P : TauCeti.Place Fq F // P.degree = 1 ∧
      P.restrict Fq (RatFunc Fq) = TauCeti.Place.infty Fq} :=
    Finite.of_injective (fun P ↦ (⟨P.1, P.2.1⟩ : {P : TauCeti.Place Fq F // P.degree = 1}))
      fun _ _ h ↦ Subtype.ext (congrArg (fun x : {P : TauCeti.Place Fq F // P.degree = 1} ↦ x.1) h)
  rw [cardDegOnePlaces_def, Nat.card_congr hpart, Nat.card_sum, Nat.card_congr hfin_aff]

/-- For an odd-degree squarefree `f ∈ Fq[X]`, `y² = f(x)` (`char Fq ≠ 2`) has a unique rational
place at infinity, so `N₁(F) = #{(a, b) ∈ Fq² : b² = f(a)} + 1`. -/
theorem cardDegOnePlaces_sq_eq_odd
    {f : Fq[X]} (hf : Squarefree f) (hdeg : 0 < f.natDegree) (hodd : Odd f.natDegree)
    {y : F} (hgen : (RatFunc Fq)⟮y⟯ = ⊤)
    (hy : y ^ 2 = algebraMap (RatFunc Fq) F (algebraMap Fq[X] (RatFunc Fq) f)) :
    cardDegOnePlaces Fq F = Nat.card {p : Fq × Fq // p.2 ^ 2 = f.eval p.1} + 1 := by
  have ⟨_, _⟩ := TauCeti.finiteDimensional_and_isSeparable_of_sq_eq h2 hf hdeg hgen hy
  have : Algebra.IsIntegral (RatFunc Fq) F := Algebra.IsIntegral.of_finite _ _
  rw [cardDegOnePlaces_sq_eq h2 hf hdeg hgen hy]
  congr 1
  obtain ⟨P, hP, hPdeg1, huniq⟩ :=
    TauCeti.Place.existsUnique_restrict_eq_infty_of_sq_eq_of_odd hodd hgen hy
  have : Unique {Q : TauCeti.Place Fq F // Q.degree = 1 ∧
      Q.restrict Fq (RatFunc Fq) = TauCeti.Place.infty Fq} :=
    ⟨⟨⟨P, hPdeg1, hP⟩⟩, fun Q ↦ Subtype.ext (huniq Q.1 Q.2.2)⟩
  exact Nat.card_unique

/-- For an even-degree squarefree `f ∈ Fq[X]`, the rational places over `∞` of `y² = f(x)`
(`char Fq ≠ 2`) correspond to `{b : Fq // b² = f.leadingCoeff}`. -/
theorem cardDegOnePlaces_sq_eq_even
    {f : Fq[X]} (hf : Squarefree f) (hdeg : 0 < f.natDegree) (heven : Even f.natDegree)
    {y : F} (hgen : (RatFunc Fq)⟮y⟯ = ⊤)
    (hy : y ^ 2 = algebraMap (RatFunc Fq) F (algebraMap Fq[X] (RatFunc Fq) f)) :
    cardDegOnePlaces Fq F =
      Nat.card {p : Fq × Fq // p.2 ^ 2 = f.eval p.1} +
      Nat.card {b : Fq // b ^ 2 = f.leadingCoeff} := by
  classical
  obtain ⟨hfin, hsep, σ, hσ, hσne⟩ := hyperelliptic_setup h2 hf hdeg hgen hy
  have : FiniteDimensional (RatFunc Fq) F := Module.finite_of_finrank_pos (by omega)
  have : Algebra.IsSeparable (RatFunc Fq) F := hsep
  have : Algebra.IsIntegral (RatFunc Fq) F := Algebra.IsIntegral.of_finite _ _
  have : IsGalois (RatFunc Fq) F := isGalois_of_finrank_eq_two hfin hσne
  have hF_fn : TauCeti.IsFunctionField Fq F :=
    TauCeti.isFunctionField_iff_functionField.mpr inferInstance
  rw [cardDegOnePlaces_sq_eq h2 hf hdeg hgen hy]
  congr 1
  obtain ⟨m, hm⟩ := heven
  have h2m : f.natDegree = 2 * m := by omega
  let xm : F := algebraMap (RatFunc Fq) F (RatFunc.X ^ m)
  have hxm0 : xm ≠ 0 := (_root_.map_ne_zero _).mpr (pow_ne_zero m RatFunc.X_ne_zero)
  let z : F := y / xm
  let u : RatFunc Fq := algebraMap Fq[X] (RatFunc Fq) f / RatFunc.X ^ (2 * m)
  have hzu : z ^ 2 = algebraMap (RatFunc Fq) F u := by
    have hpow : xm ^ 2 = algebraMap (RatFunc Fq) F (RatFunc.X ^ (2 * m)) := by
      simp [xm, ← map_pow, ← pow_mul, mul_comm]
    rw [div_pow, hy, hpow, ← map_div₀]
  have hznot : z ∉ Set.range (algebraMap (RatFunc Fq) F) := by
    rintro ⟨v, hv⟩
    exact not_mem_range_of_sq_eq hf hdeg hy
      ⟨v * RatFunc.X ^ m, by rw [map_mul, hv]; exact div_mul_cancel₀ y hxm0⟩
  have hσz : σ z = -z := by
    rw [map_div₀, hσ, AlgEquiv.commutes σ (RatFunc.X ^ m), neg_div]
  have hf0 : f ≠ 0 := fun h0 ↦ by simp [h0] at hdeg
  have hlc0 : f.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf0
  have hx2m0 : (RatFunc.X ^ (2 * m) : RatFunc Fq) ≠ 0 := pow_ne_zero _ RatFunc.X_ne_zero
  have hpowX : (RatFunc.X ^ (2 * m) : RatFunc Fq) =
      algebraMap Fq[X] (RatFunc Fq) (Polynomial.X ^ (2 * m)) := by simp
  have hord_u : (TauCeti.Place.infty Fq).ord u = 0 := by
    rw [TauCeti.Place.ord_infty, RatFunc.intDegree_div (RatFunc.algebraMap_ne_zero hf0) hx2m0,
      RatFunc.intDegree_polynomial, hpowX, RatFunc.intDegree_polynomial,
      Polynomial.natDegree_X_pow, h2m, sub_self, neg_zero]
  have hu_sub_pos : u - algebraMap Fq (RatFunc Fq) f.leadingCoeff ≠ 0 →
      0 < (TauCeti.Place.infty Fq).ord (u - algebraMap Fq (RatFunc Fq) f.leadingCoeff) := by
    intro hne
    rw [TauCeti.Place.ord_infty, Int.neg_pos]
    let p : Fq[X] := f - Polynomial.C f.leadingCoeff * Polynomial.X ^ (2 * m)
    have hpeq : u - algebraMap Fq (RatFunc Fq) f.leadingCoeff =
        algebraMap Fq[X] (RatFunc Fq) p / RatFunc.X ^ (2 * m) := by
      rw [eq_div_iff hx2m0, sub_mul, div_mul_cancel₀ _ hx2m0]
      simp only [p, map_sub, map_mul, map_pow, RatFunc.algebraMap_X, RatFunc.algebraMap_C,
        ← RatFunc.algebraMap_eq_C]
    have hp0 : p ≠ 0 := fun h0 ↦ hne (by rw [hpeq, h0, map_zero, zero_div])
    have hp_deg : p.natDegree < 2 * m := by
      have hdeg_lt : p.degree < f.degree := Polynomial.degree_sub_lt_left
        (by rw [Polynomial.degree_C_mul_X_pow _ hlc0, Polynomial.degree_eq_natDegree hf0, h2m])
        hf0 (by simp)
      rw [Polynomial.degree_eq_natDegree hp0, Polynomial.degree_eq_natDegree hf0, h2m] at hdeg_lt
      exact_mod_cast hdeg_lt
    rw [hpeq, RatFunc.intDegree_div (RatFunc.algebraMap_ne_zero hp0) hx2m0,
      RatFunc.intDegree_polynomial, hpowX, RatFunc.intDegree_polynomial, Polynomial.natDegree_X_pow]
    exact sub_neg.mpr (by exact_mod_cast hp_deg)
  have hord_inf_pos : ∀ {P : TauCeti.Place Fq F},
      P.restrict Fq (RatFunc Fq) = TauCeti.Place.infty Fq →
      algebraMap (RatFunc Fq) F u - algebraMap Fq F f.leadingCoeff ≠ 0 →
      0 < P.ord (algebraMap (RatFunc Fq) F u - algebraMap Fq F f.leadingCoeff) := by
    intro P hP hne
    have hsub : algebraMap (RatFunc Fq) F u - algebraMap Fq F f.leadingCoeff =
        algebraMap (RatFunc Fq) F (u - algebraMap Fq (RatFunc Fq) f.leadingCoeff) := by
      rw [map_sub, ← IsScalarTower.algebraMap_apply]
    rw [hsub] at hne ⊢
    rw [TauCeti.Place.ord_algebraMap_restrict Fq (RatFunc Fq) P, hP]
    exact mul_pos (Int.natCast_pos.mpr (TauCeti.Place.ramificationIdx_pos (RatFunc Fq) P))
      (hu_sub_pos fun h0 ↦ hne (by rw [h0, map_zero]))
  have hres_inf : ∀ {P : TauCeti.Place Fq F},
      P.restrict Fq (RatFunc Fq) = TauCeti.Place.infty Fq → P.degree = 1 →
      ∃! b : Fq, b ^ 2 = f.leadingCoeff ∧ 0 < P.ord (z - algebraMap Fq F b) := by
    intro P hP hPdeg1
    have hu_int : algebraMap (RatFunc Fq) F u ∈ P.integers := by
      rw [P.mem_integers_iff_ord_nonneg, TauCeti.Place.ord_algebraMap_restrict Fq (RatFunc Fq) P,
        hP, hord_u, mul_zero]
    exact unique_residue_sqrt hzu hznot hPdeg1 hu_int
      (res_algebraMap_eq_of_ord_sub_pos hu_int (hord_inf_pos hP))
  refine Nat.card_congr <| Equiv.ofBijective
    (fun P : {P : TauCeti.Place Fq F // P.degree = 1 ∧
        P.restrict Fq (RatFunc Fq) = TauCeti.Place.infty Fq} ↦
      let b := Classical.choose (hres_inf P.2.2 P.2.1).exists
      ⟨b, (Classical.choose_spec (hres_inf P.2.2 P.2.1).exists).1⟩)
    ⟨?_, ?_⟩
  · intro P₁ P₂ heq
    set b₁ := Classical.choose (hres_inf P₁.2.2 P₁.2.1).exists
    set b₂ := Classical.choose (hres_inf P₂.2.2 P₂.2.1).exists
    have hb1 := Classical.choose_spec (hres_inf P₁.2.2 P₁.2.1).exists
    have hb2 := Classical.choose_spec (hres_inf P₂.2.2 P₂.2.1).exists
    have hb_eq : b₁ = b₂ := congrArg Subtype.val heq
    have hb2' : b₁ ^ 2 = f.leadingCoeff ∧ 0 < P₂.1.ord (z - algebraMap Fq F b₁) := hb_eq ▸ hb2
    have hb0 : b₁ ≠ 0 := fun h0 ↦ hlc0 <| by
      have h : b₁ ^ 2 = f.leadingCoeff := hb1.1
      rw [h0, zero_pow two_ne_zero] at h
      exact h.symm
    obtain ⟨τ, hτ⟩ := TauCeti.Place.exists_smul_eq_of_restrict_eq (P₁.2.2.trans P₂.2.2.symm)
    apply Subtype.ext
    rcases unique_aut_case hfin hσne (τ := τ) with rfl | hτ_eq
    · simpa using hτ
    · have hprod0 := prod_sub_add_ne_zero hznot b₁
      have hueq0 : algebraMap (RatFunc Fq) F u - algebraMap Fq F f.leadingCoeff ≠ 0 := by
        rw [← hzu, ← hb1.1, map_pow, show z ^ 2 - algebraMap Fq F b₁ ^ 2 =
          (z - algebraMap Fq F b₁) * (z + algebraMap Fq F b₁) by ring]
        exact hprod0
      rcases ord_sub_pos_or_ord_add_pos h2 hzu hb0
          (hb1.1 ▸ hord_inf_pos P₁.2.2 hueq0) hprod0 with h1 | h1
      · exact absurd (by rw [← ord_smul_sub_eq_add σ hσz P₁.1 b₁, ← hτ_eq, hτ]; exact hb2'.2) h1.2
      · exact absurd hb1.2 h1.2
  · rintro ⟨b, hb⟩
    have hb0 : b ≠ 0 := fun h0 ↦ hlc0 (by rw [h0, zero_pow two_ne_zero] at hb; exact hb.symm)
    obtain ⟨Q, hQ⟩ := TauCeti.Place.restrict_surjective_of_finiteDimensional
      (TauCeti.IsFunctionField.ratFunc Fq) hF_fn (TauCeti.Place.infty Fq)
    change Q.restrict Fq (RatFunc Fq) = TauCeti.Place.infty Fq at hQ
    have hprod0 := prod_sub_add_ne_zero hznot b
    have hueq0 : algebraMap (RatFunc Fq) F u - algebraMap Fq F f.leadingCoeff ≠ 0 := by
      rw [← hzu, ← hb, map_pow, show z ^ 2 - algebraMap Fq F b ^ 2 =
        (z - algebraMap Fq F b) * (z + algebraMap Fq F b) by ring]
      exact hprod0
    have hPQ : ∃ P : TauCeti.Place Fq F, P.degree = 1 ∧
        P.restrict Fq (RatFunc Fq) = TauCeti.Place.infty Fq ∧
        0 < P.ord (z - algebraMap Fq F b) := by
      rcases ord_sub_pos_or_ord_add_pos h2 hzu hb0
          (hb ▸ hord_inf_pos hQ hueq0) hprod0 with hQ_pos | hQ_pos
      · have hne : σ • Q ≠ Q := fun heq ↦ hQ_pos.2 (by
          rw [← ord_smul_sub_eq_add σ hσz Q b, heq]; exact hQ_pos.1)
        exact ⟨Q, TauCeti.Place.degree_eq_one_of_smul_ne hfin (TauCeti.Place.degree_infty Fq) σ hQ hne,
          hQ, hQ_pos.1⟩
      · have hP_sub : 0 < (σ • Q).ord (z - algebraMap Fq F b) := by
          rw [ord_smul_sub_eq_add σ hσz]; exact hQ_pos.1
        have hne : σ • (σ • Q) ≠ σ • Q := fun heq ↦ hQ_pos.2 (by
          rw [← ord_smul_add_eq_sub σ hσz Q b, ← ord_smul_sub_eq_add σ hσz (σ • Q) b, heq]
          exact hP_sub)
        have hσQ : (σ • Q).restrict Fq (RatFunc Fq) = TauCeti.Place.infty Fq := by
          rw [TauCeti.Place.restrict_smul, hQ]
        exact ⟨σ • Q, TauCeti.Place.degree_eq_one_of_smul_ne hfin
          (TauCeti.Place.degree_infty Fq) σ hσQ hne, hσQ, hP_sub⟩
    obtain ⟨P, hPdeg1, hPrestr, hPord⟩ := hPQ
    exact ⟨⟨P, hPdeg1, hPrestr⟩, Subtype.ext ((hres_inf hPrestr hPdeg1).unique
      (Classical.choose_spec (hres_inf hPrestr hPdeg1).exists) ⟨hb, hPord⟩)⟩

end PublicHyperelliptic

end Hyperelliptic

end PlacesAndCounts

section ZetaPlaceSum

open TauCeti

/-- The weighted degree-sum `N_n = ∑_{d ∣ n} d · #{P : deg P = d}` counting rational places
after constant-field extension of degree `n`. -/
noncomputable def zetaPlaceSum (Fq F : Type*) [Field Fq]
    [Field F] [Algebra Fq F] (n : ℕ) : ℕ :=
  ∑ d ∈ n.divisors, d * Nat.card {P : TauCeti.Place Fq F // P.degree = d}

@[simp]
theorem zetaPlaceSum_one (Fq F : Type*) [Field Fq]
    [Field F] [Algebra Fq F] :
    zetaPlaceSum Fq F 1 = cardDegOnePlaces Fq F := by
  simp [zetaPlaceSum, cardDegOnePlaces]

theorem zetaPlaceSum_congr {Fq F F' : Type*} [Field Fq]
    [Field F] [Field F'] [Algebra Fq F] [Algebra Fq F'] (e : F ≃ₐ[Fq] F') (n : ℕ) :
    zetaPlaceSum Fq F n = zetaPlaceSum Fq F' n :=
  Finset.sum_congr rfl fun d _ ↦ congrArg (d * ·) (Nat.card_congr (degPlaceEquiv e d))

end ZetaPlaceSum

end Kummer
