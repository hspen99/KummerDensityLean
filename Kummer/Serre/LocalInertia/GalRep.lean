/-
Copyright (c) 2026 Kummer Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Kummer.External
public import Kummer.Serre.DivisionField
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.Padics.Complex
public import Mathlib.RingTheory.Ideal.Defs
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Torsion.Structure
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.WeilPairing.Basic
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Character
public import TauCeti.NumberTheory.LocalField.FiniteExtension.IntermediateField
public import TauCeti.NumberTheory.LocalField.Padic
public import TauCeti.NumberTheory.LocalField.Unramified.Inertia.Basic
public import TauCeti.NumberTheory.NumberField.Frobenius
public import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat

import Mathlib.Analysis.Complex.Norm
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Normal.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Frobenius.Reduction
import TauCeti.AlgebraicGeometry.EllipticCurve.IntegralModel
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.WeilPairing.BaseChange
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.WeilPairing.Bilinear
import TauCeti.FieldTheory.IsAlgClosed.Automorphism
import TauCeti.NumberTheory.Cyclotomic.CyclotomicCharacter
import TauCeti.NumberTheory.LocalField.RamificationGroup
import TauCeti.NumberTheory.LocalField.Unramified.Inertia.Finite
import TauCeti.NumberTheory.NumberField.AutomorphismAction
import TauCeti.NumberTheory.NumberField.Cyclotomic.Frobenius
import TauCeti.NumberTheory.NumberField.PlacesOver.FinitePlace
import TauCeti.NumberTheory.Padics.AlgebraicClosure
import TauCeti.NumberTheory.Padics.PadicIntegers
import TauCeti.RingTheory.DedekindDomain.SInteger.Quotient
import TauCeti.RingTheory.IsGaloisGroup.IntegralClosure
import TauCeti.RingTheory.Valuation.RamificationGroup

/-!
# Galois Representations and Local–Global Inertia Compatibility

This module provides public, reusable Galois representation infrastructure for elliptic curves
`W / ℚ` (and integral models `E : EllipticModelℤ`) modulo `M`, together with local–global
compatibility for embeddings `AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure ℚ_[p]`.
-/

public section

namespace Kummer.Serre

open IsDedekindDomain WeierstrassCurve IntermediateField ValuativeRel
open scoped Classical NumberField Pointwise

noncomputable section

/-! ### Algebraic closure lifting and restriction helpers -/

private lemma normal_of_isAlgClosed {F Ω : Type*} [Field F] [Field Ω] [Algebra F Ω]
    [IsAlgClosed Ω] [Algebra.IsAlgebraic F Ω] : Normal F Ω :=
  normal_iff.mpr fun x ↦ ⟨(Algebra.IsAlgebraic.isAlgebraic x).isIntegral, IsAlgClosed.splits _⟩

private lemma exists_algEquiv_apply_eq_of_aeval_minpoly {F Ω : Type*}
    [Field F] [Field Ω] [Algebra F Ω] [IsAlgClosed Ω] [Algebra.IsAlgebraic F Ω]
    (x z : Ω) (hz : Polynomial.aeval z (minpoly F x) = 0) :
    ∃ σ : Ω ≃ₐ[F] Ω, σ x = z := by
  have : Normal F Ω := normal_of_isAlgClosed
  have hx_int : IsIntegral F x := (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  have hmin : minpoly F z = minpoly F x :=
    (minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hx_int) hz (minpoly.monic hx_int)).symm
  exact (Normal.minpoly_eq_iff_mem_orbit (F := F) Ω).1 hmin

private lemma normal_intermediateField_of_aut_invariant {F Ω : Type*}
    [Field F] [CharZero F] [Field Ω] [Algebra F Ω] [IsAlgClosed Ω] [Algebra.IsAlgebraic F Ω]
    (K : IntermediateField F Ω) (hinv : ∀ σ : Ω ≃ₐ[F] Ω, ∀ y ∈ K, σ y ∈ K) :
    Normal F K := by
  rw [normal_iff]
  intro x
  have hx_int : IsIntegral F x := Algebra.IsAlgebraic.isAlgebraic x |>.isIntegral
  refine ⟨hx_int, ?_⟩
  let q := minpoly F x
  have hq_irr : Irreducible q := minpoly.irreducible hx_int
  have hq_sep : q.Separable := hq_irr.separable
  have hq_splits_alg : (q.map (algebraMap F Ω)).Splits := IsAlgClosed.splits _
  let R_alg : Finset Ω := (q.map (algebraMap F Ω)).roots.toFinset
  have hnodup_alg : (q.map (algebraMap F Ω)).roots.Nodup :=
    Polynomial.nodup_roots ((Polynomial.separable_map (algebraMap F Ω)).mpr hq_sep)
  have hmem_K : ∀ z ∈ R_alg, z ∈ K := fun z hz ↦ by
    have hz_aeval : Polynomial.aeval z (minpoly F (K.val x)) = 0 := by
      rw [minpoly.algHom_eq K.val K.val.injective x]
      have hz' := (Polynomial.mem_roots (Polynomial.map_ne_zero hq_irr.ne_zero)).mp
        (Multiset.mem_toFinset.mp hz)
      rwa [Polynomial.IsRoot.def, Polynomial.eval_map_algebraMap] at hz'
    obtain ⟨τ, hτ⟩ := exists_algEquiv_apply_eq_of_aeval_minpoly (x : Ω) z hz_aeval
    exact hτ ▸ hinv τ (x : Ω) x.2
  let R_K : Finset K := (q.map (algebraMap F K)).roots.toFinset
  have hnodup_K : (q.map (algebraMap F K)).roots.Nodup :=
    Polynomial.nodup_roots ((Polynomial.separable_map (algebraMap F K)).mpr hq_sep)
  have himg : R_K.image K.val = R_alg := by
    ext z
    simp only [Finset.mem_image, R_K, R_alg, Multiset.mem_toFinset,
      Polynomial.mem_roots (Polynomial.map_ne_zero hq_irr.ne_zero), Polynomial.IsRoot.def,
      Polynomial.eval_map_algebraMap]
    constructor
    · rintro ⟨w, hw, rfl⟩
      have hev := congrArg K.val hw
      rw [map_zero, ← Polynomial.aeval_algHom_apply K.val w q] at hev
      exact hev
    · intro hz
      have hzK := hmem_K z (Multiset.mem_toFinset.mpr
        ((Polynomial.mem_roots (Polynomial.map_ne_zero hq_irr.ne_zero)).mpr
          (by rwa [Polynomial.IsRoot.def, Polynomial.eval_map_algebraMap])))
      refine ⟨⟨z, hzK⟩, ?_, rfl⟩
      apply K.val.injective
      change K.val (Polynomial.aeval ⟨z, hzK⟩ q) = K.val 0
      rw [map_zero, ← Polynomial.aeval_algHom_apply]
      exact hz
  rw [Polynomial.splits_iff_card_roots, Polynomial.natDegree_map,
    ← Multiset.toFinset_card_of_nodup hnodup_K,
    ← Finset.card_image_of_injective (f := ⇑K.val) R_K K.val.injective, himg,
    Multiset.toFinset_card_of_nodup hnodup_alg, ← hq_splits_alg.natDegree_eq_card_roots,
    Polynomial.natDegree_map]

/-- Restrict an `F`-automorphism of `Ω₂` back along an embedding `Ω₁ →ₐ[F] Ω₂` when `Ω₁`
is algebraically closed and algebraic over `F`. -/
def restrictAlgEquivAlongEmbedding {F Ω₁ Ω₂ : Type*} [Field F] [Field Ω₁] [Field Ω₂]
    [Algebra F Ω₁] [Algebra F Ω₂] [IsAlgClosed Ω₁] [Algebra.IsAlgebraic F Ω₁]
    (ι : Ω₁ →ₐ[F] Ω₂) : (Ω₂ ≃ₐ[F] Ω₂) →* (Ω₁ ≃ₐ[F] Ω₁) :=
  have _ : Normal F Ω₁ := normal_of_isAlgClosed
  let e : Ω₁ ≃ₐ[F] ι.fieldRange := AlgEquiv.ofInjectiveField ι
  have : Normal F ι.fieldRange := e.transfer_normal.mp inferInstance
  { toFun := fun σ ↦ e.trans ((AlgEquiv.restrictNormalHom ι.fieldRange σ).trans e.symm)
    map_one' := by ext x; simp
    map_mul' := fun σ τ ↦ by ext x; simp }

@[simp]
lemma restrictAlgEquivAlongEmbedding_apply {F Ω₁ Ω₂ : Type*} [Field F] [Field Ω₁] [Field Ω₂]
    [Algebra F Ω₁] [Algebra F Ω₂] [IsAlgClosed Ω₁] [Algebra.IsAlgebraic F Ω₁]
    (ι : Ω₁ →ₐ[F] Ω₂) (σ : Ω₂ ≃ₐ[F] Ω₂) (x : Ω₁) :
    ι (restrictAlgEquivAlongEmbedding ι σ x) = σ (ι x) := by
  have _ : Normal F Ω₁ := normal_of_isAlgClosed
  let e : Ω₁ ≃ₐ[F] ι.fieldRange := AlgEquiv.ofInjectiveField ι
  have : Normal F ι.fieldRange := e.transfer_normal.mp inferInstance
  have h0 : ι (e.symm ((AlgEquiv.restrictNormalHom ι.fieldRange σ) (e x))) =
      (((AlgEquiv.restrictNormalHom ι.fieldRange σ) (e x) : ι.fieldRange) : Ω₂) :=
    congrArg (fun z : ι.fieldRange ↦ (z : Ω₂))
      (e.apply_symm_apply ((AlgEquiv.restrictNormalHom ι.fieldRange σ) (e x)))
  change ι (e.symm ((AlgEquiv.restrictNormalHom ι.fieldRange σ) (e x))) = σ (ι x)
  rw [h0]
  exact AlgEquiv.restrictNormal_commutes σ ι.fieldRange (e x)

/-! ### Division fields and `mod-M` Galois representations -/

section DivisionField

variable (W : WeierstrassCurve ℚ) [W.IsElliptic] (M : ℕ) [NeZero M]

/-- Coordinates in `AlgebraicClosure ℚ` of the `M`-torsion points of `W`. -/
def torsionCoords : Set (AlgebraicClosure ℚ) :=
  {z : AlgebraicClosure ℚ |
    ∃ P : (W ⁄ (AlgebraicClosure ℚ)).toAffine.Point,
      (M : ℤ) • P = 0 ∧ (z = Affine.Point.xCoord P ∨ z = Affine.Point.yCoord P)}

/-- The `M`-torsion division field `ℚ(W[M]) ⊆ AlgebraicClosure ℚ`. -/
def divisionField : IntermediateField ℚ (AlgebraicClosure ℚ) :=
  IntermediateField.adjoin ℚ (torsionCoords W M)

lemma finite_torsionCoords : (torsionCoords W M).Finite := by
  let Wbar := W ⁄ (AlgebraicClosure ℚ)
  have hM : ((M : ℕ) : AlgebraicClosure ℚ) ≠ 0 := by simp [NeZero.ne M]
  obtain ⟨b⟩ := WeierstrassCurve.nonempty_basis_torsionBy Wbar M hM
  have : Finite (AddSubgroup.torsionBy Wbar.toAffine.Point (M : ℤ)) :=
    Finite.of_equiv (Fin 2 → ZMod M) b.equivFun.symm.toEquiv
  let f : Wbar.toAffine.Point → Finset (AlgebraicClosure ℚ) := fun P ↦
    {Affine.Point.xCoord P, Affine.Point.yCoord P}
  have hsub : torsionCoords W M ⊆ ⋃ P : AddSubgroup.torsionBy Wbar.toAffine.Point (M : ℤ),
      (f P.1 : Set (AlgebraicClosure ℚ)) := by
    rintro z ⟨P, hP, hxy⟩
    refine Set.mem_iUnion.mpr ⟨⟨P, hP⟩, ?_⟩
    rcases hxy with rfl | rfl <;> simp [f]
  exact (Set.finite_iUnion fun (P : AddSubgroup.torsionBy Wbar.toAffine.Point (M : ℤ)) ↦
    Finset.finite_toSet (f P.1)).subset hsub

lemma finiteDimensional_divisionField : FiniteDimensional ℚ (divisionField W M) :=
  have : Finite (torsionCoords W M) := (finite_torsionCoords W M).to_subtype
  IntermediateField.finiteDimensional_adjoin fun z _ ↦ Algebra.IsIntegral.isIntegral z

instance instFiniteDimensionalDivisionField : FiniteDimensional ℚ (divisionField W M) :=
  finiteDimensional_divisionField W M

instance instNumberFieldDivisionField : NumberField (divisionField W M) := ⟨⟩

omit [W.IsElliptic] [NeZero M] in
lemma divisionField_algHom_mem (f : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure ℚ)
    {z : AlgebraicClosure ℚ} (hz : z ∈ divisionField W M) :
    f z ∈ divisionField W M := by
  have hle : divisionField W M ≤ (divisionField W M).comap f := by
    rw [divisionField, IntermediateField.adjoin_le_iff]
    rintro w ⟨P, hP, hxy⟩
    change f w ∈ divisionField W M
    have hPf : (M : ℤ) • Affine.Point.map f P = 0 := by
      rw [← map_zsmul, hP, map_zero]
    rcases hxy with rfl | rfl
    · refine IntermediateField.subset_adjoin ℚ _ ⟨Affine.Point.map f P, hPf, Or.inl ?_⟩
      exact (Affine.Point.xCoord_map f P).symm
    · refine IntermediateField.subset_adjoin ℚ _ ⟨Affine.Point.map f P, hPf, Or.inr ?_⟩
      exact (Affine.Point.yCoord_map f P).symm
  exact hle hz

omit [W.IsElliptic] [NeZero M] in
lemma normal_divisionField : Normal ℚ (divisionField W M) :=
  normal_intermediateField_of_aut_invariant (divisionField W M) fun τ _ hy ↦
    divisionField_algHom_mem W M τ.toAlgHom hy

instance instNormalDivisionField : Normal ℚ (divisionField W M) :=
  normal_divisionField W M

omit [W.IsElliptic] [NeZero M] in
lemma isGalois_divisionField : IsGalois ℚ (divisionField W M) :=
  { to_isSeparable := Algebra.IsAlgebraic.isSeparable_of_perfectField
    to_normal := normal_divisionField W M }

instance instIsGaloisDivisionField : IsGalois ℚ (divisionField W M) :=
  isGalois_divisionField W M

/-- Restrict an automorphism in `Gal(ℚ̄/ℚ)` to the `M`-torsion division field `divisionField W M`. -/
@[expose] def restrictToDivisionField :
    (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →*
      (divisionField W M ≃ₐ[ℚ] divisionField W M) :=
  AlgEquiv.restrictNormalHom (divisionField W M)

omit [W.IsElliptic] [NeZero M] in
lemma lift_algEquiv_of_divisionField :
    Function.Surjective (restrictToDivisionField W M) := by
  have : Normal ℚ (AlgebraicClosure ℚ) := normal_of_isAlgClosed
  exact AlgEquiv.restrictNormalHom_surjective (F := ℚ) (K₁ := divisionField W M)
    (E := AlgebraicClosure ℚ)

omit [NeZero M] in
lemma exists_map_divisionField_eq {P : (W ⁄ (AlgebraicClosure ℚ)).toAffine.Point}
    (hP : (M : ℤ) • P = 0) :
    ∃ P_L : (W ⁄ (divisionField W M)).toAffine.Point,
      Affine.Point.map (divisionField W M).val P_L = P := by
  let L := divisionField W M
  cases P with
  | zero => exact ⟨0, Affine.Point.map_zero _⟩
  | some x y hns =>
    have hx : x ∈ L := IntermediateField.subset_adjoin ℚ _
      ⟨.some x y hns, hP, Or.inl (Affine.Point.xCoord_some hns).symm⟩
    have hy : y ∈ L := IntermediateField.subset_adjoin ℚ _
      ⟨.some x y hns, hP, Or.inr (Affine.Point.yCoord_some hns).symm⟩
    have hns_L : (W ⁄ L).toAffine.Nonsingular ⟨x, hx⟩ ⟨y, hy⟩ := by
      have heq_alg : (W ⁄ (AlgebraicClosure ℚ)).toAffine.Equation x y := hns.left
      have heq_L : (W ⁄ L).toAffine.Equation ⟨x, hx⟩ ⟨y, hy⟩ := by
        rw [WeierstrassCurve.Affine.equation_iff] at heq_alg ⊢
        apply L.val.injective
        simpa [WeierstrassCurve.baseChange, WeierstrassCurve.map] using heq_alg
      exact (W ⁄ L).toAffine.equation_iff_nonsingular.mp heq_L
    exact ⟨.some ⟨x, hx⟩ ⟨y, hy⟩ hns_L, by simp [Affine.Point.map_some]⟩

omit [W.IsElliptic] [NeZero M] in
lemma torsionLinearEquiv_eq_of_restrict_eq
    (σ₁ σ₂ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)
    (h : restrictToDivisionField W M σ₁ = restrictToDivisionField W M σ₂)
    (P : AddSubgroup.torsionBy (W ⁄ (AlgebraicClosure ℚ)).toAffine.Point (M : ℤ)) :
    torsionLinearEquivOfAlgEquiv W M σ₁ P = torsionLinearEquivOfAlgEquiv W M σ₂ P := by
  apply Subtype.ext
  change Affine.Point.map σ₁.toAlgHom P.1 = Affine.Point.map σ₂.toAlgHom P.1
  cases hP : P.1 with
  | zero =>
    rw [show (Affine.Point.zero : (W ⁄ (AlgebraicClosure ℚ)).toAffine.Point) = 0 from rfl,
      Affine.Point.map_zero, Affine.Point.map_zero]
  | some x y hns =>
    have hcoord (z : AlgebraicClosure ℚ) (hz : z ∈ divisionField W M) : σ₁ z = σ₂ z := by
      have hsub := congrArg (fun τ : divisionField W M ≃ₐ[ℚ] divisionField W M ↦
        (τ ⟨z, hz⟩ : AlgebraicClosure ℚ)) h
      exact (AlgEquiv.restrictNormal_commutes σ₁ (divisionField W M) ⟨z, hz⟩).symm.trans
        (hsub.trans (AlgEquiv.restrictNormal_commutes σ₂ (divisionField W M) ⟨z, hz⟩))
    simp [Affine.Point.map_some,
      hcoord x (IntermediateField.subset_adjoin ℚ _ ⟨P.1, P.2, Or.inl (by simp [hP])⟩),
      hcoord y (IntermediateField.subset_adjoin ℚ _ ⟨P.1, P.2, Or.inr (by simp [hP])⟩)]

omit [W.IsElliptic] [NeZero M] in
private lemma torsionLinearEquivOfAlgEquiv_one_apply
    (P : AddSubgroup.torsionBy (W ⁄ (AlgebraicClosure ℚ)).toAffine.Point (M : ℤ)) :
    torsionLinearEquivOfAlgEquiv W M (1 : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) P = P := by
  apply Subtype.ext
  change Affine.Point.map (1 : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ).toAlgHom P.1 = P.1
  generalize P.1 = Q
  cases Q <;> rfl

section GalRepCore

variable (b : Module.Basis (Fin 2) (ZMod M)
  (AddSubgroup.torsionBy (W ⁄ (AlgebraicClosure ℚ)).toAffine.Point (M : ℤ)))

omit [W.IsElliptic] [NeZero M] in
/-- The mod-`M` Galois representation `Gal(ℚ̄/ℚ) →* GL₂(ℤ/Mℤ)` with respect to torsion basis `b`. -/
def galRepGL :
    (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* GL (Fin 2) (ZMod M) where
  toFun σ :=
    { val := LinearMap.toMatrix b b (torsionLinearEquivOfAlgEquiv W M σ).toLinearMap
      inv := LinearMap.toMatrix b b (torsionLinearEquivOfAlgEquiv W M σ).symm.toLinearMap
      val_inv := by
        rw [← LinearMap.toMatrix_comp b b b]
        have h1 : (torsionLinearEquivOfAlgEquiv W M σ).toLinearMap.comp
            (torsionLinearEquivOfAlgEquiv W M σ).symm.toLinearMap = LinearMap.id := by
          ext P; simp
        rw [h1, LinearMap.toMatrix_id]
      inv_val := by
        rw [← LinearMap.toMatrix_comp b b b]
        have h1 : (torsionLinearEquivOfAlgEquiv W M σ).symm.toLinearMap.comp
            (torsionLinearEquivOfAlgEquiv W M σ).toLinearMap = LinearMap.id := by
          ext P; simp
        rw [h1, LinearMap.toMatrix_id] }
  map_one' := by
    apply Units.ext
    change LinearMap.toMatrix b b (torsionLinearEquivOfAlgEquiv W M 1).toLinearMap = 1
    rw [← LinearMap.toMatrix_id (v₁ := b)]
    congr 1; ext P
    exact congrArg Subtype.val (torsionLinearEquivOfAlgEquiv_one_apply W M P)
  map_mul' σ τ := by
    apply Units.ext
    change LinearMap.toMatrix b b (torsionLinearEquivOfAlgEquiv W M (σ * τ)).toLinearMap =
      LinearMap.toMatrix b b (torsionLinearEquivOfAlgEquiv W M σ).toLinearMap *
        LinearMap.toMatrix b b (torsionLinearEquivOfAlgEquiv W M τ).toLinearMap
    rw [← LinearMap.toMatrix_comp b b b, torsionLinearEquivOfAlgEquiv_mul]
    rfl

omit [W.IsElliptic] [NeZero M] in
@[simp]
lemma coe_galRepGL (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) :
    (galRepGL W M b σ : Matrix (Fin 2) (Fin 2) (ZMod M)) =
      LinearMap.toMatrix b b (torsionLinearEquivOfAlgEquiv W M σ).toLinearMap := (rfl)

end GalRepCore

omit [W.IsElliptic] [NeZero M] in
lemma galRepGL_conj_basis
    (b b' : Module.Basis (Fin 2) (ZMod M)
      (AddSubgroup.torsionBy (W ⁄ (AlgebraicClosure ℚ)).toAffine.Point (M : ℤ))) :
    ∃ g : GL (Fin 2) (ZMod M), ∀ σ, galRepGL W M b' σ = g * galRepGL W M b σ * g⁻¹ := by
  let P : Matrix (Fin 2) (Fin 2) (ZMod M) := LinearMap.toMatrix b' b LinearMap.id
  let Q : Matrix (Fin 2) (Fin 2) (ZMod M) := LinearMap.toMatrix b b' LinearMap.id
  have hPQ : P * Q = 1 := by
    rw [← LinearMap.toMatrix_comp b b' b, LinearMap.id_comp, LinearMap.toMatrix_id]
  have hQP : Q * P = 1 := by
    rw [← LinearMap.toMatrix_comp b' b b', LinearMap.id_comp, LinearMap.toMatrix_id]
  refine ⟨⟨Q, P, hQP, hPQ⟩, fun σ ↦ Units.ext ?_⟩
  simp only [Units.val_mul, coe_galRepGL]
  change LinearMap.toMatrix b' b' (torsionLinearEquivOfAlgEquiv W M σ).toLinearMap =
    Q * LinearMap.toMatrix b b (torsionLinearEquivOfAlgEquiv W M σ).toLinearMap * P
  rw [← LinearMap.toMatrix_comp b b b', LinearMap.id_comp,
    ← LinearMap.toMatrix_comp b' b b', LinearMap.comp_id]

section GalRepWithBasis

variable (b : Module.Basis (Fin 2) (ZMod M)
  (AddSubgroup.torsionBy (W ⁄ (AlgebraicClosure ℚ)).toAffine.Point (M : ℤ)))

omit [W.IsElliptic] [NeZero M] in
/-- The faithful mod-`M` representation on `Gal(ℚ(W[M])/ℚ)`. -/
def divisionFieldRepGL :
    (divisionField W M ≃ₐ[ℚ] divisionField W M) →* GL (Fin 2) (ZMod M) where
  toFun τ := galRepGL W M b (lift_algEquiv_of_divisionField W M τ).choose
  map_one' := by
    apply Units.ext
    change LinearMap.toMatrix b b (torsionLinearEquivOfAlgEquiv W M _).toLinearMap = 1
    rw [← LinearMap.toMatrix_id (v₁ := b)]
    congr 1; ext P
    have heq := torsionLinearEquiv_eq_of_restrict_eq W M _ 1
      ((lift_algEquiv_of_divisionField W M 1).choose_spec.trans (map_one _).symm) P
    exact congrArg Subtype.val (heq.trans (torsionLinearEquivOfAlgEquiv_one_apply W M P))
  map_mul' τ₁ τ₂ := by
    let σ₁ := (lift_algEquiv_of_divisionField W M τ₁).choose
    let σ₂ := (lift_algEquiv_of_divisionField W M τ₂).choose
    let σ₁₂ := (lift_algEquiv_of_divisionField W M (τ₁ * τ₂)).choose
    have hres : restrictToDivisionField W M σ₁₂ = restrictToDivisionField W M (σ₁ * σ₂) := by
      rw [map_mul, (lift_algEquiv_of_divisionField W M τ₁).choose_spec,
        (lift_algEquiv_of_divisionField W M τ₂).choose_spec,
        (lift_algEquiv_of_divisionField W M (τ₁ * τ₂)).choose_spec]
    have hmat : galRepGL W M b σ₁₂ = galRepGL W M b (σ₁ * σ₂) := by
      apply Units.ext
      simp only [coe_galRepGL]
      congr 1; ext P
      exact congrArg Subtype.val
        (torsionLinearEquiv_eq_of_restrict_eq W M σ₁₂ (σ₁ * σ₂) hres P)
    rw [hmat, map_mul]

omit [W.IsElliptic] [NeZero M] in
lemma galRepGL_eq_divisionFieldRepGL_comp
    (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) :
    galRepGL W M b σ = divisionFieldRepGL W M b (restrictToDivisionField W M σ) := by
  apply Units.ext
  change LinearMap.toMatrix b b (torsionLinearEquivOfAlgEquiv W M σ).toLinearMap =
    LinearMap.toMatrix b b (torsionLinearEquivOfAlgEquiv W M _).toLinearMap
  congr 1; ext P
  exact congrArg Subtype.val
    (torsionLinearEquiv_eq_of_restrict_eq W M σ _
      ((lift_algEquiv_of_divisionField W M (restrictToDivisionField W M σ)).choose_spec.symm) P)

omit [W.IsElliptic] [NeZero M] in
lemma range_galRepGL_eq_range_divisionFieldRepGL :
    (galRepGL W M b).range = (divisionFieldRepGL W M b).range := by
  ext g
  simp only [MonoidHom.mem_range]
  constructor
  · rintro ⟨σ, rfl⟩
    exact ⟨restrictToDivisionField W M σ, (galRepGL_eq_divisionFieldRepGL_comp W M b σ).symm⟩
  · rintro ⟨τ, rfl⟩
    exact ⟨_, rfl⟩

/-! ### Weil pairing, determinant, `SL₂ → GL₂`, Frobenius, complex conjugation -/

private lemma weilPairing_torsionLinearEquiv_eq
    (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) :
    let hM : ((M : ℕ) : AlgebraicClosure ℚ) ≠ 0 := by simp [NeZero.ne M]
    let T := (torsionLinearEquivOfAlgEquiv W M σ).toLinearMap
    TauCeti.Isogeny.weilPairing (W ⁄ (AlgebraicClosure ℚ)) M hM (T (b 0)) (T (b 1)) =
      Additive.ofMul (restrictRootsOfUnity σ.toRingHom M
        (TauCeti.Isogeny.weilPairing (W ⁄ (AlgebraicClosure ℚ)) M hM (b 0) (b 1)).toMul) := by
  intro hM T
  have hW_map : (W ⁄ (AlgebraicClosure ℚ)).map σ.toRingHom = W ⁄ (AlgebraicClosure ℚ) := by
    ext <;> simp [WeierstrassCurve.baseChange, WeierstrassCurve.map]
  have hweil := (W ⁄ (AlgebraicClosure ℚ)).weilPairing_torsionMapAlong σ.toRingHom M hM (b 0) (b 1)
  have hcast := WeierstrassCurve.weilPairing_torsionByCongr_cast hW_map M hM
    ((W ⁄ (AlgebraicClosure ℚ)).torsionMapAlong σ.toRingHom M (b 0))
    ((W ⁄ (AlgebraicClosure ℚ)).torsionMapAlong σ.toRingHom M (b 1))
  have hpt (i : Fin 2) : AddEquiv.torsionByCongr
      (AddEquiv.cast (M := fun V : WeierstrassCurve (AlgebraicClosure ℚ) ↦ V.toAffine.Point) hW_map)
      M ((W ⁄ (AlgebraicClosure ℚ)).torsionMapAlong σ.toRingHom M (b i)) = T (b i) :=
    Subtype.ext <| by
      rw [AddEquiv.torsionByCongr_apply_coe, WeierstrassCurve.coe_torsionMapAlong_apply]
      exact cast_mapAlong_eq_map_algEquiv W M σ (b i)
  rw [← hpt 0, ← hpt 1, hcast]
  exact hweil

lemma det_galRepGL_weilPairing
    (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) :
    let ζ : AlgebraicClosure ℚ :=
      ((((TauCeti.Isogeny.weilPairing (W ⁄ (AlgebraicClosure ℚ)) M (by simp [NeZero.ne M])
        (b 0) (b 1)).toMul : rootsOfUnity M (AlgebraicClosure ℚ)) :
          (AlgebraicClosure ℚ)ˣ) : AlgebraicClosure ℚ)
    σ ζ = ζ ^ (galRepGL W M b σ).val.det.val := by
  intro ζ
  have hM : ((M : ℕ) : AlgebraicClosure ℚ) ≠ 0 := by simp [NeZero.ne M]
  let T := (torsionLinearEquivOfAlgEquiv W M σ).toLinearMap
  let A := (galRepGL W M b σ : Matrix (Fin 2) (Fin 2) (ZMod M))
  have hweil' := weilPairing_torsionLinearEquiv_eq W M b σ
  have hrel := weilPairing_on_basis_det (W ⁄ (AlgebraicClosure ℚ)) M hM b (T (b 0)) (T (b 1))
  dsimp only at hweil' hrel
  have hdet_eq : b.repr (T (b 0)) 0 * b.repr (T (b 1)) 1 -
      b.repr (T (b 0)) 1 * b.repr (T (b 1)) 0 = A.det := by
    change b.repr (T (b 0)) 0 * b.repr (T (b 1)) 1 -
        b.repr (T (b 0)) 1 * b.repr (T (b 1)) 0 =
      (LinearMap.toMatrix b b T).det
    rw [Matrix.det_fin_two, LinearMap.toMatrix_apply, LinearMap.toMatrix_apply,
      LinearMap.toMatrix_apply, LinearMap.toMatrix_apply]
    ring
  rw [hdet_eq] at hrel
  rw [hrel] at hweil'
  have hval := congrArg (fun x : Additive (rootsOfUnity M (AlgebraicClosure ℚ)) ↦
    (((x.toMul : rootsOfUnity M (AlgebraicClosure ℚ)) : (AlgebraicClosure ℚ)ˣ) :
      AlgebraicClosure ℚ)) hweil'
  have hsmul : A.det • TauCeti.Isogeny.weilPairing (W ⁄ (AlgebraicClosure ℚ)) M hM (b 0) (b 1) =
      A.det.val • TauCeti.Isogeny.weilPairing (W ⁄ (AlgebraicClosure ℚ)) M hM (b 0) (b 1) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val A.det]
    exact Nat.cast_smul_eq_nsmul (ZMod M) A.det.val _
  rw [hsmul] at hval
  simpa [ζ, A, toMul_nsmul, restrictRootsOfUnity_coe_apply] using hval.symm

lemma det_galRepGL_surjective :
    Function.Surjective (Matrix.GeneralLinearGroup.det.comp (galRepGL W M b)) := by
  intro u
  have hM : ((M : ℕ) : AlgebraicClosure ℚ) ≠ 0 := by simp [NeZero.ne M]
  set ζ : AlgebraicClosure ℚ :=
    ((((TauCeti.Isogeny.weilPairing (W ⁄ (AlgebraicClosure ℚ)) M hM (b 0) (b 1)).toMul :
      rootsOfUnity M (AlgebraicClosure ℚ)) : (AlgebraicClosure ℚ)ˣ) : AlgebraicClosure ℚ)
  have hprim : IsPrimitiveRoot ζ M := isPrimitiveRoot_weilPairing_basis (W ⁄ (AlgebraicClosure ℚ)) M hM b
  have hprim_u : IsPrimitiveRoot (ζ ^ u.val.val) M := hprim.pow_of_coprime u.val.val (ZMod.val_coe_unit_coprime u)
  have hmin1 : minpoly ℚ ζ = Polynomial.cyclotomic M ℚ :=
    (hprim.minpoly_eq_cyclotomic_of_irreducible (Polynomial.cyclotomic.irreducible_rat (NeZero.pos M))).symm
  have hmin2 : minpoly ℚ (ζ ^ u.val.val) = Polynomial.cyclotomic M ℚ :=
    (hprim_u.minpoly_eq_cyclotomic_of_irreducible (Polynomial.cyclotomic.irreducible_rat (NeZero.pos M))).symm
  obtain ⟨σ, hσζ⟩ := exists_algEquiv_apply_eq_of_aeval_minpoly ζ (ζ ^ u.val.val)
    (by rw [hmin1, ← hmin2]; exact minpoly.aeval ℚ (ζ ^ u.val.val))
  refine ⟨σ, Units.ext ?_⟩
  have hweil := det_galRepGL_weilPairing W M b σ
  change σ ζ = ζ ^ (galRepGL W M b σ).val.det.val at hweil
  rw [hσζ] at hweil
  have hmod : (galRepGL W M b σ).val.det.val = u.val.val :=
    hprim.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) hweil.symm
  change (galRepGL W M b σ).val.det = u.val
  rw [← ZMod.natCast_zmod_val (galRepGL W M b σ).val.det, ← ZMod.natCast_zmod_val u.val, hmod]

lemma range_galRepGL_eq_top_of_sl2_le
    (hsl : ∀ A : Matrix.SpecialLinearGroup (Fin 2) (ZMod M),
      A.toGL ∈ (galRepGL W M b).range) :
    (galRepGL W M b).range = ⊤ := by
  rw [eq_top_iff]
  intro g _
  obtain ⟨σ, hσ⟩ := det_galRepGL_surjective W M b (Matrix.GeneralLinearGroup.det g)
  set h := galRepGL W M b σ
  have hdet : (h⁻¹ * g).val.det = 1 := by
    have h1 : Matrix.GeneralLinearGroup.det (h⁻¹ * g) = 1 := by
      rw [map_mul, map_inv, show Matrix.GeneralLinearGroup.det h =
          (Matrix.GeneralLinearGroup.det.comp (galRepGL W M b)) σ from rfl, hσ, inv_mul_cancel]
    exact congrArg Units.val h1
  let A : Matrix.SpecialLinearGroup (Fin 2) (ZMod M) := ⟨(h⁻¹ * g).val, hdet⟩
  have hEq : h * A.toGL = g := by
    apply Units.ext; change h.val * (h⁻¹ * g).val = g.val; rw [← Units.val_mul, mul_inv_cancel_left]
  rw [← hEq]
  exact Subgroup.mul_mem _ ⟨σ, rfl⟩ (hsl A)

end GalRepWithBasis

/-! ### Frobenius charpoly, trace, and determinant -/

lemma frobenius_charpoly_trace_det
    (E : EllipticModelℤ) (M : ℕ) [NeZero M]
    (b : Module.Basis (Fin 2) (ZMod M)
      (AddSubgroup.torsionBy ((E.toWeierstrassCurve ℚ) ⁄ (AlgebraicClosure ℚ)).toAffine.Point (M : ℤ)))
    {v : HeightOneSpectrum (𝓞 ℚ)}
    (Q : HeightOneSpectrum (𝓞 (divisionField (E.toWeierstrassCurve ℚ) M)))
    [Q.asIdeal.LiesOver v.asIdeal]
    {τ : divisionField (E.toWeierstrassCurve ℚ) M ≃ₐ[ℚ]
        divisionField (E.toWeierstrassCurve ℚ) M}
    (hτ : _root_.IsArithFrobAt (𝓞 ℚ) τ Q.asIdeal)
    (hgood : E.HasGoodReductionAt (Ideal.absNorm v.asIdeal))
    (hpM : ¬ Ideal.absNorm v.asIdeal ∣ M) :
    (divisionFieldRepGL (E.toWeierstrassCurve ℚ) M b τ).val.det =
        (Ideal.absNorm v.asIdeal : ZMod M) ∧
      (divisionFieldRepGL (E.toWeierstrassCurve ℚ) M b τ).val.trace =
        (E.frobeniusTrace (Ideal.absNorm v.asIdeal) : ZMod M) := by
  let W := E.toWeierstrassCurve ℚ
  have : W.IsElliptic := E.isElliptic_of_charZero
  let L := divisionField W M
  have hM_ne : ((M : ℕ) : AlgebraicClosure ℚ) ≠ 0 := by simp [NeZero.ne M]
  let τ_alg := (lift_algEquiv_of_divisionField W M τ).choose
  have hτ_res : restrictToDivisionField W M τ_alg = τ :=
    (lift_algEquiv_of_divisionField W M τ).choose_spec
  let T_τ := (torsionLinearEquivOfAlgEquiv W M τ_alg).toLinearMap
  let A_τ : Matrix (Fin 2) (Fin 2) (ZMod M) :=
    (divisionFieldRepGL W M b τ : Matrix (Fin 2) (Fin 2) (ZMod M))
  have hA_eq : A_τ = LinearMap.toMatrix b b T_τ := rfl
  let ζ_alg : AlgebraicClosure ℚ :=
    ((((TauCeti.Isogeny.weilPairing (W ⁄ (AlgebraicClosure ℚ)) M hM_ne (b 0) (b 1)).toMul :
      rootsOfUnity M (AlgebraicClosure ℚ)) : (AlgebraicClosure ℚ)ˣ) : AlgebraicClosure ℚ)
  have hprim : IsPrimitiveRoot ζ_alg M :=
    isPrimitiveRoot_weilPairing_basis (W ⁄ (AlgebraicClosure ℚ)) M hM_ne b
  have hζ_in_L : ζ_alg ∈ L := by
    have : Normal ℚ (AlgebraicClosure ℚ) := normal_of_isAlgClosed
    have hfix_gal : ∀ ρ : AlgebraicClosure ℚ ≃ₐ[L] AlgebraicClosure ℚ, ρ ζ_alg = ζ_alg := by
      intro ρ
      let ρ_Q : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ := ρ.restrictScalars ℚ
      have hfix_pt : ∀ P : AddSubgroup.torsionBy (W ⁄ (AlgebraicClosure ℚ)).toAffine.Point (M : ℤ),
          (torsionLinearEquivOfAlgEquiv W M ρ_Q P) = P := fun P ↦ Subtype.ext <| by
        obtain ⟨P_L, hPL⟩ := exists_map_divisionField_eq W M P.2
        change Affine.Point.map ρ_Q.toAlgHom P.1 = P.1
        rw [← hPL, Affine.Point.map_map]
        exact congrArg (fun φ : L →ₐ[ℚ] AlgebraicClosure ℚ ↦ Affine.Point.map φ P_L)
          (AlgHom.ext fun y ↦ ρ.commutes y)
      have hweil' := weilPairing_torsionLinearEquiv_eq W M b ρ_Q
      dsimp only at hweil'
      change TauCeti.Isogeny.weilPairing (W ⁄ (AlgebraicClosure ℚ)) M hM_ne
          (torsionLinearEquivOfAlgEquiv W M ρ_Q (b 0))
          (torsionLinearEquivOfAlgEquiv W M ρ_Q (b 1)) = _ at hweil'
      rw [hfix_pt (b 0), hfix_pt (b 1)] at hweil'
      have hval := congrArg (fun x : Additive (rootsOfUnity M (AlgebraicClosure ℚ)) ↦
        (((x.toMul : rootsOfUnity M (AlgebraicClosure ℚ)) : (AlgebraicClosure ℚ)ˣ) :
          AlgebraicClosure ℚ)) hweil'
      simpa [ζ_alg, ρ_Q, restrictRootsOfUnity_coe_apply] using hval.symm
    have : Algebra.IsAlgebraic L (AlgebraicClosure ℚ) := Algebra.IsAlgebraic.tower_top (K := ℚ) L
    have hmem : ζ_alg ∈ IntermediateField.fixedField
        (⊤ : Subgroup (AlgebraicClosure ℚ ≃ₐ[L] AlgebraicClosure ℚ)) :=
      (IntermediateField.mem_fixedField_iff _ _).mpr fun ρ _ ↦ hfix_gal ρ
    rw [TauCeti.IsAlgClosed.fixedField_top_eq_bot (K := L) (Ω := AlgebraicClosure ℚ)] at hmem
    obtain ⟨z, hz⟩ := IntermediateField.mem_bot.mp hmem
    exact hz ▸ z.2
  let ζ_L : L := ⟨ζ_alg, hζ_in_L⟩
  have hζ_L_pow : ζ_L ^ M = 1 := by
    apply L.val.injective
    rw [map_pow, map_one]
    exact hprim.pow_eq_one
  have hMp : (M : 𝓞 ℚ) ∉ v.asIdeal := by
    rw [Rat.HeightOneSpectrum.natCast_mem_iff_absNorm_asIdeal_dvd]
    exact hpM
  have hτ_ζL : τ ζ_L = ζ_L ^ Ideal.absNorm v.asIdeal :=
    AlgHom.IsArithFrobAt.apply_eq_pow_absNorm_of_pow_eq_one hζ_L_pow v hMp Q.asIdeal hτ
  have hτ_ζalg : τ_alg ζ_alg = ζ_alg ^ Ideal.absNorm v.asIdeal := by
    have hcomm := congrArg (fun z : L ↦ (z : AlgebraicClosure ℚ)) hτ_ζL
    have hres : ((τ ζ_L : L) : AlgebraicClosure ℚ) = τ_alg (ζ_L : AlgebraicClosure ℚ) := by
      rw [← hτ_res]
      exact AlgEquiv.restrictNormal_commutes τ_alg L ζ_L
    have hpow : ((ζ_L ^ Ideal.absNorm v.asIdeal : L) : AlgebraicClosure ℚ) =
        (ζ_L : AlgebraicClosure ℚ) ^ Ideal.absNorm v.asIdeal := map_pow L.val ζ_L _
    rw [hres, hpow] at hcomm
    exact hcomm
  have hdet_τ : τ_alg ζ_alg = ζ_alg ^ A_τ.det.val := by
    simpa [A_τ, divisionFieldRepGL, τ_alg] using det_galRepGL_weilPairing W M b τ_alg
  have hp_det_zmod : (Ideal.absNorm v.asIdeal : ZMod M) = A_τ.det := by
    have hdvd : (M : ℤ) ∣ ((Ideal.absNorm v.asIdeal : ℤ) - A_τ.det.val) := by
      have hpow_1 : ζ_alg ^ (Ideal.absNorm v.asIdeal + (M - A_τ.det.val)) = 1 := by
        rw [pow_add, ← hτ_ζalg, hdet_τ, ← pow_add,
          Nat.add_sub_of_le (ZMod.val_lt A_τ.det).le, hprim.pow_eq_one]
      obtain ⟨q, hq⟩ := (hprim.pow_eq_one_iff_dvd _).mp hpow_1
      have hlt : A_τ.det.val < M := ZMod.val_lt A_τ.det
      exact ⟨(q : ℤ) - 1, by zify [hlt.le] at hq; linarith⟩
    have hz : (((Ideal.absNorm v.asIdeal : ℤ) - A_τ.det.val : ℤ) : ZMod M) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact hdvd
    push_cast at hz
    rw [ZMod.natCast_zmod_val] at hz
    exact sub_eq_zero.mp hz
  set p := Ideal.absNorm v.asIdeal
  have hT_quad : T_τ ∘ₗ T_τ - (E.frobeniusTrace p : ZMod M) • T_τ + (p : ZMod M) • LinearMap.id = 0 := by
    ext P
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
      LinearMap.smul_apply, LinearMap.id_apply, LinearMap.zero_apply]
    obtain ⟨P_L, hPL⟩ := exists_map_divisionField_eq W M P.2
    have hP_L : M • P_L = 0 := Affine.Point.map_injective L.val <| by
      rw [map_nsmul, hPL, map_zero, ← natCast_zsmul]; exact P.2
    have hq := charpoly_torsion_of_isArithFrobAt E v Q hτ hgood hpM P_L hP_L
    have hq_map := congrArg (Affine.Point.map L.val) hq
    have hmap_τ : ∀ Q_L : (W ⁄ L).toAffine.Point,
        Affine.Point.map L.val (Affine.Point.map τ.toAlgHom Q_L) =
          Affine.Point.map τ_alg.toAlgHom (Affine.Point.map L.val Q_L) := by
      intro Q_L
      rw [Affine.Point.map_map, Affine.Point.map_map]
      exact congrArg (fun φ : L →ₐ[ℚ] AlgebraicClosure ℚ ↦ Affine.Point.map φ Q_L)
        (AlgHom.ext fun y ↦ by
          change (τ y : AlgebraicClosure ℚ) = τ_alg (y : AlgebraicClosure ℚ)
          rw [← hτ_res]
          exact AlgEquiv.restrictNormal_commutes τ_alg L y)
    rw [map_sub, map_zsmul, map_nsmul, hmap_τ, hmap_τ, hPL] at hq_map
    have hsub : Affine.Point.map τ_alg.toAlgHom (Affine.Point.map τ_alg.toAlgHom P.1) -
        E.frobeniusTrace p • Affine.Point.map τ_alg.toAlgHom P.1 + p • P.1 = 0 := by
      rw [hq_map]; abel
    have hsmul_nat : ∀ (n : ℕ)
        (R : AddSubgroup.torsionBy (W ⁄ (AlgebraicClosure ℚ)).toAffine.Point (M : ℤ)),
        ((n : ZMod M) • R).1 = n • R.1 := fun n R ↦ by
      induction n with
      | zero => simp
      | succ k ih => rw [Nat.cast_succ, add_smul, one_smul, AddSubgroup.coe_add, ih, add_nsmul, one_nsmul]
    have hsmul_z : ∀ (z : ℤ)
        (R : AddSubgroup.torsionBy (W ⁄ (AlgebraicClosure ℚ)).toAffine.Point (M : ℤ)),
        ((z : ZMod M) • R).1 = z • R.1 := fun z R ↦ by
      cases z with
      | ofNat n => simpa only [Int.ofNat_eq_natCast, Int.cast_natCast, natCast_zsmul] using hsmul_nat n R
      | negSucc n =>
        rw [Int.negSucc_eq, ← Nat.cast_add_one, Int.cast_neg, Int.cast_natCast, neg_smul,
          AddSubgroup.coe_neg, neg_zsmul, natCast_zsmul]
        exact congrArg Neg.neg (hsmul_nat (n + 1) R)
    rw [AddSubgroup.coe_add, AddSubgroup.coe_sub, hsmul_z, hsmul_nat]
    exact hsub
  have hA_quad : A_τ * A_τ - (E.frobeniusTrace p : ZMod M) • A_τ +
      (p : ZMod M) • (1 : Matrix (Fin 2) (Fin 2) (ZMod M)) = 0 := by
    have hm := congrArg (LinearMap.toMatrix b b) hT_quad
    rw [map_add, map_sub, map_smul, map_smul, LinearMap.toMatrix_comp b b b,
      LinearMap.toMatrix_id, map_zero, ← hA_eq] at hm
    exact hm
  have hCH := cayley_hamilton_twoByTwo A_τ
  have hdiff : (A_τ.trace - (E.frobeniusTrace p : ZMod M)) • A_τ = 0 := by
    have hsub := congrArg₂ (· - ·) hA_quad hCH
    rw [sub_zero, hp_det_zmod] at hsub
    have hlin : (A_τ * A_τ - (E.frobeniusTrace p : ZMod M) • A_τ + A_τ.det • 1) -
        (A_τ * A_τ - A_τ.trace • A_τ + A_τ.det • 1) =
        (A_τ.trace - (E.frobeniusTrace p : ZMod M)) • A_τ := by
      rw [sub_smul]; abel
    rwa [hlin] at hsub
  let A_τ_inv := LinearMap.toMatrix b b (torsionLinearEquivOfAlgEquiv W M τ_alg).symm.toLinearMap
  have hA_τ_inv : A_τ * A_τ_inv = 1 := by
    rw [hA_eq, ← LinearMap.toMatrix_comp b b b]
    have h1 : T_τ.comp (torsionLinearEquivOfAlgEquiv W M τ_alg).symm.toLinearMap = LinearMap.id := by
      ext P; simp [T_τ]
    rw [h1, LinearMap.toMatrix_id]
  have hsmul_id : (A_τ.trace - (E.frobeniusTrace p : ZMod M)) •
      (1 : Matrix (Fin 2) (Fin 2) (ZMod M)) = 0 := by
    have := congrArg (· * A_τ_inv) hdiff
    rw [smul_mul_assoc, hA_τ_inv, zero_mul] at this
    exact this
  have htr : A_τ.trace = (E.frobeniusTrace p : ZMod M) := by
    have h00 := congrArg (fun X : Matrix (Fin 2) (Fin 2) (ZMod M) ↦ X 0 0) hsmul_id
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
      Matrix.zero_apply] at h00
    exact sub_eq_zero.mp h00
  exact ⟨hp_det_zmod.symm, htr⟩

lemma exists_complexConj_galRepGL :
    ∃ c : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ,
      c ^ 2 = 1 ∧
      (∀ (M : ℕ) [NeZero M] (ζ : AlgebraicClosure ℚ), ζ ^ M = 1 → c ζ = ζ⁻¹) ∧
      ∀ (W : WeierstrassCurve ℚ) [W.IsElliptic] (M : ℕ) [NeZero M]
        (b : Module.Basis (Fin 2) (ZMod M)
          (AddSubgroup.torsionBy (W ⁄ (AlgebraicClosure ℚ)).toAffine.Point (M : ℤ))),
        (galRepGL W M b c).val.det = -1 ∧ (galRepGL W M b c).val.trace = 0 := by
  let ι : AlgebraicClosure ℚ →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let c₀ : ℂ ≃ₐ[ℚ] ℂ := Complex.conjAe.restrictScalars ℚ
  let c : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ := restrictAlgEquivAlongEmbedding ι c₀
  have hc2 : c ^ 2 = 1 := by
    ext x; apply ι.injective
    change ι (c (c x)) = ι x
    rw [restrictAlgEquivAlongEmbedding_apply, restrictAlgEquivAlongEmbedding_apply]
    exact Complex.conj_conj (ι x)
  have hc_inv : ∀ (M : ℕ) [NeZero M] (ζ : AlgebraicClosure ℚ), ζ ^ M = 1 → c ζ = ζ⁻¹ := by
    intro M _ ζ hζ
    apply ι.injective
    change ι (c ζ) = ι ζ⁻¹
    rw [restrictAlgEquivAlongEmbedding_apply, map_inv₀]
    change star (ι ζ) = (ι ζ)⁻¹
    have hnorm : ‖ι ζ‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) (NeZero.ne M)).mp <| by
      rw [← norm_pow, ← map_pow, hζ, map_one, norm_one]
    exact eq_inv_of_mul_eq_one_left
      (show starRingEnd ℂ (ι ζ) * ι ζ = 1 by
        rw [Complex.conj_mul', hnorm, Complex.ofReal_one, one_pow])
  refine ⟨c, hc2, hc_inv, fun W _ M _ b ↦ ?_⟩
  have hM : ((M : ℕ) : AlgebraicClosure ℚ) ≠ 0 := by simp [NeZero.ne M]
  set ζ : AlgebraicClosure ℚ :=
    ((((TauCeti.Isogeny.weilPairing (W ⁄ (AlgebraicClosure ℚ)) M hM (b 0) (b 1)).toMul :
      rootsOfUnity M (AlgebraicClosure ℚ)) : (AlgebraicClosure ℚ)ˣ) : AlgebraicClosure ℚ)
  have hprim : IsPrimitiveRoot ζ M :=
    isPrimitiveRoot_weilPairing_basis (W ⁄ (AlgebraicClosure ℚ)) M hM b
  have hcζ : c ζ = ζ⁻¹ := hc_inv M ζ hprim.pow_eq_one
  have hdet_weil := det_galRepGL_weilPairing W M b c
  change c ζ = ζ ^ (galRepGL W M b c).val.det.val at hdet_weil
  have hdet : (galRepGL W M b c).val.det = -1 := by
    have hpow1 : ζ ^ ((galRepGL W M b c).val.det.val + 1) = 1 := by
      rw [pow_add, pow_one, ← hdet_weil, hcζ, inv_mul_cancel₀ (hprim.ne_zero (NeZero.ne M))]
    obtain ⟨k, hk⟩ := (hprim.pow_eq_one_iff_dvd _).mp hpow1
    have hdvd : (M : ℤ) ∣ ((galRepGL W M b c).val.det.val + 1 : ℤ) := ⟨k, by exact_mod_cast hk⟩
    have hz : (((galRepGL W M b c).val.det.val + 1 : ℤ) : ZMod M) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd
    push_cast at hz; rw [ZMod.natCast_zmod_val] at hz
    exact eq_neg_of_add_eq_zero_left hz
  refine ⟨hdet, ?_⟩
  let A := (galRepGL W M b c).val
  have hA2 : A * A = 1 := by
    change (galRepGL W M b c * galRepGL W M b c).val = (1 : GL (Fin 2) (ZMod M)).val
    rw [← map_mul, ← pow_two, hc2, map_one]
  have hCH := cayley_hamilton_twoByTwo A
  rw [hA2, hdet] at hCH
  have htr_mul : A.trace • A = 0 := neg_eq_zero.mp (by rw [← hCH, neg_smul, one_smul]; abel)
  have htr_id : A.trace • (1 : Matrix (Fin 2) (Fin 2) (ZMod M)) = 0 := by
    have h := congrArg (· * (galRepGL W M b c)⁻¹.val) htr_mul
    rwa [smul_mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, zero_mul] at h
  have h00 := congrArg (fun X : Matrix (Fin 2) (Fin 2) (ZMod M) ↦ X 0 0) htr_id
  simpa [A, coe_galRepGL] using h00

end DivisionField

/-! ### Local Galois representations and local–global inertia compatibility -/

section LocalCompat

section PrimeEmbedding

variable {p : ℕ} [Fact p.Prime]

/-- Restrict a local automorphism in `G_{ℚ_p}` to `G_ℚ` along an embedding
`ι : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure ℚ_[p]`. -/
def restrictAlgEquivFromLocal (ι : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure ℚ_[p]) :
    Field.absoluteGaloisGroup ℚ_[p] →* (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) :=
  (restrictAlgEquivAlongEmbedding ι).comp (AlgEquiv.restrictScalarsHom ℚ)

@[simp]
lemma restrictAlgEquivFromLocal_apply (ι : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure ℚ_[p])
    (σ : Field.absoluteGaloisGroup ℚ_[p]) (x : AlgebraicClosure ℚ) :
    ι (restrictAlgEquivFromLocal ι σ x) =
      DFunLike.coe (F := AlgebraicClosure ℚ_[p] ≃ₐ[ℚ_[p]] AlgebraicClosure ℚ_[p]) σ (ι x) :=
  restrictAlgEquivAlongEmbedding_apply ι (σ.restrictScalars ℚ) x

end PrimeEmbedding

/-- The local mod-`M` Galois representation `G_{ℚ_p} →* GL₂(ℤ/Mℤ)` along `ι`. -/
@[expose]
def localGalRepGL (W : WeierstrassCurve ℚ) (M : ℕ)
    (b : Module.Basis (Fin 2) (ZMod M)
      (AddSubgroup.torsionBy (W ⁄ (AlgebraicClosure ℚ)).toAffine.Point (M : ℤ)))
    {p : ℕ} [Fact p.Prime] (ι : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure ℚ_[p]) :
    Field.absoluteGaloisGroup ℚ_[p] →* GL (Fin 2) (ZMod M) :=
  (galRepGL W M b).comp (restrictAlgEquivFromLocal ι)

@[simp]
lemma localGalRepGL_apply (W : WeierstrassCurve ℚ) (M : ℕ)
    (b : Module.Basis (Fin 2) (ZMod M)
      (AddSubgroup.torsionBy (W ⁄ (AlgebraicClosure ℚ)).toAffine.Point (M : ℤ)))
    {p : ℕ} [Fact p.Prime] (ι : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure ℚ_[p])
    (σ : Field.absoluteGaloisGroup ℚ_[p]) :
    localGalRepGL W M b ι σ = galRepGL W M b (restrictAlgEquivFromLocal ι σ) := (rfl)

lemma det_localGalRepGL_eq_localCyclotomicCharacter
    (W : WeierstrassCurve ℚ) [W.IsElliptic] {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime]
    (b : Module.Basis (Fin 2) (ZMod ℓ)
      (AddSubgroup.torsionBy (W ⁄ (AlgebraicClosure ℚ)).toAffine.Point (ℓ : ℤ)))
    (ι : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure ℚ_[p])
    (σ : Field.absoluteGaloisGroup ℚ_[p]) :
    (localGalRepGL W ℓ b ι σ).val.det =
      PadicInt.toZMod (TauCeti.localCyclotomicCharacter ℓ ℚ_[p] σ : ℤ_[ℓ]) := by
  have hℓ : ((ℓ : ℕ) : AlgebraicClosure ℚ) ≠ 0 := by simp [NeZero.ne ℓ]
  set ζ : AlgebraicClosure ℚ :=
    ((((TauCeti.Isogeny.weilPairing (W ⁄ (AlgebraicClosure ℚ)) ℓ hℓ (b 0) (b 1)).toMul :
      rootsOfUnity ℓ (AlgebraicClosure ℚ)) : (AlgebraicClosure ℚ)ˣ) : AlgebraicClosure ℚ)
  have hprim : IsPrimitiveRoot ζ ℓ :=
    isPrimitiveRoot_weilPairing_basis (W ⁄ (AlgebraicClosure ℚ)) ℓ hℓ b
  have hprim_p : IsPrimitiveRoot (ι ζ) ℓ := hprim.map_of_injective ι.injective
  have hpow_1 : (ι ζ) ^ (ℓ ^ 1) = 1 := by simpa using hprim_p.pow_eq_one
  have hspec := cyclotomicCharacter.spec ℓ σ.toRingEquiv (ι ζ) hpow_1
  have hweil := congrArg ι (det_galRepGL_weilPairing W ℓ b (restrictAlgEquivFromLocal ι σ))
  change ι (restrictAlgEquivFromLocal ι σ ζ) =
      ι (ζ ^ (localGalRepGL W ℓ b ι σ).val.det.val) at hweil
  simp only [restrictAlgEquivFromLocal_apply, map_pow] at hweil
  let u := (TauCeti.localCyclotomicCharacter ℓ ℚ_[p] σ : ℤ_[ℓ])
  have hval_mod : (u.toZModPow 1).val % ℓ = (PadicInt.toZMod u).val := by
    have hspec_u : u - (ZMod.cast (PadicInt.toZMod u) : ℤ_[ℓ]) ∈ IsLocalRing.maximalIdeal ℤ_[ℓ] :=
      PadicInt.toZMod_spec u
    have hker : u - (ZMod.cast (PadicInt.toZMod u) : ℤ_[ℓ]) ∈ RingHom.ker (PadicInt.toZModPow 1) := by
      rw [PadicInt.ker_toZModPow, pow_one, ← PadicInt.maximalIdeal_eq_span_p]
      exact hspec_u
    rw [RingHom.mem_ker, map_sub, sub_eq_zero] at hker
    have hcast : PadicInt.toZModPow 1 (((PadicInt.toZMod u).val : ℕ) : ℤ_[ℓ]) =
        (((PadicInt.toZMod u).val : ℕ) : ZMod (ℓ ^ 1)) := by
      rw [map_natCast]
    have hcast_z : (ZMod.cast (PadicInt.toZMod u) : ℤ_[ℓ]) =
        (((PadicInt.toZMod u).val : ℕ) : ℤ_[ℓ]) := by
      simpa using ZMod.cast_eq_val (R := ℤ_[ℓ]) (PadicInt.toZMod u)
    rw [hcast_z, hcast] at hker
    have heq_val := congrArg ZMod.val hker
    rw [ZMod.val_natCast_of_lt (by simpa using ZMod.val_lt (PadicInt.toZMod u))] at heq_val
    rw [heq_val, Nat.mod_eq_of_lt (ZMod.val_lt _)]
  have heq : (ι ζ) ^ (localGalRepGL W ℓ b ι σ).val.det.val =
      (ι ζ) ^ (PadicInt.toZMod u).val := by
    rw [← hweil]
    have hsp : DFunLike.coe (F := AlgebraicClosure ℚ_[p] ≃ₐ[ℚ_[p]] AlgebraicClosure ℚ_[p]) σ (ι ζ) =
        (ι ζ) ^ (u.toZModPow 1).val := by
      change σ.toEquiv (ι ζ) = _
      simpa [u, TauCeti.localCyclotomicCharacter_apply] using hspec
    rw [hsp]
    have hdiv := Nat.div_add_mod (u.toZModPow 1).val ℓ
    conv_lhs => rw [← hdiv, pow_add, pow_mul, hprim_p.pow_eq_one, one_pow, one_mul, hval_mod]
  have hmod : (localGalRepGL W ℓ b ι σ).val.det.val = (PadicInt.toZMod u).val :=
    hprim_p.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) heq
  rw [← ZMod.natCast_zmod_val (localGalRepGL W ℓ b ι σ).val.det,
    ← ZMod.natCast_zmod_val (PadicInt.toZMod u), hmod]

section PrimeEmbedding

variable {p : ℕ} [Fact p.Prime]

private lemma norm_le_one_of_isIntegral_int
    {z : AlgebraicClosure ℚ_[p]} (hz : IsIntegral ℤ z) : ‖z‖ ≤ 1 := by
  obtain ⟨P, hPm, hPz⟩ := hz
  by_contra hlt
  push Not at hlt
  have h1 : (1 : ℝ) < ‖z‖ := hlt
  have hdeg_pos : 0 < P.natDegree := by
    by_contra h0
    have h0' : P.natDegree = 0 := by omega
    rw [Polynomial.eq_one_of_monic_natDegree_zero hPm h0', Polynomial.eval₂_one] at hPz
    exact one_ne_zero hPz
  have hzn : z ^ P.natDegree = -∑ i ∈ Finset.range P.natDegree,
      ((P.coeff i : ℤ) : AlgebraicClosure ℚ_[p]) * z ^ i := by
    have hev : Polynomial.eval₂ (Int.castRingHom (AlgebraicClosure ℚ_[p])) z P = 0 := hPz
    rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ] at hev
    simp only [hPm.coeff_natDegree, Int.cast_one, one_mul, Int.coe_castRingHom] at hev
    exact eq_neg_of_add_eq_zero_right hev
  have hle_sum : ‖z ^ P.natDegree‖ ≤ ‖z‖ ^ (P.natDegree - 1) := by
    rw [hzn, norm_neg]
    have hterm : ∀ i ∈ Finset.range P.natDegree,
        ‖((P.coeff i : ℤ) : AlgebraicClosure ℚ_[p]) * z ^ i‖ ≤ ‖z‖ ^ (P.natDegree - 1) := by
      intro i hi
      rw [Finset.mem_range] at hi
      rw [norm_mul, norm_pow]
      have hc : ‖((P.coeff i : ℤ) : AlgebraicClosure ℚ_[p])‖ ≤ 1 := by
        change ‖algebraMap ℚ_[p] (PadicAlgCl p) (P.coeff i : ℚ_[p])‖ ≤ 1
        rw [PadicAlgCl.norm_extends]
        exact Padic.norm_int_le_one (P.coeff i)
      have hzpow : ‖z‖ ^ i ≤ ‖z‖ ^ (P.natDegree - 1) :=
        pow_le_pow_right₀ h1.le (Nat.le_pred_of_lt hi)
      calc ‖((P.coeff i : ℤ) : AlgebraicClosure ℚ_[p])‖ * ‖z‖ ^ i
          ≤ 1 * ‖z‖ ^ (P.natDegree - 1) :=
            mul_le_mul hc hzpow (pow_nonneg (norm_nonneg _) i) zero_le_one
        _ = ‖z‖ ^ (P.natDegree - 1) := one_mul _
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) hterm
  rw [norm_pow] at hle_sum
  have hlt_pow : ‖z‖ ^ (P.natDegree - 1) < ‖z‖ ^ P.natDegree :=
    pow_lt_pow_right₀ h1 (Nat.sub_lt hdeg_pos one_pos)
  linarith

/-- The height-one prime ideal of `𝓞 L` induced by an embedding
`ι : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure ℚ_[p]`, consisting of elements with `‖ι x‖ < 1`. -/
def primeOfLocalEmbedding
    (L : IntermediateField ℚ (AlgebraicClosure ℚ))
    (ι : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure ℚ_[p]) :
    HeightOneSpectrum (𝓞 L) where
  asIdeal :=
    { carrier := {x : 𝓞 L | ‖ι (x : AlgebraicClosure ℚ)‖ < 1}
      zero_mem' := by simp
      add_mem' := fun {a b} ha hb ↦ by
        change ‖ι ((a + b : 𝓞 L) : AlgebraicClosure ℚ)‖ < 1
        rw [show ι ((a + b : 𝓞 L) : AlgebraicClosure ℚ) =
            ι (a : AlgebraicClosure ℚ) + ι (b : AlgebraicClosure ℚ) by simp]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ha hb)
      smul_mem' := fun c {x} hx ↦ by
        change ‖ι ((c * x : 𝓞 L) : AlgebraicClosure ℚ)‖ < 1
        rw [show ι ((c * x : 𝓞 L) : AlgebraicClosure ℚ) =
            ι (c : AlgebraicClosure ℚ) * ι (x : AlgebraicClosure ℚ) by simp, norm_mul]
        have hc : ‖ι (c : AlgebraicClosure ℚ)‖ ≤ 1 := by
          have hint : IsIntegral ℤ (ι (c : AlgebraicClosure ℚ)) :=
            IsIntegral.map ((ι.comp L.val).restrictScalars ℤ)
              (NumberField.RingOfIntegers.isIntegral_coe c)
          exact norm_le_one_of_isIntegral_int hint
        calc ‖ι (c : AlgebraicClosure ℚ)‖ * ‖ι (x : AlgebraicClosure ℚ)‖
            ≤ 1 * ‖ι (x : AlgebraicClosure ℚ)‖ := mul_le_mul_of_nonneg_right hc (norm_nonneg _)
          _ < 1 := by simpa using hx }
  isPrime := by
    rw [Ideal.isPrime_iff]
    refine ⟨?_, ?_⟩
    · rw [Ideal.ne_top_iff_one]
      intro h1
      change ‖ι ((1 : 𝓞 L) : AlgebraicClosure ℚ)‖ < 1 at h1
      simp at h1
    · intro a b hab
      change ‖ι ((a * b : 𝓞 L) : AlgebraicClosure ℚ)‖ < 1 at hab
      rw [show ι ((a * b : 𝓞 L) : AlgebraicClosure ℚ) =
          ι (a : AlgebraicClosure ℚ) * ι (b : AlgebraicClosure ℚ) by simp, norm_mul] at hab
      by_contra hboth
      push Not at hboth
      have ha : 1 ≤ ‖ι (a : AlgebraicClosure ℚ)‖ := not_lt.mp hboth.1
      have hb : 1 ≤ ‖ι (b : AlgebraicClosure ℚ)‖ := not_lt.mp hboth.2
      have hmul := one_le_mul_of_one_le_of_one_le ha hb
      linarith
  ne_bot := by
    intro hbot
    have hp_mem : (p : 𝓞 L) ∈ ({x : 𝓞 L | ‖ι (x : AlgebraicClosure ℚ)‖ < 1} : Set (𝓞 L)) := by
      change ‖ι (((p : 𝓞 L) : L) : AlgebraicClosure ℚ)‖ < 1
      rw [show ι (((p : 𝓞 L) : L) : AlgebraicClosure ℚ) =
          algebraMap ℚ_[p] (PadicAlgCl p) (p : ℚ_[p]) by simp,
        PadicAlgCl.norm_extends, Padic.norm_p]
      exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
    have hp0 : (p : 𝓞 L) = 0 := by
      have : (p : 𝓞 L) ∈ (⊥ : Ideal (𝓞 L)) := hbot ▸ hp_mem
      simpa using this
    exact (Fact.out : p.Prime).ne_zero (by simpa using congrArg (fun x : 𝓞 L ↦ (x : L)) hp0)

lemma primeOfLocalEmbedding_liesOver_span
    (L : IntermediateField ℚ (AlgebraicClosure ℚ))
    (ι : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure ℚ_[p]) :
    (primeOfLocalEmbedding L ι).asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := by
  rw [Ideal.liesOver_iff, Ideal.under_def]
  ext n
  rw [Ideal.mem_comap, Ideal.mem_span_singleton]
  have hnorm : ‖ι ((n : ℤ) : AlgebraicClosure ℚ)‖ = ‖(n : ℚ_[p])‖ := by
    have hq : ι ((n : ℤ) : AlgebraicClosure ℚ) = algebraMap ℚ_[p] (PadicAlgCl p) (n : ℚ_[p]) := by
      simp
    rw [hq, PadicAlgCl.norm_extends]
  have hmem : (algebraMap ℤ (𝓞 L)) n ∈ (primeOfLocalEmbedding L ι).asIdeal ↔
      ‖ι ((n : ℤ) : AlgebraicClosure ℚ)‖ < 1 := by
    change ‖ι (((n : 𝓞 L) : L) : AlgebraicClosure ℚ)‖ < 1 ↔ _
    simp
  rw [hmem, hnorm, show ‖(n : ℚ_[p])‖ = ‖(n : ℤ_[p])‖ from rfl, PadicInt.norm_int_lt_one_iff_dvd]

end PrimeEmbedding

private lemma exists_int_frac_of_valuation_le_one {L : Type*} [Field L] [NumberField L]
    (Q : HeightOneSpectrum (𝓞 L)) {z : L} (hz : Q.valuation L z ≤ 1) :
    ∃ a b : 𝓞 L, b ∉ Q.asIdeal ∧ Q.valuation L (algebraMap (𝓞 L) L b) = 1 ∧
      z * algebraMap (𝓞 L) L b = algebraMap (𝓞 L) L a := by
  have hz' : ∀ u : HeightOneSpectrum (𝓞 L), u.asIdeal ∣ Q.asIdeal → u.valuation L z ≤ 1 := by
    intro u hu
    have huQ : u = Q := HeightOneSpectrum.ext
      ((Q.isMaximal.eq_of_le u.isPrime.ne_top (Ideal.le_of_dvd hu)).symm)
    subst huQ; exact hz
  obtain ⟨a, b, hb1, hab⟩ :=
    Ideal.exists_algebraMap_eq_mul_and_sub_one_mem_of_valuation_le_one Q.asIdeal hz'
  have hb_not : b ∉ Q.asIdeal := fun hmem ↦ Q.isPrime.ne_top
    (Ideal.eq_top_of_isUnit_mem Q.asIdeal (by simpa using Q.asIdeal.sub_mem hmem hb1) isUnit_one)
  have hval_b : Q.valuation L (algebraMap (𝓞 L) L b) = 1 := by
    rw [Q.valuation_of_algebraMap, HeightOneSpectrum.intValuation_eq_one_iff]; exact hb_not
  exact ⟨a, b, hb_not, hval_b, (mul_comm z _).trans hab.symm⟩

private lemma localDivField_normal_finiteDimensional
    (W : WeierstrassCurve ℚ) [W.IsElliptic] (M : ℕ) [NeZero M]
    {p : ℕ} [Fact p.Prime] (ι : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure ℚ_[p]) :
    let L := divisionField W M
    let φ : L →ₐ[ℚ] AlgebraicClosure ℚ_[p] := ι.comp L.val
    let L_loc : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p]) :=
      IntermediateField.adjoin ℚ_[p] (Set.range φ)
    FiniteDimensional ℚ_[p] L_loc ∧ Normal ℚ_[p] L_loc := by
  intro L φ L_loc
  let bL := Module.Basis.ofVectorSpace ℚ L
  let idx := Module.Basis.ofVectorSpaceIndex ℚ L
  have : Finite idx := Finite.of_fintype idx
  have hL_loc_gen : L_loc = IntermediateField.adjoin ℚ_[p] (Set.range fun i : idx ↦ φ (bL i)) := by
    apply le_antisymm
    · rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨x, rfl⟩
      rw [← bL.sum_repr x, map_sum]
      refine sum_mem fun i _ ↦ ?_
      rw [Algebra.smul_def, map_mul, show φ (algebraMap ℚ L (bL.repr x i)) =
          algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p]) (bL.repr x i : ℚ_[p]) by simp]
      exact mul_mem (IntermediateField.algebraMap_mem _ _)
        (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)
    · rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      exact IntermediateField.subset_adjoin _ _ ⟨bL i, rfl⟩
  have hfin : FiniteDimensional ℚ_[p] L_loc := by
    rw [hL_loc_gen]
    have : Finite (Set.range fun i : idx ↦ φ (bL i)) := (Set.finite_range _).to_subtype
    exact IntermediateField.finiteDimensional_adjoin fun z _ ↦ Algebra.IsIntegral.isIntegral z
  have hL_loc_inv : ∀ τ : AlgebraicClosure ℚ_[p] ≃ₐ[ℚ_[p]] AlgebraicClosure ℚ_[p],
      ∀ y ∈ L_loc, τ y ∈ L_loc := by
    intro τ y hy
    induction hy using IntermediateField.adjoin_induction with
    | mem z hz =>
      obtain ⟨x, rfl⟩ := hz
      have hτx : restrictAlgEquivFromLocal ι τ (x : AlgebraicClosure ℚ) ∈ L :=
        divisionField_algHom_mem W M (restrictAlgEquivFromLocal ι τ).toAlgHom x.2
      have heq : τ (φ x) = φ ⟨restrictAlgEquivFromLocal ι τ (x : AlgebraicClosure ℚ), hτx⟩ :=
        (restrictAlgEquivFromLocal_apply ι τ (x : AlgebraicClosure ℚ)).symm
      rw [heq]
      exact IntermediateField.subset_adjoin _ _ ⟨_, rfl⟩
    | algebraMap c => simp
    | add _ _ _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | mul _ _ _ _ ha hb => rw [map_mul]; exact mul_mem ha hb
    | inv _ _ ha => rw [map_inv₀]; exact inv_mem ha
  exact ⟨hfin, normal_intermediateField_of_aut_invariant L_loc hL_loc_inv⟩

lemma exists_algHom_algClosed_inducing_primeOver
    (L : IntermediateField ℚ (AlgebraicClosure ℚ)) [FiniteDimensional ℚ L] [IsGalois ℚ L]
    {p : ℕ} [Fact p.Prime] (Q : HeightOneSpectrum (𝓞 L))
    [Q.asIdeal.LiesOver (Ideal.span {(p : ℤ)})] :
    ∃ ι : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure ℚ_[p],
      primeOfLocalEmbedding L ι = Q := by
  let ι₀ : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure ℚ_[p] := IsAlgClosed.lift
  let Q₀ := primeOfLocalEmbedding L ι₀
  have : NumberField L := ⟨⟩
  have : Q₀.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := primeOfLocalEmbedding_liesOver_span L ι₀
  have : IsGaloisGroup (L ≃ₐ[ℚ] L) ℤ (𝓞 L) :=
    IsGaloisGroup.of_isIntegralClosure (L ≃ₐ[ℚ] L) ℤ (𝓞 L) ℚ L
  obtain ⟨g, hg⟩ := Ideal.exists_smul_eq_of_isGaloisGroup
    (Ideal.span {(p : ℤ)}) Q₀.asIdeal Q.asIdeal (L ≃ₐ[ℚ] L)
  have : Normal ℚ (AlgebraicClosure ℚ) := normal_of_isAlgClosed
  let g_alg : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ := g.liftNormal (AlgebraicClosure ℚ)
  refine ⟨ι₀.comp g_alg.symm.toAlgHom, HeightOneSpectrum.ext ?_⟩
  rw [← hg]
  ext x
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
  change ‖ι₀ (g_alg.symm (x : AlgebraicClosure ℚ))‖ < 1 ↔
    ‖ι₀ ((g⁻¹ • x : 𝓞 L) : AlgebraicClosure ℚ)‖ < 1
  have hcomm : g_alg.symm (x : AlgebraicClosure ℚ) = ((g⁻¹ • x : 𝓞 L) : AlgebraicClosure ℚ) := by
    have hg1 : g_alg ((g⁻¹ • x : 𝓞 L) : AlgebraicClosure ℚ) = (x : AlgebraicClosure ℚ) := by
      have hmem := AlgEquiv.liftNormal_commutes g (AlgebraicClosure ℚ) (g⁻¹ • x : L)
      simpa [g_alg, NumberField.algebraMap_smul_eq_apply] using hmem
    exact (g_alg.symm_apply_eq).mpr hg1.symm
  rw [hcomm]

lemma exists_mem_inertiaSubgroup_restrictToDivisionField_eq
    (W : WeierstrassCurve ℚ) [W.IsElliptic] (M : ℕ) [NeZero M]
    {p : ℕ} [Fact p.Prime] (ι : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure ℚ_[p])
    {τ : divisionField W M ≃ₐ[ℚ] divisionField W M}
    (hτ : τ ∈ (primeOfLocalEmbedding (divisionField W M) ι).asIdeal.inertia
      (divisionField W M ≃ₐ[ℚ] divisionField W M)) :
    ∃ σ ∈ TauCeti.inertiaSubgroup ℚ_[p],
      restrictToDivisionField W M (restrictAlgEquivFromLocal ι σ) = τ := by
  let L := divisionField W M
  let Q := primeOfLocalEmbedding L ι
  let φ : L →ₐ[ℚ] AlgebraicClosure ℚ_[p] := ι.comp L.val
  let K_sub : IntermediateField ℚ (AlgebraicClosure ℚ_[p]) := φ.fieldRange
  let e : L ≃ₐ[ℚ] K_sub := AlgEquiv.ofInjectiveField φ
  have hK_fin : FiniteDimensional ℚ K_sub := Module.Finite.equiv e.toLinearEquiv
  have hK_norm : Normal ℚ K_sub := e.transfer_normal.mp inferInstance
  have hK_gal : IsGalois ℚ K_sub :=
    { to_isSeparable := Algebra.IsAlgebraic.isSeparable_of_perfectField
      to_normal := hK_norm }
  have hval_le_iff : ∀ z : L, ‖φ z‖ ≤ 1 ↔ Q.valuation L z ≤ 1 := by
    have hval_lt : ∀ w : L, Q.valuation L w < 1 → ‖φ w‖ < 1 := by
      intro w hw
      obtain ⟨a, b, hb_not, hval_b, hab⟩ := exists_int_frac_of_valuation_le_one Q hw.le
      have ha_mem : a ∈ Q.asIdeal := by
        by_contra ha_not
        have hval_a : Q.valuation L (algebraMap (𝓞 L) L a) = 1 := by
          rw [Q.valuation_of_algebraMap, HeightOneSpectrum.intValuation_eq_one_iff]; exact ha_not
        have heq := congrArg (Q.valuation L) hab
        rw [map_mul, hval_b, mul_one, hval_a] at heq
        exact hw.ne heq
      have hnb : ‖φ (algebraMap (𝓞 L) L b)‖ = 1 := le_antisymm
        (norm_le_one_of_isIntegral_int
          (IsIntegral.map (φ.restrictScalars ℤ) (NumberField.RingOfIntegers.isIntegral_coe b)))
        (by by_contra hlt; push Not at hlt; exact hb_not hlt)
      have hna : ‖φ (algebraMap (𝓞 L) L a)‖ < 1 := ha_mem
      have hmul : ‖φ w‖ * ‖φ (algebraMap (𝓞 L) L b)‖ = ‖φ (algebraMap (𝓞 L) L a)‖ := by
        rw [← norm_mul, ← map_mul, hab]
      rw [hnb, mul_one] at hmul
      exact hmul.symm ▸ hna
    intro z
    constructor
    · intro hz
      by_contra hgt; push Not at hgt
      have hz0 : z ≠ 0 := fun h0 ↦ by rw [h0, map_zero] at hgt; exact not_lt_of_ge zero_le_one hgt
      have hnorm_inv : ‖φ z⁻¹‖ < 1 := hval_lt z⁻¹ (by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hgt)
      rw [map_inv₀, norm_inv] at hnorm_inv
      have hpos : 0 < ‖φ z‖ := norm_pos_iff.mpr ((map_ne_zero_iff φ φ.injective).mpr hz0)
      linarith [(inv_lt_one₀ hpos).mp hnorm_inv]
    · intro hz
      obtain ⟨a, b, hb_not, _, hab⟩ := exists_int_frac_of_valuation_le_one Q hz
      have hnb : ‖φ (algebraMap (𝓞 L) L b)‖ = 1 := le_antisymm
        (norm_le_one_of_isIntegral_int
          (IsIntegral.map (φ.restrictScalars ℤ) (NumberField.RingOfIntegers.isIntegral_coe b)))
        (by by_contra hlt; push Not at hlt; exact hb_not hlt)
      have hna : ‖φ (algebraMap (𝓞 L) L a)‖ ≤ 1 := norm_le_one_of_isIntegral_int
        (IsIntegral.map (φ.restrictScalars ℤ) (NumberField.RingOfIntegers.isIntegral_coe a))
      have hmul : ‖φ z‖ * ‖φ (algebraMap (𝓞 L) L b)‖ = ‖φ (algebraMap (𝓞 L) L a)‖ := by
        rw [← norm_mul, ← map_mul, hab]
      rw [hnb, mul_one] at hmul
      exact hmul.symm ▸ hna
  have hτ_val_le : ∀ ρ ∈ Q.asIdeal.inertia (L ≃ₐ[ℚ] L), ∀ z : L,
      Q.valuation L z ≤ 1 → Q.valuation L (ρ z) ≤ 1 := by
    intro ρ hρ z hz
    have hstab : ρ • Q.asIdeal = Q.asIdeal :=
      MulAction.mem_stabilizer_iff.mp (Ideal.inertia_le_stabilizer Q.asIdeal hρ)
    obtain ⟨a, b, hb_not, _, hab⟩ := exists_int_frac_of_valuation_le_one Q hz
    have hρb_not : ρ • b ∉ Q.asIdeal := fun hmem ↦ hb_not <| by
      have hsmul := Ideal.smul_mem_pointwise_smul ρ⁻¹ (ρ • b) Q.asIdeal hmem
      have hinv : ρ⁻¹ • Q.asIdeal = Q.asIdeal := by conv_lhs => rw [← hstab, inv_smul_smul]
      rwa [inv_smul_smul, hinv] at hsmul
    have hval_b : Q.valuation L (algebraMap (𝓞 L) L (ρ • b)) = 1 := by
      rw [Q.valuation_of_algebraMap, HeightOneSpectrum.intValuation_eq_one_iff]; exact hρb_not
    have hb0 : algebraMap (𝓞 L) L (ρ • b) ≠ 0 := fun h0 ↦ by
      rw [h0, map_zero] at hval_b; exact zero_ne_one hval_b
    have hρeq : ρ z = algebraMap (𝓞 L) L (ρ • a) / algebraMap (𝓞 L) L (ρ • b) := by
      have h1 := congrArg ρ hab
      simp only [map_mul, ← NumberField.algebraMap_smul_eq_apply] at h1
      exact (eq_div_iff hb0).mpr h1
    rw [hρeq, map_div₀, hval_b, div_one, Q.valuation_of_algebraMap]
    exact HeightOneSpectrum.intValuation_le_one Q _
  have hnorm_τ_iff : ∀ z : L, ‖φ (τ z)‖ ≤ 1 ↔ ‖φ z‖ ≤ 1 := by
    intro z
    rw [hval_le_iff, hval_le_iff]
    refine ⟨fun hz ↦ ?_, hτ_val_le τ hτ z⟩
    simpa using hτ_val_le τ⁻¹ ((Q.asIdeal.inertia (L ≃ₐ[ℚ] L)).inv_mem hτ) (τ z) hz
  have hnorm_lt_imp : ∀ z : L, ‖φ (τ z)‖ < ‖φ z‖ → False := by
    intro z hlt
    by_cases hz0 : z = 0
    · simp [hz0] at hlt
    have hτz0 : τ z ≠ 0 := fun h0 ↦ hz0 (τ.injective (h0.trans (map_zero τ).symm))
    have hpos1 : 0 < ‖φ (τ z)‖ := norm_pos_iff.mpr ((map_ne_zero_iff φ φ.injective).mpr hτz0)
    have hpos2 : 0 < ‖φ z‖ := norm_pos_iff.mpr ((map_ne_zero_iff φ φ.injective).mpr hz0)
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
    have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos hp1
    have hlog_lt : Real.log ‖φ (τ z)‖ / Real.log (p : ℝ) < Real.log ‖φ z‖ / Real.log (p : ℝ) :=
      div_lt_div_of_pos_right (Real.log_lt_log hpos1 hlt) hlogp
    obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn hlog_lt
    have hr1' : ‖φ (τ z)‖ < (p : ℝ) ^ (r : ℝ) := by
      have h1 : Real.log ‖φ (τ z)‖ < Real.log (p : ℝ) * (r : ℝ) := by
        simpa [mul_comm] using (div_lt_iff₀ hlogp).mp hr1
      have h1e := Real.exp_lt_exp.mpr h1
      rwa [Real.exp_log hpos1, ← Real.rpow_def_of_pos (zero_lt_one.trans hp1)] at h1e
    have hr2' : (p : ℝ) ^ (r : ℝ) < ‖φ z‖ := by
      have h2 : Real.log (p : ℝ) * (r : ℝ) < Real.log ‖φ z‖ := by
        simpa [mul_comm] using (lt_div_iff₀ hlogp).mp hr2
      have h2e := Real.exp_lt_exp.mpr h2
      rwa [Real.exp_log hpos2, ← Real.rpow_def_of_pos (zero_lt_one.trans hp1)] at h2e
    let k : ℕ := r.den
    let m : ℤ := r.num
    have hk : 0 < k := r.pos
    have hpk : ‖φ (τ z)‖ ^ k < (p : ℝ) ^ (m : ℝ) ∧ (p : ℝ) ^ (m : ℝ) < ‖φ z‖ ^ k := by
      have hr_eq : (k : ℝ) * (r : ℝ) = (m : ℝ) := by
        have hk0 : (r.den : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
        rw [Rat.cast_def]
        exact mul_div_cancel₀ _ hk0
      constructor
      · calc ‖φ (τ z)‖ ^ k = ‖φ (τ z)‖ ^ (k : ℝ) := (Real.rpow_natCast _ k).symm
          _ < ((p : ℝ) ^ (r : ℝ)) ^ (k : ℝ) := Real.rpow_lt_rpow hpos1.le hr1' (by exact_mod_cast hk)
          _ = (p : ℝ) ^ ((r : ℝ) * (k : ℝ)) := (Real.rpow_mul (zero_lt_one.trans hp1).le _ _).symm
          _ = (p : ℝ) ^ (m : ℝ) := by rw [mul_comm, hr_eq]
      · calc (p : ℝ) ^ (m : ℝ) = (p : ℝ) ^ ((r : ℝ) * (k : ℝ)) := by rw [mul_comm, hr_eq]
          _ = ((p : ℝ) ^ (r : ℝ)) ^ (k : ℝ) := Real.rpow_mul (zero_lt_one.trans hp1).le _ _
          _ < ‖φ z‖ ^ (k : ℝ) := Real.rpow_lt_rpow
            (Real.rpow_pos_of_pos (zero_lt_one.trans hp1) (r : ℝ)).le hr2' (by exact_mod_cast hk)
          _ = ‖φ z‖ ^ k := Real.rpow_natCast _ k
    have hnp : ‖φ ((p : L) ^ m)‖ = ((p : ℝ) ^ (m : ℤ))⁻¹ := by
      have hp_eq : φ (p : L) = algebraMap ℚ_[p] (PadicAlgCl p) (p : ℚ_[p]) := by simp
      rw [map_zpow₀, norm_zpow, hp_eq, PadicAlgCl.norm_extends, Padic.norm_p, inv_zpow]
    let y : L := z ^ k * (p : L) ^ m
    have hy1 : ‖φ (τ y)‖ ≤ 1 := by
      have hτy : φ (τ y) = φ (τ z) ^ k * φ ((p : L) ^ m) := by
        simp [y, map_mul, map_pow]
      rw [hτy, norm_mul, norm_pow, hnp]
      have heq_p : (p : ℝ) ^ (m : ℝ) = (p : ℝ) ^ (m : ℤ) := Real.rpow_intCast _ _
      rw [heq_p] at hpk
      exact ((mul_inv_lt_iff₀ (zpow_pos (zero_lt_one.trans hp1) _)).mpr (by simpa using hpk.1)).le
    have hy2 : 1 < ‖φ y‖ := by
      have heq_p : (p : ℝ) ^ (m : ℝ) = (p : ℝ) ^ (m : ℤ) := Real.rpow_intCast _ _
      rw [heq_p] at hpk
      simp only [y, map_mul, map_pow, norm_mul, norm_pow, hnp]
      rw [lt_mul_inv_iff₀ (zpow_pos (zero_lt_one.trans hp1) _), one_mul]
      exact hpk.2
    exact absurd ((hnorm_τ_iff y).mp hy1) (not_le_of_gt hy2)
  have hnorm_φτ : ∀ z : L, ‖φ (τ z)‖ = ‖φ z‖ := by
    intro z
    rcases lt_trichotomy ‖φ (τ z)‖ ‖φ z‖ with hlt | heq | hgt
    · exact absurd hlt (hnorm_lt_imp z)
    · exact heq
    · by_cases hz0 : z = 0
      · simp [hz0] at hgt
      have hlt_inv : ‖φ (τ z⁻¹)‖ < ‖φ z⁻¹‖ := by
        rw [show φ (τ z⁻¹) = (φ (τ z))⁻¹ by simp, show φ z⁻¹ = (φ z)⁻¹ by simp,
          norm_inv, norm_inv]
        exact inv_strictAnti₀ (norm_pos_iff.mpr ((map_ne_zero_iff φ φ.injective).mpr hz0)) hgt
      exact absurd hlt_inv (hnorm_lt_imp z⁻¹)
  let ψ : K_sub →ₐ[ℚ] AlgebraicClosure ℚ_[p] := φ.comp (τ.toAlgHom.comp e.symm.toAlgHom)
  have hψ : ∀ x : K_sub, ‖ψ x‖ = ‖(x : AlgebraicClosure ℚ_[p])‖ := by
    intro x
    change ‖φ (τ (e.symm x))‖ = ‖(x : AlgebraicClosure ℚ_[p])‖
    rw [hnorm_φτ]
    have hx_eq : φ (e.symm x) = (x : AlgebraicClosure ℚ_[p]) :=
      congrArg (fun z : K_sub ↦ (z : AlgebraicClosure ℚ_[p])) (e.apply_symm_apply x)
    rw [hx_eq]
  obtain ⟨σ₀, hσ₀⟩ := TauCeti.exists_algEquiv_apply_eq_of_norm_apply_eq p K_sub ψ hψ
  have hσ₀_φ : ∀ z : L, σ₀ (φ z) = φ (τ z) := by
    intro z
    have h1 := hσ₀ (e z)
    change σ₀ (φ z) = φ (τ (e.symm (e z))) at h1
    rw [e.symm_apply_apply] at h1
    exact h1
  let L_loc : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p]) :=
    IntermediateField.adjoin ℚ_[p] (Set.range φ)
  have hK_range : (K_sub : Set (AlgebraicClosure ℚ_[p])) = Set.range φ := by
    ext z; simp [K_sub]
  obtain ⟨hfin, hnorm⟩ := localDivField_normal_finiteDimensional W M ι
  have := hfin
  have := hnorm
  have : IsGalois ℚ_[p] L_loc :=
    { to_isSeparable := Algebra.IsAlgebraic.isSeparable_of_perfectField
      to_normal := hnorm }
  let := TauCeti.algebraicExtensionNormedField ℚ_[p] L_loc
  let := TauCeti.algebraicExtensionValuativeRel ℚ_[p] L_loc
  let := TauCeti.algebraicExtensionNormedFieldTopology ℚ_[p] L_loc
  have := TauCeti.algebraicExtension_valuativeExtension ℚ_[p] L_loc
  have := TauCeti.finiteExtension_isNonarchimedeanLocalField ℚ_[p] L_loc
  have hnorm_eq : ∀ y : L_loc, ‖y‖ = ‖(y : AlgebraicClosure ℚ_[p])‖ := by
    let absL : AbsoluteValue L_loc ℝ :=
      { toFun := fun y ↦ ‖(y : AlgebraicClosure ℚ_[p])‖
        map_mul' := fun a b ↦ by simp [norm_mul]
        nonneg' := fun _ ↦ norm_nonneg _
        eq_zero' := fun a ↦ by simp
        add_le' := fun a b ↦ by simpa using norm_add_le (a : AlgebraicClosure ℚ_[p]) b }
    have hext : ∀ c : ℚ_[p], absL (algebraMap ℚ_[p] L_loc c) =
        TauCeti.normalizedAbsoluteValue ℚ_[p] c := by
      intro c
      have h1 : absL (algebraMap ℚ_[p] L_loc c) = ‖algebraMap ℚ_[p] (PadicAlgCl p) c‖ := rfl
      rw [h1, PadicAlgCl.norm_extends]
      exact (congrArg NNReal.toReal (Padic.normalizedAbsoluteValue_eq_nnnorm p c)).symm
    intro y
    exact (TauCeti.algebraicExtensionNormedField_norm_unique (K := ℚ_[p]) (M := L_loc) hext y).symm
  have hram₀ : σ₀.restrictNormal L_loc ∈
      TauCeti.LocalFieldsRamification.lowerRamificationGroup ℚ_[p] L_loc 0 := by
    rw [TauCeti.LocalFieldsRamification.mem_lowerRamificationGroup_iff]
    intro y
    simp only [zero_add, Int.toNat_one, pow_one]
    refine (ValuativeRel.valuation L_loc).mem_maximalIdeal_iff.mpr ?_
    have hvle : ¬ (1 : L_loc) ≤ᵥ ((σ₀.restrictNormal L_loc • y - y : 𝒪[L_loc]) : L_loc) := by
      rw [TauCeti.vle_iff_algebraicExtensionNormedField_norm_le ℚ_[p], norm_one, not_le, hnorm_eq]
      have hy_mem : ((y : L_loc) : AlgebraicClosure ℚ_[p]) ∈
          IntermediateField.adjoin ℚ_[p] (K_sub : Set (AlgebraicClosure ℚ_[p])) := by
        rw [hK_range]; exact (y : L_loc).2
      obtain ⟨y₀, hy₀, hy_dist⟩ :=
        TauCeti.exists_mem_norm_sub_lt_of_mem_adjoin p K_sub hy_mem zero_lt_one
      obtain ⟨z, hz_eq⟩ := AlgHom.mem_fieldRange.mp hy₀
      have hy_norm : ‖((y : L_loc) : AlgebraicClosure ℚ_[p])‖ ≤ 1 := by
        rw [← hnorm_eq]
        have hy_int := (Valuation.mem_integer_iff _ _).mp y.2
        rw [← map_one (ValuativeRel.valuation L_loc),
          ← (ValuativeRel.valuation L_loc).vle_iff_le,
          TauCeti.vle_iff_algebraicExtensionNormedField_norm_le ℚ_[p], norm_one] at hy_int
        exact hy_int
      have hz_norm : ‖φ z‖ ≤ 1 := by
        rw [hz_eq]
        have heq : y₀ = (y₀ - ((y : L_loc) : AlgebraicClosure ℚ_[p])) +
            ((y : L_loc) : AlgebraicClosure ℚ_[p]) := by ring
        rw [heq]
        refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ hy_norm)
        rw [norm_sub_rev]; exact hy_dist.le
      have hz_val : Q.valuation L z ≤ 1 := (hval_le_iff z).mp hz_norm
      obtain ⟨a, b, hb_not, hval_b, hab⟩ := exists_int_frac_of_valuation_le_one Q hz_val
      have hstab : τ • Q.asIdeal = Q.asIdeal :=
        MulAction.mem_stabilizer_iff.mp (Ideal.inertia_le_stabilizer Q.asIdeal hτ)
      have hτb_not : τ • b ∉ Q.asIdeal := fun hmem ↦ hb_not <| by
        have hsmul := Ideal.smul_mem_pointwise_smul τ⁻¹ (τ • b) Q.asIdeal hmem
        have hinv : τ⁻¹ • Q.asIdeal = Q.asIdeal := by conv_lhs => rw [← hstab, inv_smul_smul]
        rwa [inv_smul_smul, hinv] at hsmul
      have hval_τb : Q.valuation L (algebraMap (𝓞 L) L (τ • b)) = 1 := by
        rw [Q.valuation_of_algebraMap, HeightOneSpectrum.intValuation_eq_one_iff]; exact hτb_not
      have hb0 : algebraMap (𝓞 L) L b ≠ 0 := fun h0 ↦ by
        rw [h0, map_zero] at hval_b; exact zero_ne_one hval_b
      have hτb0 : algebraMap (𝓞 L) L (τ • b) ≠ 0 := fun h0 ↦ by
        rw [h0, map_zero] at hval_τb; exact zero_ne_one hval_τb
      have hnum_mem : τ • a * b - a * (τ • b) ∈ Q.asIdeal := by
        have h1 := Q.asIdeal.mul_mem_right b ((Ideal.mem_inertia.mp hτ) a)
        have h2 := Q.asIdeal.mul_mem_left a ((Ideal.mem_inertia.mp hτ) b)
        have heq : (τ • a - a) * b - a * (τ • b - b) = τ • a * b - a * (τ • b) := by ring
        exact heq ▸ Q.asIdeal.sub_mem h1 h2
      have hval_diff : Q.valuation L (τ z - z) < 1 := by
        have hz_eq' : z = algebraMap (𝓞 L) L a / algebraMap (𝓞 L) L b := (eq_div_iff hb0).mpr hab
        have hτz_eq : τ z = algebraMap (𝓞 L) L (τ • a) / algebraMap (𝓞 L) L (τ • b) := by
          rw [hz_eq', map_div₀, NumberField.algebraMap_smul_eq_apply,
            NumberField.algebraMap_smul_eq_apply]
        have hdiff_eq : τ z - z = algebraMap (𝓞 L) L (τ • a * b - a * (τ • b)) /
            (algebraMap (𝓞 L) L (τ • b) * algebraMap (𝓞 L) L b) := by
          rw [hτz_eq, hz_eq', div_sub_div _ _ hτb0 hb0, map_sub, map_mul, map_mul]; ring
        rw [hdiff_eq, map_div₀, map_mul, hval_τb, hval_b, mul_one, div_one,
          Q.valuation_of_algebraMap]
        exact (Q.intValuation_lt_one_iff_mem _).mpr hnum_mem
      have hnorm_τz : ‖σ₀ (φ z) - φ z‖ < 1 := by
        rw [hσ₀_φ z, ← map_sub]
        by_contra hge
        push Not at hge
        have hne : τ z - z ≠ 0 := fun h0 ↦ by rw [h0, map_zero, norm_zero] at hge; linarith
        have hinv_le : ‖φ (τ z - z)⁻¹‖ ≤ 1 := by
          rw [map_inv₀, norm_inv]
          exact inv_le_one_of_one_le₀ hge
        have hval_inv := (hval_le_iff (τ z - z)⁻¹).mp hinv_le
        rw [map_inv₀] at hval_inv
        have hval_ne : Q.valuation L (τ z - z) ≠ 0 := (Q.valuation L).zero_iff.not.mpr hne
        have h1 := mul_le_mul_of_nonneg_left hval_inv (zero_le (a := Q.valuation L (τ z - z)))
        rw [mul_inv_cancel₀ hval_ne, mul_one] at h1
        exact not_le_of_gt hval_diff h1
      have hσ_sub : ((σ₀.restrictNormal L_loc • y - y : 𝒪[L_loc]) : AlgebraicClosure ℚ_[p]) =
          σ₀ ((y : L_loc) : AlgebraicClosure ℚ_[p]) - ((y : L_loc) : AlgebraicClosure ℚ_[p]) := by
        simp only [AddSubgroupClass.coe_sub, AlgEquiv.coe_smul_integerRing]
        have h1 : (((σ₀.restrictNormal L_loc) (y : L_loc) : L_loc) : AlgebraicClosure ℚ_[p]) =
            σ₀ ((y : L_loc) : AlgebraicClosure ℚ_[p]) :=
          AlgEquiv.restrictNormal_commutes σ₀ L_loc (y : L_loc)
        rw [h1]
      rw [hσ_sub]
      have hdecomp : σ₀ ((y : L_loc) : AlgebraicClosure ℚ_[p]) - ((y : L_loc) : AlgebraicClosure ℚ_[p]) =
          (σ₀ (((y : L_loc) : AlgebraicClosure ℚ_[p]) - φ z) + (σ₀ (φ z) - φ z)) +
            (φ z - ((y : L_loc) : AlgebraicClosure ℚ_[p])) := by
        rw [map_sub]; ring
      rw [hdecomp]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
      · refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ hnorm_τz)
        rw [σ₀.norm_apply]
        simpa [hz_eq] using hy_dist
      · rw [norm_sub_rev, hz_eq]; exact hy_dist
    rw [← not_le]
    intro hle
    apply hvle
    rwa [(ValuativeRel.valuation L_loc).vle_iff_le, map_one]
  obtain ⟨σ, hσ_mem, hσ_res⟩ := TauCeti.exists_mem_inertiaSubgroup_restrictNormal_eq L_loc hram₀
  refine ⟨σ, hσ_mem, ?_⟩
  ext x
  apply ι.injective
  have hc : ((restrictToDivisionField W M (restrictAlgEquivFromLocal ι σ) x : L) :
      AlgebraicClosure ℚ) =
      restrictAlgEquivFromLocal ι σ (x : AlgebraicClosure ℚ) :=
    AlgEquiv.restrictNormal_commutes (restrictAlgEquivFromLocal ι σ) L x
  change ι ((restrictToDivisionField W M (restrictAlgEquivFromLocal ι σ) x : L) :
      AlgebraicClosure ℚ) = ι ((τ x : L) : AlgebraicClosure ℚ)
  rw [hc, restrictAlgEquivFromLocal_apply]
  have hloc : DFunLike.coe (F := AlgebraicClosure ℚ_[p] ≃ₐ[ℚ_[p]] AlgebraicClosure ℚ_[p]) σ (φ x) =
      σ₀ (φ x) := by
    let σ' : AlgebraicClosure ℚ_[p] ≃ₐ[ℚ_[p]] AlgebraicClosure ℚ_[p] := σ
    let z : L_loc := ⟨φ x, IntermediateField.subset_adjoin _ _ ⟨x, rfl⟩⟩
    have hz1 := AlgEquiv.restrictNormal_commutes σ' L_loc z
    have hz2 := AlgEquiv.restrictNormal_commutes σ₀ L_loc z
    have hzr : σ'.restrictNormal L_loc z = σ₀.restrictNormal L_loc z :=
      congrArg (fun f : L_loc ≃ₐ[ℚ_[p]] L_loc ↦ f z) hσ_res
    calc σ' (φ x) = ((σ'.restrictNormal L_loc z : L_loc) : AlgebraicClosure ℚ_[p]) := hz1.symm
      _ = ((σ₀.restrictNormal L_loc z : L_loc) : AlgebraicClosure ℚ_[p]) := congrArg _ hzr
      _ = σ₀ (φ x) := hz2
  exact hloc.trans (hσ₀_φ x)

end LocalCompat

end

end Kummer.Serre
