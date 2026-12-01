/-
Copyright (c) 2026 Kummer Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Kummer.Preliminaries.WeilBound
public import Kummer.Preliminaries.CurvesAndCovers
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Translation.FixedField
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Factorisation
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Kernel
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.OneSubFrobenius.Degree
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.OneSubFrobenius.Kernel
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.OneSubFrobenius.Separable
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Unramified
import TauCeti.FieldTheory.FunctionField.ConstantField
import TauCeti.FieldTheory.FunctionField.Different.Basic
import TauCeti.FieldTheory.FunctionField.Different.Divisor
import TauCeti.FieldTheory.FunctionField.Different.Hurwitz
import TauCeti.FieldTheory.FunctionField.Place.Extension.Degree
import TauCeti.FieldTheory.FunctionField.Place.Extension.Fibre
import TauCeti.FieldTheory.FunctionField.Place.Extension.Fundamental
import TauCeti.FieldTheory.FunctionField.Place.Extension.Galois
import TauCeti.FieldTheory.FunctionField.Place.Extension.Tower
import TauCeti.FieldTheory.FunctionField.Place.Map
import TauCeti.FieldTheory.Galois.FixedField
import TauCeti.FieldTheory.IntermediateField.FieldRange
import TauCeti.FieldTheory.IntermediateField.LinearDisjoint
import TauCeti.RingTheory.Valuation.RamificationGroup

/-!
# Appendix A: Unramified abelian covers and Chebotarev's density theorem

This file formalizes Appendix A of *p-adic Kummer density* on top of
`Kummer.Preliminaries.WeilBound` and `Kummer.Preliminaries.CurvesAndCovers`.

## Main contents

* **Section A.1 (Unramified abelian covers & pullbacks)**:
  - Equivalences between `TauCeti.Divisor.different = 0`, ramification indices `= 1`, and
    injectivity of the residue action on decomposition groups.
  - `IsUnramifiedAbelianCover` (Definition A.1): finite Galois extension `X / C` of
    geometrically irreducible 1-dimensional function fields over a finite field `Fq` with
    abelian Galois group and vanishing different divisor.
  - Pullback constructions (Lemma A.2): general compositum pullback along a field extension
    (without assuming the base morphism is separable or unramified), linear-disjoint
    specialization via `IntermediateField`, and elliptic-curve separable-isogeny covers
    (including `1 - π_W` and its quotients by rational point subgroups `Φ`).
* **Section A.2 (Frobenius elements & functoriality)**:
  - `IsUnramifiedAbelianCover.placeFrob` wrapping `placeFrob` (Definition A.4, Lemma A.5),
    uniqueness via residue-field Frobenius action, isomorphism transport, and pullback
    functoriality.
  - Quotient functoriality `lemma_A_6_i` (Lemma A.6(i)) for intermediate fields and fixed
    fields `X / H → C`.
  - Compositum / fiber-product functoriality `lemma_A_6_ii` (Lemma A.6(ii)) for composita
    `X₁ ⊔ X₂ → C` and linearly disjoint product covers.
* **Section A.3 (Point counting & Chebotarev's density theorem)**:
  - Exact fiber count `cardDegOnePlaces_fixedField_eq`.
  - `lemma_A_7`, `lemma_A_7_sharp`, and quotient / homomorphism variants (Lemma A.7), plus
    Remark A.8 (`eq_one_of_genus_eq_zero`).
-/

@[expose] public section

namespace Kummer

open scoped BigOperators
open TauCeti

/-! ## Section A.1: Unramified abelian covers -/

section SectionA1

section SectionA1Covers

variable {Fq C X : Type*} [Field Fq] [Finite Fq] [Field C] [Field X]
  [Algebra Fq C] [Algebra Fq X] [Algebra C X] [IsScalarTower Fq C X]

/-- Over a finite constant field `Fq`, residue-field extensions are finite and hence separable. -/
theorem residueField_isSeparable_of_finite [FiniteDimensional C X]
    (hX : TauCeti.IsFunctionField Fq X) (Q : TauCeti.Place Fq X) :
    Algebra.IsSeparable (Q.restrict Fq C).ResidueField Q.ResidueField := by
  have : Finite Q.ResidueField := finite_residueField hX Q
  have : FiniteDimensional (Q.restrict Fq C).ResidueField Q.ResidueField :=
    TauCeti.Place.finiteDimensional_residueField_restrict Fq C Q
  infer_instance

/-- Over a finite constant field `Fq`, `Diff(X/C) = 0` holds iff every place `Q` of `X` has
ramification index `e(Q ∣ Q ∩ C) = 1`. -/
theorem different_eq_zero_iff_forall_ramificationIdx_eq_one
    (hC : TauCeti.IsFunctionField Fq C) (hX : TauCeti.IsFunctionField Fq X)
    [FiniteDimensional C X] [Algebra.IsSeparable C X] :
    TauCeti.Divisor.different Fq X hC = 0 ↔
      ∀ Q : TauCeti.Place Fq X, TauCeti.Place.ramificationIdx C Q = 1 := by
  rw [TauCeti.Divisor.different_eq_zero_iff]
  refine ⟨fun h Q => (ramificationIdx_eq_one_and_isSeparable_of_different_eq_zero hC
      ((TauCeti.Divisor.different_eq_zero_iff Fq X hC).mpr h) Q).1, fun h Q => ?_⟩
  exact (TauCeti.Place.differentExponent_eq_zero_iff Fq C Q).mpr
    ((TauCeti.Place.ramificationIdx_eq_one_and_isSeparable_iff_isUnramifiedAt Fq C Q).mp
      ⟨h Q, residueField_isSeparable_of_finite (C := C) hX Q⟩)

omit [Finite Fq] in
/-- In a finite Galois extension `X / C` of function fields, the decomposition group of a place
`Q` has order `e(Q ∣ Q ∩ C) * f(Q ∣ Q ∩ C)`. -/
theorem card_decompositionSubgroup_eq_ramificationIdx_mul_relativeDegree
    [FiniteDimensional C X] [IsGalois C X] (Q : TauCeti.Place Fq X) :
    Nat.card (Q.integers.decompositionSubgroup C) =
      TauCeti.Place.ramificationIdx C Q * TauCeti.Place.relativeDegree Fq C Q := by
  have horb := TauCeti.Place.ncard_mul_card_stabilizer_eq_finrank (k := Fq) (F := C) Q
  have hfund := TauCeti.Place.ncard_mul_ramificationIdx_mul_relativeDegree_eq_finrank
    (k := Fq) (F := C) Q
  have hne : {Q' : TauCeti.Place Fq X | Q'.restrict Fq C = Q.restrict Fq C}.ncard ≠ 0 := fun h0 => by
    rw [h0, zero_mul] at hfund; exact Module.finrank_pos.ne' hfund.symm
  rw [TauCeti.Place.stabilizer_eq_decompositionSubgroup] at horb
  exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hne) (horb.trans hfund.symm)

/-- In a finite Galois extension `X / C` of function fields over a finite field `Fq`, if the
residue action `residueAut C Q` is injective at every place `Q`, then `Diff(X/C) = 0`. -/
theorem different_eq_zero_of_residueAut_injective
    (hC : TauCeti.IsFunctionField Fq C) (hX : TauCeti.IsFunctionField Fq X)
    [FiniteDimensional C X] [IsGalois C X]
    (hinj : ∀ Q : TauCeti.Place Fq X, Function.Injective (residueAut C Q)) :
    TauCeti.Divisor.different Fq X hC = 0 := by
  rw [different_eq_zero_iff_forall_ramificationIdx_eq_one hC hX]
  intro Q
  let kP := (Q.restrict Fq C).ResidueField
  let kQ := Q.ResidueField
  have : Finite kP := finite_residueField hC (Q.restrict Fq C)
  have : Finite kQ := finite_residueField hX Q
  have : FiniteDimensional kP kQ := TauCeti.Place.finiteDimensional_residueField_restrict Fq C Q
  have : IsGalois kP kQ := inferInstance
  have hle : Nat.card (Q.integers.decompositionSubgroup C) ≤ Nat.card (kQ ≃ₐ[kP] kQ) :=
    Nat.card_le_card_of_injective _ (hinj Q)
  rw [card_decompositionSubgroup_eq_ramificationIdx_mul_relativeDegree,
    IsGalois.card_aut_eq_finrank kP kQ, ← TauCeti.Place.relativeDegree_def Fq C Q] at hle
  have hpos := TauCeti.Place.one_le_relativeDegree Fq C Q
  have hram_pos := TauCeti.Place.ramificationIdx_pos C Q
  have hle1 : TauCeti.Place.ramificationIdx C Q ≤ 1 := by nlinarith
  omega

end SectionA1Covers

/-- Any subfield `M` containing `Fq` inside a geometrically irreducible function field `X / Fq`
is also geometrically irreducible over `Fq`. -/
theorem isIntegrallyClosedIn_of_isIntegrallyClosedIn_overfield
    {Fq M X : Type*} [Field Fq] [Field M] [Field X]
    [Algebra Fq M] [Algebra Fq X] [Algebra M X] [IsScalarTower Fq M X]
    (hexX : IsIntegrallyClosedIn Fq X) : IsIntegrallyClosedIn Fq M := by
  rw [TauCeti.isIntegrallyClosedIn_iff_forall_isAlgebraic] at hexX ⊢
  intro m hm
  obtain ⟨c, hc⟩ := hexX (algebraMap M X m) (hm.algHom (IsScalarTower.toAlgHom Fq M X))
  exact ⟨c, (algebraMap M X).injective (by rw [← IsScalarTower.algebraMap_apply Fq M X, hc])⟩

theorem isIntegrallyClosedIn_of_algEquiv
    {k A B : Type*} [Field k] [Field A] [Field B] [Algebra k A] [Algebra k B]
    (e : A ≃ₐ[k] B) (hA : IsIntegrallyClosedIn k A) : IsIntegrallyClosedIn k B := by
  rw [TauCeti.isIntegrallyClosedIn_iff_forall_isAlgebraic] at hA ⊢
  intro b hb
  obtain ⟨c, hc⟩ := hA (e.symm b) (hb.algHom e.symm.toAlgHom)
  exact ⟨c, e.symm.injective (by rw [e.symm.commutes, hc])⟩

private theorem genus_le_of_algEquiv {Fq A B : Type*} [Field Fq] [Field A] [Field B]
    [Algebra Fq A] [Algebra Fq B]
    (hA : TauCeti.IsFunctionField Fq A) (hB : TauCeti.IsFunctionField Fq B)
    (hexA : IsIntegrallyClosedIn Fq A) (hexB : IsIntegrallyClosedIn Fq B)
    (e : A ≃ₐ[Fq] B) : TauCeti.genus Fq A ≤ TauCeti.genus Fq B := by
  let : Algebra A B := e.toAlgHom.toRingHom.toAlgebra
  have hcomp : RingHom.comp (algebraMap A B) (RingEquiv.refl A : A ≃+* A) =
      RingHom.comp e.toRingEquiv (algebraMap A A) :=
    RingHom.ext fun c => by simp [RingHom.algebraMap_toAlgebra]
  have : IsScalarTower Fq A B := IsScalarTower.of_algebraMap_eq fun a => by simp [RingHom.algebraMap_toAlgebra]
  have : Module.Finite A B := Module.Finite.of_equiv_equiv (RingEquiv.refl A) e.toRingEquiv hcomp
  have : Algebra.IsSeparable A B := Algebra.IsSeparable.of_equiv_equiv (RingEquiv.refl A) e.toRingEquiv hcomp
  exact TauCeti.genus_le_genus hA hB hexA hexB

/-- Two `Fq`-isomorphic function fields have the same genus. -/
theorem genus_eq_of_algEquiv {Fq C C' : Type*} [Field Fq] [Field C] [Field C']
    [Algebra Fq C] [Algebra Fq C']
    (hC : TauCeti.IsFunctionField Fq C) (hC' : TauCeti.IsFunctionField Fq C')
    (hexC : IsIntegrallyClosedIn Fq C) (hexC' : IsIntegrallyClosedIn Fq C')
    (e : C ≃ₐ[Fq] C') : TauCeti.genus Fq C = TauCeti.genus Fq C' :=
  le_antisymm (genus_le_of_algEquiv hC hC' hexC hexC' e)
    (genus_le_of_algEquiv hC' hC hexC' hexC e.symm)

/-- Local-hom embedding on valuation rings for an algebraic extension `Y → X`. -/
private noncomputable def valuationIntegersMap {Fq Y X : Type*} [Field Fq] [Field Y] [Field X]
    [Algebra Fq Y] [Algebra Fq X] [Algebra Y X] [IsScalarTower Fq Y X]
    [Algebra.IsIntegral Y X] (Q : TauCeti.Place Fq X) :
    (Q.restrict Fq Y).integers →+* Q.integers :=
  RingHom.codRestrict ((algebraMap Y X).comp (Q.restrict Fq Y).integers.subtype) Q.integers
    fun a => (TauCeti.Place.mem_integers_restrict_iff Fq Y Q a.1).mp a.2

private theorem isLocalHom_valuationIntegersMap {Fq Y X : Type*} [Field Fq] [Field Y] [Field X]
    [Algebra Fq Y] [Algebra Fq X] [Algebra Y X] [IsScalarTower Fq Y X]
    [Algebra.IsIntegral Y X] (Q : TauCeti.Place Fq X) :
    IsLocalHom (valuationIntegersMap (Fq := Fq) (Y := Y) Q) := by
  refine ⟨fun a ⟨b, hb⟩ => ?_⟩
  have hb_val : (b : Q.integers).1 = algebraMap Y X a.1 := congrArg Subtype.val hb
  have hmul_val : algebraMap Y X a.1 * ((b⁻¹ : (Q.integers)ˣ) : Q.integers).1 = 1 := by
    rw [← hb_val]; exact congrArg Subtype.val b.mul_inv
  have ha0 : a.1 ≠ 0 := fun h0 => by have h := hmul_val; simp [h0] at h
  have hinv_map : algebraMap Y X a.1⁻¹ ∈ Q.integers := by
    rw [map_inv₀, inv_eq_of_mul_eq_one_right hmul_val]; exact ((b⁻¹ : (Q.integers)ˣ) : Q.integers).2
  exact isUnit_iff_exists_inv.mpr ⟨⟨a.1⁻¹, (TauCeti.Place.mem_integers_restrict_iff Fq Y Q _).mpr hinv_map⟩,
    Subtype.ext (mul_inv_cancel₀ ha0)⟩

private theorem restrict_mem_decompositionSubgroup
    {Fq B C Y Z : Type*} [Field Fq] [Field B] [Field C] [Field Y] [Field Z]
    [Algebra Fq Y] [Algebra Fq Z]
    [Algebra B Y] [Algebra C Z] [Algebra Y Z]
    [IsScalarTower Fq Y Z] [Algebra.IsIntegral Y Z]
    {Q : TauCeti.Place Fq Z} {σ : Z ≃ₐ[C] Z} (hσ : σ ∈ Q.integers.decompositionSubgroup C)
    (σ₀ : Y ≃ₐ[B] Y) (hcompat : ∀ y : Y, algebraMap Y Z (σ₀ y) = σ (algebraMap Y Z y)) :
    σ₀ ∈ (Q.restrict Fq Y).integers.decompositionSubgroup B := by
  rw [ValuationSubring.mem_decompositionSubgroup_iff]
  intro y
  have hval := (ValuationSubring.mem_decompositionSubgroup_iff Q.integers σ).mp hσ (algebraMap Y Z y)
  change σ (algebraMap Y Z y) ∈ Q.integers ↔ algebraMap Y Z y ∈ Q.integers at hval
  rw [TauCeti.Place.mem_integers_restrict_iff, TauCeti.Place.mem_integers_restrict_iff, hcompat y]
  exact hval

private theorem restrict_eq_one_of_residueAut_eq_one
    {Fq B C Y Z : Type*} [Field Fq] [Finite Fq] [Field B] [Field C] [Field Y] [Field Z]
    [Algebra Fq B] [Algebra Fq C] [Algebra Fq Y] [Algebra Fq Z]
    [Algebra B Y] [Algebra C Z] [Algebra Y Z]
    [IsScalarTower Fq B Y] [IsScalarTower Fq C Z] [IsScalarTower Fq Y Z]
    [Algebra.IsIntegral C Z] [Algebra.IsIntegral Y Z] [FiniteDimensional B Y] [IsGalois B Y]
    (hB : TauCeti.IsFunctionField Fq B) (hY : TauCeti.IsFunctionField Fq Y)
    (hunramY : TauCeti.Divisor.different Fq Y hB = 0)
    (Q : TauCeti.Place Fq Z) {σ : Z ≃ₐ[C] Z} (hσ_decomp : σ ∈ Q.integers.decompositionSubgroup C)
    (hσ_res : residueAut C Q ⟨σ, hσ_decomp⟩ = 1)
    (σ₀ : Y ≃ₐ[B] Y) (hcompat : ∀ y : Y, algebraMap Y Z (σ₀ y) = σ (algebraMap Y Z y)) :
    σ₀ = 1 := by
  let Q₀ := Q.restrict Fq Y
  have hram₀ : TauCeti.Place.ramificationIdx B Q₀ = 1 :=
    (different_eq_zero_iff_forall_ramificationIdx_eq_one hB hY).mp hunramY Q₀
  have hσ₀_decomp : σ₀ ∈ Q₀.integers.decompositionSubgroup B :=
    restrict_mem_decompositionSubgroup hσ_decomp σ₀ hcompat
  let ι := valuationIntegersMap (Fq := Fq) (Y := Y) Q
  have : IsLocalHom ι := isLocalHom_valuationIntegersMap Q
  let φ : Q₀.ResidueField →+* Q.ResidueField := IsLocalRing.ResidueField.map ι
  have hσ₀_res : residueAut B Q₀ ⟨σ₀, hσ₀_decomp⟩ = 1 := by
    refine AlgEquiv.ext fun z => ?_
    obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective (R := Q₀.integers) z
    apply φ.injective
    have hcomm2 : ι ((⟨σ₀, hσ₀_decomp⟩ : Q₀.integers.decompositionSubgroup B) • a) =
        (⟨σ, hσ_decomp⟩ : Q.integers.decompositionSubgroup C) • ι a := Subtype.ext (hcompat a.1)
    have hres := congrArg (fun ψ => ψ (IsLocalRing.residue Q.integers (ι a))) hσ_res
    rw [residueAut_residue C, AlgEquiv.one_apply] at hres
    rw [residueAut_residue B, IsLocalRing.ResidueField.map_residue, hcomm2, hres, AlgEquiv.one_apply,
      IsLocalRing.ResidueField.map_residue]
  exact congrArg Subtype.val ((residueAutEquiv hB hY Q₀ hram₀).injective
    (a₁ := ⟨σ₀, hσ₀_decomp⟩) (a₂ := 1) (by simpa [residueAutEquiv_apply, map_one] using hσ₀_res))

/-- **Definition A.1 (Unramified abelian cover)**: a finite Galois extension `X / C` of
geometrically irreducible 1-dimensional function fields over a finite field `Fq`, whose Galois
group is abelian and whose different divisor `Diff(X/C)` vanishes. -/
structure IsUnramifiedAbelianCover (Fq C X : Type*) [Field Fq] [Finite Fq] [Field C] [Field X]
    [Algebra Fq C] [Algebra Fq X] [Algebra C X] [IsScalarTower Fq C X] : Prop where
  isFunctionField_base : TauCeti.IsFunctionField Fq C
  isFunctionField_cover : TauCeti.IsFunctionField Fq X
  isIntegrallyClosed_base : IsIntegrallyClosedIn Fq C
  isIntegrallyClosed_cover : IsIntegrallyClosedIn Fq X
  finiteDimensional : FiniteDimensional C X
  isGalois : IsGalois C X
  comm : ∀ σ τ : X ≃ₐ[C] X, σ * τ = τ * σ
  different_eq_zero : TauCeti.Divisor.different Fq X isFunctionField_base = 0

namespace IsUnramifiedAbelianCover

variable {Fq C X : Type*} [Field Fq] [Finite Fq] [Field C] [Field X]
  [Algebra Fq C] [Algebra Fq X] [Algebra C X] [IsScalarTower Fq C X]

theorem card_gal_eq_finrank (h : IsUnramifiedAbelianCover Fq C X) :
    Nat.card (X ≃ₐ[C] X) = Module.finrank C X := by
  have := h.finiteDimensional
  have := h.isGalois
  exact IsGalois.card_aut_eq_finrank C X

theorem finrank_pos (h : IsUnramifiedAbelianCover Fq C X) : 0 < Module.finrank C X := by
  have := h.finiteDimensional
  exact Module.finrank_pos

theorem card_gal_pos (h : IsUnramifiedAbelianCover Fq C X) : 0 < Nat.card (X ≃ₐ[C] X) := by
  rw [h.card_gal_eq_finrank]
  exact h.finrank_pos

/-- **Hurwitz genus formula** for an unramified abelian cover `X / C`. -/
theorem hurwitz (h : IsUnramifiedAbelianCover Fq C X) :
    2 * (TauCeti.genus Fq X : ℤ) - 2 =
      (Nat.card (X ≃ₐ[C] X) : ℤ) * (2 * (TauCeti.genus Fq C : ℤ) - 2) := by
  have := h.finiteDimensional
  have := h.isGalois
  exact hurwitz_unramified_abelian h.isFunctionField_base h.isFunctionField_cover
    h.isIntegrallyClosed_base h.isIntegrallyClosed_cover h.different_eq_zero

/-- **Relative Weil bound** for an unramified abelian cover `X / C`. -/
theorem relative_weil_bound (h : IsUnramifiedAbelianCover Fq C X) :
    |(cardDegOnePlaces Fq X : ℝ) - (cardDegOnePlaces Fq C : ℝ)| ≤
      2 * ((TauCeti.genus Fq X : ℝ) - (TauCeti.genus Fq C : ℝ)) * Real.sqrt (Nat.card Fq) := by
  have := h.finiteDimensional
  have := h.isGalois
  exact Kummer.relative_weil_bound h.isFunctionField_base h.isFunctionField_cover
    h.isIntegrallyClosed_base h.isIntegrallyClosed_cover h.comm h.different_eq_zero

/-- **Remark A.8 (genus 0 case)**: an unramified abelian cover of a genus-0 curve has degree 1
and genus 0. -/
theorem eq_one_of_genus_eq_zero (h : IsUnramifiedAbelianCover Fq C X)
    (hg : TauCeti.genus Fq C = 0) :
    Module.finrank C X = 1 ∧ Nat.card (X ≃ₐ[C] X) = 1 ∧ TauCeti.genus Fq X = 0 := by
  have hhur := h.hurwitz
  rw [hg] at hhur
  simp only [Nat.cast_zero, mul_zero, zero_sub] at hhur
  have hpos : (1 : ℤ) ≤ Nat.card (X ≃ₐ[C] X) := by exact_mod_cast h.card_gal_pos
  have hgX_nonneg : (0 : ℤ) ≤ TauCeti.genus Fq X := Int.natCast_nonneg _
  have hcard_le : (Nat.card (X ≃ₐ[C] X) : ℤ) ≤ 1 := by nlinarith
  have hcard1 : Nat.card (X ≃ₐ[C] X) = 1 := by omega
  exact ⟨by rw [← h.card_gal_eq_finrank, hcard1], hcard1, by omega⟩

/-- Transport an `IsUnramifiedAbelianCover` along a `C`-algebra isomorphism `e : X ≃ₐ[C] X'`. -/
theorem of_algEquiv {X' : Type*} [Field X'] [Algebra Fq X'] [Algebra C X']
    [IsScalarTower Fq C X'] (h : IsUnramifiedAbelianCover Fq C X) (e : X ≃ₐ[C] X') :
    IsUnramifiedAbelianCover Fq C X' := by
  have := h.finiteDimensional
  have := h.isGalois
  have : FiniteDimensional C X' := LinearEquiv.finiteDimensional e.toLinearEquiv
  have : IsGalois C X' := IsGalois.of_algEquiv e
  have hX'_ff : TauCeti.IsFunctionField Fq X' := h.isFunctionField_base.finite_extension
  have hexX' : IsIntegrallyClosedIn Fq X' :=
    isIntegrallyClosedIn_of_algEquiv (e.restrictScalars Fq) h.isIntegrallyClosed_cover
  have hunram' : TauCeti.Divisor.different Fq X' h.isFunctionField_base = 0 := by
    refine different_eq_zero_of_residueAut_injective h.isFunctionField_base hX'_ff fun Q' => ?_
    let eFq : X ≃ₐ[Fq] X' := e.restrictScalars Fq
    let Q : TauCeti.Place Fq X := Q'.map eFq.symm
    have hram : TauCeti.Place.ramificationIdx C Q = 1 :=
      (different_eq_zero_iff_forall_ramificationIdx_eq_one h.isFunctionField_base
        h.isFunctionField_cover).mp h.different_eq_zero Q
    let eVal : Q.integers ≃+* Q'.integers := (TauCeti.Place.integersEquivMap eFq.symm Q').symm
    rw [injective_iff_map_eq_one]
    rintro ⟨σ', hσ'_decomp⟩ hσ'_res
    let σ : X ≃ₐ[C] X := e.autCongr.symm σ'
    have hσ_decomp : σ ∈ Q.integers.decompositionSubgroup C := by
      rw [ValuationSubring.mem_decompositionSubgroup_iff]
      intro x
      have hmem := (ValuationSubring.mem_decompositionSubgroup_iff Q'.integers σ').mp hσ'_decomp (e x)
      change σ' (e x) ∈ Q'.integers ↔ e x ∈ Q'.integers at hmem
      simpa [Q, eFq, σ, TauCeti.Place.mem_integers_map_iff] using hmem
    have hσ_res : residueAut C Q ⟨σ, hσ_decomp⟩ = 1 := by
      refine AlgEquiv.ext fun z => ?_
      obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective (R := Q.integers) z
      rw [residueAut_residue C, AlgEquiv.one_apply]
      have hres' := congrArg (fun φ => φ (IsLocalRing.residue Q'.integers (eVal a))) hσ'_res
      rw [residueAut_residue C, AlgEquiv.one_apply] at hres'
      have hcomp_eq : eVal ((⟨σ, hσ_decomp⟩ : Q.integers.decompositionSubgroup C) • a) =
          (⟨σ', hσ'_decomp⟩ : Q'.integers.decompositionSubgroup C) • eVal a :=
        Subtype.ext (by
          dsimp [eVal]
          rw [TauCeti.Place.coe_integersEquivMap_symm, TauCeti.Place.coe_integersEquivMap_symm]
          change e (σ a.1) = σ' (e a.1)
          simp [σ, AlgEquiv.autCongr_symm])
      apply (IsLocalRing.ResidueField.mapEquiv eVal).injective
      rw [IsLocalRing.ResidueField.mapEquiv_apply, IsLocalRing.ResidueField.map_residue,
        IsLocalRing.ResidueField.mapEquiv_apply, IsLocalRing.ResidueField.map_residue]
      change IsLocalRing.residue Q'.integers (eVal ((⟨σ, hσ_decomp⟩ : Q.integers.decompositionSubgroup C) • a)) =
        IsLocalRing.residue Q'.integers (eVal a)
      rw [hcomp_eq]; exact hres'
    have hσeq : e.autCongr.symm σ' = 1 :=
      congrArg Subtype.val ((residueAutEquiv h.isFunctionField_base h.isFunctionField_cover Q hram).injective
        (a₁ := ⟨σ, hσ_decomp⟩) (a₂ := 1) (by simpa [residueAutEquiv_apply, map_one] using hσ_res))
    refine Subtype.ext ?_
    change σ' = 1
    rw [← e.autCongr.apply_symm_apply σ', hσeq, map_one]
  exact ⟨h.isFunctionField_base, hX'_ff, h.isIntegrallyClosed_base, hexX', inferInstance,
    inferInstance, fun σ τ => by
      have hc := congrArg e.autCongr (h.comm (e.autCongr.symm σ) (e.autCongr.symm τ))
      rwa [map_mul, map_mul, e.autCongr.apply_symm_apply, e.autCongr.apply_symm_apply] at hc,
    hunram'⟩

/-- Transport an `IsUnramifiedAbelianCover` simultaneously along isomorphisms of the base and
cover function fields compatible with the algebra inclusions. -/
theorem of_base_and_cover_algEquiv {C' X' : Type*} [Field C'] [Field X']
    [Algebra Fq C'] [Algebra Fq X'] [Algebra C' X'] [IsScalarTower Fq C' X']
    (h : IsUnramifiedAbelianCover Fq C X)
    (eC : C ≃ₐ[Fq] C') (eX : X ≃ₐ[Fq] X')
    (hcompat : ∀ c : C, eX (algebraMap C X c) = algebraMap C' X' (eC c)) :
    IsUnramifiedAbelianCover Fq C' X' := by
  have := h.finiteDimensional
  have := h.isGalois
  let : Algebra C' X := ((algebraMap C X).comp eC.symm.toRingHom).toAlgebra
  have hmapC' : ∀ c' : C', algebraMap C' X c' = algebraMap C X (eC.symm c') := fun _ => rfl
  have : IsScalarTower Fq C' X := IsScalarTower.of_algebraMap_eq fun a => by
    rw [hmapC', eC.symm.commutes a, ← IsScalarTower.algebraMap_apply Fq C X]
  let eX' : X ≃ₐ[C'] X' :=
    { toRingEquiv := eX.toRingEquiv
      commutes' c' := by rw [hmapC']; simpa using hcompat (eC.symm c') }
  have hcomp_ring : RingHom.comp (algebraMap C' X) eC.toRingEquiv.toRingHom = algebraMap C X :=
    RingHom.ext fun c => by simp [hmapC']
  have : FiniteDimensional C' X :=
    Module.Finite.of_equiv_equiv eC.toRingEquiv (RingEquiv.refl X) hcomp_ring
  let toC (ρ : X ≃ₐ[C'] X) : X ≃ₐ[C] X :=
    { toRingEquiv := ρ.toRingEquiv
      commutes' c := by have hc := ρ.commutes (eC c); rw [hmapC'] at hc; simpa using hc }
  have : IsGalois C' X := by
    let φ : (X ≃ₐ[C] X) ≃* (X ≃ₐ[C'] X) :=
      { toFun σ := { toRingEquiv := σ.toRingEquiv, commutes' c' := by rw [hmapC']; exact σ.commutes _ }
        invFun := toC
        left_inv _ := by ext; rfl
        right_inv _ := by ext; rfl
        map_mul' _ _ := by ext; rfl }
    have hcard : Nat.card (X ≃ₐ[C'] X) = Module.finrank C' X := by
      rw [← Nat.card_congr φ.toEquiv, h.card_gal_eq_finrank]
      exact Algebra.finrank_eq_of_equiv_equiv eC.toRingEquiv (RingEquiv.refl X) hcomp_ring
    exact IsGalois.of_card_aut_eq_finrank C' X hcard
  have hC'_ff : TauCeti.IsFunctionField Fq C' :=
    TauCeti.IsFunctionField.of_isAlgebraic_top (k := Fq) (E := C') (F := X) h.isFunctionField_cover
  have hexC' : IsIntegrallyClosedIn Fq C' := isIntegrallyClosedIn_of_algEquiv eC h.isIntegrallyClosed_base
  have hcomm' : ∀ σ τ : X ≃ₐ[C'] X, σ * τ = τ * σ := fun σ τ =>
    AlgEquiv.ext fun x => congrArg (fun f : X ≃ₐ[C] X => f x) (h.comm (toC σ) (toC τ))
  have hunram' : TauCeti.Divisor.different Fq X hC'_ff = 0 := by
    refine different_eq_zero_of_residueAut_injective hC'_ff h.isFunctionField_cover fun Q => ?_
    have hram : TauCeti.Place.ramificationIdx C Q = 1 :=
      (different_eq_zero_iff_forall_ramificationIdx_eq_one h.isFunctionField_base
        h.isFunctionField_cover).mp h.different_eq_zero Q
    rw [injective_iff_map_eq_one]
    rintro ⟨σ, hσ_decomp⟩ hσ_res
    have hσ₀_decomp : toC σ ∈ Q.integers.decompositionSubgroup C := hσ_decomp
    have hσ₀_res : residueAut C Q ⟨toC σ, hσ₀_decomp⟩ = 1 := by
      refine AlgEquiv.ext fun z => ?_
      obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective (R := Q.integers) z
      have hres := congrArg (fun φ => φ (IsLocalRing.residue Q.integers a)) hσ_res
      have hmem : (⟨toC σ, hσ₀_decomp⟩ : Q.integers.decompositionSubgroup C) • a =
          (⟨σ, hσ_decomp⟩ : Q.integers.decompositionSubgroup C') • a := Subtype.ext rfl
      rw [residueAut_residue C, hmem, ← residueAut_residue C' Q ⟨σ, hσ_decomp⟩ a]
      exact hres
    have hσ1 := (residueAutEquiv h.isFunctionField_base h.isFunctionField_cover Q hram).injective
      (a₁ := ⟨toC σ, hσ₀_decomp⟩) (a₂ := 1) (by simpa [residueAutEquiv_apply, map_one] using hσ₀_res)
    exact Subtype.ext (AlgEquiv.ext fun x =>
      congrArg (fun g : Q.integers.decompositionSubgroup C => (g : X ≃ₐ[C] X) x) hσ1)
  exact IsUnramifiedAbelianCover.of_algEquiv
    ⟨hC'_ff, h.isFunctionField_cover, hexC', h.isIntegrallyClosed_cover,
      inferInstance, inferInstance, hcomm', hunram'⟩ eX'

end IsUnramifiedAbelianCover

section Pullback

/-! ### Pullback construction (Lemma A.2)

Given a base extension `B → C` and an unramified abelian cover `Y / B` inside a common
extension `X` generated by `C` and `Y` (`Algebra.adjoin C (Set.range (algebraMap Y X)) = ⊤`),
we prove that `X / C` is finite Galois, abelian, and unramified (even when `C / B` is neither
separable nor unramified), and that when `[X : C] = [Y : B]` (e.g., under linear
disjointness), `Gal(X/C) ≃* Gal(Y/B)`. -/

section PullbackExplicit

variable (B C Y X : Type*) [Field B] [Field C] [Field Y] [Field X]
  [Algebra B C] [Algebra B Y] [Algebra B X] [Algebra C X] [Algebra Y X]
  [IsScalarTower B C X] [IsScalarTower B Y X] [Normal B Y]

/-- Restriction homomorphism `Gal(X/C) →* Gal(Y/B)` on a compositum pullback `X` containing `C`
and a normal extension `Y / B`. -/
noncomputable def pullbackRestrictHom : (X ≃ₐ[C] X) →* (Y ≃ₐ[B] Y) :=
  (AlgEquiv.restrictNormalHom (F := B) (K₁ := X) Y).comp (AlgEquiv.restrictScalarsHom B)

theorem pullbackRestrictHom_injective
    (hgen : Algebra.adjoin C (Set.range (algebraMap Y X)) = ⊤) :
    Function.Injective (pullbackRestrictHom B C Y X) := by
  rw [injective_iff_map_eq_one]
  intro σ hσ
  ext x
  have hx : x ∈ Algebra.adjoin C (Set.range (algebraMap Y X)) := hgen ▸ Algebra.mem_top
  induction hx using Algebra.adjoin_induction with
  | mem u hu =>
    rcases hu with ⟨y, rfl⟩
    have h1 := congrArg (fun φ : Y ≃ₐ[B] Y => algebraMap Y X (φ y)) hσ
    change algebraMap Y X (AlgEquiv.restrictNormal (σ.restrictScalars B) Y y) = algebraMap Y X y at h1
    rw [AlgEquiv.restrictNormal_commutes] at h1
    simpa using h1
  | algebraMap c => simp
  | add a b _ _ ha hb => simp [ha, hb]
  | mul a b _ _ ha hb => simp [ha, hb]

end PullbackExplicit

section PullbackImplicit

variable {B C Y X : Type*} [Field B] [Field C] [Field Y] [Field X]
  [Algebra B C] [Algebra B Y] [Algebra B X] [Algebra C X] [Algebra Y X]
  [IsScalarTower B C X] [IsScalarTower B Y X]

@[simp]
theorem algebraMap_pullbackRestrictHom [Normal B Y]
    (σ : X ≃ₐ[C] X) (y : Y) :
    algebraMap Y X (pullbackRestrictHom B C Y X σ y) = σ (algebraMap Y X y) :=
  AlgEquiv.restrictNormal_commutes (σ.restrictScalars B) Y y

theorem pullbackCompositum_finiteDimensional [FiniteDimensional B Y]
    (hgen : Algebra.adjoin C (Set.range (algebraMap Y X)) = ⊤) :
    FiniteDimensional C X := by
  let b := Module.Basis.ofVectorSpace B Y
  have hfin : Module.Finite C (Submodule.span C (Set.range (algebraMap Y X))) := by
    have hspan : Submodule.span C (Set.range (algebraMap Y X)) =
        Submodule.span C (Set.range fun i => algebraMap Y X (b i)) := by
      refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
      · rintro _ ⟨y, rfl⟩
        rw [← b.sum_repr y, map_sum]
        refine Submodule.sum_mem _ fun i _ => ?_
        rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply B Y X,
          IsScalarTower.algebraMap_apply B C X, ← Algebra.smul_def]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      · rintro _ ⟨i, rfl⟩; exact Submodule.subset_span ⟨b i, rfl⟩
    rw [hspan]; exact FiniteDimensional.span_of_finite C (Set.finite_range _)
  have htop_span : Submodule.span C (Set.range (algebraMap Y X)) = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro x
    have hx : x ∈ Algebra.adjoin C (Set.range (algebraMap Y X)) := hgen ▸ Algebra.mem_top
    induction hx using Algebra.adjoin_induction with
    | mem u hu => exact Submodule.subset_span hu
    | algebraMap c =>
      have h1 : (1 : X) ∈ Submodule.span C (Set.range (algebraMap Y X)) :=
        Submodule.subset_span ⟨(1 : Y), map_one _⟩
      simpa [Algebra.algebraMap_eq_smul_one] using Submodule.smul_mem _ c h1
    | add a b _ _ ha hb => exact Submodule.add_mem _ ha hb
    | mul a b ham hbm ha hb =>
      clear ham hbm
      induction ha using Submodule.span_induction with
      | mem u hu =>
        rcases hu with ⟨y₁, rfl⟩
        induction hb using Submodule.span_induction with
        | mem v hv => rcases hv with ⟨y₂, rfl⟩; rw [← map_mul]; exact Submodule.subset_span ⟨y₁ * y₂, rfl⟩
        | zero => simp
        | add v₁ v₂ _ _ h1 h2 => simpa [mul_add] using Submodule.add_mem _ h1 h2
        | smul c v _ hv => simpa [Algebra.mul_smul_comm] using Submodule.smul_mem _ c hv
      | zero => simp
      | add u₁ u₂ _ _ h1 h2 => simpa [add_mul] using Submodule.add_mem _ h1 h2
      | smul c u _ hu => simpa [Algebra.smul_mul_assoc] using Submodule.smul_mem _ c hu
  exact LinearEquiv.finiteDimensional ((LinearEquiv.ofEq _ _ htop_span).trans Submodule.topEquiv)

theorem pullbackCompositum_isGalois [FiniteDimensional B Y] [IsGalois B Y]
    (hgen : Algebra.adjoin C (Set.range (algebraMap Y X)) = ⊤) :
    IsGalois C X := by
  obtain ⟨p, hp_sep, hp_split⟩ := IsGalois.is_separable_splitting_field B Y
  have hq_splits : ((p.map (algebraMap B C)).map (algebraMap C X)).Splits := by
    rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq B C X,
      IsScalarTower.algebraMap_eq B Y X, ← Polynomial.map_map]
    exact hp_split.splits.map (algebraMap Y X)
  have hq_adjoin : Algebra.adjoin C ((p.map (algebraMap B C)).rootSet X) = ⊤ := by
    rw [eq_top_iff, ← hgen, Algebra.adjoin_le_iff]
    rintro _ ⟨y, rfl⟩
    have hy : y ∈ Algebra.adjoin B (p.rootSet Y) := hp_split.adjoin_rootSet ▸ Algebra.mem_top
    induction hy using Algebra.adjoin_induction with
    | mem r hr =>
      apply Algebra.subset_adjoin
      rw [Polynomial.mem_rootSet] at hr ⊢
      refine ⟨Polynomial.map_ne_zero hr.1, ?_⟩
      rw [Polynomial.aeval_map_algebraMap, Polynomial.aeval_def,
        IsScalarTower.algebraMap_eq B Y X, ← Polynomial.hom_eval₂, ← Polynomial.aeval_def,
        hr.2, map_zero]
    | algebraMap b =>
      rw [← IsScalarTower.algebraMap_apply B Y X, IsScalarTower.algebraMap_apply B C X]
      exact Subalgebra.algebraMap_mem _ _
    | add a b _ _ ha hb => simpa [map_add] using Subalgebra.add_mem _ ha hb
    | mul a b _ _ ha hb => simpa [map_mul] using Subalgebra.mul_mem _ ha hb
  have : Polynomial.IsSplittingField C X (p.map (algebraMap B C)) := ⟨hq_splits, hq_adjoin⟩
  exact IsGalois.of_separable_splitting_field (hp_sep.map (f := algebraMap B C))

theorem pullbackCompositum_comm [Normal B Y]
    (hcommY : ∀ σ τ : Y ≃ₐ[B] Y, σ * τ = τ * σ)
    (hgen : Algebra.adjoin C (Set.range (algebraMap Y X)) = ⊤) :
    ∀ σ τ : X ≃ₐ[C] X, σ * τ = τ * σ := fun σ τ =>
  pullbackRestrictHom_injective B C Y X hgen (by rw [map_mul, map_mul]; exact hcommY _ _)

/-- When a compositum pullback `X` has `[X : C] = [Y : B]` (the geometrically connected /
linearly disjoint case of **Lemma A.2**), restriction gives a group isomorphism
`Gal(X/C) ≃* Gal(Y/B)`. -/
noncomputable def pullbackCompositumGaloisEquiv [FiniteDimensional B Y] [IsGalois B Y]
    (hgen : Algebra.adjoin C (Set.range (algebraMap Y X)) = ⊤)
    (hrank : Module.finrank C X = Module.finrank B Y) :
    (X ≃ₐ[C] X) ≃* (Y ≃ₐ[B] Y) :=
  haveI : FiniteDimensional C X :=
    pullbackCompositum_finiteDimensional (B := B) (C := C) (Y := Y) (X := X) hgen
  haveI : IsGalois C X :=
    pullbackCompositum_isGalois (B := B) (C := C) (Y := Y) (X := X) hgen
  have hbij : Function.Bijective (pullbackRestrictHom B C Y X) := by
    have hinj := pullbackRestrictHom_injective B C Y X hgen
    have hcard : Nat.card (X ≃ₐ[C] X) = Nat.card (Y ≃ₐ[B] Y) := by
      rw [IsGalois.card_aut_eq_finrank C X, IsGalois.card_aut_eq_finrank B Y, hrank]
    let := Fintype.ofFinite (X ≃ₐ[C] X)
    let := Fintype.ofFinite (Y ≃ₐ[B] Y)
    exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, by simpa using hcard⟩
  MulEquiv.ofBijective (pullbackRestrictHom B C Y X) hbij

end PullbackImplicit

section PullbackOverFq

theorem pullbackCompositum_different_eq_zero {Fq B C Y X : Type*}
    [Field Fq] [Finite Fq] [Field B] [Field C] [Field Y] [Field X]
    [Algebra Fq B] [Algebra Fq C] [Algebra Fq Y] [Algebra Fq X]
    [Algebra B C] [Algebra B Y] [Algebra B X] [Algebra C X] [Algebra Y X]
    [IsScalarTower Fq B Y]
    [IsScalarTower Fq C X] [IsScalarTower Fq Y X]
    [IsScalarTower B C X] [IsScalarTower B Y X]
    (hB : TauCeti.IsFunctionField Fq B) (hC : TauCeti.IsFunctionField Fq C)
    (hY : TauCeti.IsFunctionField Fq Y) (hX : TauCeti.IsFunctionField Fq X)
    [FiniteDimensional B Y] [IsGalois B Y]
    (hunramY : TauCeti.Divisor.different Fq Y hB = 0)
    (hgen : Algebra.adjoin C (Set.range (algebraMap Y X)) = ⊤) :
    have : FiniteDimensional C X :=
      pullbackCompositum_finiteDimensional (B := B) (C := C) (Y := Y) (X := X) hgen
    have : IsGalois C X :=
      pullbackCompositum_isGalois (B := B) (C := C) (Y := Y) (X := X) hgen
    TauCeti.Divisor.different Fq X hC = 0 := by
  have : FiniteDimensional C X :=
    pullbackCompositum_finiteDimensional (B := B) (C := C) (Y := Y) (X := X) hgen
  have : IsGalois C X :=
    pullbackCompositum_isGalois (B := B) (C := C) (Y := Y) (X := X) hgen
  have : Algebra.IsAlgebraic Y X :=
    TauCeti.IsFunctionField.isAlgebraic_of_isFunctionField (k := Fq) hY hX
  have : Algebra.IsIntegral Y X := Algebra.IsAlgebraic.isIntegral
  have : Algebra.IsAlgebraic C X :=
    TauCeti.IsFunctionField.isAlgebraic_of_isFunctionField (k := Fq) hC hX
  have : Algebra.IsIntegral C X := Algebra.IsAlgebraic.isIntegral
  refine different_eq_zero_of_residueAut_injective hC hX fun Q => ?_
  rw [injective_iff_map_eq_one]
  rintro ⟨σ, hσ_decomp⟩ hσ_res
  exact Subtype.ext (pullbackRestrictHom_injective B C Y X hgen <|
    (restrict_eq_one_of_residueAut_eq_one hB hY hunramY Q hσ_decomp hσ_res
      (pullbackRestrictHom B C Y X σ) (algebraMap_pullbackRestrictHom σ)).trans (map_one _).symm)

/-- **Lemma A.2 (Pullback of unramified abelian covers)**: given an unramified abelian cover
`Y / B` and a base curve morphism `B → C` generating a geometrically irreducible compositum `X`
over `C` (`Algebra.adjoin C (Set.range (algebraMap Y X)) = ⊤`), `X / C` is an unramified
abelian cover, with an injective homomorphism `Gal(X/C) ↪* Gal(Y/B)`. -/
theorem pullbackCompositum_isUnramifiedAbelianCover
    {Fq B C Y X : Type*} [Field Fq] [Finite Fq] [Field B] [Field C] [Field Y] [Field X]
    [Algebra Fq B] [Algebra Fq C] [Algebra Fq Y] [Algebra Fq X]
    [Algebra B C] [Algebra B Y] [Algebra B X] [Algebra C X] [Algebra Y X]
    [IsScalarTower Fq B Y]
    [IsScalarTower Fq C X] [IsScalarTower Fq Y X]
    [IsScalarTower B C X] [IsScalarTower B Y X]
    (hY : IsUnramifiedAbelianCover Fq B Y)
    (hC_ff : TauCeti.IsFunctionField Fq C)
    (hexC : IsIntegrallyClosedIn Fq C) (hexX : IsIntegrallyClosedIn Fq X)
    (hgen : Algebra.adjoin C (Set.range (algebraMap Y X)) = ⊤) :
    IsUnramifiedAbelianCover Fq C X := by
  have := hY.finiteDimensional
  have := hY.isGalois
  have : FiniteDimensional C X :=
    pullbackCompositum_finiteDimensional (B := B) (C := C) (Y := Y) (X := X) hgen
  have : IsGalois C X :=
    pullbackCompositum_isGalois (B := B) (C := C) (Y := Y) (X := X) hgen
  have hX_ff : TauCeti.IsFunctionField Fq X := hC_ff.finite_extension
  exact ⟨hC_ff, hX_ff, hexC, hexX, inferInstance, inferInstance,
    pullbackCompositum_comm hY.comm hgen,
    pullbackCompositum_different_eq_zero hY.isFunctionField_base hC_ff
      hY.isFunctionField_cover hX_ff hY.different_eq_zero hgen⟩

end PullbackOverFq

end Pullback

section EllipticIsogenyCovers

/-! ### Elliptic curve separable isogeny covers

Using `TauCeti`'s translation Galois correspondence (`Isogeny.Kernel`, `Translation.FixedField`,
`OneSubFrobenius`), any separable isogeny `φ : W₁ → W₂` whose kernel consists of `Fq`-rational
points (`Nat.card φ.ker = φ.degree`) yields an unramified abelian cover with Galois group
isomorphic to `Multiplicative φ.ker`. In particular `1 - π_W : W → W` and all its quotients by
rational point subgroups `Φ` yield unramified abelian covers. -/

/-- Any isogeny `φ : W₁ → W₂` over a finite field `Fq` with `Nat.card φ.ker = φ.degree` makes
`W₁.FunctionField` an unramified abelian cover of `φ.fieldPullback.fieldRange`. -/
theorem isUnramifiedAbelianCover_of_isogeny_fieldRange
    {Fq : Type*} [Field Fq] [Finite Fq] [DecidableEq Fq]
    {W₁ W₂ : WeierstrassCurve.Affine Fq} [W₁.IsElliptic] [W₂.IsElliptic]
    (φ : TauCeti.Isogeny W₁ W₂) (hker : Nat.card φ.ker = φ.degree) :
    IsUnramifiedAbelianCover Fq φ.fieldPullback.fieldRange W₁.FunctionField := by
  let L := φ.fieldPullback.fieldRange
  have ⟨hgal, htrans⟩ := φ.card_ker_eq_degree_iff_isGalois_and_forall_exists_translation.mp hker
  have hW₁_ff : TauCeti.IsFunctionField Fq W₁.FunctionField := W₁.isFunctionField
  have hW₂_ff : TauCeti.IsFunctionField Fq W₂.FunctionField := W₂.isFunctionField
  have hL_ff : TauCeti.IsFunctionField Fq L :=
    TauCeti.IsFunctionField.of_isAlgebraic_top (k := Fq) (E := L) (F := W₁.FunctionField) hW₁_ff
  have hexW₁ : IsIntegrallyClosedIn Fq W₁.FunctionField :=
    WeierstrassCurve.Affine.isIntegrallyClosedIn_functionField W₁
  have hexW₂ : IsIntegrallyClosedIn Fq W₂.FunctionField :=
    WeierstrassCurve.Affine.isIntegrallyClosedIn_functionField W₂
  have hexL : IsIntegrallyClosedIn Fq L := isIntegrallyClosedIn_of_isIntegrallyClosedIn_overfield hexW₁
  have hcomm : ∀ σ τ : W₁.FunctionField ≃ₐ[L] W₁.FunctionField, σ * τ = τ * σ := by
    intro σ τ
    have hmem (ρ : W₁.FunctionField ≃ₐ[L] W₁.FunctionField) :
        ρ.restrictScalars Fq ∈ L.fixingSubgroup :=
      (IntermediateField.mem_fixingSubgroup_iff L _).mpr fun z hz => ρ.commutes ⟨z, hz⟩
    obtain ⟨P, hP⟩ := htrans (σ.restrictScalars Fq) (hmem σ)
    obtain ⟨Q, hQ⟩ := htrans (τ.restrictScalars Fq) (hmem τ)
    ext x
    have hmul : W₁.translation P * W₁.translation Q = W₁.translation Q * W₁.translation P := by
      calc W₁.translation P * W₁.translation Q = (W₁.translation Q).trans (W₁.translation P) := rfl
        _ = W₁.translation (Q + P) := (W₁.translation_add Q P).symm
        _ = W₁.translation (P + Q) := by rw [add_comm]
        _ = (W₁.translation P).trans (W₁.translation Q) := W₁.translation_add P Q
        _ = W₁.translation Q * W₁.translation P := rfl
    have hact (ρ : W₁.FunctionField ≃ₐ[L] W₁.FunctionField)
        (R : (W₁.baseChange Fq).toAffine.Point) (hR : W₁.translation R = ρ.restrictScalars Fq)
        (z : W₁.FunctionField) : W₁.translation R z = ρ z :=
      congrArg (fun f : W₁.FunctionField ≃ₐ[Fq] W₁.FunctionField => f z) hR
    calc (σ * τ) x = σ (τ x) := rfl
      _ = W₁.translation P (W₁.translation Q x) := by rw [hact τ Q hQ x, hact σ P hP (τ x)]
      _ = (W₁.translation P * W₁.translation Q) x := rfl
      _ = (W₁.translation Q * W₁.translation P) x := by rw [hmul]
      _ = τ (σ x) := by
          change W₁.translation Q (W₁.translation P x) = _
          rw [hact σ P hP x, hact τ Q hQ (σ x)]
  have hunram : TauCeti.Divisor.different Fq W₁.FunctionField hL_ff = 0 := by
    have hgenusL : TauCeti.genus Fq L = 1 := by
      have hg := genus_eq_of_algEquiv hW₂_ff hL_ff hexW₂ hexL φ.fieldPullback.equivFieldRange
      simpa [WeierstrassCurve.Affine.genus_functionField] using hg.symm
    have hzero : TauCeti.Divisor.degree (TauCeti.Divisor.different Fq W₁.FunctionField hL_ff) = 0 := by
      have hhur := TauCeti.hurwitz_genus_formula_geometricDegree (k := Fq) (k' := Fq)
        hL_ff hW₁_ff hexL hexW₁
      rw [hgenusL, WeierstrassCurve.Affine.genus_functionField] at hhur
      norm_num at hhur; omega
    exact (TauCeti.Divisor.eq_of_le_of_degree_eq W₁.isFunctionField
      (TauCeti.Divisor.different_nonneg Fq W₁.FunctionField hL_ff)
      (by rw [map_zero, hzero])).symm
  exact ⟨hL_ff, hW₁_ff, hexL, hexW₁, inferInstance, hgal, hcomm, hunram⟩

/-- Galois group isomorphism `Multiplicative φ.ker ≃* Gal(F(W₁) / φ^*F(W₂))` for an isogeny
whose kernel points are `Fq`-rational. -/
noncomputable def isogenyGaloisEquivKerFieldRange
    {Fq : Type*} [Field Fq] [DecidableEq Fq]
    {W₁ W₂ : WeierstrassCurve.Affine Fq} [W₁.IsElliptic]
    (φ : TauCeti.Isogeny W₁ W₂) (hker : Nat.card φ.ker = φ.degree) :
    Multiplicative φ.ker ≃* (W₁.FunctionField ≃ₐ[φ.fieldPullback.fieldRange] W₁.FunctionField) :=
  haveI : IsGalois φ.fieldPullback.fieldRange W₁.FunctionField :=
    (φ.card_ker_eq_degree_iff_isGalois_and_forall_exists_translation.mp hker).1
  let toAut : Multiplicative φ.ker →*
      (W₁.FunctionField ≃ₐ[φ.fieldPullback.fieldRange] W₁.FunctionField) :=
    { toFun P :=
        { toRingEquiv :=
            (WeierstrassCurve.Affine.translation W₁
              ((Multiplicative.toAdd P : φ.ker) : (W₁.baseChange Fq).toAffine.Point)).toRingEquiv
          commutes' z := by
            have hz : (Multiplicative.toAdd P : φ.ker).1 ∈
                WeierstrassCurve.Affine.translationFixingSubgroup W₁ φ.fieldPullback.fieldRange := by
              rw [← φ.ker_def]; exact (Multiplicative.toAdd P).2
            rw [WeierstrassCurve.Affine.mem_translationFixingSubgroup_iff] at hz
            exact hz z.1 z.2 }
      map_one' := by ext x; simp
      map_mul' P Q := by
        ext x
        change W₁.translation ((Multiplicative.toAdd P : φ.ker).1 + (Multiplicative.toAdd Q : φ.ker).1) x =
          W₁.translation (Multiplicative.toAdd P : φ.ker).1
            (W₁.translation (Multiplicative.toAdd Q : φ.ker).1 x)
        rw [add_comm, W₁.translation_add]; rfl }
  have hinj : Function.Injective toAut := fun P Q hPQ =>
    Multiplicative.toAdd.injective <| Subtype.ext <| W₁.translation_injective <| AlgEquiv.ext fun x =>
      congrArg (fun f : W₁.FunctionField ≃ₐ[φ.fieldPullback.fieldRange] W₁.FunctionField => f x) hPQ
  have hcard : Nat.card (Multiplicative φ.ker) =
      Nat.card (W₁.FunctionField ≃ₐ[φ.fieldPullback.fieldRange] W₁.FunctionField) := by
    have := φ.finiteDimensional
    rw [IsGalois.card_aut_eq_finrank, ← φ.degree_def, ← hker]
    exact Nat.card_congr (Equiv.refl _)
  letI := Fintype.ofFinite (Multiplicative φ.ker)
  letI := Fintype.ofFinite (W₁.FunctionField ≃ₐ[φ.fieldPullback.fieldRange] W₁.FunctionField)
  MulEquiv.ofBijective toAut
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨hinj, by rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]; exact hcard⟩)

/-- An isogeny `φ : W₁ → W₂` over a finite field `Fq` with `Nat.card φ.ker = φ.degree` makes
`W₁.FunctionField / W₂.FunctionField` an unramified abelian cover when `[Algebra W₂.FunctionField W₁.FunctionField]` agrees with `φ.fieldPullback`. -/
theorem isUnramifiedAbelianCover_of_isogeny
    {Fq : Type*} [Field Fq] [Finite Fq] [DecidableEq Fq]
    {W₁ W₂ : WeierstrassCurve.Affine Fq} [W₁.IsElliptic] [W₂.IsElliptic]
    (φ : TauCeti.Isogeny W₁ W₂) (hker : Nat.card φ.ker = φ.degree)
    [Algebra W₂.FunctionField W₁.FunctionField]
    [IsScalarTower Fq W₂.FunctionField W₁.FunctionField]
    (hφ : ∀ z, algebraMap W₂.FunctionField W₁.FunctionField z = φ.fieldPullback z) :
    IsUnramifiedAbelianCover Fq W₂.FunctionField W₁.FunctionField := by
  refine (isUnramifiedAbelianCover_of_isogeny_fieldRange φ hker).of_base_and_cover_algEquiv
    φ.fieldPullback.equivFieldRange.symm AlgEquiv.refl fun z => ?_
  change (algebraMap (↥φ.fieldPullback.fieldRange) W₁.FunctionField) z =
    (algebraMap W₂.FunctionField W₁.FunctionField) (φ.fieldPullback.equivFieldRange.symm z)
  rw [hφ, ← AlgHom.equivFieldRange_apply_coe φ.fieldPullback,
    φ.fieldPullback.equivFieldRange.apply_symm_apply]; rfl

/-- The `1 - π_W` isogeny on an elliptic curve `W / Fq` defines an unramified abelian cover
over `(oneSubFrobeniusIsogeny W).fieldPullback.fieldRange`. -/
theorem oneSubFrobenius_isUnramifiedAbelianCover
    {Fq : Type*} [Field Fq] [Finite Fq] [DecidableEq Fq]
    (W : WeierstrassCurve.Affine Fq) [W.IsElliptic] :
    IsUnramifiedAbelianCover Fq
      (TauCeti.Isogeny.oneSubFrobeniusIsogeny W).fieldPullback.fieldRange W.FunctionField :=
  isUnramifiedAbelianCover_of_isogeny_fieldRange (TauCeti.Isogeny.oneSubFrobeniusIsogeny W)
    (TauCeti.Isogeny.card_ker_oneSubFrobeniusIsogeny_eq_degree W)

/-- Any finite subgroup `Φ` of `W` defines a Galois subcover `translationFixedField W Φ / L` of
`W.FunctionField / (1 - π_W)^*F(W)`. -/
theorem oneSubFrobenius_le_translationFixedField
    {Fq : Type*} [Field Fq] [Finite Fq] [DecidableEq Fq]
    (W : WeierstrassCurve.Affine Fq) [W.IsElliptic]
    (Φ : AddSubgroup (W.baseChange Fq).toAffine.Point) :
    (TauCeti.Isogeny.oneSubFrobeniusIsogeny W).fieldPullback.fieldRange ≤
      WeierstrassCurve.Affine.translationFixedField W Φ := by
  have hle : Φ ≤ (TauCeti.Isogeny.oneSubFrobeniusIsogeny W).ker := by
    rw [TauCeti.Isogeny.ker_oneSubFrobeniusIsogeny]; exact le_top
  calc (TauCeti.Isogeny.oneSubFrobeniusIsogeny W).fieldPullback.fieldRange
      ≤ WeierstrassCurve.Affine.translationFixedField W
          (TauCeti.Isogeny.oneSubFrobeniusIsogeny W).ker := by
        rw [TauCeti.Isogeny.ker_def]
        exact WeierstrassCurve.Affine.le_translationFixedField_translationFixingSubgroup W _
    _ ≤ WeierstrassCurve.Affine.translationFixedField W Φ :=
        WeierstrassCurve.Affine.translationFixedField_antitone W hle

/-- **Quotient isogeny factoring `1 - π_W`**: for any separable isogeny `μ : W → W'` whose
kernel lies in `W(Fq)` (`Nat.card μ.ker = μ.degree`), `1 - π_W` factors uniquely as `L ∘ μ` for
an isogeny `L : W' → W`. -/
theorem existsUnique_quotient_of_oneSubFrobenius
    {Fq : Type*} [Field Fq] [Finite Fq] [DecidableEq Fq]
    {W W' : WeierstrassCurve.Affine Fq} [W.IsElliptic]
    (μ : TauCeti.Isogeny W W') (hker : Nat.card μ.ker = μ.degree) :
    ∃! L : TauCeti.Isogeny W' W, L.comp μ = TauCeti.Isogeny.oneSubFrobeniusIsogeny W := by
  rw [TauCeti.Isogeny.existsUnique_comp_eq_iff_ker_le hker,
    TauCeti.Isogeny.ker_oneSubFrobeniusIsogeny]
  exact le_top

end EllipticIsogenyCovers

end SectionA1

/-! ## Section A.2: Frobenius elements and functoriality -/

section SectionA2

section SectionA2Frob

variable {Fq C X : Type*} [Field Fq] [Finite Fq] [Field C] [Field X]
  [Algebra Fq C] [Algebra Fq X] [Algebra C X] [IsScalarTower Fq C X]

/-- Shorthand for the Frobenius element `Fr^X_P ∈ Gal(X/C)` of an unramified abelian cover
(Definition A.4). -/
noncomputable def IsUnramifiedAbelianCover.placeFrob
    (hcov : IsUnramifiedAbelianCover Fq C X) (P : TauCeti.Place Fq C) : X ≃ₐ[C] X :=
  haveI : FiniteDimensional C X := hcov.finiteDimensional
  haveI : IsGalois C X := hcov.isGalois
  Kummer.placeFrob hcov.isFunctionField_base hcov.isFunctionField_cover hcov.different_eq_zero P

private theorem residue_placeFrob
    [Algebra.IsIntegral C X] (hcov : IsUnramifiedAbelianCover Fq C X)
    {P : TauCeti.Place Fq C} {Q : TauCeti.Place Fq X} (hQP : Q.restrict Fq C = P)
    (hdecomp : hcov.placeFrob P ∈ Q.integers.decompositionSubgroup C) (a : Q.integers) :
    IsLocalRing.residue Q.integers
        ((⟨hcov.placeFrob P, hdecomp⟩ : Q.integers.decompositionSubgroup C) • a) =
      (IsLocalRing.residue Q.integers a) ^ Nat.card P.ResidueField := by
  have := hcov.finiteDimensional
  have := hcov.isGalois
  have hσ_loc : hcov.placeFrob P = localFrob hcov.isFunctionField_base
      hcov.isFunctionField_cover hcov.different_eq_zero Q :=
    placeFrob_eq_localFrob hcov.isFunctionField_base hcov.isFunctionField_cover hcov.comm
      hcov.different_eq_zero hQP
  have hres := residue_localFrob hcov.isFunctionField_base hcov.isFunctionField_cover
    hcov.different_eq_zero Q a
  rw [hQP] at hres
  rw [← hres]
  exact congrArg (IsLocalRing.residue Q.integers) <| Subtype.ext <|
    congrArg (fun f : X ≃ₐ[C] X => f a.1) hσ_loc

/-- **Lemma A.5 (Characterization of `placeFrob` via residue Frobenius)**: if `Q` lies over
`P = Q ∩ C`, `σ ∈ Gal(X/C)` fixes `Q`, and `σ` acts on `κ(Q)` by `x ↦ x ^ |κ(P)|`, then
`σ = placeFrob P`. -/
theorem placeFrob_eq_of_residue_eq
    [Algebra.IsIntegral C X] (hcov : IsUnramifiedAbelianCover Fq C X)
    {P : TauCeti.Place Fq C} {Q : TauCeti.Place Fq X} (hQ : Q.restrict Fq C = P)
    {σ : X ≃ₐ[C] X} (hσQ : σ ∈ Q.integers.decompositionSubgroup C)
    (hres : ∀ a : Q.integers,
      IsLocalRing.residue Q.integers (⟨σ a.1,
        ((ValuationSubring.mem_decompositionSubgroup_iff Q.integers σ).mp hσQ a.1).mpr a.2⟩ :
          Q.integers) =
        (IsLocalRing.residue Q.integers a) ^ Nat.card (Q.restrict Fq C).ResidueField) :
    σ = hcov.placeFrob P := by
  have := hcov.finiteDimensional
  have := hcov.isGalois
  have hram : TauCeti.Place.ramificationIdx C Q = 1 :=
    (ramificationIdx_eq_one_and_isSeparable_of_different_eq_zero hcov.isFunctionField_base
      hcov.different_eq_zero Q).1
  rw [IsUnramifiedAbelianCover.placeFrob,
    placeFrob_eq_localFrob hcov.isFunctionField_base hcov.isFunctionField_cover hcov.comm
      hcov.different_eq_zero hQ]
  have hloc_mem := localFrob_mem_decompositionSubgroup hcov.isFunctionField_base
    hcov.isFunctionField_cover hcov.different_eq_zero Q
  have hres_eq : residueAut C Q ⟨σ, hσQ⟩ =
      residueAut C Q ⟨localFrob hcov.isFunctionField_base hcov.isFunctionField_cover
        hcov.different_eq_zero Q, hloc_mem⟩ := by
    refine AlgEquiv.ext fun z => ?_
    obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective (R := Q.integers) z
    have hσa : (⟨σ, hσQ⟩ : Q.integers.decompositionSubgroup C) • a =
        ⟨σ a.1, (TauCeti.Place.mem_integers_decompositionSubgroup_apply C Q ⟨σ, hσQ⟩).mpr a.2⟩ :=
      Subtype.ext rfl
    have hloca : (⟨localFrob hcov.isFunctionField_base hcov.isFunctionField_cover hcov.different_eq_zero Q,
          hloc_mem⟩ : Q.integers.decompositionSubgroup C) • a =
        ⟨localFrob hcov.isFunctionField_base hcov.isFunctionField_cover hcov.different_eq_zero Q a.1,
          (TauCeti.Place.mem_integers_decompositionSubgroup_apply C Q
            ⟨localFrob hcov.isFunctionField_base hcov.isFunctionField_cover hcov.different_eq_zero Q,
              hloc_mem⟩).mpr a.2⟩ :=
      Subtype.ext rfl
    rw [residueAut_residue C, residueAut_residue C, hσa, hloca, hres a,
      residue_localFrob hcov.isFunctionField_base hcov.isFunctionField_cover hcov.different_eq_zero Q a]
  exact congrArg Subtype.val ((residueAutEquiv hcov.isFunctionField_base hcov.isFunctionField_cover Q hram).injective hres_eq)

theorem IsUnramifiedAbelianCover.orderOf_placeFrob_eq_relativeDegree
    [Algebra.IsIntegral C X] (hcov : IsUnramifiedAbelianCover Fq C X) {Q : TauCeti.Place Fq X} :
    orderOf (hcov.placeFrob (Q.restrict Fq C)) = TauCeti.Place.relativeDegree Fq C Q := by
  have := hcov.finiteDimensional
  have := hcov.isGalois
  exact Kummer.orderOf_placeFrob_eq_relativeDegree hcov.isFunctionField_base
    hcov.isFunctionField_cover hcov.comm hcov.different_eq_zero

end SectionA2Frob

/-- Conjugating `placeFrob` along a `C`-algebra isomorphism `e : X ≃ₐ[C] X'`. -/
theorem placeFrob_autCongr
    {Fq C X X' : Type*} [Field Fq] [Finite Fq] [Field C] [Field X] [Field X']
    [Algebra Fq C] [Algebra Fq X] [Algebra Fq X'] [Algebra C X] [Algebra C X']
    [IsScalarTower Fq C X] [IsScalarTower Fq C X']
    (hcov : IsUnramifiedAbelianCover Fq C X) (e : X ≃ₐ[C] X') (P : TauCeti.Place Fq C) :
    e.autCongr (hcov.placeFrob P) = (hcov.of_algEquiv e).placeFrob P := by
  have := hcov.finiteDimensional; have := hcov.isGalois
  have hcov' := hcov.of_algEquiv e
  have := hcov'.finiteDimensional; have := hcov'.isGalois
  have : Algebra.IsIntegral C X := Algebra.IsAlgebraic.isIntegral
  have : Algebra.IsIntegral C X' := Algebra.IsAlgebraic.isIntegral
  obtain ⟨Q, hQP⟩ := TauCeti.Place.restrict_surjective_of_finiteDimensional
    hcov.isFunctionField_base hcov.isFunctionField_cover P
  dsimp only at hQP
  let eFq : X ≃ₐ[Fq] X' := e.restrictScalars Fq
  let Q' : TauCeti.Place Fq X' := Q.map eFq
  have hQ'P : Q'.restrict Fq C = P := hQP ▸ TauCeti.Place.restrict_map_restrictScalars Q e
  let σ := hcov.placeFrob P
  have hσ_loc : σ = localFrob hcov.isFunctionField_base hcov.isFunctionField_cover
      hcov.different_eq_zero Q :=
    placeFrob_eq_localFrob hcov.isFunctionField_base hcov.isFunctionField_cover hcov.comm
      hcov.different_eq_zero hQP
  have hσ_decomp : σ ∈ Q.integers.decompositionSubgroup C :=
    hσ_loc ▸ localFrob_mem_decompositionSubgroup hcov.isFunctionField_base
      hcov.isFunctionField_cover hcov.different_eq_zero Q
  have hσ'_decomp : e.autCongr σ ∈ Q'.integers.decompositionSubgroup C := by
    rw [ValuationSubring.mem_decompositionSubgroup_iff]
    intro x'
    simpa [Q', eFq, TauCeti.Place.mem_integers_map_iff] using
      (ValuationSubring.mem_decompositionSubgroup_iff Q.integers σ).mp hσ_decomp (eFq.symm x')
  let eVal : Q'.integers ≃+* Q.integers := (TauCeti.Place.integersEquivMap eFq Q).symm
  have : IsLocalHom eVal.toRingHom := ⟨fun b ⟨a, ha⟩ => isUnit_iff_exists_inv.mpr
    ⟨eVal.symm (a⁻¹ : (Q.integers)ˣ).1, eVal.injective (by
      change ↑a = eVal b at ha
      rw [map_mul, map_one, eVal.apply_symm_apply, ← ha]; exact Units.mul_inv a)⟩⟩
  let φ_res := IsLocalRing.ResidueField.map eVal.toRingHom
  refine placeFrob_eq_of_residue_eq hcov' hQ'P hσ'_decomp fun b => φ_res.injective ?_
  have hres_lhs : φ_res (IsLocalRing.residue Q'.integers
      (⟨(e.autCongr σ) b.1,
        ((ValuationSubring.mem_decompositionSubgroup_iff Q'.integers (e.autCongr σ)).mp
          hσ'_decomp b.1).mpr b.2⟩ : Q'.integers)) =
      IsLocalRing.residue Q.integers
        ((⟨σ, hσ_decomp⟩ : Q.integers.decompositionSubgroup C) • eVal b) := by
    rw [IsLocalRing.ResidueField.map_residue]
    congr 1; ext; dsimp [eVal]
    rw [TauCeti.Place.coe_integersEquivMap_symm, TauCeti.Place.coe_integersEquivMap_symm]
    change e.symm (e (σ (e.symm b.1))) = σ (e.symm b.1); simp
  have hres_rhs : φ_res ((IsLocalRing.residue Q'.integers b) ^
        Nat.card (Q'.restrict Fq C).ResidueField) =
      (IsLocalRing.residue Q.integers (eVal b)) ^ Nat.card P.ResidueField := by
    rw [map_pow, IsLocalRing.ResidueField.map_residue, hQ'P]; rfl
  rw [hres_lhs, hres_rhs]
  exact residue_placeFrob hcov hQP hσ_decomp (eVal b)

section PullbackFrob

variable {Fq B C Y X : Type*} [Field Fq] [Finite Fq] [Field B] [Field C] [Field Y] [Field X]
  [Algebra Fq B] [Algebra Fq C] [Algebra Fq Y] [Algebra Fq X]
  [Algebra B C] [Algebra B Y] [Algebra B X] [Algebra C X] [Algebra Y X]
  [IsScalarTower Fq B C] [IsScalarTower Fq B Y] [IsScalarTower Fq B X]
  [IsScalarTower Fq C X] [IsScalarTower Fq Y X]
  [IsScalarTower B C X] [IsScalarTower B Y X]
  [Algebra.IsIntegral B C]

/-- **Functoriality of Frobenius under pullbacks**: on a compositum pullback `X` of `Y / B`
along `B → C`, for any place `P` of `C`, `(Fr^X_P)|_Y = (Fr^Y_{P ∩ B})^{f(P ∣ P ∩ B)}`. In
particular, for degree-1 places `P`, `(Fr^X_P)|_Y = Fr^Y_{P ∩ B}`. -/
theorem placeFrob_pullback_eq
    (hY : IsUnramifiedAbelianCover Fq B Y)
    (hC_ff : TauCeti.IsFunctionField Fq C)
    (hexC : IsIntegrallyClosedIn Fq C) (hexX : IsIntegrallyClosedIn Fq X)
    (hgen : Algebra.adjoin C (Set.range (algebraMap Y X)) = ⊤)
    (P : TauCeti.Place Fq C) :
    let hX := pullbackCompositum_isUnramifiedAbelianCover hY hC_ff hexC hexX hgen
    have := hY.isGalois
    pullbackRestrictHom B C Y X (hX.placeFrob P) =
      (hY.placeFrob (P.restrict Fq B)) ^ TauCeti.Place.relativeDegree Fq B P := by
  have hX := pullbackCompositum_isUnramifiedAbelianCover hY hC_ff hexC hexX hgen
  have := hY.finiteDimensional; have := hY.isGalois
  have := hX.finiteDimensional; have := hX.isGalois
  have : Algebra.IsIntegral B Y := Algebra.IsAlgebraic.isIntegral
  have : Algebra.IsIntegral C X := Algebra.IsAlgebraic.isIntegral
  have : Algebra.IsAlgebraic Y X :=
    TauCeti.IsFunctionField.isAlgebraic_of_isFunctionField (k := Fq)
      hY.isFunctionField_cover hX.isFunctionField_cover
  have : Algebra.IsIntegral Y X := Algebra.IsAlgebraic.isIntegral
  have : Algebra.IsIntegral B X := Algebra.IsIntegral.trans Y
  obtain ⟨Q, hQP⟩ := TauCeti.Place.restrict_surjective_of_finiteDimensional
    hX.isFunctionField_base hX.isFunctionField_cover P
  dsimp only at hQP
  let Q₀ : TauCeti.Place Fq Y := Q.restrict Fq Y
  have hQ₀P₀ : Q₀.restrict Fq B = P.restrict Fq B := by
    rw [← hQP]; exact (TauCeti.Place.restrict_restrict (F₀ := B) (F₁ := Y) Q).trans
      (TauCeti.Place.restrict_restrict (F₀ := B) (F₁ := C) Q).symm
  let σ := hX.placeFrob P
  let σY := pullbackRestrictHom B C Y X σ
  have hσ_decomp : σ ∈ Q.integers.decompositionSubgroup C := by
    dsimp [σ, IsUnramifiedAbelianCover.placeFrob]
    rw [placeFrob_eq_localFrob hX.isFunctionField_base hX.isFunctionField_cover hX.comm
      hX.different_eq_zero hQP]
    exact localFrob_mem_decompositionSubgroup hX.isFunctionField_base
      hX.isFunctionField_cover hX.different_eq_zero Q
  have hσY_decomp : σY ∈ Q₀.integers.decompositionSubgroup B :=
    restrict_mem_decompositionSubgroup hσ_decomp σY (algebraMap_pullbackRestrictHom σ)
  let τ := hY.placeFrob (P.restrict Fq B)
  have hτ_decomp : τ ∈ Q₀.integers.decompositionSubgroup B := by
    dsimp [τ, IsUnramifiedAbelianCover.placeFrob]
    rw [placeFrob_eq_localFrob hY.isFunctionField_base hY.isFunctionField_cover hY.comm
      hY.different_eq_zero hQ₀P₀]
    exact localFrob_mem_decompositionSubgroup hY.isFunctionField_base
      hY.isFunctionField_cover hY.different_eq_zero Q₀
  let d := TauCeti.Place.relativeDegree Fq B P
  have hpow_decomp : τ ^ d ∈ Q₀.integers.decompositionSubgroup B := Subgroup.pow_mem _ hτ_decomp d
  have hram₀ : TauCeti.Place.ramificationIdx B Q₀ = 1 :=
    (different_eq_zero_iff_forall_ramificationIdx_eq_one hY.isFunctionField_base
      hY.isFunctionField_cover).mp hY.different_eq_zero Q₀
  have hres_eq : residueAut B Q₀ ⟨σY, hσY_decomp⟩ = residueAut B Q₀ ⟨τ ^ d, hpow_decomp⟩ := by
    let ι := valuationIntegersMap (Fq := Fq) (Y := Y) Q
    have : IsLocalHom ι := isLocalHom_valuationIntegersMap Q
    let φ_res : Q₀.ResidueField →+* Q.ResidueField := IsLocalRing.ResidueField.map ι
    refine AlgEquiv.ext fun z => ?_
    obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective (R := Q₀.integers) z
    have hcard_res : Nat.card P.ResidueField = (Nat.card (P.restrict Fq B).ResidueField) ^ d := by
      have : Finite (P.restrict Fq B).ResidueField :=
        finite_residueField hY.isFunctionField_base (P.restrict Fq B)
      have : Finite P.ResidueField := finite_residueField hC_ff P
      let := Fintype.ofFinite (P.restrict Fq B).ResidueField
      let := Fintype.ofFinite P.ResidueField
      simpa [d, TauCeti.Place.relativeDegree_def] using
        Module.card_eq_pow_finrank (K := (P.restrict Fq B).ResidueField) (V := P.ResidueField)
    have hlhs : residueAut B Q₀ ⟨σY, hσY_decomp⟩ (IsLocalRing.residue Q₀.integers a) =
        (IsLocalRing.residue Q₀.integers a) ^ Nat.card P.ResidueField := by
      apply φ_res.injective
      have hcomm : ι ((⟨σY, hσY_decomp⟩ : Q₀.integers.decompositionSubgroup B) • a) =
          (⟨σ, hσ_decomp⟩ : Q.integers.decompositionSubgroup C) • ι a :=
        Subtype.ext (algebraMap_pullbackRestrictHom σ a.1)
      rw [residueAut_residue B, map_pow, IsLocalRing.ResidueField.map_residue,
        IsLocalRing.ResidueField.map_residue, hcomm]
      exact residue_placeFrob hX hQP hσ_decomp (ι a)
    have hrhs : residueAut B Q₀ ⟨τ ^ d, hpow_decomp⟩ (IsLocalRing.residue Q₀.integers a) =
        (IsLocalRing.residue Q₀.integers a) ^ (Nat.card (P.restrict Fq B).ResidueField) ^ d := by
      rw [show (⟨τ ^ d, hpow_decomp⟩ : Q₀.integers.decompositionSubgroup B) =
        (⟨τ, hτ_decomp⟩ : Q₀.integers.decompositionSubgroup B) ^ d from Subtype.ext rfl, map_pow]
      clear hlhs hpow_decomp
      induction d with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', AlgEquiv.mul_apply, ih, map_pow, residueAut_residue B,
          residue_placeFrob hY hQ₀P₀ hτ_decomp a, ← pow_mul, ← pow_succ']
    rw [hlhs, hrhs, hcard_res]
  exact congrArg Subtype.val ((residueAutEquiv hY.isFunctionField_base hY.isFunctionField_cover Q₀ hram₀).injective hres_eq)

theorem placeFrob_pullback_eq_of_degree_eq_one
    (hY : IsUnramifiedAbelianCover Fq B Y)
    (hC_ff : TauCeti.IsFunctionField Fq C)
    (hexC : IsIntegrallyClosedIn Fq C) (hexX : IsIntegrallyClosedIn Fq X)
    (hgen : Algebra.adjoin C (Set.range (algebraMap Y X)) = ⊤)
    {P : TauCeti.Place Fq C} (hP : P.degree = 1) :
    let hX := pullbackCompositum_isUnramifiedAbelianCover hY hC_ff hexC hexX hgen
    have := hY.isGalois
    pullbackRestrictHom B C Y X (hX.placeFrob P) = hY.placeFrob (P.restrict Fq B) := by
  have hmul := TauCeti.Place.degree_eq_degree_restrict_mul_relativeDegree Fq B P
  have hpos := (P.restrict Fq B).one_le_degree_of_isFunctionField hY.isFunctionField_base
  have hrel1 : TauCeti.Place.relativeDegree Fq B P = 1 := by rw [hP] at hmul; nlinarith
  have := hY.isGalois
  exact (placeFrob_pullback_eq hY hC_ff hexC hexX hgen P).trans (by rw [hrel1, pow_one])

end PullbackFrob

section QuotientFunctoriality

/-! ### Lemma A.6(i): Functoriality under quotients `X → M → C` -/

/-- Any intermediate field `M` of an abelian Galois extension `X / C` is normal over `C`. -/
theorem normal_of_abelian
    {C M X : Type*} [Field C] [Field M] [Field X]
    [Algebra C M] [Algebra M X] [Algebra C X] [IsScalarTower C M X]
    [FiniteDimensional C X] [IsGalois C X]
    (hcomm : ∀ σ τ : X ≃ₐ[C] X, σ * τ = τ * σ) :
    Normal C M := by
  let S : IntermediateField C X := (IsScalarTower.toAlgHom C M X).fieldRange
  have : S.fixingSubgroup.Normal := ⟨fun n hn g => by simpa [hcomm g n] using hn⟩
  have hnorm_fix : Normal C (IntermediateField.fixedField S.fixingSubgroup) := inferInstance
  rw [IsGalois.fixedField_fixingSubgroup S] at hnorm_fix
  exact Normal.of_algEquiv (IsScalarTower.toAlgHom C M X).equivFieldRange.symm

/-- An intermediate field `M` between `C` and an unramified abelian cover `X` of `C` is
itself an unramified abelian cover of `C`. -/
theorem quotient_isUnramifiedAbelianCover
    {Fq C M X : Type*} [Field Fq] [Finite Fq] [Field C] [Field M] [Field X]
    [Algebra Fq C] [Algebra Fq M] [Algebra Fq X]
    [Algebra C M] [Algebra M X] [Algebra C X]
    [IsScalarTower Fq C M] [IsScalarTower Fq M X] [IsScalarTower Fq C X] [IsScalarTower C M X]
    (hcov : IsUnramifiedAbelianCover Fq C X) :
    IsUnramifiedAbelianCover Fq C M := by
  have := hcov.finiteDimensional; have := hcov.isGalois
  have : FiniteDimensional C M := FiniteDimensional.left C M X
  have : Normal C M := normal_of_abelian hcov.comm
  have : Algebra.IsSeparable C M := Algebra.isSeparable_tower_bot_of_isSeparable C M X
  have : IsGalois C M := IsGalois.mk
  have hM_ff : TauCeti.IsFunctionField Fq M := hcov.isFunctionField_base.finite_extension
  have hexM : IsIntegrallyClosedIn Fq M :=
    isIntegrallyClosedIn_of_isIntegrallyClosedIn_overfield hcov.isIntegrallyClosed_cover
  have hsurj : Function.Surjective (AlgEquiv.restrictNormalHom (F := C) (K₁ := X) M) :=
    AlgEquiv.restrictNormalHom_surjective X
  have hcommM : ∀ σ τ : M ≃ₐ[C] M, σ * τ = τ * σ := fun σ τ => by
    obtain ⟨σ', rfl⟩ := hsurj σ; obtain ⟨τ', rfl⟩ := hsurj τ
    rw [← map_mul, ← map_mul, hcov.comm]
  have hunramM : TauCeti.Divisor.different Fq M hcov.isFunctionField_base = 0 := by
    rw [different_eq_zero_iff_forall_ramificationIdx_eq_one hcov.isFunctionField_base hM_ff]
    intro Q_M
    have : FiniteDimensional M X := FiniteDimensional.right C M X
    obtain ⟨Q_X, hQX⟩ := TauCeti.Place.restrict_surjective_of_finiteDimensional
      hM_ff hcov.isFunctionField_cover Q_M
    dsimp only at hQX
    have h1 : TauCeti.Place.ramificationIdx C Q_X = 1 :=
      (different_eq_zero_iff_forall_ramificationIdx_eq_one hcov.isFunctionField_base
        hcov.isFunctionField_cover).mp hcov.different_eq_zero Q_X
    rw [← hQX]
    exact ((TauCeti.Place.ramificationIdx_eq_one_iff_ramificationIdx_eq_one_and_restrict
      (k₁ := Fq) (F₀ := C) (F₁ := M) Q_X).mp h1).2
  exact ⟨hcov.isFunctionField_base, hM_ff, hcov.isIntegrallyClosed_base, hexM,
    inferInstance, inferInstance, hcommM, hunramM⟩

/-- **Lemma A.6(i) (Functoriality under quotients)**: for any intermediate cover `C ⊆ M ⊆ X`,
restricting `Fr^X_P` to `M` yields `Fr^M_P`. -/
theorem lemma_A_6_i
    {Fq C M X : Type*} [Field Fq] [Finite Fq] [Field C] [Field M] [Field X]
    [Algebra Fq C] [Algebra Fq M] [Algebra Fq X]
    [Algebra C M] [Algebra M X] [Algebra C X]
    [IsScalarTower Fq C M] [IsScalarTower Fq M X] [IsScalarTower Fq C X] [IsScalarTower C M X]
    (hcov : IsUnramifiedAbelianCover Fq C X) (P : TauCeti.Place Fq C) :
    let hM := quotient_isUnramifiedAbelianCover (M := M) hcov
    have := hcov.finiteDimensional
    have := hcov.isGalois
    have := hM.isGalois
    AlgEquiv.restrictNormalHom (F := C) (K₁ := X) M (hcov.placeFrob P) = hM.placeFrob P := by
  have hM := quotient_isUnramifiedAbelianCover (M := M) hcov
  have := hcov.finiteDimensional; have := hcov.isGalois
  have := hM.finiteDimensional; have := hM.isGalois
  have : FiniteDimensional M X := FiniteDimensional.right C M X
  have : Algebra.IsIntegral M X := Algebra.IsAlgebraic.isIntegral
  have : Algebra.IsIntegral C M := Algebra.IsAlgebraic.isIntegral
  have : Algebra.IsIntegral C X := Algebra.IsAlgebraic.isIntegral
  obtain ⟨Q, hQP⟩ := TauCeti.Place.restrict_surjective_of_finiteDimensional
    hcov.isFunctionField_base hcov.isFunctionField_cover P
  dsimp only at hQP
  let Q_M : TauCeti.Place Fq M := Q.restrict Fq M
  have hQ_MP : Q_M.restrict Fq C = P :=
    (TauCeti.Place.restrict_restrict (F₀ := C) (F₁ := M) Q).trans hQP
  let σ : X ≃ₐ[C] X := hcov.placeFrob P
  let σ_M : M ≃ₐ[C] M := AlgEquiv.restrictNormalHom (F := C) (K₁ := X) M σ
  have hσ_decomp : σ ∈ Q.integers.decompositionSubgroup C := by
    dsimp [σ, IsUnramifiedAbelianCover.placeFrob]
    rw [placeFrob_eq_localFrob hcov.isFunctionField_base hcov.isFunctionField_cover hcov.comm
      hcov.different_eq_zero hQP]
    exact localFrob_mem_decompositionSubgroup hcov.isFunctionField_base
      hcov.isFunctionField_cover hcov.different_eq_zero Q
  have hσM_decomp : σ_M ∈ Q_M.integers.decompositionSubgroup C :=
    restrict_mem_decompositionSubgroup hσ_decomp σ_M (AlgEquiv.restrictNormal_commutes σ M)
  let ι := valuationIntegersMap (Fq := Fq) (Y := M) Q
  have : IsLocalHom ι := isLocalHom_valuationIntegersMap Q
  let φ_res : Q_M.ResidueField →+* Q.ResidueField := IsLocalRing.ResidueField.map ι
  refine placeFrob_eq_of_residue_eq hM hQ_MP hσM_decomp fun a => φ_res.injective ?_
  have hleft : φ_res (IsLocalRing.residue Q_M.integers
      (⟨σ_M a.1, ((ValuationSubring.mem_decompositionSubgroup_iff Q_M.integers σ_M).mp
        hσM_decomp a.1).mpr a.2⟩ : Q_M.integers)) =
      IsLocalRing.residue Q.integers
        ((⟨σ, hσ_decomp⟩ : Q.integers.decompositionSubgroup C) • ι a) := by
    rw [IsLocalRing.ResidueField.map_residue]
    exact congrArg (IsLocalRing.residue Q.integers) (Subtype.ext (AlgEquiv.restrictNormal_commutes σ M a.1))
  have hright : φ_res ((IsLocalRing.residue Q_M.integers a) ^ Nat.card (Q_M.restrict Fq C).ResidueField) =
      (IsLocalRing.residue Q.integers (ι a)) ^ Nat.card P.ResidueField := by
    rw [map_pow, IsLocalRing.ResidueField.map_residue, hQ_MP]
  rw [hleft, hright]
  exact residue_placeFrob hcov hQP hσ_decomp (ι a)

section QuotientFixedField

variable {Fq C X : Type*} [Field Fq] [Finite Fq] [Field C] [Field X]
  [Algebra Fq C] [Algebra Fq X] [Algebra C X] [IsScalarTower Fq C X]

/-- Fixed field `X^H` of any subgroup `H ≤ Gal(X/C)` is an unramified abelian cover of `C`. -/
theorem fixedField_isUnramifiedAbelianCover
    (hcov : IsUnramifiedAbelianCover Fq C X) (H : Subgroup (X ≃ₐ[C] X)) :
    IsUnramifiedAbelianCover Fq C (IntermediateField.fixedField H) :=
  quotient_isUnramifiedAbelianCover (M := IntermediateField.fixedField H) hcov

/-- **Lemma A.6(i) (Fixed-field / quotient group form)**: under the Galois quotient
isomorphism `Gal(X/C) ⧸ H ≃* Gal(X^H / C)`, the coset of `Fr^X_P` maps to `Fr^{X^H}_P`. -/
theorem lemma_A_6_i_fixedField
    (hcov : IsUnramifiedAbelianCover Fq C X) (H : Subgroup (X ≃ₐ[C] X))
    (P : TauCeti.Place Fq C) :
    let hM := fixedField_isUnramifiedAbelianCover hcov H
    have := hcov.finiteDimensional
    have := hcov.isGalois
    have : H.Normal := ⟨fun n hn g => by simpa [hcov.comm g n] using hn⟩
    IsGalois.normalAutEquivQuotient H (QuotientGroup.mk (hcov.placeFrob P)) = hM.placeFrob P := by
  have := hcov.finiteDimensional; have := hcov.isGalois
  have : H.Normal := ⟨fun n hn g => by simpa [hcov.comm g n] using hn⟩
  exact lemma_A_6_i (M := IntermediateField.fixedField H) hcov P

/-- **`Fr^X_P ∈ H` iff `Fr^{X^H}_P = 1`**: characterization of splitting in the intermediate
quotient cover `X^H / C`. -/
theorem placeFrob_mem_subgroup_iff
    (hcov : IsUnramifiedAbelianCover Fq C X) (H : Subgroup (X ≃ₐ[C] X))
    (P : TauCeti.Place Fq C) :
    hcov.placeFrob P ∈ H ↔ (fixedField_isUnramifiedAbelianCover hcov H).placeFrob P = 1 := by
  have := hcov.finiteDimensional; have := hcov.isGalois
  have : H.Normal := ⟨fun n hn g => by simpa [hcov.comm g n] using hn⟩
  rw [← lemma_A_6_i_fixedField hcov H P,
    map_eq_one_iff _ (IsGalois.normalAutEquivQuotient H).injective, QuotientGroup.eq_one_iff]

end QuotientFixedField

end QuotientFunctoriality

section CompositumFunctoriality

/-! ### Lemma A.6(ii): Functoriality under fiber products / composita `X₁ ⊔ X₂ → C` -/

theorem compositum_finiteDimensional
    {C Ω : Type*} [Field C] [Field Ω] [Algebra C Ω]
    (X₁ X₂ : IntermediateField C Ω) [FiniteDimensional C X₁] [FiniteDimensional C X₂] :
    FiniteDimensional C ↥(X₁ ⊔ X₂) :=
  IntermediateField.finiteDimensional_sup X₁ X₂

theorem compositum_isGalois
    {C Ω : Type*} [Field C] [Field Ω] [Algebra C Ω]
    (X₁ X₂ : IntermediateField C Ω)
    [IsGalois C X₁] [IsGalois C X₂] :
    IsGalois C ↥(X₁ ⊔ X₂) :=
  inferInstance

theorem compositum_comm
    {C Ω : Type*} [Field C] [Field Ω] [Algebra C Ω]
    (X₁ X₂ : IntermediateField C Ω) [Normal C X₁] [Normal C X₂]
    (hcomm₁ : ∀ σ τ : X₁ ≃ₐ[C] X₁, σ * τ = τ * σ)
    (hcomm₂ : ∀ σ τ : X₂ ≃ₐ[C] X₂, σ * τ = τ * σ) :
    ∀ σ τ : ↥(X₁ ⊔ X₂) ≃ₐ[C] ↥(X₁ ⊔ X₂), σ * τ = τ * σ := fun σ τ => by
  apply IntermediateField.restrictNormalHomSupProd_injective X₁ X₂
  rw [map_mul, map_mul]
  ext1 <;> [exact hcomm₁ _ _; exact hcomm₂ _ _]

section CompositumOverFq

variable {Fq C Ω : Type*} [Field Fq] [Finite Fq] [Field C] [Field Ω]
  [Algebra Fq C] [Algebra Fq Ω] [Algebra C Ω] [IsScalarTower Fq C Ω]
  {X₁ X₂ : IntermediateField C Ω}

theorem compositum_different_eq_zero
    (h₁ : IsUnramifiedAbelianCover Fq C X₁) (h₂ : IsUnramifiedAbelianCover Fq C X₂) :
    have := h₁.finiteDimensional
    have := h₂.finiteDimensional
    have := h₁.isGalois
    have := h₂.isGalois
    have := compositum_finiteDimensional X₁ X₂
    have := compositum_isGalois X₁ X₂
    TauCeti.Divisor.different Fq ↥(X₁ ⊔ X₂) h₁.isFunctionField_base = 0 := by
  have := h₁.finiteDimensional; have := h₂.finiteDimensional
  have := h₁.isGalois; have := h₂.isGalois
  have := compositum_finiteDimensional X₁ X₂; have := compositum_isGalois X₁ X₂
  have hZ_ff : TauCeti.IsFunctionField Fq ↥(X₁ ⊔ X₂) := h₁.isFunctionField_base.finite_extension
  have : Algebra.IsIntegral C ↥(X₁ ⊔ X₂) := Algebra.IsAlgebraic.isIntegral
  refine different_eq_zero_of_residueAut_injective h₁.isFunctionField_base hZ_ff fun Q => ?_
  rw [injective_iff_map_eq_one]
  rintro ⟨σ, hσ_decomp⟩ hσ_res
  let E_fix : IntermediateField C ↥(X₁ ⊔ X₂) :=
    { carrier := {z | σ z = z}
      mul_mem' {a b} ha hb := by dsimp at ha hb ⊢; rw [map_mul, ha, hb]
      one_mem' := map_one σ
      add_mem' {a b} ha hb := by dsimp at ha hb ⊢; rw [map_add, ha, hb]
      zero_mem' := map_zero σ
      algebraMap_mem' c := σ.commutes c
      inv_mem' {a} ha := by dsimp at ha ⊢; rw [map_inv₀, ha] }
  let E_Ω : IntermediateField C Ω := E_fix.map (IsScalarTower.toAlgHom C ↥(X₁ ⊔ X₂) Ω)
  have step {Y : IntermediateField C Ω} (hY : IsUnramifiedAbelianCover Fq C Y)
      (hle : Y ≤ X₁ ⊔ X₂) [FiniteDimensional C Y] [IsGalois C Y] : Y ≤ E_Ω := by
    let : Algebra Y ↥(X₁ ⊔ X₂) := (IntermediateField.inclusion hle).toAlgebra
    have : IsScalarTower Fq Y ↥(X₁ ⊔ X₂) := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have : IsScalarTower C Y ↥(X₁ ⊔ X₂) := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have : FiniteDimensional Y ↥(X₁ ⊔ X₂) := FiniteDimensional.right C Y ↥(X₁ ⊔ X₂)
    have : Algebra.IsIntegral Y ↥(X₁ ⊔ X₂) := Algebra.IsAlgebraic.isIntegral
    have h1 := restrict_eq_one_of_residueAut_eq_one hY.isFunctionField_base hY.isFunctionField_cover
      hY.different_eq_zero Q hσ_decomp hσ_res (AlgEquiv.restrictNormalHom Y σ)
      (AlgEquiv.restrictNormal_commutes σ Y)
    intro y hy
    have h2 := congrArg (fun φ : Y ≃ₐ[C] Y => algebraMap Y ↥(X₁ ⊔ X₂) (φ ⟨y, hy⟩)) h1
    change algebraMap Y ↥(X₁ ⊔ X₂) (AlgEquiv.restrictNormal σ Y ⟨y, hy⟩) =
      algebraMap Y ↥(X₁ ⊔ X₂) ⟨y, hy⟩ at h2
    rw [AlgEquiv.restrictNormal_commutes] at h2
    exact ⟨⟨y, hle hy⟩, h2, rfl⟩
  have hle : X₁ ⊔ X₂ ≤ E_Ω := sup_le (step h₁ le_sup_left) (step h₂ le_sup_right)
  exact Subtype.ext (AlgEquiv.ext fun z => by
    obtain ⟨w, hw, hwz⟩ := hle z.2
    rw [← Subtype.ext hwz]; exact hw)

/-- Compositum `X₁ ⊔ X₂` of two unramified abelian covers `X₁, X₂` of `C` inside an overfield
`Ω` (assuming `IsIntegrallyClosedIn Fq ↥(X₁ ⊔ X₂)`, i.e. geometric irreducibility of the
fiber product) is an unramified abelian cover of `C`. -/
theorem compositum_isUnramifiedAbelianCover
    (h₁ : IsUnramifiedAbelianCover Fq C X₁) (h₂ : IsUnramifiedAbelianCover Fq C X₂)
    (hexZ : IsIntegrallyClosedIn Fq ↥(X₁ ⊔ X₂)) :
    IsUnramifiedAbelianCover Fq C ↥(X₁ ⊔ X₂) := by
  have := h₁.finiteDimensional; have := h₂.finiteDimensional
  have := h₁.isGalois; have := h₂.isGalois
  have := compositum_finiteDimensional X₁ X₂; have := compositum_isGalois X₁ X₂
  exact ⟨h₁.isFunctionField_base, h₁.isFunctionField_base.finite_extension,
    h₁.isIntegrallyClosed_base, hexZ, inferInstance, inferInstance,
    compositum_comm X₁ X₂ h₁.comm h₂.comm, compositum_different_eq_zero h₁ h₂⟩

/-- **Lemma A.6(ii) (Functoriality under fiber products / composita)**: for a compositum
`Z = X₁ ⊔ X₂` over `C`, the restriction map `Gal(Z/C) ↪* Gal(X₁/C) × Gal(X₂/C)` sends `Fr^Z_P`
to `(Fr^{X₁}_P, Fr^{X₂}_P)`. -/
theorem lemma_A_6_ii
    (h₁ : IsUnramifiedAbelianCover Fq C X₁) (h₂ : IsUnramifiedAbelianCover Fq C X₂)
    (hexZ : IsIntegrallyClosedIn Fq ↥(X₁ ⊔ X₂)) (P : TauCeti.Place Fq C) :
    let hZ := compositum_isUnramifiedAbelianCover h₁ h₂ hexZ
    have := h₁.isGalois
    have := h₂.isGalois
    IntermediateField.restrictNormalHomSupProd X₁ X₂ (hZ.placeFrob P) =
      (h₁.placeFrob P, h₂.placeFrob P) := by
  have := h₁.finiteDimensional; have := h₂.finiteDimensional
  have := h₁.isGalois; have := h₂.isGalois
  have hZ := compositum_isUnramifiedAbelianCover h₁ h₂ hexZ
  have hq₁ : (IntermediateField.restrictNormalHomSupProd X₁ X₂ (hZ.placeFrob P)).1 = h₁.placeFrob P := by
    let : Algebra X₁ ↥(X₁ ⊔ X₂) := (IntermediateField.inclusion le_sup_left).toAlgebra
    have : IsScalarTower Fq X₁ ↥(X₁ ⊔ X₂) := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have : IsScalarTower C X₁ ↥(X₁ ⊔ X₂) := IsScalarTower.of_algebraMap_eq fun _ => rfl
    exact lemma_A_6_i (M := X₁) hZ P
  have hq₂ : (IntermediateField.restrictNormalHomSupProd X₁ X₂ (hZ.placeFrob P)).2 = h₂.placeFrob P := by
    let : Algebra X₂ ↥(X₁ ⊔ X₂) := (IntermediateField.inclusion le_sup_right).toAlgebra
    have : IsScalarTower Fq X₂ ↥(X₁ ⊔ X₂) := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have : IsScalarTower C X₂ ↥(X₁ ⊔ X₂) := IsScalarTower.of_algebraMap_eq fun _ => rfl
    exact lemma_A_6_i (M := X₂) hZ P
  ext1 <;> [exact hq₁; exact hq₂]

end CompositumOverFq

/-- When `X₁` and `X₂` are linearly disjoint over `C`, `Gal((X₁ ⊔ X₂)/C) ≃* Gal(X₁/C) × Gal(X₂/C)`. -/
noncomputable def compositumGaloisEquivProd
    {C Ω : Type*} [Field C] [Field Ω] [Algebra C Ω]
    (X₁ X₂ : IntermediateField C Ω) [FiniteDimensional C X₁] [FiniteDimensional C X₂]
    [IsGalois C X₁] [IsGalois C X₂] (hld : X₁.LinearDisjoint X₂) :
    (↥(X₁ ⊔ X₂) ≃ₐ[C] ↥(X₁ ⊔ X₂)) ≃* (X₁ ≃ₐ[C] X₁) × (X₂ ≃ₐ[C] X₂) :=
  haveI : IsGalois C ↥(X₁ ⊔ X₂) := compositum_isGalois X₁ X₂
  have hcard : Nat.card (↥(X₁ ⊔ X₂) ≃ₐ[C] ↥(X₁ ⊔ X₂)) =
      Nat.card ((X₁ ≃ₐ[C] X₁) × (X₂ ≃ₐ[C] X₂)) := by
    rw [IsGalois.card_aut_eq_finrank C ↥(X₁ ⊔ X₂), Nat.card_prod,
      IsGalois.card_aut_eq_finrank C X₁, IsGalois.card_aut_eq_finrank C X₂, hld.finrank_sup]
  letI := Fintype.ofFinite (↥(X₁ ⊔ X₂) ≃ₐ[C] ↥(X₁ ⊔ X₂))
  letI := Fintype.ofFinite ((X₁ ≃ₐ[C] X₁) × (X₂ ≃ₐ[C] X₂))
  MulEquiv.ofBijective (IntermediateField.restrictNormalHomSupProd X₁ X₂)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨IntermediateField.restrictNormalHomSupProd_injective X₁ X₂, by simpa using hcard⟩)

end CompositumFunctoriality

end SectionA2

/-! ## Section A.3: Point counting and Chebotarev's density theorem -/

section SectionA3

section SectionA3Subgroup

variable {Fq C X : Type*} [Field Fq] [Finite Fq] [Field C] [Field X]
  [Algebra Fq C] [Algebra Fq X] [Algebra C X] [IsScalarTower Fq C X]
  (hcov : IsUnramifiedAbelianCover Fq C X) (H : Subgroup (X ≃ₐ[C] X))

/-- **Exact degree-one place count in the quotient cover `X^H / C`**:
`#X^H(Fq) = [Gal(X/C) : H] * #{P ∈ Deg_1(C) : Fr^X_P ∈ H}`. -/
theorem cardDegOnePlaces_fixedField_eq :
    cardDegOnePlaces Fq (IntermediateField.fixedField H) =
      H.index * Nat.card {P : TauCeti.Place Fq C // P.degree = 1 ∧ hcov.placeFrob P ∈ H} := by
  classical
  have := hcov.finiteDimensional; have := hcov.isGalois
  let M := IntermediateField.fixedField H
  have hM := fixedField_isUnramifiedAbelianCover hcov H
  have := hM.finiteDimensional; have := hM.isGalois
  have : Algebra.IsIntegral C M := Algebra.IsAlgebraic.isIntegral
  have : H.Normal := ⟨fun n hn g => by simpa [hcov.comm g n] using hn⟩
  have hindex : Module.finrank C M = H.index := by
    rw [← hM.card_gal_eq_finrank, ← Nat.card_congr (IsGalois.normalAutEquivQuotient H).toEquiv]
    exact H.index_eq_card.symm
  let S : Set (TauCeti.Place Fq C) := {P | P.degree = 1 ∧ hcov.placeFrob P ∈ H}
  let T : Set (TauCeti.Place Fq M) := {Q | Q.degree = 1}
  have hS_fin : S.Finite :=
    (finite_setOf_degree_eq_one Fq C hcov.isFunctionField_base).subset fun _ hP => hP.1
  have hT_fin : T.Finite := finite_setOf_degree_eq_one Fq M hM.isFunctionField_cover
  have hmem_T : ∀ Q : TauCeti.Place Fq M, Q ∈ T ↔ Q.restrict Fq C ∈ S := fun Q => by
    simp only [T, S, Set.mem_ofPred_eq]
    refine ⟨fun hQ1 => ?_, fun ⟨hP1, hmemH⟩ => ?_⟩
    · have hle := TauCeti.Place.degree_restrict_le Fq C Q
      have hpos := (Q.restrict Fq C).one_le_degree_of_isFunctionField hcov.isFunctionField_base
      have hP1 : (Q.restrict Fq C).degree = 1 := by omega
      have hmul := TauCeti.Place.degree_eq_degree_restrict_mul_relativeDegree Fq C Q
      rw [hQ1, hP1, one_mul] at hmul
      have hord := hM.orderOf_placeFrob_eq_relativeDegree (Q := Q)
      rw [← hmul, orderOf_eq_one_iff] at hord
      exact ⟨hP1, (placeFrob_mem_subgroup_iff hcov H (Q.restrict Fq C)).mpr hord⟩
    · have hord := hM.orderOf_placeFrob_eq_relativeDegree (Q := Q)
      rw [(placeFrob_mem_subgroup_iff hcov H (Q.restrict Fq C)).mp hmemH, orderOf_one] at hord
      rw [TauCeti.Place.degree_eq_degree_restrict_mul_relativeDegree Fq C Q, hP1, ← hord, mul_one]
  have hfibre_card : ∀ P ∈ S,
      {Q : TauCeti.Place Fq M | Q.restrict Fq C = P}.ncard = H.index := fun P hP => by
    obtain ⟨Q, hQ⟩ := TauCeti.Place.restrict_surjective_of_finiteDimensional
      hM.isFunctionField_base hM.isFunctionField_cover P
    dsimp only at hQ
    have hram : TauCeti.Place.ramificationIdx C Q = 1 :=
      (ramificationIdx_eq_one_and_isSeparable_of_different_eq_zero hM.isFunctionField_base
        hM.different_eq_zero Q).1
    have hFrobM : hM.placeFrob (Q.restrict Fq C) = 1 :=
      hQ ▸ (placeFrob_mem_subgroup_iff hcov H P).mp hP.2
    have hrel : TauCeti.Place.relativeDegree Fq C Q = 1 := by
      rw [← hM.orderOf_placeFrob_eq_relativeDegree (Q := Q), hFrobM, orderOf_one]
    have hfund := TauCeti.Place.ncard_mul_ramificationIdx_mul_relativeDegree_eq_finrank (k := Fq) (F := C) Q
    simp only [hQ, hram, hrel, mul_one] at hfund
    exact hfund.trans hindex
  let _ := hS_fin.fintype; let _ := hT_fin.fintype
  have hfib_fin : ∀ P : TauCeti.Place Fq C,
      {Q : TauCeti.Place Fq M | Q.restrict Fq C = P}.Finite := fun P =>
    TauCeti.Place.finite_setOf_restrict_eq Fq C (k' := Fq) (F' := M) P
  let _ := fun P => (hfib_fin P).fintype
  have hS_eq : Nat.card {P : TauCeti.Place Fq C // P.degree = 1 ∧ hcov.placeFrob P ∈ H} =
      hS_fin.toFinset.card := by
    rw [← Set.ncard_eq_toFinset_card S hS_fin, ← Nat.card_coe_set_eq]; rfl
  rw [cardDegOnePlaces_eq_ncard, Set.ncard_eq_toFinset_card T hT_fin, hS_eq]
  have hbiUnion : hT_fin.toFinset = hS_fin.toFinset.biUnion fun P => (hfib_fin P).toFinset := by
    ext Q; simp only [Set.Finite.mem_toFinset, Finset.mem_biUnion]; rw [hmem_T Q]
    exact ⟨fun h => ⟨Q.restrict Fq C, h, rfl⟩, fun ⟨P, hPS, hPQ⟩ => hPQ ▸ hPS⟩
  rw [hbiUnion, Finset.card_biUnion]
  · calc ∑ P ∈ hS_fin.toFinset, (hfib_fin P).toFinset.card
        = ∑ P ∈ hS_fin.toFinset, H.index := Finset.sum_congr rfl fun P hP => by
            rw [← Set.ncard_eq_toFinset_card _ (hfib_fin P)]; exact hfibre_card P (hS_fin.mem_toFinset.mp hP)
      _ = H.index * hS_fin.toFinset.card := by rw [Finset.sum_const, mul_comm]; rfl
  · intro P₁ _ P₂ _ hne
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro Q hQ1 hQ2
    simp only [Set.Finite.mem_toFinset] at hQ1 hQ2
    exact hne (hQ1.symm.trans hQ2)

/-- **Sharp Chebotarev estimate**: with the exact Hurwitz factor `1 - |H|/|Gal(X/C)|`. -/
theorem lemma_A_7_sharp :
    |(Nat.card {P : TauCeti.Place Fq C // P.degree = 1 ∧ hcov.placeFrob P ∈ H} : ℝ) -
        ((Nat.card H : ℝ) / (Nat.card (X ≃ₐ[C] X) : ℝ)) * (cardDegOnePlaces Fq C : ℝ)| ≤
      (1 - (Nat.card H : ℝ) / (Nat.card (X ≃ₐ[C] X) : ℝ)) *
        (2 * (TauCeti.genus Fq C : ℝ) - 2) * Real.sqrt (Nat.card Fq) := by
  have := hcov.finiteDimensional; have := hcov.isGalois
  let M := IntermediateField.fixedField H
  have hM := fixedField_isUnramifiedAbelianCover hcov H
  have hcard_eq := cardDegOnePlaces_fixedField_eq hcov H
  have hmul_idx : Nat.card H * H.index = Nat.card (X ≃ₐ[C] X) := Subgroup.card_mul_index H
  have hgal_pos : 0 < Nat.card (X ≃ₐ[C] X) := hcov.card_gal_pos
  have hidx_pos : 0 < H.index := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hmul_idx; omega
  have hidx_real_pos : (0 : ℝ) < (H.index : ℝ) := by exact_mod_cast hidx_pos
  have hratio : (Nat.card H : ℝ) / (Nat.card (X ≃ₐ[C] X) : ℝ) = 1 / (H.index : ℝ) := by
    have hmul_r : (Nat.card H : ℝ) * (H.index : ℝ) = (Nat.card (X ≃ₐ[C] X) : ℝ) := by exact_mod_cast hmul_idx
    rw [div_eq_div_iff (by positivity) hidx_real_pos.ne', one_mul, hmul_r]
  have hgalM_eq_idx : Nat.card (M ≃ₐ[C] M) = H.index := by
    have : H.Normal := ⟨fun n hn g => by simpa [hcov.comm g n] using hn⟩
    rw [← Nat.card_congr (IsGalois.normalAutEquivQuotient H).toEquiv]
    exact H.index_eq_card.symm
  have hhur := hM.hurwitz; rw [hgalM_eq_idx] at hhur
  have hgenus_diff : 2 * ((TauCeti.genus Fq M : ℝ) - (TauCeti.genus Fq C : ℝ)) =
      ((H.index : ℝ) - 1) * (2 * (TauCeti.genus Fq C : ℝ) - 2) := by
    have hhur_r : 2 * (TauCeti.genus Fq M : ℝ) - 2 =
        (H.index : ℝ) * (2 * (TauCeti.genus Fq C : ℝ) - 2) := by exact_mod_cast hhur
    linarith
  have hweil := hM.relative_weil_bound
  rw [hcard_eq, Nat.cast_mul, hgenus_diff] at hweil
  have hdiv := div_le_div_of_nonneg_right hweil hidx_real_pos.le
  rw [hratio]
  have hsub_eq : (Nat.card {P : TauCeti.Place Fq C // P.degree = 1 ∧ hcov.placeFrob P ∈ H} : ℝ) -
        1 / (H.index : ℝ) * (cardDegOnePlaces Fq C : ℝ) =
      ((H.index : ℝ) * (Nat.card {P : TauCeti.Place Fq C // P.degree = 1 ∧ hcov.placeFrob P ∈ H} : ℝ) -
        (cardDegOnePlaces Fq C : ℝ)) / (H.index : ℝ) := by field_simp [hidx_real_pos.ne']
  have hRHS : ((H.index : ℝ) - 1) * (2 * (TauCeti.genus Fq C : ℝ) - 2) * Real.sqrt (Nat.card Fq) /
        (H.index : ℝ) =
      (1 - 1 / (H.index : ℝ)) * (2 * (TauCeti.genus Fq C : ℝ) - 2) * Real.sqrt (Nat.card Fq) := by
    field_simp [hidx_real_pos.ne']
  rwa [hsub_eq, abs_div, abs_of_pos hidx_real_pos, ← hRHS]

/-- **Lemma A.7 (Chebotarev density estimate for unramified abelian covers)**:
for `1 ≤ g_C` and any subgroup `H ≤ Gal(X/C)`,
`#{P ∈ Deg_1(C) : Fr^X_P ∈ H}` is within `(2 * g_C - 2) * √q` of `(|H| / |Gal(X/C)|) * #Deg_1(C)`. -/
theorem lemma_A_7 (hg : 1 ≤ TauCeti.genus Fq C) :
    |(Nat.card {P : TauCeti.Place Fq C // P.degree = 1 ∧ hcov.placeFrob P ∈ H} : ℝ) -
        ((Nat.card H : ℝ) / (Nat.card (X ≃ₐ[C] X) : ℝ)) * (cardDegOnePlaces Fq C : ℝ)| ≤
      (2 * (TauCeti.genus Fq C : ℝ) - 2) * Real.sqrt (Nat.card Fq) := by
  have hg1 : (1 : ℝ) ≤ (TauCeti.genus Fq C : ℝ) := by exact_mod_cast hg
  have hfactor_le : 1 - (Nat.card H : ℝ) / (Nat.card (X ≃ₐ[C] X) : ℝ) ≤ 1 := by
    have : (0 : ℝ) ≤ (Nat.card H : ℝ) / (Nat.card (X ≃ₐ[C] X) : ℝ) := by positivity
    linarith
  have hg_nonneg : (0 : ℝ) ≤ (2 * (TauCeti.genus Fq C : ℝ) - 2) * Real.sqrt (Nat.card Fq) :=
    mul_nonneg (by linarith) (Real.sqrt_nonneg _)
  calc |(Nat.card {P : TauCeti.Place Fq C // P.degree = 1 ∧ hcov.placeFrob P ∈ H} : ℝ) -
        ((Nat.card H : ℝ) / (Nat.card (X ≃ₐ[C] X) : ℝ)) * (cardDegOnePlaces Fq C : ℝ)|
      ≤ (1 - (Nat.card H : ℝ) / (Nat.card (X ≃ₐ[C] X) : ℝ)) *
          ((2 * (TauCeti.genus Fq C : ℝ) - 2) * Real.sqrt (Nat.card Fq)) := by
          simpa [mul_assoc] using lemma_A_7_sharp hcov H
    _ ≤ 1 * ((2 * (TauCeti.genus Fq C : ℝ) - 2) * Real.sqrt (Nat.card Fq)) :=
          mul_le_mul_of_nonneg_right hfactor_le hg_nonneg
    _ = (2 * (TauCeti.genus Fq C : ℝ) - 2) * Real.sqrt (Nat.card Fq) := one_mul _

/-- Index form of **Lemma A.7**: density written as `1 / H.index`. -/
theorem lemma_A_7_index (hg : 1 ≤ TauCeti.genus Fq C) :
    |(Nat.card {P : TauCeti.Place Fq C // P.degree = 1 ∧ hcov.placeFrob P ∈ H} : ℝ) -
        (cardDegOnePlaces Fq C : ℝ) / (H.index : ℝ)| ≤
      (2 * (TauCeti.genus Fq C : ℝ) - 2) * Real.sqrt (Nat.card Fq) := by
  have := hcov.finiteDimensional; have := hcov.isGalois
  have hmul : (Nat.card H : ℝ) * (H.index : ℝ) = (Nat.card (X ≃ₐ[C] X) : ℝ) := by
    exact_mod_cast Subgroup.card_mul_index H
  have hgal_ne : (Nat.card (X ≃ₐ[C] X) : ℝ) ≠ 0 := by exact_mod_cast hcov.card_gal_pos.ne'
  have hH_ne : (Nat.card H : ℝ) ≠ 0 := fun h0 => hgal_ne (by simpa [h0] using hmul.symm)
  have hidx_ne : (H.index : ℝ) ≠ 0 := fun h0 => hgal_ne (by simpa [h0] using hmul.symm)
  have hdiv : ((Nat.card H : ℝ) / (Nat.card (X ≃ₐ[C] X) : ℝ)) * (cardDegOnePlaces Fq C : ℝ) =
      (cardDegOnePlaces Fq C : ℝ) / (H.index : ℝ) := by rw [← hmul]; field_simp [hgal_ne, hidx_ne, hH_ne]
  rw [← hdiv]
  exact lemma_A_7 hcov H hg

/-- `Set.ncard` form of **Lemma A.7**. -/
theorem lemma_A_7_ncard (hg : 1 ≤ TauCeti.genus Fq C) :
    |({P : TauCeti.Place Fq C | P.degree = 1 ∧ hcov.placeFrob P ∈ H}.ncard : ℝ) -
        ((Nat.card H : ℝ) / (Nat.card (X ≃ₐ[C] X) : ℝ)) * (cardDegOnePlaces Fq C : ℝ)| ≤
      (2 * (TauCeti.genus Fq C : ℝ) - 2) * Real.sqrt (Nat.card Fq) := by
  rw [← Nat.card_coe_set_eq]; exact lemma_A_7 hcov H hg

/-- **Remark A.8 (Chebotarev when `g_C = 0`)**: every unramified abelian cover of a genus-0
curve has degree 1, so `Gal(X/C)` is trivial, every subgroup equals `⊤`, and the discrepancy
is identically `0`. -/
theorem lemma_A_7_of_genus_eq_zero (hg : TauCeti.genus Fq C = 0) :
    Nat.card {P : TauCeti.Place Fq C // P.degree = 1 ∧ hcov.placeFrob P ∈ H} =
        cardDegOnePlaces Fq C ∧
      |(Nat.card {P : TauCeti.Place Fq C // P.degree = 1 ∧ hcov.placeFrob P ∈ H} : ℝ) -
          ((Nat.card H : ℝ) / (Nat.card (X ≃ₐ[C] X) : ℝ)) * (cardDegOnePlaces Fq C : ℝ)| = 0 := by
  have := hcov.finiteDimensional; have := hcov.isGalois
  have hcard1 := (hcov.eq_one_of_genus_eq_zero hg).2.1
  have : Subsingleton (X ≃ₐ[C] X) := (Nat.card_eq_one_iff_unique.mp hcard1).1
  have hH : H = ⊤ := by ext σ; simp [Subsingleton.elim σ 1]
  have hcnt : Nat.card {P : TauCeti.Place Fq C // P.degree = 1 ∧ hcov.placeFrob P ∈ H} =
      cardDegOnePlaces Fq C := by rw [hH]; simp [cardDegOnePlaces]
  refine ⟨hcnt, ?_⟩
  rw [hcnt, hH, Subgroup.card_top, div_self (by rw [hcard1]; norm_num), one_mul, sub_self, abs_zero]

end SectionA3Subgroup

section SectionA3Hom

variable {Fq C X Δ : Type*} [Field Fq] [Finite Fq] [Field C] [Field X]
  [Algebra Fq C] [Algebra Fq X] [Algebra C X] [IsScalarTower Fq C X] [Group Δ]
  (hcov : IsUnramifiedAbelianCover Fq C X) (ψ : (X ≃ₐ[C] X) →* Δ)

/-- **Lemma A.7 (Homomorphism-kernel form)**: for any homomorphism `ψ : Gal(X/C) →* Δ`, counting
places with `ψ (Fr^X_P) = 1`. -/
theorem lemma_A_7_hom_ker (hg : 1 ≤ TauCeti.genus Fq C) :
    |(Nat.card {P : TauCeti.Place Fq C // P.degree = 1 ∧ ψ (hcov.placeFrob P) = 1} : ℝ) -
        (cardDegOnePlaces Fq C : ℝ) / (Nat.card ψ.range : ℝ)| ≤
      (2 * (TauCeti.genus Fq C : ℝ) - 2) * Real.sqrt (Nat.card Fq) := by
  have := hcov.finiteDimensional; have := hcov.isGalois
  have hrange : Nat.card ψ.range = ψ.ker.index := by
    rw [← Nat.card_congr (QuotientGroup.quotientKerEquivRange ψ).toEquiv, Subgroup.index_eq_card]
  rw [hrange]
  simpa [MonoidHom.mem_ker] using lemma_A_7_index hcov ψ.ker hg

/-- Surjective homomorphism form of **Lemma A.7**: for `ψ : Gal(X/C) →* Δ` surjective. -/
theorem lemma_A_7_of_surjective
    (hsurj : Function.Surjective ψ) (hg : 1 ≤ TauCeti.genus Fq C) :
    |(Nat.card {P : TauCeti.Place Fq C // P.degree = 1 ∧ ψ (hcov.placeFrob P) = 1} : ℝ) -
        (cardDegOnePlaces Fq C : ℝ) / (Nat.card Δ : ℝ)| ≤
      (2 * (TauCeti.genus Fq C : ℝ) - 2) * Real.sqrt (Nat.card Fq) := by
  have hcard : Nat.card ψ.range = Nat.card Δ :=
    Nat.card_congr ((MulEquiv.subgroupCongr (MonoidHom.range_eq_top.mpr hsurj)).toEquiv.trans
      Subgroup.topEquiv.toEquiv)
  exact hcard ▸ lemma_A_7_hom_ker hcov ψ hg

end SectionA3Hom

end SectionA3

end Kummer

end
