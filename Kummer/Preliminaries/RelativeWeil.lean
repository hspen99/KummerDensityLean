/-
Copyright (c) 2026 Kummer Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Kummer.Preliminaries.PlaceCounts
public import Kummer.Preliminaries.WeilReciprocity
public import Kummer.Preliminaries.ZetaFunction
public import Mathlib.FieldTheory.Galois.Abelian
public import Mathlib.FieldTheory.Normal.Closure
public import Mathlib.GroupTheory.FiniteAbelian.Duality
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Hilbert90
public import Mathlib.RingTheory.Invariant.Basic
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.RingTheory.WittVector.Compare
public import Mathlib.RingTheory.WittVector.Identities
public import Mathlib.RingTheory.WittVector.InitTail
public import Mathlib.RingTheory.WittVector.Teichmuller
public import Mathlib.RingTheory.WittVector.Verschiebung
public import TauCeti.FieldTheory.IntermediateField.LinearDisjoint
public import TauCeti.FieldTheory.Kummer.Character
public import TauCeti.FieldTheory.Normal.Embeddings
public import TauCeti.FieldTheory.FunctionField.Frobenius
public import TauCeti.FieldTheory.FunctionField.Place.ConstantField
public import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order
public import TauCeti.FieldTheory.FunctionField.Repartition.IndexOfSpecialty
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.ClassNumber
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.DegreeZero
public import TauCeti.RingTheory.PowerSeries.Log
import TauCeti.FieldTheory.FunctionField.ConstantExtension.Basic
import TauCeti.FieldTheory.FunctionField.ConstantExtension.Basis
import TauCeti.FieldTheory.FunctionField.ConstantExtension.Unramified

/-!
# The relative Weil bound for unramified abelian extensions

This file proves the relative Weil bound infrastructure for an unramified abelian Galois
extension `Y / C` of algebraic function fields with exact finite constant field `Fq`:

1. `hurwitz_unramified_abelian`: `2 * g_Y - 2 = |Gal(Y/C)| * (2 * g_C - 2)`.
2. `relative_zeta_place_sum_diff`: via Frobenius vanishing on principal divisors (Artin reciprocity
   for unramified abelian extensions, proved via Kummer theory + Weil reciprocity in the tame part
   and Artin–Schreier–Witt + Galois trace down to `RatFunc Fq` in the `p`-part) and Artin
   `L`-function factorization,
   `N_Y(n) - N_C(n) = - ∑_{j : Fin M} β_j ^ n` with `M ≤ 2 * (g_Y - g_C)`.
3. `relative_bound_of_zeta_roots`: via Vandermonde exponential sum uniqueness,
   `|#C(Fq) - #Y(Fq)| ≤ 2 * (g_Y - g_C) * √q`.
-/

@[expose] public section

open scoped IntermediateField Polynomial TensorProduct WithZero BigOperators Pointwise

namespace Kummer

section ValuationSubringHelpers

private def valSubringHom {A B : Type*} [Field A] [Field B]
    (O₁ : ValuationSubring A) (O₂ : ValuationSubring B)
    (f : A →+* B) (hf : ∀ x ∈ O₁, f x ∈ O₂) : O₁ →+* O₂ where
  toFun x := ⟨f x.1, hf x.1 x.2⟩
  map_one' := Subtype.ext (map_one f)
  map_mul' a b := Subtype.ext (map_mul f a.1 b.1)
  map_zero' := Subtype.ext (map_zero f)
  map_add' a b := Subtype.ext (map_add f a.1 b.1)

private def valSubringEquiv {A B : Type*} [Field A] [Field B]
    (O₁ : ValuationSubring A) (O₂ : ValuationSubring B)
    (e : A ≃+* B) (he : ∀ x, x ∈ O₁ ↔ e x ∈ O₂) : O₁ ≃+* O₂ where
  toFun x := ⟨e x.1, (he x.1).mp x.2⟩
  invFun y := ⟨e.symm y.1, (he (e.symm y.1)).mpr (by simp)⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)
  map_mul' a b := Subtype.ext (map_mul e a.1 b.1)
  map_add' a b := Subtype.ext (map_add e a.1 b.1)

private theorem isLocalHom_valSubring {A B : Type*} [Field A] [Field B]
    (O₁ : ValuationSubring A) (O₂ : ValuationSubring B) (g : A →+* B)
    (f : O₁ →+* O₂) (hf : ∀ x : O₁, (f x : B) = g (x : A))
    (hiff : ∀ x : A, x ∈ O₁ ↔ g x ∈ O₂) : IsLocalHom f := by
  refine ⟨fun a ⟨u, hu⟩ ↦ ?_⟩
  have ha0 : (a : A) ≠ 0 := fun h0 ↦ Units.ne_zero u (Subtype.ext <| by
    have hfa := congrArg Subtype.val hu
    rw [hf a, h0, map_zero] at hfa
    exact hfa)
  have hinv : (a : A)⁻¹ ∈ O₁ := by
    rw [hiff, map_inv₀, ← hf]
    have hmul : (f a : B) * ((u⁻¹ : O₂ˣ) : B) = 1 := by
      have := congrArg (fun z : O₂ ↦ (z : B)) u.mul_inv
      simpa [hu] using this
    rw [← eq_inv_of_mul_eq_one_right hmul]
    exact (u⁻¹ : O₂ˣ).1.2
  exact isUnit_iff_exists_inv.mpr ⟨⟨(a : A)⁻¹, hinv⟩, Subtype.ext (mul_inv_cancel₀ ha0)⟩

end ValuationSubringHelpers

section HurwitzUnramified

open TauCeti

variable {Fq C Y : Type*} [Field Fq] [Field C] [Field Y]
  [Algebra Fq C] [Algebra Fq Y] [Algebra C Y] [IsScalarTower Fq C Y]

/-- If the different divisor of `Y / C` vanishes, every place of `Y` is unramified over `C`
with ramification index `1` and separable residue extension. -/
theorem ramificationIdx_eq_one_and_isSeparable_of_different_eq_zero
    [FiniteDimensional C Y] [Algebra.IsSeparable C Y]
    (hC : TauCeti.IsFunctionField Fq C)
    (hunram : TauCeti.Divisor.different Fq Y hC = 0)
    (Q : TauCeti.Place Fq Y) :
    TauCeti.Place.ramificationIdx C Q = 1 ∧
      Algebra.IsSeparable (Q.restrict Fq C).ResidueField Q.ResidueField :=
  (TauCeti.Place.ramificationIdx_eq_one_and_isSeparable_iff_isUnramifiedAt Fq C Q).mpr
    ((TauCeti.Place.differentExponent_eq_zero_iff Fq C Q).mp
      ((TauCeti.Divisor.different_eq_zero_iff Fq Y hC).mp hunram Q))

/-- **Hurwitz genus formula for an unramified Galois extension** of function fields with exact
constant field `Fq`: `2 g_Y - 2 = |Gal(Y/C)| * (2 g_C - 2)`. -/
theorem hurwitz_unramified_abelian
    [Finite Fq] (hC : TauCeti.IsFunctionField Fq C) (hY : TauCeti.IsFunctionField Fq Y)
    (hexC : IsIntegrallyClosedIn Fq C) (hexY : IsIntegrallyClosedIn Fq Y)
    [FiniteDimensional C Y] [IsGalois C Y]
    (hunram : TauCeti.Divisor.different Fq Y hC = 0) :
    2 * (TauCeti.genus Fq Y : ℤ) - 2 =
      (Nat.card (Y ≃ₐ[C] Y) : ℤ) * (2 * (TauCeti.genus Fq C : ℤ) - 2) := by
  have h := TauCeti.hurwitz_genus_formula_geometricDegree (k := Fq) (k' := Fq)
    (F := C) (F' := Y) hC hY hexC hexY
  rwa [hunram, map_zero, add_zero, TauCeti.geometricDegree_eq_finrank C Fq Y,
    ← IsGalois.card_aut_eq_finrank C Y] at h

end HurwitzUnramified

section FrobeniusDivisor

open TauCeti

section ResidueFieldCard

variable {Fq F : Type*} [Field Fq] [Finite Fq] [Field F] [Algebra Fq F]
  (hF : TauCeti.IsFunctionField Fq F) (P : TauCeti.Place Fq F)
include hF

/-- Over a finite base field `Fq`, the residue field of any place of a function field `F / Fq`
is finite. -/
theorem finite_residueField : Finite P.ResidueField := by
  have : FiniteDimensional Fq P.ResidueField := P.finiteDimensional_residueField hF
  exact Module.finite_of_finite Fq

/-- The cardinality of the residue field of a place `P : Place Fq F` is `(Nat.card Fq) ^ P.degree`. -/
theorem natCard_residueField :
    Nat.card P.ResidueField = Nat.card Fq ^ P.degree := by
  have : FiniteDimensional Fq P.ResidueField := P.finiteDimensional_residueField hF
  have := finite_residueField hF P
  let := Fintype.ofFinite Fq
  let := Fintype.ofFinite P.ResidueField
  rw [P.degree_eq_finrank, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Module.card_eq_pow_finrank (K := Fq) (V := P.ResidueField)]

end ResidueFieldCard

section FrobResidueAut

variable {Fq C Y : Type*} [Field Fq] [Finite Fq] [Field C] [Field Y]
  [Algebra Fq C] [Algebra Fq Y] [Algebra C Y] [IsScalarTower Fq C Y] [Algebra.IsIntegral C Y]
  (hC : TauCeti.IsFunctionField Fq C) (hY : TauCeti.IsFunctionField Fq Y) (Q : TauCeti.Place Fq Y)

/-- The arithmetic Frobenius automorphism `x ↦ x ^ (#κ(P))` of `κ(Q) / κ(P)` for a place `Q` of
`Y` over `P = Q.restrict Fq C`. -/
private noncomputable def frobResidueAut :
    Q.ResidueField ≃ₐ[(Q.restrict Fq C).ResidueField] Q.ResidueField :=
  haveI := finite_residueField hC (Q.restrict Fq C)
  haveI := finite_residueField hY Q
  letI := Fintype.ofFinite (Q.restrict Fq C).ResidueField
  let φ := _root_.FiniteField.frobeniusAlgHom (Q.restrict Fq C).ResidueField Q.ResidueField
  AlgEquiv.ofBijective φ (Finite.injective_iff_bijective.mp φ.injective)

@[simp]
private theorem frobResidueAut_apply (x : Q.ResidueField) :
    frobResidueAut hC hY Q x = x ^ Nat.card (Q.restrict Fq C).ResidueField := by
  have := finite_residueField hC (Q.restrict Fq C)
  have := finite_residueField hY Q
  let := Fintype.ofFinite (Q.restrict Fq C).ResidueField
  change (_root_.FiniteField.frobeniusAlgHom (Q.restrict Fq C).ResidueField Q.ResidueField) x = _
  rw [_root_.FiniteField.coe_frobeniusAlgHom, Nat.card_eq_fintype_card]

/-- The order of `frobResidueAut hC hY Q` in `Gal(κ(Q) / κ(P))` equals the relative degree
`f(Q ∣ P)`. -/
private theorem orderOf_frobResidueAut [FiniteDimensional C Y] :
    orderOf (frobResidueAut hC hY Q) = TauCeti.Place.relativeDegree Fq C Q := by
  classical
  let kP := (Q.restrict Fq C).ResidueField
  let kQ := Q.ResidueField
  have : Finite kP := finite_residueField hC (Q.restrict Fq C)
  have : Finite kQ := finite_residueField hY Q
  have : FiniteDimensional kP kQ := TauCeti.Place.finiteDimensional_residueField_restrict Fq C Q
  let := Fintype.ofFinite kP
  let := Fintype.ofFinite kQ
  set f := TauCeti.Place.relativeDegree Fq C Q
  set qP := Nat.card kP
  have hfpos : 0 < f := TauCeti.Place.one_le_relativeDegree Fq C Q
  have hqP1 : 1 < qP := Finite.one_lt_card
  have hcardQ : Nat.card kQ = qP ^ f := by
    dsimp only [qP]
    rw [show f = Module.finrank kP kQ from TauCeti.Place.relativeDegree_def Fq C Q,
      Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact Module.card_eq_pow_finrank (K := kP) (V := kQ)
  have hpow_apply (k : ℕ) (x : kQ) : ((frobResidueAut hC hY Q ^ k) x) = x ^ (qP ^ k) := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', AlgEquiv.mul_apply, frobResidueAut_apply, ih, ← pow_mul]; rfl
  have hpow_f : frobResidueAut hC hY Q ^ f = 1 := by
    ext x
    rw [hpow_apply, AlgEquiv.one_apply, ← hcardQ, Nat.card_eq_fintype_card]
    exact FiniteField.pow_card x
  refine orderOf_eq_iff hfpos |>.mpr ⟨hpow_f, fun m hm hmpos hpm ↦ ?_⟩
  have hle : qP ^ f ≤ qP ^ m := by
    have hroots : (Finset.univ : Finset kQ) ⊆
        (Polynomial.X ^ (qP ^ m) - Polynomial.X : Polynomial kQ).roots.toFinset := by
      intro x _
      rw [Multiset.mem_toFinset, Polynomial.mem_roots
        (Polynomial.X_pow_sub_X_ne_zero (Nat.one_lt_pow hmpos.ne' hqP1)),
        Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        ← hpow_apply m x, hpm, AlgEquiv.one_apply, sub_self]
    have hcard := (Finset.card_le_card hroots).trans
      (Multiset.toFinset_card_le _ |>.trans
        (Polynomial.card_roots' (Polynomial.X ^ (qP ^ m) - Polynomial.X : Polynomial kQ)))
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card, hcardQ] at hcard
    exact hcard.trans <| (Polynomial.natDegree_sub_le _ _).trans
      (max_le (Polynomial.natDegree_X_pow_le _) (Polynomial.natDegree_X_le.trans
        (Nat.one_le_pow m qP (by omega))))
  have := Nat.pow_lt_pow_right hqP1 hm
  omega

end FrobResidueAut

section ResidueAut

variable {Fq : Type*} (C : Type*) {Y : Type*} [Field Fq] [Field C] [Field Y]
  [Algebra Fq C] [Algebra Fq Y] [Algebra C Y] [IsScalarTower Fq C Y]

/-- The residue action of the decomposition group `D(Q) →* Gal(κ(Q) / κ(P))`. -/
noncomputable def residueAut [Algebra.IsIntegral C Y] (Q : TauCeti.Place Fq Y) :
    Q.integers.decompositionSubgroup C →*
      (Q.ResidueField ≃ₐ[(Q.restrict Fq C).ResidueField] Q.ResidueField) where
  toFun g :=
    AlgEquiv.ofRingEquiv
      (f := (MulSemiringAction.toRingAut (Q.integers.decompositionSubgroup C)
        Q.ResidueField g : Q.ResidueField ≃+* Q.ResidueField))
      fun a ↦ by
        obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective (R := (Q.restrict Fq C).integers) a
        rw [IsLocalRing.ResidueField.algebraMap_residue]
        change (g • IsLocalRing.residue Q.integers
          (algebraMap (Q.restrict Fq C).integers Q.integers a)) = _
        rw [← IsLocalRing.ResidueField.residue_smul]
        refine congrArg (IsLocalRing.residue Q.integers) (Subtype.ext ?_)
        change (g : Y ≃ₐ[C] Y) (algebraMap (Q.restrict Fq C).integers Q.integers a : Y) = _
        rw [TauCeti.Place.coe_algebraMap_integers, AlgEquiv.commutes]
  map_one' := AlgEquiv.ext fun _ ↦ by simp [MulSemiringAction.toRingAut]
  map_mul' _ _ := AlgEquiv.ext fun _ ↦ by simp [MulSemiringAction.toRingAut]

@[simp]
theorem residueAut_residue [Algebra.IsIntegral C Y] (Q : TauCeti.Place Fq Y)
    (g : Q.integers.decompositionSubgroup C) (x : Q.integers) :
    residueAut C Q g (IsLocalRing.residue Q.integers x) =
      IsLocalRing.residue Q.integers (g • x) := by
  rw [IsLocalRing.ResidueField.residue_smul]; rfl

theorem residueAut_surjective [FiniteDimensional C Y] [IsGalois C Y] (Q : TauCeti.Place Fq Y) :
    Function.Surjective (residueAut C Q) := by
  let Z : IntermediateField C Y := IntermediateField.fixedField (Q.integers.decompositionSubgroup C)
  have hZfix : Z.fixingSubgroup = Q.integers.decompositionSubgroup C :=
    IntermediateField.fixingSubgroup_fixedField _
  have hDZ : Q.integers.decompositionSubgroup Z = ⊤ := by
    ext τ
    simp only [Subgroup.mem_top, iff_true]
    refine (ValuationSubring.restrictScalars_mem_decompositionSubgroup_iff (K := C)
      Q.integers τ).mp ?_
    rw [← hZfix]
    exact (IntermediateField.mem_fixingSubgroup_iff _ _).mpr fun x hx ↦ τ.commutes ⟨x, hx⟩
  have hZinv : Algebra.IsInvariant (Q.restrict Fq Z).integers Q.integers
      (Q.integers.decompositionSubgroup Z) := by
    refine ⟨fun b hb ↦ ?_⟩
    have hfix : ∀ τ : Y ≃ₐ[Z] Y, τ (b : Y) = (b : Y) := fun τ ↦
      congrArg (fun z : Q.integers ↦ (z : Y)) (hb ⟨τ, by rw [hDZ]; trivial⟩)
    obtain ⟨z, hz⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := Z) (b : Y)).mpr hfix
    exact ⟨⟨z, (TauCeti.Place.mem_integers_restrict_iff Fq Z Q z).mpr (hz ▸ b.2)⟩,
      Subtype.ext (by rw [TauCeti.Place.coe_algebraMap_integers]; exact hz)⟩
  have hcardD : Nat.card (Q.integers.decompositionSubgroup C) =
      TauCeti.Place.ramificationIdx C Q * TauCeti.Place.relativeDegree Fq C Q := by
    have hfin := TauCeti.Place.finite_setOf_restrict_eq (k' := Fq) (F' := Y) Fq C (Q.restrict Fq C)
    have hpos : 0 < {R : TauCeti.Place Fq Y | R.restrict Fq C = Q.restrict Fq C}.ncard :=
      (Set.ncard_pos hfin).mpr ⟨Q, rfl⟩
    have hstab := TauCeti.Place.ncard_mul_card_stabilizer_eq_finrank (F := C) Q
    have hfund := TauCeti.Place.ncard_mul_ramificationIdx_mul_relativeDegree_eq_finrank (F := C) Q
    rw [TauCeti.Place.stabilizer_eq_decompositionSubgroup] at hstab
    exact (Nat.eq_of_mul_eq_mul_left hpos (hstab.symm ▸ hfund)).symm
  have hsing : {R : TauCeti.Place Fq Y | R.restrict Fq Z = Q.restrict Fq Z} = {Q} := by
    ext R
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨fun hR ↦ ?_, fun hR ↦ by rw [hR]⟩
    obtain ⟨τ, hτ⟩ := TauCeti.Place.exists_smul_eq_of_restrict_eq (F := (Z : Type _)) hR
    have hτ' : τ.symm.restrictScalars C • Q = Q := by
      rw [← MulAction.mem_stabilizer_iff, TauCeti.Place.stabilizer_eq_decompositionSubgroup, ← hZfix]
      exact (IntermediateField.mem_fixingSubgroup_iff _ _).mpr fun x hx ↦ τ.symm.commutes ⟨x, hx⟩
    calc R = τ.symm • (τ • R) := (inv_smul_smul τ R).symm
      _ = τ.symm • Q := by rw [hτ]
      _ = τ.symm.restrictScalars C • Q := (TauCeti.Place.restrictScalars_smul Z τ.symm Q).symm
      _ = Q := hτ'
  have hfundZ := TauCeti.Place.ncard_mul_ramificationIdx_mul_relativeDegree_eq_finrank (F := Z) Q
  rw [hsing, Set.ncard_singleton, one_mul, IntermediateField.finrank_fixedField_eq_card,
    hcardD] at hfundZ
  have hrel1 : TauCeti.Place.relativeDegree Fq C (Q.restrict Fq Z) = 1 := by
    have he := TauCeti.Place.ramificationIdx_restrict_mul (k₁ := Fq) (F₀ := C) (F₁ := Z) Q
    have hf := TauCeti.Place.relativeDegree_restrict_mul (k₀ := Fq) (k₁ := Fq) (F₀ := C) (F₁ := Z) Q
    have hpos : 0 < TauCeti.Place.ramificationIdx Z Q * TauCeti.Place.relativeDegree Fq Z Q :=
      Nat.mul_pos (TauCeti.Place.ramificationIdx_pos _ Q) (TauCeti.Place.one_le_relativeDegree _ _ Q)
    rw [he, hf] at hfundZ
    have hmul : (TauCeti.Place.ramificationIdx Z Q * TauCeti.Place.relativeDegree Fq Z Q) *
        (TauCeti.Place.ramificationIdx C (Q.restrict Fq Z) *
          TauCeti.Place.relativeDegree Fq C (Q.restrict Fq Z)) =
        (TauCeti.Place.ramificationIdx Z Q * TauCeti.Place.relativeDegree Fq Z Q) * 1 := by
      rw [mul_one]; linarith
    exact Nat.dvd_one.mp ⟨_, by rw [mul_comm]; exact (Nat.eq_of_mul_eq_mul_left hpos hmul).symm⟩
  have hfinrank1 : Module.finrank ((Q.restrict Fq Z).restrict Fq C).ResidueField
      (Q.restrict Fq Z).ResidueField = 1 := by
    rw [← TauCeti.Place.relativeDegree_def Fq C (Q.restrict Fq Z), hrel1]
  have hrange : (algebraMap (Q.restrict Fq Z).ResidueField Q.ResidueField).range =
      (algebraMap (Q.restrict Fq C).ResidueField Q.ResidueField).range := by
    ext z
    constructor
    · rintro ⟨y, rfl⟩
      obtain ⟨u, hu⟩ := (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp hfinrank1).surjective y
      obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective
        (R := ((Q.restrict Fq Z).restrict Fq C).integers) u
      have ha : (a : C) ∈ (Q.restrict Fq C).integers := by
        rw [← TauCeti.Place.restrict_restrict (k₁ := Fq) (F₁ := (Z : Type _)) Q]; exact a.2
      refine ⟨IsLocalRing.residue (Q.restrict Fq C).integers ⟨(a : C), ha⟩, ?_⟩
      rw [← hu, IsLocalRing.ResidueField.algebraMap_residue,
        IsLocalRing.ResidueField.algebraMap_residue, IsLocalRing.ResidueField.algebraMap_residue]
      refine congrArg (IsLocalRing.residue Q.integers) (Subtype.ext ?_)
      simp [TauCeti.Place.coe_algebraMap_integers, ← IsScalarTower.algebraMap_apply C (Z : Type _) Y]
    · rintro ⟨x, rfl⟩
      obtain ⟨b, rfl⟩ := IsLocalRing.residue_surjective (R := (Q.restrict Fq C).integers) x
      have hb : algebraMap C (Z : Type _) (b : C) ∈ (Q.restrict Fq Z).integers := by
        rw [TauCeti.Place.mem_integers_restrict_iff, ← IsScalarTower.algebraMap_apply]
        exact (TauCeti.Place.mem_integers_restrict_iff Fq C Q (b : C)).mp b.2
      refine ⟨IsLocalRing.residue _ ⟨_, hb⟩, ?_⟩
      rw [IsLocalRing.ResidueField.algebraMap_residue, IsLocalRing.ResidueField.algebraMap_residue]
      refine congrArg (IsLocalRing.residue Q.integers) (Subtype.ext ?_)
      simp [TauCeti.Place.coe_algebraMap_integers, ← IsScalarTower.algebraMap_apply]
  intro τ
  let τ₀ : Q.ResidueField ≃ₐ[(Q.restrict Fq Z).ResidueField] Q.ResidueField :=
    AlgEquiv.ofRingEquiv (f := (τ : Q.ResidueField ≃+* Q.ResidueField)) fun y ↦ by
      obtain ⟨x, hx⟩ : algebraMap (Q.restrict Fq Z).ResidueField Q.ResidueField y ∈
          (algebraMap (Q.restrict Fq C).ResidueField Q.ResidueField).range :=
        hrange ▸ ⟨y, rfl⟩
      rw [← hx]; exact τ.commutes x
  have : SMulCommClass (Q.integers.decompositionSubgroup Z)
      (Q.restrict Fq Z).integers Q.integers := ⟨fun g a b ↦ Subtype.ext <| by
    change (g : Y ≃ₐ[Z] Y) ((algebraMap (Q.restrict Fq Z).integers Q.integers a : Y) * (b : Y)) =
      (algebraMap (Q.restrict Fq Z).integers Q.integers a : Y) * ((g : Y ≃ₐ[Z] Y) (b : Y))
    rw [map_mul, TauCeti.Place.coe_algebraMap_integers, AlgEquiv.commutes]⟩
  obtain ⟨g, hg⟩ := Ideal.Quotient.stabilizerHom_surjective
    (A := (Q.restrict Fq Z).integers) (B := Q.integers)
    (Q.integers.decompositionSubgroup Z) (IsLocalRing.maximalIdeal _) (IsLocalRing.maximalIdeal _) τ₀
  refine ⟨⟨AlgEquiv.restrictScalars C
    (↑(g : ↥(Q.integers.decompositionSubgroup Z)) : Y ≃ₐ[Z] Y), ?_⟩, ?_⟩
  · rw [← TauCeti.Place.stabilizer_eq_decompositionSubgroup, MulAction.mem_stabilizer_iff,
      TauCeti.Place.restrictScalars_smul Z, ← MulAction.mem_stabilizer_iff,
      TauCeti.Place.stabilizer_eq_decompositionSubgroup]
    exact (g : ↥(Q.integers.decompositionSubgroup Z)).2
  · refine AlgEquiv.ext fun z ↦ ?_
    obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective (R := Q.integers) z
    rw [residueAut_residue C]
    exact congrArg (fun e ↦ e (IsLocalRing.residue Q.integers x)) hg

end ResidueAut

section ResidueAutEquiv

variable {Fq C Y : Type*} [Field Fq] [Finite Fq] [Field C] [Field Y]
  [Algebra Fq C] [Algebra Fq Y] [Algebra C Y] [IsScalarTower Fq C Y]
  [FiniteDimensional C Y] [IsGalois C Y]

/-- When `Q` is unramified over `C`, `residueAut Q` is a group isomorphism from the
decomposition group of `Q` to `Gal(κ(Q) / κ(P))`. -/
noncomputable def residueAutEquiv
    (hC : TauCeti.IsFunctionField Fq C) (hY : TauCeti.IsFunctionField Fq Y)
    (Q : TauCeti.Place Fq Y) (he : TauCeti.Place.ramificationIdx C Q = 1) :
    Q.integers.decompositionSubgroup C ≃*
      (Q.ResidueField ≃ₐ[(Q.restrict Fq C).ResidueField] Q.ResidueField) :=
  let kP := (Q.restrict Fq C).ResidueField
  let kQ := Q.ResidueField
  have : Finite kP := finite_residueField hC (Q.restrict Fq C)
  haveI : Finite kQ := finite_residueField hY Q
  haveI : FiniteDimensional kP kQ := TauCeti.Place.finiteDimensional_residueField_restrict Fq C Q
  have hcardD : Nat.card (Q.integers.decompositionSubgroup C) =
      TauCeti.Place.relativeDegree Fq C Q := by
    have hfin := TauCeti.Place.finite_setOf_restrict_eq (k' := Fq) (F' := Y) Fq C (Q.restrict Fq C)
    have hpos : 0 < {R : TauCeti.Place Fq Y | R.restrict Fq C = Q.restrict Fq C}.ncard :=
      (Set.ncard_pos hfin).mpr ⟨Q, rfl⟩
    have hstab := TauCeti.Place.ncard_mul_card_stabilizer_eq_finrank (F := C) Q
    have hfund := TauCeti.Place.ncard_mul_ramificationIdx_mul_relativeDegree_eq_finrank (F := C) Q
    rw [TauCeti.Place.stabilizer_eq_decompositionSubgroup] at hstab
    rw [← hstab, he, one_mul] at hfund
    exact (Nat.eq_of_mul_eq_mul_left hpos hfund).symm
  have hcardG : Nat.card (kQ ≃ₐ[kP] kQ) = TauCeti.Place.relativeDegree Fq C Q := by
    rw [TauCeti.Place.relativeDegree_def]; exact IsGalois.card_aut_eq_finrank kP kQ
  letI := Fintype.ofFinite (Q.integers.decompositionSubgroup C)
  letI := Fintype.ofFinite (kQ ≃ₐ[kP] kQ)
  MulEquiv.ofBijective (residueAut C Q) <| (Fintype.bijective_iff_surjective_and_card _).mpr
    ⟨residueAut_surjective C Q, by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcardD, hcardG]⟩

@[simp]
theorem residueAutEquiv_apply
    (hC : TauCeti.IsFunctionField Fq C) (hY : TauCeti.IsFunctionField Fq Y)
    (Q : TauCeti.Place Fq Y) (he : TauCeti.Place.ramificationIdx C Q = 1)
    (g : Q.integers.decompositionSubgroup C) :
    residueAutEquiv hC hY Q he g = residueAut C Q g :=
  rfl

end ResidueAutEquiv

section PlaceFrob

variable {Fq C Y : Type*} [Field Fq] [Finite Fq] [Field C] [Field Y]
  [Algebra Fq C] [Algebra Fq Y] [Algebra C Y] [IsScalarTower Fq C Y]
  [FiniteDimensional C Y] [IsGalois C Y]

section LocalFrob

/-- Local Frobenius element in `Gal(Y/C)` attached to a place `Q` of `Y` unramified over `C`. -/
noncomputable def localFrob
    (hC : TauCeti.IsFunctionField Fq C) (hY : TauCeti.IsFunctionField Fq Y)
    (hunram : TauCeti.Divisor.different Fq Y hC = 0) (Q : TauCeti.Place Fq Y) : Y ≃ₐ[C] Y :=
  have h := ramificationIdx_eq_one_and_isSeparable_of_different_eq_zero hC hunram Q
  haveI := finite_residueField hC (Q.restrict Fq C)
  haveI := finite_residueField hY Q
  letI := Fintype.ofFinite (Q.restrict Fq C).ResidueField
  let φ := _root_.FiniteField.frobeniusAlgHom (Q.restrict Fq C).ResidueField Q.ResidueField
  ((residueAutEquiv hC hY Q h.1).symm
    (AlgEquiv.ofBijective φ (Finite.injective_iff_bijective.mp φ.injective)) :
    Q.integers.decompositionSubgroup C)

theorem localFrob_mem_decompositionSubgroup
    (hC : TauCeti.IsFunctionField Fq C) (hY : TauCeti.IsFunctionField Fq Y)
    (hunram : TauCeti.Divisor.different Fq Y hC = 0) (Q : TauCeti.Place Fq Y) :
    localFrob hC hY hunram Q ∈ Q.integers.decompositionSubgroup C :=
  SetLike.coe_mem _

theorem localFrob_smul_eq_self
    (hC : TauCeti.IsFunctionField Fq C) (hY : TauCeti.IsFunctionField Fq Y)
    (hunram : TauCeti.Divisor.different Fq Y hC = 0) (Q : TauCeti.Place Fq Y) :
    localFrob hC hY hunram Q • Q = Q := by
  rw [← MulAction.mem_stabilizer_iff, TauCeti.Place.stabilizer_eq_decompositionSubgroup]
  exact localFrob_mem_decompositionSubgroup hC hY hunram Q

theorem residue_localFrob
    (hC : TauCeti.IsFunctionField Fq C) (hY : TauCeti.IsFunctionField Fq Y)
    (hunram : TauCeti.Divisor.different Fq Y hC = 0) (Q : TauCeti.Place Fq Y) (x : Q.integers) :
    IsLocalRing.residue Q.integers
        ⟨localFrob hC hY hunram Q x,
          (TauCeti.Place.mem_integers_decompositionSubgroup_apply C Q
            ⟨localFrob hC hY hunram Q, localFrob_mem_decompositionSubgroup hC hY hunram Q⟩).mpr x.2⟩ =
      (IsLocalRing.residue Q.integers x) ^ Nat.card (Q.restrict Fq C).ResidueField := by
  have h := ramificationIdx_eq_one_and_isSeparable_of_different_eq_zero hC hunram Q
  let g : Q.integers.decompositionSubgroup C :=
    (residueAutEquiv hC hY Q h.1).symm (frobResidueAut hC hY Q)
  have hres := residueAut_residue C Q g x
  have haut : residueAut C Q g = frobResidueAut hC hY Q := by
    rw [← residueAutEquiv_apply hC hY Q h.1 g]
    exact (residueAutEquiv hC hY Q h.1).apply_symm_apply _
  rw [haut, frobResidueAut_apply] at hres
  have hsmul : g • x = ⟨localFrob hC hY hunram Q x,
      (TauCeti.Place.mem_integers_decompositionSubgroup_apply C Q
        ⟨localFrob hC hY hunram Q, localFrob_mem_decompositionSubgroup hC hY hunram Q⟩).mpr x.2⟩ :=
    Subtype.ext rfl
  exact (congrArg (IsLocalRing.residue Q.integers) hsmul).symm.trans hres.symm

theorem orderOf_localFrob
    (hC : TauCeti.IsFunctionField Fq C) (hY : TauCeti.IsFunctionField Fq Y)
    (hunram : TauCeti.Divisor.different Fq Y hC = 0) (Q : TauCeti.Place Fq Y) :
    orderOf (localFrob hC hY hunram Q) = TauCeti.Place.relativeDegree Fq C Q := by
  have h := ramificationIdx_eq_one_and_isSeparable_of_different_eq_zero hC hunram Q
  let g : Q.integers.decompositionSubgroup C :=
    (residueAutEquiv hC hY Q h.1).symm (frobResidueAut hC hY Q)
  rw [show localFrob hC hY hunram Q = (Q.integers.decompositionSubgroup C).subtype g from rfl,
    orderOf_injective (Q.integers.decompositionSubgroup C).subtype Subtype.val_injective g,
    (residueAutEquiv hC hY Q h.1).symm.orderOf_eq _, orderOf_frobResidueAut hC hY Q]

/-- The Frobenius automorphism `(P, Y/C) ∈ Gal(Y/C)` at a place `P` of `C`. -/
noncomputable def placeFrob
    (hC : TauCeti.IsFunctionField Fq C) (hY : TauCeti.IsFunctionField Fq Y)
    (hunram : TauCeti.Divisor.different Fq Y hC = 0) (P : TauCeti.Place Fq C) : Y ≃ₐ[C] Y :=
  localFrob hC hY hunram
    (TauCeti.Place.restrict_surjective_of_finiteDimensional hC hY P).choose

end LocalFrob

section AbelianFrob

/-- In an abelian unramified extension, `localFrob` is constant on each fibre over `C`. -/
private theorem localFrob_eq_of_restrict_eq
    (hC : TauCeti.IsFunctionField Fq C) (hY : TauCeti.IsFunctionField Fq Y)
    (hab : ∀ σ τ : Y ≃ₐ[C] Y, σ * τ = τ * σ)
    (hunram : TauCeti.Divisor.different Fq Y hC = 0)
    {Q₁ Q₂ : TauCeti.Place Fq Y} (hQ : Q₁.restrict Fq C = Q₂.restrict Fq C) :
    localFrob hC hY hunram Q₁ = localFrob hC hY hunram Q₂ := by
  obtain ⟨σ, rfl⟩ := TauCeti.Place.exists_smul_eq_of_restrict_eq hQ
  have h := ramificationIdx_eq_one_and_isSeparable_of_different_eq_zero hC hunram (σ • Q₁)
  let g₁ := localFrob hC hY hunram Q₁
  have hg₁_mem : g₁ ∈ (σ • Q₁).integers.decompositionSubgroup C := by
    rw [← TauCeti.Place.stabilizer_eq_decompositionSubgroup, MulAction.mem_stabilizer_iff,
      ← mul_smul, hab g₁ σ, mul_smul, localFrob_smul_eq_self]
  let g₁sub : (σ • Q₁).integers.decompositionSubgroup C := ⟨g₁, hg₁_mem⟩
  suffices hsub : g₁sub = (residueAutEquiv hC hY (σ • Q₁) h.1).symm
      (frobResidueAut hC hY (σ • Q₁)) from congrArg Subtype.val hsub
  apply (residueAutEquiv hC hY (σ • Q₁) h.1).injective
  rw [MulEquiv.apply_symm_apply]
  ext z
  obtain ⟨y, rfl⟩ := IsLocalRing.residue_surjective (R := (σ • Q₁).integers) z
  have hσy : σ.symm (y : Y) ∈ Q₁.integers := by
    rw [TauCeti.Place.mem_integers_iff, ← TauCeti.Place.valuation_smul (σ := σ) (P := Q₁)]
    exact (σ • Q₁).mem_integers_iff.mp y.2
  have hgy : g₁ (σ.symm (y : Y)) ∈ Q₁.integers :=
    (TauCeti.Place.mem_integers_decompositionSubgroup_apply C Q₁
      ⟨g₁, localFrob_mem_decompositionSubgroup hC hY hunram Q₁⟩).mpr hσy
  have hσgy : σ (g₁ (σ.symm (y : Y))) = g₁ (y : Y) := by
    simpa [AlgEquiv.mul_apply] using DFunLike.congr_fun (hab σ g₁) (σ.symm (y : Y))
  have hmap := residue_localFrob hC hY hunram Q₁ ⟨σ.symm (y : Y), hσy⟩
  have hq : Nat.card ((σ • Q₁).restrict Fq C).ResidueField =
      Nat.card (Q₁.restrict Fq C).ResidueField := by rw [TauCeti.Place.restrict_smul]
  have heq : (residueAutEquiv hC hY (σ • Q₁) h.1 g₁sub) (IsLocalRing.residue (σ • Q₁).integers y) =
      IsLocalRing.residue (σ • Q₁).integers ⟨σ (g₁ (σ.symm (y : Y))), by
        rw [hσgy]; exact (TauCeti.Place.mem_integers_decompositionSubgroup_apply C (σ • Q₁) g₁sub).mpr y.2⟩ := by
    rw [residueAutEquiv_apply, residueAut_residue C]
    exact congrArg (IsLocalRing.residue _) (Subtype.ext (by simp [g₁sub, ValuationSubring.coe_decompositionSubgroup_smul, hσgy]))
  let eσ : Q₁.integers ≃+* (σ • Q₁).integers :=
    valSubringEquiv Q₁.integers (σ • Q₁).integers σ.toRingEquiv fun a ↦ by
      rw [TauCeti.Place.mem_integers_iff, TauCeti.Place.mem_integers_iff]
      change Q₁.valuation a ≤ 1 ↔ (σ • Q₁).valuation (σ a) ≤ 1
      rw [TauCeti.Place.valuation_smul_apply]
  let eRes := IsLocalRing.ResidueField.mapEquiv eσ
  have h1 := congrArg eRes hmap
  rw [map_pow, IsLocalRing.ResidueField.mapEquiv_apply, IsLocalRing.ResidueField.mapEquiv_apply,
    IsLocalRing.ResidueField.map_residue, IsLocalRing.ResidueField.map_residue] at h1
  have hy' : eσ ⟨σ.symm (y : Y), hσy⟩ = y := Subtype.ext (σ.apply_symm_apply y.1)
  change IsLocalRing.residue (σ • Q₁).integers
      (eσ ⟨localFrob hC hY hunram Q₁ (σ.symm (y : Y)), _⟩) =
    (IsLocalRing.residue (σ • Q₁).integers (eσ ⟨σ.symm (y : Y), hσy⟩)) ^ _ at h1
  rw [hy', ← hq] at h1
  rw [heq, frobResidueAut_apply]
  exact h1

theorem placeFrob_eq_localFrob
    (hC : TauCeti.IsFunctionField Fq C) (hY : TauCeti.IsFunctionField Fq Y)
    (hab : ∀ σ τ : Y ≃ₐ[C] Y, σ * τ = τ * σ)
    (hunram : TauCeti.Divisor.different Fq Y hC = 0)
    {P : TauCeti.Place Fq C} {Q : TauCeti.Place Fq Y} (hQ : Q.restrict Fq C = P) :
    placeFrob hC hY hunram P = localFrob hC hY hunram Q :=
  localFrob_eq_of_restrict_eq hC hY hab hunram
    ((TauCeti.Place.restrict_surjective_of_finiteDimensional hC hY P).choose_spec.trans hQ.symm)

theorem orderOf_placeFrob_eq_relativeDegree
    (hC : TauCeti.IsFunctionField Fq C) (hY : TauCeti.IsFunctionField Fq Y)
    (hab : ∀ σ τ : Y ≃ₐ[C] Y, σ * τ = τ * σ)
    (hunram : TauCeti.Divisor.different Fq Y hC = 0)
    {Q : TauCeti.Place Fq Y} :
    orderOf (placeFrob hC hY hunram (Q.restrict Fq C)) = TauCeti.Place.relativeDegree Fq C Q := by
  rw [placeFrob_eq_localFrob hC hY hab hunram rfl, orderOf_localFrob]

/-- The additive Artin/Frobenius homomorphism `Div(C) →+ Additive Gal(Y/C)`. -/
private noncomputable def frobDiv
    (hC : TauCeti.IsFunctionField Fq C) (hY : TauCeti.IsFunctionField Fq Y)
    (hab : ∀ σ τ : Y ≃ₐ[C] Y, σ * τ = τ * σ)
    (hunram : TauCeti.Divisor.different Fq Y hC = 0) :
    TauCeti.Divisor Fq C →+ Additive (Y ≃ₐ[C] Y) :=
  letI : CommGroup (Y ≃ₐ[C] Y) := ⟨hab⟩
  { toFun := fun D ↦ D.sum fun P n ↦ n • Additive.ofMul (placeFrob hC hY hunram P)
    map_zero' := Finsupp.sum_zero_index
    map_add' _ _ := Finsupp.sum_add_index' (fun _ ↦ zero_zsmul _) (fun _ _ _ ↦ add_zsmul _ _ _) }

@[simp]
private theorem frobDiv_ofPoint
    (hC : TauCeti.IsFunctionField Fq C) (hY : TauCeti.IsFunctionField Fq Y)
    (hab : ∀ σ τ : Y ≃ₐ[C] Y, σ * τ = τ * σ)
    (hunram : TauCeti.Divisor.different Fq Y hC = 0)
    (P : TauCeti.Place Fq C) :
    frobDiv hC hY hab hunram (TauCeti.AlgebraicGeometry.WeilDivisor.ofPoint P) =
      Additive.ofMul (placeFrob hC hY hunram P) := by
  let : CommGroup (Y ≃ₐ[C] Y) := ⟨hab⟩
  change Finsupp.sum (TauCeti.AlgebraicGeometry.WeilDivisor.ofPoint P)
    (fun Q n ↦ n • Additive.ofMul (placeFrob hC hY hunram Q)) = _
  rw [Finsupp.sum, TauCeti.AlgebraicGeometry.WeilDivisor.support_ofPoint, Finset.sum_singleton]
  change TauCeti.AlgebraicGeometry.WeilDivisor.coeff
    (TauCeti.AlgebraicGeometry.WeilDivisor.ofPoint P) P •
      Additive.ofMul (placeFrob hC hY hunram P) = _
  rw [TauCeti.AlgebraicGeometry.WeilDivisor.coeff_ofPoint_self, one_zsmul]

end AbelianFrob

end PlaceFrob

end FrobeniusDivisor

section ArtinReciprocity

open TauCeti

/-- Additive Hilbert 90 for a finite extension `L / K`: every `1`-cocycle `f : Gal(L/K) → L`
satisfying `f (σ * τ) = σ (f τ) + f σ` is a coboundary `σ x - x = f σ`. -/
private theorem additive_hilbert90 {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] (f : (L ≃ₐ[K] L) → L)
    (hf : ∀ σ τ : L ≃ₐ[K] L, f (σ * τ) = σ (f τ) + f σ) :
    ∃ x : L, ∀ σ : L ≃ₐ[K] L, σ x - x = f σ := by
  obtain ⟨z, hz⟩ : ∃ z, groupCohomology.Hilbert90.aux (K := K) (fun _ ↦ (1 : Lˣ)) z ≠ 0 :=
    not_forall.1 fun H ↦ groupCohomology.Hilbert90.aux_ne_zero (K := K) (fun _ ↦ (1 : Lˣ)) (funext H)
  have hc : groupCohomology.Hilbert90.aux (K := K) (fun _ ↦ (1 : Lˣ)) z = ∑ τ : L ≃ₐ[K] L, τ z := by
    simp [groupCohomology.Hilbert90.aux, Finsupp.linearCombination, Finsupp.sum_fintype]
  set c := ∑ τ : L ≃ₐ[K] L, τ z
  have hσc (σ : L ≃ₐ[K] L) : σ c = c := by
    rw [map_sum]
    exact Fintype.sum_bijective (σ * ·) (Group.mulLeft_bijective σ) _ _ fun _ ↦ rfl
  refine ⟨-(∑ τ : L ≃ₐ[K] L, f τ * τ z) / c, fun σ ↦ ?_⟩
  have hS : σ (∑ τ : L ≃ₐ[K] L, f τ * τ z) = ∑ τ : L ≃ₐ[K] L, f τ * τ z - f σ * c := by
    simp only [map_sum, map_mul]
    have h (τ : L ≃ₐ[K] L) : σ (f τ) * σ (τ z) = f (σ * τ) * (σ * τ) z - f σ * (σ * τ) z := by
      rw [hf σ τ, AlgEquiv.mul_apply]; ring
    simp_rw [h, Finset.sum_sub_distrib, ← Finset.mul_sum]
    congr 1
    · exact Fintype.sum_bijective (σ * ·) (Group.mulLeft_bijective σ) _ _ fun _ ↦ rfl
    · simp_rw [AlgEquiv.mul_apply, ← map_sum]; exact congrArg (f σ * ·) (hσc σ)
  rw [map_div₀, map_neg, hσc, hS]
  rw [hc] at hz
  field_simp
  ring

/-- Any subgroup of an abelian Galois group is normal. -/
private theorem subgroup_normal_of_abelian {C Y : Type*} [Field C] [Field Y] [Algebra C Y]
    (hab : ∀ σ τ : Y ≃ₐ[C] Y, σ * τ = τ * σ) (H : Subgroup (Y ≃ₐ[C] Y)) :
    H.Normal :=
  ⟨fun n hn g ↦ by rwa [← hab n g, mul_assoc, mul_inv_cancel, mul_one]⟩

/-- If `E` is an intermediate field of `Y / C` (`[FiniteDimensional C Y] [IsGalois C Y]`) that is
normal over `C`, and `Y / C` is unramified and abelian, then `E / C` is unramified and abelian, and
restricting `frobDiv hC hY` to `E` gives `frobDiv hC hE`. -/
private theorem frobDiv_fixedField
    {Fq C Y : Type*} [Field Fq] [Finite Fq] [Field C] [Field Y]
    [Algebra Fq C] [Algebra Fq Y] [Algebra C Y] [IsScalarTower Fq C Y]
    (hC : TauCeti.IsFunctionField Fq C) (hY : TauCeti.IsFunctionField Fq Y)
    (hexY : IsIntegrallyClosedIn Fq Y)
    [FiniteDimensional C Y] [IsGalois C Y]
    (hab : ∀ σ τ : Y ≃ₐ[C] Y, σ * τ = τ * σ)
    (hunram : TauCeti.Divisor.different Fq Y hC = 0)
    (H : Subgroup (Y ≃ₐ[C] Y)) :
    let E := IntermediateField.fixedField H
    let _ : Algebra Fq E := ((algebraMap C E).comp (algebraMap Fq C)).toAlgebra
    have _ : IsScalarTower Fq Fq E := .of_algebraMap_eq fun _ ↦ rfl
    have _ : IsScalarTower Fq C E := .of_algebraMap_eq fun _ ↦ rfl
    have _ : IsScalarTower Fq E Y := .of_algebraMap_eq fun x ↦ by
      rw [RingHom.algebraMap_toAlgebra, RingHom.comp_apply,
        ← IsScalarTower.algebraMap_apply C (↥E) Y, ← IsScalarTower.algebraMap_apply Fq C Y]
    have _ : H.Normal := subgroup_normal_of_abelian hab H
    have _ : FiniteDimensional C E := FiniteDimensional.left C E Y
    have _ : IsGalois C E := IsGalois.of_fixedField_normal_subgroup H
    have _ : Algebra.IsSeparable C E := Algebra.isSeparable_tower_bot_of_isSeparable C E Y
    ∃ (hE : TauCeti.IsFunctionField Fq E),
      IsIntegrallyClosedIn Fq E ∧
      ∃ (habE : ∀ σ τ : E ≃ₐ[C] E, σ * τ = τ * σ)
        (hunramE : TauCeti.Divisor.different Fq E hC = 0),
        ∀ D : TauCeti.Divisor Fq C,
          (AlgEquiv.restrictNormalHom E).toAdditive (frobDiv hC hY hab hunram D) =
            frobDiv hC hE habE hunramE D := by
  intro E _ _ _ _ _ _ _ _
  have hE : TauCeti.IsFunctionField Fq E := hC.finite_extension
  have hexE : IsIntegrallyClosedIn Fq E := by
    rw [TauCeti.isIntegrallyClosedIn_iff_forall_isAlgebraic]
    intro x hx
    obtain ⟨c, hc⟩ := (TauCeti.isIntegrallyClosedIn_iff_forall_isAlgebraic.mp hexY) (x : Y)
      (hx.isIntegral.map (IsScalarTower.toAlgHom Fq E Y)).isAlgebraic
    exact ⟨c, Subtype.ext (by rwa [IsScalarTower.algebraMap_apply Fq (↥E) Y] at hc)⟩
  have habE : ∀ σ τ : E ≃ₐ[C] E, σ * τ = τ * σ := fun σ τ ↦ by
    obtain ⟨σ', rfl⟩ := AlgEquiv.restrictNormalHom_surjective (F := C) (K₁ := E) (E := Y) σ
    obtain ⟨τ', rfl⟩ := AlgEquiv.restrictNormalHom_surjective (F := C) (K₁ := E) (E := Y) τ
    rw [← map_mul, ← map_mul, hab σ' τ']
  have hunramE : TauCeti.Divisor.different Fq E hC = 0 := by
    rw [TauCeti.Divisor.different_eq_zero_iff]
    intro Q_E
    obtain ⟨Q, hQ⟩ := TauCeti.Place.restrict_surjective_of_finiteDimensional hE hY Q_E
    have hrun := ramificationIdx_eq_one_and_isSeparable_of_different_eq_zero hC hunram Q
    have he_mul := TauCeti.Place.ramificationIdx_restrict_mul (k₁ := Fq) (F₀ := C) (F₁ := E) Q
    change Q.restrict Fq E = Q_E at hQ
    rw [hrun.1, hQ] at he_mul
    have heE : TauCeti.Place.ramificationIdx C Q_E = 1 :=
      Nat.dvd_one.mp ⟨_, by rw [mul_comm, ← he_mul]⟩
    have := finite_residueField hC (Q_E.restrict Fq C)
    have : FiniteDimensional (Q_E.restrict Fq C).ResidueField Q_E.ResidueField :=
      TauCeti.Place.finiteDimensional_residueField_restrict Fq C Q_E
    exact (TauCeti.Place.differentExponent_eq_zero_iff Fq C Q_E).mpr
      ((TauCeti.Place.ramificationIdx_eq_one_and_isSeparable_iff_isUnramifiedAt Fq C Q_E).mp
        ⟨heE, inferInstance⟩)
  refine ⟨hE, hexE, habE, hunramE, fun D ↦ ?_⟩
  let : CommGroup (Y ≃ₐ[C] Y) := ⟨hab⟩
  let : CommGroup (E ≃ₐ[C] E) := ⟨habE⟩
  have hpoint (P : TauCeti.Place Fq C) :
      (AlgEquiv.restrictNormalHom E).toAdditive
        (frobDiv hC hY hab hunram (TauCeti.AlgebraicGeometry.WeilDivisor.ofPoint P)) =
          frobDiv hC hE habE hunramE (TauCeti.AlgebraicGeometry.WeilDivisor.ofPoint P) := by
    rw [frobDiv_ofPoint, frobDiv_ofPoint]
    obtain ⟨Q, hQ⟩ := TauCeti.Place.restrict_surjective_of_finiteDimensional hC hY P
    have hQE : (Q.restrict Fq E).restrict Fq C = P := by rwa [TauCeti.Place.restrict_restrict]
    rw [placeFrob_eq_localFrob hC hY hab hunram hQ,
      placeFrob_eq_localFrob hC hE habE hunramE hQE]
    refine congrArg Additive.ofMul ?_
    set τ := localFrob hC hY hunram Q
    set QE := Q.restrict Fq E
    have hτ_mem : AlgEquiv.restrictNormalHom E τ ∈ QE.integers.decompositionSubgroup C := by
      rw [← TauCeti.Place.stabilizer_eq_decompositionSubgroup, MulAction.mem_stabilizer_iff]
      refine (TauCeti.Place.eq_of_integers_le fun x hx ↦ ?_).symm
      rw [TauCeti.Place.mem_integers_iff]
      conv_lhs => rw [← (AlgEquiv.restrictNormalHom E τ).apply_symm_apply x]
      rw [TauCeti.Place.valuation_smul_apply, ← TauCeti.Place.mem_integers_iff,
        TauCeti.Place.mem_integers_restrict_iff Fq (↥E) Q]
      have hact : ((AlgEquiv.restrictNormalHom E τ).symm x : Y) = τ.symm (x : Y) := by
        change (((AlgEquiv.restrictNormalHom E τ)⁻¹ x : E) : Y) = _
        rw [← map_inv, AlgEquiv.restrictNormalHom_apply]; rfl
      change ((AlgEquiv.restrictNormalHom E τ).symm x : Y) ∈ Q.integers
      rw [hact]
      let gτ : Q.integers.decompositionSubgroup C :=
        ⟨τ, localFrob_mem_decompositionSubgroup hC hY hunram Q⟩
      exact (TauCeti.Place.mem_integers_decompositionSubgroup_apply C Q gτ⁻¹).mpr
        ((TauCeti.Place.mem_integers_restrict_iff Fq E Q x).mp hx)
    have hres_eq : residueAut C QE ⟨AlgEquiv.restrictNormalHom E τ, hτ_mem⟩ =
        frobResidueAut hC hE QE := by
      ext z
      obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective (R := QE.integers) z
      rw [residueAut_residue C, frobResidueAut_apply]
      apply (IsLocalRing.ResidueField.map (algebraMap QE.integers Q.integers)).injective
      rw [map_pow, IsLocalRing.ResidueField.map_residue, IsLocalRing.ResidueField.map_residue]
      have hlhs : algebraMap QE.integers Q.integers
          ((⟨AlgEquiv.restrictNormalHom E τ, hτ_mem⟩ : QE.integers.decompositionSubgroup C) • x) =
          ⟨τ (algebraMap QE.integers Q.integers x : Y),
            (TauCeti.Place.mem_integers_decompositionSubgroup_apply C Q
              ⟨τ, localFrob_mem_decompositionSubgroup hC hY hunram Q⟩).mpr
              (algebraMap QE.integers Q.integers x).2⟩ := Subtype.ext <| by
        change (algebraMap QE.integers Q.integers
          ((⟨AlgEquiv.restrictNormalHom E τ, hτ_mem⟩ : QE.integers.decompositionSubgroup C) • x) : Y) =
          τ ((algebraMap QE.integers Q.integers x : Q.integers) : Y)
        rw [TauCeti.Place.coe_algebraMap_integers]
        change ((AlgEquiv.restrictNormalHom E τ) x : Y) = τ (x : Y)
        rw [AlgEquiv.restrictNormalHom_apply]
      rw [hlhs, residue_localFrob hC hY hunram Q (algebraMap QE.integers Q.integers x), hQE, ← hQ]
    have he := (ramificationIdx_eq_one_and_isSeparable_of_different_eq_zero hC hunramE QE).1
    let g₁ : QE.integers.decompositionSubgroup C :=
      ⟨localFrob hC hE hunramE QE, localFrob_mem_decompositionSubgroup hC hE hunramE QE⟩
    let g₂ : QE.integers.decompositionSubgroup C := ⟨AlgEquiv.restrictNormalHom E τ, hτ_mem⟩
    exact congrArg Subtype.val ((residueAutEquiv hC hE QE he).injective (a₁ := g₂) (a₂ := g₁) (by
      have hg₁ : g₁ = (residueAutEquiv hC hE QE he).symm (frobResidueAut hC hE QE) := Subtype.ext rfl
      rw [hg₁, MulEquiv.apply_symm_apply, residueAutEquiv_apply, hres_eq]))
  induction D using Finsupp.induction with
  | zero => simp
  | single_add P n D _ _ ih =>
    simp only [TauCeti.AlgebraicGeometry.WeilDivisor.single_eq_zsmul_ofPoint,
      map_add, map_zsmul, hpoint P, ih]

private theorem exists_prime_pow_mul_not_dvd {ℓ n : ℕ} (hℓ : ℓ.Prime) (hn : 0 < n) (hdvd : ℓ ∣ n) :
    ∃ r m : ℕ, 1 ≤ r ∧ ¬ ℓ ∣ m ∧ n = ℓ ^ r * m := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases hdvd with ⟨k, rfl⟩
    have hk : 0 < k := Nat.pos_of_mul_pos_left hn
    by_cases hk_dvd : ℓ ∣ k
    · obtain ⟨r, m, _, hm, hkm⟩ := ih k (lt_mul_of_one_lt_left hk hℓ.one_lt) hk hk_dvd
      exact ⟨r + 1, m, by omega, hm, by rw [hkm, pow_succ', mul_assoc]⟩
    · exact ⟨1, k, le_rfl, hk_dvd, by rw [pow_one]⟩

/-- Reduction of `frobDiv D = 0` to prime-power cyclic unramified quotients `E / C`. -/
private theorem frobDiv_eq_zero_of_forall_primePow_cyclic.{u_1, u_2, u_3}
    {Fq : Type u_1} {C : Type u_2} {Y : Type u_3} [Field Fq] [Finite Fq] [Field C] [Field Y]
    [Algebra Fq C] [Algebra Fq Y] [Algebra C Y] [IsScalarTower Fq C Y]
    (hC : TauCeti.IsFunctionField Fq C) (hY : TauCeti.IsFunctionField Fq Y)
    (hexY : IsIntegrallyClosedIn Fq Y)
    [FiniteDimensional C Y] [IsGalois C Y]
    (hab : ∀ σ τ : Y ≃ₐ[C] Y, σ * τ = τ * σ)
    (hunram : TauCeti.Divisor.different Fq Y hC = 0)
    (hcyc : ∀ (E : Type u_3) [Field E] [Algebra Fq E] [Algebra C E] [IsScalarTower Fq C E]
      (hE : TauCeti.IsFunctionField Fq E), IsIntegrallyClosedIn Fq E →
      ∀ [FiniteDimensional C E] [Algebra.IsSeparable C E] [IsGalois C E] [IsCyclic (E ≃ₐ[C] E)]
      (habE : ∀ σ τ : E ≃ₐ[C] E, σ * τ = τ * σ)
      (hunramE : TauCeti.Divisor.different Fq E hC = 0)
      (ℓ r : ℕ) (_ : ℓ.Prime) (_ : 1 ≤ r) (_ : Nat.card (E ≃ₐ[C] E) = ℓ ^ r)
      (f : Cˣ), frobDiv hC hE habE hunramE (TauCeti.Divisor.principal hC f) = 0)
    (f : Cˣ) :
    frobDiv hC hY hab hunram (TauCeti.Divisor.principal hC f) = 0 := by
  classical
  let : CommGroup (Y ≃ₐ[C] Y) := ⟨hab⟩
  set σ : Y ≃ₐ[C] Y := Additive.toMul (frobDiv hC hY hab hunram (TauCeti.Divisor.principal hC f))
  by_contra hne
  obtain ⟨χ, hχσ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity
    (G := Y ≃ₐ[C] Y) (M := ℂ) (fun h ↦ hne (Additive.toMul.injective h))
  let Im := χ.range
  have hIm_cyc : IsCyclic Im := by
    let := Fintype.ofFinite Im
    refine isCyclic_of_card_pow_eq_one_le (α := Im) fun n hn ↦ ?_
    have hsub : (Finset.univ.filter fun u : Im ↦ u ^ n = 1).image (fun u : Im ↦ ((u : ℂˣ) : ℂ)) ⊆
        (Polynomial.X ^ n - Polynomial.C 1 : Polynomial ℂ).roots.toFinset := by
      intro z hz
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hz
      rw [Multiset.mem_toFinset, Polynomial.mem_roots (Polynomial.X_pow_sub_C_ne_zero hn 1),
        Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_C, sub_eq_zero]
      exact congrArg (fun x : Im ↦ ((x : ℂˣ) : ℂ)) (Finset.mem_filter.mp hu).2
    calc (Finset.univ.filter fun u : Im ↦ u ^ n = 1).card
        = ((Finset.univ.filter fun u : Im ↦ u ^ n = 1).image (fun u : Im ↦ ((u : ℂˣ) : ℂ))).card :=
          (Finset.card_image_of_injective _ (Units.val_injective.comp Subtype.val_injective)).symm
      _ ≤ (Polynomial.X ^ n - Polynomial.C 1 : Polynomial ℂ).roots.toFinset.card :=
          Finset.card_le_card hsub
      _ ≤ (Polynomial.X ^ n - Polynomial.C 1 : Polynomial ℂ).roots.card := Multiset.toFinset_card_le _
      _ ≤ (Polynomial.X ^ n - Polynomial.C 1 : Polynomial ℂ).natDegree := Polynomial.card_roots' _
      _ ≤ n := (Polynomial.natDegree_sub_le _ _).trans (max_le (Polynomial.natDegree_X_pow_le n) (by simp))
  let a : Im := ⟨χ σ, σ, rfl⟩
  have hord_lt : 1 < orderOf a := by
    have ha1 : a ≠ 1 := fun h ↦ hχσ (congrArg Subtype.val h)
    have : orderOf a ≠ 1 := fun h ↦ ha1 (orderOf_eq_one_iff.mp h)
    have : 0 < orderOf a := orderOf_pos a
    omega
  let ℓ := (orderOf a).minFac
  have hℓ : ℓ.Prime := Nat.minFac_prime hord_lt.ne'
  have hℓ_dvd_ord : ℓ ∣ orderOf a := Nat.minFac_dvd _
  obtain ⟨r, m, hr, hnot_dvd_m, hcard_eq⟩ :=
    exists_prime_pow_mul_not_dvd hℓ Nat.card_pos (hℓ_dvd_ord.trans (orderOf_dvd_natCard (x := a)))
  let ψ : (Y ≃ₐ[C] Y) →* Im := (powMonoidHom m).comp χ.rangeRestrict
  have hψσ : ψ σ ≠ 1 := fun h1 ↦ hnot_dvd_m (hℓ_dvd_ord.trans (orderOf_dvd_of_pow_eq_one h1))
  let H := ψ.ker
  let E := IntermediateField.fixedField H
  let : Algebra Fq E := ((algebraMap C E).comp (algebraMap Fq C)).toAlgebra
  have : IsScalarTower Fq Fq E := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower Fq C E := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower Fq E Y := .of_algebraMap_eq fun x ↦ by
    rw [RingHom.algebraMap_toAlgebra, RingHom.comp_apply,
      ← IsScalarTower.algebraMap_apply C (↥E) Y, ← IsScalarTower.algebraMap_apply Fq C Y]
  have : H.Normal := subgroup_normal_of_abelian hab H
  have : FiniteDimensional C E := FiniteDimensional.left C E Y
  have : Algebra.IsSeparable C E := Algebra.isSeparable_tower_bot_of_isSeparable C E Y
  have : IsGalois C E := IsGalois.of_fixedField_normal_subgroup H
  obtain ⟨hE, hexE, habE, hunramE, hres⟩ := frobDiv_fixedField hC hY hexY hab hunram H
  have hE_iso : (E ≃ₐ[C] E) ≃* ψ.range :=
    (IsGalois.normalAutEquivQuotient H).symm.trans (QuotientGroup.quotientKerEquivRange ψ)
  have : IsCyclic (E ≃ₐ[C] E) := isCyclic_of_surjective _ hE_iso.symm.surjective
  have hall_pow : ∀ z : ψ.range, z ^ (ℓ ^ r) = 1 := by
    rintro ⟨y, g, rfl⟩
    ext1
    change (χ.rangeRestrict g ^ m) ^ (ℓ ^ r) = 1
    rw [← pow_mul, mul_comm, ← hcard_eq]
    let := Fintype.ofFinite Im
    rw [Nat.card_eq_fintype_card]
    exact pow_card_eq_one
  have hcard_dvd : Nat.card (E ≃ₐ[C] E) ∣ ℓ ^ r := by
    rw [Nat.card_congr hE_iso.toEquiv]
    obtain ⟨gen, hgen⟩ := (inferInstance : IsCyclic ψ.range)
    rw [← orderOf_eq_card_of_forall_mem_zpowers hgen]
    exact orderOf_dvd_of_pow_eq_one (hall_pow gen)
  obtain ⟨s, _, hs_card⟩ := (Nat.dvd_prime_pow hℓ).mp hcard_dvd
  have hs_pos : 1 ≤ s := by
    by_contra hs0
    have hs_eq0 : s = 0 := by omega
    rw [hs_eq0, pow_zero, Nat.card_eq_one_iff_unique] at hs_card
    have : Subsingleton (E ≃ₐ[C] E) := hs_card.1
    exact hψσ (congrArg Subtype.val (hE_iso.symm.injective
      ((Subsingleton.elim (hE_iso.symm ⟨ψ σ, σ, rfl⟩) 1).trans (map_one hE_iso.symm).symm) :
      (⟨ψ σ, σ, rfl⟩ : ψ.range) = 1))
  have hfrobE := hcyc (↥E) hE hexE habE hunramE ℓ s hℓ hs_pos hs_card f
  have hfrob_res := hres (TauCeti.Divisor.principal hC f)
  rw [hfrobE] at hfrob_res
  have hσ_fix : σ ∈ E.fixingSubgroup :=
    (IntermediateField.mem_fixingSubgroup_iff _ _).mpr fun x hx ↦ by
      have hσ_res1 : AlgEquiv.restrictNormalHom E σ = 1 := congrArg Additive.toMul hfrob_res
      have h1 : AlgEquiv.restrictNormalHom E σ ⟨x, hx⟩ = ⟨x, hx⟩ := by
        rw [hσ_res1, AlgEquiv.one_apply]
      simpa [AlgEquiv.restrictNormalHom_apply] using congrArg Subtype.val h1
  rw [IntermediateField.fixingSubgroup_fixedField] at hσ_fix
  exact hψσ (MonoidHom.mem_ker.mp hσ_fix)

section ConstantExtensionHelpers

open Polynomial

private def algHomEqualizerField {K A B : Type*} [Field K] [Field A] [Field B]
    [Algebra K A] (f g : A →+* B)
    (hf : ∀ e : K, f (algebraMap K A e) = g (algebraMap K A e)) :
    IntermediateField K A where
  toSubalgebra :=
    { carrier := {w | f w = g w}
      mul_mem' ha hb := by simp_all
      one_mem' := by simp
      add_mem' ha hb := by simp_all
      zero_mem' := by simp
      algebraMap_mem' := hf }
  inv_mem' x hx := by change f x⁻¹ = g x⁻¹; simp [show f x = g x from hx]

variable {Fq k' F F' : Type*} [Field Fq] [Finite Fq] [Field k'] [Field F] [Field F']
  [Algebra Fq k'] [Algebra Fq F] [Algebra Fq F'] [Algebra k' F'] [Algebra F F']
  [IsScalarTower Fq k' F'] [IsScalarTower Fq F F'] [FiniteDimensional Fq k']

private theorem constExt_frobeniusLift
    (hex : IsIntegrallyClosedIn Fq F) (hcomp : TauCeti.constantCompositum F k' F' = ⊤) :
    ∃ τ : F' ≃ₐ[F] F', ∀ c : k', τ (algebraMap k' F' c) = algebraMap k' F' (c ^ Nat.card Fq) := by
  have : Algebra.IsSeparable Fq k' := inferInstance
  have : FiniteDimensional F F' := TauCeti.finiteDimensional_of_constantCompositum_eq_top (k := Fq) hcomp
  have hfinrk : Module.finrank F F' = Module.finrank Fq k' := by
    rw [← IntermediateField.finrank_top' (F := F) (E := F'), ← hcomp,
      TauCeti.finrank_constantCompositum_eq_finrank_of_isSeparable F k' F' hex]
  obtain ⟨θ, hθ⟩ := Field.exists_primitive_element Fq k'
  let θ' : F' := algebraMap k' F' θ
  have hEθ : F⟮θ'⟯ = ⊤ := by
    rw [← hcomp, TauCeti.constantCompositum_eq_adjoin_of_adjoin_eq_top F k' F' {θ} hθ]; simp [θ']
  let g := minpoly Fq θ
  have hg_int : IsIntegral Fq θ := Algebra.IsIntegral.isIntegral θ
  have hθ'_int : IsIntegral F θ' := (hg_int.map (IsScalarTower.toAlgHom Fq k' F')).tower_top
  have hdvd : minpoly F θ' ∣ g.map (algebraMap Fq F) := minpoly.dvd F θ' (by
    rw [Polynomial.aeval_map_algebraMap]
    change Polynomial.aeval ((IsScalarTower.toAlgHom Fq k' F') θ) g = 0
    rw [Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero])
  have hdeg_min : (minpoly F θ').natDegree = Module.finrank F F' := by
    rw [← IntermediateField.adjoin.finrank hθ'_int, hEθ, IntermediateField.finrank_top']
  have hdeg_g : (g.map (algebraMap Fq F)).natDegree = Module.finrank Fq k' := by
    rw [Polynomial.natDegree_map_eq_of_injective (algebraMap Fq F).injective,
      ← IntermediateField.adjoin.finrank hg_int, hθ, IntermediateField.finrank_top']
  have hmin_eq : minpoly F θ' = g.map (algebraMap Fq F) :=
    (Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hθ'_int)
      ((minpoly.monic hg_int).map _) hdvd (by rw [hdeg_g, hdeg_min, hfinrk])).symm
  have hpow_root : Polynomial.aeval (θ' ^ Nat.card Fq) (minpoly F θ') = 0 := by
    rw [hmin_eq, Polynomial.aeval_map_algebraMap]
    dsimp only [θ']
    rw [← map_pow]
    have hpow_eq : g.aeval (θ ^ Nat.card Fq) = (g.aeval θ) ^ Nat.card Fq := by
      let := Fintype.ofFinite Fq
      rw [Nat.card_eq_fintype_card]
      simpa only [_root_.FiniteField.frobeniusAlgHom_apply] using
        Polynomial.aeval_algHom_apply (_root_.FiniteField.frobeniusAlgHom Fq k') θ g
    have hval := Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom Fq k' F') (θ ^ Nat.card Fq) g
    rwa [IsScalarTower.toAlgHom_apply, hpow_eq, minpoly.aeval, zero_pow Nat.card_pos.ne',
      map_zero] at hval
  have hpow_int : IsIntegral F (θ' ^ Nat.card Fq) := hθ'_int.pow _
  have hmin_pow : minpoly F θ' = minpoly F (θ' ^ Nat.card Fq) :=
    (Polynomial.eq_of_monic_of_associated (minpoly.monic hpow_int) (minpoly.monic hθ'_int)
      ((minpoly.irreducible hpow_int).associated_of_dvd (minpoly.irreducible hθ'_int)
        (minpoly.dvd F _ hpow_root))).symm
  have hEpow : F⟮θ' ^ Nat.card Fq⟯ = ⊤ := IntermediateField.eq_of_le_of_finrank_eq le_top (by
    rw [IntermediateField.adjoin.finrank hpow_int, ← hmin_pow, hdeg_min, IntermediateField.finrank_top'])
  let pb := IntermediateField.adjoin.powerBasis hθ'_int
  let pb' := IntermediateField.adjoin.powerBasis hpow_int
  have hmin_pb : minpoly F pb.gen = minpoly F pb'.gen := by
    have h1 : minpoly F pb.gen = minpoly F θ' := by
      have hm := minpoly.algHom_eq F⟮θ'⟯.val Subtype.val_injective pb.gen
      simpa [pb, IntermediateField.AdjoinSimple.coe_gen] using hm.symm
    have h2 : minpoly F pb'.gen = minpoly F (θ' ^ Nat.card Fq) := by
      have hm := minpoly.algHom_eq F⟮θ' ^ Nat.card Fq⟯.val Subtype.val_injective pb'.gen
      simpa [pb', IntermediateField.AdjoinSimple.coe_gen] using hm.symm
    rw [h1, h2, hmin_pow]
  let e_sub := pb.equivOfMinpoly pb' hmin_pb
  let τ : F' ≃ₐ[F] F' :=
    (IntermediateField.topEquiv.symm.trans (IntermediateField.equivOfEq hEθ.symm)).trans
      (e_sub.trans ((IntermediateField.equivOfEq hEpow).trans IntermediateField.topEquiv))
  have hτθ : τ θ' = θ' ^ Nat.card Fq := by
    have hgen := congrArg Subtype.val (pb.equivOfMinpoly_gen pb' hmin_pb)
    have hcoe : (⟨θ', IntermediateField.mem_adjoin_simple_self F θ'⟩ : F⟮θ'⟯) = pb.gen :=
      Subtype.ext (IntermediateField.AdjoinSimple.coe_gen F θ').symm
    change ((e_sub ⟨θ', IntermediateField.mem_adjoin_simple_self F θ'⟩ : F⟮θ' ^ Nat.card Fq⟯) : F') = _
    rw [hcoe]
    simp [e_sub, pb', IntermediateField.AdjoinSimple.coe_gen]
  refine ⟨τ, fun c ↦ ?_⟩
  let := Fintype.ofFinite Fq
  let f1 : k' →ₐ[Fq] F' := (τ.toAlgHom.restrictScalars Fq).comp (IsScalarTower.toAlgHom Fq k' F')
  let f2 : k' →ₐ[Fq] F' :=
    (IsScalarTower.toAlgHom Fq k' F').comp (_root_.FiniteField.frobeniusAlgHom Fq k')
  have hle : Fq⟮θ⟯ ≤ algHomEqualizerField f1.toRingHom f2.toRingHom (fun e ↦ by simp [f1, f2]) :=
    IntermediateField.adjoin_simple_le_iff.mpr (by
      change f1 θ = f2 θ
      simpa [f1, f2, Nat.card_eq_fintype_card] using hτθ)
  have hc : f1 c = f2 c := hle (hθ ▸ IntermediateField.mem_top : c ∈ Fq⟮θ⟯)
  simpa [f1, f2, Nat.card_eq_fintype_card] using hc

private theorem constExt_isGalois [Normal Fq k']
    (hcomp : TauCeti.constantCompositum F k' F' = ⊤) :
    IsGalois F F' := by
  have : Algebra.IsSeparable Fq k' := inferInstance
  have : FiniteDimensional F F' := TauCeti.finiteDimensional_of_constantCompositum_eq_top (k := Fq) hcomp
  have : Algebra.IsSeparable F F' := TauCeti.isSeparable_of_constantCompositum_eq_top (k := Fq) hcomp
  obtain ⟨θ, hθ⟩ := Field.exists_primitive_element Fq k'
  let θ' : F' := algebraMap k' F' θ
  have hEθ : F⟮θ'⟯ = ⊤ := by
    rw [← hcomp, TauCeti.constantCompositum_eq_adjoin_of_adjoin_eq_top F k' F' {θ} hθ]; simp [θ']
  have hθ'_int : IsIntegral F θ' :=
    ((Algebra.IsIntegral.isIntegral (R := Fq) θ).map (IsScalarTower.toAlgHom Fq k' F')).tower_top
  have hdvd : minpoly F θ' ∣ (minpoly Fq θ).map (algebraMap Fq F) := minpoly.dvd F θ' (by
    rw [Polynomial.aeval_map_algebraMap]
    change Polynomial.aeval ((IsScalarTower.toAlgHom Fq k' F') θ) (minpoly Fq θ) = 0
    rw [Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero])
  have hspl_F' : ((minpoly Fq θ).map (algebraMap Fq F')).Splits := by
    rw [IsScalarTower.algebraMap_eq Fq k' F', ← Polynomial.map_map]
    exact (‹Normal Fq k'›.splits θ).map (algebraMap k' F')
  have hspl_min : ((minpoly F θ').map (algebraMap F F')).Splits := by
    have hmap_dvd : (minpoly F θ').map (algebraMap F F') ∣ (minpoly Fq θ).map (algebraMap Fq F') := by
      rw [IsScalarTower.algebraMap_eq Fq F F', ← Polynomial.map_map]
      exact Polynomial.map_dvd (algebraMap F F') hdvd
    exact hspl_F'.of_dvd (Polynomial.map_ne_zero (minpoly.ne_zero (Algebra.IsIntegral.isIntegral θ)))
      hmap_dvd
  have : Polynomial.IsSplittingField F F' (minpoly F θ') :=
    ⟨hspl_min, eq_top_iff.mpr (by
      rw [← IntermediateField.top_toSubalgebra, ← hEθ,
        IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hθ'_int.isAlgebraic]
      exact Algebra.adjoin_mono (Set.singleton_subset_iff.mpr
        ((Polynomial.mem_rootSet_of_ne (minpoly.ne_zero hθ'_int)).mpr (minpoly.aeval F θ'))))⟩
  have : Normal F F' := Normal.of_isSplittingField (minpoly F θ')
  exact ⟨⟩

end ConstantExtensionHelpers

section KummerCase

open Polynomial

private theorem exists_isPrimitiveRoot_of_splits_X_pow_sub_one {k' : Type*} [Field k'] [Finite k']
    {m : ℕ} (hm : 0 < m) (hsep : (X ^ m - 1 : k'[X]).Separable)
    (hspl : (X ^ m - 1 : k'[X]).Splits) :
    ∃ ζ : k', IsPrimitiveRoot ζ m := by
  let := Fintype.ofFinite k'
  have : NeZero m := ⟨hm.ne'⟩
  have hcard_roots : Fintype.card ((X ^ m - 1 : k'[X]).rootSet k') = m := by
    rw [show (X ^ m - 1 : k'[X]) = X ^ m - C 1 by simp] at hsep hspl ⊢
    rw [Polynomial.card_rootSet_eq_natDegree hsep (by simpa using hspl), Polynomial.natDegree_X_pow_sub_C]
  let f : ((X ^ m - 1 : k'[X]).rootSet k') → rootsOfUnity m k' := fun r ↦ by
    have hr : (r : k') ^ m = 1 := by
      simpa [sub_eq_zero] using (Polynomial.mem_rootSet_of_ne (Polynomial.X_pow_sub_C_ne_zero hm 1)).mp r.2
    exact ⟨(IsUnit.mk0 (r : k') fun h ↦ by simp [h, hm.ne'] at hr).unit,
      by simp [mem_rootsOfUnity, ← Units.val_inj, hr]⟩
  have hf_inj : Function.Injective f := fun a b hab ↦
    Subtype.ext (congrArg (fun u : rootsOfUnity m k' ↦ ((u : k'ˣ) : k')) hab)
  have hle : m ≤ Nat.card (rootsOfUnity m k') := by
    calc m = Nat.card ((X ^ m - 1 : k'[X]).rootSet k') := by rw [Nat.card_eq_fintype_card, hcard_roots]
      _ ≤ Nat.card (rootsOfUnity m k') := Nat.card_le_card_of_injective f hf_inj
  have : HasEnoughRootsOfUnity k' m := HasEnoughRootsOfUnity.of_card_le hle
  exact HasEnoughRootsOfUnity.exists_isPrimitiveRoot k' m

private theorem isCyclic_kummer_cocycle {k' K L : Type*}
    [Field k'] [Field K] [Field L]
    [Algebra k' K] [Algebra k' L] [Algebra K L] [IsScalarTower k' K L]
    [FiniteDimensional K L] [IsGalois K L] [IsCyclic (L ≃ₐ[K] L)]
    {ζ : k'} (hζ : IsPrimitiveRoot ζ (Nat.card (L ≃ₐ[K] L))) :
    ∃ (χ : (L ≃ₐ[K] L) →* k'ˣ) (y : Lˣ) (u : Kˣ),
      Function.Injective χ ∧
      (y : L) ^ Nat.card (L ≃ₐ[K] L) = algebraMap K L (u : K) ∧
      ∀ σ : L ≃ₐ[K] L, σ (y : L) = algebraMap k' L (χ σ : k') * (y : L) := by
  classical
  set m := Nat.card (L ≃ₐ[K] L)
  have hm_pos : 0 < m := Nat.card_pos
  obtain ⟨σ₀, hσ₀⟩ := ‹IsCyclic (L ≃ₐ[K] L)›
  have hfin : IsOfFinOrder σ₀ := isOfFinOrder_of_finite σ₀
  have hordσ : orderOf σ₀ = m := orderOf_eq_card_of_forall_mem_zpowers hσ₀
  let ζ_u : k'ˣ := (hζ.isUnit hm_pos.ne').unit
  have hζ_pow : ζ_u ^ m = 1 := Units.ext <| by rw [Units.val_pow_eq_pow_val, Units.val_one]; exact hζ.pow_eq_one
  let idx : (L ≃ₐ[K] L) → Fin m := fun σ ↦ Fin.cast hordσ ((finEquivZPowers hfin).symm ⟨σ, hσ₀ σ⟩)
  have hidx_pow (σ : L ≃ₐ[K] L) : σ₀ ^ (idx σ : ℕ) = σ :=
    congrArg Subtype.val ((finEquivZPowers hfin).apply_symm_apply ⟨σ, hσ₀ σ⟩)
  have hζ_mod (n : ℕ) : ζ_u ^ (n % m) = ζ_u ^ n := by
    conv_rhs => rw [← Nat.div_add_mod n m]
    rw [pow_add, pow_mul, hζ_pow, one_pow, one_mul]
  let χ : (L ≃ₐ[K] L) →* k'ˣ :=
    { toFun := fun σ ↦ ζ_u ^ (idx σ : ℕ)
      map_one' := by
        have he : (finEquivZPowers hfin).symm ⟨1, hσ₀ 1⟩ = ⟨0, orderOf_pos σ₀⟩ :=
          (finEquivZPowers hfin).symm_apply_eq.mpr (Subtype.ext (by simp [finEquivZPowers_apply]))
        simp [idx, he]
      map_mul' := fun σ τ ↦ by
        have heq : (finEquivZPowers hfin).symm ⟨σ * τ, hσ₀ (σ * τ)⟩ =
            ⟨((idx σ : ℕ) + (idx τ : ℕ)) % orderOf σ₀, Nat.mod_lt _ (orderOf_pos σ₀)⟩ :=
          (finEquivZPowers hfin).symm_apply_eq.mpr
            (Subtype.ext (by simp [finEquivZPowers_apply, pow_mod_orderOf, pow_add, hidx_pow]))
        have hidx_eq : (idx (σ * τ) : ℕ) = ((idx σ : ℕ) + (idx τ : ℕ)) % m := by
          simp [idx, heq, hordσ]
        rw [hidx_eq, hζ_mod, pow_add] }
  have hχ_inj : Function.Injective χ := fun σ τ h ↦ by
    have hmul : χ (σ * τ⁻¹) = 1 := by simp [map_mul, map_inv, h]
    have hpow1 : ζ ^ (idx (σ * τ⁻¹) : ℕ) = 1 := by simpa [χ, ζ_u] using congrArg Units.val hmul
    have h0 : (idx (σ * τ⁻¹) : ℕ) = 0 :=
      Nat.eq_zero_of_dvd_of_lt ((hζ.pow_eq_one_iff_dvd _).mp hpow1) (idx (σ * τ⁻¹)).isLt
    have h1 : σ * τ⁻¹ = 1 := by rw [← hidx_pow (σ * τ⁻¹), h0, pow_zero]
    exact mul_inv_eq_one.mp h1
  let f : (L ≃ₐ[K] L) → Lˣ := fun σ ↦ Units.map (algebraMap k' L : k' →* L) (χ σ)
  have hcocycle : groupCohomology.IsMulCocycle₁ f := fun σ τ ↦ by
    have hfix : σ • f τ = f τ := Units.ext <| by
      change σ (algebraMap k' L (χ τ : k')) = algebraMap k' L (χ τ : k')
      rw [IsScalarTower.algebraMap_apply k' K L, σ.commutes]
    rw [hfix]; apply Units.ext
    simp only [Units.coe_map, MonoidHom.coe_ofClass, f, Units.val_mul, map_mul]
    rw [mul_comm]
  obtain ⟨y, hy⟩ := groupCohomology.isMulCoboundary₁_of_isMulCocycle₁_of_aut_to_units f hcocycle
  have hy_apply (σ : L ≃ₐ[K] L) : σ (y : L) = algebraMap k' L (χ σ : k') * (y : L) := by
    have h := congrArg Units.val (hy σ)
    simp only [AlgEquiv.smul_units_def, Units.val_div_eq_div_val, Units.coe_map,
      MonoidHom.coe_ofClass, f] at h
    exact (div_eq_iff y.ne_zero).mp h
  have hym : (y : L) ^ m ∈ (⊥ : IntermediateField K L) := by
    rw [← OrderIso.map_bot IsGalois.intermediateFieldEquivSubgroup.symm]
    intro ⟨σ, _⟩
    change σ ((y : L) ^ m) = (y : L) ^ m
    have hχm : χ σ ^ m = 1 := by
      change (ζ_u ^ (idx σ : ℕ)) ^ m = 1
      rw [← pow_mul, mul_comm, pow_mul, hζ_pow, one_pow]
    rw [map_pow, hy_apply σ, mul_pow, ← map_pow, ← Units.val_pow_eq_pow_val, hχm,
      Units.val_one, map_one, one_mul]
  obtain ⟨u₀, hu₀⟩ := IntermediateField.mem_bot.mp hym
  exact ⟨χ, y, Units.mk0 u₀ fun h ↦ pow_ne_zero m y.ne_zero (by rw [h, map_zero] at hu₀; exact hu₀.symm),
    hχ_inj, hu₀.symm, hy_apply⟩

private theorem finiteField_algebraMap_norm_eq_prod_pow (K L : Type*) [Field K] [Field L]
    [Finite L] [Algebra K L] (x : L) :
    algebraMap K L (Algebra.norm K x) =
      ∏ i ∈ Finset.range (Module.finrank K L), x ^ (Nat.card K ^ i) := by
  have : Finite K := Finite.of_injective _ (algebraMap K L).injective
  let := Fintype.ofFinite K
  rw [Algebra.norm_eq_prod_automorphisms, Finset.prod_range]
  refine (Fintype.prod_bijective _ (_root_.FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow K L)
    _ _ fun i ↦ ?_).symm
  have hpow (y : L) (n : ℕ) : (_root_.FiniteField.frobeniusAlgEquivOfAlgebraic K L ^ n) y =
      y ^ (Nat.card K ^ n) := by
    induction n with
    | zero => simp
    | succ n ih =>
        rw [pow_succ', AlgEquiv.mul_apply, ih]
        simp [Nat.card_eq_fintype_card, ← pow_mul, pow_succ]
  exact (hpow x i.1).symm

private theorem normResidueOrOne_equivOfRingEquiv {k k' F F' : Type*}
    [Field k] [Finite k] [Field k'] [Field F] [Field F']
    [Algebra k F] [Algebra k' F'] (hF : TauCeti.IsFunctionField k F)
    (σ_k : k ≃+* k') (τ : F ≃+* F')
    (hcompat : ∀ c, τ (algebraMap k F c) = algebraMap k' F' (σ_k c))
    (P : TauCeti.Place k F) (x : Fˣ) :
    (normResidueOrOne (TauCeti.Place.equivOfRingEquiv σ_k τ hcompat P)
      (Units.map τ.toMonoidHom x) : k') =
      σ_k (normResidueOrOne P x : k) := by
  let Q := TauCeti.Place.equivOfRingEquiv σ_k τ hcompat P
  have hord_eq : Q.ord (τ (x : F)) = P.ord (x : F) := by
    simp [Q, TauCeti.Place.ord_equivOfRingEquiv]
  by_cases hx : P.ord (x : F) = 0
  · have hQx : Q.ord ((Units.map τ.toMonoidHom x : F'ˣ) : F') = 0 := by simpa using hord_eq.trans hx
    rw [normResidueOrOne_of_ord_eq_zero Q _ hQx, normResidueOrOne_of_ord_eq_zero P _ hx,
      coe_normResidue, coe_normResidue]
    let eR : P.integers ≃+* Q.integers := TauCeti.Place.integersEquivOfRingEquiv σ_k τ hcompat P
    let e : P.ResidueField ≃+* Q.ResidueField := IsLocalRing.ResidueField.mapEquiv eR
    have he_const (c : k) :
        e (algebraMap k P.ResidueField c) = algebraMap k' Q.ResidueField (σ_k c) := by
      have hc : eR (algebraMap k P.integers c) = algebraMap k' Q.integers (σ_k c) :=
        Subtype.ext ((TauCeti.Place.coe_integersEquivOfRingEquiv σ_k τ hcompat P _).trans (hcompat c))
      rw [IsScalarTower.algebraMap_apply k P.integers P.ResidueField,
        IsScalarTower.algebraMap_apply k' Q.integers Q.ResidueField,
        IsLocalRing.ResidueField.algebraMap_eq, IsLocalRing.ResidueField.algebraMap_eq,
        IsLocalRing.ResidueField.mapEquiv_apply, IsLocalRing.ResidueField.map_residue]
      exact congrArg (IsLocalRing.residue Q.integers) hc
    have he_res :
        e (residueUnit P x hx : P.ResidueField) =
          (residueUnit Q (Units.map τ.toMonoidHom x) hQx : Q.ResidueField) := by
      simp only [coe_residueUnit, e, IsLocalRing.ResidueField.mapEquiv_apply,
        IsLocalRing.ResidueField.map_residue]
      exact congrArg (IsLocalRing.residue Q.integers)
        (Subtype.ext (TauCeti.Place.coe_integersEquivOfRingEquiv σ_k τ hcompat P _))
    have : Finite P.ResidueField := finite_residueField hF P
    have : Finite Q.ResidueField := Finite.of_equiv _ e.toEquiv
    apply (algebraMap k' Q.ResidueField).injective
    rw [finiteField_algebraMap_norm_eq_prod_pow k' Q.ResidueField,
      ← TauCeti.Place.degree_eq_finrank, TauCeti.Place.degree_equivOfRingEquiv σ_k τ hcompat P,
      TauCeti.Place.degree_eq_finrank, Nat.card_congr σ_k.symm.toEquiv, ← he_res, ← he_const,
      finiteField_algebraMap_norm_eq_prod_pow k P.ResidueField, map_prod]
    exact Finset.prod_congr rfl fun i _ ↦ (map_pow _ _ _).symm
  · have hQne : Q.ord ((Units.map τ.toMonoidHom x : F'ˣ) : F') ≠ 0 := by simpa [hord_eq] using hx
    rw [normResidueOrOne_of_ord_ne_zero Q _ hQne, normResidueOrOne_of_ord_ne_zero P _ hx,
      Units.val_one, Units.val_one, map_one]

section PlaceRestrictEquiv

variable (Fq : Type*) {k' F' : Type*}
  [Field Fq] [Finite Fq] [Field k'] [Field F']
  [Algebra Fq k'] [Algebra Fq F'] [Algebra k' F'] [IsScalarTower Fq k' F']
  [FiniteDimensional Fq k']

private noncomputable def placeRestrictEquiv : TauCeti.Place k' F' ≃ TauCeti.Place Fq F' where
  toFun P' := P'.restrict Fq F'
  invFun R :=
    { valuation := R.valuation
      valuation_surjective := R.valuation_surjective
      isTrivialOn := ⟨fun c hc ↦ by
        have : Finite k' := Module.finite_of_finite Fq
        let := Fintype.ofFinite k'
        have hvn : R.valuation (algebraMap k' F' c) ^ (Fintype.card k' - 1) = 1 := by
          rw [← map_pow, ← map_pow, _root_.FiniteField.pow_card_sub_one_eq_one c hc, map_one, map_one]
        obtain ⟨a, ha⟩ := WithZero.ne_zero_iff_exists.mp (show R.valuation (algebraMap k' F' c) ≠ 0 by simp [hc])
        rw [← ha, ← WithZero.coe_pow, ← WithZero.coe_one, WithZero.coe_inj] at hvn
        have hvn' := congrArg Multiplicative.toAdd hvn
        rw [toAdd_pow, toAdd_one, smul_eq_zero] at hvn'
        have ha1 : a = 1 := Multiplicative.toAdd.injective
          ((hvn'.resolve_left (Nat.sub_pos_of_lt Fintype.one_lt_card).ne').trans toAdd_one.symm)
        rw [← ha, ha1, WithZero.coe_one]⟩ }
  left_inv P' := TauCeti.Place.eq_of_integers_le fun x hx ↦ by
    rw [TauCeti.Place.mem_integers_iff] at hx
    simpa using (TauCeti.Place.mem_integers_restrict_iff Fq F' P' x).mp
      ((P'.restrict Fq F').mem_integers_iff.mpr hx)
  right_inv R := TauCeti.Place.eq_of_integers_le fun x hx ↦ by
    have hx' := (TauCeti.Place.mem_integers_restrict_iff Fq F' _ x).mp hx
    rwa [Algebra.algebraMap_self, RingHom.id_apply, TauCeti.Place.mem_integers_iff,
      ← R.mem_integers_iff] at hx'

private theorem placeRestrictEquiv_ord (P' : TauCeti.Place k' F') (x : F') :
    (placeRestrictEquiv Fq P').ord x = P'.ord x := by
  obtain ⟨ϖ, hϖu⟩ := P'.exists_isUniformizer
  have hϖ : P'.ord ϖ = 1 := P'.isUniformizer_iff_ord_eq_one.mp hϖu
  have hmul := TauCeti.Place.ord_algebraMap_restrict Fq F' P' ϖ
  rw [Algebra.algebraMap_self, RingHom.id_apply, hϖ] at hmul
  have hdvd : (TauCeti.Place.ramificationIdx F' P' : ℤ) ∣ 1 := ⟨_, hmul⟩
  have hle := Int.le_of_dvd zero_lt_one hdvd
  have hpos := TauCeti.Place.ramificationIdx_pos F' P'
  have he : TauCeti.Place.ramificationIdx F' P' = 1 := by omega
  have hx := TauCeti.Place.ord_algebraMap_restrict Fq F' P' x
  rw [Algebra.algebraMap_self, RingHom.id_apply, he, Nat.cast_one, one_mul] at hx
  exact hx.symm

private noncomputable def placeResidueFieldEquiv (P' : TauCeti.Place k' F') :
    P'.ResidueField ≃+* (placeRestrictEquiv Fq P').ResidueField :=
  IsLocalRing.ResidueField.mapEquiv <|
    valSubringEquiv P'.integers (placeRestrictEquiv Fq P').integers (RingEquiv.refl F') fun x ↦
      (TauCeti.Place.mem_integers_restrict_iff Fq F' P' x).symm

end PlaceRestrictEquiv

private noncomputable def restrictToSubfieldHom (K F L : Type*) [Field K] [Field F] [Field L]
    [Algebra K F] [Algebra K L] [Algebra F L] [IsScalarTower K F L] [Normal K F] :
    (L ≃ₐ[K] L) →* (F ≃ₐ[K] F) :=
  let F_img : IntermediateField K L := (IsScalarTower.toAlgHom K F L).fieldRange
  let eF : F ≃ₐ[K] ↥F_img := AlgEquiv.ofInjectiveField (IsScalarTower.toAlgHom K F L)
  haveI : Normal K ↥F_img := Normal.of_algEquiv eF
  { toFun := fun σ ↦ eF.trans ((AlgEquiv.restrictNormalHom F_img σ).trans eF.symm)
    map_one' := by ext x; simp
    map_mul' := fun σ₁ σ₂ ↦ by ext x; simp [AlgEquiv.trans_apply] }

private theorem algebraMap_restrictToSubfieldHom {K F L : Type*} [Field K] [Field F] [Field L]
    [Algebra K F] [Algebra K L] [Algebra F L] [IsScalarTower K F L] [Normal K F]
    (σ : L ≃ₐ[K] L) (x : F) :
    algebraMap F L (restrictToSubfieldHom K F L σ x) = σ (algebraMap F L x) := by
  let F_img : IntermediateField K L := (IsScalarTower.toAlgHom K F L).fieldRange
  let eF : F ≃ₐ[K] ↥F_img := AlgEquiv.ofInjectiveField (IsScalarTower.toAlgHom K F L)
  have : Normal K ↥F_img := Normal.of_algEquiv eF
  have h1 : eF (restrictToSubfieldHom K F L σ x) = AlgEquiv.restrictNormalHom F_img σ (eF x) :=
    eF.apply_symm_apply _
  exact (congrArg Subtype.val h1).trans (AlgEquiv.restrictNormal_commutes σ F_img (eF x))

private theorem algEquiv_pow_apply {A F : Type*} [CommSemiring A] [Ring F] [Algebra A F]
    (τ : F ≃ₐ[A] F) (n : ℕ) (x : F) : (τ ^ n) x = (τ.toRingEquiv ^ n) x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
      rw [pow_succ', pow_succ', AlgEquiv.mul_apply, ih]
      rfl

private theorem algEquiv_pow_algebraMap_eq {k F : Type*} [Field k] [Field F] [Algebra k F]
    (τ : F ≃+* F) (q : ℕ) (hτ : ∀ c : k, τ (algebraMap k F c) = algebraMap k F (c ^ q))
    (n : ℕ) (c : k) :
    (τ ^ n) (algebraMap k F c) = algebraMap k F (c ^ (q ^ n)) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ']
      change τ ((τ ^ n) (algebraMap k F c)) = _
      rw [ih, hτ, ← pow_mul, ← pow_succ]

private theorem algEquiv_pow_apply_eq {A : Type*} [Ring A] (f : A ≃+* A) (q : ℕ)
    (hf : ∀ x : A, f x = x ^ q) (n : ℕ) (x : A) :
    (f ^ n) x = x ^ (q ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ']
      change f ((f ^ n) x) = _
      rw [ih, hf, ← pow_mul, ← pow_succ]

private noncomputable def frobPlaceEquiv (Fq : Type*) {k' F' : Type*}
    [Field Fq] [Finite Fq] [Field k'] [Field F']
    [Algebra Fq k'] [Algebra k' F']
    [FiniteDimensional Fq k']
    (τ : F' ≃+* F') (hτ : ∀ c : k', τ (algebraMap k' F' c) = algebraMap k' F' (c ^ Nat.card Fq)) :
    TauCeti.Place k' F' ≃ TauCeti.Place k' F' :=
  letI := Fintype.ofFinite Fq
  let τ_k : k' ≃ₐ[Fq] k' := _root_.FiniteField.frobeniusAlgEquivOfAlgebraic Fq k'
  TauCeti.Place.equivOfRingEquiv τ_k.toRingEquiv τ fun c ↦ by
    simpa [τ_k, Nat.card_eq_fintype_card] using hτ c

private theorem frobPlaceEquiv_symm_iterate_ord (Fq : Type*) {k' F' : Type*}
    [Field Fq] [Finite Fq] [Field k'] [Field F']
    [Algebra Fq k'] [Algebra k' F']
    [FiniteDimensional Fq k']
    (τ : F' ≃+* F') (hτ : ∀ c : k', τ (algebraMap k' F' c) = algebraMap k' F' (c ^ Nat.card Fq))
    (P' : TauCeti.Place k' F') (t : ℕ) (x : F') :
    ((frobPlaceEquiv Fq τ hτ).symm^[t] P').ord x = P'.ord ((τ ^ t) x) := by
  induction t generalizing P' with
  | zero => simp
  | succ t ih =>
      rw [Function.iterate_succ_apply, ih, pow_succ']
      change ((frobPlaceEquiv Fq τ hτ).symm P').ord ((τ ^ t) x) = P'.ord (τ ((τ ^ t) x))
      simp [frobPlaceEquiv, TauCeti.Place.ord_def, TauCeti.Place.valuation_equivOfRingEquiv_symm]

private theorem frobPlaceEquiv_symm_iterate_restrict (Fq : Type*) {k' C F' : Type*}
    [Field Fq] [Finite Fq] [Field k'] [Field C] [Field F']
    [Algebra Fq k'] [Algebra Fq C] [Algebra Fq F'] [Algebra k' F'] [Algebra C F']
    [IsScalarTower Fq k' F'] [IsScalarTower Fq C F']
    [FiniteDimensional Fq k'] [Algebra.IsIntegral C F']
    (τ : F' ≃ₐ[C] F')
    (hτ : ∀ c : k', τ (algebraMap k' F' c) = algebraMap k' F' (c ^ Nat.card Fq))
    (P' : TauCeti.Place k' F') (t : ℕ) :
    ((frobPlaceEquiv Fq τ.toRingEquiv hτ).symm^[t] P').restrict Fq C = P'.restrict Fq C := by
  induction t generalizing P' with
  | zero => rfl
  | succ t ih =>
      rw [Function.iterate_succ_apply, ih]
      refine TauCeti.Place.eq_of_integers_le fun z hz ↦ ?_
      rw [TauCeti.Place.mem_integers_restrict_iff, TauCeti.Place.mem_integers_iff] at hz ⊢
      simpa [frobPlaceEquiv, TauCeti.Place.valuation_equivOfRingEquiv_symm] using hz

/-- Relate field degrees, Galois order, and residue cardinalities in the Kummer fibre tower. -/
private theorem kummer_fibre_degree_relations {Fq k' C C' : Type*}
    [Field Fq] [Finite Fq] [Field k'] [Finite k'] [Field C] [Field C']
    [Algebra Fq k'] [Algebra Fq C] [Algebra Fq C'] [Algebra k' C'] [Algebra C C']
    [IsScalarTower Fq k' C'] [IsScalarTower Fq C C'] [IsScalarTower Fq C' C']
    [FiniteDimensional Fq k'] [Algebra.IsIntegral C C']
    (hC : TauCeti.IsFunctionField Fq C) (hexC : IsIntegrallyClosedIn Fq C)
    (hcompC : TauCeti.constantCompositum C k' C' = ⊤)
    (hC' : TauCeti.IsFunctionField k' C')
    (τ_C : C' ≃ₐ[C] C')
    (hτC : ∀ c : k', τ_C (algebraMap k' C' c) = algebraMap k' C' (c ^ Nat.card Fq))
    (P : TauCeti.Place Fq C) (P'₀ : TauCeti.Place k' C') (hP'₀ : P'₀.restrict Fq C = P) :
    Module.finrank C C' = Module.finrank Fq k' ∧
      orderOf τ_C = Module.finrank Fq k' ∧
      (∀ σ : C' ≃ₐ[C] C', σ ∈ Subgroup.zpowers τ_C) ∧
      (∀ Q : TauCeti.Place k' C',
        (placeRestrictEquiv Fq Q).relativeDegree Fq C = Q.relativeDegree Fq C) ∧
      ({Q : TauCeti.Place Fq C' | Q.restrict Fq C = P}).ncard =
        ({Q : TauCeti.Place k' C' | Q.restrict Fq C = P}).ncard ∧
      ({Q : TauCeti.Place k' C' | Q.restrict Fq C = P}).ncard * P'₀.relativeDegree Fq C =
        Module.finrank Fq k' ∧
      ({Q : TauCeti.Place k' C' | Q.restrict Fq C = P}).ncard * P'₀.degree = P.degree ∧
      Nat.card k' = Nat.card Fq ^ Module.finrank Fq k' ∧
      Nat.card P'₀.ResidueField = Nat.card Fq ^ (Module.finrank Fq k' * P'₀.degree) ∧
      Nat.card P.ResidueField = Nat.card Fq ^ P.degree := by
  classical
  have : FiniteDimensional C C' :=
    TauCeti.finiteDimensional_of_constantCompositum_eq_top (k := Fq) hcompC
  have : Algebra.IsSeparable Fq k' := inferInstance
  let := Fintype.ofFinite Fq
  let := Fintype.ofFinite k'
  have : Normal Fq k' :=
    Normal.of_isSplittingField _ (hFEp := _root_.FiniteField.isSplittingField_sub k' Fq)
  have : IsGalois C C' := constExt_isGalois (Fq := Fq) hcompC
  let k₀ := Module.finrank Fq k'
  let q := Nat.card Fq
  let d := P.degree
  have hk₀_finrank : Module.finrank C C' = k₀ := by
    rw [← IntermediateField.finrank_top' (F := C) (E := C'), ← hcompC,
      TauCeti.finrank_constantCompositum_eq_finrank_of_isSeparable C k' C' hexC]
  let τ_k : k' ≃ₐ[Fq] k' := _root_.FiniteField.frobeniusAlgEquivOfAlgebraic Fq k'
  have hτk_apply (c : k') : τ_k c = c ^ q := by
    simp [τ_k, q, Nat.card_eq_fintype_card]
  have hcompat_t (t : ℕ) (c : k') :
      (τ_C ^ t) (algebraMap k' C' c) = algebraMap k' C' ((τ_k ^ t) c) := by
    rw [algEquiv_pow_apply, algEquiv_pow_apply,
      algEquiv_pow_algebraMap_eq τ_C.toRingEquiv q hτC t c,
      algEquiv_pow_apply_eq τ_k.toRingEquiv q hτk_apply t c]
  let R'₀ := placeRestrictEquiv Fq P'₀
  have hR'₀_rest : R'₀.restrict Fq C = P := by
    dsimp [R'₀, placeRestrictEquiv]
    rw [TauCeti.Place.restrict_restrict, hP'₀]
  have hordτ : orderOf τ_C = k₀ := by
    have hcard_gal : Nat.card (C' ≃ₐ[C] C') = k₀ := by
      rw [IsGalois.card_aut_eq_finrank, hk₀_finrank]
    refine dvd_antisymm (hcard_gal ▸ orderOf_dvd_natCard (x := τ_C)) ?_
    change Module.finrank Fq k' ∣ orderOf τ_C
    rw [← _root_.FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic Fq k',
      orderOf_dvd_iff_pow_eq_one]
    ext c
    have h := hcompat_t (orderOf τ_C) c
    rw [pow_orderOf_eq_one, AlgEquiv.one_apply] at h
    exact (algebraMap k' C').injective h.symm
  have hgenτ : ∀ σ : C' ≃ₐ[C] C', σ ∈ Subgroup.zpowers τ_C := by
    have hcard_zpow : Nat.card (Subgroup.zpowers τ_C) = Nat.card (C' ≃ₐ[C] C') := by
      rw [Nat.card_zpowers, hordτ, IsGalois.card_aut_eq_finrank, hk₀_finrank]
    have hcyc : Subgroup.zpowers τ_C = ⊤ := Subgroup.eq_top_of_card_eq _ hcard_zpow
    intro σ
    rw [hcyc]
    exact Subgroup.mem_top σ
  have hR_deg (Q : TauCeti.Place k' C') :
      (placeRestrictEquiv Fq Q).relativeDegree Fq C = Q.relativeDegree Fq C := by
    rw [TauCeti.Place.relativeDegree_def, TauCeti.Place.relativeDegree_def]
    have hequiv (z : C) : z ∈ ((Q.restrict Fq C').restrict Fq C).integers ↔
        z ∈ (Q.restrict Fq C).integers := by
      rw [TauCeti.Place.restrict_restrict]
    let e_int_base :
        ((placeRestrictEquiv Fq Q).restrict Fq C).integers ≃+* (Q.restrict Fq C).integers :=
      valSubringEquiv _ _ (RingEquiv.refl C) hequiv
    refine Algebra.finrank_eq_of_equiv_equiv (IsLocalRing.ResidueField.mapEquiv e_int_base)
      (placeResidueFieldEquiv Fq Q).symm (RingHom.ext fun c ↦ ?_)
    obtain ⟨y, rfl⟩ := IsLocalRing.residue_surjective c
    apply (placeResidueFieldEquiv Fq Q).injective
    simp only [RingHom.coe_comp, Function.comp_apply,
      IsLocalRing.ResidueField.algebraMap_residue,
      IsLocalRing.ResidueField.mapEquiv_apply,
      placeResidueFieldEquiv, valSubringEquiv]
    rfl
  let s := ({Q : TauCeti.Place k' C' | Q.restrict Fq C = P}).ncard
  let f := P'₀.relativeDegree Fq C
  let f' := P'₀.degree
  have hs_eq_R : ({Q : TauCeti.Place Fq C' | Q.restrict Fq C = P}).ncard = s := by
    symm
    have hmap_mem (Q : TauCeti.Place k' C') (hQ : Q.restrict Fq C = P) :
        (placeRestrictEquiv Fq Q).restrict Fq C = P := by
      change (Q.restrict Fq C').restrict Fq C = P
      rwa [TauCeti.Place.restrict_restrict]
    refine Set.ncard_congr (fun Q _ ↦ placeRestrictEquiv Fq Q) hmap_mem
      (fun _ _ _ _ h ↦ (placeRestrictEquiv Fq).injective h) (fun R hR ↦ ?_)
    have hR' : ((placeRestrictEquiv Fq (k' := k')).symm R).restrict Fq C' = R :=
      (placeRestrictEquiv Fq (k' := k')).apply_symm_apply R
    have hR_P : ((placeRestrictEquiv Fq (k' := k')).symm R).restrict Fq C = P := by
      rw [← TauCeti.Place.restrict_restrict (k₁ := Fq) (F₁ := C'), hR', hR]
    exact ⟨(placeRestrictEquiv Fq (k' := k')).symm R, hR_P, hR'⟩
  have hncard := TauCeti.Place.ncard_mul_ramificationIdx_mul_relativeDegree_eq_finrank (k := Fq)
    (F := C) R'₀
  rw [hR'₀_rest, hs_eq_R, hR_deg P'₀] at hncard
  have heR : R'₀.ramificationIdx C = 1 := by
    have h1 :=
      TauCeti.Place.ramificationIdx_eq_one_of_constantCompositum_eq_top (k := Fq) hcompC P'₀
    have h2 : P'₀.ramificationIdx C = P'₀.ramificationIdx C' * R'₀.ramificationIdx C :=
      TauCeti.Place.ramificationIdx_restrict_mul (k₁ := Fq) (F₀ := C) (F₁ := C') P'₀
    rw [h1] at h2
    exact (mul_eq_one.mp h2.symm).2
  rw [heR, one_mul, hk₀_finrank] at hncard
  have hsf : s * f = k₀ := hncard
  have hf_pos : 0 < f :=
    lt_of_lt_of_le Nat.zero_lt_one (TauCeti.Place.one_le_relativeDegree Fq C P'₀)
  have hcard_k' : Nat.card k' = q ^ k₀ := by
    have := Module.card_eq_pow_finrank (K := Fq) (V := k')
    simpa only [Nat.card_eq_fintype_card, q, k₀] using this
  have hcard_R'₀ : Nat.card P'₀.ResidueField = q ^ (k₀ * f') := by
    rw [natCard_residueField hC' P'₀, hcard_k', ← pow_mul]
  have hcard_P : Nat.card P.ResidueField = q ^ d := natCard_residueField hC P
  have hcard_R'₀' : Nat.card P'₀.ResidueField = q ^ (d * f) := by
    have : Finite (P'₀.restrict Fq C).ResidueField :=
      finite_residueField hC (P'₀.restrict Fq C)
    have : Finite P'₀.ResidueField := finite_residueField hC' P'₀
    let := Fintype.ofFinite (P'₀.restrict Fq C).ResidueField
    let := Fintype.ofFinite P'₀.ResidueField
    have h1 :=
      Module.card_eq_pow_finrank (K := (P'₀.restrict Fq C).ResidueField) (V := P'₀.ResidueField)
    simp only [← Nat.card_eq_fintype_card] at h1
    rw [← TauCeti.Place.relativeDegree_def Fq C P'₀, hP'₀] at h1
    change Nat.card P'₀.ResidueField = Nat.card P.ResidueField ^ f at h1
    rw [h1, hcard_P, ← pow_mul]
  have hq_gt_one : 1 < q := by
    simpa [q, Nat.card_eq_fintype_card] using Fintype.one_lt_card (α := Fq)
  have hkf' : k₀ * f' = d * f :=
    Nat.pow_right_injective (Nat.succ_le_of_lt hq_gt_one) (hcard_R'₀.symm.trans hcard_R'₀')
  have hsf' : s * f' = d :=
    mul_right_cancel₀ hf_pos.ne' (by rw [mul_right_comm, hsf, hkf'])
  exact ⟨hk₀_finrank, hordτ, hgenτ, hR_deg, hs_eq_R,
    hsf, hsf', hcard_k', hcard_R'₀, hcard_P⟩

/-- Compute the decomposition stabilizer of `R'₀` and the fibre Frobenius bijection. -/
private theorem kummer_fibre_stabilizer_and_equiv {Fq k' C C' : Type*}
    [Field Fq] [Finite Fq] [Field k'] [Finite k'] [Field C] [Field C']
    [Algebra Fq k'] [Algebra Fq C] [Algebra Fq C'] [Algebra k' C'] [Algebra C C']
    [IsScalarTower Fq k' C'] [IsScalarTower Fq C C'] [IsScalarTower Fq C' C']
    [FiniteDimensional Fq k'] [Algebra.IsIntegral C C']
    (hcompC : TauCeti.constantCompositum C k' C' = ⊤)
    (τ_C : C' ≃ₐ[C] C')
    (hτC : ∀ c : k', τ_C (algebraMap k' C' c) = algebraMap k' C' (c ^ Nat.card Fq))
    (P : TauCeti.Place Fq C) (P'₀ : TauCeti.Place k' C') (hP'₀ : P'₀.restrict Fq C = P)
    [Fintype {P' : TauCeti.Place k' C' // P'.restrict Fq C = P}]
    (s : ℕ) (hs_eq : ({Q : TauCeti.Place k' C' | Q.restrict Fq C = P}).ncard = s)
    (hk₀_finrank : Module.finrank C C' = Module.finrank Fq k')
    (hordτ : orderOf τ_C = Module.finrank Fq k')
    (hgenτ : ∀ σ : C' ≃ₐ[C] C', σ ∈ Subgroup.zpowers τ_C)
    (hs_eq_R : ({Q : TauCeti.Place Fq C' | Q.restrict Fq C = P}).ncard = s)
    (hsf : s * P'₀.relativeDegree Fq C = Module.finrank Fq k') :
    τ_C ^ s ∈ MulAction.stabilizer (C' ≃ₐ[C] C') (placeRestrictEquiv Fq P'₀) ∧
      Function.Bijective
        (fun i : Fin s ↦
          (⟨(frobPlaceEquiv Fq τ_C.toRingEquiv hτC).symm^[i.1] P'₀,
            (frobPlaceEquiv_symm_iterate_restrict Fq τ_C hτC P'₀ i.1).trans hP'₀⟩ :
            {P' : TauCeti.Place k' C' // P'.restrict Fq C = P})) := by
  classical
  have : FiniteDimensional C C' :=
    TauCeti.finiteDimensional_of_constantCompositum_eq_top (k := Fq) hcompC
  have : Algebra.IsSeparable Fq k' := inferInstance
  let := Fintype.ofFinite Fq
  let := Fintype.ofFinite k'
  have : Normal Fq k' :=
    Normal.of_isSplittingField _ (hFEp := _root_.FiniteField.isSplittingField_sub k' Fq)
  have : IsGalois C C' := constExt_isGalois (Fq := Fq) hcompC
  let k₀ := Module.finrank Fq k'
  let f := P'₀.relativeDegree Fq C
  have hk₀_pos : 0 < k₀ := Module.finrank_pos
  have hf_pos : 0 < f :=
    lt_of_lt_of_le Nat.zero_lt_one (TauCeti.Place.one_le_relativeDegree Fq C P'₀)
  have hs_pos : 0 < s := by nlinarith
  let τ_C_place := frobPlaceEquiv Fq τ_C.toRingEquiv hτC
  have hrestrict_pow (t : ℕ) : (τ_C_place.symm^[t] P'₀).restrict Fq C = P :=
    (frobPlaceEquiv_symm_iterate_restrict Fq τ_C hτC P'₀ t).trans hP'₀
  let R'₀ := placeRestrictEquiv Fq P'₀
  have hR'₀_rest : R'₀.restrict Fq C = P := by
    dsimp [R'₀, placeRestrictEquiv]
    rw [TauCeti.Place.restrict_restrict, hP'₀]
  have hsmul_place (Q : TauCeti.Place k' C') :
      placeRestrictEquiv Fq (τ_C_place.symm Q) = τ_C⁻¹ • placeRestrictEquiv Fq Q := by
    refine TauCeti.Place.eq_of_integers_le fun z hz ↦ ?_
    rw [TauCeti.Place.mem_integers_smul_iff]
    change τ_C z ∈ (Q.restrict Fq C').integers
    rw [TauCeti.Place.mem_integers_restrict_iff, Algebra.algebraMap_self, RingHom.id_apply,
      Q.mem_integers_iff]
    change z ∈ ((τ_C_place.symm Q).restrict Fq C').integers at hz
    rw [TauCeti.Place.mem_integers_restrict_iff, Algebra.algebraMap_self, RingHom.id_apply,
      TauCeti.Place.mem_integers_iff] at hz
    simpa [τ_C_place, frobPlaceEquiv, TauCeti.Place.valuation_equivOfRingEquiv_symm] using hz
  let H := MulAction.stabilizer (C' ≃ₐ[C] C') R'₀
  have hstab_card : Nat.card H = f := by
    have hmul_card :
        Nat.card (MulAction.orbit (C' ≃ₐ[C] C') R'₀) * Nat.card H =
          Nat.card (C' ≃ₐ[C] C') := by
      rw [← Nat.card_prod, Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup _ R'₀)]
    rw [← TauCeti.Place.setOf_restrict_eq_eq_orbit (k := Fq) (F := C) R'₀, hR'₀_rest,
      Nat.card_coe_set_eq, hs_eq_R, IsGalois.card_aut_eq_finrank, hk₀_finrank] at hmul_card
    exact mul_left_cancel₀ hs_pos.ne' (by rwa [← hsf] at hmul_card)
  have hordτs : orderOf (τ_C ^ s) = f := by
    rw [orderOf_pow, hordτ, Nat.gcd_eq_right ⟨f, hsf.symm⟩]
    exact Nat.div_eq_of_eq_mul_left hs_pos (hsf.symm.trans (mul_comm s f))
  have hH_pow_f : ∀ g ∈ H, g ^ f = 1 := fun g hg ↦ by
    let := Fintype.ofFinite H
    have hgH : (⟨g, hg⟩ : H) ^ Nat.card H = 1 := by
      rw [Nat.card_eq_fintype_card]
      exact pow_card_eq_one
    rw [← hstab_card]
    exact congrArg Subtype.val hgH
  have hH_le : H ≤ Subgroup.zpowers (τ_C ^ s) := fun g hg ↦ by
    have hg_ord := hH_pow_f g hg
    obtain ⟨t, ht⟩ := (isOfFinOrder_of_finite τ_C).mem_powers_iff_mem_zpowers.mpr (hgenτ g)
    rw [← ht, ← pow_mul] at hg_ord
    have hdvd_k₀ : k₀ ∣ t * f := by
      dsimp only [k₀]
      rw [← hordτ]
      exact orderOf_dvd_of_pow_eq_one hg_ord
    have hdvd_sf : s * f ∣ t * f := by
      dsimp only [f]
      rw [hsf]
      exact hdvd_k₀
    obtain ⟨u, rfl⟩ := (Nat.mul_dvd_mul_iff_right hf_pos).mp hdvd_sf
    rw [← ht]
    dsimp only
    rw [pow_mul]
    exact Subgroup.mem_zpowers_iff.mpr ⟨(u : ℤ), by simp⟩
  have hH_card_ge : Nat.card (Subgroup.zpowers (τ_C ^ s)) ≤ Nat.card H := by
    rw [Nat.card_zpowers, hordτs, hstab_card]
  have hτs_stab : τ_C ^ s ∈ H :=
    (Subgroup.eq_of_le_of_card_ge hH_le hH_card_ge) ▸ Subgroup.mem_zpowers (τ_C ^ s)
  have hpow_smul (t : ℕ) :
      placeRestrictEquiv Fq (τ_C_place.symm^[t] P'₀) = (τ_C ^ t)⁻¹ • R'₀ := by
    induction t with
    | zero => simp [R'₀]
    | succ k ih =>
        rw [Function.iterate_succ_apply', hsmul_place, ih,
          ← mul_smul, ← mul_inv_rev, ← pow_succ]
  let g : Fin s → {P' : TauCeti.Place k' C' // P'.restrict Fq C = P} :=
    fun i ↦ ⟨τ_C_place.symm^[i.1] P'₀, hrestrict_pow i.1⟩
  have hg_inj : Function.Injective g := by
    intro i j hij
    wlog hle : i.1 ≤ j.1 generalizing i j
    · exact (this hij.symm (le_of_not_ge hle)).symm
    have h1 : (τ_C ^ i.1)⁻¹ • R'₀ = (τ_C ^ j.1)⁻¹ • R'₀ := by
      have := congrArg (fun x ↦ placeRestrictEquiv Fq x.1) hij
      simpa [g, hpow_smul] using this
    have hdiff : τ_C ^ (j.1 - i.1) ∈ H := by
      change (τ_C ^ (j.1 - i.1)) • R'₀ = R'₀
      have hj : j.1 = (j.1 - i.1) + i.1 := (Nat.sub_add_cancel hle).symm
      rw [hj, pow_add, mul_inv_rev, mul_smul] at h1
      have h2 := congrArg (fun R ↦ (τ_C ^ i.1) • R) h1
      rw [smul_inv_smul, smul_inv_smul] at h2
      have h3 := congrArg (fun R ↦ (τ_C ^ (j.1 - i.1)) • R) h2
      rwa [smul_inv_smul] at h3
    have hpow_f : (τ_C ^ (j.1 - i.1)) ^ f = 1 := hH_pow_f _ hdiff
    rw [← pow_mul] at hpow_f
    have hdvd_s : s ∣ j.1 - i.1 := (Nat.mul_dvd_mul_iff_right hf_pos).mp
      (hsf ▸ hordτ ▸ orderOf_dvd_of_pow_eq_one hpow_f)
    have hji_lt : j.1 - i.1 < s := by omega
    have hji_zero : j.1 - i.1 = 0 := Nat.eq_zero_of_dvd_of_lt hdvd_s hji_lt
    exact Fin.ext (by omega)
  have hcard_fibre :
      Fintype.card {P' : TauCeti.Place k' C' // P'.restrict Fq C = P} = s := by
    rw [← Nat.card_eq_fintype_card]
    change Nat.card ({P' : TauCeti.Place k' C' | P'.restrict Fq C = P} : Set _) = s
    rw [Nat.card_coe_set_eq, hs_eq]
  have hg_bij : Function.Bijective g :=
    (Fintype.bijective_iff_injective_and_card g).mpr ⟨hg_inj, by simp [hcard_fibre]⟩
  exact ⟨hτs_stab, hg_bij⟩

/-- Express the residue action of `τ_C ^ s` as a Frobenius power and find coprime `b`. -/
private theorem kummer_fibre_residue_frob_pow {Fq k' C C' : Type*}
    [Field Fq] [Finite Fq] [Field k'] [Finite k'] [Field C] [Field C']
    [Algebra Fq k'] [Algebra Fq C] [Algebra Fq C'] [Algebra k' C'] [Algebra C C']
    [IsScalarTower Fq k' C'] [IsScalarTower Fq C C'] [IsScalarTower Fq C' C']
    [FiniteDimensional Fq k'] [Algebra.IsIntegral C C']
    (hC : TauCeti.IsFunctionField Fq C)
    (hcompC : TauCeti.constantCompositum C k' C' = ⊤)
    (hC' : TauCeti.IsFunctionField k' C')
    (τ_C : C' ≃ₐ[C] C')
    (hτC : ∀ c : k', τ_C (algebraMap k' C' c) = algebraMap k' C' (c ^ Nat.card Fq))
    (P : TauCeti.Place Fq C) (P'₀ : TauCeti.Place k' C') (hP'₀ : P'₀.restrict Fq C = P)
    (s : ℕ)
    (hR_deg : (placeRestrictEquiv Fq P'₀).relativeDegree Fq C = P'₀.relativeDegree Fq C)
    (hsf : s * P'₀.relativeDegree Fq C = Module.finrank Fq k')
    (hsf' : s * P'₀.degree = P.degree)
    (hcard_P : Nat.card P.ResidueField = Nat.card Fq ^ P.degree)
    (hτs_stab :
      τ_C ^ s ∈ MulAction.stabilizer (C' ≃ₐ[C] C') (placeRestrictEquiv Fq P'₀)) :
    ∃ a b : ℕ,
      1 ≤ a ∧
      P.degree * a = s + Module.finrank Fq k' * b ∧
      Nat.Coprime b P'₀.degree ∧
      ∀ (j : ℕ) (z : P'₀.integers) (hz : ((τ_C ^ s) ^ j) z.1 ∈ P'₀.integers),
        IsLocalRing.residue P'₀.integers ⟨((τ_C ^ s) ^ j) z.1, hz⟩ =
          (IsLocalRing.residue P'₀.integers z) ^ (Nat.card Fq ^ (P.degree * a * j)) := by
  classical
  have : FiniteDimensional C C' :=
    TauCeti.finiteDimensional_of_constantCompositum_eq_top (k := Fq) hcompC
  have : Algebra.IsSeparable Fq k' := inferInstance
  let := Fintype.ofFinite Fq
  let := Fintype.ofFinite k'
  have : Normal Fq k' :=
    Normal.of_isSplittingField _ (hFEp := _root_.FiniteField.isSplittingField_sub k' Fq)
  let k₀ := Module.finrank Fq k'
  let q := Nat.card Fq
  let d := P.degree
  let f := P'₀.relativeDegree Fq C
  let f' := P'₀.degree
  have hk₀_pos : 0 < k₀ := Module.finrank_pos
  have hf_pos : 0 < f :=
    lt_of_lt_of_le Nat.zero_lt_one (TauCeti.Place.one_le_relativeDegree Fq C P'₀)
  have hs_pos : 0 < s := by nlinarith
  let τ_k : k' ≃ₐ[Fq] k' := _root_.FiniteField.frobeniusAlgEquivOfAlgebraic Fq k'
  have hτk_apply (c : k') : τ_k c = c ^ q := by
    simp [τ_k, q, Nat.card_eq_fintype_card]
  have hcompat_s (c : k') :
      (τ_C ^ s) (algebraMap k' C' c) = algebraMap k' C' ((τ_k ^ s) c) := by
    rw [algEquiv_pow_apply, algEquiv_pow_apply,
      algEquiv_pow_algebraMap_eq τ_C.toRingEquiv q hτC s c,
      algEquiv_pow_apply_eq τ_k.toRingEquiv q hτk_apply s c]
  let R'₀ := placeRestrictEquiv Fq P'₀
  have hR'₀_rest : R'₀.restrict Fq C = P := by
    dsimp [R'₀, placeRestrictEquiv]
    rw [TauCeti.Place.restrict_restrict, hP'₀]
  have hσ_s_mem : τ_C ^ s ∈ R'₀.integers.decompositionSubgroup C :=
    (TauCeti.Place.stabilizer_eq_decompositionSubgroup (F := C) (P := R'₀)).symm ▸ hτs_stab
  have : Finite P.ResidueField := finite_residueField hC P
  have : Finite P'₀.ResidueField := finite_residueField hC' P'₀
  have : Finite R'₀.ResidueField :=
    Finite.of_equiv P'₀.ResidueField (placeResidueFieldEquiv Fq P'₀).toEquiv
  have : Finite (R'₀.restrict Fq C).ResidueField :=
    finite_residueField hC (R'₀.restrict Fq C)
  let := Fintype.ofFinite (R'₀.restrict Fq C).ResidueField
  let := Fintype.ofFinite R'₀.ResidueField
  let σ_res := residueAut C R'₀ ⟨τ_C ^ s, hσ_s_mem⟩
  obtain ⟨a₀, ha₀⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow
    (R'₀.restrict Fq C).ResidueField R'₀.ResidueField).2 σ_res
  let a : ℕ := if a₀.1 = 0 then f else a₀.1
  have ha_pos : 1 ≤ a := by
    by_cases h0 : a₀.1 = 0
    · simp [a, h0]
      exact hf_pos
    · simp [a, h0]
      exact Nat.pos_of_ne_zero h0
  have hσ_res_pow : σ_res = (FiniteField.frobeniusAlgEquivOfAlgebraic
      (R'₀.restrict Fq C).ResidueField R'₀.ResidueField) ^ a := by
    by_cases h0 : a₀.1 = 0
    · have hf_eq : Module.finrank (R'₀.restrict Fq C).ResidueField R'₀.ResidueField = f := by
        rw [← TauCeti.Place.relativeDegree_def Fq C R'₀, hR_deg]
      simp only [a, h0, ↓reduceIte, ← hf_eq,
        ← FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic, pow_orderOf_eq_one]
      simpa [h0] using ha₀.symm
    · simpa [a, h0] using ha₀.symm
  have hmem_s {z : C'} (hz : z ∈ P'₀.integers) : (τ_C ^ s) z ∈ P'₀.integers :=
    (TauCeti.Place.mem_integers_restrict_iff Fq C' P'₀ ((τ_C ^ s) z)).mp <|
      (TauCeti.Place.mem_integers_decompositionSubgroup_apply C R'₀ ⟨τ_C ^ s, hσ_s_mem⟩).mpr
        ((TauCeti.Place.mem_integers_restrict_iff Fq C' P'₀ z).mpr hz)
  have hσs_residue (z : P'₀.integers) :
      IsLocalRing.residue P'₀.integers ⟨(τ_C ^ s) z.1, hmem_s z.2⟩ =
        (IsLocalRing.residue P'₀.integers z) ^ (q ^ (d * a)) := by
    apply (placeResidueFieldEquiv Fq P'₀).injective
    have hzR : z.1 ∈ R'₀.integers :=
      (TauCeti.Place.mem_integers_restrict_iff Fq C' P'₀ z.1).mpr z.2
    have hLHS : placeResidueFieldEquiv Fq P'₀
          (IsLocalRing.residue P'₀.integers ⟨(τ_C ^ s) z.1, hmem_s z.2⟩) =
        residueAut C R'₀ ⟨τ_C ^ s, hσ_s_mem⟩
          (IsLocalRing.residue R'₀.integers ⟨z.1, hzR⟩) := by
      rw [residueAut_residue]
      simp only [placeResidueFieldEquiv, valSubringEquiv, IsLocalRing.ResidueField.mapEquiv_apply,
        IsLocalRing.ResidueField.map_residue]
      exact congrArg (IsLocalRing.residue R'₀.integers) (Subtype.ext rfl)
    rw [hLHS, map_pow]
    change σ_res (IsLocalRing.residue R'₀.integers ⟨z.1, hzR⟩) = _
    rw [hσ_res_pow, algEquiv_pow_apply,
      algEquiv_pow_apply_eq _ (Nat.card (R'₀.restrict Fq C).ResidueField)
        (fun r ↦ by simp [Nat.card_eq_fintype_card]) a,
      hR'₀_rest, hcard_P, ← pow_mul]
    rfl
  have hτk_pow_eq : τ_k ^ s = τ_k ^ (d * a) := by
    ext c
    have hc_int := P'₀.algebraMap_mem_integers c
    have hres := hσs_residue ⟨algebraMap k' C' c, hc_int⟩
    have hL :
        IsLocalRing.residue P'₀.integers ⟨(τ_C ^ s) (algebraMap k' C' c), hmem_s hc_int⟩ =
          algebraMap k' P'₀.ResidueField ((τ_k ^ s) c) := by
      rw [TauCeti.Place.algebraMap_residueField (R := k') P'₀]
      exact congrArg (IsLocalRing.residue P'₀.integers) (Subtype.ext (hcompat_s c))
    have hR :
        (IsLocalRing.residue P'₀.integers ⟨algebraMap k' C' c, hc_int⟩) ^ (q ^ (d * a)) =
          algebraMap k' P'₀.ResidueField ((τ_k ^ (d * a)) c) := by
      rw [algEquiv_pow_apply, algEquiv_pow_apply_eq τ_k.toRingEquiv q hτk_apply (d * a),
        map_pow, TauCeti.Place.algebraMap_residueField (R := k') P'₀]
      rfl
    rw [hL, hR] at hres
    exact (algebraMap k' P'₀.ResidueField).injective hres
  have hf'_pos : 0 < f' := P'₀.one_le_degree_of_isFunctionField hC'
  have hs_le_d : s ≤ d := by
    dsimp only [d]
    rw [← hsf']
    exact Nat.le_mul_of_pos_right s hf'_pos
  have hs_le_da : s ≤ d * a := le_trans hs_le_d (Nat.le_mul_of_pos_right d ha_pos)
  have hk₀_dvd : k₀ ∣ d * a - s := by
    change Module.finrank Fq k' ∣ d * a - s
    rw [← _root_.FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic Fq k',
      orderOf_dvd_iff_pow_eq_one]
    have hadd : s + (d * a - s) = d * a := Nat.add_sub_cancel' hs_le_da
    rw [← hadd, pow_add] at hτk_pow_eq
    have hmul : τ_k ^ s * τ_k ^ (d * a - s) = τ_k ^ s * 1 := by
      rw [← hτk_pow_eq, mul_one]
    exact mul_left_cancel hmul
  obtain ⟨b, hb_eq⟩ := hk₀_dvd
  have hb_add : k₀ * b + s = d * a := by
    rw [← hb_eq, Nat.sub_add_cancel hs_le_da]
  have hmul_eq : s * (f * b + 1) = s * (f' * a) := by
    calc s * (f * b + 1) = s * f * b + s := by ring
      _ = k₀ * b + s := by rw [hsf]
      _ = d * a := hb_add
      _ = (s * f') * a := by rw [hsf']
      _ = s * (f' * a) := by ring
  have h3 : f * b + 1 = f' * a := mul_left_cancel₀ hs_pos.ne' hmul_eq
  have hdvd_one : Nat.gcd b f' ∣ 1 := by
    have hg1 : Nat.gcd b f' ∣ f * b := dvd_mul_of_dvd_right (Nat.gcd_dvd_left b f') f
    have hg2 : Nat.gcd b f' ∣ f' * a := dvd_mul_of_dvd_left (Nat.gcd_dvd_right b f') a
    exact (Nat.dvd_add_right hg1).mp (h3 ▸ hg2)
  have hcop_bf' : Nat.Coprime b f' := Nat.coprime_iff_gcd_eq_one.mpr (Nat.dvd_one.mp hdvd_one)
  have hres_s_mul (j : ℕ) (z : P'₀.integers) (hz : ((τ_C ^ s) ^ j) z.1 ∈ P'₀.integers) :
      IsLocalRing.residue P'₀.integers ⟨((τ_C ^ s) ^ j) z.1, hz⟩ =
        (IsLocalRing.residue P'₀.integers z) ^ (q ^ (d * a * j)) := by
    have hpow (n : ℕ) : ((τ_C ^ s) ^ n) z.1 ∈ P'₀.integers := by
      induction n with
      | zero => simp [z.2]
      | succ m ihm =>
          rw [pow_succ', AlgEquiv.mul_apply]
          exact hmem_s ihm
    induction j with
    | zero => simp
    | succ k ih =>
        have hstep := hσs_residue ⟨((τ_C ^ s) ^ k) z.1, hpow k⟩
        have hval_eq : ((τ_C ^ s) ^ (k + 1)) z.1 = (τ_C ^ s) (((τ_C ^ s) ^ k) z.1) := by
          rw [pow_succ', AlgEquiv.mul_apply]
        have hval : (⟨((τ_C ^ s) ^ (k + 1)) z.1, hz⟩ : P'₀.integers) =
            ⟨(τ_C ^ s) ((⟨((τ_C ^ s) ^ k) z.1, hpow k⟩ : P'₀.integers) : C'),
              hmem_s (hpow k)⟩ := Subtype.ext hval_eq
        have hih : IsLocalRing.residue P'₀.integers ⟨((τ_C ^ s) ^ k) z.1, hpow k⟩ =
            (IsLocalRing.residue P'₀.integers z) ^ (q ^ (d * a * k)) := ih (hpow k)
        rw [hval, hstep, hih, ← pow_mul, ← pow_add, mul_add, mul_one]
  exact ⟨a, b, ha_pos, hb_add.symm.trans (add_comm _ _), hcop_bf', hres_s_mul⟩

/-- Telescope one Frobenius orbit chunk of `f'` residue factors into `normResidueOrOne`. -/
private theorem kummer_fibre_orbit_chunk {Fq k' C C' : Type*}
    [Field Fq] [Finite Fq] [Field k'] [Finite k'] [Field C] [Field C']
    [Algebra Fq k'] [Algebra Fq C] [Algebra k' C'] [Algebra C C']
    [FiniteDimensional Fq k']
    (hC' : TauCeti.IsFunctionField k' C')
    (τ_C : C' ≃ₐ[C] C')
    (hτC : ∀ c : k', τ_C (algebraMap k' C' c) = algebraMap k' C' (c ^ Nat.card Fq))
    (P : TauCeti.Place Fq C) (P'₀ : TauCeti.Place k' C') (x : C'ˣ)
    (s a b : ℕ)
    (hd_pos : 0 < P.degree)
    (hsf' : s * P'₀.degree = P.degree)
    (hba_eq : P.degree * a = s + Module.finrank Fq k' * b)
    (hcop_bf' : Nat.Coprime b P'₀.degree)
    (hcard_k' : Nat.card k' = Nat.card Fq ^ Module.finrank Fq k')
    (hcard_R'₀ :
      Nat.card P'₀.ResidueField = Nat.card Fq ^ (Module.finrank Fq k' * P'₀.degree))
    (hres_s_mul : ∀ (j : ℕ) (z : P'₀.integers) (hz : ((τ_C ^ s) ^ j) z.1 ∈ P'₀.integers),
      IsLocalRing.residue P'₀.integers ⟨((τ_C ^ s) ^ j) z.1, hz⟩ =
        (IsLocalRing.residue P'₀.integers z) ^ (Nat.card Fq ^ (P.degree * a * j)))
    (hτ_ord : ∀ t : ℕ, P'₀.ord ((τ_C ^ t) (x : C')) = 0)
    (i : Fin s) :
    (∏ j : Fin P'₀.degree,
      (residueUnit P'₀ (Units.map (τ_C ^ (i.1 + s * j.1)).toRingHom.toMonoidHom x)
        (hτ_ord (i.1 + s * j.1)) : P'₀.ResidueField) ^
        (Nat.card Fq ^ (P.degree - 1 - (i.1 + s * j.1)))) =
      algebraMap k' P'₀.ResidueField
        ((normResidueOrOne ((frobPlaceEquiv Fq τ_C.toRingEquiv hτC).symm^[i.1] P'₀)
          x : k'ˣ) : k') ^ (Nat.card Fq ^ (P.degree - 1)) := by
  classical
  have : Algebra.IsSeparable Fq k' := inferInstance
  have : Finite P'₀.ResidueField := finite_residueField hC' P'₀
  let := Fintype.ofFinite Fq
  let := Fintype.ofFinite k'
  let k₀ := Module.finrank Fq k'
  let q := Nat.card Fq
  let d := P.degree
  let f' := P'₀.degree
  have hf'_pos : 0 < f' := P'₀.one_le_degree_of_isFunctionField hC'
  have hs_le_da : s ≤ d * a := by
    dsimp only [d]
    rw [hba_eq]
    exact Nat.le_add_right s _
  let τ_k : k' ≃ₐ[Fq] k' := _root_.FiniteField.frobeniusAlgEquivOfAlgebraic Fq k'
  have hτk_apply (c : k') : τ_k c = c ^ q := by
    simp [τ_k, q, Nat.card_eq_fintype_card]
  have hcompat_t (t : ℕ) (c : k') :
      (τ_C ^ t) (algebraMap k' C' c) = algebraMap k' C' ((τ_k ^ t) c) := by
    rw [algEquiv_pow_apply, algEquiv_pow_apply,
      algEquiv_pow_algebraMap_eq τ_C.toRingEquiv q hτC t c,
      algEquiv_pow_apply_eq τ_k.toRingEquiv q hτk_apply t c]
  let τ_C_place := frobPlaceEquiv Fq τ_C.toRingEquiv hτC
  have hpow_place (t : ℕ) :
      τ_C_place.symm^[t] P'₀ =
        (TauCeti.Place.equivOfRingEquiv (τ_k ^ t).toRingEquiv (τ_C ^ t).toRingEquiv
          (hcompat_t t)).symm P'₀ := by
    induction t with
    | zero =>
        ext z
        simp [TauCeti.Place.valuation_equivOfRingEquiv_symm]
    | succ t ih =>
        refine TauCeti.Place.ext (Valuation.ext fun z ↦ ?_)
        rw [Function.iterate_succ_apply', ih]
        simp only [τ_C_place, frobPlaceEquiv, TauCeti.Place.valuation_equivOfRingEquiv_symm]
        change P'₀.valuation ((τ_C ^ t) (τ_C z)) = P'₀.valuation ((τ_C ^ (t + 1)) z)
        rw [← AlgEquiv.mul_apply, ← pow_succ]
  let yi : P'₀.ResidueField :=
    (residueUnit P'₀ (Units.map (τ_C ^ i.1).toRingHom.toMonoidHom x)
      (hτ_ord i.1) : P'₀.ResidueField)
  have hj_term (j : Fin f') :
      (residueUnit P'₀ (Units.map (τ_C ^ (i.1 + s * j.1)).toRingHom.toMonoidHom x)
        (hτ_ord (i.1 + s * j.1)) : P'₀.ResidueField) = yi ^ (q ^ (d * a * j.1)) := by
    have hz_i : (τ_C ^ i.1) (x : C') ∈ P'₀.integers :=
      P'₀.mem_integers_iff_ord_nonneg.mpr (hτ_ord i.1).ge
    have hco :
        (((τ_C ^ s) ^ j.1) ((τ_C ^ i.1) (x : C'))) = (τ_C ^ (i.1 + s * j.1)) (x : C') := by
      rw [← pow_mul, add_comm, pow_add, AlgEquiv.mul_apply]
    have hz_j : ((τ_C ^ s) ^ j.1) ((τ_C ^ i.1) (x : C')) ∈ P'₀.integers := by
      rw [hco]
      exact P'₀.mem_integers_iff_ord_nonneg.mpr (hτ_ord (i.1 + s * j.1)).ge
    have hLHS :
        (residueUnit P'₀ (Units.map (τ_C ^ (i.1 + s * j.1)).toRingHom.toMonoidHom x)
          (hτ_ord (i.1 + s * j.1)) : P'₀.ResidueField) =
        IsLocalRing.residue P'₀.integers
          ⟨(τ_C ^ (i.1 + s * j.1)) (x : C'),
            P'₀.mem_integers_iff_ord_nonneg.mpr (hτ_ord (i.1 + s * j.1)).ge⟩ :=
      coe_residueUnit _ _ _
    have hyi : yi = IsLocalRing.residue P'₀.integers ⟨(τ_C ^ i.1) (x : C'), hz_i⟩ :=
      coe_residueUnit _ _ _
    rw [hLHS, hyi]
    exact Eq.trans (congrArg (IsLocalRing.residue P'₀.integers) (Subtype.ext hco.symm))
      (hres_s_mul j.1 ⟨(τ_C ^ i.1) (x : C'), hz_i⟩ hz_j)
  have hcard_R_q (y : P'₀.ResidueField) : y ^ (q ^ (k₀ * f')) = y := by
    let := Fintype.ofFinite P'₀.ResidueField
    rw [← hcard_R'₀, Nat.card_eq_fintype_card]
    exact _root_.FiniteField.pow_card y
  have hpow_mod (y : P'₀.ResidueField) (M : ℕ) :
      y ^ (q ^ (k₀ * M)) = y ^ (q ^ (k₀ * (M % f'))) := by
    have hstep (n : ℕ) : y ^ (q ^ (k₀ * (f' * n + M % f'))) = y ^ (q ^ (k₀ * (M % f'))) := by
      induction n with
      | zero => simp
      | succ m ih => rw [Nat.mul_succ, add_right_comm, mul_add, pow_add, pow_mul, hcard_R_q, ih]
    conv_lhs => rw [← Nat.div_add_mod M f']
    exact hstep (M / f')
  have hexp_term (j : Fin f') :
      (yi ^ (q ^ (d * a * j.1))) ^ (q ^ (d - 1 - (i.1 + s * j.1))) =
        (yi ^ (q ^ (k₀ * ((b * j.1) % f')))) ^ (q ^ (d - 1 - i.1)) := by
    rw [← pow_mul, ← pow_add, ← pow_mul, ← pow_add]
    have hid_lt : i.1 + s * j.1 < d := by
      calc i.1 + s * j.1 < s + s * j.1 := Nat.add_lt_add_right i.isLt _
        _ = s * (j.1 + 1) := by ring
        _ ≤ s * f' := Nat.mul_le_mul_left s j.isLt
        _ = d := hsf'
    have hid1 : i.1 + s * j.1 ≤ d - 1 := Nat.le_pred_of_lt hid_lt
    have hid2 : i.1 ≤ d - 1 := le_trans (Nat.le_add_right _ _) hid1
    have hid_eq : d * a * j.1 + (d - 1 - (i.1 + s * j.1)) = k₀ * (b * j.1) + (d - 1 - i.1) := by
      have hdaZ : (d : ℤ) * a = s + k₀ * b := by exact_mod_cast hba_eq
      zify [hid1, hid2, hs_le_da]
      rw [hdaZ]
      ring
    rw [hid_eq, pow_add, pow_mul, hpow_mod yi (b * j.1), ← pow_mul, ← pow_add]
  have hprod_j :
      (∏ j : Fin f',
        (residueUnit P'₀ (Units.map (τ_C ^ (i.1 + s * j.1)).toRingHom.toMonoidHom x)
          (hτ_ord (i.1 + s * j.1)) : P'₀.ResidueField) ^ (q ^ (d - 1 - (i.1 + s * j.1)))) =
      ∏ j : Fin f', (yi ^ (q ^ (k₀ * ((b * j.1) % f')))) ^ (q ^ (d - 1 - i.1)) :=
    Finset.prod_congr rfl fun j _ ↦ by rw [hj_term j, hexp_term j]
  rw [hprod_j, Finset.prod_pow]
  let gf' : Fin f' → Fin f' := fun j ↦ ⟨(b * j.1) % f', Nat.mod_lt _ hf'_pos⟩
  have hgf'_inj : Function.Injective gf' := fun j₁ j₂ hij ↦ by
    wlog hle : j₁.1 ≤ j₂.1 generalizing j₁ j₂
    · exact (this j₂ j₁ hij.symm (le_of_not_ge hle)).symm
    have hdvd : f' ∣ b * (j₂.1 - j₁.1) := by
      have hsub :
          (b * j₂.1 : ℤ) - (b * j₁.1 : ℤ) = ((b * (j₂.1 - j₁.1) : ℕ) : ℤ) := by
        zify [hle]
        ring
      have hmod : ((b : ℤ) * j₂.1) % f' = ((b : ℤ) * j₁.1) % f' := by
        exact_mod_cast (congrArg Fin.val hij).symm
      have hdvdZ : (f' : ℤ) ∣ (b * j₂.1 : ℤ) - (b * j₁.1 : ℤ) :=
        Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod, hmod, sub_self, Int.zero_emod])
      exact Int.natCast_dvd_natCast.mp (hsub ▸ hdvdZ)
    have hj_lt : j₂.1 - j₁.1 < f' := by omega
    have hj_zero : j₂.1 - j₁.1 = 0 :=
      Nat.eq_zero_of_dvd_of_lt (hcop_bf'.symm.dvd_of_dvd_mul_left hdvd) hj_lt
    exact Fin.ext (by omega)
  let π_f' : Fin f' ≃ Fin f' :=
    Equiv.ofBijective gf' (Finite.injective_iff_bijective.mp hgf'_inj)
  have hnorm_prod : (∏ j : Fin f', yi ^ (q ^ (k₀ * (gf' j).1))) =
      algebraMap k' P'₀.ResidueField (Algebra.norm k' yi) := by
    have hpe : (∏ j : Fin f', yi ^ (q ^ (k₀ * (gf' j).1))) =
        ∏ u : Fin f', yi ^ (q ^ (k₀ * u.1)) :=
      Fintype.prod_equiv π_f' _ (fun u : Fin f' ↦ yi ^ (q ^ (k₀ * u.1))) fun _ ↦ rfl
    rw [hpe, finiteField_algebraMap_norm_eq_prod_pow k' P'₀.ResidueField yi,
      Finset.prod_range, ← TauCeti.Place.degree_eq_finrank]
    refine Finset.prod_congr rfl fun u _ ↦ ?_
    rw [hcard_k', ← pow_mul]
  rw [hnorm_prod]
  have hnorm_eq :
      Algebra.norm k' yi =
        ((τ_k ^ i.1) (normResidueOrOne (τ_C_place.symm^[i.1] P'₀) x : k'ˣ) : k') := by
    have hP_eq : TauCeti.Place.equivOfRingEquiv (τ_k ^ i.1).toRingEquiv
        (τ_C ^ i.1).toRingEquiv (hcompat_t i.1) (τ_C_place.symm^[i.1] P'₀) = P'₀ := by
      rw [hpow_place i.1, Equiv.apply_symm_apply]
    have hne := normResidueOrOne_equivOfRingEquiv hC'
      (τ_k ^ i.1).toRingEquiv (τ_C ^ i.1).toRingEquiv
      (hcompat_t i.1) (τ_C_place.symm^[i.1] P'₀) x
    have hord_u :
        P'₀.ord ((Units.map (τ_C ^ i.1).toRingEquiv.toRingHom.toMonoidHom x : C'ˣ) : C') = 0 :=
      hτ_ord i.1
    rw [hP_eq, normResidueOrOne_of_ord_eq_zero P'₀ _ hord_u, coe_normResidue] at hne
    simpa [yi] using hne
  rw [hnorm_eq, ← map_pow, algEquiv_pow_apply τ_k,
    algEquiv_pow_apply_eq τ_k.toRingEquiv q hτk_apply i.1, ← pow_mul, ← pow_add]
  have hs_le_d : s ≤ d := by
    dsimp only [d]
    rw [← hsf']
    exact Nat.le_mul_of_pos_right s hf'_pos
  have hi_le : i.1 ≤ d - 1 := by
    have hi_lt : i.1 < d := lt_of_lt_of_le i.isLt hs_le_d
    omega
  rw [Nat.add_sub_cancel' hi_le, map_pow]

private theorem kummer_fibre_telescope {Fq k' C C' : Type*}
    [Field Fq] [Finite Fq] [Field k'] [Finite k'] [Field C] [Field C']
    [Algebra Fq k'] [Algebra Fq C] [Algebra Fq C'] [Algebra k' C'] [Algebra C C']
    [IsScalarTower Fq k' C'] [IsScalarTower Fq C C'] [IsScalarTower Fq C' C']
    [FiniteDimensional Fq k'] [Algebra.IsIntegral C C']
    (hC : TauCeti.IsFunctionField Fq C) (hexC : IsIntegrallyClosedIn Fq C)
    (hcompC : TauCeti.constantCompositum C k' C' = ⊤)
    (hC' : TauCeti.IsFunctionField k' C')
    (τ_C : C' ≃ₐ[C] C')
    (hτC : ∀ c : k', τ_C (algebraMap k' C' c) = algebraMap k' C' (c ^ Nat.card Fq))
    (P : TauCeti.Place Fq C) (P'₀ : TauCeti.Place k' C') (hP'₀ : P'₀.restrict Fq C = P)
    (x : C'ˣ) (hx : ∀ P' : TauCeti.Place k' C', P'.restrict Fq C = P → P'.ord (x : C') = 0)
    [Fintype {P' : TauCeti.Place k' C' // P'.restrict Fq C = P}] :
    algebraMap k' P'₀.ResidueField
        ((∏ P' : {P' : TauCeti.Place k' C' // P'.restrict Fq C = P},
          normResidueOrOne P'.1 x : k'ˣ) : k') ^ (Nat.card Fq ^ (P.degree - 1)) =
      ∏ t : Fin P.degree,
        (residueUnit P'₀ (Units.map (τ_C ^ t.1).toRingHom.toMonoidHom x) (by
          have hord0 : P'₀.ord ((τ_C ^ t.1) (x : C')) = 0 := by
            rw [algEquiv_pow_apply, ← frobPlaceEquiv_symm_iterate_ord Fq τ_C.toRingEquiv hτC P'₀ t.1]
            exact hx _ ((frobPlaceEquiv_symm_iterate_restrict Fq τ_C hτC P'₀ t.1).trans hP'₀)
          simpa using hord0) : P'₀.ResidueField) ^ (Nat.card Fq ^ (P.degree - 1 - t.1)) := by
  classical
  set k₀ := Module.finrank Fq k'
  set q := Nat.card Fq
  set d := P.degree
  let s := ({Q : TauCeti.Place k' C' | Q.restrict Fq C = P}).ncard
  let f := P'₀.relativeDegree Fq C
  let f' := P'₀.degree
  have hd_pos : 0 < d := P.one_le_degree_of_isFunctionField hC
  -- Step 1: Establish degree, Galois order, and residue cardinality relations
  obtain ⟨hk₀_finrank, hordτ, hgenτ, hR_deg, hs_eq_R,
      hsf, hsf', hcard_k', hcard_R'₀, hcard_P⟩ :=
    kummer_fibre_degree_relations hC hexC hcompC hC' τ_C hτC P P'₀ hP'₀
  have hs_pos : 0 < s := Nat.pos_of_ne_zero fun hs0 ↦ by
    have hd0 : P.degree = 0 := by simpa [s, hs0] using hsf'.symm
    exact hd_pos.ne' hd0
  -- Step 2: Compute decomposition stabilizer and Frobenius bijection on the fibre
  obtain ⟨hτs_stab, he_bij⟩ :=
    kummer_fibre_stabilizer_and_equiv hcompC τ_C hτC P P'₀ hP'₀ s rfl
      hk₀_finrank hordτ hgenτ hs_eq_R hsf
  let e_fibre : Fin s ≃ {P' : TauCeti.Place k' C' // P'.restrict Fq C = P} :=
    Equiv.ofBijective _ he_bij
  -- Step 3: Express the residue action of `τ_C ^ s` as a Frobenius power
  obtain ⟨a, b, _, hba_eq, hcop_bf', hres_s_mul⟩ :=
    kummer_fibre_residue_frob_pow hC hcompC hC' τ_C hτC P P'₀ hP'₀ s
      (hR_deg P'₀) hsf hsf' hcard_P hτs_stab
  -- Step 4: Reindex the product over `(i, j) : Fin s × Fin f'` and telescope each chunk
  have hτ_ord (t : ℕ) : P'₀.ord ((τ_C ^ t) (x : C')) = 0 := by
    rw [algEquiv_pow_apply, ← frobPlaceEquiv_symm_iterate_ord Fq τ_C.toRingEquiv hτC P'₀ t]
    exact hx _ ((frobPlaceEquiv_symm_iterate_restrict Fq τ_C hτC P'₀ t).trans hP'₀)
  have he_to (i : Fin s) (j : Fin f') : i.1 + s * j.1 < d := by
    calc i.1 + s * j.1 < s + s * j.1 := Nat.add_lt_add_right i.isLt _
      _ = s * (j.1 + 1) := by ring
      _ ≤ s * f' := Nat.mul_le_mul_left s j.isLt
      _ = d := hsf'
  have he_inv (t : Fin d) : t.1 / s < f' := by
    refine (Nat.div_lt_iff_lt_mul hs_pos).mpr ?_
    rw [mul_comm, hsf']
    exact t.isLt
  have he_left (i : Fin s) (j : Fin f') :
      (⟨(i.1 + s * j.1) % s, Nat.mod_lt _ hs_pos⟩,
        ⟨(i.1 + s * j.1) / s, he_inv ⟨i.1 + s * j.1, he_to i j⟩⟩) = (i, j) := by
    ext <;> dsimp only
    · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.isLt]
    · rw [Nat.add_mul_div_left _ _ hs_pos, Nat.div_eq_of_lt i.isLt, zero_add]
  let e_idx : Fin s × Fin f' ≃ Fin d :=
    { toFun := fun ⟨i, j⟩ ↦ ⟨i.1 + s * j.1, he_to i j⟩
      invFun := fun t ↦ ⟨⟨t.1 % s, Nat.mod_lt _ hs_pos⟩, ⟨t.1 / s, he_inv t⟩⟩
      left_inv := fun ⟨i, j⟩ ↦ he_left i j
      right_inv := fun t ↦ Fin.ext (Nat.mod_add_div t.1 s) }
  have hprod_split :
      (∏ t : Fin d,
        (residueUnit P'₀ (Units.map (τ_C ^ t.1).toRingHom.toMonoidHom x)
          (hτ_ord t.1) : P'₀.ResidueField) ^ (q ^ (d - 1 - t.1))) =
      ∏ i : Fin s, ∏ j : Fin f',
        (residueUnit P'₀ (Units.map (τ_C ^ (i.1 + s * j.1)).toRingHom.toMonoidHom x)
          (hτ_ord (i.1 + s * j.1)) : P'₀.ResidueField) ^
          (q ^ (d - 1 - (i.1 + s * j.1))) := by
    rw [← Finset.prod_product', Finset.univ_product_univ]
    exact (Fintype.prod_equiv e_idx _ _ fun ⟨_, _⟩ ↦ rfl).symm
  rw [hprod_split]
  have hchunk (i : Fin s) :
      (∏ j : Fin f',
        (residueUnit P'₀ (Units.map (τ_C ^ (i.1 + s * j.1)).toRingHom.toMonoidHom x)
          (hτ_ord (i.1 + s * j.1)) : P'₀.ResidueField) ^
          (q ^ (d - 1 - (i.1 + s * j.1)))) =
      algebraMap k' P'₀.ResidueField
        ((normResidueOrOne (e_fibre i).1 x : k'ˣ) : k') ^ (q ^ (d - 1)) :=
    kummer_fibre_orbit_chunk hC' τ_C hτC P P'₀ x s a b hd_pos hsf'
      hba_eq hcop_bf' hcard_k' hcard_R'₀ hres_s_mul hτ_ord i
  simp_rw [hchunk]
  rw [Finset.prod_pow, ← map_prod]
  congr 2
  rw [Units.coe_prod]
  exact (Fintype.prod_equiv e_fibre _
    (fun P' ↦ ((normResidueOrOne P'.1 x : k'ˣ) : k')) fun _ ↦ rfl).symm

private theorem isIntegrallyClosedIn_bot {Fq C E : Type*} [Field Fq] [Field C] [Field E]
    [Algebra Fq C] [Algebra Fq E] [Algebra C E] [IsScalarTower Fq C E]
    (hexE : IsIntegrallyClosedIn Fq E) : IsIntegrallyClosedIn Fq C :=
  ⟨FaithfulSMul.algebraMap_injective Fq C, fun {x} ↦ ⟨fun hx ↦ by
    obtain ⟨c, hc⟩ := IsIntegrallyClosedIn.isIntegral_iff.mp (hx.map (IsScalarTower.toAlgHom Fq C E))
    exact ⟨c, (algebraMap C E).injective (by rw [← IsScalarTower.algebraMap_apply Fq C E]; exact hc)⟩,
    fun ⟨c, hc⟩ ↦ hc ▸ isIntegral_algebraMap⟩⟩

section KummerTower

variable {Fq C E k' C' E' : Type*}
  [Field Fq] [Finite Fq] [Field C] [Field E] [Field k'] [Field C'] [Field E']
  [Algebra Fq C] [Algebra Fq E] [Algebra C E] [IsScalarTower Fq C E]
  [Algebra Fq k'] [Algebra Fq C'] [Algebra Fq E'] [Algebra k' C'] [Algebra k' E']
  [Algebra C C'] [Algebra C E'] [Algebra E E'] [Algebra C' E']
  [IsScalarTower Fq k' C'] [IsScalarTower Fq k' E'] [IsScalarTower Fq C C']
  [IsScalarTower Fq C E'] [IsScalarTower Fq E E'] [IsScalarTower C E E']
  [IsScalarTower C C' E'] [IsScalarTower k' C' E']
  [FiniteDimensional Fq k'] [Algebra.IsSeparable Fq k']
  [FiniteDimensional C C'] [FiniteDimensional C' E'] [FiniteDimensional C E']
  [FiniteDimensional E E']

omit [Algebra Fq C] [Algebra Fq E] [IsScalarTower Fq C E]
  [Algebra Fq C'] [Algebra Fq E'] [IsScalarTower Fq k' C'] [IsScalarTower Fq k' E']
  [IsScalarTower Fq C C'] [IsScalarTower Fq C E'] [IsScalarTower Fq E E']
  [FiniteDimensional C C'] [FiniteDimensional C E'] [FiniteDimensional E E'] in
private theorem kummer_weil_setup [Finite k'] [IsGalois C' E']
    (hC_sub : TauCeti.IsFunctionField k' C') (hE' : TauCeti.IsFunctionField k' E')
    (he_E' : ∀ Q' : TauCeti.Place k' E', Q'.ramificationIdx C' = 1)
    {m : ℕ} (hm_pos : 0 < m)
    (χ : (E' ≃ₐ[C'] E') →* k'ˣ)
    (y : E'ˣ) (u : C'ˣ)
    (hy_pow : (y : E') ^ m = algebraMap C' E' (u : C'))
    (hy_apply : ∀ σ' : E' ≃ₐ[C'] E', σ' (y : E') = algebraMap k' E' (χ σ' : k') * (y : E'))
    (τ_E : E' ≃ₐ[E] E')
    (hτ_E : ∀ c : k', τ_E (algebraMap k' E' c) = algebraMap k' E' (c ^ Nat.card Fq))
    (τ_C : C' ≃ₐ[C] C')
    (hτC_val : ∀ x : C', algebraMap C' E' (τ_C x) = τ_E (algebraMap C' E' x))
    (hτC_const : ∀ c : k', τ_C (algebraMap k' C' c) = algebraMap k' C' (c ^ Nat.card Fq))
    (hτ_comm : ∀ σ' : E' ≃ₐ[C'] E',
      σ'.restrictScalars C * τ_E.restrictScalars C =
        τ_E.restrictScalars C * σ'.restrictScalars C)
    (f : Cˣ) :
    let f_C' : C'ˣ := Units.map (algebraMap C C').toMonoidHom f
    let S_C' : Finset (TauCeti.Place k' C') := (TauCeti.Divisor.principal hC_sub f_C').support
    ∃ (w : C'ˣ) (y' : E'ˣ),
      (∀ σ' : E' ≃ₐ[C'] E', σ' (y' : E') = algebraMap k' E' (χ σ' : k') * (y' : E')) ∧
      (∀ Q' : TauCeti.Place k' E', Q'.restrict k' C' ∈ S_C' → Q'.ord (y' : E') = 0) ∧
      (algebraMap C' E' (w : C') = τ_E (y' : E') / (y' : E') ^ (Nat.card Fq)) ∧
      Disjoint (TauCeti.Divisor.principal hC_sub w).support S_C' ∧
      divisorEval (TauCeti.Divisor.principal hC_sub f_C') w = 1 := by
  classical
  let q := Nat.card Fq
  let f_C' : C'ˣ := Units.map (algebraMap C C').toMonoidHom f
  let S_C' : Finset (TauCeti.Place k' C') := (TauCeti.Divisor.principal hC_sub f_C').support
  have hm_dvd (x : C'ˣ) (y₀ : E'ˣ) (hy₀ : (y₀ : E') ^ m = algebraMap C' E' (x : C'))
      (P' : TauCeti.Place k' C') : (m : ℤ) ∣ P'.ord (x : C') := by
    obtain ⟨Q', hQ'⟩ := TauCeti.Place.restrict_surjective_of_finiteDimensional hC_sub hE' P'
    dsimp only at hQ'
    have h1 := TauCeti.Place.ord_algebraMap_restrict k' C' Q' (x : C')
    rw [hQ', he_E' Q', Nat.cast_one, one_mul] at h1
    rw [← h1, ← hy₀, TauCeti.Place.ord_pow]
    exact dvd_mul_right _ _
  obtain ⟨v, hv0, hv_ord⟩ := TauCeti.Place.exists_ne_zero_forall_mem_ord_eq S_C'
    fun P' ↦ -(P'.ord (u : C') / (m : ℤ))
  let v_u : C'ˣ := Units.mk0 v hv0
  let u' : C'ˣ := u * v_u ^ m
  let y' : E'ˣ := y * Units.map (algebraMap C' E').toMonoidHom v_u
  have hy'_pow : (y' : E') ^ m = algebraMap C' E' (u' : C') := by
    change ((y : E') * algebraMap C' E' (v_u : C')) ^ m = algebraMap C' E' ((u : C') * (v_u : C') ^ m)
    rw [mul_pow, ← map_pow, map_mul, hy_pow]
  have hy'_apply (σ' : E' ≃ₐ[C'] E') : σ' (y' : E') = algebraMap k' E' (χ σ' : k') * (y' : E') := by
    change σ' ((y : E') * algebraMap C' E' (v_u : C')) =
      algebraMap k' E' (χ σ' : k') * ((y : E') * algebraMap C' E' (v_u : C'))
    rw [map_mul, σ'.commutes, hy_apply σ', mul_assoc]
  have hu'_ord (P' : TauCeti.Place k' C') (hP' : P' ∈ S_C') : P'.ord (u' : C') = 0 := by
    change P'.ord ((u : C') * (v : C') ^ m) = 0
    rw [P'.ord_mul u.ne_zero (pow_ne_zero m hv0), P'.ord_pow, hv_ord P' hP', mul_neg,
      Int.mul_ediv_cancel' (hm_dvd u y hy_pow P'), add_neg_cancel]
  have hy'_ord (Q' : TauCeti.Place k' E') (hQ' : Q'.restrict k' C' ∈ S_C') : Q'.ord (y' : E') = 0 := by
    have h1 := TauCeti.Place.ord_algebraMap_restrict k' C' Q' (u' : C')
    rw [he_E' Q', Nat.cast_one, one_mul, hu'_ord _ hQ', ← hy'_pow, TauCeti.Place.ord_pow] at h1
    exact (mul_eq_zero.mp h1).resolve_left (Int.natCast_ne_zero.mpr hm_pos.ne')
  let w_E' : E'ˣ := Units.map τ_E.toRingHom.toMonoidHom y' / y' ^ q
  have hw_E'_val : (w_E' : E') = τ_E (y' : E') / (y' : E') ^ q := by
    simp [w_E']
  have hw_inv : (w_E' : E') ∈ (⊥ : IntermediateField C' E') := by
    rw [← OrderIso.map_bot IsGalois.intermediateFieldEquivSubgroup.symm]
    intro ⟨σ', _⟩
    change σ' (w_E' : E') = (w_E' : E')
    have hcomm : σ' (τ_E (y' : E')) = τ_E (σ' (y' : E')) := congrArg (fun g ↦ g (y' : E')) (hτ_comm σ')
    rw [hw_E'_val, map_div₀, hcomm, hy'_apply σ', map_mul, map_pow, hy'_apply σ', mul_pow, hτ_E _, ← map_pow]
    exact mul_div_mul_left _ _ fun h ↦ pow_ne_zero _ (χ σ').ne_zero
      ((algebraMap k' E').injective (h.trans (map_zero _).symm))
  obtain ⟨w₀, hw₀⟩ := IntermediateField.mem_bot.mp hw_inv
  let w : C'ˣ := Units.mk0 w₀ fun h ↦ w_E'.ne_zero (by rw [h, map_zero] at hw₀; exact hw₀.symm)
  have hw_val : algebraMap C' E' (w : C') = τ_E (y' : E') / (y' : E') ^ q := hw₀.trans hw_E'_val
  have hw_pow_m : w ^ m = Units.map τ_C.toRingHom.toMonoidHom u' / u' ^ q := Units.ext <|
    (algebraMap C' E').injective <| by
      rw [Units.val_pow_eq_pow_val, map_pow, hw_val, div_pow, ← pow_mul, mul_comm q m, pow_mul,
        ← map_pow, hy'_pow, ← hτC_val, Units.val_div_eq_div_val, map_div₀, Units.val_pow_eq_pow_val,
        map_pow, Units.coe_map]
      rfl
  let := Fintype.ofFinite Fq
  let τ_k : k' ≃ₐ[Fq] k' := _root_.FiniteField.frobeniusAlgEquivOfAlgebraic Fq k'
  have hτk_apply (c : k') : τ_k c = c ^ q := by simp [τ_k, q, Nat.card_eq_fintype_card]
  let τ_C_place := frobPlaceEquiv Fq τ_C.toRingEquiv hτC_const
  let τ_E_place := frobPlaceEquiv Fq τ_E.toRingEquiv hτ_E
  have hτE_place_rest (Q' : TauCeti.Place k' E') :
      (τ_E_place.symm Q').restrict k' C' = τ_C_place.symm (Q'.restrict k' C') := by
    refine TauCeti.Place.eq_of_integers_le fun z hz ↦ ?_
    rw [(τ_C_place.symm (Q'.restrict k' C')).mem_integers_iff]
    rw [show (τ_C_place.symm (Q'.restrict k' C')).valuation z = (Q'.restrict k' C').valuation (τ_C z) from by
      simp [τ_C_place, frobPlaceEquiv, TauCeti.Place.valuation_equivOfRingEquiv_symm]]
    rw [← (Q'.restrict k' C').mem_integers_iff, TauCeti.Place.mem_integers_restrict_iff, hτC_val,
      Q'.mem_integers_iff]
    rw [TauCeti.Place.mem_integers_restrict_iff] at hz
    simpa [τ_E_place, frobPlaceEquiv, TauCeti.Place.mem_integers_iff,
      TauCeti.Place.valuation_equivOfRingEquiv_symm] using hz
  have hB'_fin : (Function.support fun P' : TauCeti.Place k' C' ↦ P'.ord (u' : C') / (m : ℤ)).Finite :=
    (TauCeti.Divisor.principal hC_sub u').support.finite_toSet.subset fun P' hP' ↦ by
      simp only [Function.mem_support, ne_eq, Finset.mem_coe,
        TauCeti.AlgebraicGeometry.WeilDivisor.mem_support_iff, TauCeti.Divisor.coeff_principal] at hP' ⊢
      exact fun h0 ↦ hP' (by rw [h0, Int.zero_ediv])
  let B' : TauCeti.Divisor k' C' := Finsupp.ofSupportFinite (fun P' ↦ P'.ord (u' : C') / (m : ℤ)) hB'_fin
  have hB'_coeff (P' : TauCeti.Place k' C') : (m : ℤ) * B'.coeff P' = P'.ord (u' : C') :=
    Int.mul_ediv_cancel' (hm_dvd u' y' hy'_pow P')
  have hw_ord_eq (P' : TauCeti.Place k' C') :
      P'.ord (w : C') = B'.coeff (τ_C_place.symm P') - q * B'.coeff P' := by
    apply mul_left_cancel₀ (Int.natCast_ne_zero.mpr hm_pos.ne')
    rw [← TauCeti.Place.ord_pow, mul_sub, hB'_coeff, mul_left_comm (m : ℤ) q (B'.coeff P'), hB'_coeff]
    have hpow : P'.ord ((w : C') ^ m) = P'.ord (τ_C (u' : C') / (u' : C') ^ q) := by
      congr 1
      simpa [Units.val_pow_eq_pow_val, Units.val_div_eq_div_val] using congrArg Units.val hw_pow_m
    rw [hpow, P'.ord_div (fun h ↦ u'.ne_zero (τ_C.injective (h.trans (map_zero τ_C).symm)))
      (pow_ne_zero q u'.ne_zero), TauCeti.Place.ord_pow,
      show P'.ord (τ_C (u' : C')) = P'.ord ((τ_C.toRingEquiv ^ 1) (u' : C')) from by simp,
      ← frobPlaceEquiv_symm_iterate_ord Fq τ_C.toRingEquiv hτC_const P' 1]
    simp [τ_C_place]
  have hdisj : Disjoint (TauCeti.Divisor.principal hC_sub w).support S_C' := by
    rw [Finset.disjoint_left]
    intro P' hPw hPf
    rw [TauCeti.AlgebraicGeometry.WeilDivisor.mem_support_iff, TauCeti.Divisor.coeff_principal] at hPw hPf
    obtain ⟨Q', hQ'⟩ := TauCeti.Place.restrict_surjective_of_finiteDimensional hC_sub hE' P'
    dsimp only at hQ'
    have hQ'_ord : Q'.ord (y' : E') = 0 := hy'_ord Q' (by
      rw [hQ']
      dsimp only [S_C']
      rwa [TauCeti.AlgebraicGeometry.WeilDivisor.mem_support_iff, TauCeti.Divisor.coeff_principal])
    have hQ'_τ_rest : (τ_E_place.symm Q').restrict k' C' ∈ S_C' := by
      rw [hτE_place_rest, hQ']
      dsimp only [S_C']
      rw [TauCeti.AlgebraicGeometry.WeilDivisor.mem_support_iff, TauCeti.Divisor.coeff_principal]
      change ((frobPlaceEquiv Fq τ_C.toRingEquiv hτC_const).symm^[1] P').ord (f_C' : C') ≠ 0
      rw [frobPlaceEquiv_symm_iterate_ord Fq τ_C.toRingEquiv hτC_const P' 1, pow_one]
      change P'.ord (τ_C (algebraMap C C' (f : C))) ≠ 0
      rwa [τ_C.commutes]
    have hQ'_τ_ord : Q'.ord (τ_E (y' : E')) = 0 := by
      rw [show Q'.ord (τ_E (y' : E')) = Q'.ord ((τ_E.toRingEquiv ^ 1) (y' : E')) from by simp,
        ← frobPlaceEquiv_symm_iterate_ord Fq τ_E.toRingEquiv hτ_E Q' 1]
      exact hy'_ord (τ_E_place.symm Q') hQ'_τ_rest
    have hPw0 : P'.ord (w : C') = 0 := by
      have h1 := TauCeti.Place.ord_algebraMap_restrict k' C' Q' (w : C')
      rw [hQ', he_E' Q', Nat.cast_one, one_mul] at h1
      rw [← h1, hw_val, Q'.ord_div (fun h ↦ y'.ne_zero (τ_E.injective (h.trans (map_zero τ_E).symm)))
        (pow_ne_zero q y'.ne_zero), TauCeti.Place.ord_pow, hQ'_τ_ord, hQ'_ord]
      norm_num
    exact hPw hPw0
  have hRHS : divisorEval (TauCeti.Divisor.principal hC_sub w) f_C' = 1 := by
    let τB' : TauCeti.Divisor k' C' :=
      Finsupp.ofSupportFinite (fun P' ↦ B'.coeff (τ_C_place.symm P'))
        (((B'.support.map τ_C_place.toEmbedding).finite_toSet).subset fun P' hP' ↦ by
          rw [Finset.mem_coe, Finset.mem_map, Equiv.coe_toEmbedding]
          exact ⟨τ_C_place.symm P', TauCeti.AlgebraicGeometry.WeilDivisor.mem_support_iff.mpr hP',
            Equiv.apply_symm_apply _ _⟩)
    have hdiv_w : TauCeti.Divisor.principal hC_sub w = τB' - (q : ℤ) • B' :=
      TauCeti.AlgebraicGeometry.WeilDivisor.ext fun P' ↦ by
        rw [TauCeti.AlgebraicGeometry.WeilDivisor.coeff_sub,
          TauCeti.AlgebraicGeometry.WeilDivisor.coeff_zsmul, TauCeti.Divisor.coeff_principal, hw_ord_eq P']
        rfl
    have hsupp : τB'.support = B'.support.map τ_C_place.toEmbedding := by
      ext P'
      simp only [τB', Finset.mem_map, Equiv.coe_toEmbedding,
        TauCeti.AlgebraicGeometry.WeilDivisor.mem_support_iff]
      constructor
      · intro h
        have h' : Finsupp.ofSupportFinite (fun P' ↦ B'.coeff (τ_C_place.symm P')) _ P' ≠ 0 := h
        rw [Finsupp.ofSupportFinite_coe] at h'
        exact ⟨τ_C_place.symm P', h', Equiv.apply_symm_apply _ _⟩
      · rintro ⟨R', hR', rfl⟩
        change Finsupp.ofSupportFinite (fun P' ↦ B'.coeff (τ_C_place.symm P')) _ (τ_C_place R') ≠ 0
        rw [Finsupp.ofSupportFinite_coe, Equiv.symm_apply_apply]
        exact hR'
    rw [hdiv_w, sub_eq_add_neg, divisorEval_add, divisorEval_neg, divisorEval_zsmul, mul_inv_eq_one]
    dsimp [divisorEval]
    rw [Finsupp.prod, Finsupp.prod, hsupp, Finset.prod_map, zpow_natCast, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun R' _ ↦ ?_
    have hnorm : normResidueOrOne (τ_C_place R') f_C' = (normResidueOrOne R' f_C') ^ q := Units.ext <| by
      have hfix_f : Units.map τ_C.toRingHom.toMonoidHom f_C' = f_C' :=
        Units.ext (τ_C.commutes (f : C))
      have hne := normResidueOrOne_equivOfRingEquiv hC_sub τ_k.toRingEquiv τ_C.toRingEquiv
        (fun c ↦ by change τ_C (algebraMap k' C' c) = algebraMap k' C' (τ_k c); rw [hτC_const, hτk_apply]) R' f_C'
      rw [hfix_f] at hne
      simpa [τ_C_place, frobPlaceEquiv, hτk_apply] using hne
    dsimp only [Equiv.coe_toEmbedding]
    change (normResidueOrOne (τ_C_place R') f_C') ^ (B'.coeff (τ_C_place.symm (τ_C_place R'))) =
      (normResidueOrOne R' f_C' ^ B'.coeff R') ^ q
    rw [Equiv.symm_apply_apply, hnorm, ← zpow_natCast (normResidueOrOne R' f_C') q,
      ← zpow_mul, ← zpow_natCast (normResidueOrOne R' f_C' ^ B'.coeff R') q, ← zpow_mul, mul_comm (q : ℤ)]
  exact ⟨w, y', hy'_apply, hy'_ord, hw_val, hdisj, (weil_reciprocity_eval hC_sub w f_C' hdisj).trans hRHS⟩

private theorem kummer_weil_fibre_val [Finite k'] [Normal Fq k']
    [FiniteDimensional C E] [IsGalois C E] [IsGalois C E']
    (hC : TauCeti.IsFunctionField Fq C) (hE : TauCeti.IsFunctionField Fq E)
    (hC_sub_Fq : TauCeti.IsFunctionField Fq C') (hE'_Fq : TauCeti.IsFunctionField Fq E')
    (hC_sub : TauCeti.IsFunctionField k' C') (hE' : TauCeti.IsFunctionField k' E')
    (hexC : IsIntegrallyClosedIn Fq C)
    (hcompC : TauCeti.constantCompositum C k' C' = ⊤)
    (hcompE' : TauCeti.constantCompositum E k' E' = ⊤)
    (hab : ∀ σ τ : E ≃ₐ[C] E, σ * τ = τ * σ)
    (hunram : TauCeti.Divisor.different Fq E hC = 0)
    (hunram_C_E' : TauCeti.Divisor.different Fq E' hC = 0)
    (resGalEquiv : (E' ≃ₐ[C'] E') ≃* (E ≃ₐ[C] E))
    (hresGal_apply : ∀ (σ' : E' ≃ₐ[C'] E') (e : E),
      algebraMap E E' (resGalEquiv σ' e) = σ' (algebraMap E E' e))
    (χ : (E' ≃ₐ[C'] E') →* k'ˣ)
    (τ_E : E' ≃ₐ[E] E')
    (hτ_E : ∀ c : k', τ_E (algebraMap k' E' c) = algebraMap k' E' (c ^ Nat.card Fq))
    (τ_C : C' ≃ₐ[C] C')
    (hτC_val : ∀ x : C', algebraMap C' E' (τ_C x) = τ_E (algebraMap C' E' x))
    (hτC_const : ∀ c : k', τ_C (algebraMap k' C' c) = algebraMap k' C' (c ^ Nat.card Fq))
    (hτ_comm : ∀ σ' : E' ≃ₐ[C'] E',
      σ'.restrictScalars C * τ_E.restrictScalars C =
        τ_E.restrictScalars C * σ'.restrictScalars C)
    (f : Cˣ) (w : C'ˣ) (y' : E'ˣ)
    (hy'_apply : ∀ σ' : E' ≃ₐ[C'] E', σ' (y' : E') = algebraMap k' E' (χ σ' : k') * (y' : E'))
    (hy'_ord : ∀ Q' : TauCeti.Place k' E',
      Q'.restrict k' C' ∈
        (TauCeti.Divisor.principal hC_sub (Units.map (algebraMap C C').toMonoidHom f)).support →
      Q'.ord (y' : E') = 0)
    (hw_val : algebraMap C' E' (w : C') = τ_E (y' : E') / (y' : E') ^ (Nat.card Fq))
    (hdisj : Disjoint (TauCeti.Divisor.principal hC_sub w).support
      (TauCeti.Divisor.principal hC_sub (Units.map (algebraMap C C').toMonoidHom f)).support)
    (P : TauCeti.Place Fq C)
    (hP : P ∈ (TauCeti.Divisor.principal hC f).support)
    [Fintype {P' : TauCeti.Place k' C' // P'.restrict Fq C = P}] :
    ∏ P' : {P' : TauCeti.Place k' C' // P'.restrict Fq C = P}, normResidueOrOne P'.1 w =
      (χ (resGalEquiv.symm (placeFrob hC hE hunram P)))⁻¹ ^ (Nat.card Fq) := by
  classical
  let := Fintype.ofFinite Fq
  let q := Nat.card Fq
  let f_C' : C'ˣ := Units.map (algebraMap C C').toMonoidHom f
  let S_C' : Finset (TauCeti.Place k' C') := (TauCeti.Divisor.principal hC_sub f_C').support
  have hS_C'_eq : S_C' = (TauCeti.Divisor.conorm k' C' (TauCeti.Divisor.principal hC f)).support := by
    dsimp [S_C', f_C']; rw [TauCeti.Divisor.conorm_principal k' C' hC hC_sub f]
  let τ_k : k' ≃ₐ[Fq] k' := _root_.FiniteField.frobeniusAlgEquivOfAlgebraic Fq k'
  have hτk_apply (c : k') : τ_k c = c ^ q := by simp [τ_k, q, Nat.card_eq_fintype_card]
  obtain ⟨P'₀, hP'₀⟩ := TauCeti.Place.restrict_surjective_of_finiteDimensional hC hC_sub_Fq P
  dsimp only at hP'₀
  let P'₀_k := (placeRestrictEquiv Fq (k' := k')).symm P'₀
  have hP'₀_k : P'₀_k.restrict Fq C = P := by
    rw [← TauCeti.Place.restrict_restrict (k₁ := Fq) (F₁ := C')]
    change (placeRestrictEquiv Fq P'₀_k).restrict Fq C = P
    have hP_eq : placeRestrictEquiv Fq (k' := k') P'₀_k = P'₀ := (placeRestrictEquiv Fq (k' := k')).apply_symm_apply P'₀
    rw [hP_eq, hP'₀]
  obtain ⟨Q'₀, hQ'₀⟩ := TauCeti.Place.restrict_surjective_of_finiteDimensional hC_sub hE' P'₀_k
  dsimp only at hQ'₀
  have hQ'₀_C : Q'₀.restrict Fq C = P := by
    rw [← TauCeti.Place.restrict_restrict (k₁ := k') (F₁ := C'), hQ'₀, hP'₀_k]
  let d := P.degree
  have hd_pos : 0 < d := P.one_le_degree_of_isFunctionField hC
  have hw_unit_fib (P' : TauCeti.Place k' C') (hP' : P'.restrict Fq C = P) : P'.ord (w : C') = 0 := by
    have hPw : P' ∈ S_C' := by rw [hS_C'_eq, TauCeti.Divisor.mem_support_conorm_iff, hP']; exact hP
    by_contra hne
    exact Finset.disjoint_left.mp hdisj
      (TauCeti.AlgebraicGeometry.WeilDivisor.mem_support_iff.mpr <| by
        simpa [TauCeti.Divisor.coeff_principal] using hne) hPw
  have htel := kummer_fibre_telescope hC hexC hcompC hC_sub τ_C hτC_const P P'₀_k hP'₀_k w hw_unit_fib
  have hQ'₀_ord_y' : Q'₀.ord (y' : E') = 0 :=
    hy'_ord Q'₀ (by rw [hQ'₀]; change P'₀_k ∈ S_C'; rw [hS_C'_eq, TauCeti.Divisor.mem_support_conorm_iff, hP'₀_k]; exact hP)
  have hw_tel_E' :
      algebraMap C' E' (∏ t : Fin d, (τ_C ^ t.1) (w : C') ^ (q ^ (d - 1 - t.1))) =
        (τ_E ^ d) (y' : E') / (y' : E') ^ (q ^ d) := by
    rw [map_prod]
    have hterm (t : Fin d) :
        algebraMap C' E' ((τ_C ^ t.1) (w : C') ^ (q ^ (d - 1 - t.1))) =
          (τ_E ^ (t.1 + 1)) (y' : E') ^ (q ^ (d - 1 - t.1)) /
            (τ_E ^ t.1) (y' : E') ^ (q ^ (d - t.1)) := by
      rw [map_pow, show algebraMap C' E' ((τ_C ^ t.1) (w : C')) =
          (τ_E ^ t.1) (algebraMap C' E' (w : C')) from by
            induction t.1 with
            | zero => simp
            | succ k ih => rw [pow_succ', pow_succ', AlgEquiv.mul_apply, AlgEquiv.mul_apply, hτC_val, ih],
        hw_val, map_div₀, map_pow, div_pow, ← pow_mul, ← AlgEquiv.mul_apply, ← pow_succ]
      dsimp only [q]; rw [← pow_succ', show d - 1 - t.1 + 1 = d - t.1 from by omega]
    simp_rw [hterm]
    clear htel
    have hprod_tel (k : ℕ) (hk : k ≤ d) :
        (∏ t ∈ Finset.range k,
          (τ_E ^ (t + 1)) (y' : E') ^ (q ^ (d - 1 - t)) /
            (τ_E ^ t) (y' : E') ^ (q ^ (d - t))) =
          (τ_E ^ k) (y' : E') ^ (q ^ (d - k)) / (y' : E') ^ (q ^ d) := by
      induction k with
      | zero => simp
      | succ k ih =>
          rw [Finset.prod_range_succ, ih (Nat.le_of_succ_le hk), show d - 1 - k = d - (k + 1) from by omega]
          have hne1 : (τ_E ^ k) (y' : E') ^ (q ^ (d - k)) ≠ 0 :=
            pow_ne_zero _ fun h ↦ y'.ne_zero ((τ_E ^ k).injective (h.trans (map_zero _).symm))
          rw [div_mul_div_comm, mul_comm ((τ_E ^ k) (y' : E') ^ (q ^ (d - k)))]
          exact mul_div_mul_right _ _ hne1
    have hfin_eq := hprod_tel d le_rfl
    rw [Nat.sub_self, pow_zero, pow_one] at hfin_eq
    rwa [Finset.prod_range] at hfin_eq
  let Q'₀_Fq := placeRestrictEquiv Fq Q'₀
  have hQ'₀_Fq_C : Q'₀_Fq.restrict Fq C = P := by
    dsimp [Q'₀_Fq, placeRestrictEquiv]; rw [TauCeti.Place.restrict_restrict, hQ'₀_C]
  let φ_C' : E' ≃ₐ[C] E' :=
    (resGalEquiv.symm (placeFrob hC hE hunram P)).restrictScalars C * (τ_E ^ d).restrictScalars C
  have hφ_local : localFrob hC hE'_Fq hunram_C_E' Q'₀_Fq = φ_C' := by
    let ψ := localFrob hC hE'_Fq hunram_C_E' Q'₀_Fq
    let Q_E := Q'₀_Fq.restrict Fq E
    have hQE_C : Q_E.restrict Fq C = P := by dsimp [Q_E]; rwa [TauCeti.Place.restrict_restrict]
    let ψ_E : E ≃ₐ[C] E := restrictToSubfieldHom C E E' ψ
    have hψ_E_apply (e : E) : algebraMap E E' (ψ_E e) = ψ (algebraMap E E' e) :=
      algebraMap_restrictToSubfieldHom (K := C) (F := E) (L := E') ψ e
    have hψ_E_mem : ψ_E ∈ Q_E.integers.decompositionSubgroup C := by
      rw [← TauCeti.Place.stabilizer_eq_decompositionSubgroup, MulAction.mem_stabilizer_iff]
      refine (TauCeti.Place.eq_of_integers_le fun x hx ↦ ?_).symm
      rw [TauCeti.Place.mem_integers_iff]
      conv_lhs => rw [← ψ_E.apply_symm_apply x]
      rw [TauCeti.Place.valuation_smul_apply, ← TauCeti.Place.mem_integers_iff]
      change ψ_E.symm x ∈ (Q'₀_Fq.restrict Fq E).integers
      rw [TauCeti.Place.mem_integers_restrict_iff Fq E Q'₀_Fq]
      have hψ_symm : algebraMap E E' (ψ_E.symm x) = ψ.symm (algebraMap E E' x) :=
        ψ.injective (by rw [ψ.apply_symm_apply, ← hψ_E_apply, ψ_E.apply_symm_apply])
      rw [hψ_symm]
      exact (TauCeti.Place.mem_integers_decompositionSubgroup_apply C Q'₀_Fq
        ⟨ψ, localFrob_mem_decompositionSubgroup hC hE'_Fq hunram_C_E' Q'₀_Fq⟩⁻¹).mpr
        ((TauCeti.Place.mem_integers_restrict_iff Fq E Q'₀_Fq x).mp hx)
    have hψ_E_eq : ψ_E = placeFrob hC hE hunram P := by
      rw [placeFrob_eq_localFrob hC hE hab hunram hQE_C]
      have he_E : Q_E.ramificationIdx C = 1 :=
        (ramificationIdx_eq_one_and_isSeparable_of_different_eq_zero hC hunram Q_E).1
      refine @congrArg _ _ ⟨ψ_E, hψ_E_mem⟩
        ⟨localFrob hC hE hunram Q_E, localFrob_mem_decompositionSubgroup hC hE hunram Q_E⟩ Subtype.val ?_
      apply (residueAutEquiv hC hE Q_E he_E).injective
      ext r
      obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective (R := Q_E.integers) r
      rw [residueAutEquiv_apply, residueAutEquiv_apply, residueAut_residue, residueAut_residue]
      have h_rhs : IsLocalRing.residue Q_E.integers
          ((⟨localFrob hC hE hunram Q_E, localFrob_mem_decompositionSubgroup hC hE hunram Q_E⟩ :
            Q_E.integers.decompositionSubgroup C) • x) =
          (IsLocalRing.residue Q_E.integers x) ^ Nat.card P.ResidueField := by
        rw [show (⟨localFrob hC hE hunram Q_E,
            localFrob_mem_decompositionSubgroup hC hE hunram Q_E⟩ :
            Q_E.integers.decompositionSubgroup C) • x =
          ⟨localFrob hC hE hunram Q_E x,
            (TauCeti.Place.mem_integers_decompositionSubgroup_apply C Q_E
              ⟨localFrob hC hE hunram Q_E,
                localFrob_mem_decompositionSubgroup hC hE hunram Q_E⟩).mpr x.2⟩ from Subtype.ext rfl,
          residue_localFrob hC hE hunram Q_E x, hQE_C]
      rw [h_rhs]
      let i_int : Q_E.integers →+* Q'₀_Fq.integers :=
        valSubringHom Q_E.integers Q'₀_Fq.integers (algebraMap E E')
          fun _ hz ↦ (TauCeti.Place.mem_integers_restrict_iff Fq E Q'₀_Fq _).mp hz
      have : IsLocalHom i_int :=
        isLocalHom_valSubring Q_E.integers Q'₀_Fq.integers (algebraMap E E') i_int (fun _ ↦ rfl)
          (TauCeti.Place.mem_integers_restrict_iff Fq E Q'₀_Fq)
      apply (IsLocalRing.ResidueField.map i_int).injective
      rw [map_pow, IsLocalRing.ResidueField.map_residue, IsLocalRing.ResidueField.map_residue]
      have h_eq := residue_localFrob hC hE'_Fq hunram_C_E' Q'₀_Fq
        ⟨algebraMap E E' x, (TauCeti.Place.mem_integers_restrict_iff Fq E Q'₀_Fq x).mp x.2⟩
      rw [hQ'₀_Fq_C] at h_eq
      change IsLocalRing.residue Q'₀_Fq.integers ⟨algebraMap E E' (ψ_E x), _⟩ =
        IsLocalRing.residue Q'₀_Fq.integers ⟨algebraMap E E' x, _⟩ ^ Nat.card P.ResidueField
      rw [← h_eq]
      exact congrArg (IsLocalRing.residue Q'₀_Fq.integers) (Subtype.ext (hψ_E_apply x))
    have hψ_k' (c : k') : ψ (algebraMap k' E' c) = algebraMap k' E' (c ^ (q ^ d)) := by
      let ψ_k : k' ≃ₐ[Fq] k' := restrictToSubfieldHom Fq k' E' (ψ.restrictScalars Fq)
      have hψk_apply : algebraMap k' E' (ψ_k c) = ψ (algebraMap k' E' c) :=
        algebraMap_restrictToSubfieldHom (K := Fq) (F := k') (L := E') (ψ.restrictScalars Fq) c
      rw [← hψk_apply]
      congr 1
      have hc_int : algebraMap k' E' c ∈ Q'₀_Fq.integers :=
        (TauCeti.Place.mem_integers_restrict_iff Fq E' Q'₀ _).mpr (Q'₀.algebraMap_mem_integers c)
      have hres_ψ := residue_localFrob hC hE'_Fq hunram_C_E' Q'₀_Fq ⟨_, hc_int⟩
      rw [hQ'₀_Fq_C, natCard_residueField hC P] at hres_ψ
      have hres_Q' := congrArg (placeResidueFieldEquiv Fq Q'₀).symm hres_ψ
      simp only [map_pow] at hres_Q'
      have heq_res (z : k') (hz : algebraMap k' E' z ∈ Q'₀_Fq.integers) :
          (placeResidueFieldEquiv Fq Q'₀).symm (IsLocalRing.residue Q'₀_Fq.integers ⟨_, hz⟩) =
            algebraMap k' Q'₀.ResidueField z := by
        apply (placeResidueFieldEquiv Fq Q'₀).injective
        rw [RingEquiv.apply_symm_apply]
        simp only [placeResidueFieldEquiv, valSubringEquiv, IsLocalRing.ResidueField.mapEquiv_apply]
        rfl
      have hmem_ψk : algebraMap k' E' (ψ_k c) ∈ Q'₀_Fq.integers := by
        rw [hψk_apply]
        exact (TauCeti.Place.mem_integers_decompositionSubgroup_apply C Q'₀_Fq
          ⟨ψ, localFrob_mem_decompositionSubgroup hC hE'_Fq hunram_C_E' Q'₀_Fq⟩).mpr hc_int
      have hL_match :
          IsLocalRing.residue Q'₀_Fq.integers ⟨ψ (algebraMap k' E' c), by rw [← hψk_apply]; exact hmem_ψk⟩ =
            IsLocalRing.residue Q'₀_Fq.integers ⟨algebraMap k' E' (ψ_k c), hmem_ψk⟩ :=
        congrArg (IsLocalRing.residue Q'₀_Fq.integers) (Subtype.ext hψk_apply.symm)
      rw [hL_match, heq_res (ψ_k c) hmem_ψk, heq_res c hc_int, ← map_pow] at hres_Q'
      exact (algebraMap k' Q'₀.ResidueField).injective hres_Q'
    ext z
    let L := algHomEqualizerField (K := E) ψ.toRingHom φ_C'.toRingHom fun e ↦ by
      change ψ (algebraMap E E' e) =
        (resGalEquiv.symm (placeFrob hC hE hunram P)) ((τ_E ^ d) (algebraMap E E' e))
      rw [AlgEquiv.commutes, ← hresGal_apply, MulEquiv.apply_symm_apply, ← hψ_E_apply e, hψ_E_eq]
    have hle : TauCeti.constantCompositum E k' E' ≤ L :=
      (TauCeti.constantCompositum_le_iff E k' E').mpr fun c ↦ by
        change ψ (algebraMap k' E' c) =
          (resGalEquiv.symm (placeFrob hC hE hunram P)) ((τ_E ^ d) (algebraMap k' E' c))
        rw [hψ_k' c, algEquiv_pow_apply τ_E, algEquiv_pow_algebraMap_eq τ_E.toRingEquiv q hτ_E d c,
          IsScalarTower.algebraMap_apply k' C' E', AlgEquiv.commutes]
    exact (hcompE' ▸ hle) IntermediateField.mem_top
  let σ_P := resGalEquiv.symm (placeFrob hC hE hunram P)
  have hφ_y' : φ_C' (y' : E') = algebraMap k' E' ((χ σ_P : k') ^ (q ^ d)) * (τ_E ^ d) (y' : E') := by
    have hcomm_d : σ_P.restrictScalars C * (τ_E ^ d).restrictScalars C =
        (τ_E ^ d).restrictScalars C * σ_P.restrictScalars C := by
      clear htel hw_tel_E'
      induction d with
      | zero => rfl
      | succ k ih =>
          rw [pow_succ, show (τ_E ^ k * τ_E).restrictScalars C =
              (τ_E ^ k).restrictScalars C * τ_E.restrictScalars C from rfl,
            ← mul_assoc, ih, mul_assoc, hτ_comm σ_P, ← mul_assoc]
    have hcomm_val : σ_P ((τ_E ^ d) (y' : E')) = (τ_E ^ d) (σ_P (y' : E')) :=
      congrArg (fun f ↦ f (y' : E')) hcomm_d
    change σ_P ((τ_E ^ d) (y' : E')) = _
    rw [hcomm_val, hy'_apply σ_P, map_mul, algEquiv_pow_apply τ_E,
      algEquiv_pow_algebraMap_eq τ_E.toRingEquiv q hτ_E d]
  have hy'_mem_Fq : (y' : E') ∈ Q'₀_Fq.integers :=
    (TauCeti.Place.mem_integers_restrict_iff Fq E' Q'₀ _).mpr (Q'₀.mem_integers_iff_ord_nonneg.mpr hQ'₀_ord_y'.ge)
  have hφ_mem_Fq : φ_C' (y' : E') ∈ Q'₀_Fq.integers := by
    rw [← hφ_local]
    exact (TauCeti.Place.mem_integers_decompositionSubgroup_apply C Q'₀_Fq
      ⟨localFrob hC hE'_Fq hunram_C_E' Q'₀_Fq,
        localFrob_mem_decompositionSubgroup hC hE'_Fq hunram_C_E' Q'₀_Fq⟩).mpr hy'_mem_Fq
  have hres_frob_Fq :
      IsLocalRing.residue Q'₀_Fq.integers ⟨φ_C' (y' : E'), hφ_mem_Fq⟩ =
        (IsLocalRing.residue Q'₀_Fq.integers ⟨(y' : E'), hy'_mem_Fq⟩) ^ (q ^ d) := by
    have hraw := residue_localFrob hC hE'_Fq hunram_C_E' Q'₀_Fq ⟨_, hy'_mem_Fq⟩
    rw [← natCard_residueField hC P, ← hQ'₀_Fq_C, ← hraw]
    congr 1; exact Subtype.ext (congrArg (fun g ↦ g (y' : E')) hφ_local.symm)
  have hres_Q' := congrArg (placeResidueFieldEquiv Fq Q'₀).symm hres_frob_Fq
  simp only [map_pow] at hres_Q'
  have h_eq_res (z : E') (hz : z ∈ Q'₀.integers) :
      (placeResidueFieldEquiv Fq Q'₀).symm
        (IsLocalRing.residue Q'₀_Fq.integers
          ⟨z, (TauCeti.Place.mem_integers_restrict_iff Fq E' Q'₀ z).mpr hz⟩) =
        IsLocalRing.residue Q'₀.integers ⟨z, hz⟩ := by
    apply (placeResidueFieldEquiv Fq Q'₀).injective
    rw [RingEquiv.apply_symm_apply]
    simp only [placeResidueFieldEquiv, valSubringEquiv, IsLocalRing.ResidueField.mapEquiv_apply,
      IsLocalRing.ResidueField.map_residue]
    rfl
  have hy'_mem_Q' : (y' : E') ∈ Q'₀.integers := Q'₀.mem_integers_iff_ord_nonneg.mpr hQ'₀_ord_y'.ge
  have hy'_res_ne : IsLocalRing.residue Q'₀.integers ⟨y', hy'_mem_Q'⟩ ≠ 0 := by
    rw [ne_eq, Q'₀.residue_eq_zero_iff_valuation_lt_one, Q'₀.valuation_eq_exp_neg_ord y'.ne_zero,
      hQ'₀_ord_y', neg_zero, WithZero.exp_zero]
    exact lt_irrefl _
  have hw_ord_tau (t' : ℕ) : P'₀_k.ord ((τ_C ^ t') (w : C')) = 0 := by
    rw [algEquiv_pow_apply τ_C, ← frobPlaceEquiv_symm_iterate_ord Fq τ_C.toRingEquiv hτC_const P'₀_k t']
    exact hw_unit_fib _ ((frobPlaceEquiv_symm_iterate_restrict Fq τ_C hτC_const P'₀_k t').trans hP'₀_k)
  have htel_mem_Q' : (τ_E ^ d) (y' : E') / (y' : E') ^ (q ^ d) ∈ Q'₀.integers := by
    rw [← hw_tel_E', ← TauCeti.Place.mem_integers_restrict_iff k' C' Q'₀, hQ'₀]
    exact prod_mem fun t _ ↦ pow_mem (P'₀_k.mem_integers_iff_ord_nonneg.mpr (hw_ord_tau t.1).ge) _
  have hτy'_mem_Q' : (τ_E ^ d) (y' : E') ∈ Q'₀.integers := by
    rw [show (τ_E ^ d) (y' : E') = ((τ_E ^ d) (y' : E') / (y' : E') ^ (q ^ d)) * (y' : E') ^ (q ^ d)
      from (div_mul_cancel₀ _ (pow_ne_zero _ y'.ne_zero)).symm]
    exact mul_mem htel_mem_Q' (pow_mem hy'_mem_Q' _)
  have htel_res_Q' :
      IsLocalRing.residue Q'₀.integers ⟨(τ_E ^ d) (y' : E') / (y' : E') ^ (q ^ d), htel_mem_Q'⟩ =
        algebraMap k' Q'₀.ResidueField ((χ σ_P : k')⁻¹ ^ (q ^ d)) := by
    have hmul_mem : algebraMap k' E' ((χ σ_P : k') ^ (q ^ d)) * (τ_E ^ d) (y' : E') ∈ Q'₀.integers :=
      mul_mem (Q'₀.algebraMap_mem_integers _) hτy'_mem_Q'
    have hres_lhs :
        (placeResidueFieldEquiv Fq Q'₀).symm (IsLocalRing.residue Q'₀_Fq.integers ⟨φ_C' (y' : E'), hφ_mem_Fq⟩) =
          algebraMap k' Q'₀.ResidueField ((χ σ_P : k') ^ (q ^ d)) *
            IsLocalRing.residue Q'₀.integers ⟨(τ_E ^ d) (y' : E'), hτy'_mem_Q'⟩ := by
      have h1 : (placeResidueFieldEquiv Fq Q'₀).symm (IsLocalRing.residue Q'₀_Fq.integers ⟨φ_C' (y' : E'), hφ_mem_Fq⟩) =
          IsLocalRing.residue Q'₀.integers ⟨_, hmul_mem⟩ := by
        rw [← h_eq_res _ hmul_mem]; congr 2; exact Subtype.ext hφ_y'
      rw [h1]
      exact (map_mul (IsLocalRing.residue Q'₀.integers) ⟨algebraMap k' E' ((χ σ_P : k') ^ (q ^ d)),
        Q'₀.algebraMap_mem_integers _⟩ ⟨(τ_E ^ d) (y' : E'), hτy'_mem_Q'⟩)
    rw [hres_lhs, h_eq_res y' hy'_mem_Q'] at hres_Q'
    have hres_mul_tel :
        IsLocalRing.residue Q'₀.integers ⟨(τ_E ^ d) (y' : E') / (y' : E') ^ (q ^ d), htel_mem_Q'⟩ *
          (IsLocalRing.residue Q'₀.integers ⟨y', hy'_mem_Q'⟩) ^ (q ^ d) =
        IsLocalRing.residue Q'₀.integers ⟨(τ_E ^ d) (y' : E'), hτy'_mem_Q'⟩ := by
      rw [← map_pow, ← map_mul]; congr 1; exact Subtype.ext (div_mul_cancel₀ _ (pow_ne_zero _ y'.ne_zero))
    apply mul_right_cancel₀ (pow_ne_zero (q ^ d) hy'_res_ne)
    rw [hres_mul_tel]
    apply mul_left_cancel₀ ((map_ne_zero (algebraMap k' Q'₀.ResidueField)).mpr (pow_ne_zero _ (χ σ_P).ne_zero))
    rw [hres_Q', ← mul_assoc, ← map_mul, ← mul_pow, mul_inv_cancel₀ (χ σ_P).ne_zero, one_pow, map_one, one_mul]
  have htel_P'₀ :
      (∏ t : Fin d,
        (residueUnit P'₀_k (Units.map (τ_C ^ t.1).toRingHom.toMonoidHom w) (by
          simpa using hw_ord_tau t.1) : P'₀_k.ResidueField) ^ (q ^ (d - 1 - t.1))) =
        algebraMap k' P'₀_k.ResidueField ((χ σ_P : k')⁻¹ ^ (q ^ d)) := by
    let j_int : P'₀_k.integers →+* Q'₀.integers :=
      valSubringHom P'₀_k.integers Q'₀.integers (algebraMap C' E')
        fun _ hz ↦ (TauCeti.Place.mem_integers_restrict_iff k' C' Q'₀ _).mp (by rwa [hQ'₀])
    have : IsLocalHom j_int :=
      isLocalHom_valSubring P'₀_k.integers Q'₀.integers (algebraMap C' E') j_int (fun _ ↦ rfl)
        (fun x ↦ by rw [← hQ'₀]; exact TauCeti.Place.mem_integers_restrict_iff k' C' Q'₀ x)
    let j_res : P'₀_k.ResidueField →+* Q'₀.ResidueField := IsLocalRing.ResidueField.map j_int
    apply j_res.injective
    rw [map_prod]
    have htel_mem_P'₀ : ∏ t : Fin d, (τ_C ^ t.1) (w : C') ^ (q ^ (d - 1 - t.1)) ∈ P'₀_k.integers := by
      rw [← hw_tel_E', ← TauCeti.Place.mem_integers_restrict_iff k' C' Q'₀, hQ'₀] at htel_mem_Q'
      exact htel_mem_Q'
    have hLHS_int :
        (∏ t : Fin d, j_res
          ((residueUnit P'₀_k (Units.map (τ_C ^ t.1).toRingHom.toMonoidHom w)
            (by simpa using hw_ord_tau t.1) : P'₀_k.ResidueField) ^ (q ^ (d - 1 - t.1)))) =
        j_res (IsLocalRing.residue P'₀_k.integers ⟨_, htel_mem_P'₀⟩) := by
      rw [← map_prod]; congr 1
      have hsub_prod : (⟨∏ t : Fin d, (τ_C ^ t.1) (w : C') ^ (q ^ (d - 1 - t.1)), htel_mem_P'₀⟩ : P'₀_k.integers) =
          ∏ t : Fin d, ⟨(τ_C ^ t.1) (w : C'), P'₀_k.mem_integers_iff_ord_nonneg.mpr
            (hw_ord_tau t.1).ge⟩ ^ (q ^ (d - 1 - t.1)) := Subtype.ext (by simp)
      rw [hsub_prod, map_prod]
      exact Finset.prod_congr rfl fun t _ ↦ by rw [map_pow, coe_residueUnit]; rfl
    rw [hLHS_int, IsLocalRing.ResidueField.map_residue]
    change IsLocalRing.residue Q'₀.integers
      (j_int ⟨∏ t : Fin d, (τ_C ^ t.1) (w : C') ^ (q ^ (d - 1 - t.1)), htel_mem_P'₀⟩) = _
    rw [show j_int ⟨∏ t : Fin d, (τ_C ^ t.1) (w : C') ^ (q ^ (d - 1 - t.1)), htel_mem_P'₀⟩ =
      ⟨(τ_E ^ d) (y' : E') / (y' : E') ^ (q ^ d), htel_mem_Q'⟩ from Subtype.ext hw_tel_E', htel_res_Q']
    rw [IsScalarTower.algebraMap_apply k' Q'₀.integers Q'₀.ResidueField,
      IsLocalRing.ResidueField.algebraMap_eq,
      IsScalarTower.algebraMap_apply k' P'₀_k.integers P'₀_k.ResidueField,
      IsLocalRing.ResidueField.algebraMap_eq, IsLocalRing.ResidueField.map_residue]
    refine congrArg (IsLocalRing.residue Q'₀.integers) (Subtype.ext ?_)
    change (algebraMap k' Q'₀.integers _ : E') = algebraMap C' E' (algebraMap k' P'₀_k.integers _ : C')
    rw [TauCeti.Place.coe_algebraMap_constants, TauCeti.Place.coe_algebraMap_constants,
      IsScalarTower.algebraMap_apply k' C' E']
  have hpow_eq :
      ((∏ P' : {P' : TauCeti.Place k' C' // P'.restrict Fq C = P},
          normResidueOrOne P'.1 w : k'ˣ) : k') ^ (q ^ (d - 1)) =
        ((χ σ_P : k')⁻¹ ^ q) ^ (q ^ (d - 1)) := by
    apply (algebraMap k' P'₀_k.ResidueField).injective
    dsimp only [q, d] at htel_P'₀ ⊢
    rw [map_pow, map_pow, htel]
    convert htel_P'₀ using 1
    rw [← map_pow, ← pow_mul, ← pow_succ', show P.degree - 1 + 1 = P.degree from by omega]
  have hinj_frob : Function.Injective (fun c : k' ↦ c ^ (q ^ (d - 1))) := fun a b hab' ↦
    (τ_k ^ (d - 1)).injective <| by
      simpa [algEquiv_pow_apply, algEquiv_pow_apply_eq τ_k.toRingEquiv q hτk_apply (d - 1)] using hab'
  dsimp only [q] at *
  exact Units.ext (hinj_frob (by simpa [Units.val_pow_eq_pow_val, Nat.card_eq_fintype_card] using hpow_eq))

omit [Finite Fq] [IsScalarTower Fq C E] [IsScalarTower Fq C E'] [FiniteDimensional C E'] in
private theorem constExt_resGal [FiniteDimensional C E] [IsGalois C E]
    [IsGalois C C'] [IsGalois E E']
    (hexC : IsIntegrallyClosedIn Fq C) (hexE : IsIntegrallyClosedIn Fq E)
    (hcompC : TauCeti.constantCompositum C k' C' = ⊤)
    (hcompE' : TauCeti.constantCompositum E k' E' = ⊤) :
    IsGalois C E' ∧ IsGalois C' E' ∧
    Module.finrank C' E' = Nat.card (E ≃ₐ[C] E) ∧
    ∃ resGalEquiv : (E' ≃ₐ[C'] E') ≃* (E ≃ₐ[C] E),
      ∀ (σ' : E' ≃ₐ[C'] E') (e : E),
        algebraMap E E' (resGalEquiv σ' e) = σ' (algebraMap E E' e) := by
  classical
  have : Algebra.IsSeparable C E' := Algebra.IsSeparable.trans C E E'
  have : Algebra.IsSeparable C' E' := Algebra.isSeparable_tower_top_of_isSeparable C C' E'
  let E_img : IntermediateField C E' := (IsScalarTower.toAlgHom C E E').fieldRange
  have : Normal C ↥E_img := Normal.of_algEquiv (AlgEquiv.ofInjectiveField (IsScalarTower.toAlgHom C E E'))
  let C'_img : IntermediateField C E' := (IsScalarTower.toAlgHom C C' E').fieldRange
  have : Normal C ↥C'_img := Normal.of_algEquiv (AlgEquiv.ofInjectiveField (IsScalarTower.toAlgHom C C' E'))
  have : Normal C E' := by
    have hsup : E_img ⊔ C'_img = ⊤ := eq_top_iff.mpr fun z _ ↦ by
      let L_E : IntermediateField E E' :=
        { carrier := ((E_img ⊔ C'_img : IntermediateField C E') : Set E')
          mul_mem' := fun ha hb ↦ (E_img ⊔ C'_img).mul_mem ha hb
          one_mem' := (E_img ⊔ C'_img).one_mem
          add_mem' := fun ha hb ↦ (E_img ⊔ C'_img).add_mem ha hb
          zero_mem' := (E_img ⊔ C'_img).zero_mem
          inv_mem' := fun _ ha ↦ (E_img ⊔ C'_img).inv_mem ha
          algebraMap_mem' := fun e ↦ le_sup_left (a := E_img) (b := C'_img) ⟨e, rfl⟩ }
      have hcomp_le : TauCeti.constantCompositum E k' E' ≤ L_E :=
        (TauCeti.constantCompositum_le_iff E k' E').mpr fun c ↦
          le_sup_right (a := E_img) (b := C'_img)
            ⟨algebraMap k' C' c, (IsScalarTower.algebraMap_apply k' C' E' c).symm⟩
      exact (hcompE' ▸ hcomp_le) IntermediateField.mem_top
    have : Normal C ↥(E_img ⊔ C'_img) := inferInstance
    exact Normal.of_algEquiv ((IntermediateField.equivOfEq hsup).trans IntermediateField.topEquiv)
  have : Normal C' E' := Normal.tower_top_of_normal C C' E'
  have hgalC' : IsGalois C' E' := ⟨⟩
  have hgalC : IsGalois C E' := ⟨⟩
  have hrkC : Module.finrank C C' = Module.finrank Fq k' := by
    rw [← IntermediateField.finrank_top' (F := C) (E := C'), ← hcompC,
      TauCeti.finrank_constantCompositum_eq_finrank_of_isSeparable C k' C' hexC]
  have hrkE : Module.finrank E E' = Module.finrank Fq k' := by
    rw [← IntermediateField.finrank_top' (F := E) (E := E'), ← hcompE',
      TauCeti.finrank_constantCompositum_eq_finrank_of_isSeparable E k' E' hexE]
  have hfin_C'_E' : Module.finrank C' E' = Nat.card (E ≃ₐ[C] E) := by
    have hmul1 := Module.finrank_mul_finrank C C' E'
    have hmul2 := Module.finrank_mul_finrank C E E'
    rw [hrkC] at hmul1; rw [hrkE, ← IsGalois.card_aut_eq_finrank C E] at hmul2
    exact mul_left_cancel₀ (Module.finrank_pos (R := Fq) (M := k')).ne' (hmul1.trans hmul2.symm |>.trans (mul_comm _ _))
  let resGalFun : (E' ≃ₐ[C'] E') →* (E ≃ₐ[C] E) :=
    { toFun := fun σ' ↦ restrictToSubfieldHom C E E' (σ'.restrictScalars C)
      map_one' := by simp [show (1 : E' ≃ₐ[C'] E').restrictScalars C = 1 from rfl]
      map_mul' := fun σ₁ σ₂ ↦ by
        simp [show (σ₁ * σ₂).restrictScalars C = σ₁.restrictScalars C * σ₂.restrictScalars C from rfl] }
  have hresGal_apply (σ' : E' ≃ₐ[C'] E') (x : E) : algebraMap E E' (resGalFun σ' x) = σ' (algebraMap E E' x) :=
    algebraMap_restrictToSubfieldHom (K := C) (F := E) (L := E') (σ'.restrictScalars C) x
  have hresGal_inj : Function.Injective resGalFun := fun σ₁ σ₂ h ↦ AlgEquiv.ext fun z ↦ by
    let L := algHomEqualizerField (K := E) σ₁.toRingHom σ₂.toRingHom fun e ↦ by
      change σ₁ (algebraMap E E' e) = σ₂ (algebraMap E E' e)
      rw [← hresGal_apply σ₁ e, ← hresGal_apply σ₂ e, h]
    have hle : TauCeti.constantCompositum E k' E' ≤ L :=
      (TauCeti.constantCompositum_le_iff E k' E').mpr fun c ↦ by
        change σ₁ (algebraMap k' E' c) = σ₂ (algebraMap k' E' c)
        rw [IsScalarTower.algebraMap_apply k' C' E', σ₁.commutes, σ₂.commutes]
    exact (hcompE' ▸ hle) IntermediateField.mem_top
  have hcard_galC' : Nat.card (E' ≃ₐ[C'] E') = Nat.card (E ≃ₐ[C] E) := by
    rw [IsGalois.card_aut_eq_finrank, hfin_C'_E']
  let resGalEquiv : (E' ≃ₐ[C'] E') ≃* (E ≃ₐ[C] E) :=
    MulEquiv.ofBijective resGalFun
      ((Fintype.bijective_iff_injective_and_card resGalFun).mpr ⟨hresGal_inj, by
        simp only [← Nat.card_eq_fintype_card, hcard_galC']⟩)
  exact ⟨hgalC, hgalC', hfin_C'_E', resGalEquiv, hresGal_apply⟩

private theorem kummer_weil_conclude [Finite k'] [Normal Fq k']
    [FiniteDimensional C E] [IsGalois C E] [IsGalois C E'] [IsGalois C' E']
    (hC : TauCeti.IsFunctionField Fq C) (hE : TauCeti.IsFunctionField Fq E)
    (hC_sub_Fq : TauCeti.IsFunctionField Fq C') (hE'_Fq : TauCeti.IsFunctionField Fq E')
    (hC_sub : TauCeti.IsFunctionField k' C') (hE' : TauCeti.IsFunctionField k' E')
    (hexC : IsIntegrallyClosedIn Fq C)
    (hcompC : TauCeti.constantCompositum C k' C' = ⊤)
    (hcompE' : TauCeti.constantCompositum E k' E' = ⊤)
    (he_E' : ∀ Q' : TauCeti.Place k' E', Q'.ramificationIdx C' = 1)
    {m : ℕ} (hm_pos : 0 < m)
    (hab : ∀ σ τ : E ≃ₐ[C] E, σ * τ = τ * σ)
    (hunram : TauCeti.Divisor.different Fq E hC = 0)
    (hunram_C_E' : TauCeti.Divisor.different Fq E' hC = 0)
    (resGalEquiv : (E' ≃ₐ[C'] E') ≃* (E ≃ₐ[C] E))
    (hresGal_apply : ∀ (σ' : E' ≃ₐ[C'] E') (e : E),
      algebraMap E E' (resGalEquiv σ' e) = σ' (algebraMap E E' e))
    (χ : (E' ≃ₐ[C'] E') →* k'ˣ) (hχ_inj : Function.Injective χ)
    (y : E'ˣ) (u : C'ˣ)
    (hy_pow : (y : E') ^ m = algebraMap C' E' (u : C'))
    (hy_apply : ∀ σ' : E' ≃ₐ[C'] E', σ' (y : E') = algebraMap k' E' (χ σ' : k') * (y : E'))
    (τ_E : E' ≃ₐ[E] E')
    (hτ_E : ∀ c : k', τ_E (algebraMap k' E' c) = algebraMap k' E' (c ^ Nat.card Fq))
    (τ_C : C' ≃ₐ[C] C')
    (hτC_val : ∀ x : C', algebraMap C' E' (τ_C x) = τ_E (algebraMap C' E' x))
    (hτC_const : ∀ c : k', τ_C (algebraMap k' C' c) = algebraMap k' C' (c ^ Nat.card Fq))
    (hτ_comm : ∀ σ' : E' ≃ₐ[C'] E',
      σ'.restrictScalars C * τ_E.restrictScalars C =
        τ_E.restrictScalars C * σ'.restrictScalars C)
    (f : Cˣ) :
    frobDiv hC hE hab hunram (TauCeti.Divisor.principal hC f) = 0 := by
  classical
  let q := Nat.card Fq
  let f_C' : C'ˣ := Units.map (algebraMap C C').toMonoidHom f
  let S_C' : Finset (TauCeti.Place k' C') := (TauCeti.Divisor.principal hC_sub f_C').support
  obtain ⟨w, y', hy'_apply, hy'_ord, hw_val, hdisj, hweil⟩ :=
    kummer_weil_setup (Fq := Fq) (C := C) (E := E) (k' := k') (C' := C') (E' := E')
      hC_sub hE' he_E' hm_pos χ y u hy_pow hy_apply τ_E hτ_E τ_C hτC_val hτC_const hτ_comm f
  let S_C : Finset (TauCeti.Place Fq C) := (TauCeti.Divisor.principal hC f).support
  have hS_C'_eq : S_C' = (TauCeti.Divisor.conorm k' C' (TauCeti.Divisor.principal hC f)).support := by
    dsimp [S_C', f_C']; rw [TauCeti.Divisor.conorm_principal k' C' hC hC_sub f]
  have hfin_fib (P : TauCeti.Place Fq C) : Finite {P' : TauCeti.Place k' C' // P'.restrict Fq C = P} :=
    Finite.of_equiv {R' : TauCeti.Place Fq C' // R'.restrict Fq C = P}
      { toFun := fun ⟨R', hR'⟩ ↦ ⟨(placeRestrictEquiv Fq (k' := k')).symm R', by
          rw [← TauCeti.Place.restrict_restrict (k₁ := Fq) (F₁ := C')]
          change (placeRestrictEquiv Fq ((placeRestrictEquiv Fq (k' := k')).symm R')).restrict Fq C = P
          rw [(placeRestrictEquiv Fq (k' := k')).apply_symm_apply, hR']⟩
        invFun := fun ⟨P', hP'⟩ ↦ ⟨placeRestrictEquiv Fq P', by
          dsimp [placeRestrictEquiv]; rw [TauCeti.Place.restrict_restrict, hP']⟩
        left_inv := fun ⟨R', _⟩ ↦ Subtype.ext ((placeRestrictEquiv Fq (k' := k')).apply_symm_apply R')
        right_inv := fun ⟨P', _⟩ ↦ Subtype.ext ((placeRestrictEquiv Fq (k' := k')).symm_apply_apply P') }
  let (P : TauCeti.Place Fq C) : Fintype {P' : TauCeti.Place k' C' // P'.restrict Fq C = P} :=
    @Fintype.ofFinite _ (hfin_fib P)
  have hLHS_group : divisorEval (TauCeti.Divisor.principal hC_sub f_C') w =
      ∏ P ∈ S_C, (∏ P' : {P' : TauCeti.Place k' C' // P'.restrict Fq C = P},
        normResidueOrOne P'.1 w) ^ (P.ord (f : C)) := by
    dsimp [divisorEval, Finsupp.prod]
    have hcoeff_f (P' : TauCeti.Place k' C') :
        (TauCeti.Divisor.principal hC_sub f_C').coeff P' = (P'.restrict Fq C).ord (f : C) := by
      rw [TauCeti.Divisor.coeff_principal]
      let R' := placeRestrictEquiv Fq P'
      have he_R : R'.ramificationIdx C = 1 := by
        have hmul := TauCeti.Place.ramificationIdx_restrict_mul (F₀ := C) (F₁ := C') (k₁ := Fq) P'
        change P'.ramificationIdx C = P'.ramificationIdx C' * R'.ramificationIdx C at hmul
        rw [TauCeti.Place.ramificationIdx_eq_one_of_constantCompositum_eq_top (k := Fq) hcompC P'] at hmul
        exact Nat.dvd_one.mp ⟨P'.ramificationIdx C', by rw [mul_comm, ← hmul]⟩
      rw [← placeRestrictEquiv_ord Fq P' (f_C' : C')]
      change R'.ord (algebraMap C C' (f : C)) = _
      rw [TauCeti.Place.ord_algebraMap_restrict Fq C R' (f : C), he_R,
        show R'.restrict Fq C = P'.restrict Fq C from TauCeti.Place.restrict_restrict (k₁ := Fq) (F₁ := C') P',
        Nat.cast_one, one_mul]
    rw [← Finset.prod_fiberwise_of_maps_to (g := fun P' : TauCeti.Place k' C' ↦ P'.restrict Fq C)
      fun P' hP' ↦ by change P' ∈ S_C' at hP'; rw [hS_C'_eq, TauCeti.Divisor.mem_support_conorm_iff] at hP'; exact hP']
    refine Finset.prod_congr rfl fun P hP ↦ ?_
    have h_term : (∏ P' ∈ S_C'.filter (fun Q' ↦ Q'.restrict Fq C = P),
        normResidueOrOne P' w ^ (TauCeti.Divisor.principal hC_sub f_C') P') =
        (∏ P' ∈ S_C'.filter (fun Q' ↦ Q'.restrict Fq C = P), normResidueOrOne P' w) ^ (P.ord (f : C)) := by
      rw [← Finset.prod_zpow]
      exact Finset.prod_congr rfl fun P' hP' ↦ by
        have hcf := hcoeff_f P'
        change (TauCeti.Divisor.principal hC_sub f_C') P' = (P'.restrict Fq C).ord (f : C) at hcf
        rw [hcf, (Finset.mem_filter.mp hP').2]
    rw [h_term]
    congr 1
    let e_sub : {P' : TauCeti.Place k' C' // P'.restrict Fq C = P} ≃
        {P' // P' ∈ S_C'.filter (fun Q' ↦ Q'.restrict Fq C = P)} :=
      { toFun := fun ⟨P', hP'⟩ ↦ ⟨P', Finset.mem_filter.mpr
          ⟨by rw [hS_C'_eq, TauCeti.Divisor.mem_support_conorm_iff, hP']; exact hP, hP'⟩⟩
        invFun := fun ⟨P', hP'⟩ ↦ ⟨P', (Finset.mem_filter.mp hP').2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [← Finset.prod_coe_sort (S_C'.filter _)]
    exact (Fintype.prod_equiv e_sub _ _ fun _ ↦ rfl).symm
  rw [hLHS_group] at hweil
  have hprod_S : ∏ P ∈ S_C, (((χ (resGalEquiv.symm (placeFrob hC hE hunram P)))⁻¹ ^ q) ^ (P.ord (f : C))) = 1 := by
    rw [← hweil]
    exact Finset.prod_congr rfl fun P hP ↦ congrArg (· ^ P.ord (f : C))
      (kummer_weil_fibre_val (Fq := Fq) (C := C) (E := E) (k' := k') (C' := C') (E' := E')
        hC hE hC_sub_Fq hE'_Fq hC_sub hE' hexC hcompC hcompE' hab hunram hunram_C_E' resGalEquiv
        hresGal_apply χ τ_E hτ_E τ_C hτC_val hτC_const hτ_comm f w y' hy'_apply hy'_ord hw_val hdisj P hP).symm
  let g_div := Additive.toMul (frobDiv hC hE hab hunram (TauCeti.Divisor.principal hC f))
  let ψ_full : (E ≃ₐ[C] E) →* k'ˣ := χ.comp resGalEquiv.symm.toMonoidHom
  have hψ_inj : Function.Injective ψ_full := hχ_inj.comp resGalEquiv.symm.injective
  have hg_eval : ψ_full g_div = ∏ P ∈ S_C, ψ_full (placeFrob hC hE hunram P) ^ (P.ord (f : C)) := by
    let : CommGroup (E ≃ₐ[C] E) := ⟨hab⟩
    change ψ_full (Additive.toMul ((TauCeti.Divisor.principal hC f).sum fun P n ↦
      n • Additive.ofMul (placeFrob hC hE hunram P))) = _
    rw [Finsupp.sum]
    have hsum_toMul (s : Finset (TauCeti.Place Fq C)) (t : TauCeti.Place Fq C → Additive (E ≃ₐ[C] E)) :
        Additive.toMul (∑ P ∈ s, t P) = ∏ P ∈ s, Additive.toMul (t P) :=
      Finset.induction_on s (by simp) fun a s ha ih ↦ by rw [Finset.sum_insert ha, toMul_add, ih, Finset.prod_insert ha]
    rw [hsum_toMul, map_prod]
    refine Finset.prod_congr rfl fun P _ ↦ ?_
    change ψ_full (Additive.toMul ((TauCeti.Divisor.principal hC f).coeff P •
      Additive.ofMul (placeFrob hC hE hunram P))) = _
    rw [TauCeti.Divisor.coeff_principal, toMul_zsmul, map_zpow]; rfl
  have hψ_q : (ψ_full g_div) ^ q = 1 := by
    rw [← inv_eq_one, ← zpow_natCast, ← zpow_neg, hg_eval, ← Finset.prod_zpow, ← hprod_S]
    refine Finset.prod_congr rfl fun P _ ↦ ?_
    rw [← zpow_mul, ← zpow_natCast ((χ (resGalEquiv.symm (placeFrob hC hE hunram P)))⁻¹) q,
      ← zpow_mul, inv_zpow, ← zpow_neg, mul_comm (P.ord (f : C)), neg_mul]; rfl
  have hψ_one : ψ_full g_div = 1 := by
    let : Fintype Fq := Fintype.ofFinite Fq
    let τ_k : k' ≃ₐ[Fq] k' := _root_.FiniteField.frobeniusAlgEquivOfAlgebraic Fq k'
    apply Units.ext
    apply τ_k.injective
    simp only [τ_k, _root_.FiniteField.frobeniusAlgEquivOfAlgebraic_apply]
    simpa [q, Nat.card_eq_fintype_card, Units.val_pow_eq_pow_val] using congrArg Units.val hψ_q
  exact congrArg Additive.ofMul (hψ_inj (hψ_one.trans (map_one ψ_full).symm))

omit [Algebra Fq C'] [IsScalarTower Fq k' C'] [IsScalarTower Fq C C']
  [FiniteDimensional C C'] [FiniteDimensional E E'] in
private theorem constExt_unramified [FiniteDimensional C E] [Algebra.IsSeparable C E]
    [Algebra.IsSeparable C E'] [IsGalois E E']
    (hC : TauCeti.IsFunctionField Fq C) (_hexE : IsIntegrallyClosedIn Fq E)
    (hcompE' : TauCeti.constantCompositum E k' E' = ⊤)
    (hunram : TauCeti.Divisor.different Fq E hC = 0) :
    (∀ Q' : TauCeti.Place k' E', Q'.ramificationIdx C' = 1) ∧
      TauCeti.Divisor.different Fq E' hC = 0 := by
  have : Algebra.IsIntegral C' E' := Algebra.IsIntegral.of_finite C' E'
  have hQ_C_eq_one (Q' : TauCeti.Place k' E') : Q'.ramificationIdx C = 1 := by
    have h1 := TauCeti.Place.ramificationIdx_eq_one_of_constantCompositum_eq_top (k := Fq) hcompE' Q'
    have h2 := (ramificationIdx_eq_one_and_isSeparable_of_different_eq_zero hC hunram (Q'.restrict Fq E)).1
    rw [TauCeti.Place.ramificationIdx_restrict_mul (k₁ := Fq) (F₀ := C) (F₁ := E) Q', h1, h2, mul_one]
  refine ⟨fun Q' ↦ ?_, TauCeti.AlgebraicGeometry.WeilDivisor.ext fun Q_Fq ↦ ?_⟩
  · have hmul := TauCeti.Place.ramificationIdx_restrict_mul (k₁ := k') (F₀ := C) (F₁ := C') Q'
    rw [hQ_C_eq_one Q'] at hmul
    exact Nat.dvd_one.mp ⟨(Q'.restrict k' C').ramificationIdx C, hmul⟩
  · rw [TauCeti.Divisor.coeff_different, TauCeti.AlgebraicGeometry.WeilDivisor.coeff_zero]
    let Q' : TauCeti.Place k' E' := (placeRestrictEquiv Fq).symm Q_Fq
    have hQ_C : Q_Fq.ramificationIdx C = 1 := by
      have hmul := TauCeti.Place.ramificationIdx_restrict_mul (k₁ := Fq) (F₀ := C) (F₁ := E') Q'
      change Q'.ramificationIdx C = Q'.ramificationIdx E' * (placeRestrictEquiv Fq Q').ramificationIdx C at hmul
      rw [hQ_C_eq_one Q', (placeRestrictEquiv Fq).apply_symm_apply Q_Fq] at hmul
      exact Nat.dvd_one.mp ⟨Q'.ramificationIdx E', by rw [mul_comm, ← hmul]⟩
    have : Finite (Q_Fq.restrict Fq C).ResidueField := finite_residueField hC (Q_Fq.restrict Fq C)
    exact_mod_cast (TauCeti.Place.differentExponent_eq_zero_iff Fq C Q_Fq).mpr
      ((TauCeti.Place.ramificationIdx_eq_one_and_isSeparable_iff_isUnramifiedAt Fq C Q_Fq).mp
        ⟨hQ_C, inferInstance⟩)

omit [Algebra Fq C] [IsScalarTower Fq C E] [Algebra Fq C'] [IsScalarTower Fq k' C']
  [IsScalarTower Fq C C'] [IsScalarTower Fq C E'] [Algebra.IsSeparable Fq k']
  [FiniteDimensional C' E'] [FiniteDimensional C E'] [FiniteDimensional E E'] in
private theorem constExt_frobeniusLift_comm
    (hexE : IsIntegrallyClosedIn Fq E)
    (hcompC : TauCeti.constantCompositum C k' C' = ⊤)
    (hcompE' : TauCeti.constantCompositum E k' E' = ⊤)
    (resGalEquiv : (E' ≃ₐ[C'] E') ≃* (E ≃ₐ[C] E))
    (hresGal_apply : ∀ (σ' : E' ≃ₐ[C'] E') (e : E),
      algebraMap E E' (resGalEquiv σ' e) = σ' (algebraMap E E' e)) :
    ∃ (τ_E : E' ≃ₐ[E] E') (τ_C : C' ≃ₐ[C] C'),
      (∀ c : k', τ_E (algebraMap k' E' c) = algebraMap k' E' (c ^ Nat.card Fq)) ∧
      (∀ x : C', algebraMap C' E' (τ_C x) = τ_E (algebraMap C' E' x)) ∧
      (∀ c : k', τ_C (algebraMap k' C' c) = algebraMap k' C' (c ^ Nat.card Fq)) ∧
      (∀ σ' : E' ≃ₐ[C'] E',
        σ'.restrictScalars C * τ_E.restrictScalars C =
          τ_E.restrictScalars C * σ'.restrictScalars C) := by
  classical
  obtain ⟨τ_E, hτ_E⟩ := constExt_frobeniusLift (Fq := Fq) hexE hcompE'
  let C'_img : IntermediateField C E' := (IsScalarTower.toAlgHom C C' E').fieldRange
  let eC' : C' ≃ₐ[C] ↥C'_img := AlgEquiv.ofInjectiveField (IsScalarTower.toAlgHom C C' E')
  have hmem_C' (x : C') : τ_E (algebraMap C' E' x) ∈ C'_img := by
    let L : IntermediateField C C' :=
      { carrier := {w : C' | τ_E (algebraMap C' E' w) ∈ C'_img}
        mul_mem' := fun ha hb ↦ by simp only [Set.mem_ofPred_eq, map_mul] at ha hb ⊢; exact C'_img.mul_mem ha hb
        one_mem' := by simp
        add_mem' := fun ha hb ↦ by simp only [Set.mem_ofPred_eq, map_add] at ha hb ⊢; exact C'_img.add_mem ha hb
        zero_mem' := by simp
        inv_mem' := fun _ ha ↦ by simp only [Set.mem_ofPred_eq, map_inv₀] at ha ⊢; exact C'_img.inv_mem ha
        algebraMap_mem' := fun a ↦ by
          change τ_E (algebraMap C' E' (algebraMap C C' a)) ∈ C'_img
          rw [← IsScalarTower.algebraMap_apply C C' E', IsScalarTower.algebraMap_apply C E E',
            τ_E.commutes, ← IsScalarTower.algebraMap_apply C E E', IsScalarTower.algebraMap_apply C C' E']
          exact ⟨algebraMap C C' a, rfl⟩ }
    have hle : TauCeti.constantCompositum C k' C' ≤ L :=
      (TauCeti.constantCompositum_le_iff C k' C').mpr fun c ↦ by
        change τ_E (algebraMap C' E' (algebraMap k' C' c)) ∈ C'_img
        rw [← IsScalarTower.algebraMap_apply k' C' E', hτ_E c, IsScalarTower.algebraMap_apply k' C' E']
        exact ⟨algebraMap k' C' (c ^ Nat.card Fq), rfl⟩
    exact (hcompC ▸ hle) IntermediateField.mem_top
  let τ_C_hom : C' →ₐ[C] C' :=
    eC'.symm.toAlgHom.comp
      (((τ_E.toAlgHom.restrictScalars C).comp (IsScalarTower.toAlgHom C C' E')).codRestrict
        C'_img.toSubalgebra hmem_C')
  let τ_C : C' ≃ₐ[C] C' :=
    AlgEquiv.ofBijective τ_C_hom
      ⟨RingHom.injective τ_C_hom.toRingHom,
       (LinearMap.injective_iff_surjective (f := τ_C_hom.toLinearMap)).mp (RingHom.injective τ_C_hom.toRingHom)⟩
  have hτC_val (x : C') : algebraMap C' E' (τ_C x) = τ_E (algebraMap C' E' x) := by
    change (eC' (eC'.symm ⟨τ_E (algebraMap C' E' x), hmem_C' x⟩) : E') = _
    rw [eC'.apply_symm_apply]
  have hτC_const (c : k') : τ_C (algebraMap k' C' c) = algebraMap k' C' (c ^ Nat.card Fq) :=
    (algebraMap C' E').injective <| by
      rw [hτC_val, ← IsScalarTower.algebraMap_apply k' C' E', hτ_E c, ← IsScalarTower.algebraMap_apply k' C' E']
  have hτ_comm (σ' : E' ≃ₐ[C'] E') :
      σ'.restrictScalars C * τ_E.restrictScalars C = τ_E.restrictScalars C * σ'.restrictScalars C :=
    AlgEquiv.ext fun z ↦ by
      let L := algHomEqualizerField (K := E) (σ'.toRingHom.comp τ_E.toRingHom)
        (τ_E.toRingHom.comp σ'.toRingHom) fun e ↦ by
        change σ' (τ_E (algebraMap E E' e)) = τ_E (σ' (algebraMap E E' e))
        rw [τ_E.commutes, ← hresGal_apply σ' e, τ_E.commutes, hresGal_apply σ' e]
      have hle : TauCeti.constantCompositum E k' E' ≤ L :=
        (TauCeti.constantCompositum_le_iff E k' E').mpr fun c ↦ by
          change σ' (τ_E (algebraMap k' E' c)) = τ_E (σ' (algebraMap k' E' c))
          rw [hτ_E c, IsScalarTower.algebraMap_apply k' C' E' (c ^ Nat.card Fq), σ'.commutes,
            IsScalarTower.algebraMap_apply k' C' E' c, σ'.commutes,
            ← IsScalarTower.algebraMap_apply k' C' E', ← IsScalarTower.algebraMap_apply k' C' E', hτ_E c]
      exact (hcompE' ▸ hle) IntermediateField.mem_top
  exact ⟨τ_E, τ_C, hτ_E, hτC_val, hτC_const, hτ_comm⟩

end KummerTower

private theorem frobDiv_principal_eq_zero_of_coprime.{u_1, u_2, u_3}
    {Fq : Type u_1} {C : Type u_2} {E : Type u_3} [Field Fq] [Finite Fq] [Field C] [Field E]
    [Algebra Fq C] [Algebra Fq E] [Algebra C E] [IsScalarTower Fq C E]
    (hC : TauCeti.IsFunctionField Fq C) (hE : TauCeti.IsFunctionField Fq E)
    (hexE : IsIntegrallyClosedIn Fq E)
    [FiniteDimensional C E] [Algebra.IsSeparable C E] [IsGalois C E] [IsCyclic (E ≃ₐ[C] E)]
    (hab : ∀ σ τ : E ≃ₐ[C] E, σ * τ = τ * σ)
    (hunram : TauCeti.Divisor.different Fq E hC = 0)
    (hcop : Nat.Coprime (Nat.card (E ≃ₐ[C] E)) (ringChar Fq)) (f : Cˣ) :
    frobDiv hC hE hab hunram (TauCeti.Divisor.principal hC f) = 0 := by
  classical
  let m := Nat.card (E ≃ₐ[C] E)
  by_cases hm1 : m = 1
  · have : Subsingleton (E ≃ₐ[C] E) := (Nat.card_eq_one_iff_unique.mp hm1).1
    exact Subsingleton.elim _ 0
  have hm_pos : 0 < m := Nat.card_pos
  have hm_cast : (m : Fq) ≠ 0 := by
    have : Fact (ringChar Fq).Prime := ⟨CharP.char_is_prime Fq _⟩
    rw [ne_eq, CharP.cast_eq_zero_iff Fq (ringChar Fq) m]
    intro hdvd
    exact Nat.Prime.not_dvd_one Fact.out (hcop.gcd_eq_one ▸ Nat.dvd_gcd hdvd dvd_rfl)
  have hexC : IsIntegrallyClosedIn Fq C := isIntegrallyClosedIn_bot hexE
  have hp_sep : (X ^ m - 1 : Fq[X]).Separable :=
    Polynomial.separable_X_pow_sub_C (1 : Fq) hm_cast one_ne_zero
  obtain ⟨E'_sub, k'_sub, hfin_k', hk'_norm, hspl, _, hcompE_sub⟩ :=
    TauCeti.exists_finiteDimensional_normal_splits_constantCompositum_eq_top E (X ^ m - 1 : Fq[X])
  have : Finite k'_sub := Module.finite_of_finite Fq
  have : FiniteDimensional Fq ↥k'_sub := hfin_k'
  have : Normal Fq k'_sub := hk'_norm
  have : Algebra.IsSeparable Fq k'_sub := inferInstance
  have : FiniteDimensional E ↥E'_sub := TauCeti.finiteDimensional_of_constantCompositum_eq_top (k := Fq) hcompE_sub
  have : FiniteDimensional C ↥E'_sub := Module.Finite.trans (R := C) (A := E) (M := ↥E'_sub)
  have : IsScalarTower C E ↥E'_sub := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower Fq C ↥E'_sub := IsScalarTower.of_algebraMap_eq fun x ↦ by
    rw [IsScalarTower.algebraMap_apply Fq E ↥E'_sub, IsScalarTower.algebraMap_apply Fq C E,
      ← IsScalarTower.algebraMap_apply C E ↥E'_sub]
  have : IsScalarTower Fq E ↥E'_sub := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let C_sub : IntermediateField C ↥E'_sub := TauCeti.constantCompositum C k'_sub ↥E'_sub
  let : Algebra k'_sub ↥C_sub := TauCeti.constantCompositumAlgebra C k'_sub ↥E'_sub
  have : IsScalarTower k'_sub ↥C_sub ↥E'_sub := TauCeti.isScalarTower_constantCompositum C k'_sub ↥E'_sub
  have : IsScalarTower Fq k'_sub ↥C_sub := TauCeti.isScalarTower_base_constantCompositum Fq C k'_sub ↥E'_sub
  have hcompC : TauCeti.constantCompositum C k'_sub ↥C_sub = ⊤ := eq_top_iff.mpr fun x _ ↦ by
    have hle : C_sub ≤ (TauCeti.constantCompositum C k'_sub ↥C_sub).map C_sub.val :=
      (TauCeti.constantCompositum_le_iff C k'_sub ↥E'_sub).mpr fun c ↦
        ⟨algebraMap (↥k'_sub) (↥C_sub) c, TauCeti.algebraMap_mem_constantCompositum C k'_sub (↥C_sub) c,
          Subtype.ext rfl⟩
    obtain ⟨w, hw, hwx⟩ := hle x.2
    obtain rfl : w = x := Subtype.ext hwx
    exact hw
  have hC_sub_Fq : TauCeti.IsFunctionField Fq ↥C_sub := hC.finite_extension
  have hE'_Fq : TauCeti.IsFunctionField Fq ↥E'_sub := hE.finite_extension
  have hC_sub : TauCeti.IsFunctionField (↥k'_sub) ↥C_sub := hC_sub_Fq.of_isAlgebraic
  have hE' : TauCeti.IsFunctionField (↥k'_sub) ↥E'_sub := hE'_Fq.of_isAlgebraic
  have : FiniteDimensional C ↥C_sub := TauCeti.finiteDimensional_of_constantCompositum_eq_top (k := Fq) hcompC
  have : FiniteDimensional ↥C_sub ↥E'_sub := Module.Finite.of_restrictScalars_finite C ↥C_sub ↥E'_sub
  have : IsGalois C ↥C_sub := constExt_isGalois (Fq := Fq) hcompC
  have : IsGalois E ↥E'_sub := constExt_isGalois (Fq := Fq) hcompE_sub
  have : Algebra.IsSeparable C ↥E'_sub := Algebra.IsSeparable.trans C E ↥E'_sub
  have : Algebra.IsSeparable ↥C_sub ↥E'_sub := Algebra.isSeparable_tower_top_of_isSeparable C ↥C_sub ↥E'_sub
  obtain ⟨hgalC, hgalC', hfin_C'_E', resGalEquiv, hresGal_apply⟩ :=
    constExt_resGal (Fq := Fq) (C := C) (E := E) (k' := ↥k'_sub)
      (C' := ↥C_sub) (E' := ↥E'_sub) hexC hexE hcompC hcompE_sub
  have : IsGalois C ↥E'_sub := hgalC
  have : IsGalois ↥C_sub ↥E'_sub := hgalC'
  have hcard_galC' : Nat.card (↥E'_sub ≃ₐ[↥C_sub] ↥E'_sub) = m := by
    rw [IsGalois.card_aut_eq_finrank, hfin_C'_E']
  have : IsCyclic (↥E'_sub ≃ₐ[↥C_sub] ↥E'_sub) :=
    isCyclic_of_surjective resGalEquiv.symm resGalEquiv.symm.surjective
  obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot_of_splits_X_pow_sub_one hm_pos
    (by simpa [Polynomial.map_sub, Polynomial.map_pow] using
      Polynomial.Separable.map (f := algebraMap Fq (↥k'_sub)) hp_sep)
    (by simpa [Polynomial.map_sub, Polynomial.map_pow] using hspl)
  obtain ⟨χ, y, u, hχ_inj, hy_pow, hy_apply⟩ :=
    isCyclic_kummer_cocycle (k' := ↥k'_sub) (K := ↥C_sub) (L := ↥E'_sub)
      (by rwa [hcard_galC'])
  rw [hcard_galC'] at hy_pow
  obtain ⟨he_E', hunram_C_E'⟩ := constExt_unramified (Fq := Fq) (C := C) (E := E)
    (k' := ↥k'_sub) (C' := ↥C_sub) (E' := ↥E'_sub) hC hexE hcompE_sub hunram
  obtain ⟨τ_E, τ_C, hτ_E, hτC_val, hτC_const, hτ_comm⟩ :=
    constExt_frobeniusLift_comm (Fq := Fq) (C := C) (E := E) (k' := ↥k'_sub)
      (C' := ↥C_sub) (E' := ↥E'_sub) hexE hcompC hcompE_sub resGalEquiv hresGal_apply
  exact kummer_weil_conclude (Fq := Fq) (C := C) (E := E) (k' := ↥k'_sub)
    (C' := ↥C_sub) (E' := ↥E'_sub) hC hE hC_sub_Fq hE'_Fq hC_sub hE' hexC hcompC
    hcompE_sub he_E' hm_pos hab hunram hunram_C_E' resGalEquiv hresGal_apply χ hχ_inj
    y u hy_pow hy_apply τ_E hτ_E τ_C hτC_val hτC_const hτ_comm f

end KummerCase

section ArtinSchreierWittCase

private theorem galois_mem_range_of_invariant {K L : Type*} [Field K] [Field L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L] {x : L}
    (h : ∀ σ : L ≃ₐ[K] L, σ x = x) : x ∈ (algebraMap K L).range := by
  have hx : x ∈ (⊥ : IntermediateField K L) := by
    rw [← OrderIso.map_bot IsGalois.intermediateFieldEquivSubgroup.symm]
    intro ⟨σ, _⟩; exact h σ
  exact IntermediateField.mem_bot.mp hx

private theorem charP_valuationSubring {F : Type*} [Field F] (O : ValuationSubring F)
    (p : ℕ) [CharP F p] : CharP O p :=
  ⟨fun n ↦ by
    rw [← Subtype.coe_inj]
    change O.subtype (n : O) = O.subtype (0 : O) ↔ p ∣ n
    rw [map_natCast, map_zero, CharP.cast_eq_zero_iff F p n]⟩

private theorem algebraMap_zmod_castHom_eq_natCast {Fq R : Type*} [Field Fq] [Semiring R]
    [Algebra Fq R] {p : ℕ} [NeZero p] [CharP Fq p] (m : ZMod p) :
    algebraMap Fq R (ZMod.castHom (dvd_refl p) Fq m) = ((m.val : ℕ) : R) := by
  conv_lhs => rw [← ZMod.natCast_zmod_val m, map_natCast, map_natCast]

private theorem mem_integers_of_pow_sub_self_mem {p : ℕ} (hp : 1 < p) {k F : Type*}
    [Field k] [Field F] [Algebra k F] (P : TauCeti.Place k F) {x : F}
    (hx : x ^ p - x ∈ P.integers) : x ∈ P.integers := by
  by_contra hnot
  have hv_gt : 1 < P.valuation x := by rwa [← not_le, ← P.mem_integers_iff]
  have hxp_gt : P.valuation x < P.valuation (x ^ p) := by
    rw [Valuation.map_pow]; exact lt_self_pow₀ hv_gt hp
  have hmax : P.valuation (x ^ p) ≤ max (P.valuation (x ^ p - x)) (P.valuation x) := by
    conv_lhs => rw [show x ^ p = (x ^ p - x) + x from by abel]
    exact P.valuation.map_add _ _
  exact not_lt_of_ge hmax (max_lt ((P.mem_integers_iff.mp hx).trans_lt (hv_gt.trans hxp_gt)) hxp_gt)

private theorem finiteField_normal (K L : Type*) [Field K] [Field L] [Finite L]
    [Algebra K L] : Normal K L := by
  let : Fintype L := Fintype.ofFinite L
  exact Normal.of_isSplittingField (Polynomial.X ^ Fintype.card L - Polynomial.X : K[X])

section WittBasic

variable {p : ℕ} [Fact p.Prime]

private theorem wittVector_iterate_frobenius_sub {R : Type*} [CommRing R] (m : ℕ)
    (a b : WittVector p R) :
    (WittVector.frobenius^[m]) a - (WittVector.frobenius^[m]) b =
      (WittVector.frobenius^[m]) (a - b) := by
  induction m with
  | zero => simp
  | succ t ht => simp only [Function.iterate_succ_apply', ← ht, map_sub]

private theorem wittVector_sum_iterate_frobenius_sub {R : Type*} [CommRing R]
    (x : WittVector p R) (n : ℕ) :
    ∑ i ∈ Finset.range n, (WittVector.frobenius^[i]) (WittVector.frobenius x - x) =
      (WittVector.frobenius^[n]) x - x := by
  induction n with
  | zero => simp
  | succ k ih =>
      rw [Finset.sum_range_succ, ih, ← wittVector_iterate_frobenius_sub, Function.iterate_succ_apply]
      abel

private theorem wittVector_iterate_frobenius_sum {α R : Type*} [CommRing R]
    (k : ℕ) (t : Finset α) (g : α → WittVector p R) :
    (WittVector.frobenius^[k]) (∑ a ∈ t, g a) = ∑ a ∈ t, (WittVector.frobenius^[k]) (g a) := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Function.iterate_succ_apply', ih, map_sum]
      exact Finset.sum_congr rfl fun a _ ↦ (Function.iterate_succ_apply' _ _ _).symm

private theorem wittVector_iterate_frobenius_nsmul {R : Type*} [CommRing R]
    (k c : ℕ) (x : WittVector p R) :
    (WittVector.frobenius^[k]) (c • x) = c • (WittVector.frobenius^[k]) x := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', ih, map_nsmul, Function.iterate_succ_apply']

private theorem wittVector_iterate_verschiebung_add {R : Type*} [CommRing R]
    (m : ℕ) (a b : WittVector p R) :
    (WittVector.verschiebung^[m]) a + (WittVector.verschiebung^[m]) b =
      (WittVector.verschiebung^[m]) (a + b) := by
  induction m with
  | zero => simp
  | succ t ht => simp only [Function.iterate_succ_apply', ← ht, map_add]

private theorem wittVector_iterate_verschiebung_sub {R : Type*} [CommRing R]
    (m : ℕ) (a b : WittVector p R) :
    (WittVector.verschiebung^[m]) a - (WittVector.verschiebung^[m]) b =
      (WittVector.verschiebung^[m]) (a - b) := by
  induction m with
  | zero => simp
  | succ t ht => simp only [Function.iterate_succ_apply', ← ht, map_sub]

private theorem wittVector_map_iterate_verschiebung {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (m : ℕ) (w : WittVector p R) :
    WittVector.map f ((WittVector.verschiebung^[m]) w) =
      (WittVector.verschiebung^[m]) (WittVector.map f w) := by
  induction m with
  | zero => simp
  | succ t ht => simp only [Function.iterate_succ_apply', WittVector.map_verschiebung, ht]

private theorem wittVector_iterate_verschiebung_frobenius_comm {R : Type*} [CommRing R]
    [CharP R p] (k : ℕ) (b : WittVector p R) :
    WittVector.frobenius ((WittVector.verschiebung^[k]) b) =
      (WittVector.verschiebung^[k]) (WittVector.frobenius b) := by
  induction k with
  | zero => simp
  | succ m ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
      exact (WittVector.verschiebung_frobenius_comm ((WittVector.verschiebung^[m]) b)).symm

private theorem wittVector_map_frobenius_charP {R S : Type*} [CommRing R] [CommRing S]
    [CharP R p] [CharP S p] (f : R →+* S) (x : WittVector p R) :
    WittVector.map f (WittVector.frobenius x) = WittVector.frobenius (WittVector.map f x) := by
  ext j; simp [WittVector.coeff_frobenius_charP]

private theorem wittVector_map_iterate_frobenius_charP {R S : Type*} [CommRing R] [CommRing S]
    [CharP R p] [CharP S p] (f : R →+* S) (n : ℕ) (x : WittVector p R) :
    WittVector.map f ((WittVector.frobenius^[n]) x) =
      (WittVector.frobenius^[n]) (WittVector.map f x) := by
  induction n with
  | zero => simp
  | succ t ht => simp only [Function.iterate_succ_apply', wittVector_map_frobenius_charP, ht]

private theorem wittVector_iterate_frobenius_coeff_charP {R : Type*} [CommRing R] [CharP R p]
    (n m : ℕ) (x : WittVector p R) :
    ((WittVector.frobenius^[n]) x).coeff m = x.coeff m ^ (p ^ n) := by
  induction n with
  | zero => simp
  | succ t ht => rw [Function.iterate_succ_apply', WittVector.coeff_frobenius_charP, ht, pow_succ, pow_mul]

private theorem wittVector_truncate_init {R : Type*} [CommRing R] (r : ℕ) (x : WittVector p R) :
    WittVector.truncate r (WittVector.init r x) = WittVector.truncate r x := by
  ext ⟨n, hn⟩; simp [WittVector.init, WittVector.select]

private theorem wittVector_truncate_frobenius_init {R : Type*} [CommRing R] [CharP R p]
    (r : ℕ) (x : WittVector p R) :
    WittVector.truncate r (WittVector.frobenius (WittVector.init r x)) =
      WittVector.truncate r (WittVector.frobenius x) := by
  ext ⟨n, hn⟩; simp [WittVector.coeff_frobenius_charP, WittVector.init, WittVector.select, hn]

private theorem wittVector_truncate_map_injective {R S : Type*} [CommRing R] [CommRing S]
    {f : R →+* S} (hf : Function.Injective f) (r : ℕ) {x y : WittVector p R}
    (h : WittVector.truncate r (WittVector.map f x) = WittVector.truncate r (WittVector.map f y)) :
    WittVector.truncate r x = WittVector.truncate r y :=
  TruncatedWittVector.ext fun i ↦ hf <| by
    simpa [WittVector.coeff_truncate, WittVector.map_coeff] using
      congrArg (fun z : TruncatedWittVector p r S ↦ z.coeff i) h

private theorem wittVector_coeff_eq_of_truncate_eq {r : ℕ} {R : Type*} [CommRing R]
    {a b : WittVector p R} (h : WittVector.truncate r a = WittVector.truncate r b)
    {i : ℕ} (hi : i < r) : a.coeff i = b.coeff i := by
  simpa [WittVector.coeff_truncate] using
    congrArg (fun z : TruncatedWittVector p r R ↦ z.coeff ⟨i, hi⟩) h

private theorem wittVector_coeff_eq_of_sub_eq_zero {R : Type*} [CommRing R] {r : ℕ}
    {a b : WittVector p R} (h : ∀ i < r, (a - b).coeff i = 0) :
    ∀ i < r, a.coeff i = b.coeff i := fun i hi ↦
  wittVector_coeff_eq_of_truncate_eq (sub_eq_zero.mp <|
    TruncatedWittVector.ext fun ⟨k, hk⟩ ↦ by
      rw [← map_sub, WittVector.coeff_truncate, h k hk]; simp) hi

private theorem wittVector_truncate_iterate_frobenius {R : Type*} [CommRing R] [CharP R p]
    (r t : ℕ) {x y : WittVector p R} (h : WittVector.truncate r x = WittVector.truncate r y) :
    WittVector.truncate r ((WittVector.frobenius^[t]) x) =
      WittVector.truncate r ((WittVector.frobenius^[t]) y) := by
  induction t with
  | zero => simpa using h
  | succ m ih =>
      simp only [Function.iterate_succ_apply']
      ext ⟨k, hk⟩
      simp only [WittVector.coeff_truncate, WittVector.coeff_frobenius_charP,
        wittVector_coeff_eq_of_truncate_eq ih hk]

private theorem wittVector_eq_iterate_verschiebung {R : Type*} [CommRing R]
    (k : ℕ) (x : WittVector p R) (hx : ∀ i < k, x.coeff i = 0) :
    ∃ b : WittVector p R, x = (WittVector.verschiebung^[k]) b ∧ b.coeff 0 = x.coeff k := by
  refine ⟨WittVector.mk p fun n ↦ x.coeff (n + k), ?_, by simp⟩
  ext m
  by_cases hm : m < k
  · rw [hx m hm, WittVector.iterate_verschiebung_coeff_eq_zero _ hm]
  · have hm_eq : m - k + k = m := Nat.sub_add_cancel (Nat.le_of_not_lt hm)
    conv_rhs => rw [← hm_eq, WittVector.iterate_verschiebung_coeff]
    simp [hm_eq]

private theorem wittVector_coeff_add_iterate_verschiebung {R : Type*} [CommRing R]
    (x y : WittVector p R) (k : ℕ) :
    (∀ i < k, (x + (WittVector.verschiebung^[k]) y).coeff i = x.coeff i) ∧
      (x + (WittVector.verschiebung^[k]) y).coeff k = x.coeff k + y.coeff 0 := by
  have htail : WittVector.tail k x =
      (WittVector.verschiebung^[k]) (WittVector.mk p fun j ↦ x.coeff (j + k)) := by
    ext m
    by_cases hm : m < k
    · simp [WittVector.tail, WittVector.select, not_le.mpr hm, WittVector.iterate_verschiebung_coeff_eq_zero _ hm]
    · have hm_eq : m - k + k = m := Nat.sub_add_cancel (Nat.le_of_not_lt hm)
      conv_rhs => rw [← hm_eq, WittVector.iterate_verschiebung_coeff]
      simp [WittVector.tail, WittVector.select, Nat.le_of_not_lt hm, hm_eq]
  have htail_add : WittVector.tail k x + (WittVector.verschiebung^[k]) y =
      (WittVector.verschiebung^[k]) (WittVector.mk p (fun j ↦ x.coeff (j + k)) + y) := by
    rw [htail, wittVector_iterate_verschiebung_add]
  have hdisj (n : ℕ) : (WittVector.init k x).coeff n = 0 ∨
      (WittVector.tail k x + (WittVector.verschiebung^[k]) y).coeff n = 0 := by
    by_cases hn : n < k
    · right; rw [htail_add]; exact WittVector.iterate_verschiebung_coeff_eq_zero _ hn
    · left; simp [WittVector.init, WittVector.select, hn]
  have hsplit : x + (WittVector.verschiebung^[k]) y =
      WittVector.init k x + (WittVector.tail k x + (WittVector.verschiebung^[k]) y) := by
    rw [← add_assoc, WittVector.init_add_tail]
  constructor
  · intro i hi
    rw [hsplit, WittVector.coeff_add_of_disjoint i _ _ hdisj, htail_add,
      WittVector.iterate_verschiebung_coeff_eq_zero _ hi, add_zero]
    simp [WittVector.init, WittVector.select, hi]
  · have hkk : ((WittVector.verschiebung^[k]) (WittVector.mk p (fun j ↦ x.coeff (j + k)) + y)).coeff k =
        (WittVector.mk p (fun j ↦ x.coeff (j + k)) + y).coeff 0 := by
      simpa using WittVector.iterate_verschiebung_coeff (WittVector.mk p (fun j ↦ x.coeff (j + k)) + y) k 0
    rw [hsplit, WittVector.coeff_add_of_disjoint k _ _ hdisj, htail_add, hkk, WittVector.add_coeff_zero]
    simp [WittVector.init, WittVector.select]

private theorem wittVector_coeff_sub_iterate_verschiebung {R : Type*} [CommRing R]
    (x y : WittVector p R) (k : ℕ) :
    (∀ i < k, (x - (WittVector.verschiebung^[k]) y).coeff i = x.coeff i) ∧
      (x - (WittVector.verschiebung^[k]) y).coeff k = x.coeff k - y.coeff 0 := by
  have hneg : -(WittVector.verschiebung^[k]) y = (WittVector.verschiebung^[k]) (-y) := by
    induction k with
    | zero => simp
    | succ t ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih, map_neg]
  rw [sub_eq_add_neg, hneg]
  have h := wittVector_coeff_add_iterate_verschiebung x (-y) k
  refine ⟨h.1, ?_⟩
  have h0 : y.coeff 0 + (-y).coeff 0 = 0 := by
    rw [← WittVector.add_coeff_zero, add_neg_cancel, WittVector.zero_coeff]
  rw [h.2, eq_neg_of_add_eq_zero_right h0, sub_eq_add_neg]

private theorem wittVector_single_frob_sub_coeff_zero {R : Type*} [CommRing R] [CharP R p] (x : R) :
    (WittVector.frobenius (WittVector.mk p fun j ↦ if j = 0 then x else 0) -
      WittVector.mk p fun j ↦ if j = 0 then x else 0).coeff 0 = x ^ p - x := by
  have h := (wittVector_coeff_sub_iterate_verschiebung
    (WittVector.frobenius (WittVector.mk p fun j ↦ if j = 0 then x else 0))
    (WittVector.mk p fun j ↦ if j = 0 then x else 0) 0).2
  simpa [WittVector.coeff_frobenius_charP] using h

private def wittSubringLift {F : Type*} [Field F] (O : ValuationSubring F) (n : ℕ)
    (w : WittVector p F) (hw : ∀ j < n, w.coeff j ∈ O) : WittVector p O :=
  WittVector.mk p fun j ↦ if hj : j < n then ⟨w.coeff j, hw j hj⟩ else 0

private theorem wittSubringLift_map {F : Type*} [Field F] (O : ValuationSubring F) (n : ℕ)
    (w : WittVector p F) (hw : ∀ j < n, w.coeff j ∈ O) :
    WittVector.map O.subtype (wittSubringLift O n w hw) = WittVector.init n w := by
  ext j; dsimp [wittSubringLift, WittVector.init, WittVector.select]; split_ifs <;> rfl

private theorem wittSubringLift_truncate {F : Type*} [Field F] (O : ValuationSubring F) (n : ℕ)
    (w : WittVector p F) (hw : ∀ j < n, w.coeff j ∈ O) :
    WittVector.truncate n (WittVector.map O.subtype (wittSubringLift O n w hw)) =
      WittVector.truncate n w := by
  rw [wittSubringLift_map, wittVector_truncate_init]

private theorem wittSubringLift_truncate_frobenius_sub {F : Type*} [Field F] [CharP F p]
    (O : ValuationSubring F) (n : ℕ) (w : WittVector p F) (hw : ∀ j < n, w.coeff j ∈ O) :
    WittVector.truncate n (WittVector.map O.subtype
        (WittVector.frobenius (wittSubringLift O n w hw) - wittSubringLift O n w hw)) =
      WittVector.truncate n (WittVector.frobenius w - w) := by
  have : CharP O p := charP_valuationSubring O p
  rw [map_sub, wittVector_map_frobenius_charP, wittSubringLift_map,
    map_sub (WittVector.truncate n), wittVector_truncate_frobenius_init, wittVector_truncate_init,
    ← map_sub (WittVector.truncate n)]

private theorem wittVector_sum_frobenius_sub_eq_zero {R : Type*} [Field R] [CharP R p]
    [Finite R] {n : ℕ} (hcard : Nat.card R = p ^ n) (x : WittVector p R) :
    ∑ j ∈ Finset.range n, (WittVector.frobenius^[j]) (WittVector.frobenius x - x) = 0 := by
  let := Fintype.ofFinite R
  rw [wittVector_sum_iterate_frobenius_sub, sub_eq_zero]
  ext m
  rw [wittVector_iterate_frobenius_coeff_charP, ← hcard, Nat.card_eq_fintype_card, FiniteField.pow_card]

private theorem wittVector_coeff_mem_of_frobenius_sub_mem {k F : Type*}
    [Field k] [Field F] [Algebra k F] [CharP F p] (P : TauCeti.Place k F)
    (w : WittVector p F) (r : ℕ)
    (hw : ∀ i < r, (WittVector.frobenius w - w).coeff i ∈ P.integers) :
    ∀ i < r, w.coeff i ∈ P.integers := by
  have : CharP P.integers p := charP_valuationSubring P.integers p
  intro i hi
  induction i using Nat.strong_induction_on with
  | _ n ih =>
      have hn_lt : ∀ j < n, w.coeff j ∈ P.integers := fun j hj ↦ ih j hj (hj.trans hi)
      let z_O := wittSubringLift P.integers n w hn_lt
      have hdiff : WittVector.frobenius (WittVector.tail n w) - WittVector.tail n w =
          (WittVector.frobenius w - w) -
            (WittVector.frobenius (WittVector.init n w) - WittVector.init n w) := by
        conv_rhs =>
          lhs
          rw [show w = WittVector.init n w + WittVector.tail n w from (WittVector.init_add_tail w n).symm,
            map_add]
        abel
      have hinit_frob : WittVector.frobenius (WittVector.init n w) - WittVector.init n w =
          WittVector.map P.integers.subtype (WittVector.frobenius z_O - z_O) := by
        rw [map_sub, ← wittSubringLift_map P.integers n w hn_lt, wittVector_map_frobenius_charP]
      obtain ⟨bt, hbt, hbt0⟩ :=
        wittVector_eq_iterate_verschiebung n (WittVector.tail n w) fun m hm ↦ by
          simp [WittVector.tail, WittVector.select, not_le.mpr hm]
      have hd_eq : WittVector.frobenius w - w =
          (WittVector.frobenius (WittVector.init n w) - WittVector.init n w) +
            (WittVector.verschiebung^[n]) (WittVector.frobenius bt - bt) := by
        rw [← wittVector_iterate_verschiebung_sub, ← wittVector_iterate_verschiebung_frobenius_comm, ← hbt, hdiff]; abel
      have hck := (wittVector_coeff_add_iterate_verschiebung
        (WittVector.frobenius (WittVector.init n w) - WittVector.init n w)
        (WittVector.frobenius bt - bt) n).2
      rw [← hd_eq] at hck
      have hbt_sub0 : (WittVector.frobenius bt - bt).coeff 0 = w.coeff n ^ p - w.coeff n := by
        have h0 := (wittVector_coeff_sub_iterate_verschiebung (WittVector.frobenius bt) bt 0).2
        simp only [Function.iterate_zero_apply] at h0
        rw [h0, WittVector.coeff_frobenius_charP, hbt0]
        simp [WittVector.tail, WittVector.select]
      rw [hbt_sub0] at hck
      have hsub_mem : w.coeff n ^ p - w.coeff n ∈ P.integers := by
        rw [show w.coeff n ^ p - w.coeff n = (WittVector.frobenius w - w).coeff n -
          (WittVector.frobenius (WittVector.init n w) - WittVector.init n w).coeff n from by rw [hck]; abel,
          hinit_frob, WittVector.map_coeff]
        exact P.integers.sub_mem (hw n hi) ((WittVector.frobenius z_O - z_O).coeff n).2
      exact mem_integers_of_pow_sub_self_mem (Fact.out : p.Prime).one_lt P hsub_mem

end WittBasic

private theorem exists_wittVector_galois_generator
    {Fq C E : Type*} [Field Fq] [Field C] [Field E]
    [Algebra Fq C] [Algebra Fq E] [Algebra C E] [IsScalarTower Fq C E]
    [FiniteDimensional C E] [IsGalois C E] [IsCyclic (E ≃ₐ[C] E)]
    {p r : ℕ} [Fact p.Prime] [CharP Fq p]
    (hcard : Nat.card (E ≃ₐ[C] E) = p ^ r) :
    ∃ (c₀ : (E ≃ₐ[C] E) → TruncatedWittVector p r (ZMod p))
      (y : WittVector p E) (u : WittVector p C),
      (∀ σ τ : E ≃ₐ[C] E, c₀ (σ * τ) = c₀ σ + c₀ τ) ∧
      Function.Injective c₀ ∧
      (∀ (σ : E ≃ₐ[C] E) (i : Fin r),
        (WittVector.map σ.toRingHom y - y).coeff i.1 =
          algebraMap Fq E (ZMod.castHom (dvd_refl p) Fq ((c₀ σ).coeff i))) ∧
      (∀ i : Fin r,
        (WittVector.frobenius y - y).coeff i.1 = algebraMap C E (u.coeff i.1)) := by
  classical
  have : CharP C p := charP_of_injective_algebraMap (algebraMap Fq C).injective p
  have : CharP E p := charP_of_injective_algebraMap (algebraMap Fq E).injective p
  obtain ⟨σ₀, hσ₀⟩ := IsCyclic.exists_generator (α := E ≃ₐ[C] E)
  have hord : orderOf σ₀ = p ^ r := by rw [orderOf_eq_card_of_forall_mem_zpowers hσ₀, hcard]
  have : NeZero (p ^ r) := ⟨pow_ne_zero r (Fact.out : p.Prime).ne_zero⟩
  have hmod (m : ℕ) : σ₀ ^ (m % (p ^ r)) = σ₀ ^ m := by
    have hpow1 : σ₀ ^ (p ^ r) = 1 := by rw [← hord, pow_orderOf_eq_one]
    conv_rhs => rw [← Nat.div_add_mod m (p ^ r), pow_add, pow_mul, hpow1, one_pow, one_mul]
  let toGal : Multiplicative (ZMod (p ^ r)) →* (E ≃ₐ[C] E) :=
    { toFun := fun a ↦ σ₀ ^ (Multiplicative.toAdd a).val
      map_one' := by simp
      map_mul' := fun a b ↦ by
        change σ₀ ^ (Multiplicative.toAdd a + Multiplicative.toAdd b).val = _
        rw [ZMod.val_add, hmod, pow_add] }
  have h_inj : Function.Injective toGal := fun a b hab ↦ by
    wlog hle : (Multiplicative.toAdd a).val ≤ (Multiplicative.toAdd b).val generalizing a b with H
    · exact (H b a hab.symm (le_of_not_ge hle)).symm
    have h1 : σ₀ ^ ((Multiplicative.toAdd b).val - (Multiplicative.toAdd a).val) = 1 :=
      mul_left_cancel (a := σ₀ ^ (Multiplicative.toAdd a).val)
        (by rw [← pow_add, Nat.add_sub_of_le hle, mul_one]; exact hab.symm)
    have hb_lt : (Multiplicative.toAdd b).val < p ^ r := ZMod.val_lt _
    have hlt : (Multiplicative.toAdd b).val - (Multiplicative.toAdd a).val < orderOf σ₀ := by
      rw [hord]; omega
    have hzero : (Multiplicative.toAdd b).val - (Multiplicative.toAdd a).val = 0 :=
      Nat.eq_zero_of_dvd_of_lt (orderOf_dvd_of_pow_eq_one h1) hlt
    exact Multiplicative.toAdd.injective (ZMod.val_injective _ (by omega))
  let : Fintype (E ≃ₐ[C] E) := Fintype.ofFinite _
  let eGal : Multiplicative (ZMod (p ^ r)) ≃* (E ≃ₐ[C] E) :=
    MulEquiv.ofBijective toGal ((Fintype.bijective_iff_injective_and_card toGal).mpr
      ⟨h_inj, by rw [Fintype.card_multiplicative, ZMod.card, ← Nat.card_eq_fintype_card, hcard]⟩)
  let c₀ : (E ≃ₐ[C] E) → TruncatedWittVector p r (ZMod p) := fun σ ↦
    TruncatedWittVector.zmodEquivTrunc p r (Multiplicative.toAdd (eGal.symm σ))
  have hc₀_add (σ τ : E ≃ₐ[C] E) : c₀ (σ * τ) = c₀ σ + c₀ τ := by simp [c₀, map_mul, toAdd_mul]
  have hc₀_inj : Function.Injective c₀ :=
    (TruncatedWittVector.zmodEquivTrunc p r).injective.comp
      (Multiplicative.toAdd.injective.comp eGal.symm.injective)
  let castE : ZMod p →+* E := (algebraMap Fq E).comp (ZMod.castHom (dvd_refl p) Fq)
  let cE : (E ≃ₐ[C] E) → WittVector p E := fun σ ↦ WittVector.map castE (TruncatedWittVector.out (c₀ σ))
  have hcE_fix (σ τ : E ≃ₐ[C] E) : WittVector.map σ.toRingHom (cE τ) = cE τ := by
    ext i; simp only [cE, WittVector.map_coeff]
    change σ (algebraMap Fq E _) = algebraMap Fq E _
    rw [IsScalarTower.algebraMap_apply Fq C E, σ.commutes]
  have hcE_trunc (σ τ : E ≃ₐ[C] E) :
      WittVector.truncate r (cE (σ * τ)) = WittVector.truncate r (cE σ + cE τ) := by
    have htr_out (x : TruncatedWittVector p r (ZMod p)) : WittVector.truncate r x.out = x :=
      TruncatedWittVector.ext fun j ↦ by rw [WittVector.coeff_truncate]; exact TruncatedWittVector.coeff_out x j
    have htr_z : WittVector.truncate r (c₀ (σ * τ)).out = WittVector.truncate r ((c₀ σ).out + (c₀ τ).out) := by
      rw [map_add, htr_out, htr_out, htr_out, hc₀_add]
    ext ⟨i, hi⟩
    simp only [cE, WittVector.coeff_truncate, ← map_add (WittVector.map castE), WittVector.map_coeff]
    exact congrArg castE (wittVector_coeff_eq_of_truncate_eq htr_z hi)
  have hbuild : ∀ k ≤ r, ∃ y : WittVector p E, ∀ σ : E ≃ₐ[C] E,
      ∀ i < k, (WittVector.map σ.toRingHom y - y).coeff i = (cE σ).coeff i := by
    intro k hk
    induction k with
    | zero => exact ⟨0, fun _ _ hi ↦ (Nat.not_lt_zero _ hi).elim⟩
    | succ k ih =>
        obtain ⟨y_k, hy_k⟩ := ih (Nat.le_of_succ_le hk)
        let Δ (σ : E ≃ₐ[C] E) : WittVector p E := cE σ - (WittVector.map σ.toRingHom y_k - y_k)
        have hΔ_lt (σ : E ≃ₐ[C] E) (j : ℕ) (hj : j < k) : (Δ σ).coeff j = 0 := by
          have htr : WittVector.truncate k (Δ σ) = WittVector.truncate k 0 := by
            rw [map_zero]
            dsimp [Δ]
            rw [map_sub (WittVector.truncate k), sub_eq_zero]
            exact TruncatedWittVector.ext fun ⟨m, hm⟩ ↦ by
              simp only [WittVector.coeff_truncate]; exact (hy_k σ m hm).symm
          simpa using wittVector_coeff_eq_of_truncate_eq htr hj
        let f_coc (σ : E ≃ₐ[C] E) : E := (Δ σ).coeff k
        have hf_coc (σ τ : E ≃ₐ[C] E) : f_coc (σ * τ) = σ (f_coc τ) + f_coc σ := by
          have htr_Δ : WittVector.truncate r (Δ (σ * τ)) =
              WittVector.truncate r (WittVector.map σ.toRingHom (Δ τ) + Δ σ) := by
            have h1 : WittVector.map (σ * τ).toRingHom y_k - y_k =
                WittVector.map σ.toRingHom (WittVector.map τ.toRingHom y_k - y_k) +
                  (WittVector.map σ.toRingHom y_k - y_k) := by
              have hmap : WittVector.map (σ * τ).toRingHom y_k =
                  WittVector.map σ.toRingHom (WittVector.map τ.toRingHom y_k) := by
                ext n; simp [AlgEquiv.mul_apply]
              rw [hmap, map_sub]; abel
            have htr_cE : WittVector.truncate r (cE (σ * τ)) =
                WittVector.truncate r (cE σ + WittVector.map σ.toRingHom (cE τ)) := by
              rw [hcE_trunc σ τ, hcE_fix σ τ, add_comm]
            have htr_cE' : WittVector.truncate r (cE (σ * τ)) =
                WittVector.truncate r (cE σ + WittVector.map (σ : E →+* E) (cE τ)) := htr_cE
            have h1' : WittVector.map ((σ * τ : E ≃ₐ[C] E) : E →+* E) y_k - y_k =
                WittVector.map (σ : E →+* E) (WittVector.map (τ : E →+* E) y_k - y_k) +
                  (WittVector.map (σ : E →+* E) y_k - y_k) := h1
            dsimp [Δ]
            rw [map_sub (WittVector.truncate r), htr_cE', h1']
            simp only [map_add, map_sub]; abel
          obtain ⟨bσ, hbσ, hbσ0⟩ := wittVector_eq_iterate_verschiebung k (Δ σ) (hΔ_lt σ)
          have hsum_k := (wittVector_coeff_add_iterate_verschiebung (WittVector.map σ.toRingHom (Δ τ)) bσ k).2
          rw [← hbσ, hbσ0] at hsum_k
          dsimp [f_coc]; rw [wittVector_coeff_eq_of_truncate_eq htr_Δ hk, hsum_k]; rfl
        obtain ⟨yk, hyk⟩ := additive_hilbert90 f_coc hf_coc
        let z_yk : WittVector p E := WittVector.mk p fun n ↦ if n = 0 then yk else 0
        refine ⟨y_k + (WittVector.verschiebung^[k]) z_yk, fun σ i hi ↦ ?_⟩
        have hstep : WittVector.map σ.toRingHom (y_k + (WittVector.verschiebung^[k]) z_yk) -
            (y_k + (WittVector.verschiebung^[k]) z_yk) =
            (WittVector.map σ.toRingHom y_k - y_k) +
              (WittVector.verschiebung^[k]) (WittVector.map σ.toRingHom z_yk - z_yk) := by
          rw [map_add, wittVector_map_iterate_verschiebung, ← wittVector_iterate_verschiebung_sub k]; abel
        rw [hstep]
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hik | hi_eq
        · rw [(wittVector_coeff_add_iterate_verschiebung _ _ k).1 i hik]; exact hy_k σ i hik
        · rw [hi_eq, (wittVector_coeff_add_iterate_verschiebung _ _ k).2]
          have hw0 : (WittVector.map σ.toRingHom z_yk - z_yk).coeff 0 = f_coc σ := by
            have h0 := (wittVector_coeff_sub_iterate_verschiebung (WittVector.map σ.toRingHom z_yk) z_yk 0).2
            simpa [z_yk] using h0.trans (hyk σ)
          obtain ⟨bσ, hbσ, hbσ0⟩ := wittVector_eq_iterate_verschiebung k (Δ σ) (hΔ_lt σ)
          have hadd_k := (wittVector_coeff_add_iterate_verschiebung (WittVector.map σ.toRingHom y_k - y_k) bσ k).2
          rw [← hbσ, hbσ0] at hadd_k
          rw [hw0, show f_coc σ = (Δ σ).coeff k from rfl, ← hadd_k, show (WittVector.map σ.toRingHom y_k - y_k) + Δ σ = cE σ from by dsimp [Δ]; abel]
  obtain ⟨y, hy⟩ := hbuild r le_rfl
  let u_E : WittVector p E := WittVector.frobenius y - y
  have hu_inv (i : ℕ) (hi : i < r) : u_E.coeff i ∈ (algebraMap C E).range :=
    galois_mem_range_of_invariant fun σ ↦ by
      change (WittVector.map σ.toRingHom u_E).coeff i = u_E.coeff i
      have hc_frob : WittVector.frobenius (cE σ) = cE σ := by
        ext j
        have hfz_j := congrArg (fun z : WittVector p (ZMod p) ↦ z.coeff j)
          (WittVector.frobenius_zmodp (p := p) (TruncatedWittVector.out (c₀ σ)))
        rw [WittVector.coeff_frobenius_charP] at hfz_j
        simp only [cE, WittVector.coeff_frobenius_charP, WittVector.map_coeff, ← map_pow, hfz_j]
      have hty : WittVector.truncate r (WittVector.map σ.toRingHom y) = WittVector.truncate r (y + cE σ) := by
        rw [← sub_eq_zero, ← map_sub (WittVector.truncate r),
          show WittVector.map σ.toRingHom y - (y + cE σ) = (WittVector.map σ.toRingHom y - y) - cE σ from by abel,
          map_sub (WittVector.truncate r), sub_eq_zero]
        ext ⟨m, hm⟩
        simp only [WittVector.coeff_truncate]
        exact hy σ m hm
      have htf : WittVector.truncate r (WittVector.frobenius (WittVector.map σ.toRingHom y)) =
          WittVector.truncate r (WittVector.frobenius (y + cE σ)) :=
        TruncatedWittVector.ext fun ⟨m, hm⟩ ↦ by
          simp only [WittVector.coeff_truncate, WittVector.coeff_frobenius_charP,
            wittVector_coeff_eq_of_truncate_eq hty hm]
      have htr_u : WittVector.truncate r (WittVector.map σ.toRingHom u_E) = WittVector.truncate r u_E := by
        dsimp [u_E]
        rw [map_sub, wittVector_map_frobenius_charP, map_sub (WittVector.truncate r)]
        change WittVector.truncate r (WittVector.frobenius (WittVector.map σ.toRingHom y)) -
          WittVector.truncate r (WittVector.map σ.toRingHom y) = _
        rw [htf, hty, ← map_sub (WittVector.truncate r), map_add (WittVector.frobenius (p := p)),
          hc_frob, add_sub_add_right_eq_sub]
      exact wittVector_coeff_eq_of_truncate_eq htr_u hi
  let u : WittVector p C := WittVector.mk p fun i ↦ if hi : i < r then (hu_inv i hi).choose else 0
  refine ⟨c₀, y, u, hc₀_add, hc₀_inj,
    fun σ i ↦ by rw [hy σ i.1 i.2]; exact congrArg castE (TruncatedWittVector.coeff_out (c₀ σ) i),
    fun i ↦ by dsimp [u]; rw [dite_eq_left i.2]; exact (hu_inv i.1 i.2).choose_spec.symm⟩

section WittLocal

private theorem exists_sub_frob_mem_integers {p : ℕ} [Fact p.Prime] {k F : Type*}
    [Field k] [Field F] [Algebra k F] [CharP F p]
    (P : TauCeti.Place k F) (w : WittVector p F) (m : ℕ)
    (hw_lt : ∀ j < m, w.coeff j ∈ P.integers)
    (z : WittVector p F) (hz : ∀ j ≤ m, (w - (WittVector.frobenius z - z)).coeff j ∈ P.integers) :
    (∀ j < m, z.coeff j ∈ P.integers) ∧
      w.coeff m - (z.coeff m ^ p - z.coeff m) ∈ P.integers := by
  have : CharP P.integers p := charP_valuationSubring P.integers p
  let uP : WittVector p F := w - (WittVector.frobenius z - z)
  have hfrob_z_lt (j : ℕ) (hj : j < m) : (WittVector.frobenius z - z).coeff j ∈ P.integers := by
    let w_O := wittSubringLift P.integers m w hw_lt
    let uP_O := wittSubringLift P.integers m uP fun i hi ↦ hz i hi.le
    have htr : WittVector.truncate m (WittVector.map P.integers.subtype (w_O - uP_O)) =
        WittVector.truncate m (WittVector.frobenius z - z) := by
      rw [map_sub, map_sub (WittVector.truncate m), wittSubringLift_truncate,
        wittSubringLift_truncate, ← map_sub (WittVector.truncate m), show w - uP = WittVector.frobenius z - z from by dsimp [uP]; abel]
    rw [← wittVector_coeff_eq_of_truncate_eq htr hj, WittVector.map_coeff]
    exact ((w_O - uP_O).coeff j).2
  have hz_lt : ∀ j < m, z.coeff j ∈ P.integers :=
    wittVector_coeff_mem_of_frobenius_sub_mem P z m hfrob_z_lt
  refine ⟨hz_lt, ?_⟩
  let z₀ := wittSubringLift P.integers m z hz_lt
  let uP_O1 := wittSubringLift P.integers (m + 1) uP fun j hj ↦ hz j (Nat.lt_succ_iff.mp hj)
  have hsum_mem : (w - (WittVector.frobenius (WittVector.tail m z) - WittVector.tail m z)).coeff m ∈
      P.integers := by
    have hsplit : w - (WittVector.frobenius (WittVector.tail m z) - WittVector.tail m z) =
        uP + (WittVector.frobenius (WittVector.init m z) - WittVector.init m z) := by
      have hz_split : z = WittVector.init m z + WittVector.tail m z := (WittVector.init_add_tail z m).symm
      dsimp [uP]; conv_rhs => lhs; arg 2; rw [hz_split, map_add (WittVector.frobenius (p := p))]
      abel
    have htr : WittVector.truncate (m + 1)
        (WittVector.map P.integers.subtype (uP_O1 + (WittVector.frobenius z₀ - z₀))) =
        WittVector.truncate (m + 1)
          (w - (WittVector.frobenius (WittVector.tail m z) - WittVector.tail m z)) := by
      rw [hsplit, map_add, map_add (WittVector.truncate (m + 1)), map_add (WittVector.truncate (m + 1)),
        wittSubringLift_truncate, map_sub (WittVector.map P.integers.subtype), wittVector_map_frobenius_charP,
        wittSubringLift_map]
    rw [← wittVector_coeff_eq_of_truncate_eq htr (Nat.lt_succ_self m), WittVector.map_coeff]
    exact ((uP_O1 + (WittVector.frobenius z₀ - z₀)).coeff m).2
  obtain ⟨bt, hbt, hbt0⟩ := wittVector_eq_iterate_verschiebung m (WittVector.tail m z)
    fun j hj ↦ by simp [WittVector.tail, WittVector.select, not_le.mpr hj]
  have htail_sub : WittVector.frobenius (WittVector.tail m z) - WittVector.tail m z =
      (WittVector.verschiebung^[m]) (WittVector.frobenius bt - bt) := by
    rw [hbt, wittVector_iterate_verschiebung_frobenius_comm, wittVector_iterate_verschiebung_sub]
  have hck := (wittVector_coeff_sub_iterate_verschiebung w (WittVector.frobenius bt - bt) m).2
  rw [← htail_sub] at hck
  have hbt0' : (WittVector.frobenius bt - bt).coeff 0 = z.coeff m ^ p - z.coeff m := by
    have h0 := (wittVector_coeff_sub_iterate_verschiebung (WittVector.frobenius bt) bt 0).2
    simpa [WittVector.coeff_frobenius_charP, hbt0, WittVector.tail, WittVector.select] using h0
  rwa [hck, hbt0'] at hsum_mem

private theorem exists_wittVector_local_integral
    {Fq C E : Type*} [Field Fq] [Finite Fq] [Field C] [Field E]
    [Algebra Fq C] [Algebra Fq E] [Algebra C E] [IsScalarTower Fq C E]
    (hC : TauCeti.IsFunctionField Fq C) (hE : TauCeti.IsFunctionField Fq E)
    [FiniteDimensional C E] [IsGalois C E]
    (hunram : TauCeti.Divisor.different Fq E hC = 0)
    {p r : ℕ} [Fact p.Prime] [CharP Fq p]
    (c₀ : (E ≃ₐ[C] E) → TruncatedWittVector p r (ZMod p))
    (y : WittVector p E)
    (hy : ∀ (σ : E ≃ₐ[C] E) (i : Fin r),
      (WittVector.map σ.toRingHom y - y).coeff i.1 =
        algebraMap Fq E (ZMod.castHom (dvd_refl p) Fq ((c₀ σ).coeff i)))
    {P : TauCeti.Place Fq C} {Q : TauCeti.Place Fq E} (hQ : Q.restrict Fq C = P) :
    ∃ z : WittVector p C,
      ∀ i : Fin r, (y - WittVector.map (algebraMap C E) z).coeff i.1 ∈ Q.integers := by
  classical
  obtain ⟨π, hπ, _⟩ := TauCeti.Place.exists_ord_eq_one_and_forall_mem_ord_eq_zero P ∅
  have he_Q := (ramificationIdx_eq_one_and_isSeparable_of_different_eq_zero hC hunram Q).1
  have hQ_π : Q.ord (algebraMap C E π) = 1 := by
    rw [TauCeti.Place.ord_algebraMap_restrict Fq C Q π, he_Q, hQ, hπ, Nat.cast_one, one_mul]
  have hQ_π0 : algebraMap C E π ≠ 0 := (_root_.map_ne_zero _).mpr fun h ↦ by simp [h] at hπ
  have : Finite P.ResidueField := finite_residueField hC P
  have : Finite Q.ResidueField := finite_residueField hE Q
  have : Finite (Q.restrict Fq C).ResidueField := by rw [hQ]; exact inferInstance
  have : Normal (Q.restrict Fq C).ResidueField Q.ResidueField :=
    finiteField_normal (Q.restrict Fq C).ResidueField Q.ResidueField
  have : Algebra.IsSeparable (Q.restrict Fq C).ResidueField Q.ResidueField := inferInstance
  have : FiniteDimensional (Q.restrict Fq C).ResidueField Q.ResidueField :=
    TauCeti.Place.finiteDimensional_residueField_restrict Fq C Q
  have : IsGalois (Q.restrict Fq C).ResidueField Q.ResidueField := inferInstance
  have hstep : ∀ k ≤ r, ∃ z : WittVector p C,
      ∀ i < k, (y - WittVector.map (algebraMap C E) z).coeff i ∈ Q.integers := by
    intro k hk
    induction k with
    | zero => exact ⟨0, fun _ hi ↦ (Nat.not_lt_zero _ hi).elim⟩
    | succ k ih =>
        obtain ⟨z_k, hz_k⟩ := ih (Nat.le_of_succ_le hk)
        have hstep_ord : ∀ (m : ℕ) (z : WittVector p C),
            (∀ i < k, (y - WittVector.map (algebraMap C E) z).coeff i ∈ Q.integers) →
            (-Q.ord ((y - WittVector.map (algebraMap C E) z).coeff k)).toNat ≤ m →
            ∃ z' : WittVector p C,
              (∀ i < k, (y - WittVector.map (algebraMap C E) z').coeff i ∈ Q.integers) ∧
              (y - WittVector.map (algebraMap C E) z').coeff k ∈ Q.integers := by
          intro m
          induction m with
          | zero => intro z hz hm; exact ⟨z, hz, Q.mem_integers_iff_ord_nonneg.mpr (by omega)⟩
          | succ m ihm =>
              intro z hz hm
              set y' := y - WittVector.map (algebraMap C E) z
              set a := y'.coeff k
              by_cases ha_int : a ∈ Q.integers
              · exact ⟨z, hz, ha_int⟩
              have ha_neg : Q.ord a < 0 := lt_of_not_ge fun h ↦ ha_int (Q.mem_integers_iff_ord_nonneg.mpr h)
              have hσ_diff (σ : Q.integers.decompositionSubgroup C) :
                  (σ.1 : E ≃ₐ[C] E) a - a ∈ Q.integers := by
                let σHom : E →+* E := σ.1.toRingHom
                let Δ : WittVector p E := WittVector.map σHom y' - y'
                have hΔ_eq : Δ = WittVector.map σHom y - y := by
                  have hfix : WittVector.map σHom (WittVector.map (algebraMap C E) z) =
                      WittVector.map (algebraMap C E) z := by
                    ext j; simp only [WittVector.map_coeff]; exact σ.1.commutes _
                  dsimp [Δ]; rw [show y' = y - WittVector.map (algebraMap C E) z from rfl,
                    map_sub (WittVector.map σHom), hfix]; abel
                have hΔ_mem (j : ℕ) (hj : j ≤ k) : Δ.coeff j ∈ Q.integers := by
                  rw [hΔ_eq]; change (WittVector.map σ.1.toRingHom y - y).coeff j ∈ Q.integers
                  rw [hy σ.1 ⟨j, lt_of_le_of_lt hj hk⟩, algebraMap_zmod_castHom_eq_natCast]
                  exact natCast_mem Q.integers _
                let y'_O := wittSubringLift Q.integers k y' hz
                let Δ_O := wittSubringLift Q.integers k Δ fun j hj ↦ hΔ_mem j hj.le
                have hsplit : WittVector.map σHom y' =
                    (WittVector.init k y' + WittVector.init k Δ) +
                      (WittVector.tail k y' + WittVector.tail k Δ) := by
                  rw [show WittVector.map σHom y' = y' + Δ from by dsimp [Δ]; abel]
                  conv_lhs => rw [← WittVector.init_add_tail y' k, ← WittVector.init_add_tail Δ k]
                  abel
                obtain ⟨b₁, hb₁, hb₁0⟩ := wittVector_eq_iterate_verschiebung k (WittVector.tail k y')
                  fun j hj ↦ by simp [WittVector.tail, WittVector.select, not_le.mpr hj]
                obtain ⟨b₂, hb₂, hb₂0⟩ := wittVector_eq_iterate_verschiebung k (WittVector.tail k Δ)
                  fun j hj ↦ by simp [WittVector.tail, WittVector.select, not_le.mpr hj]
                have hck := (wittVector_coeff_add_iterate_verschiebung
                  (WittVector.init k y' + WittVector.init k Δ) (b₁ + b₂) k).2
                rw [← wittVector_iterate_verschiebung_add, ← hb₁, ← hb₂, ← hsplit, WittVector.map_coeff,
                  WittVector.add_coeff_zero, hb₁0, hb₂0] at hck
                simp only [WittVector.tail, WittVector.select, le_rfl, ↓reduceIte] at hck
                have hsub_eq : σ.1 a - a = (WittVector.init k y' + WittVector.init k Δ).coeff k + Δ.coeff k := by
                  change σ.1 a = _ at hck; rw [hck]; abel
                rw [hsub_eq, ← wittSubringLift_map Q.integers k y' hz,
                  ← wittSubringLift_map Q.integers k Δ (fun j hj ↦ hΔ_mem j hj.le),
                  ← map_add, WittVector.map_coeff]
                exact add_mem ((y'_O + Δ_O).coeff k).2 (hΔ_mem k le_rfl)
              let n : ℕ := (-Q.ord a).natAbs
              have hn_pos : 0 < n := by omega
              have hn_cast : (n : ℤ) = -Q.ord a := Int.natAbs_of_nonneg (by omega)
              let w : E := a * (algebraMap C E π) ^ n
              have hw_ord : Q.ord w = 0 := by
                rw [Q.ord_mul (fun h ↦ by simp [h] at ha_neg) (pow_ne_zero _ hQ_π0),
                  TauCeti.Place.ord_pow, hQ_π, mul_one, hn_cast, add_neg_cancel]
              have hw_mem : w ∈ Q.integers := Q.mem_integers_iff_ord_nonneg.mpr hw_ord.ge
              have hres_inv : ∀ τ : Q.ResidueField ≃ₐ[(Q.restrict Fq C).ResidueField] Q.ResidueField,
                  τ (IsLocalRing.residue Q.integers ⟨w, hw_mem⟩) =
                    IsLocalRing.residue Q.integers ⟨w, hw_mem⟩ := fun τ ↦ by
                obtain ⟨σ, rfl⟩ := residueAut_surjective C Q τ
                rw [residueAut_residue, ← sub_eq_zero, ← map_sub]
                change IsLocalRing.residue Q.integers (⟨σ.1 w - w, Q.integers.sub_mem
                  ((TauCeti.Place.mem_integers_decompositionSubgroup_apply C Q σ).mpr hw_mem) hw_mem⟩) = 0
                rw [Q.residue_eq_zero_iff_valuation_lt_one]
                have hw_sub : (σ.1 : E ≃ₐ[C] E) w - w = ((σ.1 : E ≃ₐ[C] E) a - a) * (algebraMap C E π) ^ n := by
                  dsimp [w]; rw [map_mul, map_pow, σ.1.commutes]; ring
                change Q.valuation ((σ.1 : E ≃ₐ[C] E) w - w) < 1
                rw [hw_sub, Valuation.map_mul, Valuation.map_pow]
                have hv_sa : Q.valuation ((σ.1 : E ≃ₐ[C] E) a - a) ≤ 1 := Q.mem_integers_iff.mp (hσ_diff σ)
                have hv_π : Q.valuation (algebraMap C E π) < 1 := by
                  rw [Q.valuation_eq_exp_neg_ord hQ_π0, hQ_π, ← WithZero.exp_zero, WithZero.exp_lt_exp]
                  norm_num
                calc Q.valuation ((σ.1 : E ≃ₐ[C] E) a - a) * Q.valuation (algebraMap C E π) ^ n
                    ≤ 1 * Q.valuation (algebraMap C E π) ^ n := mul_le_mul_of_nonneg_right hv_sa (by simp)
                  _ = Q.valuation (algebraMap C E π) ^ n := one_mul _
                  _ < 1 := pow_lt_one₀ (by simp) hv_π hn_pos.ne'
              obtain ⟨rbar, hrbar⟩ := galois_mem_range_of_invariant hres_inv
              obtain ⟨b, hb⟩ := IsLocalRing.residue_surjective (R := (Q.restrict Fq C).integers) rbar
              have hb_Q : algebraMap C E (b : C) ∈ Q.integers :=
                (TauCeti.Place.mem_integers_restrict_iff Fq C Q (b : C)).mp b.2
              have hwb_lt : Q.valuation (w - algebraMap C E (b : C)) < 1 := by
                have hwb_mem : w - algebraMap C E (b : C) ∈ Q.integers := Q.integers.sub_mem hw_mem hb_Q
                rw [← Q.residue_eq_zero_iff_valuation_lt_one (f := ⟨w - algebraMap C E (b : C), hwb_mem⟩)]
                have hbq_eq : algebraMap (Q.restrict Fq C).integers Q.integers b =
                    ⟨algebraMap C E (b : C), hb_Q⟩ := Subtype.ext (by rw [TauCeti.Place.coe_algebraMap_integers])
                change IsLocalRing.residue Q.integers (⟨w, hw_mem⟩ - ⟨algebraMap C E (b : C), hb_Q⟩) = 0
                rw [map_sub, ← hrbar, ← hb, IsLocalRing.ResidueField.algebraMap_residue, hbq_eq, sub_self]
              let d : C := (b : C) / π ^ n
              let z_next := z + (WittVector.verschiebung^[k]) (WittVector.mk p fun j ↦ if j = 0 then d else 0)
              have hstep_z : y - WittVector.map (algebraMap C E) z_next =
                  y' - (WittVector.verschiebung^[k])
                    (WittVector.mk p fun j ↦ if j = 0 then algebraMap C E d else 0) := by
                have hmk : WittVector.map (algebraMap C E) (WittVector.mk p fun j ↦ if j = 0 then d else 0) =
                    WittVector.mk p fun j ↦ if j = 0 then algebraMap C E d else 0 := by
                  ext j; simp only [WittVector.map_coeff]; split_ifs <;> simp
                dsimp [z_next]; rw [show y' = y - WittVector.map (algebraMap C E) z from rfl,
                  map_add, wittVector_map_iterate_verschiebung, hmk]; abel
              have hz_lt : ∀ i < k, (y - WittVector.map (algebraMap C E) z_next).coeff i ∈ Q.integers :=
                fun i hi ↦ by rw [hstep_z, (wittVector_coeff_sub_iterate_verschiebung y' _ k).1 i hi]; exact hz i hi
              have hk_val : (y - WittVector.map (algebraMap C E) z_next).coeff k = a - algebraMap C E d := by
                rw [hstep_z, (wittVector_coeff_sub_iterate_verschiebung y' _ k).2]; rfl
              have hd_eq : a - algebraMap C E d = (w - algebraMap C E (b : C)) / (algebraMap C E π) ^ n := by
                dsimp [w, d]; rw [map_div₀, map_pow]; field_simp [pow_ne_zero _ hQ_π0]
              rcases eq_or_ne (w - algebraMap C E (b : C)) 0 with h0 | hne
              · exact ⟨z_next, hz_lt, by rw [hk_val, hd_eq, h0, zero_div]; exact Q.integers.zero_mem⟩
              · have hord_wb : 1 ≤ Q.ord (w - algebraMap C E (b : C)) := by
                  rw [Q.valuation_eq_exp_neg_ord hne, ← WithZero.exp_zero, WithZero.exp_lt_exp] at hwb_lt; omega
                have hord_new : Q.ord a + 1 ≤ Q.ord (a - algebraMap C E d) := by
                  rw [hd_eq, Q.ord_div hne (pow_ne_zero _ hQ_π0), TauCeti.Place.ord_pow, hQ_π, mul_one, hn_cast]
                  omega
                exact ihm z_next hz_lt (by rw [hk_val]; omega)
        obtain ⟨z_res, hz_res1, hz_res2⟩ :=
          hstep_ord (-Q.ord ((y - WittVector.map (algebraMap C E) z_k).coeff k)).toNat z_k hz_k le_rfl
        refine ⟨z_res, fun i hi ↦ ?_⟩
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with h | rfl
        · exact hz_res1 i h
        · exact hz_res2
  obtain ⟨z, hz⟩ := hstep r le_rfl
  exact ⟨z, fun i ↦ hz i.1 i.2⟩

private theorem frob_eq_trace_of_integral
    {Fq C E : Type*} [Field Fq] [Finite Fq] [Field C] [Field E]
    [Algebra Fq C] [Algebra Fq E] [Algebra C E] [IsScalarTower Fq C E]
    (hC : TauCeti.IsFunctionField Fq C) (hE : TauCeti.IsFunctionField Fq E)
    [FiniteDimensional C E] [IsGalois C E]
    (hab : ∀ σ τ : E ≃ₐ[C] E, σ * τ = τ * σ)
    (hunram : TauCeti.Divisor.different Fq E hC = 0)
    {p r : ℕ} [Fact p.Prime] [CharP Fq p]
    (s : ℕ) (hcard_Fq : Nat.card Fq = p ^ s)
    (c₀ : (E ≃ₐ[C] E) → TruncatedWittVector p r (ZMod p))
    (y : WittVector p E) (u : WittVector p C)
    (hy : ∀ (σ : E ≃ₐ[C] E) (i : Fin r),
      (WittVector.map σ.toRingHom y - y).coeff i.1 =
        algebraMap Fq E (ZMod.castHom (dvd_refl p) Fq ((c₀ σ).coeff i)))
    (hu : ∀ i : Fin r, (WittVector.frobenius y - y).coeff i.1 = algebraMap C E (u.coeff i.1))
    (P : TauCeti.Place Fq C) (u' : WittVector p C)
    (hu'_int : ∀ i : Fin r, u'.coeff i.1 ∈ P.integers)
    (z_g : WittVector p C)
    (hz_g : ∀ i : Fin r, (u' - u - (WittVector.frobenius z_g - z_g)).coeff i.1 = 0) :
    ∀ i : Fin r,
      (∑ j ∈ Finset.range (s * P.degree),
        (WittVector.frobenius^[j]) (WittVector.mk p fun m ↦
          if hm : m < r then IsLocalRing.residue P.integers ⟨u'.coeff m, hu'_int ⟨m, hm⟩⟩ else 0)).coeff i.1 =
        algebraMap Fq P.ResidueField
          (ZMod.castHom (dvd_refl p) Fq ((c₀ (placeFrob hC hE hunram P)).coeff i)) := by
  classical
  have : CharP C p := charP_of_injective_algebraMap (algebraMap Fq C).injective p
  have : CharP E p := charP_of_injective_algebraMap (algebraMap Fq E).injective p
  have : CharP P.integers p := charP_valuationSubring P.integers p
  have : CharP P.ResidueField p := charP_of_injective_algebraMap (algebraMap Fq P.ResidueField).injective p
  obtain ⟨Q, hQ⟩ := TauCeti.Place.restrict_surjective_of_finiteDimensional hC hE P
  change Q.restrict Fq C = P at hQ
  have : CharP Q.integers p := charP_valuationSubring Q.integers p
  have : CharP Q.ResidueField p := charP_of_injective_algebraMap (algebraMap Fq Q.ResidueField).injective p
  obtain ⟨z_loc, hz_loc⟩ := exists_wittVector_local_integral hC hE hunram c₀ y hy hQ
  let y_loc := y - WittVector.map (algebraMap C E) z_loc
  let u_loc := u - (WittVector.frobenius z_loc - z_loc)
  have hfrob_y_loc (i : Fin r) : (WittVector.frobenius y_loc - y_loc).coeff i.1 = algebraMap C E (u_loc.coeff i.1) := by
    have htr : WittVector.truncate r (WittVector.frobenius y_loc - y_loc) =
        WittVector.truncate r (WittVector.map (algebraMap C E) u_loc) := by
      have h1 : WittVector.frobenius y_loc - y_loc =
          (WittVector.frobenius y - y) - WittVector.map (algebraMap C E) (WittVector.frobenius z_loc - z_loc) := by
        dsimp [y_loc]; rw [map_sub, map_sub, wittVector_map_frobenius_charP]; abel
      rw [h1, show u_loc = u - (WittVector.frobenius z_loc - z_loc) from rfl]
      conv_lhs => rw [map_sub (WittVector.truncate r)]
      conv_rhs => rw [map_sub (WittVector.map (algebraMap C E)), map_sub (WittVector.truncate r)]
      congr 1; exact TruncatedWittVector.ext fun ⟨m, hm⟩ ↦ by
        simp only [WittVector.coeff_truncate, WittVector.map_coeff]; exact hu ⟨m, hm⟩
    exact wittVector_coeff_eq_of_truncate_eq htr i.2
  let y_O := wittSubringLift Q.integers r y_loc fun i hi ↦ hz_loc ⟨i, hi⟩
  have hu_loc_int (i : Fin r) : u_loc.coeff i.1 ∈ P.integers := by
    rw [← hQ, TauCeti.Place.mem_integers_restrict_iff, ← hfrob_y_loc i]
    have htr := wittSubringLift_truncate_frobenius_sub Q.integers r y_loc fun i hi ↦ hz_loc ⟨i, hi⟩
    rw [← wittVector_coeff_eq_of_truncate_eq htr i.2, WittVector.map_coeff]
    exact ((WittVector.frobenius y_O - y_O).coeff i.1).2
  let w := z_g + z_loc
  have hw_frob_mem (i : ℕ) (hi : i < r) : (WittVector.frobenius w - w).coeff i ∈ P.integers := by
    let u'_P := wittSubringLift P.integers r u' fun j hj ↦ hu'_int ⟨j, hj⟩
    let u_loc_P := wittSubringLift P.integers r u_loc fun j hj ↦ hu_loc_int ⟨j, hj⟩
    have htr : WittVector.truncate r (WittVector.map P.integers.subtype (u'_P - u_loc_P)) =
        WittVector.truncate r (WittVector.frobenius w - w) := by
      rw [map_sub, map_sub (WittVector.truncate r), wittSubringLift_truncate, wittSubringLift_truncate,
        ← map_sub (WittVector.truncate r)]
      have hdiff : (WittVector.frobenius w - w) - (u' - u_loc) = -(u' - u - (WittVector.frobenius z_g - z_g)) := by
        dsimp [u_loc, w]; rw [map_add]; abel
      rw [eq_comm, ← sub_eq_zero, ← map_sub (WittVector.truncate r), hdiff, map_neg, neg_eq_zero]
      exact TruncatedWittVector.ext fun ⟨n, hn⟩ ↦ by
        rw [WittVector.coeff_truncate, TruncatedWittVector.coeff_zero]; exact hz_g ⟨n, hn⟩
    rw [← wittVector_coeff_eq_of_truncate_eq htr hi, WittVector.map_coeff]
    exact ((u'_P - u_loc_P).coeff i).2
  have hw_mem := wittVector_coeff_mem_of_frobenius_sub_mem P w r hw_frob_mem
  have : Finite P.ResidueField := finite_residueField hC P
  have : Finite Q.ResidueField := finite_residueField hE Q
  let : Fintype Fq := Fintype.ofFinite Fq
  let : Fintype P.ResidueField := Fintype.ofFinite P.ResidueField
  have hcard_P : Nat.card P.ResidueField = p ^ (s * P.degree) := by rw [natCard_residueField hC P, hcard_Fq, ← pow_mul]
  let φ := placeFrob hC hE hunram P
  have hφ_local : φ = localFrob hC hE hunram Q := placeFrob_eq_localFrob hC hE hab hunram hQ
  have hφ_mem : φ ∈ Q.integers.decompositionSubgroup C :=
    hφ_local ▸ localFrob_mem_decompositionSubgroup hC hE hunram Q
  let φ_int : Q.integers ≃+* Q.integers :=
    valSubringEquiv Q.integers Q.integers φ.toRingEquiv fun z ↦
      (TauCeti.Place.mem_integers_decompositionSubgroup_apply C Q ⟨φ, hφ_mem⟩).symm
  let resQ := IsLocalRing.residue Q.integers
  have hres_φ (x : Q.integers) : resQ (φ_int x) = resQ x ^ (p ^ (s * P.degree)) := by
    have h1 := residue_localFrob hC hE hunram Q x
    rw [hQ, hcard_P] at h1
    change resQ ⟨φ x.1, _⟩ = _
    rw [← h1]
    exact congrArg resQ (Subtype.ext (congrArg (fun g : E ≃ₐ[C] E ↦ g x.1) hφ_local))
  let y_bar : WittVector p Q.ResidueField := WittVector.map resQ y_O
  let j_int := valSubringHom P.integers Q.integers (algebraMap C E)
    fun _ hx ↦ (TauCeti.Place.mem_integers_restrict_iff Fq C Q _).mp (hQ.symm ▸ hx)
  have : IsLocalHom j_int := isLocalHom_valSubring P.integers Q.integers (algebraMap C E)
    j_int (fun _ ↦ rfl) (fun x ↦ by rw [← hQ]; exact TauCeti.Place.mem_integers_restrict_iff Fq C Q x)
  let j_res : P.ResidueField →+* Q.ResidueField := IsLocalRing.ResidueField.map j_int
  let u_loc_P := wittSubringLift P.integers r u_loc fun i hi ↦ hu_loc_int ⟨i, hi⟩
  let u_loc_bar := WittVector.map (IsLocalRing.residue P.integers) u_loc_P
  let u'_P := wittSubringLift P.integers r u' fun i hi ↦ hu'_int ⟨i, hi⟩
  let u'_bar := WittVector.map (IsLocalRing.residue P.integers) u'_P
  have htr_ybar : WittVector.truncate r ((WittVector.frobenius^[s * P.degree]) y_bar - y_bar) =
      WittVector.truncate r (WittVector.map (ZMod.castHom (dvd_refl p) Q.ResidueField)
        (TruncatedWittVector.out (c₀ φ))) := by
    have hpow_res : WittVector.map resQ (WittVector.map φ_int.toRingHom y_O) =
        (WittVector.frobenius^[s * P.degree]) y_bar := by
      ext m; simp only [y_bar, WittVector.map_coeff, wittVector_iterate_frobenius_coeff_charP]; exact hres_φ (y_O.coeff m)
    rw [← hpow_res, ← map_sub]
    have htr_yO : WittVector.truncate r (WittVector.map φ_int.toRingHom y_O - y_O) =
        WittVector.truncate r (WittVector.map (ZMod.castHom (dvd_refl p) Q.integers) (TruncatedWittVector.out (c₀ φ))) := by
      apply wittVector_truncate_map_injective (f := Q.integers.subtype) (fun _ _ h ↦ Subtype.ext h) r
      have hmap1 : WittVector.map Q.integers.subtype (WittVector.map φ_int.toRingHom y_O - y_O) =
          WittVector.map φ.toRingHom (WittVector.init r y_loc) - WittVector.init r y_loc := by
        rw [map_sub, ← wittSubringLift_map Q.integers r y_loc fun i hi ↦ hz_loc ⟨i, hi⟩]; rfl
      have hmap2 : WittVector.map Q.integers.subtype
          (WittVector.map (ZMod.castHom (dvd_refl p) Q.integers) (TruncatedWittVector.out (c₀ φ))) =
          WittVector.map ((algebraMap Fq E).comp (ZMod.castHom (dvd_refl p) Fq)) (TruncatedWittVector.out (c₀ φ)) := by
        ext j; simp only [WittVector.map_coeff]
        exact DFunLike.congr_fun (Subsingleton.elim (Q.integers.subtype.comp (ZMod.castHom (dvd_refl p) Q.integers))
          ((algebraMap Fq E).comp (ZMod.castHom (dvd_refl p) Fq))) _
      have hinit_eq : WittVector.truncate r (WittVector.map φ.toRingHom (WittVector.init r y_loc) - WittVector.init r y_loc) =
          WittVector.truncate r (WittVector.map φ.toRingHom y - y) := by
        rw [map_sub (WittVector.truncate r),
          show WittVector.truncate r (WittVector.map φ.toRingHom (WittVector.init r y_loc)) =
            WittVector.truncate r (WittVector.map φ.toRingHom y_loc) from
            TruncatedWittVector.ext fun ⟨m, hm⟩ ↦ by simp [WittVector.init, WittVector.select, hm],
          wittVector_truncate_init, ← map_sub (WittVector.truncate r),
          show WittVector.map φ.toRingHom y_loc - y_loc = WittVector.map φ.toRingHom y - y from by
            have hfix : WittVector.map (φ : E →+* E) (WittVector.map (algebraMap C E) z_loc) =
                WittVector.map (algebraMap C E) z_loc := by ext j; simp [φ.commutes]
            change WittVector.map (φ : E →+* E) (y - WittVector.map (algebraMap C E) z_loc) -
              (y - WittVector.map (algebraMap C E) z_loc) = WittVector.map (φ : E →+* E) y - y
            rw [map_sub, hfix]; abel]
      rw [hmap1, hmap2, hinit_eq]
      ext ⟨m, hm⟩
      rw [WittVector.coeff_truncate, WittVector.coeff_truncate, hy φ ⟨m, hm⟩, WittVector.map_coeff]
      exact congrArg ((algebraMap Fq E).comp (ZMod.castHom (dvd_refl p) Fq))
        (TruncatedWittVector.coeff_out (c₀ φ) ⟨m, hm⟩).symm
    ext ⟨i, hi⟩
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.map_coeff, WittVector.map_coeff,
      congrArg resQ (wittVector_coeff_eq_of_truncate_eq htr_yO hi), ← WittVector.map_coeff resQ]
    exact DFunLike.congr_fun (Subsingleton.elim (resQ.comp (ZMod.castHom (dvd_refl p) Q.integers))
      (ZMod.castHom (dvd_refl p) Q.ResidueField)) _
  have htr_tele : WittVector.truncate r (WittVector.frobenius y_bar - y_bar) =
      WittVector.truncate r (WittVector.map j_res u_loc_bar) := by
    have htr_O : WittVector.truncate r (WittVector.frobenius y_O - y_O) =
        WittVector.truncate r (WittVector.map j_int u_loc_P) := by
      apply wittVector_truncate_map_injective (f := Q.integers.subtype) (fun _ _ h ↦ Subtype.ext h) r
      rw [wittSubringLift_truncate_frobenius_sub]
      ext ⟨n, hn⟩
      simp only [WittVector.coeff_truncate, WittVector.map_coeff, u_loc_P, wittSubringLift,
        j_int, valSubringHom, hn, ↓reduceDIte]
      exact hfrob_y_loc ⟨n, hn⟩
    ext ⟨i, hi⟩
    have hcomm : WittVector.frobenius y_bar - y_bar = WittVector.map resQ (WittVector.frobenius y_O - y_O) := by
      dsimp [y_bar]; rw [map_sub, wittVector_map_frobenius_charP]
    simp only [WittVector.coeff_truncate, hcomm, WittVector.map_coeff,
      wittVector_coeff_eq_of_truncate_eq htr_O hi]
    rfl
  have htr_trace_eq (i : Fin r) :
      (∑ j ∈ Finset.range (s * P.degree), (WittVector.frobenius^[j]) u_loc_bar).coeff i.1 =
        (∑ j ∈ Finset.range (s * P.degree), (WittVector.frobenius^[j]) u'_bar).coeff i.1 := by
    let w_P := wittSubringLift P.integers r w hw_mem
    let w_bar : WittVector p P.ResidueField := WittVector.map (IsLocalRing.residue P.integers) w_P
    have hu_diff : WittVector.truncate r (u'_bar - u_loc_bar) =
        WittVector.truncate r (WittVector.frobenius w_bar - w_bar) := by
      have hdiff_O : WittVector.truncate r (u'_P - u_loc_P) = WittVector.truncate r (WittVector.frobenius w_P - w_P) := by
        apply wittVector_truncate_map_injective (f := P.integers.subtype) (fun _ _ h ↦ Subtype.ext h) r
        rw [map_sub, map_sub (WittVector.truncate r), wittSubringLift_truncate, wittSubringLift_truncate,
          wittSubringLift_truncate_frobenius_sub, ← map_sub (WittVector.truncate r)]
        exact TruncatedWittVector.ext fun ⟨n, hn⟩ ↦ by
          simp only [WittVector.coeff_truncate]
          exact wittVector_coeff_eq_of_sub_eq_zero (r := r) (fun m hm ↦ by
            have hdiff_sub : (u' - u_loc) - (WittVector.frobenius w - w) = u' - u - (WittVector.frobenius z_g - z_g) := by
              dsimp [u_loc, w]; rw [map_add]; abel
            rw [hdiff_sub]; exact hz_g ⟨m, hm⟩) n hn
      ext ⟨i, hi⟩
      have hcomm : WittVector.frobenius w_bar - w_bar =
          WittVector.map (IsLocalRing.residue P.integers) (WittVector.frobenius w_P - w_P) := by
        dsimp [w_bar]; rw [map_sub, wittVector_map_frobenius_charP]
      simp only [WittVector.coeff_truncate, hcomm, WittVector.map_coeff]
      dsimp [u'_bar, u_loc_bar]; rw [← map_sub, WittVector.map_coeff]
      exact congrArg (IsLocalRing.residue P.integers) (wittVector_coeff_eq_of_truncate_eq hdiff_O hi)
    have htr_zero : WittVector.truncate r (∑ j ∈ Finset.range (s * P.degree),
        (WittVector.frobenius^[j]) (u'_bar - u_loc_bar)) = 0 := by
      rw [map_sum, Finset.sum_congr rfl fun j _ ↦ wittVector_truncate_iterate_frobenius r j hu_diff,
        ← map_sum, wittVector_sum_frobenius_sub_eq_zero hcard_P w_bar, map_zero]
    rw [← Finset.sum_congr rfl (fun j _ ↦ wittVector_iterate_frobenius_sub j u'_bar u_loc_bar),
      Finset.sum_sub_distrib, map_sub, sub_eq_zero] at htr_zero
    exact (wittVector_coeff_eq_of_truncate_eq htr_zero i.2).symm
  have hu'_bar_eq : (WittVector.mk p fun m ↦ if hm : m < r then
      IsLocalRing.residue P.integers ⟨u'.coeff m, hu'_int ⟨m, hm⟩⟩ else 0) = u'_bar := by
    ext m; dsimp [u'_bar, u'_P, wittSubringLift]; by_cases hm : m < r <;> simp [hm]
  intro i
  apply j_res.injective
  have hL2 : j_res ((∑ j ∈ Finset.range (s * P.degree), (WittVector.frobenius^[j]) u_loc_bar).coeff i.1) =
      (∑ j ∈ Finset.range (s * P.degree), (WittVector.frobenius^[j]) (WittVector.map j_res u_loc_bar)).coeff i.1 := by
    rw [← WittVector.map_coeff j_res, map_sum]
    rw [Finset.sum_congr rfl fun j _ ↦ wittVector_map_iterate_frobenius_charP j_res j u_loc_bar]
  rw [hu'_bar_eq, ← htr_trace_eq i, hL2]
  have hsum_tele : WittVector.truncate r (∑ j ∈ Finset.range (s * P.degree),
      (WittVector.frobenius^[j]) (WittVector.map j_res u_loc_bar)) =
      WittVector.truncate r (∑ j ∈ Finset.range (s * P.degree),
        (WittVector.frobenius^[j]) (WittVector.frobenius y_bar - y_bar)) := by
    rw [map_sum, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ wittVector_truncate_iterate_frobenius r j htr_tele.symm
  rw [wittVector_sum_iterate_frobenius_sub, htr_ybar] at hsum_tele
  have h1 := wittVector_coeff_eq_of_truncate_eq hsum_tele i.2
  rw [WittVector.map_coeff, TruncatedWittVector.coeff_out] at h1
  rw [h1]
  exact DFunLike.congr_fun (Subsingleton.elim (ZMod.castHom (dvd_refl p) Q.ResidueField)
    (j_res.comp ((algebraMap Fq P.ResidueField).comp (ZMod.castHom (dvd_refl p) Fq)))) _

private theorem exists_wittVector_local_integral_finset
    {Fq C E : Type*} [Field Fq] [Finite Fq] [Field C] [Field E]
    [Algebra Fq C] [Algebra Fq E] [Algebra C E] [IsScalarTower Fq C E]
    (hC : TauCeti.IsFunctionField Fq C) (hE : TauCeti.IsFunctionField Fq E)
    [FiniteDimensional C E] [IsGalois C E]
    (hunram : TauCeti.Divisor.different Fq E hC = 0)
    {p r : ℕ} [Fact p.Prime] [CharP Fq p]
    (c₀ : (E ≃ₐ[C] E) → TruncatedWittVector p r (ZMod p))
    (y : WittVector p E) (u : WittVector p C)
    (hy : ∀ (σ : E ≃ₐ[C] E) (i : Fin r),
      (WittVector.map σ.toRingHom y - y).coeff i.1 =
        algebraMap Fq E (ZMod.castHom (dvd_refl p) Fq ((c₀ σ).coeff i)))
    (hu : ∀ i : Fin r, (WittVector.frobenius y - y).coeff i.1 = algebraMap C E (u.coeff i.1))
    (S : Finset (TauCeti.Place Fq C)) :
    ∃ z : WittVector p C,
      ∀ P ∈ S, ∀ i : Fin r, (u - (WittVector.frobenius z - z)).coeff i.1 ∈ P.integers := by
  classical
  have : CharP C p := charP_of_injective_algebraMap (algebraMap Fq C).injective p
  have : CharP E p := charP_of_injective_algebraMap (algebraMap Fq E).injective p
  have hzP_ex (P : TauCeti.Place Fq C) : ∃ z_P : WittVector p C,
      ∀ i : Fin r, (u - (WittVector.frobenius z_P - z_P)).coeff i.1 ∈ P.integers := by
    obtain ⟨Q, hQ⟩ := TauCeti.Place.restrict_surjective_of_finiteDimensional hC hE P
    change Q.restrict Fq C = P at hQ
    obtain ⟨z_P, hz_P⟩ := exists_wittVector_local_integral hC hE hunram c₀ y hy hQ
    refine ⟨z_P, fun i ↦ ?_⟩
    let y_loc := y - WittVector.map (algebraMap C E) z_P
    let u_loc := u - (WittVector.frobenius z_P - z_P)
    let y_O := wittSubringLift Q.integers r y_loc fun j hj ↦ hz_P ⟨j, hj⟩
    have htr : WittVector.truncate r (WittVector.map Q.integers.subtype (WittVector.frobenius y_O - y_O)) =
        WittVector.truncate r (WittVector.map (algebraMap C E) u_loc) := by
      rw [wittSubringLift_truncate_frobenius_sub]
      have h1 : WittVector.frobenius y_loc - y_loc =
          (WittVector.frobenius y - y) - WittVector.map (algebraMap C E) (WittVector.frobenius z_P - z_P) := by
        dsimp [y_loc]; rw [map_sub, map_sub (WittVector.map _), wittVector_map_frobenius_charP]; abel
      rw [h1, show u_loc = u - (WittVector.frobenius z_P - z_P) from rfl]
      conv_lhs => rw [map_sub (WittVector.truncate r)]
      conv_rhs => rw [map_sub (WittVector.map (algebraMap C E)), map_sub (WittVector.truncate r)]
      congr 1; ext ⟨m, hm⟩
      simp only [WittVector.coeff_truncate, WittVector.map_coeff]
      exact hu ⟨m, hm⟩
    rw [← hQ, TauCeti.Place.mem_integers_restrict_iff,
      ← show (WittVector.map Q.integers.subtype (WittVector.frobenius y_O - y_O)).coeff i.1 =
        algebraMap C E (u_loc.coeff i.1) from wittVector_coeff_eq_of_truncate_eq htr i.2,
      WittVector.map_coeff]
    exact ((WittVector.frobenius y_O - y_O).coeff i.1).2
  choose zP hzP using hzP_ex
  have hbuild : ∀ k ≤ r, ∃ z : WittVector p C,
      ∀ P ∈ S, ∀ j < k, (u - (WittVector.frobenius z - z)).coeff j ∈ P.integers := by
    intro k hk
    induction k with
    | zero => exact ⟨0, fun _ _ _ hj ↦ (Nat.not_lt_zero _ hj).elim⟩
    | succ k ih =>
        obtain ⟨z_k, hz_k⟩ := ih (Nat.le_of_succ_le hk)
        let u_k := u - (WittVector.frobenius z_k - z_k)
        have hxP (P : TauCeti.Place Fq C) (hP : P ∈ S) :
            u_k.coeff k - ((zP P - z_k).coeff k ^ p - (zP P - z_k).coeff k) ∈ P.integers := by
          have hsub_eq : u_k - (WittVector.frobenius (zP P - z_k) - (zP P - z_k)) =
              u - (WittVector.frobenius (zP P) - zP P) := by dsimp [u_k]; rw [map_sub]; abel
          exact (exists_sub_frob_mem_integers P u_k k (hz_k P hP) (zP P - z_k) fun j hj ↦ by
            rw [hsub_eq]; exact hzP P ⟨j, lt_of_le_of_lt hj hk⟩).2
        obtain ⟨x, hx⟩ := TauCeti.Place.exists_forall_mem_valuation_sub_le S
          (fun P ↦ (zP P - z_k).coeff k) (fun _ ↦ 0)
        have hx_mem (P : TauCeti.Place Fq C) (hP : P ∈ S) : x - (zP P - z_k).coeff k ∈ P.integers :=
          P.mem_integers_iff.mpr (by simpa using hx P hP)
        let δx := (WittVector.verschiebung^[k]) (WittVector.mk p fun j ↦ if j = 0 then x else 0)
        refine ⟨z_k + δx, fun P hP j hj ↦ ?_⟩
        have hu_next : u - (WittVector.frobenius (z_k + δx) - (z_k + δx)) =
            u_k - (WittVector.verschiebung^[k])
              (WittVector.frobenius (WittVector.mk p fun m ↦ if m = 0 then x else 0) -
                WittVector.mk p fun m ↦ if m = 0 then x else 0) := by
          rw [map_add WittVector.frobenius,
            show u - (WittVector.frobenius z_k + WittVector.frobenius δx - (z_k + δx)) =
              u_k - (WittVector.frobenius δx - δx) from by dsimp [u_k]; abel]
          dsimp [δx]
          rw [wittVector_iterate_verschiebung_frobenius_comm, wittVector_iterate_verschiebung_sub]
        rw [hu_next]
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
        · rw [(wittVector_coeff_sub_iterate_verschiebung u_k _ k).1 j hlt]; exact hz_k P hP j hlt
        · rw [heq, (wittVector_coeff_sub_iterate_verschiebung u_k _ k).2, wittVector_single_frob_sub_coeff_zero]
          have hp_sub : (x - (zP P - z_k).coeff k) ^ p = x ^ p - (zP P - z_k).coeff k ^ p := by
            simpa [frobenius_def] using map_sub (frobenius C p) x ((zP P - z_k).coeff k)
          rw [show u_k.coeff k - (x ^ p - x) = (u_k.coeff k - ((zP P - z_k).coeff k ^ p - (zP P - z_k).coeff k)) -
            ((x - (zP P - z_k).coeff k) ^ p - (x - (zP P - z_k).coeff k)) from by rw [hp_sub]; abel]
          exact P.integers.sub_mem (hxP P hP) (P.integers.sub_mem (P.integers.pow_mem (hx_mem P hP) p) (hx_mem P hP))
  obtain ⟨z, hz⟩ := hbuild r le_rfl
  exact ⟨z, fun P hP i ↦ hz P hP i.1 i.2⟩

end WittLocal

section WittRatFunc

private theorem exists_monic_irreducible_dvd_of_natDegree_pos {Fq : Type*} [Field Fq]
    {d : Fq[X]} (hd : 0 < d.natDegree) :
    ∃ q : Fq[X], q.Monic ∧ Irreducible q ∧ q ∣ d := by
  have hd0 : d ≠ 0 := fun h ↦ by simp [h] at hd
  obtain ⟨q₀, hq₀, hdvd⟩ := WfDvdMonoid.exists_irreducible_factor
    (fun h ↦ by have := Polynomial.natDegree_eq_zero_of_isUnit h; omega) hd0
  have hc0 := inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hq₀.ne_zero)
  let q : Fq[X] := q₀ * Polynomial.C q₀.leadingCoeff⁻¹
  have hass : Associated q₀ q :=
    ⟨⟨Polynomial.C q₀.leadingCoeff⁻¹, Polynomial.C q₀.leadingCoeff,
      by rw [← map_mul, inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hq₀.ne_zero), map_one],
      by rw [← map_mul, mul_inv_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hq₀.ne_zero), map_one]⟩, rfl⟩
  exact ⟨q, Polynomial.monic_mul_leadingCoeff_inv hq₀.ne_zero, hass.irreducible hq₀, hass.dvd_iff_dvd_left.mp hdvd⟩

private theorem ratFunc_wittVector_local_ord_eq {Fq : Type*} [Field Fq] {p : ℕ} [Fact p.Prime]
    [CharP Fq p] (P : TauCeti.Place Fq (RatFunc Fq)) (k : ℕ) (w' z_q : WittVector p (RatFunc Fq))
    (hw'_lt : ∀ j < k, w'.coeff j ∈ P.integers)
    (hord_neg : P.ord (w'.coeff k) < 0)
    (hz_q : ∀ j ≤ k, (w' - (WittVector.frobenius z_q - z_q)).coeff j ∈ P.integers) :
    ∃ d : ℕ, 0 < d ∧ P.ord (z_q.coeff k) = -(d : ℤ) ∧
      P.ord (w'.coeff k) = -((p * d : ℕ) : ℤ) ∧
      w'.coeff k - (z_q.coeff k ^ p - z_q.coeff k) ∈ P.integers := by
  have hx_mem := (exists_sub_frob_mem_integers P w' k hw'_lt z_q hz_q).2
  set x_q := z_q.coeff k
  have hx_ord_neg : P.ord x_q < 0 := by
    by_contra hge
    have hx_int : x_q ∈ P.integers := P.mem_integers_iff_ord_nonneg.mpr (not_lt.mp hge)
    have hw_int : w'.coeff k ∈ P.integers := by
      rw [show w'.coeff k = (w'.coeff k - (x_q ^ p - x_q)) + (x_q ^ p - x_q) from by abel]
      exact add_mem hx_mem (P.integers.sub_mem (P.integers.pow_mem hx_int p) hx_int)
    exact not_le_of_gt hord_neg (P.mem_integers_iff_ord_nonneg.mp hw_int)
  let d : ℕ := (-P.ord x_q).natAbs
  have hd_pos : 0 < d := by omega
  have hx0 : x_q ≠ 0 := fun h ↦ by simp [h] at hx_ord_neg
  have hp_gt : 1 < p := (Fact.out : p.Prime).one_lt
  have hxp_ne : P.ord (x_q ^ p) ≠ P.ord (-x_q) := by rw [P.ord_pow, P.ord_neg]; nlinarith
  have hfx_ord : P.ord (x_q ^ p - x_q) = -((p * d : ℕ) : ℤ) := by
    rw [sub_eq_add_neg, P.ord_add_eq_min_of_ord_ne (pow_ne_zero _ hx0) (neg_ne_zero.mpr hx0) hxp_ne,
      P.ord_pow, P.ord_neg, show P.ord x_q = -(d : ℤ) from by omega]
    push_cast; rw [mul_neg, min_eq_left (neg_le_neg (by exact_mod_cast Nat.le_mul_of_pos_left d (Fact.out : p.Prime).pos))]
  have hfx0 : x_q ^ p - x_q ≠ 0 := fun h ↦ by
    have hp0 := (Fact.out : p.Prime).ne_zero; simp [h] at hfx_ord; omega
  have hw_ord_eq : P.ord (w'.coeff k) = -((p * d : ℕ) : ℤ) := by
    by_cases hdz : w'.coeff k - (x_q ^ p - x_q) = 0
    · rw [sub_eq_zero.mp hdz, hfx_ord]
    · have hsub_nonneg := P.mem_integers_iff_ord_nonneg.mp hx_mem
      have hpd_pos : 0 < p * d := Nat.mul_pos (Fact.out : p.Prime).pos hd_pos
      have heq_sum : w'.coeff k = (w'.coeff k - (x_q ^ p - x_q)) + (x_q ^ p - x_q) := by abel
      conv_lhs => rw [heq_sum]
      rw [P.ord_add_eq_min_of_ord_ne hdz hfx0 (by rw [hfx_ord]; omega), hfx_ord, min_eq_right (by omega)]
  exact ⟨d, hd_pos, by omega, hw_ord_eq, hx_mem⟩

private theorem ratFunc_wittVector_finite_reduce
    {Fq : Type*} [Field Fq] {p : ℕ} [Fact p.Prime] [CharP Fq p]
    (k : ℕ) (w : WittVector p (RatFunc Fq))
    (hw_lt : ∀ j < k, ∀ (q : Fq[X]) (hq : Irreducible q),
      w.coeff j ∈ (TauCeti.Place.adicOfIrreducible hq).integers)
    (hloc : ∀ (q : Fq[X]) (hq : Irreducible q), ∃ z_q : WittVector p (RatFunc Fq),
      ∀ j ≤ k, (w - (WittVector.frobenius z_q - z_q)).coeff j ∈
        (TauCeti.Place.adicOfIrreducible hq).integers) :
    ∃ z : WittVector p (RatFunc Fq),
      (∀ j < k, (w - (WittVector.frobenius z - z)).coeff j = w.coeff j) ∧
      ∃ P : Fq[X], (w - (WittVector.frobenius z - z)).coeff k = algebraMap Fq[X] (RatFunc Fq) P := by
  classical
  have h_ind : ∀ N : ℕ, ∀ w' : WittVector p (RatFunc Fq),
      (w'.coeff k).denom.natDegree ≤ N →
      (∀ j < k, ∀ (q : Fq[X]) (hq : Irreducible q), w'.coeff j ∈ (TauCeti.Place.adicOfIrreducible hq).integers) →
      (∀ (q : Fq[X]) (hq : Irreducible q), ∃ z_q : WittVector p (RatFunc Fq),
        ∀ j ≤ k, (w' - (WittVector.frobenius z_q - z_q)).coeff j ∈ (TauCeti.Place.adicOfIrreducible hq).integers) →
      ∃ z : WittVector p (RatFunc Fq),
        (∀ j < k, (w' - (WittVector.frobenius z - z)).coeff j = w'.coeff j) ∧
        ∃ P : Fq[X], (w' - (WittVector.frobenius z - z)).coeff k = algebraMap Fq[X] (RatFunc Fq) P := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
        intro w' hdeg hw'_lt hloc'
        by_cases h0 : (w'.coeff k).denom.natDegree = 0
        · refine ⟨0, fun _ _ ↦ by simp, (w'.coeff k).num, ?_⟩
          have hd1 := Polynomial.eq_one_of_monic_natDegree_zero (RatFunc.monic_denom _) h0
          simp only [map_zero, sub_zero]
          conv_lhs => rw [← RatFunc.num_div_denom (w'.coeff k), hd1, map_one, div_one]
        obtain ⟨q, hqm, hq, hdvd⟩ := exists_monic_irreducible_dvd_of_natDegree_pos (Nat.pos_of_ne_zero h0)
        let p_q := TauCeti.Place.adicOfIrreducible hq
        have hord_neg : p_q.ord (w'.coeff k) < 0 := (TauCeti.Place.ord_adicOfIrreducible_neg_iff hq).mpr hdvd
        obtain ⟨z_q, hz_q⟩ := hloc' q hq
        obtain ⟨d, hd_pos, hxd, hw_ord_eq, hx_mem⟩ :=
          ratFunc_wittVector_local_ord_eq p_q k w' z_q (fun j hj ↦ hw'_lt j hj q hq) hord_neg hz_q
        set x_q := z_q.coeff k
        have hw_ne : w'.coeff k ≠ 0 := fun h ↦ by simp [h] at hord_neg
        have hp_gt : 1 < p := (Fact.out : p.Prime).one_lt
        have hq_mult_num : multiplicity q (w'.coeff k).num = 0 := by
          have hfin_num : FiniteMultiplicity q (w'.coeff k).num := .of_not_isUnit hq.not_isUnit (RatFunc.num_ne_zero hw_ne)
          by_contra hne0
          exact hq.not_isUnit ((w'.coeff k).isCoprime_num_denom.isUnit_of_dvd' ((multiplicity_ne_zero hfin_num).mp hne0) hdvd)
        have hqpd_dvd : q ^ (p * d) ∣ (w'.coeff k).denom := by
          have hord_f := TauCeti.Place.ord_adicOfIrreducible hq (f := w'.coeff k)
          rw [hq_mult_num, Nat.cast_zero, zero_sub] at hord_f
          change p_q.ord (w'.coeff k) = -(multiplicity q (w'.coeff k).denom : ℤ) at hord_f
          have hq_mult_den : multiplicity q (w'.coeff k).denom = p * d := Nat.cast_injective (neg_inj.mp (hw_ord_eq ▸ hord_f).symm)
          have hfin_den : FiniteMultiplicity q (w'.coeff k).denom := .of_not_isUnit hq.not_isUnit (w'.coeff k).denom_ne_zero
          rw [hfin_den.pow_dvd_iff_le_multiplicity, hq_mult_den]
        let q_rat : RatFunc Fq := algebraMap Fq[X] (RatFunc Fq) q
        have hq_rat0 : q_rat ≠ 0 := RatFunc.algebraMap_ne_zero hq.ne_zero
        have hq_ord : p_q.ord q_rat = 1 := by simp [p_q, q_rat, TauCeti.Place.ord_adicOfIrreducible_algebraMap_irreducible hq hq]
        have hxq_mem : x_q * q_rat ^ d ∈ p_q.integers := p_q.mem_integers_iff_ord_nonneg.mpr <| by
          rw [p_q.ord_mul (fun h ↦ by rw [h, p_q.ord_zero] at hxd; omega) (pow_ne_zero _ hq_rat0),
            p_q.ord_pow, hq_ord, hxd, mul_one]
          omega
        obtain ⟨r_quot, hr_quot⟩ := (TauCeti.Place.adicOfIrreducibleResidueFieldEquiv hq).surjective
          (IsLocalRing.residue p_q.integers ⟨x_q * q_rat ^ d, hxq_mem⟩)
        obtain ⟨A, rfl⟩ := Ideal.Quotient.mk_surjective r_quot
        have hA_mem : algebraMap Fq[X] (RatFunc Fq) A ∈ p_q.integers := by
          dsimp [p_q]; rw [TauCeti.Place.adicOfIrreducible_def]; exact TauCeti.Place.algebraMap_mem_integers_ofPrime _ _ _ A
        have hresA : IsLocalRing.residue p_q.integers ⟨algebraMap Fq[X] (RatFunc Fq) A, hA_mem⟩ =
            IsLocalRing.residue p_q.integers ⟨x_q * q_rat ^ d, hxq_mem⟩ := by
          rw [← hr_quot, TauCeti.Place.adicOfIrreducibleResidueFieldEquiv_mk]
          have h_cast : ∀ (P' : TauCeti.Place Fq (RatFunc Fq))
              (h : P' = TauCeti.Place.ofPrime Fq (RatFunc Fq) (IsDedekindDomain.HeightOneSpectrum.ofIrreducible hq))
              (hmem : algebraMap Fq[X] (RatFunc Fq) A ∈ P'.integers),
              IsLocalRing.residue P'.integers ⟨algebraMap Fq[X] (RatFunc Fq) A, hmem⟩ =
                AlgEquiv.cast (R := Fq) h.symm
                  (algebraMap Fq[X] (TauCeti.Place.ofPrime Fq (RatFunc Fq) (IsDedekindDomain.HeightOneSpectrum.ofIrreducible hq)).ResidueField A) := by
            rintro _ rfl hmem; simp only [AlgEquiv.cast_apply, cast_eq, TauCeti.Place.algebraMap_residueField]
            exact congrArg (IsLocalRing.residue _) (Subtype.ext (IsScalarTower.algebraMap_apply Fq[X] _ (RatFunc Fq) A).symm)
          exact h_cast p_q (TauCeti.Place.adicOfIrreducible_def hq) hA_mem
        let A_rat : RatFunc Fq := algebraMap Fq[X] (RatFunc Fq) A
        let w_elem : RatFunc Fq := A_rat / q_rat ^ d
        have hxw_ord : (1 : ℤ) - (d : ℤ) ≤ p_q.ord (x_q - w_elem) := by
          by_cases hxw0 : x_q - w_elem = 0
          · rw [hxw0, p_q.ord_zero]; omega
          have hmul0 : x_q * q_rat ^ d - A_rat ≠ 0 := fun h ↦ hxw0 (by dsimp [w_elem]; rw [sub_eq_zero, eq_div_iff (pow_ne_zero _ hq_rat0)]; exact sub_eq_zero.mp h)
          have hval_lt : p_q.valuation (x_q * q_rat ^ d - A_rat) < 1 := by
            have hmem : x_q * q_rat ^ d - A_rat ∈ p_q.integers := p_q.integers.sub_mem hxq_mem hA_mem
            rw [← p_q.residue_eq_zero_iff_valuation_lt_one (f := ⟨x_q * q_rat ^ d - A_rat, hmem⟩)]
            change IsLocalRing.residue p_q.integers (⟨x_q * q_rat ^ d, hxq_mem⟩ - ⟨A_rat, hA_mem⟩) = 0
            rw [map_sub, hresA, sub_self]
          have hord_pos : 1 ≤ p_q.ord (x_q * q_rat ^ d - A_rat) := by
            rw [p_q.valuation_eq_exp_neg_ord hmul0, ← WithZero.exp_zero, WithZero.exp_lt_exp] at hval_lt; omega
          rw [show x_q - w_elem = (x_q * q_rat ^ d - A_rat) / q_rat ^ d from by dsimp [w_elem]; field_simp [pow_ne_zero _ hq_rat0],
            p_q.ord_div hmul0 (pow_ne_zero _ hq_rat0), p_q.ord_pow, hq_ord, mul_one]; omega
        let δ := (WittVector.verschiebung^[k]) (WittVector.mk p fun j ↦ if j = 0 then w_elem else 0)
        let w'' := w' - (WittVector.frobenius δ - δ)
        have hw''_lt (j : ℕ) (hj : j < k) : w''.coeff j = w'.coeff j := by
          dsimp [w'', δ]; rw [wittVector_iterate_verschiebung_frobenius_comm, wittVector_iterate_verschiebung_sub]
          exact (wittVector_coeff_sub_iterate_verschiebung w' _ k).1 j hj
        have hw''_k : w''.coeff k = w'.coeff k - (w_elem ^ p - w_elem) := by
          dsimp [w'', δ]; rw [wittVector_iterate_verschiebung_frobenius_comm, wittVector_iterate_verschiebung_sub,
            (wittVector_coeff_sub_iterate_verschiebung w' _ k).2, wittVector_single_frob_sub_coeff_zero]
        have hw''_ord_gt : -((p * d : ℕ) : ℤ) < p_q.ord (w''.coeff k) := by
          by_cases hw''0 : w''.coeff k = 0
          · rw [hw''0, p_q.ord_zero]; omega
          have hp_sub : (x_q - w_elem) ^ p = x_q ^ p - w_elem ^ p := by
            simpa [frobenius_def] using map_sub (frobenius (RatFunc Fq) p) x_q w_elem
          have hw''_split : w''.coeff k = (w'.coeff k - (x_q ^ p - x_q)) + ((x_q - w_elem) ^ p - (x_q - w_elem)) := by
            rw [hw''_k, hp_sub]; abel
          have hord1 : -((p * d : ℕ) : ℤ) < p_q.ord (w'.coeff k - (x_q ^ p - x_q)) := by
            have := p_q.mem_integers_iff_ord_nonneg.mp hx_mem; omega
          have hord2 : -((p * d : ℕ) : ℤ) < p_q.ord ((x_q - w_elem) ^ p - (x_q - w_elem)) := by
            by_cases hxw0 : x_q - w_elem = 0
            · rw [hxw0]; simp; omega
            by_cases hd0 : (x_q - w_elem) ^ p - (x_q - w_elem) = 0
            · rw [hd0, p_q.ord_zero]; omega
            have hmin1 : -((p * d : ℕ) : ℤ) < p_q.ord ((x_q - w_elem) ^ p) := by rw [p_q.ord_pow]; push_cast; nlinarith
            have hmin2 : -((p * d : ℕ) : ℤ) < p_q.ord (x_q - w_elem) := by push_cast; nlinarith
            rw [sub_eq_add_neg]
            have hmin := p_q.min_ord_le_ord_add (f := (x_q - w_elem) ^ p) (g := -(x_q - w_elem)) (by rwa [← sub_eq_add_neg])
            rw [p_q.ord_neg] at hmin
            exact lt_of_lt_of_le (lt_min hmin1 hmin2) hmin
          rw [hw''_split]
          exact lt_of_lt_of_le (lt_min hord1 hord2) (p_q.min_ord_le_ord_add (by rwa [← hw''_split]))
        obtain ⟨D', hD'⟩ := hqpd_dvd
        have hden_dvd : (w''.coeff k).denom ∣ (w'.coeff k).denom := by
          rw [RatFunc.denom_dvd (w'.coeff k).denom_ne_zero]
          refine ⟨(w'.coeff k).num - (A ^ p - A * q ^ ((p - 1) * d)) * D', ?_⟩
          have hwp : w_elem ^ p - w_elem =
              algebraMap Fq[X] (RatFunc Fq) (A ^ p - A * q ^ ((p - 1) * d)) / algebraMap Fq[X] (RatFunc Fq) (q ^ (p * d)) := by
            have hpow_sum : q ^ (p * d) = q ^ d * q ^ ((p - 1) * d) := by
              rw [← pow_add]; congr 1; zify [Nat.one_le_of_lt hp_gt]; ring
            dsimp [w_elem, A_rat, q_rat]
            rw [div_pow, ← pow_mul, mul_comm d p, ← map_pow, ← map_pow, ← map_pow, hpow_sum,
              map_mul, map_sub, map_pow, map_mul, map_pow]
            field_simp [RatFunc.algebraMap_ne_zero hq.ne_zero]
          rw [hw''_k, hwp, map_sub, map_mul, hD', map_mul]
          conv_lhs => rw [← RatFunc.num_div_denom (w'.coeff k), hD', map_mul]
          have hqpd_ne : algebraMap Fq[X] (RatFunc Fq) (q ^ (p * d)) ≠ 0 :=
            RatFunc.algebraMap_ne_zero (pow_ne_zero _ hq.ne_zero)
          have hden_ne : algebraMap Fq[X] (RatFunc Fq) (q ^ (p * d) * D') ≠ 0 :=
            RatFunc.algebraMap_ne_zero (hD' ▸ (w'.coeff k).denom_ne_zero)
          rw [map_mul] at hden_ne
          have hD'_ne : algebraMap Fq[X] (RatFunc Fq) D' ≠ 0 := right_ne_zero_of_mul hden_ne
          field_simp [hqpd_ne, hD'_ne]
          simp only [map_sub, map_mul, map_pow]; ring
        have hnot_dvd : ¬ q ^ (p * d) ∣ (w''.coeff k).denom := fun hdvd'' ↦ by
          by_cases hw''0 : w''.coeff k = 0
          · rw [hw''0, RatFunc.denom_zero] at hdvd''
            exact hq.not_isUnit (isUnit_of_dvd_one ((dvd_pow_self q (Nat.mul_pos (Nat.lt_trans zero_lt_one hp_gt) hd_pos).ne').trans hdvd''))
          have hmult_num : multiplicity q (w''.coeff k).num = 0 := by
            have hfin_num : FiniteMultiplicity q (w''.coeff k).num := .of_not_isUnit hq.not_isUnit (RatFunc.num_ne_zero hw''0)
            by_contra hne0
            exact hq.not_isUnit ((w''.coeff k).isCoprime_num_denom.isUnit_of_dvd' ((multiplicity_ne_zero hfin_num).mp hne0)
              (dvd_trans (dvd_pow_self q (Nat.mul_pos (Nat.lt_trans zero_lt_one hp_gt) hd_pos).ne') hdvd''))
          have hfin_den : FiniteMultiplicity q (w''.coeff k).denom := .of_not_isUnit hq.not_isUnit (w''.coeff k).denom_ne_zero
          have hord'' := TauCeti.Place.ord_adicOfIrreducible hq (f := w''.coeff k)
          rw [hmult_num, Nat.cast_zero, zero_sub] at hord''
          have hle_m := hfin_den.pow_dvd_iff_le_multiplicity.mp hdvd''
          change p_q.ord (w''.coeff k) = -(multiplicity q (w''.coeff k).denom : ℤ) at hord''
          omega
        have hdeg_lt : (w''.coeff k).denom.natDegree < (w'.coeff k).denom.natDegree := by
          refine lt_of_le_of_ne (Polynomial.natDegree_le_of_dvd hden_dvd (w'.coeff k).denom_ne_zero) fun heq ↦ hnot_dvd ?_
          rw [(Polynomial.eq_of_monic_of_dvd_of_natDegree_le (RatFunc.monic_denom _) (RatFunc.monic_denom _) hden_dvd heq.ge).symm]
          exact ⟨D', hD'⟩
        have hloc'' (q' : Fq[X]) (hq' : Irreducible q') : ∃ z_q' : WittVector p (RatFunc Fq),
            ∀ j ≤ k, (w'' - (WittVector.frobenius z_q' - z_q')).coeff j ∈ (TauCeti.Place.adicOfIrreducible hq').integers := by
          obtain ⟨z_q', hz_q'⟩ := hloc' q' hq'
          refine ⟨z_q' - δ, fun j hj ↦ ?_⟩
          rw [show w'' - (WittVector.frobenius (z_q' - δ) - (z_q' - δ)) = w' - (WittVector.frobenius z_q' - z_q') from by
            dsimp [w'']; rw [map_sub]; abel]
          exact hz_q' j hj
        obtain ⟨z_rec, hz_rec_lt, P, hP⟩ := ih (w''.coeff k).denom.natDegree (lt_of_lt_of_le hdeg_lt hdeg) w'' le_rfl
          (fun j hj q' hq' ↦ by rw [hw''_lt j hj]; exact hw'_lt j hj q' hq') hloc''
        have hsub_rec : w' - (WittVector.frobenius (δ + z_rec) - (δ + z_rec)) = w'' - (WittVector.frobenius z_rec - z_rec) := by
          dsimp [w'']; rw [map_add WittVector.frobenius]; abel
        exact ⟨δ + z_rec, fun j hj ↦ by rw [hsub_rec, hz_rec_lt j hj, hw''_lt j hj], P, by rw [hsub_rec]; exact hP⟩
  exact h_ind (w.coeff k).denom.natDegree w le_rfl hw_lt hloc

private theorem ratFunc_wittVector_infty_reduce
    {Fq : Type*} [Field Fq] [Finite Fq] {p : ℕ} [Fact p.Prime] [CharP Fq p]
    (k : ℕ) (w : WittVector p (RatFunc Fq))
    (hw_lt : ∀ j < k, ∃ c_j : Fq, w.coeff j = algebraMap Fq (RatFunc Fq) c_j)
    (hw_k : ∃ P : Fq[X], w.coeff k = algebraMap Fq[X] (RatFunc Fq) P)
    (hloc : ∃ z_inf : WittVector p (RatFunc Fq), ∀ j ≤ k,
      (w - (WittVector.frobenius z_inf - z_inf)).coeff j ∈ (TauCeti.Place.infty Fq).integers) :
    ∃ z : WittVector p (RatFunc Fq),
      (∀ j < k, (w - (WittVector.frobenius z - z)).coeff j = w.coeff j) ∧
      ∃ c_k : Fq, (w - (WittVector.frobenius z - z)).coeff k = algebraMap Fq (RatFunc Fq) c_k := by
  classical
  have h_ind : ∀ N : ℕ, ∀ w' : WittVector p (RatFunc Fq),
      (∀ j < k, ∃ c_j : Fq, w'.coeff j = algebraMap Fq (RatFunc Fq) c_j) →
      ∀ P : Fq[X], P.natDegree ≤ N → w'.coeff k = algebraMap Fq[X] (RatFunc Fq) P →
      (∃ z_inf : WittVector p (RatFunc Fq), ∀ j ≤ k,
        (w' - (WittVector.frobenius z_inf - z_inf)).coeff j ∈ (TauCeti.Place.infty Fq).integers) →
      ∃ z : WittVector p (RatFunc Fq),
        (∀ j < k, (w' - (WittVector.frobenius z - z)).coeff j = w'.coeff j) ∧
        ∃ c_k : Fq, (w' - (WittVector.frobenius z - z)).coeff k = algebraMap Fq (RatFunc Fq) c_k := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
        intro w' hw'_lt P hdeg hw'_k ⟨z_inf, hz_inf⟩
        by_cases h0 : P.natDegree = 0
        · refine ⟨0, fun _ _ ↦ by simp, P.coeff 0, ?_⟩
          simp only [map_zero, sub_zero, hw'_k]
          conv_lhs => rw [Polynomial.eq_C_of_natDegree_eq_zero h0, ← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
        have hpos : 0 < P.natDegree := Nat.pos_of_ne_zero h0
        let p_inf := TauCeti.Place.infty Fq
        have hord_neg : p_inf.ord (w'.coeff k) < 0 := by rw [hw'_k, TauCeti.Place.ord_infty, RatFunc.intDegree_polynomial]; omega
        obtain ⟨d, hd_pos, _, hw_ord_eq, _⟩ := ratFunc_wittVector_local_ord_eq p_inf k w' z_inf
          (fun j hj ↦ by obtain ⟨c_j, hc_j⟩ := hw'_lt j hj; rw [hc_j]; exact p_inf.algebraMap_mem_integers c_j)
          hord_neg hz_inf
        have hP_deg_eq : P.natDegree = p * d := by
          rw [hw'_k, TauCeti.Place.ord_infty, RatFunc.intDegree_polynomial] at hw_ord_eq
          exact Nat.cast_injective (neg_inj.mp hw_ord_eq)
        obtain ⟨b, hb⟩ := surjective_frobenius Fq p P.leadingCoeff
        have hbp : b ^ p = P.leadingCoeff := by simpa [frobenius_def] using hb
        let q_poly : Fq[X] := Polynomial.C b * Polynomial.X ^ d
        let w_elem : RatFunc Fq := algebraMap Fq[X] (RatFunc Fq) q_poly
        let P' : Fq[X] := P - (q_poly ^ p - q_poly)
        have hp_gt : 1 < p := (Fact.out : p.Prime).one_lt
        have hqp_eq : q_poly ^ p - q_poly = Polynomial.C P.leadingCoeff * Polynomial.X ^ P.natDegree - Polynomial.C b * Polynomial.X ^ d := by
          dsimp [q_poly]; rw [mul_pow, ← Polynomial.C_pow, hbp, ← pow_mul, mul_comm d p, hP_deg_eq]
        have hP'_deg : P'.natDegree < P.natDegree := by
          by_cases hP'0 : P' = 0
          · rw [hP'0, Polynomial.natDegree_zero]; exact hpos
          rw [Polynomial.natDegree_lt_iff_degree_lt hP'0, Polynomial.degree_lt_iff_coeff_zero]
          intro m hm
          rw [show P' = P - (q_poly ^ p - q_poly) from rfl, hqp_eq, Polynomial.coeff_sub, Polynomial.coeff_sub,
            Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X_pow]
          have hne_d : m ≠ d := by have : d < p * d := lt_mul_of_one_lt_left hd_pos hp_gt; omega
          rw [ite_eq_right hne_d, sub_zero]
          by_cases heq : P.natDegree = m
          · subst heq; rw [ite_eq_left rfl, Polynomial.coeff_natDegree, sub_self]
          · rw [ite_eq_right (Ne.symm heq), Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), sub_zero]
        let δ := (WittVector.verschiebung^[k]) (WittVector.mk p fun j ↦ if j = 0 then w_elem else 0)
        let w'' := w' - (WittVector.frobenius δ - δ)
        have hw''_lt (j : ℕ) (hj : j < k) : w''.coeff j = w'.coeff j := by
          dsimp [w'', δ]; rw [wittVector_iterate_verschiebung_frobenius_comm, wittVector_iterate_verschiebung_sub]
          exact (wittVector_coeff_sub_iterate_verschiebung w' _ k).1 j hj
        have hw''_k : w''.coeff k = algebraMap Fq[X] (RatFunc Fq) P' := by
          dsimp [w'', δ]; rw [wittVector_iterate_verschiebung_frobenius_comm, wittVector_iterate_verschiebung_sub,
            (wittVector_coeff_sub_iterate_verschiebung w' _ k).2, wittVector_single_frob_sub_coeff_zero, hw'_k]
          dsimp [w_elem, P']; rw [map_sub, map_sub, map_pow]
        have hloc'' : ∃ z_inf' : WittVector p (RatFunc Fq), ∀ j ≤ k,
            (w'' - (WittVector.frobenius z_inf' - z_inf')).coeff j ∈ p_inf.integers := ⟨z_inf - δ, fun j hj ↦ by
          rw [show w'' - (WittVector.frobenius (z_inf - δ) - (z_inf - δ)) = w' - (WittVector.frobenius z_inf - z_inf) from by
            dsimp [w'']; rw [map_sub]; abel]; exact hz_inf j hj⟩
        obtain ⟨z_rec, hz_rec_lt, c_k, hc_k⟩ := ih P'.natDegree (lt_of_lt_of_le hP'_deg hdeg)
          w'' (fun j hj ↦ by rw [hw''_lt j hj]; exact hw'_lt j hj) P' le_rfl hw''_k hloc''
        have hsub_rec : w' - (WittVector.frobenius (δ + z_rec) - (δ + z_rec)) = w'' - (WittVector.frobenius z_rec - z_rec) := by
          dsimp [w'']; rw [map_add WittVector.frobenius]; abel
        exact ⟨δ + z_rec, fun j hj ↦ by rw [hsub_rec, hz_rec_lt j hj, hw''_lt j hj], c_k, by rw [hsub_rec]; exact hc_k⟩
  obtain ⟨P, hP⟩ := hw_k
  exact h_ind P.natDegree w hw_lt P le_rfl hP hloc

private theorem ratFunc_wittVector_reduce
    {Fq : Type*} [Field Fq] [Finite Fq] {p : ℕ} [Fact p.Prime] [CharP Fq p]
    (r : ℕ) (v : WittVector p (RatFunc Fq))
    (hloc : ∀ p_K : TauCeti.Place Fq (RatFunc Fq), ∃ z : WittVector p (RatFunc Fq),
      ∀ i : Fin r, (v - (WittVector.frobenius z - z)).coeff i.1 ∈ p_K.integers) :
    ∃ (z : WittVector p (RatFunc Fq)) (c : WittVector p Fq),
      ∀ i : Fin r,
        (v - (WittVector.frobenius z - z)).coeff i.1 = algebraMap Fq (RatFunc Fq) (c.coeff i.1) := by
  have hbuild : ∀ k ≤ r, ∃ (z : WittVector p (RatFunc Fq)) (c_fun : ℕ → Fq),
      ∀ j < k, (v - (WittVector.frobenius z - z)).coeff j = algebraMap Fq (RatFunc Fq) (c_fun j) := by
    intro k hk
    induction k with
    | zero => exact ⟨0, fun _ ↦ 0, fun _ hj ↦ (Nat.not_lt_zero _ hj).elim⟩
    | succ k ih =>
        obtain ⟨z_k, c_k, hc_k⟩ := ih (Nat.le_of_succ_le hk)
        let w_k := v - (WittVector.frobenius z_k - z_k)
        have hloc_k (p_K : TauCeti.Place Fq (RatFunc Fq)) : ∃ z_p : WittVector p (RatFunc Fq),
            ∀ j ≤ k, (w_k - (WittVector.frobenius z_p - z_p)).coeff j ∈ p_K.integers := by
          obtain ⟨z_p, hz_p⟩ := hloc p_K
          exact ⟨z_p - z_k, fun j hj ↦ by
            rw [show w_k - (WittVector.frobenius (z_p - z_k) - (z_p - z_k)) = v - (WittVector.frobenius z_p - z_p) from by
              dsimp [w_k]; rw [map_sub]; abel]
            exact hz_p ⟨j, lt_of_le_of_lt hj hk⟩⟩
        obtain ⟨z_fin, hz_fin_lt, P_k, hP_k⟩ := ratFunc_wittVector_finite_reduce k w_k
          (fun j hj q hq ↦ by rw [hc_k j hj]; exact (TauCeti.Place.adicOfIrreducible hq).algebraMap_mem_integers _)
          (fun q hq ↦ hloc_k (TauCeti.Place.adicOfIrreducible hq))
        let w'_k := w_k - (WittVector.frobenius z_fin - z_fin)
        obtain ⟨z_inf, hz_inf_lt, c_next, hc_next⟩ := ratFunc_wittVector_infty_reduce k w'_k
          (fun j hj ↦ ⟨c_k j, by rw [hz_fin_lt j hj, hc_k j hj]⟩) ⟨P_k, hP_k⟩
          (by obtain ⟨z_inf, hz_inf⟩ := hloc_k (TauCeti.Place.infty Fq)
              exact ⟨z_inf - z_fin, fun j hj ↦ by
                rw [show w'_k - (WittVector.frobenius (z_inf - z_fin) - (z_inf - z_fin)) =
                  w_k - (WittVector.frobenius z_inf - z_inf) from by dsimp [w'_k]; rw [map_sub]; abel]
                exact hz_inf j hj⟩)
        refine ⟨z_k + z_fin + z_inf, fun j ↦ if j = k then c_next else c_k j, fun j hj ↦ ?_⟩
        rw [show v - (WittVector.frobenius (z_k + z_fin + z_inf) - (z_k + z_fin + z_inf)) =
          w'_k - (WittVector.frobenius z_inf - z_inf) from by
            dsimp [w'_k, w_k]; rw [map_add WittVector.frobenius, map_add WittVector.frobenius]; abel]
        dsimp only
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
        · rw [ite_eq_right hlt.ne, hz_inf_lt j hlt, hz_fin_lt j hlt, hc_k j hlt]
        · rw [ite_eq_left rfl, hc_next]
  obtain ⟨z, c_fun, hc⟩ := hbuild r le_rfl
  exact ⟨z, WittVector.mk p c_fun, fun i ↦ by simpa using hc i.1 i.2⟩

end WittRatFunc

section WittTrace

private theorem trace_wittVector_tower_exists
    {p : ℕ} [Fact p.Prime] {K C M : Type*} [Field K] [Field C] [Field M]
    [Algebra K C] [Algebra K M]
    [CharP K p] [CharP C p] [CharP M p]
    [FiniteDimensional K C] [FiniteDimensional K M] [IsGalois K M] :
    ∃ trW : WittVector p C →+ WittVector p K,
      (∀ u : WittVector p C, WittVector.map (algebraMap K M) (trW u) =
        ∑ ι : C →ₐ[K] M, WittVector.map ι.toRingHom u) ∧
      (∀ u : WittVector p C, trW (WittVector.frobenius u) = WittVector.frobenius (trW u)) := by
  classical
  have hinv (u : WittVector p C) (n : ℕ) :
      (∑ ι : C →ₐ[K] M, WittVector.map ι.toRingHom u).coeff n ∈ (algebraMap K M).range :=
    galois_mem_range_of_invariant fun σ ↦ by
      change (WittVector.map σ.toRingHom (∑ ι : C →ₐ[K] M, WittVector.map ι.toRingHom u)).coeff n = _
      congr 1; rw [map_sum]
      rw [Finset.sum_congr rfl fun ι _ ↦ show WittVector.map σ.toRingHom (WittVector.map ι.toRingHom u) =
        WittVector.map (σ.toAlgHom.comp ι).toRingHom u from by ext j; simp]
      exact Fintype.sum_equiv
        { toFun := fun ι ↦ σ.toAlgHom.comp ι
          invFun := fun ι ↦ σ.symm.toAlgHom.comp ι
          left_inv := fun ι ↦ by ext x; simp
          right_inv := fun ι ↦ by ext x; simp } _ _ fun _ ↦ rfl
  let trFun : WittVector p C → WittVector p K := fun u ↦ WittVector.mk p fun n ↦ (hinv u n).choose
  have hmap (u : WittVector p C) : WittVector.map (algebraMap K M) (trFun u) =
      ∑ ι : C →ₐ[K] M, WittVector.map ι.toRingHom u := by
    ext n; rw [WittVector.map_coeff, WittVector.coeff_mk]; exact (hinv u n).choose_spec
  let trW : WittVector p C →+ WittVector p K :=
    { toFun := trFun
      map_zero' := WittVector.map_injective (algebraMap K M) (algebraMap K M).injective (by simp [hmap])
      map_add' := fun a b ↦ WittVector.map_injective (algebraMap K M) (algebraMap K M).injective <| by
        rw [map_add, hmap, hmap, hmap, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun ι _ ↦ map_add (WittVector.map ι.toRingHom) a b }
  refine ⟨trW, hmap, fun u ↦ WittVector.map_injective (algebraMap K M) (algebraMap K M).injective ?_⟩
  change WittVector.map (algebraMap K M) (trFun (WittVector.frobenius u)) =
    WittVector.map (algebraMap K M) (WittVector.frobenius (trFun u))
  rw [hmap, wittVector_map_frobenius_charP, hmap, map_sum]
  exact Finset.sum_congr rfl fun ι _ ↦ wittVector_map_iterate_frobenius_charP ι.toRingHom 1 u

open scoped Classical in
private theorem card_emb_of_restrict_eq
    {Fq K C M : Type*} [Field Fq] [Field K] [Field C] [Field M]
    [Algebra Fq K] [Algebra Fq C] [Algebra Fq M]
    [Algebra K C] [Algebra K M] [Algebra C M]
    [IsScalarTower Fq K C] [IsScalarTower Fq K M] [IsScalarTower Fq C M] [IsScalarTower K C M]
    [FiniteDimensional K C] [Algebra.IsSeparable K C]
    [FiniteDimensional K M] [IsGalois K M]
    (R₀ : TauCeti.Place Fq M) (P : TauCeti.Place Fq C)
    (hPR₀ : P.restrict Fq K = R₀.restrict Fq K) :
    (Finset.univ.filter fun ι : C →ₐ[K] M ↦ ∀ c : C, c ∈ P.integers ↔ ι c ∈ R₀.integers).card =
      TauCeti.Place.ramificationIdx K P * TauCeti.Place.relativeDegree Fq K P := by
  classical
  have : FiniteDimensional C M := FiniteDimensional.right K C M
  have : Algebra.IsSeparable C M := Algebra.isSeparable_tower_top_of_isSeparable K C M
  have : IsGalois C M := IsGalois.tower_top_of_isGalois K C M
  have : Algebra.IsIntegral K C := Algebra.IsIntegral.of_finite K C
  have : Algebra.IsIntegral K M := Algebra.IsIntegral.of_finite K M
  have : Algebra.IsIntegral C M := Algebra.IsIntegral.of_finite C M
  let resC : (M ≃ₐ[K] M) → (C →ₐ[K] M) := fun σ ↦ σ.toAlgHom.comp (IsScalarTower.toAlgHom K C M)
  let H_sub : Subgroup (M ≃ₐ[K] M) :=
    { carrier := {τ | ∀ c : C, τ (algebraMap C M c) = algebraMap C M c}
      mul_mem' := fun ha hb c ↦ by simp [ha c, hb c]
      one_mem' := fun _ ↦ rfl
      inv_mem' := fun ha c ↦ by rw [AlgEquiv.coe_inv, AlgEquiv.symm_apply_eq]; exact (ha c).symm }
  let eH : H_sub ≃ (M ≃ₐ[C] M) :=
    { toFun := fun ⟨τ, hτ⟩ ↦ AlgEquiv.ofRingEquiv (f := τ.toRingEquiv) fun c ↦ hτ c
      invFun := fun τ ↦ ⟨AlgEquiv.ofRingEquiv (f := τ.toRingEquiv) fun k ↦ by
        change τ (algebraMap K M k) = algebraMap K M k
        rw [IsScalarTower.algebraMap_apply K C M, τ.commutes], fun c ↦ τ.commutes c⟩
      left_inv := fun ⟨_, _⟩ ↦ by ext; rfl
      right_inv := fun _ ↦ by ext; rfl }
  have hcard_H : Fintype.card H_sub = Module.finrank C M := by
    rw [← Nat.card_eq_fintype_card, Nat.card_congr eH, IsGalois.card_aut_eq_finrank]
  let S_emb := Finset.univ.filter fun ι : C →ₐ[K] M ↦ ∀ c : C, c ∈ P.integers ↔ ι c ∈ R₀.integers
  let S_G := Finset.univ.filter fun σ : M ≃ₐ[K] M ↦ (σ.symm • R₀).restrict Fq C = P
  have hSG_iff (σ : M ≃ₐ[K] M) : σ ∈ S_G ↔ resC σ ∈ S_emb := by
    simp only [S_G, S_emb, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hP c
      rw [← hP, TauCeti.Place.mem_integers_restrict_iff, TauCeti.Place.mem_integers_iff,
        TauCeti.Place.valuation_smul, ← TauCeti.Place.mem_integers_iff]; simp [resC]
    · intro hiff; apply TauCeti.Place.integers_injective; ext c
      rw [TauCeti.Place.mem_integers_restrict_iff, TauCeti.Place.mem_integers_iff,
        TauCeti.Place.valuation_smul, ← TauCeti.Place.mem_integers_iff]; exact (hiff c).symm
  have hcard_G_emb : S_G.card = S_emb.card * Fintype.card H_sub := by
    rw [show S_G = Finset.univ.filter fun σ : M ≃ₐ[K] M ↦ resC σ ∈ S_emb from by
      ext σ; simpa [Finset.mem_filter] using hSG_iff σ]
    rw [Finset.card_eq_sum_card_fiberwise (f := resC)
      (s := Finset.univ.filter fun σ : M ≃ₐ[K] M ↦ resC σ ∈ S_emb) (t := S_emb)
      (fun _ hσ ↦ (Finset.mem_filter.mp hσ).2), Finset.sum_congr rfl fun ι hι ↦ ?_,
      Finset.sum_const, smul_eq_mul]
    obtain ⟨σ₀, rfl⟩ : ∃ σ₀ : M ≃ₐ[K] M, resC σ₀ = ι :=
      ⟨AlgEquiv.ofBijective (ι.liftNormal M) (AlgHom.normal_bijective K M M _),
        by ext c; exact ι.liftNormal_commutes M c⟩
    let e_fib : {σ : M ≃ₐ[K] M // σ ∈ (Finset.univ.filter fun σ ↦ resC σ ∈ S_emb).filter
        fun σ ↦ resC σ = resC σ₀} ≃ H_sub :=
      { toFun := fun ⟨σ, hσ⟩ ↦ ⟨σ₀.symm * σ, fun c ↦ by
          have := congrArg (fun f : C →ₐ[K] M ↦ f c) (Finset.mem_filter.mp hσ).2
          simpa [resC] using congrArg σ₀.symm this⟩
        invFun := fun ⟨τ, hτ⟩ ↦ ⟨σ₀ * τ, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by
            rwa [show resC (σ₀ * τ) = resC σ₀ from by ext c; simp [resC, AlgEquiv.mul_apply, hτ c]]⟩,
          by ext c; simp [resC, AlgEquiv.mul_apply, hτ c]⟩⟩
        left_inv := fun ⟨σ, _⟩ ↦ Subtype.ext (mul_inv_cancel_left σ₀ σ)
        right_inv := fun ⟨τ, _⟩ ↦ Subtype.ext (inv_mul_cancel_left σ₀ τ) }
    rw [← Fintype.card_coe]; exact Fintype.card_congr e_fib
  have hfin_P := TauCeti.Place.finite_setOf_restrict_eq (k' := Fq) (F' := M) Fq C P
  let S_M := hfin_P.toFinset
  have hSG_M : S_G.card = ∑ R ∈ S_M, (Finset.univ.filter fun σ : M ≃ₐ[K] M ↦ σ.symm • R₀ = R).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun σ : M ≃ₐ[K] M ↦ σ.symm • R₀) (s := S_G) (t := S_M)
      fun σ hσ ↦ by simpa [S_M, hfin_P.mem_toFinset] using (Finset.mem_filter.mp (Finset.mem_coe.mp hσ)).2]
    refine Finset.sum_congr rfl fun R hR ↦ congrArg Finset.card ?_
    ext σ; simp only [Finset.mem_filter, S_G, Finset.mem_univ, true_and, and_iff_right_iff_imp]
    intro hRσ; rw [hRσ]; exact hfin_P.mem_toFinset.mp hR
  have hstab_card : Nat.card (MulAction.stabilizer (M ≃ₐ[K] M) R₀) =
      TauCeti.Place.ramificationIdx K R₀ * TauCeti.Place.relativeDegree Fq K R₀ := by
    have hpos : 0 < {Q : TauCeti.Place Fq M | Q.restrict Fq K = R₀.restrict Fq K}.ncard := by
      rw [Set.ncard_pos (TauCeti.Place.finite_setOf_restrict_eq (k' := Fq) (F' := M) Fq K (R₀.restrict Fq K))]
      exact ⟨R₀, rfl⟩
    exact Nat.eq_of_mul_eq_mul_left hpos
      ((TauCeti.Place.ncard_mul_card_stabilizer_eq_finrank (k := Fq) (F := K) R₀).trans
        (TauCeti.Place.ncard_mul_ramificationIdx_mul_relativeDegree_eq_finrank (k := Fq) (F := K) R₀).symm)
  have hcoset_card (R : TauCeti.Place Fq M) (hR : R ∈ S_M) :
      (Finset.univ.filter fun σ : M ≃ₐ[K] M ↦ σ.symm • R₀ = R).card =
        TauCeti.Place.ramificationIdx K R₀ * TauCeti.Place.relativeDegree Fq K R₀ := by
    have hRK : R.restrict Fq K = R₀.restrict Fq K := by
      rw [← TauCeti.Place.restrict_restrict (k₀ := Fq) (F₀ := K) (k₁ := Fq) (F₁ := C) R,
        hfin_P.mem_toFinset.mp hR, hPR₀]
    obtain ⟨σ_R, hσ_R⟩ := TauCeti.Place.exists_smul_eq_of_restrict_eq hRK.symm
    let e_coset : {σ : M ≃ₐ[K] M // σ ∈ Finset.univ.filter fun σ ↦ σ.symm • R₀ = R} ≃
        MulAction.stabilizer (M ≃ₐ[K] M) R₀ :=
      { toFun := fun ⟨σ, hσ⟩ ↦ ⟨σ * σ_R, by
          rw [MulAction.mem_stabilizer_iff, mul_smul, hσ_R, ← (Finset.mem_filter.mp hσ).2]
          exact smul_inv_smul σ R₀⟩
        invFun := fun ⟨τ, hτ⟩ ↦ ⟨τ * σ_R.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          change (τ * σ_R⁻¹)⁻¹ • R₀ = R
          rw [mul_inv_rev, inv_inv, mul_smul, inv_smul_eq_iff.mpr (MulAction.mem_stabilizer_iff.mp hτ).symm, hσ_R]⟩⟩
        left_inv := fun ⟨σ, _⟩ ↦ Subtype.ext (mul_inv_cancel_right σ σ_R)
        right_inv := fun ⟨τ, _⟩ ↦ Subtype.ext (inv_mul_cancel_right τ σ_R) }
    rw [← Fintype.card_coe, Fintype.card_congr e_coset, ← Nat.card_eq_fintype_card, hstab_card]
  have hfund_sum : ∑ R ∈ S_M, (TauCeti.Place.ramificationIdx K R * TauCeti.Place.relativeDegree Fq K R) =
      Module.finrank C M * (TauCeti.Place.ramificationIdx K P * TauCeti.Place.relativeDegree Fq K P) := by
    have hterm (R : TauCeti.Place Fq M) (hR : R ∈ S_M) :
        TauCeti.Place.ramificationIdx K R * TauCeti.Place.relativeDegree Fq K R =
          (TauCeti.Place.ramificationIdx C R * TauCeti.Place.relativeDegree Fq C R) *
            (TauCeti.Place.ramificationIdx K P * TauCeti.Place.relativeDegree Fq K P) := by
      rw [TauCeti.Place.ramificationIdx_restrict_mul (k₁ := Fq) (F₁ := C) R,
        TauCeti.Place.relativeDegree_restrict_mul (k₀ := Fq) (F₀ := K) (k₁ := Fq) (F₁ := C) R,
        hfin_P.mem_toFinset.mp hR]; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul,
      TauCeti.Place.sum_ramificationIdx_mul_relativeDegree_eq_finrank_of_isSeparable Fq C P fun R ↦ hfin_P.mem_toFinset]
  have hSG_eq : S_G.card = Module.finrank C M *
      (TauCeti.Place.ramificationIdx K P * TauCeti.Place.relativeDegree Fq K P) := by
    rw [hSG_M, Finset.sum_congr rfl hcoset_card, ← hfund_sum]
    refine Finset.sum_congr rfl fun R hR ↦ ?_
    have hRK : R.restrict Fq K = R₀.restrict Fq K := by
      rw [← TauCeti.Place.restrict_restrict (k₀ := Fq) (F₀ := K) (k₁ := Fq) (F₁ := C) R,
        hfin_P.mem_toFinset.mp hR, hPR₀]
    rw [TauCeti.Place.ramificationIdx_eq_of_restrict_eq hRK, TauCeti.Place.relativeDegree_eq_of_restrict_eq hRK]
  rw [hcard_H] at hcard_G_emb
  exact Nat.eq_of_mul_eq_mul_right Module.finrank_pos (hcard_G_emb.symm.trans (hSG_eq.trans (mul_comm _ _)))

private noncomputable def restrictIntHom {Fq K C : Type*} [Field Fq] [Field K] [Field C]
    [Algebra Fq K] [Algebra Fq C] [Algebra K C] [IsScalarTower Fq K C] [Algebra.IsIntegral K C]
    (p_K : TauCeti.Place Fq K) (P : TauCeti.Place Fq C) (hP : P.restrict Fq K = p_K) :
    p_K.integers →+* P.integers :=
  valSubringHom p_K.integers P.integers (algebraMap K C)
    fun _ hx ↦ (hP ▸ TauCeti.Place.mem_integers_restrict_iff Fq K P _).mp hx

private theorem isLocalHom_restrictIntHom {Fq K C : Type*} [Field Fq] [Field K] [Field C]
    [Algebra Fq K] [Algebra Fq C] [Algebra K C] [IsScalarTower Fq K C] [Algebra.IsIntegral K C]
    (p_K : TauCeti.Place Fq K) (P : TauCeti.Place Fq C) (hP : P.restrict Fq K = p_K) :
    IsLocalHom (restrictIntHom p_K P hP) :=
  isLocalHom_valSubring p_K.integers P.integers (algebraMap K C) (restrictIntHom p_K P hP)
    (fun _ ↦ rfl) fun x ↦ hP ▸ TauCeti.Place.mem_integers_restrict_iff Fq K P x

private noncomputable def restrictResMap {Fq K C : Type*} [Field Fq] [Field K] [Field C]
    [Algebra Fq K] [Algebra Fq C] [Algebra K C] [IsScalarTower Fq K C] [Algebra.IsIntegral K C]
    (p_K : TauCeti.Place Fq K) (P : TauCeti.Place Fq C) (hP : P.restrict Fq K = p_K) :
    p_K.ResidueField →+* P.ResidueField :=
  haveI := isLocalHom_restrictIntHom p_K P hP
  IsLocalRing.ResidueField.map (restrictIntHom p_K P hP)

private theorem restrictResMap_residue {Fq K C : Type*} [Field Fq] [Field K] [Field C]
    [Algebra Fq K] [Algebra Fq C] [Algebra K C] [IsScalarTower Fq K C] [Algebra.IsIntegral K C]
    (p_K : TauCeti.Place Fq K) (P : TauCeti.Place Fq C) (hP : P.restrict Fq K = p_K)
    (x : p_K.integers) :
    restrictResMap p_K P hP (IsLocalRing.residue p_K.integers x) =
      IsLocalRing.residue P.integers (restrictIntHom p_K P hP x) := by
  have := isLocalHom_restrictIntHom p_K P hP
  exact IsLocalRing.ResidueField.map_residue (restrictIntHom p_K P hP) x

private theorem finrank_residueField_of_restrict_eq
    {Fq K C : Type*} [Field Fq] [Field K] [Field C]
    [Algebra Fq K] [Algebra Fq C] [Algebra K C] [IsScalarTower Fq K C]
    [Algebra.IsIntegral K C]
    (p_K : TauCeti.Place Fq K) (P : TauCeti.Place Fq C) (hP : P.restrict Fq K = p_K) :
    @Module.finrank p_K.ResidueField P.ResidueField _ _ (restrictResMap p_K P hP).toAlgebra.toModule =
      TauCeti.Place.relativeDegree Fq K P := by
  subst hP
  have hring : restrictResMap (P.restrict Fq K) P rfl = algebraMap (P.restrict Fq K).ResidueField P.ResidueField := by
    ext z; obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective z
    rw [restrictResMap_residue, IsLocalRing.ResidueField.algebraMap_residue]; rfl
  rw [TauCeti.Place.relativeDegree_def Fq K P]
  have hmod : (restrictResMap (P.restrict Fq K) P rfl).toAlgebra.toModule =
      (inferInstance : Module (P.restrict Fq K).ResidueField P.ResidueField) :=
    Module.ext' _ _ fun c x ↦ by
      obtain ⟨c, rfl⟩ := IsLocalRing.residue_surjective c
      obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective x
      change restrictResMap (P.restrict Fq K) P rfl (IsLocalRing.residue _ c) * IsLocalRing.residue _ x = _
      rw [hring, IsLocalRing.ResidueField.algebraMap_residue, ← map_mul, ← Algebra.smul_def c x]; rfl
  rw [hmod]

private theorem sum_range_mul_eq {α : Type*} [AddCommMonoid α] (n f : ℕ) (g : ℕ → α) :
    ∑ j ∈ Finset.range f, ∑ k ∈ Finset.range n, g (k + j * n) = ∑ m ∈ Finset.range (n * f), g m := by
  induction f with
  | zero => simp
  | succ f ih =>
      rw [Finset.sum_range_succ, ih, Nat.mul_succ, Finset.sum_range_add, mul_comm f n]
      exact congrArg _ (Finset.sum_congr rfl fun k _ ↦ by rw [add_comm k (n * f)])

private noncomputable def embResRingHom {Fq K C M : Type*} [Field Fq] [Field K] [Field C] [Field M]
    [Algebra Fq C] [Algebra Fq M] [Algebra K C] [Algebra K M]
    (R₀ : TauCeti.Place Fq M) (P : TauCeti.Place Fq C)
    (ι : C →ₐ[K] M) (hι : ∀ c : C, c ∈ P.integers ↔ ι c ∈ R₀.integers) :
    P.ResidueField →+* R₀.ResidueField :=
  let ι_int := valSubringHom P.integers R₀.integers ι.toRingHom fun x hx ↦ (hι x).mp hx
  haveI : IsLocalHom ι_int := isLocalHom_valSubring P.integers R₀.integers ι.toRingHom ι_int (fun _ ↦ rfl) hι
  IsLocalRing.ResidueField.map ι_int

private noncomputable def embResHom {Fq K C M : Type*} [Field Fq] [Field K] [Field C] [Field M]
    [Algebra Fq K] [Algebra Fq C] [Algebra Fq M] [Algebra K C] [Algebra K M]
    [IsScalarTower Fq K C] [IsScalarTower Fq K M]
    [Algebra.IsIntegral K C] [Algebra.IsIntegral K M]
    (R₀ : TauCeti.Place Fq M) (P : TauCeti.Place Fq C) (hPR₀ : P.restrict Fq K = R₀.restrict Fq K)
    (ι : C →ₐ[K] M) (hι : ∀ c : C, c ∈ P.integers ↔ ι c ∈ R₀.integers) :
    @AlgHom (R₀.restrict Fq K).ResidueField P.ResidueField R₀.ResidueField _ _ _
      (restrictResMap (R₀.restrict Fq K) P hPR₀).toAlgebra _ :=
  let ι_int := valSubringHom P.integers R₀.integers ι.toRingHom fun x hx ↦ (hι x).mp hx
  haveI : IsLocalHom ι_int := isLocalHom_valSubring P.integers R₀.integers ι.toRingHom ι_int (fun _ ↦ rfl) hι
  letI : Algebra (R₀.restrict Fq K).ResidueField P.ResidueField := (restrictResMap (R₀.restrict Fq K) P hPR₀).toAlgebra
  { toRingHom := embResRingHom R₀ P ι hι
    commutes' := fun z ↦ by
      obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective z
      change IsLocalRing.ResidueField.map ι_int (restrictResMap (R₀.restrict Fq K) P hPR₀ (IsLocalRing.residue _ a)) =
        algebraMap (R₀.restrict Fq K).ResidueField R₀.ResidueField (IsLocalRing.residue _ a)
      rw [restrictResMap_residue, IsLocalRing.ResidueField.map_residue, IsLocalRing.ResidueField.algebraMap_residue]
      refine congrArg (IsLocalRing.residue R₀.integers) (Subtype.ext ?_)
      change ι (algebraMap K C a.1) = ((algebraMap (R₀.restrict Fq K).integers R₀.integers a : R₀.integers) : M)
      rw [TauCeti.Place.coe_algebraMap_integers, ι.commutes] }

private theorem embResHom_residue {Fq K C M : Type*} [Field Fq] [Field K] [Field C] [Field M]
    [Algebra Fq K] [Algebra Fq C] [Algebra Fq M] [Algebra K C] [Algebra K M]
    [IsScalarTower Fq K C] [IsScalarTower Fq K M]
    [Algebra.IsIntegral K C] [Algebra.IsIntegral K M]
    (R₀ : TauCeti.Place Fq M) (P : TauCeti.Place Fq C) (hPR₀ : P.restrict Fq K = R₀.restrict Fq K)
    (ι : C →ₐ[K] M) (hι : ∀ c : C, c ∈ P.integers ↔ ι c ∈ R₀.integers) (x : P.integers) :
    embResHom R₀ P hPR₀ ι hι (IsLocalRing.residue P.integers x) =
      IsLocalRing.residue R₀.integers ⟨ι x.1, (hι x.1).mp x.2⟩ := by
  let ι_int := valSubringHom P.integers R₀.integers ι.toRingHom fun y hy ↦ (hι y).mp hy
  have : IsLocalHom ι_int := isLocalHom_valSubring P.integers R₀.integers ι.toRingHom ι_int (fun _ ↦ rfl) hι
  exact IsLocalRing.ResidueField.map_residue ι_int x

open scoped Classical in
private theorem sum_emb_residueField_witt_trace
    {Fq K C M : Type*} [Field Fq] [Finite Fq] [Field K] [Field C] [Field M]
    [Algebra Fq K] [Algebra Fq C] [Algebra Fq M]
    [Algebra K C] [Algebra K M] [Algebra C M]
    [IsScalarTower Fq K C] [IsScalarTower Fq K M] [IsScalarTower Fq C M] [IsScalarTower K C M]
    (hK : TauCeti.IsFunctionField Fq K) (hC : TauCeti.IsFunctionField Fq C)
    (hM : TauCeti.IsFunctionField Fq M)
    [FiniteDimensional K C] [Algebra.IsSeparable K C]
    [FiniteDimensional K M] [IsGalois K M]
    {p : ℕ} [Fact p.Prime] [CharP Fq p] (s : ℕ) (hcard_Fq : Nat.card Fq = p ^ s)
    (R₀ : TauCeti.Place Fq M) (P : TauCeti.Place Fq C)
    (hPR₀ : P.restrict Fq K = R₀.restrict Fq K)
    (u_P_bar : WittVector p P.ResidueField) :
    let p_K := R₀.restrict Fq K
    letI : Algebra p_K.ResidueField P.ResidueField := (restrictResMap p_K P hPR₀).toAlgebra
    ∃ τ₀ : P.ResidueField →ₐ[p_K.ResidueField] R₀.ResidueField,
      (∀ c : Fq, τ₀ (algebraMap Fq P.ResidueField c) = algebraMap Fq R₀.ResidueField c) ∧
      ∑ k ∈ Finset.range (s * p_K.degree), (WittVector.frobenius^[k])
        (∑ ι ∈ (Finset.univ.filter (fun ι : C →ₐ[K] M ↦
            ∀ c : C, c ∈ P.integers ↔ ι c ∈ R₀.integers)).attach,
          WittVector.map (embResRingHom R₀ P ι.1 (Finset.mem_filter.mp ι.2).2) u_P_bar) =
        TauCeti.Place.ramificationIdx K P •
          WittVector.map τ₀.toRingHom
            (∑ m ∈ Finset.range (s * P.degree), (WittVector.frobenius^[m]) u_P_bar) := by
  classical
  have : Algebra.IsIntegral K C := Algebra.IsIntegral.of_finite K C
  have : Algebra.IsIntegral K M := Algebra.IsIntegral.of_finite K M
  let p_K := R₀.restrict Fq K
  let : Algebra p_K.ResidueField P.ResidueField := (restrictResMap p_K P hPR₀).toAlgebra
  have : CharP p_K.ResidueField p := charP_of_injective_algebraMap (algebraMap Fq p_K.ResidueField).injective p
  have : CharP P.ResidueField p := charP_of_injective_algebraMap (algebraMap Fq P.ResidueField).injective p
  have : CharP R₀.ResidueField p := charP_of_injective_algebraMap (algebraMap Fq R₀.ResidueField).injective p
  have : Finite p_K.ResidueField := finite_residueField hK p_K
  have : Finite P.ResidueField := finite_residueField hC P
  have : Finite R₀.ResidueField := finite_residueField hM R₀
  have : FiniteDimensional p_K.ResidueField R₀.ResidueField :=
    TauCeti.Place.finiteDimensional_residueField_restrict Fq K R₀
  have : Normal p_K.ResidueField R₀.ResidueField := finiteField_normal p_K.ResidueField R₀.ResidueField
  have : Algebra.IsSeparable p_K.ResidueField R₀.ResidueField := inferInstance
  have : IsGalois p_K.ResidueField R₀.ResidueField := inferInstance
  let S_P := Finset.univ.filter fun ι : C →ₐ[K] M ↦ ∀ c : C, c ∈ P.integers ↔ ι c ∈ R₀.integers
  have hSP_card : S_P.card = TauCeti.Place.ramificationIdx K P * TauCeti.Place.relativeDegree Fq K P :=
    card_emb_of_restrict_eq R₀ P hPR₀
  obtain ⟨ι₀, hι₀⟩ := Finset.card_pos.mp
    (hSP_card ▸ mul_pos (TauCeti.Place.ramificationIdx_pos K P) (TauCeti.Place.one_le_relativeDegree Fq K P))
  let Φ : {ι : C →ₐ[K] M // ι ∈ S_P} → (P.ResidueField →ₐ[p_K.ResidueField] R₀.ResidueField) :=
    fun ⟨ι, hι⟩ ↦ embResHom R₀ P hPR₀ ι (Finset.mem_filter.mp hι).2
  let τ₀ : P.ResidueField →ₐ[p_K.ResidueField] R₀.ResidueField := Φ ⟨ι₀, hι₀⟩
  have hfinrank_P : Module.finrank p_K.ResidueField P.ResidueField = TauCeti.Place.relativeDegree Fq K P :=
    finrank_residueField_of_restrict_eq p_K P hPR₀
  have hdvd_finrank : Module.finrank p_K.ResidueField P.ResidueField ∣ Module.finrank p_K.ResidueField R₀.ResidueField :=
    (FiniteField.nonempty_algHom_iff_finrank_dvd (F := p_K.ResidueField) (K := P.ResidueField) (L := R₀.ResidueField)).mp ⟨τ₀⟩
  let : Fintype (P.ResidueField →ₐ[p_K.ResidueField] R₀.ResidueField) := Fintype.ofFinite _
  have hcard_Hom : Fintype.card (P.ResidueField →ₐ[p_K.ResidueField] R₀.ResidueField) = TauCeti.Place.relativeDegree Fq K P := by
    rw [Fintype.card_eq_nat_card, FiniteField.natCard_algHom_of_finrank_dvd hdvd_finrank, hfinrank_P]
  have hfib_eq (τ : P.ResidueField →ₐ[p_K.ResidueField] R₀.ResidueField) :
      (Finset.univ.filter fun ι : {ι : C →ₐ[K] M // ι ∈ S_P} ↦ Φ ι = τ).card =
        (Finset.univ.filter fun ι : {ι : C →ₐ[K] M // ι ∈ S_P} ↦ Φ ι = τ₀).card := by
    algebraize [τ₀.toRingHom]
    have : IsScalarTower p_K.ResidueField P.ResidueField R₀.ResidueField :=
      IsScalarTower.of_algebraMap_eq fun c ↦ (τ₀.commutes c).symm
    let γ : R₀.ResidueField ≃ₐ[p_K.ResidueField] R₀.ResidueField :=
      AlgEquiv.ofBijective (τ.liftNormal R₀.ResidueField)
        (AlgHom.normal_bijective p_K.ResidueField R₀.ResidueField R₀.ResidueField _)
    have hγτ₀ : γ.toAlgHom.comp τ₀ = τ := by ext z; exact τ.liftNormal_commutes R₀.ResidueField z
    obtain ⟨σ, hσ⟩ := residueAut_surjective K R₀ γ
    let e_fib : {ι : {ι : C →ₐ[K] M // ι ∈ S_P} // Φ ι = τ₀} ≃
        {ι : {ι : C →ₐ[K] M // ι ∈ S_P} // Φ ι = τ} :=
      { toFun := fun ⟨⟨ι, hι⟩, hΦ⟩ ↦
          ⟨⟨(σ.1 : M ≃ₐ[K] M).toAlgHom.comp ι, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun c ↦ by
            rw [(Finset.mem_filter.mp hι).2 c]
            exact (TauCeti.Place.mem_integers_decompositionSubgroup_apply K R₀ σ).symm⟩⟩, by
            ext z; obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective z
            change embResHom R₀ P hPR₀ ((σ.1 : M ≃ₐ[K] M).toAlgHom.comp ι) _ (IsLocalRing.residue P.integers x) =
              τ (IsLocalRing.residue P.integers x)
            rw [embResHom_residue]; conv_rhs => rw [← hγτ₀, AlgHom.coe_comp, Function.comp_apply, ← hΦ, AlgEquiv.coe_toAlgHom]
            rw [embResHom_residue, ← hσ, residueAut_residue]; rfl⟩
        invFun := fun ⟨⟨ι, hι⟩, hΦ⟩ ↦
          ⟨⟨(σ⁻¹.1 : M ≃ₐ[K] M).toAlgHom.comp ι, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun c ↦ by
            rw [(Finset.mem_filter.mp hι).2 c]
            exact (TauCeti.Place.mem_integers_decompositionSubgroup_apply K R₀ σ⁻¹).symm⟩⟩, by
            ext z; obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective z
            change embResHom R₀ P hPR₀ ((σ⁻¹.1 : M ≃ₐ[K] M).toAlgHom.comp ι) _ (IsLocalRing.residue P.integers x) =
              τ₀ (IsLocalRing.residue P.integers x)
            rw [embResHom_residue]; apply γ.injective; rw [← hσ]
            change (residueAut K R₀ σ) (IsLocalRing.residue R₀.integers ⟨(σ⁻¹.1 : M ≃ₐ[K] M) (ι x.1), _⟩) = _
            rw [residueAut_residue]
            have hsimp : σ • (⟨(σ⁻¹.1 : M ≃ₐ[K] M) (ι x.1),
                (TauCeti.Place.mem_integers_decompositionSubgroup_apply K R₀ σ⁻¹).mpr
                  (((Finset.mem_filter.mp hι).2 x.1).mp x.2)⟩ : R₀.integers) =
                ⟨ι x.1, ((Finset.mem_filter.mp hι).2 x.1).mp x.2⟩ :=
              Subtype.ext ((mul_smul σ σ⁻¹ (ι x.1)).symm.trans (by simp))
            rw [hsimp, ← embResHom_residue R₀ P hPR₀ ι (Finset.mem_filter.mp hι).2 x, hσ]
            change Φ ⟨ι, hι⟩ _ = (γ.toAlgHom.comp τ₀) _; rw [hΦ, hγτ₀]⟩
        left_inv := fun ⟨⟨ι, _⟩, _⟩ ↦ Subtype.ext (Subtype.ext (by
          ext c; change (σ⁻¹.1 : M ≃ₐ[K] M) ((σ.1 : M ≃ₐ[K] M) (ι c)) = ι c
          exact (mul_smul σ⁻¹ σ (ι c)).symm.trans (by simp)))
        right_inv := fun ⟨⟨ι, _⟩, _⟩ ↦ Subtype.ext (Subtype.ext (by
          ext c; change (σ.1 : M ≃ₐ[K] M) ((σ⁻¹.1 : M ≃ₐ[K] M) (ι c)) = ι c
          exact (mul_smul σ σ⁻¹ (ι c)).symm.trans (by simp))) }
    rw [← Fintype.card_subtype, ← Fintype.card_subtype]; exact (Fintype.card_congr e_fib).symm
  let c_P := (Finset.univ.filter fun ι : {ι : C →ₐ[K] M // ι ∈ S_P} ↦ Φ ι = τ₀).card
  have hc_P : c_P = TauCeti.Place.ramificationIdx K P := by
    have hsum := Finset.card_eq_sum_card_fiberwise (f := Φ)
      (s := (Finset.univ : Finset {ι : C →ₐ[K] M // ι ∈ S_P}))
      (t := (Finset.univ : Finset (P.ResidueField →ₐ[p_K.ResidueField] R₀.ResidueField)))
      (fun _ _ ↦ Finset.mem_univ _)
    rw [Finset.card_univ, Fintype.card_coe, hSP_card, Finset.sum_congr rfl fun τ _ ↦ hfib_eq τ,
      Finset.sum_const, Finset.card_univ, hcard_Hom, smul_eq_mul, mul_comm] at hsum
    exact Nat.eq_of_mul_eq_mul_left (TauCeti.Place.one_le_relativeDegree Fq K P) hsum.symm
  let n_K := s * p_K.degree
  let f := TauCeti.Place.relativeDegree Fq K P
  have hcard_pK : Nat.card p_K.ResidueField = p ^ n_K := by rw [natCard_residueField hK p_K, hcard_Fq, ← pow_mul]
  have hcard_P : Nat.card P.ResidueField = p ^ (n_K * f) := by
    have h := natCard_residueField hC P
    rw [hcard_Fq, ← pow_mul, TauCeti.Place.degree_eq_degree_restrict_mul_relativeDegree Fq K P, hPR₀] at h
    simpa [n_K, f, mul_assoc] using h
  let : Fintype p_K.ResidueField := Fintype.ofFinite _
  let : Fintype P.ResidueField := Fintype.ofFinite _
  let Frob_P : P.ResidueField ≃ₐ[p_K.ResidueField] P.ResidueField :=
    AlgEquiv.ofBijective
      { toRingHom := iterateFrobenius P.ResidueField p n_K
        commutes' := fun c ↦ by
          change iterateFrobenius P.ResidueField p n_K (algebraMap p_K.ResidueField P.ResidueField c) = _
          rw [iterateFrobenius_def, ← map_pow, ← hcard_pK, Nat.card_eq_fintype_card, FiniteField.pow_card] }
      ((Finite.injective_iff_bijective).mp (RingHom.injective _))
  have hFrob_pow (m : ℕ) (x : P.ResidueField) : (Frob_P ^ m) x = x ^ (p ^ (n_K * m)) := by
    induction m with
    | zero => simp
    | succ m ih =>
        rw [pow_succ', AlgEquiv.mul_apply, ih]
        change iterateFrobenius P.ResidueField p n_K (x ^ (p ^ (n_K * m))) = _
        rw [iterateFrobenius_def, ← pow_mul, ← pow_add, Nat.mul_succ]
  let g_hom : Fin f → (P.ResidueField →ₐ[p_K.ResidueField] R₀.ResidueField) :=
    fun j ↦ τ₀.comp (Frob_P ^ (j : ℕ)).toAlgHom
  have hg_inj : Function.Injective g_hom := by
    have hle_imp (i j : Fin f) (hle : i.1 ≤ j.1) (hij : g_hom i = g_hom j) : i = j := by
      by_contra hne
      let m := j.1 - i.1
      have hm_pos : 0 < m := Nat.sub_pos_of_lt (lt_of_le_of_ne hle (Fin.val_ne_of_ne hne))
      have hfix (x : P.ResidueField) : x ^ (p ^ (n_K * m)) = x := by
        have hid := τ₀.injective (DFunLike.congr_fun hij x)
        change (Frob_P ^ i.1) x = (Frob_P ^ j.1) x at hid
        have hj_split : (Frob_P ^ j.1) x = (Frob_P ^ i.1) ((Frob_P ^ m) x) := by
          rw [← AlgEquiv.mul_apply, ← pow_add, show i.1 + m = j.1 from by omega]
        rw [hj_split] at hid
        exact (hFrob_pow m x).symm.trans ((Frob_P ^ i.1).injective hid.symm)
      have hn_K_pos : 0 < n_K := by
        have hs_pos : 0 < s := by
          by_contra h0; have : Nat.card Fq = 1 := by rw [hcard_Fq, show s = 0 from by omega, pow_zero]
          let := Fintype.ofFinite Fq
          have h2 : 1 < Nat.card Fq := by rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card
          omega
        exact mul_pos hs_pos (by rw [TauCeti.Place.degree_eq_finrank]; exact Module.finrank_pos)
      have hq_gt : 1 < p ^ (n_K * m) := one_lt_pow₀ (Fact.out : p.Prime).one_lt (mul_pos hn_K_pos hm_pos).ne'
      let poly : P.ResidueField[X] := Polynomial.X ^ (p ^ (n_K * m)) - Polynomial.X
      have hcard_le : Fintype.card P.ResidueField ≤ p ^ (n_K * m) := by
        have hsub : (Finset.univ : Finset P.ResidueField) ⊆ poly.roots.toFinset := fun x _ ↦ by
          rw [Multiset.mem_toFinset, Polynomial.mem_roots (Polynomial.X_pow_sub_X_ne_zero hq_gt),
            Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, hfix x, sub_self]
        have h2 := ((Finset.card_le_card hsub).trans (Multiset.toFinset_card_le _)).trans (Polynomial.card_roots' poly)
        have hdeg_poly : poly.natDegree = p ^ (n_K * m) := by
          dsimp [poly]; rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by simpa using hq_gt), Polynomial.natDegree_X_pow]
        rwa [Finset.card_univ, hdeg_poly] at h2
      rw [← Nat.card_eq_fintype_card, hcard_P] at hcard_le
      have hmul := Nat.le_of_mul_le_mul_left ((Nat.pow_le_pow_iff_right (Fact.out : p.Prime).one_lt).mp hcard_le) hn_K_pos
      omega
    intro i j hij; rcases le_total i.1 j.1 with hle | hle <;> [exact hle_imp i j hle hij; exact (hle_imp j i hle hij.symm).symm]
  let e_hom : Fin f ≃ (P.ResidueField →ₐ[p_K.ResidueField] R₀.ResidueField) :=
    Equiv.ofBijective g_hom ((Fintype.bijective_iff_injective_and_card g_hom).mpr ⟨hg_inj, by rw [Fintype.card_fin, hcard_Hom]⟩)
  have hτ₀_fq (c : Fq) : τ₀ (algebraMap Fq P.ResidueField c) = algebraMap Fq R₀.ResidueField c := by
    have hc1 : algebraMap Fq P.ResidueField c = algebraMap p_K.ResidueField P.ResidueField (algebraMap Fq p_K.ResidueField c) := by
      rw [IsScalarTower.algebraMap_apply Fq p_K.integers p_K.ResidueField, IsLocalRing.ResidueField.algebraMap_eq,
        RingHom.algebraMap_toAlgebra]
      change _ = restrictResMap p_K P hPR₀ (IsLocalRing.residue p_K.integers (algebraMap Fq p_K.integers c))
      rw [restrictResMap_residue, IsScalarTower.algebraMap_apply Fq P.integers P.ResidueField, IsLocalRing.ResidueField.algebraMap_eq]
      refine congrArg (IsLocalRing.residue P.integers) (Subtype.ext ?_)
      change algebraMap Fq C c = algebraMap K C ((algebraMap Fq p_K.integers c : p_K.integers) : K)
      rw [TauCeti.Place.coe_algebraMap_constants, ← IsScalarTower.algebraMap_apply Fq K C]
    rw [hc1, τ₀.commutes]; exact (IsScalarTower.algebraMap_apply Fq p_K.ResidueField R₀.ResidueField c).symm
  refine ⟨τ₀, hτ₀_fq, ?_⟩
  have hsum_SP : (∑ ι ∈ S_P.attach, WittVector.map (embResRingHom R₀ P ι.1 (Finset.mem_filter.mp ι.2).2) u_P_bar) =
      c_P • ∑ j ∈ Finset.range f, WittVector.map τ₀.toRingHom ((WittVector.frobenius^[j * n_K]) u_P_bar) := by
    rw [show (∑ ι ∈ S_P.attach, WittVector.map (embResRingHom R₀ P ι.1 (Finset.mem_filter.mp ι.2).2) u_P_bar) =
      ∑ ι : {ι : C →ₐ[K] M // ι ∈ S_P}, WittVector.map (Φ ι).toRingHom u_P_bar from by
        rw [← Finset.univ_eq_attach]; exact Finset.sum_congr rfl fun ⟨_, _⟩ _ ↦ rfl]
    have h1 := Finset.sum_fiberwise_eq_sum_filter (s := (Finset.univ : Finset {ι : C →ₐ[K] M // ι ∈ S_P}))
      (t := (Finset.univ : Finset (P.ResidueField →ₐ[p_K.ResidueField] R₀.ResidueField))) (g := Φ)
      (f := fun ι ↦ WittVector.map (Φ ι).toRingHom u_P_bar)
    rw [Finset.filter_true_of_mem fun _ _ ↦ Finset.mem_univ _] at h1
    rw [← h1, Finset.sum_congr rfl (fun τ _ ↦ by
      rw [Finset.sum_congr rfl (fun ι hι ↦ by rw [(Finset.mem_filter.mp hι).2]), Finset.sum_const, hfib_eq τ]),
      ← Finset.smul_sum]
    congr 1
    have hcomp (j : Fin f) : WittVector.map (g_hom j).toRingHom u_P_bar =
        WittVector.map τ₀.toRingHom ((WittVector.frobenius^[j.1 * n_K]) u_P_bar) := by
      ext m; rw [WittVector.map_coeff, WittVector.map_coeff, wittVector_iterate_frobenius_coeff_charP]
      change τ₀ ((Frob_P ^ j.1) (u_P_bar.coeff m)) = τ₀ (u_P_bar.coeff m ^ p ^ (j.1 * n_K))
      rw [hFrob_pow j.1 (u_P_bar.coeff m), mul_comm j.1 n_K]
    rw [← Fintype.sum_equiv e_hom (fun j ↦ WittVector.map (g_hom j).toRingHom u_P_bar)
      (fun τ ↦ WittVector.map τ.toRingHom u_P_bar) (fun _ ↦ rfl), Fintype.sum_congr _ _ hcomp,
      Fin.sum_univ_eq_sum_range (fun j ↦ WittVector.map τ₀.toRingHom ((WittVector.frobenius^[j * n_K]) u_P_bar)) f]
  rw [hsum_SP, ← hc_P, Finset.sum_congr rfl (fun k _ ↦ wittVector_iterate_frobenius_nsmul k c_P _), ← Finset.smul_sum]
  congr 1
  have hfrob_sum (k : ℕ) :
      (WittVector.frobenius^[k]) (∑ j ∈ Finset.range f, WittVector.map τ₀.toRingHom ((WittVector.frobenius^[j * n_K]) u_P_bar)) =
      ∑ j ∈ Finset.range f, WittVector.map τ₀.toRingHom ((WittVector.frobenius^[k + j * n_K]) u_P_bar) := by
    rw [wittVector_iterate_frobenius_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [← wittVector_map_iterate_frobenius_charP τ₀.toRingHom k, ← Function.iterate_add_apply]
  rw [Finset.sum_congr rfl fun k _ ↦ hfrob_sum k, Finset.sum_comm, show s * p_K.degree = n_K from rfl,
    sum_range_mul_eq n_K f fun m ↦ WittVector.map τ₀.toRingHom ((WittVector.frobenius^[m]) u_P_bar),
    show n_K * f = s * P.degree from by dsimp [n_K, f]; rw [TauCeti.Place.degree_eq_degree_restrict_mul_relativeDegree Fq K P, hPR₀, mul_assoc],
    map_sum]

private theorem trace_at_place
    {Fq K C M E : Type*} [Field Fq] [Finite Fq] [Field K] [Field C] [Field M] [Field E]
    [Algebra Fq K] [Algebra Fq C] [Algebra Fq M] [Algebra Fq E]
    [Algebra K C] [Algebra K M] [Algebra C M] [Algebra C E]
    [IsScalarTower Fq K C] [IsScalarTower Fq K M] [IsScalarTower Fq C M]
    [IsScalarTower K C M] [IsScalarTower Fq C E]
    (hK : TauCeti.IsFunctionField Fq K) (hC : TauCeti.IsFunctionField Fq C)
    (hM : TauCeti.IsFunctionField Fq M) (hE : TauCeti.IsFunctionField Fq E)
    [FiniteDimensional K C] [Algebra.IsSeparable K C]
    [FiniteDimensional K M] [IsGalois K M]
    [FiniteDimensional C E] [IsGalois C E]
    (hab : ∀ σ τ : E ≃ₐ[C] E, σ * τ = τ * σ)
    (hunram : TauCeti.Divisor.different Fq E hC = 0)
    {p r : ℕ} [Fact p.Prime] [CharP Fq p]
    (s : ℕ) (hcard_Fq : Nat.card Fq = p ^ s)
    (c₀ : (E ≃ₐ[C] E) → TruncatedWittVector p r (ZMod p))
    (y : WittVector p E) (u : WittVector p C)
    (hy : ∀ (σ : E ≃ₐ[C] E) (i : Fin r),
      (WittVector.map σ.toRingHom y - y).coeff i.1 =
        algebraMap Fq E (ZMod.castHom (dvd_refl p) Fq ((c₀ σ).coeff i)))
    (hu : ∀ i : Fin r, (WittVector.frobenius y - y).coeff i.1 = algebraMap C E (u.coeff i.1))
    (trW : WittVector p C →+ WittVector p K)
    (htrW_map : ∀ a : WittVector p C, WittVector.map (algebraMap K M) (trW a) =
      ∑ ι : C →ₐ[K] M, WittVector.map ι.toRingHom a)
    (htrW_frob : ∀ a : WittVector p C,
      trW (WittVector.frobenius a) = WittVector.frobenius (trW a))
    (R₀ : TauCeti.Place Fq M) :
    let p_K := R₀.restrict Fq K
    ∃ (z_loc_K : WittVector p K) (hv_int : ∀ i : Fin r,
        (trW u - (WittVector.frobenius z_loc_K - z_loc_K)).coeff i.1 ∈ p_K.integers),
      ∀ hdeg1 : p_K.degree = 1,
        WittVector.truncate r (WittVector.map (ZMod.castHom (dvd_refl p) Fq)
          (∑ P ∈ (TauCeti.Place.finite_setOf_restrict_eq Fq K p_K).toFinset,
            TauCeti.Place.ramificationIdx K P • (c₀ (placeFrob hC hE hunram P)).out)) =
          WittVector.truncate r (∑ j ∈ Finset.range s, (WittVector.frobenius^[j])
            (WittVector.map (TauCeti.Place.residueFieldEquivOfDegreeEqOne p_K hdeg1).symm.toRingHom
              (WittVector.map (IsLocalRing.residue p_K.integers)
                (WittVector.mk p fun m ↦ if hm : m < r then
                  ⟨(trW u - (WittVector.frobenius z_loc_K - z_loc_K)).coeff m, hv_int ⟨m, hm⟩⟩
                  else 0)))) := by
  classical
  intro p_K
  have : CharP K p := charP_of_injective_algebraMap (algebraMap Fq K).injective p
  have : CharP C p := charP_of_injective_algebraMap (algebraMap Fq C).injective p
  have : CharP M p := charP_of_injective_algebraMap (algebraMap Fq M).injective p
  have : CharP R₀.integers p := charP_valuationSubring R₀.integers p
  have : CharP p_K.integers p := charP_valuationSubring p_K.integers p
  have : CharP R₀.ResidueField p := charP_of_injective_algebraMap (algebraMap Fq R₀.ResidueField).injective p
  have : CharP p_K.ResidueField p := charP_of_injective_algebraMap (algebraMap Fq p_K.ResidueField).injective p
  have : FiniteDimensional C M := FiniteDimensional.right K C M
  have : Algebra.IsIntegral K C := Algebra.IsIntegral.of_finite K C
  have : Algebra.IsIntegral K M := Algebra.IsIntegral.of_finite K M
  have : Algebra.IsIntegral C M := Algebra.IsIntegral.of_finite C M
  have : Finite p_K.ResidueField := finite_residueField hK p_K
  have : Finite R₀.ResidueField := finite_residueField hM R₀
  have : FiniteDimensional p_K.ResidueField R₀.ResidueField :=
    TauCeti.Place.finiteDimensional_residueField_restrict Fq K R₀
  have : Normal p_K.ResidueField R₀.ResidueField := finiteField_normal p_K.ResidueField R₀.ResidueField
  have : Algebra.IsSeparable p_K.ResidueField R₀.ResidueField := inferInstance
  have : IsGalois p_K.ResidueField R₀.ResidueField := inferInstance
  let S := (TauCeti.Place.finite_setOf_restrict_eq (k' := Fq) (F' := C) Fq K p_K).toFinset
  obtain ⟨z_g, hz_g⟩ := exists_wittVector_local_integral_finset hC hE hunram c₀ y u hy hu S
  let u' := u - (WittVector.frobenius z_g - z_g)
  let z_loc_K := trW z_g
  let v_loc := trW u - (WittVector.frobenius z_loc_K - z_loc_K)
  have hv_loc_eq : v_loc = trW u' := by dsimp [v_loc, z_loc_K, u']; rw [map_sub, map_sub, htrW_frob]
  have hS_emb (ι : C →ₐ[K] M) : ∃ P ∈ S, ∀ c : C, c ∈ P.integers ↔ ι c ∈ R₀.integers := by
    let σ_ι : M ≃ₐ[K] M := AlgEquiv.ofBijective (ι.liftNormal M) (AlgHom.normal_bijective K M M _)
    refine ⟨(σ_ι.symm • R₀).restrict Fq C,
      (TauCeti.Place.finite_setOf_restrict_eq (k' := Fq) (F' := C) Fq K p_K).mem_toFinset.mpr (by
        change ((σ_ι.symm • R₀).restrict Fq C).restrict Fq K = p_K
        rw [TauCeti.Place.restrict_restrict (k₀ := Fq) (F₀ := K) (k₁ := Fq) (F₁ := C), TauCeti.Place.restrict_smul]),
      fun c ↦ ?_⟩
    rw [TauCeti.Place.mem_integers_restrict_iff, TauCeti.Place.mem_integers_iff,
      TauCeti.Place.valuation_smul, ← TauCeti.Place.mem_integers_iff]
    simp [σ_ι, AlgEquiv.coe_ofBijective, ι.liftNormal_commutes M c]
  have hι_int (ι : C →ₐ[K] M) (i : Fin r) : ι (u'.coeff i.1) ∈ R₀.integers := by
    obtain ⟨P, hP, hiff⟩ := hS_emb ι; exact (hiff _).mp (hz_g P hP i)
  have hv_int (i : Fin r) : v_loc.coeff i.1 ∈ p_K.integers := by
    rw [TauCeti.Place.mem_integers_restrict_iff]
    let u_M (ι : C →ₐ[K] M) : WittVector p R₀.integers :=
      WittVector.mk p fun j ↦ if hj : j < r then ⟨ι (u'.coeff j), hι_int ι ⟨j, hj⟩⟩ else 0
    have htr : WittVector.truncate r (WittVector.map R₀.integers.subtype (∑ ι : C →ₐ[K] M, u_M ι)) =
        WittVector.truncate r (WittVector.map (algebraMap K M) v_loc) := by
      rw [hv_loc_eq, htrW_map, map_sum, map_sum, map_sum]
      exact Finset.sum_congr rfl fun ι _ ↦ TruncatedWittVector.ext fun ⟨j, hj⟩ ↦ by simp [u_M, hj]
    rw [← WittVector.map_coeff (algebraMap K M) v_loc i.1, ← wittVector_coeff_eq_of_truncate_eq htr i.2,
      WittVector.map_coeff]
    exact ((∑ ι : C →ₐ[K] M, u_M ι).coeff i.1).2
  refine ⟨z_loc_K, hv_int, fun hdeg1 ↦ ?_⟩
  let res_pK_to_R₀ := restrictResMap p_K R₀ rfl
  let v_P := wittSubringLift p_K.integers r v_loc fun m hm ↦ hv_int ⟨m, hm⟩
  let v_bar := WittVector.map (IsLocalRing.residue p_K.integers) v_P
  let S_P (P : TauCeti.Place Fq C) : Finset (C →ₐ[K] M) :=
    Finset.univ.filter fun ι : C →ₐ[K] M ↦ ∀ c : C, c ∈ P.integers ↔ ι c ∈ R₀.integers
  let u_P_O (P : TauCeti.Place Fq C) (hP : P ∈ S) :=
    wittSubringLift P.integers r u' fun m hm ↦ hz_g P hP ⟨m, hm⟩
  let u_P_bar (P : TauCeti.Place Fq C) (hP : P ∈ S) :=
    WittVector.map (IsLocalRing.residue P.integers) (u_P_O P hP)
  have hmem_S {P : TauCeti.Place Fq C} (hP : P ∈ S) : P.restrict Fq K = p_K :=
    (TauCeti.Place.finite_setOf_restrict_eq (k' := Fq) (F' := C) Fq K p_K).mem_toFinset.mp hP
  have hres_sum_R₀ : WittVector.truncate r (WittVector.map res_pK_to_R₀ v_bar) =
      ∑ P ∈ S.attach, ∑ ι ∈ (S_P P.1).attach,
        WittVector.truncate r (WittVector.map (embResRingHom R₀ P.1 ι.1
          (Finset.mem_filter.mp ι.2).2) (u_P_bar P.1 P.2)) := by
    let S_sum_O : WittVector p R₀.integers :=
      ∑ P ∈ S.attach, ∑ ι ∈ (S_P P.1).attach,
        WittVector.map (valSubringHom P.1.integers R₀.integers ι.1.toRingHom
          fun x hx ↦ ((Finset.mem_filter.mp ι.2).2 x).mp hx) (u_P_O P.1 P.2)
    have hSP_disj (P₁ : TauCeti.Place Fq C) (_ : P₁ ∈ S) (P₂ : TauCeti.Place Fq C) (_ : P₂ ∈ S)
        (hne : P₁ ≠ P₂) : Disjoint (S_P P₁) (S_P P₂) := Finset.disjoint_left.mpr fun ι h1 h2 ↦ hne <|
      TauCeti.Place.integers_injective <| SetLike.ext fun c ↦
        (Finset.mem_filter.mp h1).2 c |>.trans ((Finset.mem_filter.mp h2).2 c).symm
    have hO_eq : WittVector.truncate r (WittVector.map (restrictIntHom p_K R₀ rfl) v_P) =
        WittVector.truncate r S_sum_O := by
      apply wittVector_truncate_map_injective (f := R₀.integers.subtype) (fun _ _ h ↦ Subtype.ext h) r
      have hL : WittVector.truncate r (WittVector.map R₀.integers.subtype (WittVector.map (restrictIntHom p_K R₀ rfl) v_P)) =
          WittVector.truncate r (WittVector.map (algebraMap K M) v_loc) :=
        TruncatedWittVector.ext fun ⟨m, hm⟩ ↦ by simp [restrictIntHom, valSubringHom, v_P, wittSubringLift, hm]
      have hR : WittVector.truncate r (WittVector.map R₀.integers.subtype S_sum_O) =
          WittVector.truncate r (∑ P ∈ S.attach, ∑ ι ∈ (S_P P.1).attach, WittVector.map ι.1.toRingHom u') := by
        dsimp [S_sum_O]; simp only [map_sum]
        refine Finset.sum_congr rfl fun P _ ↦ Finset.sum_congr rfl fun ι _ ↦ ?_
        exact TruncatedWittVector.ext fun ⟨m, hm⟩ ↦ by simp [u_P_O, valSubringHom, wittSubringLift, hm]
      rw [hL, hR, hv_loc_eq, htrW_map]; congr 1
      have hsum_att : ∑ P ∈ S.attach, ∑ ι ∈ (S_P P.1).attach, WittVector.map ι.1.toRingHom u' =
          ∑ P ∈ S, ∑ ι ∈ S_P P, WittVector.map ι.toRingHom u' :=
        (Finset.sum_congr rfl fun P _ ↦ Finset.sum_attach (S_P P.1) fun ι ↦ WittVector.map ι.toRingHom u').trans
          (Finset.sum_attach S fun P ↦ ∑ ι ∈ S_P P, WittVector.map ι.toRingHom u')
      rw [hsum_att, ← Finset.sum_biUnion fun P₁ h1 P₂ h2 hne ↦ hSP_disj P₁ h1 P₂ h2 hne]
      congr 1; ext ι; simp only [Finset.mem_biUnion, Finset.mem_univ]
      exact ⟨fun _ ↦ by
        obtain ⟨P, hP, hiff⟩ := hS_emb ι; exact ⟨P, hP, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiff⟩⟩,
        fun _ ↦ trivial⟩
    ext ⟨i, hi⟩
    rw [WittVector.coeff_truncate, WittVector.map_coeff]
    have hc := congrArg (IsLocalRing.residue R₀.integers) (wittVector_coeff_eq_of_truncate_eq hO_eq hi)
    have hL_res : IsLocalRing.residue R₀.integers ((WittVector.map (restrictIntHom p_K R₀ rfl) v_P).coeff i) =
        res_pK_to_R₀ (v_bar.coeff i) := by
      simp only [v_bar, res_pK_to_R₀, restrictResMap, WittVector.map_coeff]; rfl
    rw [← hL_res, hc]
    have htrunc : WittVector.truncate r (WittVector.map (IsLocalRing.residue R₀.integers) S_sum_O) =
        ∑ P ∈ S.attach, ∑ ι ∈ (S_P P.1).attach,
          WittVector.truncate r (WittVector.map (embResRingHom R₀ P.1 ι.1
            (Finset.mem_filter.mp ι.2).2) (u_P_bar P.1 P.2)) := by
      dsimp [S_sum_O]; rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun P _ ↦ ?_
      rw [map_sum, map_sum]; exact Finset.sum_congr rfl fun ι _ ↦ rfl
    have hc' := congrArg (fun z : TruncatedWittVector p r R₀.ResidueField ↦ z.coeff ⟨i, hi⟩) htrunc
    simpa [WittVector.coeff_truncate] using hc'
  have htr_left : WittVector.truncate r (WittVector.map res_pK_to_R₀
      (∑ j ∈ Finset.range (s * p_K.degree), (WittVector.frobenius^[j]) v_bar)) =
      WittVector.truncate r (WittVector.map (ZMod.castHom (dvd_refl p) R₀.ResidueField)
        (∑ P ∈ S, TauCeti.Place.ramificationIdx K P • (c₀ (placeFrob hC hE hunram P)).out)) := by
    rw [map_sum, Finset.sum_congr rfl (fun j _ ↦ wittVector_map_iterate_frobenius_charP res_pK_to_R₀ j v_bar), map_sum]
    have hstep_j (j : ℕ) (_ : j ∈ Finset.range (s * p_K.degree)) :
        WittVector.truncate r ((WittVector.frobenius^[j]) (WittVector.map res_pK_to_R₀ v_bar)) =
        WittVector.truncate r (∑ P ∈ S.attach, (WittVector.frobenius^[j]) (∑ ι ∈ (S_P P.1).attach,
          WittVector.map (embResRingHom R₀ P.1 ι.1
            (Finset.mem_filter.mp ι.2).2) (u_P_bar P.1 P.2))) := by
      rw [← wittVector_iterate_frobenius_sum]
      refine wittVector_truncate_iterate_frobenius r j ?_
      rw [hres_sum_R₀, map_sum]; exact Finset.sum_congr rfl fun P _ ↦ by rw [map_sum]
    rw [Finset.sum_congr rfl hstep_j, ← map_sum, Finset.sum_comm]
    have hP_term (P : TauCeti.Place Fq C) (hP : P ∈ S) :
        WittVector.truncate r (∑ j ∈ Finset.range (s * p_K.degree), (WittVector.frobenius^[j])
          (∑ ι ∈ (S_P P).attach, WittVector.map (embResRingHom R₀ P ι.1
            (Finset.mem_filter.mp ι.2).2) (u_P_bar P hP))) =
        WittVector.truncate r (TauCeti.Place.ramificationIdx K P •
          WittVector.map (ZMod.castHom (dvd_refl p) R₀.ResidueField) (c₀ (placeFrob hC hE hunram P)).out) := by
      obtain ⟨τ₀, hτ₀_fq, hτ₀⟩ := sum_emb_residueField_witt_trace hK hC hM s hcard_Fq R₀ P (hmem_S hP) (u_P_bar P hP)
      rw [hτ₀, map_nsmul, map_nsmul]; congr 1
      have hz_eq (i : Fin r) : (u' - u - (WittVector.frobenius (-z_g) - (-z_g))).coeff i.1 = 0 := by
        rw [show u' - u - (WittVector.frobenius (-z_g) - (-z_g)) = 0 from by dsimp [u']; rw [map_neg]; abel, WittVector.zero_coeff]
      have hfrob_tr := frob_eq_trace_of_integral hC hE hab hunram s hcard_Fq c₀ y u hy hu P u' (hz_g P hP) (-z_g) hz_eq
      ext ⟨i, hi⟩
      rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.map_coeff, WittVector.map_coeff]
      have huP_eq : (WittVector.mk p fun m ↦ if hm : m < r then
          IsLocalRing.residue P.integers ⟨u'.coeff m, hz_g P hP ⟨m, hm⟩⟩ else 0) = u_P_bar P hP := by
        ext m; dsimp [u_P_bar, u_P_O, wittSubringLift]; by_cases hm : m < r <;> simp [hm]
      have hf_i := hfrob_tr ⟨i, hi⟩
      rw [huP_eq] at hf_i; rw [hf_i]
      change τ₀ (algebraMap Fq P.ResidueField (ZMod.castHom (dvd_refl p) Fq ((c₀ (placeFrob hC hE hunram P)).coeff ⟨i, hi⟩))) = _
      rw [hτ₀_fq, ← RingHom.comp_apply (algebraMap Fq R₀.ResidueField) (ZMod.castHom (dvd_refl p) Fq),
        Subsingleton.elim ((algebraMap Fq R₀.ResidueField).comp (ZMod.castHom (dvd_refl p) Fq))
          (ZMod.castHom (dvd_refl p) R₀.ResidueField)]
      exact congrArg (ZMod.castHom (dvd_refl p) R₀.ResidueField) (TruncatedWittVector.coeff_out _ ⟨i, hi⟩).symm
    rw [map_sum, Finset.sum_congr rfl (fun P _ ↦ hP_term P.1 P.2), ← map_sum,
      Finset.sum_attach S (fun P ↦ TauCeti.Place.ramificationIdx K P •
        WittVector.map (ZMod.castHom (dvd_refl p) R₀.ResidueField) (c₀ (placeFrob hC hE hunram P)).out)]
    congr 1; rw [map_sum]; exact Finset.sum_congr rfl fun P _ ↦ (map_nsmul _ _ _).symm
  let e_pK := TauCeti.Place.residueFieldEquivOfDegreeEqOne p_K hdeg1
  have hcomp_R₀ (z : p_K.ResidueField) : algebraMap Fq R₀.ResidueField (e_pK.symm z) = res_pK_to_R₀ z := by
    obtain ⟨c, rfl⟩ := e_pK.surjective z
    rw [e_pK.symm_apply_apply, TauCeti.Place.residueFieldEquivOfDegreeEqOne_apply,
      IsScalarTower.algebraMap_apply Fq p_K.integers p_K.ResidueField, IsLocalRing.ResidueField.algebraMap_eq]
    dsimp [res_pK_to_R₀, restrictResMap]
    rw [IsScalarTower.algebraMap_apply Fq R₀.integers R₀.ResidueField, IsLocalRing.ResidueField.algebraMap_eq]
    refine congrArg (IsLocalRing.residue R₀.integers) (Subtype.ext ?_)
    rw [TauCeti.Place.coe_algebraMap_constants]
    change algebraMap Fq M c = algebraMap K M ((algebraMap Fq p_K.integers c : p_K.integers) : K)
    rw [TauCeti.Place.coe_algebraMap_constants, ← IsScalarTower.algebraMap_apply Fq K M]
  have htr_R₀_eq : WittVector.truncate r (WittVector.map (algebraMap Fq R₀.ResidueField)
      (WittVector.map (ZMod.castHom (dvd_refl p) Fq)
        (∑ P ∈ S, TauCeti.Place.ramificationIdx K P • (c₀ (placeFrob hC hE hunram P)).out))) =
      WittVector.truncate r (WittVector.map (algebraMap Fq R₀.ResidueField)
        (∑ j ∈ Finset.range s, (WittVector.frobenius^[j]) (WittVector.map e_pK.symm.toRingHom v_bar))) := by
    have hL : WittVector.truncate r (WittVector.map (algebraMap Fq R₀.ResidueField)
        (WittVector.map (ZMod.castHom (dvd_refl p) Fq)
          (∑ P ∈ S, TauCeti.Place.ramificationIdx K P • (c₀ (placeFrob hC hE hunram P)).out))) =
        WittVector.truncate r (WittVector.map (ZMod.castHom (dvd_refl p) R₀.ResidueField)
          (∑ P ∈ S, TauCeti.Place.ramificationIdx K P • (c₀ (placeFrob hC hE hunram P)).out)) :=
      TruncatedWittVector.ext fun ⟨i, hi⟩ ↦ by
        simp only [WittVector.coeff_truncate, WittVector.map_coeff]
        exact DFunLike.congr_fun (Subsingleton.elim ((algebraMap Fq R₀.ResidueField).comp (ZMod.castHom (dvd_refl p) Fq))
          (ZMod.castHom (dvd_refl p) R₀.ResidueField)) _
    have hR : WittVector.truncate r (WittVector.map (algebraMap Fq R₀.ResidueField)
        (∑ j ∈ Finset.range s, (WittVector.frobenius^[j]) (WittVector.map e_pK.symm.toRingHom v_bar))) =
        WittVector.truncate r (WittVector.map res_pK_to_R₀
          (∑ j ∈ Finset.range (s * p_K.degree), (WittVector.frobenius^[j]) v_bar)) := by
      rw [hdeg1, mul_one, map_sum, map_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [wittVector_map_iterate_frobenius_charP, wittVector_map_iterate_frobenius_charP]
      exact congrArg (WittVector.truncate r ∘ (WittVector.frobenius^[j])) <| by ext m; exact hcomp_R₀ _
    rw [hL, hR, htr_left]
  exact wittVector_truncate_map_injective (f := algebraMap Fq R₀.ResidueField) (RingHom.injective _) r htr_R₀_eq

private theorem frobDiv_deg1_place_eq_const
    {Fq K C M E : Type*} [Field Fq] [Finite Fq] [Field K] [Field C] [Field M] [Field E]
    [Algebra Fq K] [Algebra Fq C] [Algebra Fq M] [Algebra Fq E]
    [Algebra K C] [Algebra K M] [Algebra C M] [Algebra C E]
    [IsScalarTower Fq K C] [IsScalarTower Fq K M] [IsScalarTower Fq C M]
    [IsScalarTower K C M] [IsScalarTower Fq C E]
    (hK : TauCeti.IsFunctionField Fq K) (hC : TauCeti.IsFunctionField Fq C)
    (hM : TauCeti.IsFunctionField Fq M) (hE : TauCeti.IsFunctionField Fq E)
    [FiniteDimensional K C] [Algebra.IsSeparable K C]
    [FiniteDimensional K M] [IsGalois K M]
    [FiniteDimensional C E] [IsGalois C E]
    (hab : ∀ σ τ : E ≃ₐ[C] E, σ * τ = τ * σ)
    (hunram : TauCeti.Divisor.different Fq E hC = 0)
    {p r : ℕ} [Fact p.Prime] [CharP Fq p]
    (s : ℕ) (hcard_Fq : Nat.card Fq = p ^ s)
    (c₀ : (E ≃ₐ[C] E) → TruncatedWittVector p r (ZMod p))
    (y : WittVector p E) (u : WittVector p C)
    (hy : ∀ (σ : E ≃ₐ[C] E) (i : Fin r),
      (WittVector.map σ.toRingHom y - y).coeff i.1 =
        algebraMap Fq E (ZMod.castHom (dvd_refl p) Fq ((c₀ σ).coeff i)))
    (hu : ∀ i : Fin r, (WittVector.frobenius y - y).coeff i.1 = algebraMap C E (u.coeff i.1))
    (trW : WittVector p C →+ WittVector p K)
    (htrW_map : ∀ a : WittVector p C, WittVector.map (algebraMap K M) (trW a) =
      ∑ ι : C →ₐ[K] M, WittVector.map ι.toRingHom a)
    (htrW_frob : ∀ a : WittVector p C,
      trW (WittVector.frobenius a) = WittVector.frobenius (trW a))
    (z_rat : WittVector p K) (c_const : WittVector p Fq)
    (hv_const : ∀ i : Fin r,
      (trW u - (WittVector.frobenius z_rat - z_rat)).coeff i.1 = algebraMap Fq K (c_const.coeff i.1))
    (p_K : TauCeti.Place Fq K) (hdeg1 : p_K.degree = 1) :
    WittVector.truncate r (WittVector.map (ZMod.castHom (dvd_refl p) Fq)
      (∑ P ∈ (TauCeti.Place.finite_setOf_restrict_eq (k' := Fq) (F' := C) Fq K p_K).toFinset,
        TauCeti.Place.ramificationIdx K P • (c₀ (placeFrob hC hE hunram P)).out)) =
      WittVector.truncate r (∑ j ∈ Finset.range s, (WittVector.frobenius^[j]) c_const) := by
  classical
  have : CharP K p := charP_of_injective_algebraMap (algebraMap Fq K).injective p
  obtain ⟨R₀, hR₀⟩ := TauCeti.Place.restrict_surjective_of_finiteDimensional hK hM p_K
  obtain ⟨z_loc_K, hv_int, htrace⟩ := trace_at_place hK hC hM hE hab hunram s hcard_Fq
    c₀ y u hy hu trW htrW_map htrW_frob R₀
  have hdeg1' : (R₀.restrict Fq K).degree = 1 := by dsimp only at hR₀; rw [hR₀]; exact hdeg1
  subst hR₀
  rw [htrace hdeg1']
  let v_loc := trW u - (WittVector.frobenius z_loc_K - z_loc_K)
  let v_c := trW u - (WittVector.frobenius z_rat - z_rat)
  let w_K := z_loc_K - z_rat
  let p_K := R₀.restrict Fq K
  have hv_c_int (m : ℕ) (hm : m < r) : v_c.coeff m ∈ p_K.integers := by
    rw [hv_const ⟨m, hm⟩]; exact p_K.algebraMap_mem_integers _
  let v_c_O := wittSubringLift p_K.integers r v_c hv_c_int
  let v_loc_O := wittSubringLift p_K.integers r v_loc fun m hm ↦ hv_int ⟨m, hm⟩
  have hw_frob (i : ℕ) (hi : i < r) : (WittVector.frobenius w_K - w_K).coeff i ∈ p_K.integers := by
    have htr_eq : WittVector.truncate r (WittVector.map p_K.integers.subtype (v_c_O - v_loc_O)) =
        WittVector.truncate r (v_c - v_loc) := by
      rw [map_sub, map_sub (WittVector.truncate r), wittSubringLift_truncate, wittSubringLift_truncate,
        ← map_sub (WittVector.truncate r)]
    rw [show WittVector.frobenius w_K - w_K = v_c - v_loc from by dsimp [w_K, v_c, v_loc]; rw [map_sub]; abel,
      ← wittVector_coeff_eq_of_truncate_eq htr_eq hi, WittVector.map_coeff]
    exact ((v_c_O - v_loc_O).coeff i).2
  have hw_mem := wittVector_coeff_mem_of_frobenius_sub_mem p_K w_K r hw_frob
  have : CharP p_K.integers p := charP_valuationSubring _ p
  have : CharP p_K.ResidueField p := charP_of_injective_algebraMap (algebraMap Fq p_K.ResidueField).injective p
  let w_O := wittSubringLift p_K.integers r w_K hw_mem
  let w_bar := WittVector.map (IsLocalRing.residue p_K.integers) w_O
  have hsub_bar : WittVector.truncate r
      (WittVector.map (IsLocalRing.residue p_K.integers) v_c_O -
        WittVector.map (IsLocalRing.residue p_K.integers) v_loc_O) =
      WittVector.truncate r (WittVector.frobenius w_bar - w_bar) := by
    have hsub_O : WittVector.truncate r (v_c_O - v_loc_O) = WittVector.truncate r (WittVector.frobenius w_O - w_O) := by
      apply wittVector_truncate_map_injective (f := p_K.integers.subtype) (fun _ _ h ↦ Subtype.ext h) r
      rw [map_sub, map_sub (WittVector.truncate r), wittSubringLift_truncate, wittSubringLift_truncate,
        wittSubringLift_truncate_frobenius_sub, ← map_sub (WittVector.truncate r),
        show WittVector.frobenius w_K - w_K = v_c - v_loc from by dsimp [w_K, v_c, v_loc]; rw [map_sub]; abel]
    ext ⟨i, hi⟩
    simp only [WittVector.coeff_truncate, ← map_sub (WittVector.map (IsLocalRing.residue p_K.integers)),
      WittVector.map_coeff, wittVector_coeff_eq_of_truncate_eq hsub_O hi]
    dsimp [w_bar]; rw [← wittVector_map_frobenius_charP, ← map_sub, WittVector.map_coeff]
  have hsum_bar : WittVector.truncate r (∑ j ∈ Finset.range s, (WittVector.frobenius^[j])
      (WittVector.map (IsLocalRing.residue p_K.integers) v_c_O)) =
      WittVector.truncate r (∑ j ∈ Finset.range s, (WittVector.frobenius^[j])
        (WittVector.map (IsLocalRing.residue p_K.integers) v_loc_O)) := by
    have : Finite p_K.ResidueField := finite_residueField hK p_K
    have hcard_res : Nat.card p_K.ResidueField = p ^ s := by
      rw [natCard_residueField hK p_K, hdeg1', pow_one, hcard_Fq]
    have htr0 : WittVector.truncate r ((∑ j ∈ Finset.range s, (WittVector.frobenius^[j])
        (WittVector.map (IsLocalRing.residue p_K.integers) v_c_O)) -
        (∑ j ∈ Finset.range s, (WittVector.frobenius^[j])
          (WittVector.map (IsLocalRing.residue p_K.integers) v_loc_O))) = 0 := by
      rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl (fun j _ ↦ wittVector_iterate_frobenius_sub j _ _),
        map_sum, Finset.sum_congr rfl (fun j _ ↦ wittVector_truncate_iterate_frobenius r j hsub_bar),
        ← map_sum, wittVector_sum_frobenius_sub_eq_zero hcard_res w_bar, map_zero]
    rwa [map_sub, sub_eq_zero] at htr0
  have hmap_vc : WittVector.truncate r (WittVector.map
      (TauCeti.Place.residueFieldEquivOfDegreeEqOne p_K hdeg1').symm.toRingHom
      (WittVector.map (IsLocalRing.residue p_K.integers) v_c_O)) = WittVector.truncate r c_const := by
    ext ⟨m, hm⟩
    simp only [WittVector.coeff_truncate, WittVector.map_coeff, v_c_O, wittSubringLift, hm, ↓reduceDIte]
    have hres_c : IsLocalRing.residue p_K.integers ⟨v_c.coeff m, hv_c_int m hm⟩ =
        algebraMap Fq p_K.ResidueField (c_const.coeff m) := by
      rw [IsScalarTower.algebraMap_apply Fq p_K.integers p_K.ResidueField, IsLocalRing.ResidueField.algebraMap_eq]
      exact congrArg (IsLocalRing.residue _) (Subtype.ext (by rw [TauCeti.Place.coe_algebraMap_constants]; exact hv_const ⟨m, hm⟩))
    rw [hres_c, ← TauCeti.Place.residueFieldEquivOfDegreeEqOne_apply _ hdeg1']
    exact (TauCeti.Place.residueFieldEquivOfDegreeEqOne p_K hdeg1').symm_apply_apply _
  have he_eq {a b : WittVector p p_K.ResidueField} (hab' : WittVector.truncate r a = WittVector.truncate r b) :
      WittVector.truncate r (WittVector.map (TauCeti.Place.residueFieldEquivOfDegreeEqOne p_K hdeg1').symm.toRingHom a) =
        WittVector.truncate r (WittVector.map (TauCeti.Place.residueFieldEquivOfDegreeEqOne p_K hdeg1').symm.toRingHom b) :=
    TruncatedWittVector.ext fun ⟨i, hi⟩ ↦ by
      simp only [WittVector.coeff_truncate, WittVector.map_coeff, wittVector_coeff_eq_of_truncate_eq hab' hi]
  have hpush (v0 : WittVector p p_K.integers) :
      WittVector.map (TauCeti.Place.residueFieldEquivOfDegreeEqOne p_K hdeg1').symm.toRingHom
        (∑ j ∈ Finset.range s, (WittVector.frobenius^[j]) (WittVector.map (IsLocalRing.residue p_K.integers) v0)) =
      ∑ j ∈ Finset.range s, (WittVector.frobenius^[j])
        (WittVector.map (TauCeti.Place.residueFieldEquivOfDegreeEqOne p_K hdeg1').symm.toRingHom
          (WittVector.map (IsLocalRing.residue p_K.integers) v0)) := by
    rw [map_sum]; exact Finset.sum_congr rfl fun j _ ↦ wittVector_map_iterate_frobenius_charP _ j _
  have hsum_mapped := he_eq hsum_bar
  rw [hpush v_c_O, hpush v_loc_O] at hsum_mapped
  refine hsum_mapped.symm.trans ?_
  rw [map_sum, map_sum]; exact Finset.sum_congr rfl fun j _ ↦ wittVector_truncate_iterate_frobenius r j hmap_vc

private theorem frobDiv_principal_eq_zero_of_primePow_char
    {Fq C E : Type*} [Field Fq] [Finite Fq] [Field C] [Field E]
    [Algebra Fq C] [Algebra Fq E] [Algebra C E] [IsScalarTower Fq C E]
    (hC : TauCeti.IsFunctionField Fq C) (hE : TauCeti.IsFunctionField Fq E)
    [FiniteDimensional C E] [IsGalois C E] [IsCyclic (E ≃ₐ[C] E)]
    (hab : ∀ σ τ : E ≃ₐ[C] E, σ * τ = τ * σ)
    (hunram : TauCeti.Divisor.different Fq E hC = 0)
    (p r : ℕ) [Fact p.Prime] [CharP Fq p] (_hr : 1 ≤ r)
    (hcard : Nat.card (E ≃ₐ[C] E) = p ^ r) (f : Cˣ) :
    frobDiv hC hE hab hunram (TauCeti.Divisor.principal hC f) = 0 := by
  classical
  by_cases halg : IsAlgebraic Fq (f : C)
  · rw [TauCeti.Divisor.principal_eq_zero_of_isAlgebraic hC halg, map_zero]
  have hp0 : ∃ P₀ : TauCeti.Place Fq C, P₀.ord (f : C) ≠ 0 := by
    by_contra hnone; push Not at hnone
    exact halg (mem_algebraicClosure_iff.mp ((TauCeti.Divisor.principal_eq_zero_iff_mem_algebraicClosure hC f).mp
      (TauCeti.AlgebraicGeometry.WeilDivisor.ext fun P ↦ by simpa [TauCeti.Divisor.coeff_principal] using hnone P)))
  obtain ⟨P₀, hP₀⟩ := hp0
  have hbound : ∃ n : ℕ, ¬ ∃ g : C, g ^ (p ^ (n + 1)) = (f : C) := ⟨(P₀.ord (f : C)).natAbs, fun ⟨g, hg⟩ ↦ by
    have hord := congrArg P₀.ord hg; rw [P₀.ord_pow] at hord
    have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hP₀) (Int.natCast_dvd.mp ⟨P₀.ord g, hord.symm⟩)
    have hlt : (P₀.ord (f : C)).natAbs < p ^ ((P₀.ord (f : C)).natAbs + 1) :=
      calc (P₀.ord (f : C)).natAbs < (P₀.ord (f : C)).natAbs + 1 := Nat.lt_succ_self _
        _ < 2 ^ ((P₀.ord (f : C)).natAbs + 1) := Nat.lt_two_pow_self
        _ ≤ p ^ ((P₀.ord (f : C)).natAbs + 1) := Nat.pow_le_pow_left (Fact.out : p.Prime).two_le _
    omega⟩
  let n_max := Nat.find hbound
  have hn_max_spec := Nat.find_spec hbound
  have hn_max_ex : ∃ g : C, g ^ (p ^ n_max) = (f : C) := by
    by_cases hn0 : n_max = 0
    · exact ⟨(f : C), by simp [hn0]⟩
    · obtain ⟨g, hg⟩ := not_not.mp (Nat.find_min hbound (Nat.pred_lt hn0))
      rw [← Nat.succ_eq_add_one, Nat.succ_pred_eq_of_ne_zero hn0] at hg
      exact ⟨g, hg⟩
  obtain ⟨g, hg_pow⟩ := hn_max_ex
  have hg0 : g ≠ 0 := fun h ↦ f.ne_zero <| by
    simpa [h, zero_pow (pow_ne_zero n_max (Fact.out : p.Prime).ne_zero)] using hg_pow.symm
  have : CharP C p := charP_of_injective_algebraMap (algebraMap Fq C).injective p
  have : ExpChar C p := inferInstance
  have hg_not_frob : g ∉ (frobenius C p).fieldRange := by
    rintro ⟨h, rfl⟩; apply hn_max_spec
    exact ⟨h, by rwa [frobenius_def, ← pow_mul, mul_comm p, ← pow_succ] at hg_pow⟩
  let gu : Cˣ := Units.mk0 g hg0
  rw [← show gu ^ (p ^ n_max) = f from Units.ext (by simpa [gu] using hg_pow),
    ← zpow_natCast gu (p ^ n_max), TauCeti.Divisor.principal_zpow, map_zsmul]
  suffices hzero : frobDiv hC hE hab hunram (TauCeti.Divisor.principal hC gu) = 0 by rw [hzero, smul_zero]
  obtain ⟨ht, hsep⟩ := hC.transcendental_and_isSeparable_adjoin_of_notMem_fieldRange_frobenius p hg_not_frob
  let K : Type _ := Fq⟮g⟯
  have : Algebra.IsSeparable K C := hsep
  have : FiniteDimensional K C := hC.finiteDimensional_adjoin ht
  have : Algebra.IsAlgebraic K C := Algebra.IsAlgebraic.of_finite K C
  have hK : TauCeti.IsFunctionField Fq K := ht.isFunctionField_adjoin
  let M : Type _ := IntermediateField.normalClosure K C (AlgebraicClosure C)
  let : Algebra Fq M := ((algebraMap K M).comp (algebraMap Fq K)).toAlgebra
  have : IsScalarTower Fq K M := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower Fq C M := IsScalarTower.of_algebraMap_eq fun c ↦ Subtype.ext <| by
    change algebraMap K (AlgebraicClosure C) (algebraMap Fq K c) =
      algebraMap M (AlgebraicClosure C) (algebraMap C M (algebraMap Fq C c))
    rw [← IsScalarTower.algebraMap_apply C M (AlgebraicClosure C),
      ← IsScalarTower.algebraMap_apply Fq K (AlgebraicClosure C),
      ← IsScalarTower.algebraMap_apply Fq C (AlgebraicClosure C)]
  have : IsScalarTower Fq Fq M := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : FiniteDimensional K M := normalClosure.is_finiteDimensional K C (AlgebraicClosure C)
  have : FiniteDimensional C M := FiniteDimensional.right K C M
  have : Normal K (AlgebraicClosure C) :=
    { toIsAlgebraic := Algebra.IsAlgebraic.trans K C (AlgebraicClosure C)
      splits' := fun _ ↦ (AlgebraicClosure.isAlgClosed C).splits _ }
  have : Algebra.IsSeparable K M := inferInstance
  have : IsGalois K M := IsGalois.normalClosure_of_isSeparable K C (AlgebraicClosure C)
  have hM : TauCeti.IsFunctionField Fq M := hC.finite_extension
  have : CharP K p := charP_of_injective_algebraMap (algebraMap Fq K).injective p
  have : CharP M p := charP_of_injective_algebraMap (algebraMap Fq M).injective p
  obtain ⟨c₀, y, u, hc₀_add, hc₀_inj, hy, hu⟩ := exists_wittVector_galois_generator (Fq := Fq) hcard
  let : Algebra (ZMod p) Fq := ZMod.algebra Fq p
  let s : ℕ := Module.finrank (ZMod p) Fq
  have hcard_Fq : Nat.card Fq = p ^ s := (FiniteField.pow_finrank_eq_natCard p Fq).symm
  obtain ⟨trW, htrW_map, htrW_frob⟩ := trace_wittVector_tower_exists (p := p) (K := K) (C := C) (M := M)
  let v := trW u
  let eK : RatFunc Fq ≃ₐ[Fq] K := RatFunc.algEquivOfTranscendental g ht
  let ePlace : TauCeti.Place Fq (RatFunc Fq) ≃ TauCeti.Place Fq K :=
    TauCeti.Place.equivOfRingEquiv (RingEquiv.refl Fq) eK.toRingEquiv fun c ↦ eK.commutes c
  let v_R : WittVector p (RatFunc Fq) := WittVector.map eK.symm.toRingHom v
  have hloc_R (p_R : TauCeti.Place Fq (RatFunc Fq)) : ∃ z_R : WittVector p (RatFunc Fq),
      ∀ i : Fin r, (v_R - (WittVector.frobenius z_R - z_R)).coeff i.1 ∈ p_R.integers := by
    obtain ⟨R₀, hR₀⟩ := TauCeti.Place.restrict_surjective_of_finiteDimensional hK hM (ePlace p_R)
    obtain ⟨z_loc_K, hv_int, _⟩ := trace_at_place hK hC hM hE hab hunram s hcard_Fq c₀ y u hy hu trW htrW_map htrW_frob R₀
    refine ⟨WittVector.map eK.symm.toRingHom z_loc_K, fun i ↦ ?_⟩
    rw [show v_R - (WittVector.frobenius (WittVector.map eK.symm.toRingHom z_loc_K) -
      WittVector.map eK.symm.toRingHom z_loc_K) =
      WittVector.map eK.symm.toRingHom (v - (WittVector.frobenius z_loc_K - z_loc_K)) from by
        dsimp [v_R, v]; rw [← wittVector_map_frobenius_charP, map_sub, map_sub], WittVector.map_coeff]
    have hmem := hv_int i; dsimp only at hR₀; rw [hR₀, TauCeti.Place.mem_integers_iff] at hmem
    rw [TauCeti.Place.mem_integers_iff]
    change p_R.valuation (eK.toRingEquiv.symm _) ≤ 1
    rwa [← TauCeti.Place.valuation_equivOfRingEquiv (RingEquiv.refl Fq) eK.toRingEquiv (fun c ↦ eK.commutes c) p_R]
  obtain ⟨z_R, c_const, hc_const⟩ := ratFunc_wittVector_reduce r v_R hloc_R
  let z_rat : WittVector p K := WittVector.map eK.toRingHom z_R
  have hv_const (i : Fin r) : (v - (WittVector.frobenius z_rat - z_rat)).coeff i.1 = algebraMap Fq K (c_const.coeff i.1) := by
    have heq : v - (WittVector.frobenius z_rat - z_rat) =
        WittVector.map eK.toRingHom (v_R - (WittVector.frobenius z_R - z_R)) := by
      have hv_id : WittVector.map eK.toRingHom v_R = v := by ext m; simp [v_R]
      rw [← hv_id, show z_rat = WittVector.map eK.toRingHom z_R from rfl, ← wittVector_map_frobenius_charP, ← map_sub, ← map_sub]
    rw [heq, WittVector.map_coeff, hc_const i]; exact eK.commutes _
  have hsum_deg1 (p_K : TauCeti.Place Fq K) (hdeg1 : p_K.degree = 1) :=
    frobDiv_deg1_place_eq_const hK hC hM hE hab hunram s hcard_Fq c₀ y u hy hu trW htrW_map htrW_frob
      z_rat c_const hv_const p_K hdeg1
  let p_0 := ePlace (TauCeti.Place.adicOfIrreducible (Polynomial.irreducible_X (R := Fq)))
  let p_inf := ePlace (TauCeti.Place.infty Fq)
  have hp0_deg : p_0.degree = 1 := by
    refine (TauCeti.Place.degree_equivOfRingEquiv (RingEquiv.refl Fq) eK.toRingEquiv
      (fun c ↦ eK.commutes c) _).trans ?_
    rw [TauCeti.Place.degree_adicOfIrreducible]; simp
  have hpinf_deg : p_inf.degree = 1 := by
    refine (TauCeti.Place.degree_equivOfRingEquiv (RingEquiv.refl Fq) eK.toRingEquiv
      (fun c ↦ eK.commutes c) _).trans ?_
    rw [TauCeti.Place.degree_infty]
  have hp0_ne_pinf : p_0 ≠ p_inf := ePlace.injective.ne (TauCeti.Place.adicOfIrreducible_ne_infty Polynomial.irreducible_X)
  let S₀ := (TauCeti.Place.finite_setOf_restrict_eq (k' := Fq) (F' := C) Fq K p_0).toFinset
  let S_inf := (TauCeti.Place.finite_setOf_restrict_eq (k' := Fq) (F' := C) Fq K p_inf).toFinset
  have hS_disj : Disjoint S₀ S_inf := Finset.disjoint_left.mpr fun P hP0 hPinf ↦ hp0_ne_pinf <|
    ((TauCeti.Place.finite_setOf_restrict_eq Fq K p_0).mem_toFinset.mp hP0).symm.trans
      ((TauCeti.Place.finite_setOf_restrict_eq Fq K p_inf).mem_toFinset.mp hPinf)
  have hord_gen (p_K : TauCeti.Place Fq K) :
      p_K.ord (IntermediateField.AdjoinSimple.gen Fq g) =
        if p_K = p_0 then 1 else if p_K = p_inf then -1 else 0 := by
    have heq : p_K.ord (IntermediateField.AdjoinSimple.gen Fq g) = (ePlace.symm p_K).ord RatFunc.X := by
      conv_lhs => rw [← ePlace.apply_symm_apply p_K]
      dsimp [ePlace]
      rw [TauCeti.Place.ord_equivOfRingEquiv (RingEquiv.refl Fq) eK.toRingEquiv (fun c ↦ eK.commutes c) (ePlace.symm p_K)]
      change (ePlace.symm p_K).ord ((RatFunc.algEquivOfTranscendental g ht).symm (IntermediateField.AdjoinSimple.gen Fq g)) = _
      rw [RatFunc.algEquivOfTranscendental_symm_gen]
    rw [heq]
    by_cases h0 : p_K = p_0
    · subst h0; simp [p_0]
    · rw [ite_eq_right h0]
      by_cases hi : p_K = p_inf
      · subst hi; simp [p_inf, TauCeti.Place.ord_infty, RatFunc.intDegree_X]
      · rw [ite_eq_right hi]
        exact TauCeti.Place.ord_X_eq_zero_of_ne
          (fun h ↦ h0 ((ePlace.apply_symm_apply p_K).symm.trans (congrArg ePlace h)))
          (fun h ↦ hi ((ePlace.apply_symm_apply p_K).symm.trans (congrArg ePlace h)))
  have hcoeff_P (P : TauCeti.Place Fq C) : (TauCeti.Divisor.principal hC gu).coeff P =
      (TauCeti.Place.ramificationIdx K P : ℤ) *
        (if P.restrict Fq K = p_0 then 1 else if P.restrict Fq K = p_inf then -1 else 0) := by
    rw [TauCeti.Divisor.coeff_principal]
    change P.ord (algebraMap K C (IntermediateField.AdjoinSimple.gen Fq g)) = _
    rw [TauCeti.Place.ord_algebraMap_restrict Fq K P, hord_gen]
  have hsup_sub : (TauCeti.Divisor.principal hC gu).support ⊆ S₀ ∪ S_inf := fun P hP ↦ by
    rw [Finsupp.mem_support_iff] at hP; change (TauCeti.Divisor.principal hC gu).coeff P ≠ 0 at hP
    rw [hcoeff_P P] at hP
    by_cases h0 : P.restrict Fq K = p_0
    · exact Finset.mem_union_left _ ((TauCeti.Place.finite_setOf_restrict_eq Fq K p_0).mem_toFinset.mpr h0)
    · by_cases hi : P.restrict Fq K = p_inf
      · exact Finset.mem_union_right _ ((TauCeti.Place.finite_setOf_restrict_eq Fq K p_inf).mem_toFinset.mpr hi)
      · simp [h0, hi] at hP
  let : CommGroup (E ≃ₐ[C] E) := ⟨hab⟩
  let σ_div : E ≃ₐ[C] E := Additive.toMul (frobDiv hC hE hab hunram (TauCeti.Divisor.principal hC gu))
  have hc₀_one : c₀ 1 = 0 := by simpa using congrArg (· - c₀ 1) (by simpa using (hc₀_add 1 1).symm)
  have hc₀_div : c₀ σ_div =
      (∑ P ∈ S₀, TauCeti.Place.ramificationIdx K P • c₀ (placeFrob hC hE hunram P)) -
        (∑ P ∈ S_inf, TauCeti.Place.ramificationIdx K P • c₀ (placeFrob hC hE hunram P)) := by
    let hc₀_hom : Additive (E ≃ₐ[C] E) →+ TruncatedWittVector p r (ZMod p) :=
      { toFun := fun x ↦ c₀ (Additive.toMul x), map_zero' := hc₀_one, map_add' := fun _ _ ↦ hc₀_add _ _ }
    change hc₀_hom ((TauCeti.Divisor.principal hC gu).sum fun P n ↦ n • Additive.ofMul (placeFrob hC hE hunram P)) = _
    rw [Finsupp.sum, map_sum, Finset.sum_subset hsup_sub (fun P _ hnot ↦ by
      rw [Finsupp.notMem_support_iff.mp hnot, zero_zsmul, map_zero]), Finset.sum_union hS_disj]
    have hsum0 : (∑ P ∈ S₀, hc₀_hom ((TauCeti.Divisor.principal hC gu) P • Additive.ofMul (placeFrob hC hE hunram P))) =
        ∑ P ∈ S₀, TauCeti.Place.ramificationIdx K P • c₀ (placeFrob hC hE hunram P) :=
      Finset.sum_congr rfl fun P hP ↦ by
        have hP0 := (TauCeti.Place.finite_setOf_restrict_eq Fq K p_0).mem_toFinset.mp hP
        change P.restrict Fq K = p_0 at hP0
        have hc : (TauCeti.Divisor.principal hC gu) P = (TauCeti.Place.ramificationIdx K P : ℤ) := by
          change (TauCeti.Divisor.principal hC gu).coeff P = _; rw [hcoeff_P P, hP0, ite_eq_left rfl, mul_one]
        rw [hc, natCast_zsmul, map_nsmul]; rfl
    have hsum_inf : (∑ P ∈ S_inf, hc₀_hom ((TauCeti.Divisor.principal hC gu) P • Additive.ofMul (placeFrob hC hE hunram P))) =
        -(∑ P ∈ S_inf, TauCeti.Place.ramificationIdx K P • c₀ (placeFrob hC hE hunram P)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun P hP ↦ ?_
      have hPinf := (TauCeti.Place.finite_setOf_restrict_eq Fq K p_inf).mem_toFinset.mp hP
      change P.restrict Fq K = p_inf at hPinf
      have hc : (TauCeti.Divisor.principal hC gu) P = -(TauCeti.Place.ramificationIdx K P : ℤ) := by
        change (TauCeti.Divisor.principal hC gu).coeff P = _
        rw [hcoeff_P P, ite_eq_right (fun h ↦ hp0_ne_pinf (h.symm.trans hPinf)), ite_eq_left hPinf, mul_neg_one]
      rw [hc, neg_zsmul, map_neg, natCast_zsmul, map_nsmul]; rfl
    rw [hsum0, hsum_inf, sub_eq_add_neg]
  have htr_out (S : Finset (TauCeti.Place Fq C)) :
      WittVector.truncate r (∑ P ∈ S, TauCeti.Place.ramificationIdx K P • (c₀ (placeFrob hC hE hunram P)).out) =
        ∑ P ∈ S, TauCeti.Place.ramificationIdx K P • c₀ (placeFrob hC hE hunram P) := by
    rw [map_sum]; refine Finset.sum_congr rfl fun P _ ↦ ?_
    rw [map_nsmul]; congr 1; exact TruncatedWittVector.ext fun ⟨i, hi⟩ ↦ by
      rw [WittVector.coeff_truncate]; exact TruncatedWittVector.coeff_out _ ⟨i, hi⟩
  have hsum_eq : (∑ P ∈ S₀, TauCeti.Place.ramificationIdx K P • c₀ (placeFrob hC hE hunram P)) =
      ∑ P ∈ S_inf, TauCeti.Place.ramificationIdx K P • c₀ (placeFrob hC hE hunram P) := by
    rw [← htr_out S₀, ← htr_out S_inf]
    apply wittVector_truncate_map_injective (f := ZMod.castHom (dvd_refl p) Fq) (RingHom.injective _) r
    rw [hsum_deg1 p_0 hp0_deg, hsum_deg1 p_inf hpinf_deg]
  exact congrArg Additive.ofMul (hc₀_inj (by change c₀ σ_div = c₀ 1; rw [hc₀_div, hsum_eq, sub_self, hc₀_one]))

end WittTrace

end ArtinSchreierWittCase

private theorem frobDiv_principal_eq_zero
    {Fq C Y : Type*} [Field Fq] [Finite Fq] [Field C] [Field Y]
    [Algebra Fq C] [Algebra Fq Y] [Algebra C Y] [IsScalarTower Fq C Y]
    (hC : TauCeti.IsFunctionField Fq C) (hY : TauCeti.IsFunctionField Fq Y)
    (hexY : IsIntegrallyClosedIn Fq Y)
    [FiniteDimensional C Y] [IsGalois C Y]
    (hab : ∀ σ τ : Y ≃ₐ[C] Y, σ * τ = τ * σ)
    (hunram : TauCeti.Divisor.different Fq Y hC = 0)
    (f : Cˣ) :
    frobDiv hC hY hab hunram (TauCeti.Divisor.principal hC f) = 0 :=
  frobDiv_eq_zero_of_forall_primePow_cyclic hC hY hexY hab hunram (fun E _ _ _ _ hE hexE _ _ _ _ habE hunramE ℓ r hℓ hr hcard g ↦ by
    let p := ringChar Fq
    have : CharP Fq p := ringChar.charP Fq
    have hp : p.Prime := CharP.char_is_prime Fq p
    have : Fact p.Prime := ⟨hp⟩
    by_cases hℓp : ℓ = p
    · subst hℓp
      exact frobDiv_principal_eq_zero_of_primePow_char hC hE habE hunramE p r hr hcard g
    · have hcop : Nat.Coprime (Nat.card (E ≃ₐ[C] E)) (ringChar Fq) := by
        rw [hcard]
        exact (hℓ.coprime_iff_not_dvd.mpr fun hdvd ↦
          hℓp ((hp.dvd_iff_eq hℓ.ne_one).mp hdvd).symm).pow_left r
      exact frobDiv_principal_eq_zero_of_coprime hC hE hexE habE hunramE hcop g) f

end ArtinReciprocity

section ArtinLFunction

open TauCeti TauCeti.AlgebraicGeometry Kummer.Preliminaries
open scoped Polynomial

private theorem artin_logOf_expand {A : Type*} [CommRing A] [Algebra ℚ A]
    (p : ℕ) (hp : p ≠ 0) {f : PowerSeries A} (hf : PowerSeries.constantCoeff f = 1) :
    PowerSeries.logOf (PowerSeries.expand p hp f) = PowerSeries.expand p hp (PowerSeries.logOf f) := by
  have hlogc : PowerSeries.constantCoeff (PowerSeries.logOf f) = 0 := PowerSeries.constantCoeff_logOf hf
  have hsub : PowerSeries.HasSubst (PowerSeries.logOf f) := by
    rw [PowerSeries.HasSubst, show MvPowerSeries.constantCoeff (PowerSeries.logOf f) = 0 from hlogc]
    exact IsNilpotent.zero
  have hc : PowerSeries.constantCoeff (PowerSeries.expand p hp (PowerSeries.logOf f)) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_expand]; simp [hlogc]
  have hsubst := PowerSeries.expand_subst p hp hsub (PowerSeries.exp A)
  rw [PowerSeries.subst_exp_logOf hf] at hsubst
  change PowerSeries.expand p hp f =
    PowerSeries.subst (PowerSeries.expand p hp (PowerSeries.logOf f)) (PowerSeries.exp A) at hsubst
  rw [hsubst, PowerSeries.logOf_subst_exp hc]

private theorem artin_logOf_pow {A : Type*} [CommRing A] [Algebra ℚ A]
    {f : PowerSeries A} (hf : PowerSeries.constantCoeff f = 1) (d : ℕ) :
    PowerSeries.logOf (f ^ d) = (d : ℚ) • PowerSeries.logOf f := by
  induction d with
  | zero => simp [PowerSeries.logOf_one]
  | succ d ih =>
    rw [pow_succ, PowerSeries.logOf_mul (by simp [hf]) hf, ih, Nat.cast_succ, add_smul, one_smul]

private theorem artin_powerSeries_mk_pow_mul {R : Type*} [Ring R] (a : R) :
    PowerSeries.mk (fun n ↦ a ^ n) * (1 - PowerSeries.C a * PowerSeries.X) = 1 := by
  rw [mul_sub, mul_one, ← mul_assoc, PowerSeries.ext_iff]
  rintro (_ | n) <;> simp [pow_succ]

private theorem artin_logOf_zetaSeries_complex {Fq F : Type*} [Field Fq] [Finite Fq] [Field F]
    [Algebra Fq F] (hF : TauCeti.IsFunctionField Fq F) :
    PowerSeries.logOf ((zetaSeries Fq F).map (algebraMap ℚ ℂ)) =
      PowerSeries.mk fun k ↦ (k : ℚ)⁻¹ • (zetaPlaceSum Fq F k : ℂ) := by
  have hQ := (PowerSeries.logOf_eq_mk_iff (constantCoeff_zetaSeries hF) _).mp (logOf_zetaSeries hF)
  rw [PowerSeries.logOf_eq_mk_iff (by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_zetaSeries hF, map_one])]
  ext m
  have hC := congrArg (algebraMap ℚ ℂ) (congrArg (PowerSeries.coeff m) hQ)
  simp only [PowerSeries.coeff_mul, PowerSeries.coeff_derivative, PowerSeries.coeff_map, map_sum,
    map_mul] at hC ⊢
  push_cast at hC ⊢
  rw [← hC]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp

private theorem artin_reverse_prod_factor (P : Polynomial ℂ) (hP0 : P.coeff 0 = 1) :
    ∃ β : Fin P.natDegree → ℂ,
      P = ∏ i : Fin P.natDegree, (1 - Polynomial.C (β i) * Polynomial.X) := by
  have htd : P.natTrailingDegree = 0 := Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr (by rw [hP0]; exact one_ne_zero))
  have hrev_monic : P.reverse.Monic := by
    rw [Polynomial.Monic, Polynomial.reverse_leadingCoeff, Polynomial.trailingCoeff, htd, hP0]
  have hrev_deg : P.reverse.natDegree = P.natDegree := by rw [Polynomial.reverse_natDegree, htd, Nat.sub_zero]
  have hsplits : P.reverse.Splits := IsAlgClosed.splits _
  have hLlen : P.reverse.roots.toList.length = P.natDegree := by
    simpa [hrev_deg] using Polynomial.splits_iff_card_roots.mp hsplits
  let β : Fin P.natDegree → ℂ := fun i ↦ P.reverse.roots.toList.get (Fin.cast hLlen.symm i)
  have hlist_prod : ∀ (M : List ℂ) (f : ℂ → Polynomial ℂ),
      (M.map f).prod = ∏ i : Fin M.length, f (M.get i) := fun M f ↦ by
    induction M with
    | nil => simp
    | cons a M ih =>
      rw [List.map_cons, List.prod_cons, ih]
      symm
      rw [Fintype.prod_equiv (finCongr List.length_cons) (fun i ↦ f ((a :: M).get i))
        (fun i ↦ f ((a :: M).get (finCongr List.length_cons.symm i))) fun _ ↦ by simp,
        Fin.prod_univ_succ]
      simp
  have hrev_prod : P.reverse = ∏ i : Fin P.natDegree, (Polynomial.X - Polynomial.C (β i)) := by
    rw [hsplits.eq_prod_roots_of_monic hrev_monic, ← Multiset.coe_toList P.reverse.roots,
      Multiset.map_coe, Multiset.prod_coe, hlist_prod]
    exact Fintype.prod_equiv (finCongr hLlen) _ _ fun _ ↦ rfl
  have hrev_rev : P.reverse.reverse = P := by
    ext k
    by_cases hk : k ≤ P.natDegree
    · rw [Polynomial.coeff_reverse, hrev_deg, Polynomial.coeff_reverse, Polynomial.revAt_le hk,
        Polynomial.revAt_le (Nat.sub_le _ _), Nat.sub_sub_self hk]
    · have hlt : P.natDegree < k := by omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt
        (lt_of_le_of_lt ((Polynomial.reverse_natDegree_le _).trans hrev_deg.le) hlt),
        Polynomial.coeff_eq_zero_of_natDegree_lt hlt]
  have hrev_fin : ∀ {n : ℕ} (f : Fin n → Polynomial ℂ),
      (∏ i : Fin n, f i).reverse = ∏ i : Fin n, (f i).reverse := fun {n} f ↦ by
    induction n with
    | zero => simpa using Polynomial.reverse_C (1 : ℂ)
    | succ n ih => rw [Fin.prod_univ_succ, Polynomial.reverse_mul_of_domain, ih, Fin.prod_univ_succ]
  have hrev_sub : ∀ r : ℂ, (Polynomial.X - Polynomial.C r).reverse = 1 - Polynomial.C r * Polynomial.X := fun r ↦ by
    have hdeg : (Polynomial.X - Polynomial.C r).natDegree = 1 := Polynomial.natDegree_X_sub_C r
    ext (_ | _ | k)
    · simp [Polynomial.coeff_reverse, hdeg, Polynomial.revAt]
    · simp [Polynomial.coeff_reverse, hdeg, Polynomial.revAt, Polynomial.coeff_one]
    · have h1 : (Polynomial.X - Polynomial.C r).reverse.natDegree ≤ 1 := (Polynomial.reverse_natDegree_le _).trans hdeg.le
      have h2 : (1 - Polynomial.C r * Polynomial.X : Polynomial ℂ).natDegree ≤ 1 := by compute_degree!
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
  refine ⟨β, ?_⟩
  calc P = P.reverse.reverse := hrev_rev.symm
    _ = (∏ i : Fin P.natDegree, (Polynomial.X - Polynomial.C (β i))).reverse := by rw [hrev_prod]
    _ = ∏ i : Fin P.natDegree, (Polynomial.X - Polynomial.C (β i)).reverse := hrev_fin _
    _ = ∏ i : Fin P.natDegree, (1 - Polynomial.C (β i) * Polynomial.X) :=
      Finset.prod_congr rfl fun i _ ↦ hrev_sub (β i)

private theorem artin_poly_coeff_sum {R : Type*} [Semiring R] {ι : Type*}
    (s : Finset ι) (f : ι → Polynomial R) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih => rw [Finset.sum_cons, Polynomial.coeff_add, ih, Finset.sum_cons]

private theorem artin_poly_coe_prod {R : Type*} [CommRing R] {ι : Type*}
    (s : Finset ι) (f : ι → Polynomial R) :
    ((∏ i ∈ s, f i : Polynomial R) : PowerSeries R) = ∏ i ∈ s, (f i : PowerSeries R) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih => simp [Polynomial.coe_mul, ih]

open scoped Classical in
private theorem sum_monoidHom_eq_ite_card {G : Type*} [CommGroup G] [Finite G]
    [Fintype (G →* ℂˣ)] (σ : G) :
    ∑ χ : G →* ℂˣ, ((χ σ : ℂˣ) : ℂ) = if σ = 1 then (Nat.card G : ℂ) else 0 := by
  by_cases hσ : σ = 1
  · subst hσ
    simp [← Nat.card_eq_fintype_card, CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity G ℂ]
  · rw [ite_eq_right hσ]
    obtain ⟨χ₀, hχ₀⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity G ℂ hσ
    have hχ₀_ne : ((χ₀ σ : ℂˣ) : ℂ) - 1 ≠ 0 :=
      sub_ne_zero.mpr fun h ↦ hχ₀ (Units.ext (by simpa using h))
    set S : ℂ := ∑ χ : G →* ℂˣ, ((χ σ : ℂˣ) : ℂ)
    have hmul : ((χ₀ σ : ℂˣ) : ℂ) * S = S := by
      calc ((χ₀ σ : ℂˣ) : ℂ) * S
          = ∑ χ : G →* ℂˣ, (((χ₀ * χ) σ : ℂˣ) : ℂ) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun χ _ ↦ by simp
        _ = S := Fintype.sum_bijective (χ₀ * ·) (Group.mulLeft_bijective χ₀) _ _ fun _ ↦ rfl
    exact (mul_eq_zero.mp (by linear_combination hmul : (((χ₀ σ : ℂˣ) : ℂ) - 1) * S = 0)).resolve_left hχ₀_ne

private theorem sum_finPlacesDvd_fiber {Fq C L : Type*} [Field Fq] [Finite Fq]
    [Field C] [Field L] [Algebra Fq C] [Algebra Fq L] [Algebra C L] [IsScalarTower Fq C L]
    (hC : TauCeti.IsFunctionField Fq C) (hL : TauCeti.IsFunctionField Fq L)
    [FiniteDimensional C L] [IsGalois C L]
    (habL : ∀ σ τ : L ≃ₐ[C] L, σ * τ = τ * σ)
    (hunramL : TauCeti.Divisor.different Fq L hC = 0)
    {n : ℕ} (hn : 1 ≤ n) (g : TauCeti.Place Fq C → ℂ) :
    ∑ Q ∈ finPlacesDvd hL hn, g (Q.restrict Fq C) * (Q.degree : ℂ) =
      ∑ P ∈ finPlacesDvd hC hn,
        (if orderOf (placeFrob hC hL hunramL P) ∣ n / P.degree then
          (Nat.card (L ≃ₐ[C] L) : ℂ) else 0) * g P * (P.degree : ℂ) := by
  classical
  have hmaps : ∀ Q ∈ finPlacesDvd hL hn, Q.restrict Fq C ∈ finPlacesDvd hC hn := fun Q hQ ↦ by
    rw [mem_finPlacesDvd hL hn] at hQ; rw [mem_finPlacesDvd hC hn]
    exact dvd_trans (dvd_mul_right _ _) ((TauCeti.Place.degree_eq_degree_restrict_mul_relativeDegree Fq C Q) ▸ hQ)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun P hP ↦ ?_
  rw [mem_finPlacesDvd hC hn] at hP
  set fP := orderOf (placeFrob hC hL hunramL P)
  have hdegP_pos : 0 < P.degree := TauCeti.Place.one_le_degree_of_isFunctionField P hC
  have hn_eq : n = P.degree * (n / P.degree) := (Nat.mul_div_cancel' hP).symm
  have hQ_info : ∀ Q : TauCeti.Place Fq L, Q.restrict Fq C = P →
      TauCeti.Place.relativeDegree Fq C Q = fP ∧ Q.degree = P.degree * fP := fun Q hQ ↦ by
    have hrel : TauCeti.Place.relativeDegree Fq C Q = fP := by
      dsimp only [fP]; rw [← hQ]; exact (orderOf_placeFrob_eq_relativeDegree hC hL habL hunramL).symm
    exact ⟨hrel, by rw [TauCeti.Place.degree_eq_degree_restrict_mul_relativeDegree Fq C Q, hQ, hrel]⟩
  by_cases hdvd : fP ∣ n / P.degree
  · rw [ite_eq_left hdvd]
    have hfin := TauCeti.Place.finite_setOf_restrict_eq (k' := Fq) (F' := L) Fq C P
    have hfib_eq : Finset.filter (fun Q : TauCeti.Place Fq L ↦ Q.restrict Fq C = P) (finPlacesDvd hL hn) =
        hfin.toFinset := by
      ext Q
      simp only [Finset.mem_filter, mem_finPlacesDvd hL hn, hfin.mem_toFinset, Set.mem_ofPred_eq]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨by rw [(hQ_info Q h).2, hn_eq]; exact Nat.mul_dvd_mul_left _ hdvd, h⟩⟩
    rw [hfib_eq, Finset.sum_congr rfl (fun Q hQ ↦ by
      have hQP := hfin.mem_toFinset.mp hQ
      rw [hQP, (hQ_info Q hQP).2]),
      Finset.sum_const, nsmul_eq_mul, ← Set.ncard_eq_toFinset_card _ hfin]
    obtain ⟨Q₀, hQ₀⟩ := TauCeti.Place.restrict_surjective_of_finiteDimensional hC hL P
    dsimp only at hQ₀
    have hfund := TauCeti.Place.ncard_mul_ramificationIdx_mul_relativeDegree_eq_finrank (k := Fq) (F := C) Q₀
    rw [(ramificationIdx_eq_one_and_isSeparable_of_different_eq_zero hC hunramL Q₀).1, one_mul,
      (hQ_info Q₀ hQ₀).1, hQ₀, ← IsGalois.card_aut_eq_finrank C L] at hfund
    have hfundC : ({Q : TauCeti.Place Fq L | Q.restrict Fq C = P}.ncard : ℂ) * (fP : ℂ) =
        (Nat.card (L ≃ₐ[C] L) : ℂ) := by exact_mod_cast hfund
    push_cast
    linear_combination (g P * (P.degree : ℂ)) * hfundC
  · rw [ite_eq_right hdvd, zero_mul, zero_mul]
    refine Finset.sum_eq_zero fun Q hQ ↦ ?_
    rw [Finset.mem_filter, mem_finPlacesDvd hL hn] at hQ
    rw [(hQ_info Q hQ.2).2, hn_eq, Nat.mul_dvd_mul_iff_left hdegP_pos] at hQ
    exact absurd hQ.1 hdvd

section ArtinEff
variable {Fq C : Type*} [Field Fq] [Finite Fq] [Field C] [Algebra Fq C] (hC : TauCeti.IsFunctionField Fq C)

open scoped Classical in
private noncomputable def artinEffSet (S : Finset (TauCeti.Place Fq C)) (n : ℕ) :
    Finset (TauCeti.Divisor Fq C) :=
  (Divisor.finite_setOf_nonneg_degree_le hC n).toFinset.filter
    fun D ↦ D.support ⊆ S ∧ Divisor.degree D = (n : ℤ)

private theorem mem_artinEffSet {S : Finset (TauCeti.Place Fq C)} {n : ℕ} {D : TauCeti.Divisor Fq C} :
    D ∈ artinEffSet hC S n ↔ 0 ≤ D ∧ D.support ⊆ S ∧ Divisor.degree D = (n : ℤ) := by
  classical
  simp only [artinEffSet, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  exact ⟨fun h ↦ ⟨h.1.1, h.2.1, h.2.2⟩, fun h ↦ ⟨⟨h.1, le_of_eq h.2.2⟩, h.2.1, h.2.2⟩⟩

open scoped Classical in
private noncomputable def artinAllEffSet (n : ℕ) : Finset (TauCeti.Divisor Fq C) :=
  (Divisor.finite_setOf_nonneg_degree_le hC n).toFinset.filter fun D ↦ Divisor.degree D = (n : ℤ)

private theorem mem_artinAllEffSet {n : ℕ} {D : TauCeti.Divisor Fq C} :
    D ∈ artinAllEffSet hC n ↔ 0 ≤ D ∧ Divisor.degree D = (n : ℤ) := by
  classical
  simp only [artinAllEffSet, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, le_of_eq h.2⟩, h.2⟩⟩

private theorem artinAllEffSet_eq_artinEffSet {n m : ℕ} (hnm : n ≤ m) :
    artinAllEffSet hC n = artinEffSet hC (finPlacesLe hC m) n := by
  ext D
  rw [mem_artinAllEffSet hC, mem_artinEffSet hC]
  refine ⟨fun h ↦ ⟨h.1, fun P hP ↦ ?_, h.2⟩, fun h ↦ ⟨h.1, h.2.2⟩⟩
  have hle := Divisor.degree_le_degree_of_coeff_ne_zero h.1 (Finsupp.mem_support_iff.mp hP)
  rw [h.2] at hle; rw [mem_finPlacesLe]; omega

end ArtinEff

section ArtinSeries
variable {Fq C Y : Type*} [Field Fq] [Finite Fq] [Field C] [Field Y]
  [Algebra Fq C] [Algebra Fq Y] [Algebra C Y] [IsScalarTower Fq C Y]
  [FiniteDimensional C Y] [IsGalois C Y]

private noncomputable def artinDivWeight
    (hC : TauCeti.IsFunctionField Fq C) (hY : TauCeti.IsFunctionField Fq Y)
    (hab : ∀ σ τ : Y ≃ₐ[C] Y, σ * τ = τ * σ) (hunram : TauCeti.Divisor.different Fq Y hC = 0)
    (χ : (Y ≃ₐ[C] Y) →* ℂˣ) (D : TauCeti.Divisor Fq C) : ℂ :=
  ((χ (Additive.toMul (frobDiv hC hY hab hunram D)) : ℂˣ) : ℂ)

private theorem artinDivWeight_principal
    (hC : TauCeti.IsFunctionField Fq C) (hY : TauCeti.IsFunctionField Fq Y)
    (hexY : IsIntegrallyClosedIn Fq Y)
    (hab : ∀ σ τ : Y ≃ₐ[C] Y, σ * τ = τ * σ) (hunram : TauCeti.Divisor.different Fq Y hC = 0)
    (χ : (Y ≃ₐ[C] Y) →* ℂˣ) (f : Cˣ) :
    artinDivWeight hC hY hab hunram χ (Divisor.principal hC f) = 1 := by
  simp [artinDivWeight, frobDiv_principal_eq_zero hC hY hexY hab hunram f]

section ArtinSeriesTheorems
variable (hC : TauCeti.IsFunctionField Fq C) (hY : TauCeti.IsFunctionField Fq Y)
  (hab : ∀ σ τ : Y ≃ₐ[C] Y, σ * τ = τ * σ) (hunram : TauCeti.Divisor.different Fq Y hC = 0)

private theorem artinDivWeight_zero (χ : (Y ≃ₐ[C] Y) →* ℂˣ) :
    artinDivWeight hC hY hab hunram χ 0 = 1 := by simp [artinDivWeight]

private theorem artinDivWeight_add (χ : (Y ≃ₐ[C] Y) →* ℂˣ) (D₁ D₂ : TauCeti.Divisor Fq C) :
    artinDivWeight hC hY hab hunram χ (D₁ + D₂) =
      artinDivWeight hC hY hab hunram χ D₁ * artinDivWeight hC hY hab hunram χ D₂ := by
  simp [artinDivWeight, map_add, toMul_add, map_mul, Units.val_mul]

private theorem artinDivWeight_nsmul (χ : (Y ≃ₐ[C] Y) →* ℂˣ) (n : ℕ) (D : TauCeti.Divisor Fq C) :
    artinDivWeight hC hY hab hunram χ (n • D) = (artinDivWeight hC hY hab hunram χ D) ^ n := by
  induction n with
  | zero => simp [artinDivWeight_zero]
  | succ n ih => rw [succ_nsmul, artinDivWeight_add, ih, pow_succ]

private theorem artinDivWeight_ofPoint (χ : (Y ≃ₐ[C] Y) →* ℂˣ) (P : TauCeti.Place Fq C) :
    artinDivWeight hC hY hab hunram χ (WeilDivisor.ofPoint P) =
      ((χ (placeFrob hC hY hunram P) : ℂˣ) : ℂ) := by
  simp [artinDivWeight, frobDiv_ofPoint]

end ArtinSeriesTheorems

private noncomputable def artinDivSumOn
    (hC : TauCeti.IsFunctionField Fq C) (hY : TauCeti.IsFunctionField Fq Y)
    (hab : ∀ σ τ : Y ≃ₐ[C] Y, σ * τ = τ * σ) (hunram : TauCeti.Divisor.different Fq Y hC = 0)
    (χ : (Y ≃ₐ[C] Y) →* ℂˣ) (S : Finset (TauCeti.Place Fq C)) (n : ℕ) : ℂ :=
  ∑ D ∈ artinEffSet hC S n, artinDivWeight hC hY hab hunram χ D

private noncomputable def artinCoeff
    (hC : TauCeti.IsFunctionField Fq C) (hY : TauCeti.IsFunctionField Fq Y)
    (hab : ∀ σ τ : Y ≃ₐ[C] Y, σ * τ = τ * σ) (hunram : TauCeti.Divisor.different Fq Y hC = 0)
    (χ : (Y ≃ₐ[C] Y) →* ℂˣ) (n : ℕ) : ℂ :=
  ∑ D ∈ artinAllEffSet hC n, artinDivWeight hC hY hab hunram χ D

private noncomputable def artinLSeries
    (hC : TauCeti.IsFunctionField Fq C) (hY : TauCeti.IsFunctionField Fq Y)
    (hab : ∀ σ τ : Y ≃ₐ[C] Y, σ * τ = τ * σ) (hunram : TauCeti.Divisor.different Fq Y hC = 0)
    (χ : (Y ≃ₐ[C] Y) →* ℂˣ) : PowerSeries ℂ :=
  PowerSeries.mk (artinCoeff hC hY hab hunram χ)

private noncomputable def artinPlaceSum
    (hC : TauCeti.IsFunctionField Fq C) (hY : TauCeti.IsFunctionField Fq Y)
    (hunram : TauCeti.Divisor.different Fq Y hC = 0)
    (χ : (Y ≃ₐ[C] Y) →* ℂˣ) (k : ℕ) : ℂ :=
  if hk : 1 ≤ k then
    ∑ P ∈ finPlacesDvd hC hk,
      (P.degree : ℂ) * ((χ (placeFrob hC hY hunram P ^ (k / P.degree)) : ℂˣ) : ℂ)
  else 0

variable (hC : TauCeti.IsFunctionField Fq C) (hY : TauCeti.IsFunctionField Fq Y)
  (hab : ∀ σ τ : Y ≃ₐ[C] Y, σ * τ = τ * σ) (hunram : TauCeti.Divisor.different Fq Y hC = 0)

private theorem artinCoeff_zero (χ : (Y ≃ₐ[C] Y) →* ℂˣ) :
    artinCoeff hC hY hab hunram χ 0 = 1 := by
  have hset : artinAllEffSet hC 0 = {0} := by
    ext D
    rw [mem_artinAllEffSet hC, Finset.mem_singleton]
    exact ⟨fun ⟨h0, hd⟩ ↦ (Divisor.degree_eq_zero_iff hC h0).mp hd, fun h ↦ by subst h; exact ⟨le_rfl, by simp⟩⟩
  rw [artinCoeff, hset, Finset.sum_singleton, artinDivWeight_zero]

private theorem constantCoeff_artinLSeries (χ : (Y ≃ₐ[C] Y) →* ℂˣ) :
    PowerSeries.constantCoeff (artinLSeries hC hY hab hunram χ) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, artinLSeries, PowerSeries.coeff_mk, artinCoeff_zero]

private theorem artinLSeries_one :
    artinLSeries hC hY hab hunram 1 = (zetaSeries Fq C).map (algebraMap ℚ ℂ) := by
  ext n
  rw [artinLSeries, PowerSeries.coeff_mk, PowerSeries.coeff_map, zetaSeries, PowerSeries.coeff_mk,
    artinCoeff]
  have hterm : ∑ D ∈ artinAllEffSet hC n, artinDivWeight hC hY hab hunram 1 D =
      ((artinAllEffSet hC n).card : ℂ) := by simp [artinDivWeight]
  have heqv : {D : Divisor Fq C // 0 ≤ D ∧ Divisor.degree D = (n : ℤ)} ≃ artinAllEffSet hC n :=
    ⟨fun ⟨D, hD⟩ ↦ ⟨D, (mem_artinAllEffSet hC).mpr hD⟩,
     fun ⟨D, hD⟩ ↦ ⟨D, (mem_artinAllEffSet hC).mp hD⟩, fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
  rw [hterm, effDivisorCount, Nat.card_congr heqv, Nat.card_eq_fintype_card, Fintype.card_coe]
  simp

private theorem coeff_prod_expand_artin_eq (χ : (Y ≃ₐ[C] Y) →* ℂˣ)
    (S : Finset (TauCeti.Place Fq C)) :
    ∀ n : ℕ, PowerSeries.coeff n
        (∏ P ∈ S, PowerSeries.expand P.degree
          (by have := TauCeti.Place.one_le_degree_of_isFunctionField P hC; omega)
          (PowerSeries.mk fun k ↦ (artinDivWeight hC hY hab hunram χ (WeilDivisor.ofPoint P)) ^ k)) =
      artinDivSumOn hC hY hab hunram χ S n := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro n
    simp only [Finset.prod_empty, PowerSeries.coeff_one, artinDivSumOn]
    rcases eq_or_ne n 0 with rfl | hn0
    · have hset : artinEffSet hC ∅ 0 = {0} := by
        ext D; rw [mem_artinEffSet hC, Finset.mem_singleton]
        exact ⟨fun h ↦ (Divisor.degree_eq_zero_iff hC h.1).mp h.2.2, fun h ↦ by subst h; exact ⟨le_rfl, by simp, by simp⟩⟩
      simp [hset, artinDivWeight_zero]
    · have hset : artinEffSet hC ∅ n = ∅ := by
        ext D; rw [mem_artinEffSet hC]
        refine ⟨fun ⟨_, hsub, hdeg⟩ ↦ ?_, fun h ↦ absurd h (Finset.notMem_empty D)⟩
        have hD0 : D = 0 := by ext P; by_contra hP; exact Finset.notMem_empty P (hsub (Finsupp.mem_support_iff.mpr hP))
        rw [hD0, map_zero] at hdeg; exact False.elim (hn0 (by omega))
      simp [hn0, hset]
  | @insert P₀ S hP₀ ih =>
    intro n
    set d := P₀.degree
    have hd : 1 ≤ d := TauCeti.Place.one_le_degree_of_isFunctionField P₀ hC
    have hd0 : d ≠ 0 := by omega
    set a₀ := artinDivWeight hC hY hab hunram χ (WeilDivisor.ofPoint P₀)
    rw [Finset.prod_insert hP₀, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun x y ↦ PowerSeries.coeff x (PowerSeries.expand d hd0 (PowerSeries.mk fun k ↦ a₀ ^ k)) *
          PowerSeries.coeff y (∏ P ∈ S, PowerSeries.expand P.degree
            (by have := TauCeti.Place.one_le_degree_of_isFunctionField P hC; omega)
            (PowerSeries.mk fun k ↦ (artinDivWeight hC hY hab hunram χ (WeilDivisor.ofPoint P)) ^ k))) n]
    have hcoeff_split :
        (∑ x ∈ Finset.range (n + 1),
          PowerSeries.coeff x (PowerSeries.expand d hd0 (PowerSeries.mk fun k ↦ a₀ ^ k)) *
            PowerSeries.coeff (n - x)
              (∏ P ∈ S, PowerSeries.expand P.degree
                (by have := TauCeti.Place.one_le_degree_of_isFunctionField P hC; omega)
                (PowerSeries.mk fun k ↦
                  (artinDivWeight hC hY hab hunram χ (WeilDivisor.ofPoint P)) ^ k))) =
          ∑ k ∈ Finset.range (n / d + 1), a₀ ^ k * artinDivSumOn hC hY hab hunram χ S (n - k * d) := by
      have hterm : ∀ x ∈ Finset.range (n + 1),
          PowerSeries.coeff x (PowerSeries.expand d hd0 (PowerSeries.mk fun k ↦ a₀ ^ k)) *
            PowerSeries.coeff (n - x)
              (∏ P ∈ S, PowerSeries.expand P.degree
                (by have := TauCeti.Place.one_le_degree_of_isFunctionField P hC; omega)
                (PowerSeries.mk fun k ↦
                  (artinDivWeight hC hY hab hunram χ (WeilDivisor.ofPoint P)) ^ k)) =
            if d ∣ x then a₀ ^ (x / d) * artinDivSumOn hC hY hab hunram χ S (n - x) else 0 := fun x _ ↦ by
        rw [PowerSeries.coeff_expand, ih (n - x), PowerSeries.coeff_mk]; split_ifs <;> ring
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
      refine Finset.sum_bij (fun x _ ↦ x / d)
        (fun x hx ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by
          rw [Finset.mem_filter, Finset.mem_range] at hx; omega))))
        (fun x₁ hx₁ x₂ hx₂ hx ↦ by
          rw [Finset.mem_filter] at hx₁ hx₂; rw [← Nat.div_mul_cancel hx₁.2, ← Nat.div_mul_cancel hx₂.2, hx])
        (fun k hk ↦ ⟨k * d, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by
          rw [Finset.mem_range] at hk
          have h1 : k * d ≤ (n / d) * d := Nat.mul_le_mul_right d (Nat.lt_succ_iff.mp hk)
          have h2 : (n / d) * d ≤ n := Nat.div_mul_le_self n d
          omega), dvd_mul_left d k⟩, Nat.mul_div_cancel k hd⟩)
        (fun x hx ↦ by rw [Finset.mem_filter] at hx; rw [Nat.div_mul_cancel hx.2])
    have hself : (WeilDivisor.ofPoint P₀) P₀ = 1 := WeilDivisor.coeff_ofPoint_self P₀
    have hne_pt : ∀ {Q : TauCeti.Place Fq C}, Q ≠ P₀ → (WeilDivisor.ofPoint P₀) Q = 0 :=
      fun h ↦ WeilDivisor.coeff_ofPoint_of_ne h
    have hsum_eq :
        artinDivSumOn hC hY hab hunram χ (insert P₀ S) n =
          ∑ p ∈ (Finset.range (n / d + 1)).sigma (fun k ↦ artinEffSet hC S (n - k * d)),
            a₀ ^ p.1 * artinDivWeight hC hY hab hunram χ p.2 := by
      refine Finset.sum_bij'
        (i := fun D _ ↦ ⟨(D P₀).toNat, D - (D P₀) • WeilDivisor.ofPoint P₀⟩)
        (j := fun p _ ↦ (p.1 : ℤ) • WeilDivisor.ofPoint P₀ + p.2) ?_ ?_ ?_ ?_ ?_
      · intro D hD
        obtain ⟨hD0, hsub, hdeg⟩ := (mem_artinEffSet hC).mp hD
        set k := (D P₀).toNat
        have hk_int : (k : ℤ) = D P₀ := Int.toNat_of_nonneg (hD0 P₀)
        have hkd_le : k * d ≤ n := by
          have hsubD : (D P₀) • WeilDivisor.ofPoint P₀ ≤ D := fun Q ↦ by
            by_cases hQP : Q = P₀
            · subst hQP; simp [Finsupp.smul_apply, hself]
            · simp [Finsupp.smul_apply, hne_pt hQP]; exact hD0 Q
          have hdeg_le := Divisor.degree_nonneg (sub_nonneg.mpr hsubD)
          rw [map_sub, map_zsmul, smul_eq_mul, Divisor.degree_ofPoint, hdeg, ← hk_int] at hdeg_le
          exact_mod_cast (by omega : (k : ℤ) * (P₀.degree : ℤ) ≤ n)
        rw [Finset.mem_sigma, Finset.mem_range, mem_artinEffSet hC]
        refine ⟨Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hd).mpr hkd_le), fun Q ↦ ?_, fun Q hQ ↦ ?_, ?_⟩
        · by_cases hQP : Q = P₀
          · subst hQP; simp [Finsupp.sub_apply, Finsupp.smul_apply, hself]
          · simp [Finsupp.sub_apply, Finsupp.smul_apply, hne_pt hQP]; exact hD0 Q
        · rw [Finsupp.mem_support_iff, Finsupp.sub_apply] at hQ
          by_cases hQP : Q = P₀
          · subst hQP; simp [Finsupp.smul_apply, hself] at hQ
          · simp only [Finsupp.smul_apply, smul_eq_mul, hne_pt hQP, mul_zero, sub_zero] at hQ
            exact (Finset.mem_insert.mp (hsub (Finsupp.mem_support_iff.mpr hQ))).resolve_left hQP
        · rw [map_sub, map_zsmul, smul_eq_mul, Divisor.degree_ofPoint, hdeg, ← hk_int, Nat.cast_sub hkd_le]
          push_cast; ring
      · rintro ⟨k, D'⟩ hp
        rw [Finset.mem_sigma, Finset.mem_range, mem_artinEffSet hC] at hp
        obtain ⟨hk_lt, hD'0, hsub', hdeg'⟩ := hp
        have hkd_le : k * d ≤ n := (Nat.le_div_iff_mul_le hd).mp (Nat.lt_succ_iff.mp hk_lt)
        rw [mem_artinEffSet hC]
        refine ⟨fun Q ↦ ?_, fun Q hQ ↦ ?_, ?_⟩
        · by_cases hQP : Q = P₀
          · subst hQP; simp [Finsupp.add_apply, Finsupp.smul_apply, hself]; exact add_nonneg (Int.natCast_nonneg k) (hD'0 Q)
          · simp [Finsupp.add_apply, Finsupp.smul_apply, hne_pt hQP]; exact hD'0 Q
        · rw [Finsupp.mem_support_iff, Finsupp.add_apply] at hQ
          by_cases hQP : Q = P₀
          · subst hQP; exact Finset.mem_insert_self _ _
          · simp only [Finsupp.smul_apply, smul_eq_mul, hne_pt hQP, mul_zero, zero_add] at hQ
            exact Finset.mem_insert_of_mem (hsub' (Finsupp.mem_support_iff.mpr hQ))
        · rw [map_add, map_zsmul, smul_eq_mul, Divisor.degree_ofPoint, hdeg', Nat.cast_sub hkd_le]; push_cast; ring
      · intro D hD; rw [Int.toNat_of_nonneg (((mem_artinEffSet hC).mp hD).1 P₀), add_sub_cancel]
      · rintro ⟨k, D'⟩ hp
        rw [Finset.mem_sigma, Finset.mem_range, mem_artinEffSet hC] at hp
        have hD'P₀ : D' P₀ = 0 := Finsupp.notMem_support_iff.mp fun hmem ↦ hP₀ (hp.2.2.1 hmem)
        have hcoefP₀ : ((k : ℤ) • WeilDivisor.ofPoint P₀ + D') P₀ = (k : ℤ) := by
          simp [Finsupp.add_apply, Finsupp.smul_apply, hself, hD'P₀]
        refine Sigma.ext (by rw [hcoefP₀]; exact Int.toNat_natCast k) (heq_of_eq ?_)
        dsimp only; rw [hcoefP₀, add_sub_cancel_left]
      · intro D hD
        have hk_int : ((D P₀).toNat : ℤ) = D P₀ := Int.toNat_of_nonneg (((mem_artinEffSet hC).mp hD).1 P₀)
        conv_lhs => rw [show D = ((D P₀).toNat : ℤ) • WeilDivisor.ofPoint P₀ +
          (D - (D P₀) • WeilDivisor.ofPoint P₀) by rw [hk_int, add_sub_cancel], artinDivWeight_add]
        rw [show ((D P₀).toNat : ℤ) • WeilDivisor.ofPoint P₀ = (D P₀).toNat • WeilDivisor.ofPoint P₀ from rfl,
          artinDivWeight_nsmul]
    rw [hcoeff_split, hsum_eq, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun _ _ ↦ by dsimp only; rw [← Finset.mul_sum]; rfl

private theorem logOf_artinLSeries (χ : (Y ≃ₐ[C] Y) →* ℂˣ) :
    PowerSeries.logOf (artinLSeries hC hY hab hunram χ) =
      PowerSeries.mk fun k ↦ (k : ℚ)⁻¹ • artinPlaceSum hC hY hunram χ k := by
  rw [PowerSeries.logOf_eq_mk_iff (constantCoeff_artinLSeries hC hY hab hunram χ)]
  ext m
  set N := m + 1
  set S := finPlacesLe hC N
  set E : PowerSeries ℂ := ∏ P ∈ S, PowerSeries.expand P.degree
    (by have := TauCeti.Place.one_le_degree_of_isFunctionField P hC; omega)
    (PowerSeries.mk fun k ↦ (artinDivWeight hC hY hab hunram χ (WeilDivisor.ofPoint P)) ^ k)
  have hEc_fac : ∀ P ∈ S, PowerSeries.constantCoeff (PowerSeries.expand P.degree
      (by have := TauCeti.Place.one_le_degree_of_isFunctionField P hC; omega)
      (PowerSeries.mk fun k ↦ (artinDivWeight hC hY hab hunram χ (WeilDivisor.ofPoint P)) ^ k)) = 1 := fun P _ ↦ by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_expand]; simp
  have hEc : PowerSeries.constantCoeff E = 1 := by rw [map_prod]; exact Finset.prod_eq_one hEc_fac
  let t : ℕ → ℂ := fun k ↦ ∑ P ∈ S, if P.degree ∣ k then
    (P.degree : ℂ) * ((χ (placeFrob hC hY hunram P ^ (k / P.degree)) : ℂˣ) : ℂ) else 0
  have hlog_factor : ∀ P ∈ S,
      PowerSeries.logOf (PowerSeries.expand P.degree
        (by have := TauCeti.Place.one_le_degree_of_isFunctionField P hC; omega)
        (PowerSeries.mk fun k ↦ (artinDivWeight hC hY hab hunram χ (WeilDivisor.ofPoint P)) ^ k)) =
      PowerSeries.mk fun k ↦ (k : ℚ)⁻¹ •
        if P.degree ∣ k then
          (P.degree : ℂ) * ((χ (placeFrob hC hY hunram P ^ (k / P.degree)) : ℂˣ) : ℂ) else 0 := by
    intro P _
    set d := P.degree
    have hd0 : d ≠ 0 := by have := TauCeti.Place.one_le_degree_of_isFunctionField P hC; omega
    set a := artinDivWeight hC hY hab hunram χ (WeilDivisor.ofPoint P)
    set f : PowerSeries ℂ := PowerSeries.mk fun k ↦ a ^ k
    have hfc : PowerSeries.constantCoeff f = 1 := by simp [f]
    have hlog_add := PowerSeries.logOf_mul hfc (by simp : PowerSeries.constantCoeff (1 - PowerSeries.C a * PowerSeries.X) = 1)
    rw [artin_powerSeries_mk_pow_mul a, PowerSeries.logOf_one] at hlog_add
    have hlog_f : PowerSeries.logOf f = PowerSeries.mk fun k ↦ (k : ℚ)⁻¹ • a ^ k := by
      rw [eq_neg_of_add_eq_zero_left hlog_add.symm, PowerSeries.logOf_one_sub_C_mul_X]
      ext k; simp only [map_neg, PowerSeries.coeff_mk, Rat.smul_def]; ring
    rw [artin_logOf_expand d hd0 hfc, hlog_f]
    ext k
    rw [PowerSeries.coeff_expand, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    have hapow : a ^ (k / d) = ((χ (placeFrob hC hY hunram P ^ (k / d)) : ℂˣ) : ℂ) := by
      rw [show a = ((χ (placeFrob hC hY hunram P) : ℂˣ) : ℂ) from artinDivWeight_ofPoint hC hY hab hunram χ P,
        map_pow, Units.val_pow_eq_pow_val]
    split_ifs with hdvd
    · rcases eq_or_ne k 0 with rfl | hk0
      · simp
      · have hk_eq : k = d * (k / d) := (Nat.mul_div_cancel' hdvd).symm
        have hkdr : k / d ≠ 0 := fun h0 ↦ hk0 (by rw [hk_eq, h0, mul_zero])
        rw [hapow]
        simp only [Rat.smul_def]
        have hk_c : (k : ℂ) = (d : ℂ) * ((k / d : ℕ) : ℂ) := by exact_mod_cast hk_eq
        have hd_c : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd0
        push_cast; rw [hk_c, mul_inv]
        dsimp only [d] at hd_c ⊢
        field_simp [hd_c]
    · simp
  have hlogE : PowerSeries.logOf E = PowerSeries.mk fun k ↦ (k : ℚ)⁻¹ • t k := by
    rw [PowerSeries.logOf_prod hEc_fac]
    ext k
    simp only [map_sum, PowerSeries.coeff_mk, t, Rat.smul_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun P hP ↦ ?_
    rw [hlog_factor P hP, PowerSeries.coeff_mk, Rat.smul_def]
  have hcoeff_le : ∀ j ≤ N, PowerSeries.coeff j (artinLSeries hC hY hab hunram χ) = PowerSeries.coeff j E :=
    fun j hj ↦ by rw [artinLSeries, PowerSeries.coeff_mk, coeff_prod_expand_artin_eq, artinCoeff,
      artinAllEffSet_eq_artinEffSet hC hj, artinDivSumOn]
  have ht_eq : ∀ k, 1 ≤ k → k ≤ N → t k = artinPlaceSum hC hY hunram χ k := fun k hk1 hkN ↦ by
    rw [artinPlaceSum, dite_eq_left hk1]
    simp only [t]; rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext P; simp only [Finset.mem_filter, mem_finPlacesLe, mem_finPlacesDvd hC hk1, S]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨le_trans (Nat.le_of_dvd hk1 h) hkN, h⟩⟩
  have hRHS : PowerSeries.coeff m (PowerSeries.derivative (R := ℂ) (artinLSeries hC hY hab hunram χ)) =
      PowerSeries.coeff m (PowerSeries.derivative (R := ℂ) E) := by
    simp only [PowerSeries.coeff_derivative]; rw [hcoeff_le (m + 1) le_rfl]
  have hLHS :
      PowerSeries.coeff m ((PowerSeries.mk fun k ↦ artinPlaceSum hC hY hunram χ (k + 1)) *
          artinLSeries hC hY hab hunram χ) =
        PowerSeries.coeff m ((PowerSeries.mk fun k ↦ t (k + 1)) * E) := by
    simp only [PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have := Finset.mem_antidiagonal.mp hx
    simp only [PowerSeries.coeff_mk]
    rw [ht_eq (x.1 + 1) (Nat.succ_pos _) (by omega), hcoeff_le x.2 (by omega)]
  rw [hLHS, hRHS, (PowerSeries.logOf_eq_mk_iff hEc t).mp hlogE]

open scoped Classical in
private theorem prod_artinLSeries_eq_zetaSeries :
    letI : CommGroup (Y ≃ₐ[C] Y) := ⟨hab⟩
    haveI : Finite ((Y ≃ₐ[C] Y) →* ℂˣ) :=
      Finite.of_equiv (Y ≃ₐ[C] Y)
        (CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity (Y ≃ₐ[C] Y) ℂ).some.symm.toEquiv
    letI : Fintype ((Y ≃ₐ[C] Y) →* ℂˣ) := Fintype.ofFinite _
    ((zetaSeries Fq C).map (algebraMap ℚ ℂ)) *
        (∏ χ ∈ (Finset.univ : Finset ((Y ≃ₐ[C] Y) →* ℂˣ)).erase 1,
          artinLSeries hC hY hab hunram χ) =
      (zetaSeries Fq Y).map (algebraMap ℚ ℂ) := by
  let : CommGroup (Y ≃ₐ[C] Y) := ⟨hab⟩
  have : Finite ((Y ≃ₐ[C] Y) →* ℂˣ) :=
    Finite.of_equiv (Y ≃ₐ[C] Y)
      (CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity (Y ≃ₐ[C] Y) ℂ).some.symm.toEquiv
  let : Fintype ((Y ≃ₐ[C] Y) →* ℂˣ) := Fintype.ofFinite _
  have hlog_eq :
      PowerSeries.logOf (∏ χ : (Y ≃ₐ[C] Y) →* ℂˣ, artinLSeries hC hY hab hunram χ) =
        PowerSeries.logOf ((zetaSeries Fq Y).map (algebraMap ℚ ℂ)) := by
    rw [PowerSeries.logOf_prod (fun χ _ ↦ constantCoeff_artinLSeries hC hY hab hunram χ),
      artin_logOf_zetaSeries_complex hY]
    ext k
    simp only [map_sum, logOf_artinLSeries hC hY hab hunram, PowerSeries.coeff_mk]
    by_cases hk : 1 ≤ k
    · have hsum_χ : ∑ χ : (Y ≃ₐ[C] Y) →* ℂˣ, artinPlaceSum hC hY hunram χ k = (zetaPlaceSum Fq Y k : ℂ) := by
        simp_rw [artinPlaceSum, dite_eq_left hk]
        rw [Finset.sum_comm]
        have hterm :
            (∑ P ∈ finPlacesDvd hC hk, ∑ χ : (Y ≃ₐ[C] Y) →* ℂˣ,
              (P.degree : ℂ) * ((χ (placeFrob hC hY hunram P ^ (k / P.degree)) : ℂˣ) : ℂ)) =
            ∑ P ∈ finPlacesDvd hC hk,
              (if orderOf (placeFrob hC hY hunram P) ∣ k / P.degree then
                (Nat.card (Y ≃ₐ[C] Y) : ℂ) else 0) * 1 * (P.degree : ℂ) := Finset.sum_congr rfl fun P _ ↦ by
          rw [← Finset.mul_sum, sum_monoidHom_eq_ite_card]
          simp_rw [orderOf_dvd_iff_pow_eq_one]
          split_ifs <;> ring
        rw [hterm, ← sum_finPlacesDvd_fiber hC hY hab hunram hk (fun _ ↦ 1),
          zetaPlaceSum_eq_sum_finPlacesDvd hY hk]
        simp
      rw [← hsum_χ, Finset.smul_sum]
    · obtain rfl : k = 0 := by omega
      simp
  have hc_prod : PowerSeries.constantCoeff (∏ χ : (Y ≃ₐ[C] Y) →* ℂˣ, artinLSeries hC hY hab hunram χ) = 1 := by
    rw [map_prod]; exact Finset.prod_eq_one fun χ _ ↦ constantCoeff_artinLSeries hC hY hab hunram χ
  have hc_Y : PowerSeries.constantCoeff ((zetaSeries Fq Y).map (algebraMap ℚ ℂ)) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_zetaSeries hY, map_one]
  have hprod_eq := (PowerSeries.logOf_inj hc_prod hc_Y).mp hlog_eq
  rwa [← Finset.mul_prod_erase Finset.univ (fun χ ↦ artinLSeries hC hY hab hunram χ) (Finset.mem_univ 1),
    artinLSeries_one] at hprod_eq

private theorem artinChar_nontrivial_on_degree_zero
    (hexC : IsIntegrallyClosedIn Fq C) (hexY : IsIntegrallyClosedIn Fq Y)
    (χ : (Y ≃ₐ[C] Y) →* ℂˣ) (hχ : χ ≠ 1) :
    ∃ D₀ : TauCeti.Divisor Fq C, TauCeti.Divisor.degree D₀ = 0 ∧
      artinDivWeight hC hY hab hunram χ D₀ ≠ 1 := by
  classical
  by_contra htriv
  push Not at htriv
  let : CommGroup (Y ≃ₐ[C] Y) := ⟨hab⟩
  let H := χ.ker
  let E := IntermediateField.fixedField H
  let : Algebra Fq E := ((algebraMap C E).comp (algebraMap Fq C)).toAlgebra
  have : IsScalarTower Fq Fq E := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower Fq C E := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower Fq E Y := .of_algebraMap_eq fun x ↦ by
    rw [RingHom.algebraMap_toAlgebra, RingHom.comp_apply,
      ← IsScalarTower.algebraMap_apply C (↥E) Y, ← IsScalarTower.algebraMap_apply Fq C Y]
  have : H.Normal := subgroup_normal_of_abelian hab H
  have : FiniteDimensional C E := FiniteDimensional.left C E Y
  have : Algebra.IsSeparable C E := Algebra.isSeparable_tower_bot_of_isSeparable C E Y
  have : IsGalois C E := IsGalois.of_fixedField_normal_subgroup H
  obtain ⟨hE, hexE, habE, hunramE, hres⟩ := frobDiv_fixedField hC hY hexY hab hunram H
  obtain ⟨σ₁, hσ₁⟩ : ∃ σ : Y ≃ₐ[C] Y, χ σ ≠ 1 := by
    by_contra hall; push Not at hall; exact hχ (MonoidHom.ext hall)
  have hker_res : (AlgEquiv.restrictNormalHom E : (Y ≃ₐ[C] Y) →* (E ≃ₐ[C] E)).ker = H := by
    rw [IntermediateField.restrictNormalHom_ker, IntermediateField.fixingSubgroup_fixedField]
  have hres_ne1 : AlgEquiv.restrictNormalHom E σ₁ ≠ 1 := fun h1 ↦
    hσ₁ (MonoidHom.mem_ker.mp (hker_res ▸ MonoidHom.mem_ker.mpr h1 : σ₁ ∈ H))
  have hm_ge2 : 2 ≤ Nat.card (E ≃ₐ[C] E) := by
    rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card_iff.mpr ⟨1, _, hres_ne1.symm⟩
  obtain ⟨D₁, hD₁⟩ := exists_divisor_degree_eq_one Fq C hC hexC
  set σ_Y : Y ≃ₐ[C] Y := Additive.toMul (frobDiv hC hY hab hunram D₁)
  set σ₀ : E ≃ₐ[C] E := AlgEquiv.restrictNormalHom E σ_Y
  have hfrobE_eq : ∀ P : TauCeti.Place Fq C, placeFrob hC hE hunramE P = σ₀ ^ P.degree := by
    intro P
    have hdeg0 : Divisor.degree (WeilDivisor.ofPoint P - (P.degree : ℤ) • D₁) = 0 := by
      rw [map_sub, map_zsmul, smul_eq_mul, Divisor.degree_ofPoint, hD₁, mul_one, sub_self]
    have hker_elem : placeFrob hC hY hunram P * (σ_Y ^ P.degree)⁻¹ ∈ H := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, map_pow]
      have h1 : ((χ (placeFrob hC hY hunram P) * (χ σ_Y ^ P.degree)⁻¹ : ℂˣ) : ℂ) = 1 := by
        simpa [artinDivWeight, sub_eq_add_neg, map_add, map_neg, map_zsmul, toMul_add,
          toMul_neg, toMul_zsmul, zpow_natCast, frobDiv_ofPoint, σ_Y, map_mul, map_inv,
          map_pow] using htriv (WeilDivisor.ofPoint P - (P.degree : ℤ) • D₁) hdeg0
      exact Units.ext (by simpa using h1)
    have hres_mul := MonoidHom.mem_ker.mp (hker_res ▸ hker_elem :
      placeFrob hC hY hunram P * (σ_Y ^ P.degree)⁻¹ ∈
        (AlgEquiv.restrictNormalHom E : (Y ≃ₐ[C] Y) →* (E ≃ₐ[C] E)).ker)
    have hresP : AlgEquiv.restrictNormalHom E (placeFrob hC hY hunram P) =
        placeFrob hC hE hunramE P := by
      have hp := hres (WeilDivisor.ofPoint P)
      rw [frobDiv_ofPoint, frobDiv_ofPoint] at hp
      exact congrArg Additive.toMul hp
    rw [map_mul, map_inv, map_pow, hresP] at hres_mul
    exact eq_of_mul_inv_eq_one hres_mul
  by_cases hσ₀ : σ₀ = 1
  · have hzeta_rel : ∀ n : ℕ, 1 ≤ n →
        zetaPlaceSum Fq E n = Nat.card (E ≃ₐ[C] E) * zetaPlaceSum Fq C n := fun n hn ↦ by
      have hfib := sum_finPlacesDvd_fiber hC hE habE hunramE hn (fun _ ↦ (1 : ℂ))
      have hfibC : (zetaPlaceSum Fq E n : ℂ) = (Nat.card (E ≃ₐ[C] E) : ℂ) * (zetaPlaceSum Fq C n : ℂ) := by
        rw [zetaPlaceSum_eq_sum_finPlacesDvd hE hn, zetaPlaceSum_eq_sum_finPlacesDvd hC hn]
        push_cast; simp only [one_mul, mul_one] at hfib
        rw [hfib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun P _ ↦ ?_
        rw [ite_eq_left (by rw [hfrobE_eq P, hσ₀, one_pow, orderOf_one]; exact one_dvd _)]
      exact_mod_cast hfibC
    set m_E := Nat.card (E ≃ₐ[C] E)
    have hlog_eq : PowerSeries.logOf (zetaSeries Fq E) =
        (m_E : ℚ) • PowerSeries.logOf (zetaSeries Fq C) := by
      rw [logOf_zetaSeries hE, logOf_zetaSeries hC]
      ext k
      rw [PowerSeries.coeff_smul, smul_eq_mul, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
      rcases eq_or_ne k 0 with rfl | hk0
      · simp
      · rw [hzeta_rel k (Nat.pos_of_ne_zero hk0), Nat.cast_mul, smul_eq_mul, smul_eq_mul]; ring
    have hpow_series : zetaSeries Fq E = (zetaSeries Fq C) ^ m_E := by
      rw [← artin_logOf_pow (constantCoeff_zetaSeries hC) m_E] at hlog_eq
      exact (PowerSeries.logOf_inj (constantCoeff_zetaSeries hE) (by simp [constantCoeff_zetaSeries hC])).mp hlog_eq
    have hδC : divDegGcd hC = 1 := (exists_divisor_degree_eq_one_iff_divDegGcd_eq_one hC).mp ⟨D₁, hD₁⟩
    obtain ⟨DE, hDE⟩ := exists_divisor_degree_eq_one Fq E hE hexE
    have hδE : divDegGcd hE = 1 := (exists_divisor_degree_eq_one_iff_divDegGcd_eq_one hE).mp ⟨DE, hDE⟩
    set q := Nat.card Fq
    let : Fintype Fq := Fintype.ofFinite Fq
    have hq1 : 1 < q := by dsimp only [q]; rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card
    have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast (lt_trans zero_lt_one hq1).ne'
    have hZC : zetaSeriesRed Fq C hC = zetaSeries Fq C := by ext k; simp [zetaSeriesRed, zetaSeries, hδC]
    have hZE : zetaSeriesRed Fq E hE = zetaSeries Fq E := by ext k; simp [zetaSeriesRed, zetaSeries, hδE]
    have hLC := zetaLPolyRed_rat_mul_zetaSeriesRed hC hexC
    have hLE := zetaLPolyRed_rat_mul_zetaSeriesRed hE hexE
    rw [hδC, pow_one, hZC] at hLC; rw [hδE, pow_one, hZE, hpow_series] at hLE
    have hpoly_ps :
        (((1 - Polynomial.X) * (1 - Polynomial.C (q : ℚ) * Polynomial.X)) ^ (m_E - 1) *
            (zetaLPolyRed Fq E hE).map (Int.castRingHom ℚ) : Polynomial ℚ) =
          (((zetaLPolyRed Fq C hC).map (Int.castRingHom ℚ)) ^ m_E : Polynomial ℚ) := by
      apply Polynomial.coe_injective (R := ℚ)
      have hLC_pow := congrArg (· ^ m_E) hLC; rw [mul_pow] at hLC_pow
      have hm_split : m_E = (m_E - 1) + 1 := (Nat.sub_add_cancel (by omega)).symm
      calc (((((1 - Polynomial.X) * (1 - Polynomial.C (q : ℚ) * Polynomial.X)) ^ (m_E - 1) *
              (zetaLPolyRed Fq E hE).map (Int.castRingHom ℚ) : Polynomial ℚ) : PowerSeries ℚ))
          = ((1 - PowerSeries.X) * (1 - PowerSeries.C (q : ℚ) * PowerSeries.X)) ^ (m_E - 1) *
              (((zetaLPolyRed Fq E hE).map (Int.castRingHom ℚ) : Polynomial ℚ) : PowerSeries ℚ) := by
            simp only [Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_sub,
              Polynomial.coe_one, Polynomial.coe_C, Polynomial.coe_X]
        _ = ((1 - PowerSeries.X) * (1 - PowerSeries.C (q : ℚ) * PowerSeries.X)) ^ ((m_E - 1) + 1) *
              (zetaSeries Fq C) ^ m_E := by rw [← hLE, pow_succ]; ring
        _ = ((1 - PowerSeries.X) * (1 - PowerSeries.C (q : ℚ) * PowerSeries.X)) ^ m_E *
              (zetaSeries Fq C) ^ m_E := by rw [← hm_split]
        _ = ((((zetaLPolyRed Fq C hC).map (Int.castRingHom ℚ)) ^ m_E : Polynomial ℚ) : PowerSeries ℚ) := by
            rw [hLC_pow, Polynomial.coe_pow]
    have heval := congrArg (Polynomial.eval (q : ℚ)⁻¹) hpoly_ps
    have hfac_zero : ((1 - Polynomial.X) * (1 - Polynomial.C (q : ℚ) * Polynomial.X)).eval (q : ℚ)⁻¹ = 0 := by
      simp [mul_inv_cancel₀ hq0]
    rw [Polynomial.eval_mul, Polynomial.eval_pow, hfac_zero, zero_pow (by omega : m_E - 1 ≠ 0),
      zero_mul, Polynomial.eval_pow] at heval
    have hne := zetaLPolyRed_eval_inv_ne_zero hC hexC
    rw [hδC, pow_one] at hne
    exact hne (eq_zero_of_pow_eq_zero heval.symm)
  · set m := orderOf σ₀
    have hm_pos : 0 < m := orderOf_pos σ₀
    have hm_ne1 : m ≠ 1 := fun h ↦ hσ₀ (orderOf_eq_one_iff.mp h)
    have hQ_dvd : ∀ Q : TauCeti.Place Fq E, m ∣ Q.degree := fun Q ↦ by
      set P := Q.restrict Fq C
      have hrel : TauCeti.Place.relativeDegree Fq C Q = orderOf (σ₀ ^ P.degree) := by
        rw [← hfrobE_eq P]; exact (orderOf_placeFrob_eq_relativeDegree hC hE habE hunramE).symm
      rw [TauCeti.Place.degree_eq_degree_restrict_mul_relativeDegree Fq C Q, hrel, orderOf_pow]
      dsimp only [m]
      calc orderOf σ₀ = (orderOf σ₀).gcd P.degree * (orderOf σ₀ / (orderOf σ₀).gcd P.degree) :=
            (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
        _ ∣ P.degree * (orderOf σ₀ / (orderOf σ₀).gcd P.degree) :=
            Nat.mul_dvd_mul_right (Nat.gcd_dvd_right _ _) _
    obtain ⟨DE, hDE⟩ := exists_divisor_degree_eq_one Fq E hE hexE
    have hm_dvd_deg : (m : ℤ) ∣ Divisor.degree DE := by
      rw [Divisor.degree_eq_sum_support DE]
      exact Finset.dvd_sum fun Q _ ↦ dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr (hQ_dvd Q)) _
    rw [hDE] at hm_dvd_deg
    have hle := Int.le_of_dvd zero_lt_one hm_dvd_deg
    omega

private theorem artinCoeff_eq_zero_of_high_degree
    (hexC : IsIntegrallyClosedIn Fq C) (hexY : IsIntegrallyClosedIn Fq Y)
    (χ : (Y ≃ₐ[C] Y) →* ℂˣ) (hχ : χ ≠ 1)
    {d : ℕ} (hd : 2 * (TauCeti.genus Fq C : ℤ) - 1 ≤ (d : ℤ)) :
    artinCoeff hC hY hab hunram χ d = 0 := by
  classical
  set S_d := artinAllEffSet hC d
  let C_d : Finset (TauCeti.Place.orderSystem hC).ClassGroup :=
    (Divisor.finite_preimage_degreeClass_singleton hC (Divisor.finite_ker_degreeClass hC) d).toFinset
  have hmem_Cd : ∀ {c : (TauCeti.Place.orderSystem hC).ClassGroup},
      c ∈ C_d ↔ Divisor.degreeClass hC c = (d : ℤ) := fun {c} ↦ by simp [C_d]
  let rep : (TauCeti.Place.orderSystem hC).ClassGroup → TauCeti.Divisor Fq C :=
    fun c ↦ Classical.choose ((TauCeti.Place.orderSystem hC).divisorClass_surjective c)
  have hrep_spec : ∀ c, (TauCeti.Place.orderSystem hC).divisorClass (rep c) = c :=
    fun c ↦ Classical.choose_spec ((TauCeti.Place.orderSystem hC).divisorClass_surjective c)
  let χ_class : (TauCeti.Place.orderSystem hC).ClassGroup → ℂ :=
    fun c ↦ artinDivWeight hC hY hab hunram χ (rep c)
  have hχ_eq : ∀ D : TauCeti.Divisor Fq C,
      χ_class ((TauCeti.Place.orderSystem hC).divisorClass D) = artinDivWeight hC hY hab hunram χ D := fun D ↦ by
    obtain ⟨u, hu⟩ := (Divisor.linearlyEquivalent_iff hC).mp
      ((TauCeti.Place.orderSystem hC).divisorClass_eq_iff.mp (hrep_spec ((TauCeti.Place.orderSystem hC).divisorClass D)))
    dsimp only [χ_class]
    rw [show rep ((TauCeti.Place.orderSystem hC).divisorClass D) = Divisor.principal hC u + D by rw [hu]; abel_nf,
      artinDivWeight_add, artinDivWeight_principal hC hY hexY hab hunram χ u, one_mul]
  have hχ_add : ∀ c₁ c₂ : (TauCeti.Place.orderSystem hC).ClassGroup,
      χ_class (c₁ + c₂) = χ_class c₁ * χ_class c₂ := fun c₁ c₂ ↦ by
    rw [← hrep_spec c₁, ← hrep_spec c₂, ← map_add, hχ_eq, hχ_eq, hχ_eq, artinDivWeight_add]
  have hmaps : ∀ D ∈ S_d, (TauCeti.Place.orderSystem hC).divisorClass D ∈ C_d := fun D hD ↦ by
    rw [hmem_Cd, Divisor.degreeClass_divisorClass]; exact ((mem_artinAllEffSet hC).mp hD).2
  have hsum_part : artinCoeff hC hY hab hunram χ d =
      ∑ c ∈ C_d, ((S_d.filter fun D ↦ (TauCeti.Place.orderSystem hC).divisorClass D = c).card : ℂ) *
        χ_class c := by
    dsimp only [artinCoeff]; rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    trans ∑ D ∈ S_d.filter (fun D ↦ (TauCeti.Place.orderSystem hC).divisorClass D = c), χ_class c
    · exact Finset.sum_congr rfl fun D hD ↦ by rw [← (Finset.mem_filter.mp hD).2, hχ_eq]
    · rw [Finset.sum_const, nsmul_eq_mul]
  let : Fintype Fq := Fintype.ofFinite Fq
  have hq1_pos : 0 < Nat.card Fq - 1 := Nat.sub_pos_of_lt (by rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card)
  have hfib_card : ∀ c ∈ C_d,
      (S_d.filter fun D ↦ (TauCeti.Place.orderSystem hC).divisorClass D = c).card * (Nat.card Fq - 1) =
        Nat.card Fq ^ (d + 1 - TauCeti.genus Fq C) - 1 := by
    intro c hc
    set R := rep c
    have hdegR : Divisor.degree R = (d : ℤ) := by
      rw [← Divisor.degreeClass_divisorClass hC, hrep_spec c, hmem_Cd.mp hc]
    have hdim_int := Divisor.dim_eq_degree_add_one_sub_genus_of_two_mul_genus_sub_one_le_degree hC hexC (hdegR ▸ hd)
    have hdim : Divisor.dim (k := Fq) R = d + 1 - TauCeti.genus Fq C := by rw [hdegR] at hdim_int; omega
    have := TauCeti.finiteDimensional_riemannRochSpace hC R
    have : Finite ↥(riemannRochSpace (k := Fq) R) := Module.finite_of_finite Fq
    let : Fintype ↥(riemannRochSpace (k := Fq) R) := Fintype.ofFinite _
    set S_V : Finset ↥(riemannRochSpace (k := Fq) R) := Finset.univ.erase 0
    have hcard_SV : S_V.card = Nat.card Fq ^ (d + 1 - TauCeti.genus Fq C) - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, ← Nat.card_eq_fintype_card,
        Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := Fq),
        ← Divisor.dim_def, hdim]
    let toDiv : ↥(riemannRochSpace (k := Fq) R) → TauCeti.Divisor Fq C :=
      fun f ↦ if hf : (f : C) = 0 then 0 else Divisor.principal hC (Units.mk0 f.1 hf) + R
    have hmaps_V : ∀ f ∈ S_V, toDiv f ∈ S_d.filter fun D ↦ (TauCeti.Place.orderSystem hC).divisorClass D = c := by
      intro f hf
      have hf0 : (f : C) ≠ 0 := fun h0 ↦ (Finset.mem_erase.mp hf).1 (Subtype.ext h0)
      rw [Finset.mem_filter, mem_artinAllEffSet hC, show toDiv f = Divisor.principal hC (Units.mk0 f.1 hf0) + R from dite_eq_right hf0]
      refine ⟨⟨(mem_riemannRochSpace_units_iff hC (z := Units.mk0 f.1 hf0)).mp f.2, ?_⟩, ?_⟩
      · rw [map_add, Divisor.degree_principal hC, zero_add, hdegR]
      · rw [← hrep_spec c, (TauCeti.Place.orderSystem hC).divisorClass_eq_iff, Divisor.linearlyEquivalent_iff hC]
        exact ⟨Units.mk0 f.1 hf0, by dsimp [R]; abel⟩
    have hfib_V : ∀ E ∈ S_d.filter (fun D ↦ (TauCeti.Place.orderSystem hC).divisorClass D = c),
        (S_V.filter fun f ↦ toDiv f = E).card = Nat.card Fq - 1 := by
      intro E hE
      obtain ⟨u, hu⟩ := (Divisor.linearlyEquivalent_iff hC).mp ((TauCeti.Place.orderSystem hC).divisorClass_eq_iff.mp
        ((Finset.mem_filter.mp hE).2.trans (hrep_spec c).symm))
      have hER : E = Divisor.principal hC u + R := by rw [hu]; dsimp only [R]; abel_nf
      have hu_mem : (u : C) ∈ riemannRochSpace (k := Fq) R := by
        rw [mem_riemannRochSpace_units_iff hC, ← hER]; exact ((mem_artinAllEffSet hC).mp (Finset.mem_filter.mp hE).1).1
      let u_V : ↥(riemannRochSpace (k := Fq) R) := ⟨u, hu_mem⟩
      have heqv_fib : Fqˣ ≃ ↥(S_V.filter fun f ↦ toDiv f = E) :=
        Equiv.ofBijective
          (fun a ↦ ⟨a • u_V, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨fun h0 ↦ Units.ne_zero u (by
            have hv := congrArg Subtype.val h0
            change ((a : Fqˣ) • (u : C)) = 0 at hv
            rw [Units.smul_def, Algebra.smul_def] at hv
            exact (mul_eq_zero.mp hv).resolve_left (by simp)), Finset.mem_univ _⟩, by
            have hau0 : ((a • u_V : ↥(riemannRochSpace (k := Fq) R)) : C) ≠ 0 := by
              change ((a : Fqˣ) • (u : C)) ≠ 0; rw [Units.smul_def, Algebra.smul_def]
              exact mul_ne_zero (by simp) (Units.ne_zero u)
            dsimp only [toDiv]; rw [dite_eq_right hau0]
            have hua : Units.mk0 ((a • u_V : ↥(riemannRochSpace (k := Fq) R)) : C) hau0 =
                Units.map (algebraMap Fq C).toMonoidHom a * u := by
              ext1; change ((a : Fqˣ) • (u : C)) = algebraMap Fq C a * u; rw [Units.smul_def, Algebra.smul_def]
            rw [hua, Divisor.principal_mul, (Divisor.principal_eq_zero_iff hC hexC _).mpr ⟨a, rfl⟩, zero_add, ← hER]⟩⟩)
          ⟨fun a₁ a₂ h ↦ by
            have hv := congrArg (fun x : ↥(S_V.filter _) ↦ (x.1 : C)) h
            change ((a₁ : Fqˣ) • (u : C)) = ((a₂ : Fqˣ) • (u : C)) at hv
            rw [Units.smul_def, Algebra.smul_def, Units.smul_def, Algebra.smul_def] at hv
            exact Units.ext ((algebraMap Fq C).injective (mul_right_cancel₀ (Units.ne_zero u) hv)),
          fun ⟨f, hf⟩ ↦ by
            rw [Finset.mem_filter] at hf
            have hf0 : (f : C) ≠ 0 := fun h0 ↦ (Finset.mem_erase.mp hf.1).1 (Subtype.ext h0)
            have hto := hf.2; dsimp only [toDiv] at hto; rw [dite_eq_right hf0, hER] at hto
            have hpr : Divisor.principal hC (Units.mk0 f.1 hf0 * u⁻¹) = 0 := by
              rw [Divisor.principal_mul, Divisor.principal_inv, add_right_cancel hto, add_neg_cancel]
            obtain ⟨c₀, hc₀⟩ := (Divisor.principal_eq_zero_iff hC hexC _).mp hpr
            have hc₀_ne : c₀ ≠ 0 := fun h0 ↦ Units.ne_zero _ (by rw [h0, map_zero] at hc₀; exact hc₀.symm)
            refine ⟨Units.mk0 c₀ hc₀_ne, Subtype.ext (Subtype.ext ?_)⟩
            change ((Units.mk0 c₀ hc₀_ne : Fqˣ) • (u : C)) = (f : C)
            rw [Units.smul_def, Algebra.smul_def]
            change algebraMap Fq C c₀ * (u : C) = (f : C)
            rw [hc₀, ← Units.val_mul, inv_mul_cancel_right]; rfl⟩
      rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card, ← Nat.card_congr heqv_fib,
        Nat.card_eq_fintype_card, Fintype.card_units, ← Nat.card_eq_fintype_card]
    have hcard_eq := Finset.card_eq_sum_card_fiberwise hmaps_V
    rw [hcard_SV, Finset.sum_congr rfl hfib_V, Finset.sum_const, smul_eq_mul] at hcard_eq
    exact hcard_eq.symm
  obtain ⟨D₁, hD₁⟩ := exists_divisor_degree_eq_one Fq C hC hexC
  set c_d : (TauCeti.Place.orderSystem hC).ClassGroup := (TauCeti.Place.orderSystem hC).divisorClass ((d : ℤ) • D₁)
  have hc_d : c_d ∈ C_d := by rw [hmem_Cd, Divisor.degreeClass_divisorClass, map_zsmul, smul_eq_mul, hD₁, mul_one]
  set K_d : ℕ := (S_d.filter fun D ↦ (TauCeti.Place.orderSystem hC).divisorClass D = c_d).card
  rw [hsum_part, Finset.sum_congr rfl (fun c hc ↦ by
    rw [Nat.mul_right_cancel hq1_pos ((hfib_card c hc).trans (hfib_card c_d hc_d).symm)]), ← Finset.mul_sum]
  obtain ⟨D₀, hD₀_deg, hD₀_ne1⟩ := artinChar_nontrivial_on_degree_zero hC hY hab hunram hexC hexY χ hχ
  set c₀ := (TauCeti.Place.orderSystem hC).divisorClass D₀
  have hχ_c₀ : χ_class c₀ ≠ 1 := by rwa [hχ_eq]
  have hc₀_deg : Divisor.degreeClass hC c₀ = 0 := by rw [Divisor.degreeClass_divisorClass, hD₀_deg]
  set T_d := ∑ c ∈ C_d, χ_class c
  have hshift : χ_class c₀ * T_d = T_d := by
    dsimp only [T_d]; rw [Finset.mul_sum]
    calc ∑ c ∈ C_d, χ_class c₀ * χ_class c
        = ∑ c ∈ C_d, χ_class (c₀ + c) := Finset.sum_congr rfl fun c _ ↦ (hχ_add c₀ c).symm
      _ = T_d := Finset.sum_bij (fun c _ ↦ c₀ + c)
          (fun c hc ↦ by rw [hmem_Cd, map_add, hc₀_deg, zero_add, hmem_Cd.mp hc])
          (fun _ _ _ _ h ↦ add_left_cancel h)
          (fun c hc ↦ ⟨c - c₀, by rw [hmem_Cd, map_sub, hmem_Cd.mp hc, hc₀_deg, sub_zero], add_sub_cancel c₀ c⟩)
          (fun _ _ ↦ rfl)
  rw [(mul_eq_zero.mp (by linear_combination hshift : (χ_class c₀ - 1) * T_d = 0)).resolve_left (sub_ne_zero.mpr hχ_c₀),
    mul_zero]

end ArtinSeries

/-- **Artin L-function difference trace formula** for an unramified abelian Galois extension `Y / C`
of algebraic function fields over a finite exact constant field `Fq`: there exist `M ≤ 2(g_Y - g_C)`
complex numbers `β : Fin M → ℂ` such that `N_Y(n) - N_C(n) = - ∑ j, β j ^ n` for all `n ≥ 1`. -/
theorem relative_zeta_place_sum_diff
    {Fq C Y : Type*} [Field Fq] [Finite Fq] [Field C] [Field Y]
    [Algebra Fq C] [Algebra Fq Y] [Algebra C Y] [IsScalarTower Fq C Y]
    (hC_ff : TauCeti.IsFunctionField Fq C) (hY_ff : TauCeti.IsFunctionField Fq Y)
    (hexC : IsIntegrallyClosedIn Fq C) (hexY : IsIntegrallyClosedIn Fq Y)
    [FiniteDimensional C Y] [IsGalois C Y]
    (hab : ∀ σ τ : Y ≃ₐ[C] Y, σ * τ = τ * σ)
    (hunram : TauCeti.Divisor.different Fq Y hC_ff = 0) :
    ∃ (M : ℕ) (β : Fin M → ℂ),
      M ≤ 2 * (TauCeti.genus Fq Y - TauCeti.genus Fq C) ∧
      ∀ n : ℕ, 1 ≤ n →
        (zetaPlaceSum Fq Y n : ℂ) - (zetaPlaceSum Fq C n : ℂ) = - ∑ j : Fin M, β j ^ n := by
  classical
  have hhur := hurwitz_unramified_abelian hC_ff hY_ff hexC hexY hunram
  have hcardG : Nat.card (Y ≃ₐ[C] Y) = Module.finrank C Y := IsGalois.card_aut_eq_finrank C Y
  by_cases hg0 : TauCeti.genus Fq C = 0
  · have hfin1 : Module.finrank C Y = 1 := by
      have hpos : 0 < Module.finrank C Y := Module.finrank_pos
      rw [hg0, hcardG] at hhur; omega
    let e : C ≃ₐ[Fq] Y :=
      AlgEquiv.ofBijective (IsScalarTower.toAlgHom Fq C Y) (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp hfin1)
    refine ⟨0, Fin.elim0, Nat.zero_le _, fun n _ ↦ ?_⟩
    rw [zetaPlaceSum_congr e n]; simp
  · have hg1 : 1 ≤ TauCeti.genus Fq C := Nat.pos_of_ne_zero hg0
    let : CommGroup (Y ≃ₐ[C] Y) := ⟨hab⟩
    have : Finite ((Y ≃ₐ[C] Y) →* ℂˣ) :=
      Finite.of_equiv (Y ≃ₐ[C] Y)
        (CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity (Y ≃ₐ[C] Y) ℂ).some.symm.toEquiv
    let : Fintype ((Y ≃ₐ[C] Y) →* ℂˣ) := Fintype.ofFinite _
    set N_C : ℕ := 2 * TauCeti.genus Fq C - 2
    let LPoly : ((Y ≃ₐ[C] Y) →* ℂˣ) → Polynomial ℂ := fun χ ↦
      ∑ d ∈ Finset.range (N_C + 1), Polynomial.monomial d (artinCoeff hC_ff hY_ff hab hunram χ d)
    have hL_coe : ∀ χ ∈ (Finset.univ : Finset ((Y ≃ₐ[C] Y) →* ℂˣ)).erase 1,
        ((LPoly χ : Polynomial ℂ) : PowerSeries ℂ) = artinLSeries hC_ff hY_ff hab hunram χ := by
      intro χ hχ
      ext d
      dsimp only [LPoly]
      rw [Polynomial.coeff_coe, artin_poly_coeff_sum, artinLSeries, PowerSeries.coeff_mk]
      by_cases hd : d ≤ N_C
      · rw [Finset.sum_eq_single d]
        · simp
        · intro b _ hbd; simp [Polynomial.coeff_monomial, Ne.symm hbd]
        · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem
      · rw [Finset.sum_eq_zero]
        · exact (artinCoeff_eq_zero_of_high_degree hC_ff hY_ff hab hunram hexC hexY χ
            (Finset.mem_erase.mp hχ).1 (by omega)).symm
        · intro b hb; rw [Finset.mem_range] at hb; simp [Polynomial.coeff_monomial, show b ≠ d by omega]
    have hL_deg : ∀ χ, (LPoly χ).natDegree ≤ N_C := fun χ ↦
      Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun d hd ↦ by
        dsimp only [LPoly]; rw [artin_poly_coeff_sum]
        exact Finset.sum_eq_zero fun b hb ↦ by
          rw [Finset.mem_range] at hb; simp [Polynomial.coeff_monomial, show b ≠ d by omega]
    have hL_coeff0 : ∀ χ, (LPoly χ).coeff 0 = 1 := fun χ ↦ by
      dsimp only [LPoly]; rw [artin_poly_coeff_sum, Finset.sum_eq_single 0]
      · simp [artinCoeff_zero]
      · intro b _ hb0; simp [Polynomial.coeff_monomial, Ne.symm hb0]
      · intro hmem; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ _)) hmem
    set Q_poly : Polynomial ℂ := ∏ χ ∈ (Finset.univ : Finset ((Y ≃ₐ[C] Y) →* ℂˣ)).erase 1, LPoly χ
    have hQ0 : Q_poly.coeff 0 = 1 := by
      simp_rw [Q_poly, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]
      exact Finset.prod_eq_one fun χ _ ↦ by rw [← Polynomial.coeff_zero_eq_eval_zero]; exact hL_coeff0 χ
    have hQ_deg : Q_poly.natDegree ≤ 2 * (TauCeti.genus Fq Y - TauCeti.genus Fq C) := by
      have hcard_hom : Fintype.card ((Y ≃ₐ[C] Y) →* ℂˣ) = Nat.card (Y ≃ₐ[C] Y) := by
        rw [← Nat.card_eq_fintype_card]; exact CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity (Y ≃ₐ[C] Y) ℂ
      have hhur_nat : (Nat.card (Y ≃ₐ[C] Y) - 1) * N_C = 2 * (TauCeti.genus Fq Y - TauCeti.genus Fq C) := by
        have hle := TauCeti.genus_le_genus hC_ff hY_ff hexC hexY
        have hposG : 1 ≤ Nat.card (Y ≃ₐ[C] Y) := Nat.card_pos
        dsimp only [N_C]; zify [hle, hposG, show 2 ≤ 2 * TauCeti.genus Fq C by omega]; linarith [hhur]
      calc Q_poly.natDegree
          ≤ ∑ χ ∈ (Finset.univ : Finset ((Y ≃ₐ[C] Y) →* ℂˣ)).erase 1, (LPoly χ).natDegree :=
            Polynomial.natDegree_prod_le _ _
        _ ≤ ∑ _χ ∈ (Finset.univ : Finset ((Y ≃ₐ[C] Y) →* ℂˣ)).erase 1, N_C := Finset.sum_le_sum fun χ _ ↦ hL_deg χ
        _ = (Nat.card (Y ≃ₐ[C] Y) - 1) * N_C := by
            rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ _),
              Finset.card_univ, hcard_hom]
        _ = 2 * (TauCeti.genus Fq Y - TauCeti.genus Fq C) := hhur_nat
    obtain ⟨β, hQ_prod⟩ := artin_reverse_prod_factor Q_poly hQ0
    refine ⟨Q_poly.natDegree, β, hQ_deg, fun n hn ↦ ?_⟩
    have hmul_ps : ((zetaSeries Fq C).map (algebraMap ℚ ℂ)) * (Q_poly : PowerSeries ℂ) =
        (zetaSeries Fq Y).map (algebraMap ℚ ℂ) := by
      rw [show (Q_poly : PowerSeries ℂ) = ∏ χ ∈ (Finset.univ : Finset ((Y ≃ₐ[C] Y) →* ℂˣ)).erase 1,
          artinLSeries hC_ff hY_ff hab hunram χ from
        (artin_poly_coe_prod _ _).trans (Finset.prod_congr rfl fun χ hχ ↦ hL_coe χ hχ)]
      exact prod_artinLSeries_eq_zetaSeries hC_ff hY_ff hab hunram
    have hQ_ps_prod : (Q_poly : PowerSeries ℂ) =
        ∏ i : Fin Q_poly.natDegree, (1 - PowerSeries.C (β i) * PowerSeries.X) := by
      conv_lhs => rw [hQ_prod, artin_poly_coe_prod]
      exact Finset.prod_congr rfl fun _ _ ↦ by simp
    have hZC_c : PowerSeries.constantCoeff ((zetaSeries Fq C).map (algebraMap ℚ ℂ)) = 1 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map,
        PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_zetaSeries hC_ff, map_one]
    have hQ_c : PowerSeries.constantCoeff (Q_poly : PowerSeries ℂ) = 1 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff, Polynomial.coeff_coe, hQ0]
    have hlog_eq := congrArg PowerSeries.logOf hmul_ps
    rw [PowerSeries.logOf_mul hZC_c hQ_c, artin_logOf_zetaSeries_complex hC_ff,
      artin_logOf_zetaSeries_complex hY_ff, hQ_ps_prod, PowerSeries.logOf_prod (fun _ _ ↦ by simp)] at hlog_eq
    simp_rw [PowerSeries.logOf_one_sub_C_mul_X] at hlog_eq
    have hcoeff := congrArg (PowerSeries.coeff n) hlog_eq
    simp only [map_add, map_sum, PowerSeries.coeff_mk, Rat.smul_def, mul_neg, Finset.sum_neg_distrib,
      ← Finset.mul_sum] at hcoeff
    push_cast at hcoeff
    exact mul_left_cancel₀ (inv_ne_zero (Nat.cast_ne_zero.mpr (by omega : n ≠ 0))) (by linear_combination -hcoeff)

end ArtinLFunction

section RelativeBound

private theorem eq_zero_of_sum_mul_pow_eq_zero {S : Finset ℂ} (hS0 : ∀ z ∈ S, z ≠ 0)
    {c : ℂ → ℂ} (hsum : ∀ n ∈ Finset.Icc 1 S.card, ∑ z ∈ S, c z * z ^ n = 0) :
    ∀ z ∈ S, c z = 0 := by
  classical
  let e : Fin S.card ≃ S := (Finset.equivFin S).symm
  let v : Fin S.card → ℂ := fun i ↦ (e i : ℂ)
  let VT : Matrix (Fin S.card) (Fin S.card) ℂ := Matrix.transpose (Matrix.vandermonde v)
  have hdetT : IsUnit VT.det := by
    rw [isUnit_iff_ne_zero, Matrix.det_transpose]
    exact Matrix.det_vandermonde_ne_zero_iff.mpr fun _ _ h ↦ e.injective (Subtype.ext h)
  let w : Fin S.card → ℂ := fun i ↦ c (v i) * v i
  have hmul : Matrix.mulVec VT w = 0 := by
    ext k
    simp only [VT, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.vandermonde_apply, Pi.zero_apply, w]
    have hk := hsum ((k : ℕ) + 1) (Finset.mem_Icc.mpr ⟨by omega, k.is_lt⟩)
    rw [← Finset.sum_coe_sort S, ← e.sum_comp] at hk
    rw [← hk]
    exact Finset.sum_congr rfl fun i _ ↦ by
      change v i ^ (k : ℕ) * (c (v i) * v i) = c (v i) * v i ^ ((k : ℕ) + 1); rw [pow_succ']; ring
  have hw0 : w = 0 := by
    have hinv := congrArg (Matrix.mulVec VT⁻¹) hmul
    rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdetT, Matrix.one_mulVec, Matrix.mulVec_zero] at hinv
  intro z hz
  obtain ⟨i, hi⟩ := e.surjective ⟨z, hz⟩
  have hwi : c z * z = 0 := by
    have hvi : v i = z := congrArg Subtype.val hi
    rw [← hvi]; exact congrFun hw0 i
  exact (mul_eq_zero.mp hwi).resolve_right (hS0 z hz)

private theorem sum_pow_eq_sum_filter_card {S : Finset ℂ} {ι : Type*} [Fintype ι]
    (f : ι → ℂ) (hf : ∀ i, f i ≠ 0 → f i ∈ S) {n : ℕ} (hn : 1 ≤ n) :
    ∑ i : ι, f i ^ n = ∑ z ∈ S, ((Finset.univ.filter fun i ↦ f i = z).card : ℂ) * z ^ n := by
  classical
  have h2 : ∑ z ∈ S, ((Finset.univ.filter fun i ↦ f i = z).card : ℂ) * z ^ n =
      ∑ z ∈ S, ∑ i : ι, (if f i = z then f i ^ n else 0) := Finset.sum_congr rfl fun z _ ↦ by
    rw [← Finset.sum_filter, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun i hi ↦ (Finset.mem_filter.mp hi).2.symm ▸ rfl
  rw [h2, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_ite_eq]
  split_ifs with hi
  · rfl
  · have hfi0 : f i = 0 := by_contra fun hne ↦ hi (hf i hne)
    rw [hfi0, zero_pow (by omega : n ≠ 0)]

private theorem relative_bound_of_zeta_roots_of_le
    {Fq C Y : Type*} [Field Fq] [Field C] [Field Y] [Algebra Fq C] [Algebra Fq Y]
    {g_Y g_C M : ℕ} (hgg : g_C ≤ g_Y) (hM : M ≤ 2 * (g_Y - g_C))
    {β : Fin M → ℂ}
    (hdiff : ∀ n : ℕ, 1 ≤ n →
      (zetaPlaceSum Fq Y n : ℂ) - (zetaPlaceSum Fq C n : ℂ) = - ∑ j : Fin M, β j ^ n)
    {α_Y : Fin (2 * g_Y) → ℂ} {α_C : Fin (2 * g_C) → ℂ}
    (hnormY : ∀ k, ‖α_Y k‖ = Real.sqrt (Nat.card Fq))
    (hY : ∀ n : ℕ, 1 ≤ n →
      (zetaPlaceSum Fq Y n : ℂ) = (Nat.card Fq : ℂ) ^ n + 1 - ∑ k : Fin (2 * g_Y), α_Y k ^ n)
    (hC : ∀ n : ℕ, 1 ≤ n →
      (zetaPlaceSum Fq C n : ℂ) = (Nat.card Fq : ℂ) ^ n + 1 - ∑ l : Fin (2 * g_C), α_C l ^ n) :
    |(cardDegOnePlaces Fq Y : ℝ) - (cardDegOnePlaces Fq C : ℝ)| ≤
      2 * ((g_Y : ℝ) - (g_C : ℝ)) * Real.sqrt (Nat.card Fq) := by
  classical
  have hexp : ∀ n : ℕ, 1 ≤ n →
      ∑ j : Fin M, β j ^ n + ∑ l : Fin (2 * g_C), α_C l ^ n = ∑ k : Fin (2 * g_Y), α_Y k ^ n := fun n hn ↦ by
    have h1 := hdiff n hn; rw [hY n hn, hC n hn] at h1; linear_combination h1
  let S : Finset ℂ := ((Finset.univ.image β) ∪ (Finset.univ.image α_C) ∪ (Finset.univ.image α_Y)).erase 0
  let mβ (z : ℂ) : ℕ := (Finset.univ.filter fun j ↦ β j = z).card
  let mC (z : ℂ) : ℕ := (Finset.univ.filter fun l ↦ α_C l = z).card
  let mY (z : ℂ) : ℕ := (Finset.univ.filter fun k ↦ α_Y k = z).card
  have hSβ : ∀ j, β j ≠ 0 → β j ∈ S := fun j hj ↦ Finset.mem_erase.mpr ⟨hj, Finset.mem_union_left _
    (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))⟩
  have hSC : ∀ l, α_C l ≠ 0 → α_C l ∈ S := fun l hl ↦ Finset.mem_erase.mpr ⟨hl, Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))⟩
  have hSY : ∀ k, α_Y k ≠ 0 → α_Y k ∈ S := fun k hk ↦ Finset.mem_erase.mpr ⟨hk, Finset.mem_union_right _
    (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩
  have hcoeff : ∀ z ∈ S, ((mβ z : ℂ) + (mC z : ℂ) - (mY z : ℂ)) = 0 :=
    eq_zero_of_sum_mul_pow_eq_zero (fun _ hz ↦ (Finset.mem_erase.mp hz).1) fun n hn ↦ by
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have he := hexp n hn1
      rw [sum_pow_eq_sum_filter_card β hSβ hn1, sum_pow_eq_sum_filter_card α_C hSC hn1,
        sum_pow_eq_sum_filter_card α_Y hSY hn1] at he
      simp only [add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]; exact sub_eq_zero.mpr he
  have hnormβ : ∀ j : Fin M, ‖β j‖ ≤ Real.sqrt (Nat.card Fq) := fun j ↦ by
    by_cases hj0 : β j = 0
    · rw [hj0, norm_zero]; exact Real.sqrt_nonneg _
    · have hmβ_pos : 0 < mβ (β j) := Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
      have heq : mβ (β j) + mC (β j) = mY (β j) := Nat.cast_injective
        (by push_cast; exact sub_eq_zero.mp (hcoeff (β j) (hSβ j hj0)))
      obtain ⟨k, hk⟩ := Finset.card_pos.mp (by omega : 0 < mY (β j))
      rw [← (Finset.mem_filter.mp hk).2, hnormY k]
  have h1 := hdiff 1 le_rfl; rw [zetaPlaceSum_one, zetaPlaceSum_one] at h1
  have hcast : ((cardDegOnePlaces Fq Y : ℝ) - (cardDegOnePlaces Fq C : ℝ) : ℂ) = - ∑ j : Fin M, β j := by
    simpa [pow_one] using h1
  calc |(cardDegOnePlaces Fq Y : ℝ) - (cardDegOnePlaces Fq C : ℝ)|
      = ‖((cardDegOnePlaces Fq Y : ℝ) - (cardDegOnePlaces Fq C : ℝ) : ℂ)‖ := by
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    _ = ‖∑ j : Fin M, β j‖ := by rw [hcast, norm_neg]
    _ ≤ ∑ j : Fin M, ‖β j‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin M, Real.sqrt (Nat.card Fq) := Finset.sum_le_sum fun j _ ↦ hnormβ j
    _ = (M : ℝ) * Real.sqrt (Nat.card Fq) := by simp
    _ ≤ (2 * ((g_Y : ℝ) - (g_C : ℝ))) * Real.sqrt (Nat.card Fq) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
        have hMn : (M : ℝ) ≤ ((2 * (g_Y - g_C) : ℕ) : ℝ) := by exact_mod_cast hM
        rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hgg] at hMn; exact hMn

/-- **Relative Weil bound from Frobenius roots** for an extension `Y / C` of function fields. -/
theorem relative_bound_of_zeta_roots
    {Fq C Y : Type*} [Field Fq] [Finite Fq] [Field C] [Field Y]
    [Algebra Fq C] [Algebra Fq Y] [Algebra C Y] [IsScalarTower Fq C Y]
    (hC_ff : TauCeti.IsFunctionField Fq C) (hY_ff : TauCeti.IsFunctionField Fq Y)
    (hexC : IsIntegrallyClosedIn Fq C) (hexY : IsIntegrallyClosedIn Fq Y)
    [FiniteDimensional C Y] [Algebra.IsSeparable C Y]
    {M : ℕ} (hM : M ≤ 2 * (TauCeti.genus Fq Y - TauCeti.genus Fq C))
    {β : Fin M → ℂ}
    (hdiff : ∀ n : ℕ, 1 ≤ n →
      (zetaPlaceSum Fq Y n : ℂ) - (zetaPlaceSum Fq C n : ℂ) = - ∑ j : Fin M, β j ^ n)
    {α_Y : Fin (2 * TauCeti.genus Fq Y) → ℂ} {α_C : Fin (2 * TauCeti.genus Fq C) → ℂ}
    (hnormY : ∀ k, ‖α_Y k‖ = Real.sqrt (Nat.card Fq))
    (hY : ∀ n : ℕ, 1 ≤ n →
      (zetaPlaceSum Fq Y n : ℂ) =
        (Nat.card Fq : ℂ) ^ n + 1 - ∑ k : Fin (2 * TauCeti.genus Fq Y), α_Y k ^ n)
    (hC : ∀ n : ℕ, 1 ≤ n →
      (zetaPlaceSum Fq C n : ℂ) =
        (Nat.card Fq : ℂ) ^ n + 1 - ∑ l : Fin (2 * TauCeti.genus Fq C), α_C l ^ n) :
    |(cardDegOnePlaces Fq Y : ℝ) - (cardDegOnePlaces Fq C : ℝ)| ≤
      2 * ((TauCeti.genus Fq Y : ℝ) - (TauCeti.genus Fq C : ℝ)) * Real.sqrt (Nat.card Fq) :=
  relative_bound_of_zeta_roots_of_le (TauCeti.genus_le_genus hC_ff hY_ff hexC hexY) hM
    hdiff hnormY hY hC

end RelativeBound

end Kummer
