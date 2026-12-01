/-
Copyright (c) 2026 Kummer Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Kummer.External
public import Mathlib.FieldTheory.Normal.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.Ideal.Defs
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Torsion.Structure
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.WeilPairing.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.WeilPairing.Bilinear
public import TauCeti.NumberTheory.NumberField.Frobenius
public import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat

import Mathlib.Data.ZMod.QuotientRing
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Frobenius.Reduction
import TauCeti.AlgebraicGeometry.EllipticCurve.IntegralModel
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.WeilPairing.BaseChange
import TauCeti.NumberTheory.NumberField.AutomorphismAction
import TauCeti.NumberTheory.NumberField.Cyclotomic.Frobenius
import TauCeti.RingTheory.DedekindDomain.SInteger.Quotient

/-!
# Division Fields, Galois Representations, and Frobenius Characteristic Polynomials

This module provides shared division-field, Weil-pairing determinant, and arithmetic-Frobenius
characteristic-polynomial lemmas used by `Kummer.Serre.LocalInertia.GalRep`,
`Kummer.Serre.IsogenyFiniteness`, `Kummer.Section7.SerreTraceDensity`, and
`Kummer.Section7.SimultaneousPrimes.ChebotarevPrimes`.
-/

public section

open IsDedekindDomain NumberField WeierstrassCurve
open scoped Classical IntermediateField NumberField Pointwise

namespace Kummer

noncomputable section DivisionField

section AlgClosedExtensions

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω]

/-- Any `K`-algebra endomorphism of an algebraic extension `Ω / K` is bijective. -/
lemma algHom_isAlgClosed_bijective (f : Ω →ₐ[K] Ω) :
    Function.Bijective f :=
  Algebra.IsAlgebraic.algHom_bijective f

/-- Promote a `K`-algebra endomorphism of an algebraic extension `Ω / K` to an `AlgEquiv`. -/
@[expose] def algEquivOfAlgHom (f : Ω →ₐ[K] Ω) : Ω ≃ₐ[K] Ω :=
  AlgEquiv.ofBijective f (algHom_isAlgClosed_bijective f)

end AlgClosedExtensions

/-- Extend an embedding mismatch `ι, ψ : K →ₐ[F] Ω` into an automorphism of the algebraically
closed algebraic extension `Ω / F`. -/
lemma exists_algHom_comp_eq_of_isAlgClosed
    {F K Ω : Type*} [Field F] [Field K] [Field Ω] [Algebra F K] [Algebra F Ω]
    [IsAlgClosed Ω] [Algebra.IsAlgebraic F Ω]
    (ι ψ : K →ₐ[F] Ω) :
    ∃ σ : Ω ≃ₐ[F] Ω, σ.toAlgHom.comp ι = ψ := by
  let alg_ι : Algebra K Ω := ι.toRingHom.toAlgebra
  let alg_ψ : Algebra K Ω := ψ.toRingHom.toAlgebra
  have hst_ι : @IsScalarTower F K Ω _ alg_ι.toSMul _ :=
    @IsScalarTower.of_algebraMap_eq F K Ω _ _ _ _ alg_ι _ fun c ↦ (ι.commutes c).symm
  have htors_ι : @Module.IsTorsionFree K Ω _ _ alg_ι.toModule := by
    let _ := alg_ι; infer_instance
  have htors_ψ : @Module.IsTorsionFree K Ω _ _ alg_ψ.toModule := by
    let _ := alg_ψ; infer_instance
  have halg_ι : @Algebra.IsAlgebraic K Ω _ _ alg_ι := by
    let _ := alg_ι; have := hst_ι; exact Algebra.IsAlgebraic.tower_top (K := F) K
  let φ := @IsAlgClosed.lift Ω _ _ K _ _ Ω _ _ alg_ι alg_ψ htors_ι htors_ψ halg_ι
  let σ₀ : Ω →ₐ[F] Ω :=
    { toFun := φ
      map_one' := φ.map_one
      map_mul' := φ.map_mul
      map_zero' := φ.map_zero
      map_add' := φ.map_add
      commutes' := fun c ↦ by
        have hc := @AlgHom.commutes K Ω Ω _ _ _ alg_ι alg_ψ φ (algebraMap F K c)
        change φ (ι (algebraMap F K c)) = ψ (algebraMap F K c) at hc
        rwa [ι.commutes, ψ.commutes] at hc }
  exact ⟨algEquivOfAlgHom σ₀, by ext x; exact @AlgHom.commutes K Ω Ω _ _ _ alg_ι alg_ψ φ x⟩

private lemma exists_algEquiv_apply_eq_of_aeval_minpoly_eq_zero
    {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω] [IsAlgClosed Ω]
    (x z : Ω) (hz : Polynomial.aeval z (minpoly K x) = 0) :
    ∃ σ : Ω ≃ₐ[K] Ω, σ x = z := by
  have hx_int : IsIntegral K x := (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  have hz' : Polynomial.eval₂ (algebraMap K Ω) z (minpoly K x) = 0 := by
    simpa [Polynomial.aeval_def] using hz
  let φ₁ : K⟮x⟯ ≃ₐ[K] AdjoinRoot (minpoly K x) :=
    (IntermediateField.adjoinRootEquivAdjoin K hx_int).symm
  let φ₂ : AdjoinRoot (minpoly K x) →ₐ[K] Ω :=
    { toRingHom := AdjoinRoot.lift (algebraMap K Ω) z hz'
      commutes' := fun _ ↦ AdjoinRoot.lift_of _ }
  let ψ : K⟮x⟯ →ₐ[K] Ω := φ₂.comp φ₁.toAlgHom
  have hψx : ψ ⟨x, IntermediateField.mem_adjoin_simple_self K x⟩ = z := by
    change φ₂ (φ₁ (IntermediateField.AdjoinSimple.gen K x)) = z
    rw [← IntermediateField.adjoinRootEquivAdjoin_apply_root K hx_int]
    simp only [φ₁, AlgEquiv.symm_apply_apply]
    exact AdjoinRoot.lift_root hz'
  obtain ⟨ext, hext_comp⟩ := exists_algHom_comp_eq_of_isAlgClosed K⟮x⟯.val ψ
  have hcomm := AlgHom.congr_fun hext_comp ⟨x, IntermediateField.mem_adjoin_simple_self K x⟩
  change ext x = ψ ⟨x, IntermediateField.mem_adjoin_simple_self K x⟩ at hcomm
  exact ⟨ext, hcomm.trans hψx⟩

/-- An element of an algebraically closed algebraic extension `Ω / K` in characteristic zero fixed
by all `K`-automorphisms lies in `K`. -/
lemma mem_range_algebraMap_of_forall_algEquiv {K Ω : Type*}
    [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω] [IsAlgClosed Ω]
    {x : Ω} (hfix : ∀ σ : Ω ≃ₐ[K] Ω, σ x = x) :
    x ∈ Set.range (algebraMap K Ω) := by
  set p := minpoly K x
  have hx_int : IsIntegral K x := (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  have hp_irr : Irreducible p := minpoly.irreducible hx_int
  have hsub : (p.map (algebraMap K Ω)).roots.toFinset ⊆ {x} := fun z hz ↦ by
    rw [Finset.mem_singleton]
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (Polynomial.map_ne_zero hp_irr.ne_zero),
      Polynomial.IsRoot.def, ← Polynomial.eval₂_eq_eval_map, ← Polynomial.aeval_def] at hz
    obtain ⟨ext, hext⟩ := exists_algEquiv_apply_eq_of_aeval_minpoly_eq_zero x z hz
    exact hext.symm.trans (hfix ext)
  have hdeg_le : p.natDegree ≤ 1 := by
    calc p.natDegree
        = (p.map (algebraMap K Ω)).natDegree := (Polynomial.natDegree_map (algebraMap K Ω)).symm
      _ = (p.map (algebraMap K Ω)).roots.card :=
        (Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits _)).symm
      _ = (p.map (algebraMap K Ω)).roots.toFinset.card :=
        (Multiset.toFinset_card_of_nodup
          (Polynomial.nodup_roots ((Polynomial.separable_map (algebraMap K Ω)).mpr hp_irr.separable))).symm
      _ ≤ ({x} : Finset Ω).card := Finset.card_le_card hsub
      _ = 1 := Finset.card_singleton x
  have hdeg1 : p.natDegree = 1 := le_antisymm hdeg_le (minpoly.natDegree_pos hx_int)
  have hp_eq : p = Polynomial.X + Polynomial.C (p.coeff 0) := by
    have hcoeff1 : p.coeff 1 = 1 := by
      have hmon : p.leadingCoeff = 1 := minpoly.monic hx_int
      rwa [← hdeg1]
    simpa [hcoeff1] using Polynomial.eq_X_add_C_of_natDegree_le_one hdeg_le
  refine ⟨-(p.coeff 0), ?_⟩
  have hev : Polynomial.aeval x p = 0 := minpoly.aeval K x
  rw [hp_eq, map_add, Polynomial.aeval_X, Polynomial.aeval_C] at hev
  rw [map_neg]
  exact (eq_neg_of_add_eq_zero_left (by simpa [add_comm] using hev)).symm

/-- Cayley–Hamilton identity for `2 × 2` matrices over any commutative ring. -/
lemma cayley_hamilton_twoByTwo {R : Type*} [CommRing R] (A : Matrix (Fin 2) (Fin 2) R) :
    A * A - A.trace • A + A.det • (1 : Matrix (Fin 2) (Fin 2) R) = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace, Matrix.det_fin_two] <;> ring

/-- The `M`-torsion division field `ℚ(W[M]) ⊆ AlgebraicClosure ℚ` generated by coordinates of
`M`-torsion points. -/
@[expose] def divisionFieldAlg (W : WeierstrassCurve ℚ) (M : ℕ) :
    IntermediateField ℚ (AlgebraicClosure ℚ) :=
  IntermediateField.adjoin ℚ
    (Affine.Point.xCoord ''
        (AddSubgroup.torsionBy (W ⁄ (AlgebraicClosure ℚ)).toAffine.Point (M : ℤ) :
          Set (W ⁄ (AlgebraicClosure ℚ)).toAffine.Point) ∪
      Affine.Point.yCoord ''
        (AddSubgroup.torsionBy (W ⁄ (AlgebraicClosure ℚ)).toAffine.Point (M : ℤ) :
          Set (W ⁄ (AlgebraicClosure ℚ)).toAffine.Point))

section DivisionFieldMem

variable {W : WeierstrassCurve ℚ} {M : ℕ}

lemma xCoord_mem_divisionFieldAlg {P : (W ⁄ (AlgebraicClosure ℚ)).toAffine.Point}
    (hP : P ∈ AddSubgroup.torsionBy (W ⁄ (AlgebraicClosure ℚ)).toAffine.Point (M : ℤ)) :
    Affine.Point.xCoord P ∈ divisionFieldAlg W M :=
  IntermediateField.subset_adjoin _ _ (Or.inl ⟨P, hP, rfl⟩)

lemma yCoord_mem_divisionFieldAlg {P : (W ⁄ (AlgebraicClosure ℚ)).toAffine.Point}
    (hP : P ∈ AddSubgroup.torsionBy (W ⁄ (AlgebraicClosure ℚ)).toAffine.Point (M : ℤ)) :
    Affine.Point.yCoord P ∈ divisionFieldAlg W M :=
  IntermediateField.subset_adjoin _ _ (Or.inr ⟨P, hP, rfl⟩)

lemma exists_map_divisionFieldAlg_eq {P : (W ⁄ (AlgebraicClosure ℚ)).toAffine.Point}
    (hP : P ∈ AddSubgroup.torsionBy (W ⁄ (AlgebraicClosure ℚ)).toAffine.Point (M : ℤ)) :
    ∃ Q : (W ⁄ (divisionFieldAlg W M)).toAffine.Point,
      Affine.Point.map (divisionFieldAlg W M).val Q = P := by
  cases P with
  | zero => exact ⟨0, Affine.Point.map_zero _⟩
  | some x y hns =>
    have hx : x ∈ divisionFieldAlg W M := by
      simpa [Affine.Point.xCoord_some] using xCoord_mem_divisionFieldAlg hP
    have hy : y ∈ divisionFieldAlg W M := by
      simpa [Affine.Point.yCoord_some] using yCoord_mem_divisionFieldAlg hP
    have hns' : (W ⁄ (divisionFieldAlg W M)).toAffine.Nonsingular ⟨x, hx⟩ ⟨y, hy⟩ :=
      (W.toAffine.baseChange_nonsingular (S := ℚ)
        (f := (divisionFieldAlg W M).val) Subtype.val_injective ⟨x, hx⟩ ⟨y, hy⟩).mp
        (by simpa [WeierstrassCurve.baseChange, WeierstrassCurve.map] using hns)
    exact ⟨.some ⟨x, hx⟩ ⟨y, hy⟩ hns', by simp [Affine.Point.map_some]⟩

end DivisionFieldMem

section DivisionFieldCore

variable (W : WeierstrassCurve ℚ) (M : ℕ)

lemma divisionFieldAlg_algHom_mem (f : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure ℚ)
    {x : AlgebraicClosure ℚ} (hx : x ∈ divisionFieldAlg W M) :
    f x ∈ divisionFieldAlg W M := by
  have hle : divisionFieldAlg W M ≤ (divisionFieldAlg W M).comap f := by
    rw [divisionFieldAlg, IntermediateField.adjoin_le_iff]
    have htor : ∀ {P : (W ⁄ (AlgebraicClosure ℚ)).toAffine.Point},
        P ∈ AddSubgroup.torsionBy (W ⁄ (AlgebraicClosure ℚ)).toAffine.Point (M : ℤ) →
        Affine.Point.map f P ∈
          AddSubgroup.torsionBy (W ⁄ (AlgebraicClosure ℚ)).toAffine.Point (M : ℤ) := by
      intro P hP
      change (M : ℤ) • Affine.Point.map f P = 0
      rw [← map_zsmul, show (M : ℤ) • P = 0 from hP, map_zero]
    rintro y (⟨P, hP, rfl⟩ | ⟨P, hP, rfl⟩)
    · cases P with
      | zero =>
        change f _ ∈ divisionFieldAlg W M
        rw [show Affine.Point.zero = (0 : (W ⁄ (AlgebraicClosure ℚ)).toAffine.Point) from rfl,
          Affine.Point.xCoord_zero, map_zero]
        exact zero_mem _
      | some a b hns =>
        change f _ ∈ divisionFieldAlg W M
        simpa [Affine.Point.xCoord_some, Affine.Point.map_some] using
          xCoord_mem_divisionFieldAlg (htor hP)
    · cases P with
      | zero =>
        change f _ ∈ divisionFieldAlg W M
        rw [show Affine.Point.zero = (0 : (W ⁄ (AlgebraicClosure ℚ)).toAffine.Point) from rfl,
          Affine.Point.yCoord_zero, map_zero]
        exact zero_mem _
      | some a b hns =>
        change f _ ∈ divisionFieldAlg W M
        simpa [Affine.Point.yCoord_some, Affine.Point.map_some] using
          yCoord_mem_divisionFieldAlg (htor hP)
  exact hle hx

lemma normal_divisionFieldAlg :
    Normal ℚ (divisionFieldAlg W M) := by
  let L := divisionFieldAlg W M
  rw [normal_iff]
  intro x
  have hx_int : IsIntegral ℚ x := Algebra.IsIntegral.isIntegral x
  refine ⟨hx_int, ?_⟩
  let p := minpoly ℚ x
  have hp_irr : Irreducible p := minpoly.irreducible hx_int
  have hp_sep : p.Separable := hp_irr.separable
  have hpmap_ne_alg : p.map (algebraMap ℚ (AlgebraicClosure ℚ)) ≠ 0 :=
    Polynomial.map_ne_zero hp_irr.ne_zero
  have hpmap_ne_L : p.map (algebraMap ℚ L) ≠ 0 := Polynomial.map_ne_zero hp_irr.ne_zero
  have hp_splits_alg : (p.map (algebraMap ℚ (AlgebraicClosure ℚ))).Splits := IsAlgClosed.splits _
  let R_alg : Finset (AlgebraicClosure ℚ) :=
    (p.map (algebraMap ℚ (AlgebraicClosure ℚ))).roots.toFinset
  have hR_alg_card : R_alg.card = p.natDegree := by
    rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots
        ((Polynomial.separable_map (algebraMap ℚ (AlgebraicClosure ℚ))).mpr hp_sep)),
      ← hp_splits_alg.natDegree_eq_card_roots, Polynomial.natDegree_map]
  have hmem_L : ∀ z ∈ R_alg, z ∈ L := fun z hz ↦ by
    have hz_aeval : Polynomial.aeval z p = 0 := by
      have hz' := (Polynomial.mem_roots hpmap_ne_alg).mp (Multiset.mem_toFinset.mp hz)
      rwa [Polynomial.IsRoot.def, ← Polynomial.eval₂_eq_eval_map, ← Polynomial.aeval_def] at hz'
    have hz_alg : Polynomial.aeval z (minpoly ℚ (x : AlgebraicClosure ℚ)) = 0 := by
      rwa [show (x : AlgebraicClosure ℚ) = L.val x from rfl, minpoly.algHom_eq L.val L.val.injective x]
    obtain ⟨ext, hext⟩ := exists_algEquiv_apply_eq_of_aeval_minpoly_eq_zero
      (K := ℚ) (x : AlgebraicClosure ℚ) z hz_alg
    rw [← hext]
    exact divisionFieldAlg_algHom_mem W M ext.toAlgHom x.2
  let R_L : Finset L := (p.map (algebraMap ℚ L)).roots.toFinset
  have hcomp : L.val.toRingHom.comp (algebraMap ℚ L) = algebraMap ℚ (AlgebraicClosure ℚ) := by
    ext q; simp
  have heval_iff : ∀ w : L, Polynomial.eval w (p.map (algebraMap ℚ L)) = 0 ↔
      Polynomial.eval (L.val w) (p.map (algebraMap ℚ (AlgebraicClosure ℚ))) = 0 := fun w ↦ by
    rw [← L.val.injective.eq_iff, map_zero, Polynomial.eval_map, Polynomial.eval_map]
    change L.val.toRingHom (Polynomial.eval₂ (algebraMap ℚ L) w p) = 0 ↔ _
    rw [Polynomial.hom_eval₂, hcomp]
    rfl
  have himg_eq : R_L.image L.val = R_alg := by
    ext z
    simp only [Finset.mem_image, R_L, R_alg, Multiset.mem_toFinset, Polynomial.mem_roots hpmap_ne_L,
      Polynomial.mem_roots hpmap_ne_alg, Polynomial.IsRoot.def]
    exact ⟨fun ⟨w, hw, h⟩ ↦ h ▸ (heval_iff w).mp hw, fun hz ↦
      ⟨⟨z, hmem_L z (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hpmap_ne_alg).mpr hz))⟩,
        (heval_iff _).mpr hz, rfl⟩⟩
  have hcard_L : R_L.card = R_alg.card := by
    rw [← himg_eq]
    exact (Finset.card_image_of_injective (f := ⇑L.val) R_L L.val.injective).symm
  rw [Polynomial.splits_iff_card_roots, Polynomial.natDegree_map, ← hR_alg_card, ← hcard_L,
    Multiset.toFinset_card_of_nodup
      (Polynomial.nodup_roots ((Polynomial.separable_map (algebraMap ℚ L)).mpr hp_sep))]

lemma isGalois_divisionFieldAlg :
    IsGalois ℚ (divisionFieldAlg W M) :=
  { to_isSeparable := Algebra.IsAlgebraic.isSeparable_of_perfectField
    to_normal := normal_divisionFieldAlg W M }

/-- Restrict an automorphism in `Gal(ℚ̄/ℚ)` to the `M`-torsion division field `divisionFieldAlg W M`. -/
@[expose] def restrictToDivisionFieldAlg :
    (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →*
      (divisionFieldAlg W M ≃ₐ[ℚ] divisionFieldAlg W M) where
  toFun σ := AlgEquiv.ofBijective
    ((σ.toAlgHom.comp (divisionFieldAlg W M).val).codRestrict
      (divisionFieldAlg W M).toSubalgebra
      fun x ↦ divisionFieldAlg_algHom_mem W M σ.toAlgHom x.2)
    ⟨fun a b h ↦ Subtype.ext (σ.injective (congrArg Subtype.val h)),
     fun b ↦ ⟨⟨σ.symm b.1, divisionFieldAlg_algHom_mem W M σ.symm.toAlgHom b.2⟩,
       Subtype.ext (σ.apply_symm_apply b.1)⟩⟩
  map_one' := by ext x; rfl
  map_mul' _ _ := by ext x; rfl

lemma lift_algEquiv_of_divisionFieldAlg (τ : divisionFieldAlg W M ≃ₐ[ℚ] divisionFieldAlg W M) :
    ∃ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ,
      restrictToDivisionFieldAlg W M σ = τ := by
  let L := divisionFieldAlg W M
  obtain ⟨σ0, hσ0⟩ := exists_algHom_comp_eq_of_isAlgClosed L.val (L.val.comp τ.toAlgHom)
  exact ⟨σ0, by ext x; exact congrArg (fun f : L →ₐ[ℚ] AlgebraicClosure ℚ ↦ f x) hσ0⟩

end DivisionFieldCore

section FrobeniusCharpoly

lemma isArithFrobAt_valuation_sub_pow_lt_one
    {L : Type*} [Field L] [NumberField L]
    (v : HeightOneSpectrum (𝓞 ℚ)) (Q : HeightOneSpectrum (𝓞 L))
    [Q.asIdeal.LiesOver v.asIdeal] {σ : L ≃ₐ[ℚ] L}
    (hσ : _root_.IsArithFrobAt (𝓞 ℚ) σ Q.asIdeal) :
    ∀ x : L, Q.valuation L x ≤ 1 →
      Q.valuation L (σ x - x ^ Ideal.absNorm v.asIdeal) < 1 := by
  intro x hx
  have hx' : ∀ w : HeightOneSpectrum (𝓞 L), w.asIdeal ∣ Q.asIdeal → w.valuation L x ≤ 1 := by
    intro w hw
    have hwQ : w = Q := HeightOneSpectrum.ext
      ((Q.isMaximal.eq_of_le w.isPrime.ne_top (Ideal.le_of_dvd hw)).symm)
    subst hwQ
    exact hx
  obtain ⟨a, b, hb1, hab⟩ :=
    Ideal.exists_algebraMap_eq_mul_and_sub_one_mem_of_valuation_le_one Q.asIdeal hx'
  have hQ_sub : ∀ y : 𝓞 L, σ • y - y ^ Ideal.absNorm v.asIdeal ∈ Q.asIdeal := by
    have hZ : _root_.IsArithFrobAt ℤ σ Q.asIdeal :=
      (Ideal.isArithFrobAt_ringOfIntegers_rat_iff σ Q.asIdeal).mp hσ
    have hcard : Nat.card (ℤ ⧸ Q.asIdeal.under ℤ) = Ideal.absNorm v.asIdeal := by
      have := Rat.HeightOneSpectrum.liesOver_span_absNorm v Q.asIdeal
      rw [← Q.asIdeal.over_def (Ideal.span {((Ideal.absNorm v.asIdeal : ℕ) : ℤ)}),
        Nat.card_congr (Int.quotientSpanNatEquivZMod (Ideal.absNorm v.asIdeal)).toEquiv,
        Nat.card_zmod]
    intro y
    simpa [hcard] using hZ y
  have hstab : σ ∈ MulAction.stabilizer (L ≃ₐ[ℚ] L) Q.asIdeal := hσ.mem_stabilizer
  have hb_not : b ∉ Q.asIdeal := fun hmem ↦
    Q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem Q.asIdeal
      (by simpa using Q.asIdeal.sub_mem hmem hb1) isUnit_one)
  have hσb_not : σ • b ∉ Q.asIdeal := fun hmem ↦ hb_not <| by
    have heq : σ • Q.asIdeal = Q.asIdeal := MulAction.mem_stabilizer_iff.mp hstab
    have hsmul := Ideal.smul_mem_pointwise_smul σ⁻¹ (σ • b) Q.asIdeal hmem
    have hinv : σ⁻¹ • Q.asIdeal = Q.asIdeal := by conv_lhs => rw [← heq, inv_smul_smul]
    rwa [inv_smul_smul, hinv] at hsmul
  have hval_b : Q.valuation L (algebraMap (𝓞 L) L b) = 1 :=
    (Q.valuation_of_algebraMap b).trans (HeightOneSpectrum.intValuation_eq_one_iff.mpr hb_not)
  have hval_σb : Q.valuation L (algebraMap (𝓞 L) L (σ • b)) = 1 :=
    (Q.valuation_of_algebraMap (σ • b)).trans (HeightOneSpectrum.intValuation_eq_one_iff.mpr hσb_not)
  have hb0 : algebraMap (𝓞 L) L b ≠ 0 := fun h0 ↦ by
    rw [h0, map_zero] at hval_b; exact zero_ne_one hval_b
  have hσb0 : algebraMap (𝓞 L) L (σ • b) ≠ 0 := fun h0 ↦ by
    rw [h0, map_zero] at hval_σb; exact zero_ne_one hval_σb
  set p := Ideal.absNorm v.asIdeal
  have hnum_mem : σ • a * b ^ p - a ^ p * (σ • b) ∈ Q.asIdeal := by
    have hsub := Q.asIdeal.sub_mem (Q.asIdeal.mul_mem_right (b ^ p) (hQ_sub a))
      (Q.asIdeal.mul_mem_left (a ^ p) (hQ_sub b))
    rwa [show (σ • a - a ^ p) * b ^ p - a ^ p * (σ • b - b ^ p) =
      σ • a * b ^ p - a ^ p * (σ • b) by ring] at hsub
  have hval_num_lt : Q.valuation L (algebraMap (𝓞 L) L (σ • a * b ^ p - a ^ p * (σ • b))) < 1 := by
    rw [Q.valuation_of_algebraMap]
    exact (Q.intValuation_lt_one_iff_mem _).mpr hnum_mem
  have hx_eq : x = algebraMap (𝓞 L) L a / algebraMap (𝓞 L) L b :=
    (eq_div_iff hb0).mpr (by rw [mul_comm, ← hab])
  have hdiff_eq : σ x - x ^ p =
      algebraMap (𝓞 L) L (σ • a * b ^ p - a ^ p * (σ • b)) /
        (algebraMap (𝓞 L) L (σ • b) * (algebraMap (𝓞 L) L b) ^ p) := by
    have hσx : σ x = algebraMap (𝓞 L) L (σ • a) / algebraMap (𝓞 L) L (σ • b) := by
      rw [hx_eq, map_div₀, NumberField.algebraMap_smul_eq_apply,
        NumberField.algebraMap_smul_eq_apply]
    rw [hσx, hx_eq, div_pow, div_sub_div _ _ hσb0 (pow_ne_zero p hb0),
      map_sub, map_mul, map_mul, map_pow, map_pow]
    ring
  rw [hdiff_eq, map_div₀, map_mul, map_pow, hval_σb, hval_b, one_pow, mul_one, div_one]
  exact hval_num_lt

/-- On `M`-torsion points over a number field `L`, an arithmetic Frobenius `τ_L` satisfies
`τ_L^2(P) = a_p(E) τ_L(P) - p P`. -/
lemma charpoly_torsion_of_isArithFrobAt
    (E : EllipticModelℤ) {L : Type*} [Field L] [DecidableEq L] [NumberField L]
    (v : HeightOneSpectrum (𝓞 ℚ)) (Q : HeightOneSpectrum (𝓞 L))
    [Q.asIdeal.LiesOver v.asIdeal] {τ_L : L ≃ₐ[ℚ] L}
    (hτ : _root_.IsArithFrobAt (𝓞 ℚ) τ_L Q.asIdeal)
    (hgood : E.HasGoodReductionAt (Ideal.absNorm v.asIdeal))
    {M : ℕ} (hpM : ¬ Ideal.absNorm v.asIdeal ∣ M)
    (P : ((E.toWeierstrassCurve ℚ) ⁄ L).toAffine.Point) (hPM : M • P = 0) :
    Affine.Point.map τ_L.toAlgHom (Affine.Point.map τ_L.toAlgHom P) =
      E.frobeniusTrace (Ideal.absNorm v.asIdeal) • Affine.Point.map τ_L.toAlgHom P -
        Ideal.absNorm v.asIdeal • P := by
  set p := Ideal.absNorm v.asIdeal
  have : Fact p.Prime := ⟨hgood.1⟩
  let O := (Q.valuation L).valuationSubring
  let k_Q := IsLocalRing.ResidueField O
  have hO_int : ∀ x : L, Q.valuation L x ≤ 1 → x ∈ O := fun _ h ↦
    (Valuation.mem_valuationSubring_iff _ _).mpr h
  have hO_unit : ∀ {x : L} (hx : Q.valuation L x ≤ 1),
      Q.valuation L x = 1 ↔ IsUnit (⟨x, hO_int x hx⟩ : O) := fun hx ↦ by
    rw [(Valuation.valuationSubring.integers (Q.valuation L)).isUnit_iff_valuation_eq_one]; rfl
  have hO_res0 : ∀ {x : L} (hx : Q.valuation L x ≤ 1),
      IsLocalRing.residue O ⟨x, hO_int x hx⟩ = 0 ↔ Q.valuation L x < 1 := fun hx ↦ by
    rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, ← hO_unit hx]
    exact ⟨fun hne ↦ lt_of_le_of_ne hx hne, fun hlt ↦ ne_of_lt hlt⟩
  have hchar_p : (p : k_Q) = 0 := by
    have := Rat.HeightOneSpectrum.liesOver_span_absNorm v Q.asIdeal
    have hp_mem : ((p : ℤ) : 𝓞 L) ∈ Q.asIdeal :=
      (Ideal.mem_of_liesOver Q.asIdeal (Ideal.span {(p : ℤ)}) (p : ℤ)).mp (Ideal.subset_span rfl)
    have hval_lt : Q.valuation L (p : L) < 1 := by
      change Q.valuation L (algebraMap (𝓞 L) L (p : 𝓞 L)) < 1
      rw [Q.valuation_of_algebraMap, HeightOneSpectrum.intValuation_lt_one_iff_mem]
      simpa using hp_mem
    exact (hO_res0 hval_lt.le).mpr hval_lt
  have : CharP k_Q p := (charP_iff k_Q p).mpr fun x ↦
    ⟨fun hx ↦ by_contra fun hndvd ↦ by
      have hcop : Nat.Coprime p x := (Nat.Prime.coprime_iff_not_dvd ‹Fact p.Prime›.out).mpr hndvd
      have h1 : (1 : ℤ) = p * Nat.gcdA p x + x * Nat.gcdB p x := by
        simpa [hcop.gcd_eq_one] using Nat.gcd_eq_gcd_ab p x
      have h1k := congrArg (Int.cast (R := k_Q)) h1
      simp only [Int.cast_one, Int.cast_add, Int.cast_mul, Int.cast_natCast, hchar_p, hx,
        zero_mul, add_zero] at h1k
      exact one_ne_zero h1k,
     fun ⟨k, hk⟩ ↦ by rw [hk, Nat.cast_mul, hchar_p, zero_mul]⟩
  let _ : Algebra (ZMod p) k_Q := (ZMod.castHom (dvd_rfl : p ∣ p) k_Q).toAlgebra
  have hbc_eq : (E.toWeierstrassCurve O).baseChange L = (E.toWeierstrassCurve ℚ) ⁄ L := by
    ext <;> simp [EllipticModelℤ.toWeierstrassCurve, WeierstrassCurve.baseChange, WeierstrassCurve.map]
  have : WeierstrassCurve.IsIntegral O ((E.toWeierstrassCurve ℚ) ⁄ L) :=
    ⟨E.toWeierstrassCurve O, hbc_eq.symm⟩
  have hint_eq : WeierstrassCurve.integralModel O ((E.toWeierstrassCurve ℚ) ⁄ L) =
      E.toWeierstrassCurve O :=
    WeierstrassCurve.integralModel_eq_of_baseChange_eq hbc_eq
  have hdiscr_val : Q.valuation L (E.discr : L) = 1 := by
    have hdiscr_not : (E.discr : 𝓞 L) ∉ Q.asIdeal := fun hmem ↦ by
      have := Rat.HeightOneSpectrum.liesOver_span_absNorm v Q.asIdeal
      exact hgood.2 (Ideal.mem_span_singleton.mp
        ((Ideal.mem_of_liesOver Q.asIdeal (Ideal.span {(p : ℤ)}) E.discr).mpr (by simpa using hmem)))
    change Q.valuation L (algebraMap (𝓞 L) L (E.discr : 𝓞 L)) = 1
    rw [Q.valuation_of_algebraMap, HeightOneSpectrum.intValuation_eq_one_iff]
    exact hdiscr_not
  have : (WeierstrassCurve.integralModel O ((E.toWeierstrassCurve ℚ) ⁄ L)).IsElliptic := by
    rw [hint_eq, WeierstrassCurve.isElliptic_iff, E.toWeierstrassCurve_Δ]
    rwa [show (E.discr : O) = ⟨((E.discr : ℤ) : L), hO_int _ hdiscr_val.le⟩ from Subtype.ext (by simp),
      ← hO_unit hdiscr_val.le]
  have hC : (WeierstrassCurve.integralModel O ((E.toWeierstrassCurve ℚ) ⁄ L)).map
      (IsLocalRing.residue O) = (E.toWeierstrassCurve (ZMod p)).baseChange k_Q := by
    rw [hint_eq]
    ext <;> simp [EllipticModelℤ.toWeierstrassCurve, WeierstrassCurve.baseChange, WeierstrassCurve.map]
  have hM_not : (M : 𝓞 L) ∉ Q.asIdeal := fun hmem ↦ hpM <|
    (Rat.HeightOneSpectrum.natCast_mem_iff_absNorm_asIdeal_dvd v).mp
      ((Ideal.mem_of_liesOver Q.asIdeal v.asIdeal (M : 𝓞 ℚ)).mpr (by simpa using hmem))
  have hres := Affine.Point.map_map_eq_of_nsmul_eq_zero Q hC (τ := τ_L.toAlgHom)
    (fun x hx ↦ by rw [ZMod.card p]; simpa [p] using isArithFrobAt_valuation_sub_pow_lt_one v Q hτ x hx)
    hM_not hPM
  have htr_eq : (E.toWeierstrassCurve (ZMod p)).frobeniusTrace = E.frobeniusTrace p := by
    simp [EllipticModelℤ.frobeniusTrace, hgood.1, hgood]
  rw [htr_eq, Nat.card_zmod] at hres
  exact hres

end FrobeniusCharpoly

section WeilPairing

variable {F : Type*} [Field F] [DecidableEq F] [IsSepClosed F]
  (W : WeierstrassCurve F) [W.IsElliptic] (N : ℕ) [NeZero N] (hN : (N : F) ≠ 0)
  (b : Module.Basis (Fin 2) (ZMod N) (AddSubgroup.torsionBy W.toAffine.Point (N : ℤ)))

lemma weilPairing_on_basis_det
    (S T : AddSubgroup.torsionBy W.toAffine.Point (N : ℤ)) :
    let a0 := b.repr S 0; let a1 := b.repr S 1
    let c0 := b.repr T 0; let c1 := b.repr T 1
    TauCeti.Isogeny.weilPairing W N hN S T =
      (a0 * c1 - a1 * c0) • TauCeti.Isogeny.weilPairing W N hN (b 0) (b 1) := by
  intro a0 a1 c0 c1
  have hS : S = a0 • b 0 + a1 • b 1 := by
    rw [← Fin.sum_univ_two (fun i ↦ b.repr S i • b i), b.sum_repr]
  have hT : T = c0 • b 0 + c1 • b 1 := by
    rw [← Fin.sum_univ_two (fun i ↦ b.repr T i • b i), b.sum_repr]
  conv_lhs => rw [hS, hT]
  simp only [map_add, AddMonoidHom.add_apply,
    TauCeti.Isogeny.weilPairing_zmod_smul_left,
    TauCeti.Isogeny.weilPairing_zmod_smul_right,
    TauCeti.Isogeny.weilPairing_self, smul_zero, add_zero, zero_add,
    ← TauCeti.Isogeny.neg_weilPairing W N hN (b 0) (b 1),
    smul_neg, ← mul_smul, sub_smul, mul_comm c0 a1, mul_comm c1 a0]
  abel

lemma isPrimitiveRoot_weilPairing_basis :
    IsPrimitiveRoot ((((TauCeti.Isogeny.weilPairing W N hN (b 0) (b 1)).toMul :
      rootsOfUnity N F) : Fˣ) : F) N := by
  set ζ : F := ((((TauCeti.Isogeny.weilPairing W N hN (b 0) (b 1)).toMul :
    rootsOfUnity N F) : Fˣ) : F)
  have hζpow : ζ ^ N = 1 := by
    have hp := ((TauCeti.Isogeny.weilPairing W N hN (b 0) (b 1)).toMul).prop
    rw [mem_rootsOfUnity] at hp
    exact Units.ext_iff.mp (by simpa [ζ] using hp)
  refine ⟨hζpow, fun l hl ↦ ?_⟩
  have hzero_mul : (l : ZMod N) • TauCeti.Isogeny.weilPairing W N hN (b 0) (b 1) = 0 := by
    apply Additive.toMul.injective
    apply Subtype.ext
    apply Units.val_injective
    have h1' : (l : ZMod N) • TauCeti.Isogeny.weilPairing W N hN (b 0) (b 1) =
        (l : ZMod N).val • TauCeti.Isogeny.weilPairing W N hN (b 0) (b 1) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val (l : ZMod N)]
      exact Nat.cast_smul_eq_nsmul (ZMod N) (l : ZMod N).val _
    rw [congrArg Additive.toMul h1', toMul_nsmul, SubmonoidClass.coe_pow, Units.val_pow_eq_pow_val]
    change ζ ^ (l : ZMod N).val = 1
    rw [← Nat.mod_add_div l N, pow_add, pow_mul, hζpow, one_pow, mul_one] at hl
    simpa [ZMod.val_natCast] using hl
  have hleft : ∀ Q : AddSubgroup.torsionBy W.toAffine.Point (N : ℤ),
      TauCeti.Isogeny.weilPairingBilin W N hN ((l : ZMod N) • b 0) Q = 0 := fun Q ↦ by
    have hQ : Q = b.repr Q 0 • b 0 + b.repr Q 1 • b 1 := by
      rw [← Fin.sum_univ_two (fun i ↦ b.repr Q i • b i), b.sum_repr]
    rw [hQ, map_add, map_smul, map_smul, map_smul]
    simp [TauCeti.Isogeny.weilPairing_self, hzero_mul]
  have h0 := TauCeti.Isogeny.separatingLeft_weilPairingBilin W N hN ((l : ZMod N) • b 0) hleft
  have hlz : (l : ZMod N) = 0 := by simpa using congrArg (fun P ↦ b.repr P 0) h0
  exact (ZMod.natCast_eq_zero_iff l N).mp hlz

end WeilPairing

lemma addEquiv_cast_some_eq {R : Type*} [Field R] {W₁ W₂ : WeierstrassCurve R} (h : W₁ = W₂)
    (x y : R) (hns₁ : W₁.toAffine.Nonsingular x y) (hns₂ : W₂.toAffine.Nonsingular x y) :
    AddEquiv.cast (M := fun V : WeierstrassCurve R ↦ V.toAffine.Point) h (.some x y hns₁) =
      .some x y hns₂ := by
  subst h; rfl

section TorsionAlgEquiv

variable {F K : Type*} [Field F] [Field K] [Algebra F K] [DecidableEq K]
  (W : WeierstrassCurve F) (M : ℕ) (σ : K ≃ₐ[F] K)

/-- The `ZMod M`-linear automorphism of `W(K)[M]` induced by an `F`-algebra automorphism `σ : K ≃ₐ[F] K`. -/
@[expose] def torsionLinearEquivOfAlgEquiv :
    AddSubgroup.torsionBy (W ⁄ K).toAffine.Point (M : ℤ) ≃ₗ[ZMod M]
      AddSubgroup.torsionBy (W ⁄ K).toAffine.Point (M : ℤ) :=
  let mkAdd (τ : K ≃ₐ[F] K) :
      AddSubgroup.torsionBy (W ⁄ K).toAffine.Point (M : ℤ) →+
        AddSubgroup.torsionBy (W ⁄ K).toAffine.Point (M : ℤ) :=
    { toFun := fun P ↦ ⟨Affine.Point.map τ.toAlgHom P.1, by
        change (M : ℤ) • Affine.Point.map τ.toAlgHom P.1 = 0
        rw [← map_zsmul, show (M : ℤ) • P.1 = 0 from P.2, map_zero]⟩
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun P Q ↦ Subtype.ext (map_add _ P.1 Q.1) }
  let hlin : AddSubgroup.torsionBy (W ⁄ K).toAffine.Point (M : ℤ) ≃+
      AddSubgroup.torsionBy (W ⁄ K).toAffine.Point (M : ℤ) :=
    { toFun := mkAdd σ
      invFun := mkAdd σ.symm
      left_inv := fun P ↦ Subtype.ext <| by
        change Affine.Point.map σ.symm.toAlgHom (Affine.Point.map σ.toAlgHom P.1) = P.1
        cases P.1 with
        | zero =>
          rw [show (Affine.Point.zero : (W ⁄ K).toAffine.Point) = 0 from rfl,
            Affine.Point.map_zero, Affine.Point.map_zero]
        | some x y hns => simp [Affine.Point.map_some, AlgEquiv.symm_apply_apply]
      right_inv := fun P ↦ Subtype.ext <| by
        change Affine.Point.map σ.toAlgHom (Affine.Point.map σ.symm.toAlgHom P.1) = P.1
        cases P.1 with
        | zero =>
          rw [show (Affine.Point.zero : (W ⁄ K).toAffine.Point) = 0 from rfl,
            Affine.Point.map_zero, Affine.Point.map_zero]
        | some x y hns => simp [Affine.Point.map_some, AlgEquiv.apply_symm_apply]
      map_add' := (mkAdd σ).map_add' }
  { toFun := hlin
    map_add' := hlin.map_add'
    map_smul' := fun c P ↦ ZMod.map_smul hlin.toAddMonoidHom c P
    invFun := hlin.symm
    left_inv := hlin.left_inv
    right_inv := hlin.right_inv }

@[simp]
lemma coe_torsionLinearEquivOfAlgEquiv_apply
    (P : AddSubgroup.torsionBy (W ⁄ K).toAffine.Point (M : ℤ)) :
    (torsionLinearEquivOfAlgEquiv W M σ P : (W ⁄ K).toAffine.Point) =
      Affine.Point.map σ.toAlgHom P.1 := rfl

lemma torsionLinearEquivOfAlgEquiv_mul (τ : K ≃ₐ[F] K) :
    torsionLinearEquivOfAlgEquiv W M (σ * τ) =
      (torsionLinearEquivOfAlgEquiv W M τ).trans (torsionLinearEquivOfAlgEquiv W M σ) := by
  ext P
  cases hP : P.1 with
  | zero => rw [show P = 0 from Subtype.ext hP, map_zero, map_zero]
  | some x y hns => simp [torsionLinearEquivOfAlgEquiv, hP, Affine.Point.map_some]

lemma cast_mapAlong_eq_map_algEquiv
    {hW_map : (W ⁄ K).map σ.toRingHom = W ⁄ K}
    {hf : Function.Injective σ.toRingHom}
    (P : AddSubgroup.torsionBy (W ⁄ K).toAffine.Point (M : ℤ)) :
    (AddEquiv.cast (M := fun V : WeierstrassCurve K ↦ V.toAffine.Point) hW_map)
      (Affine.Point.mapAlong σ.toRingHom hf P.1) =
      Affine.Point.map σ.toAlgHom P.1 := by
  cases hP : P.1 with
  | zero =>
    rw [show (Affine.Point.zero : (W ⁄ K).toAffine.Point) = 0 from rfl,
      Affine.Point.mapAlong_zero, map_zero, Affine.Point.map_zero]
  | some x y hns =>
    rw [Affine.Point.mapAlong_some, Affine.Point.map_some]
    exact addEquiv_cast_some_eq hW_map _ _ _ _

end TorsionAlgEquiv

section DivisionFieldFinite

variable (W : WeierstrassCurve ℚ) [W.IsElliptic] (M : ℕ) [NeZero M]

lemma finite_torsionBy_algClosed :
    Finite (AddSubgroup.torsionBy (W ⁄ (AlgebraicClosure ℚ)).toAffine.Point (M : ℤ)) := by
  have hM : ((M : ℕ) : AlgebraicClosure ℚ) ≠ 0 := by simp [NeZero.ne M]
  obtain ⟨e⟩ := WeierstrassCurve.torsion_addEquiv_prod (W ⁄ (AlgebraicClosure ℚ)) M hM
  exact Finite.of_equiv _ e.symm.toEquiv

lemma finiteDimensional_divisionFieldAlg :
    FiniteDimensional ℚ (divisionFieldAlg W M) := by
  have hfin := Set.finite_coe_iff.mp (finite_torsionBy_algClosed W M)
  have : Finite
      ((Affine.Point.xCoord ''
          (AddSubgroup.torsionBy (W ⁄ (AlgebraicClosure ℚ)).toAffine.Point (M : ℤ) :
            Set (W ⁄ (AlgebraicClosure ℚ)).toAffine.Point) ∪
        Affine.Point.yCoord ''
          (AddSubgroup.torsionBy (W ⁄ (AlgebraicClosure ℚ)).toAffine.Point (M : ℤ) :
            Set (W ⁄ (AlgebraicClosure ℚ)).toAffine.Point)) :
        Set (AlgebraicClosure ℚ)) :=
    ((hfin.image Affine.Point.xCoord).union (hfin.image Affine.Point.yCoord)).to_subtype
  exact IntermediateField.finiteDimensional_adjoin fun x _ ↦ Algebra.IsIntegral.isIntegral x

lemma det_torsionMatrix_of_algEquiv_weilPairing
    (b : Module.Basis (Fin 2) (ZMod M)
      (AddSubgroup.torsionBy (W ⁄ (AlgebraicClosure ℚ)).toAffine.Point (M : ℤ)))
    (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) :
    let T := (torsionLinearEquivOfAlgEquiv W M σ).toLinearMap
    let A := LinearMap.toMatrix b b T
    let ζ : AlgebraicClosure ℚ :=
      ((((TauCeti.Isogeny.weilPairing (W ⁄ (AlgebraicClosure ℚ)) M (by simp [NeZero.ne M])
        (b 0) (b 1)).toMul : rootsOfUnity M (AlgebraicClosure ℚ)) :
          (AlgebraicClosure ℚ)ˣ) : AlgebraicClosure ℚ)
    σ ζ = ζ ^ A.det.val := by
  intro T A ζ
  have hM : ((M : ℕ) : AlgebraicClosure ℚ) ≠ 0 := by simp [NeZero.ne M]
  have hW_map : (W ⁄ (AlgebraicClosure ℚ)).map σ.toRingHom = W ⁄ (AlgebraicClosure ℚ) := by
    ext <;> simp [WeierstrassCurve.baseChange, WeierstrassCurve.map]
  have hweil := (W ⁄ (AlgebraicClosure ℚ)).weilPairing_torsionMapAlong σ.toRingHom M hM (b 0) (b 1)
  have hcast := WeierstrassCurve.weilPairing_torsionByCongr_cast hW_map M hM
    ((W ⁄ (AlgebraicClosure ℚ)).torsionMapAlong σ.toRingHom M (b 0))
    ((W ⁄ (AlgebraicClosure ℚ)).torsionMapAlong σ.toRingHom M (b 1))
  have hT (i : Fin 2) : AddEquiv.torsionByCongr
      (AddEquiv.cast (M := fun V : WeierstrassCurve (AlgebraicClosure ℚ) ↦ V.toAffine.Point) hW_map)
      M ((W ⁄ (AlgebraicClosure ℚ)).torsionMapAlong σ.toRingHom M (b i)) = T (b i) :=
    Subtype.ext <| by
      rw [AddEquiv.torsionByCongr_apply_coe, WeierstrassCurve.coe_torsionMapAlong_apply]
      exact cast_mapAlong_eq_map_algEquiv W M σ (b i)
  have hweil' : TauCeti.Isogeny.weilPairing (W ⁄ (AlgebraicClosure ℚ)) M hM (T (b 0)) (T (b 1)) =
      Additive.ofMul (restrictRootsOfUnity σ.toRingHom M
        (TauCeti.Isogeny.weilPairing (W ⁄ (AlgebraicClosure ℚ)) M hM (b 0) (b 1)).toMul) := by
    rw [← hT 0, ← hT 1, hcast]; exact hweil
  have hrel := weilPairing_on_basis_det (W ⁄ (AlgebraicClosure ℚ)) M hM b (T (b 0)) (T (b 1))
  have hdet_eq : b.repr (T (b 0)) 0 * b.repr (T (b 1)) 1 -
      b.repr (T (b 0)) 1 * b.repr (T (b 1)) 0 = A.det := by
    simp only [A, Matrix.det_fin_two, LinearMap.toMatrix_apply]; ring
  dsimp only at hrel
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
  simpa [ζ, toMul_nsmul, restrictRootsOfUnity_coe_apply] using hval.symm

end DivisionFieldFinite

end DivisionField

end Kummer
