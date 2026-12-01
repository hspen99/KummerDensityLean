/-
Copyright (c) 2026 Kummer Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Kummer.Serre.LocalInertia.GalRep
public import Kummer.Serre.SubspaceTwoVar
public import Mathlib.AlgebraicGeometry.EllipticCurve.IsomOfJ
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Dual.Degree
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.ComplexMultiplication
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Velu.Descent
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Velu.Isogeny
public import TauCeti.AlgebraicGeometry.EllipticCurve.Legendre
public import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.PotentialGoodReduction
public import TauCeti.AlgebraicGeometry.EllipticCurve.TateModule.Isogeny
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel

import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.BaseChange.Degree
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Descent
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Cokernel
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Hom
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.PointHom.Kernel
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.VariableChange

/-!
# Finiteness of Odd-Degree Galois-Stable Isogenies for Integral `j`-Invariant

This module proves the unified geometric finiteness theorem used to exclude both split and
non-split Cartan normalizer images when `j(E) ∈ ℤ`:

1. `Kummer.Serre.velu_descent_isogeny`: a `Gal(ℚ̄ / K)`-stable finite subgroup `Φ ≤ W(ℚ̄)` descends
   along Vélu's construction to a `K`-isogeny `ψ : W_K → V` over `K`.
2. `Kummer.Serre.j_isIntegral_of_isogeny`: if `j(W) ∈ ℤ`, then `j(V) ∈ 𝒪_K`.
3. `Kummer.Serre.j_legendre_over_twoTorsionField`: if moreover `deg ψ` is odd, then `j(V)` lies in
   the finite set `finite_legendre_jInvariant_of_isIntegral (K ⊔ divisionField W 2)`.
4. `Kummer.Serre.not_infinite_distinct_prime_isogenies_of_integral_j` and
   `Kummer.Serre.not_infinite_prime_power_chain_isogenies_of_integral_j`: no non-CM curve with
   `j(E) ∈ ℤ` admits infinitely many distinct-prime `K`-isogenies or an infinite chain of
   `q^n`-cyclic `K`-isogenies.
-/

public section

namespace Kummer.Serre

open WeierstrassCurve IsDedekindDomain ValuativeRel IsLocalRing TauCeti TauCeti.Isogeny
open scoped Classical NumberField IntermediateField Pointwise

/-! ### Galois closure and geometric CM transfer -/

private noncomputable def algClosedEquivSepClosure :
    AlgebraicClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ :=
  AlgEquiv.ofBijective
    { toFun := fun x ↦ ⟨x, Algebra.IsSeparable.isSeparable ℚ x⟩
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl
      commutes' := fun _ ↦ rfl }
    ⟨fun _ _ h ↦ congrArg Subtype.val h, fun ⟨x, _⟩ ↦ ⟨x, rfl⟩⟩

private lemma hasGeometricCM_of_map_eq {F L : Type*} [Field F] [Field L]
    (e : F →+* L) {W₁ : WeierstrassCurve.Affine F} [W₁.IsElliptic]
    {W₂ : WeierstrassCurve.Affine L} [W₂.IsElliptic] (hbc : W₁.map e = W₂)
    (f : Hom W₁ W₁) (hf : f ∉ Set.range ((↑) : ℤ → Hom W₁ W₁)) :
    ∃ g : Hom W₂ W₂, g ∉ Set.range ((↑) : ℤ → Hom W₂ W₂) := by
  subst hbc
  refine ⟨Hom.mapRingHom e f, fun ⟨k, hk⟩ ↦ hf ⟨k, Hom.map_injective e ?_⟩⟩
  have hmk : Hom.mapRingHom e (k : Hom W₁ W₁) = (k : Hom (W₁.map e) (W₁.map e)) :=
    map_intCast (Hom.mapRingHom e) k
  have h := hmk.trans hk
  rwa [Hom.mapRingHom_apply, Hom.mapRingHom_apply] at h

private lemma not_hasGeometricCM_of_baseChange_end
    (W : WeierstrassCurve ℚ) [W.IsElliptic] (hncm : ¬ W.HasGeometricCM)
    (K : IntermediateField ℚ (AlgebraicClosure ℚ))
    (f_K : Hom ((W ⁄ K) ⁄ (AlgebraicClosure ℚ)).toAffine
      ((W ⁄ K) ⁄ (AlgebraicClosure ℚ)).toAffine)
    (hf : f_K ∉ Set.range ((↑) : ℤ →
      Hom ((W ⁄ K) ⁄ (AlgebraicClosure ℚ)).toAffine
        ((W ⁄ K) ⁄ (AlgebraicClosure ℚ)).toAffine)) : False := by
  let e : AlgebraicClosure ℚ →+* SeparableClosure ℚ := algClosedEquivSepClosure.toRingHom
  have hbc : ((W ⁄ K) ⁄ (AlgebraicClosure ℚ)).toAffine.map e =
      (W.baseChange (SeparableClosure ℚ)).toAffine := by
    ext <;> simp [e, WeierstrassCurve.baseChange, WeierstrassCurve.map]
  exact hncm (WeierstrassCurve.hasGeometricCM_iff.mpr (hasGeometricCM_of_map_eq e hbc f_K hf))

/-! ### Vélu descent over a subfield `K ⊆ AlgebraicClosure ℚ` -/

section IsogenyTargetEq
variable {F : Type*} [Field F] {W₁ W₂ W₃ : WeierstrassCurve F}
  (h : W₂ = W₃) (φ : Isogeny W₁.toAffine W₂.toAffine)

private def isogenyTargetEq : Isogeny W₁.toAffine W₃.toAffine := by subst h; exact φ

private lemma degree_isogenyTargetEq : (isogenyTargetEq h φ).degree = φ.degree := by subst h; rfl

private lemma pullback_isogenyTargetEq_of_X :
    (isogenyTargetEq h φ).pullback (AdjoinRoot.of W₃.toAffine.polynomial Polynomial.X) =
      φ.pullback (AdjoinRoot.of W₂.toAffine.polynomial Polynomial.X) := by subst h; rfl

private lemma pullback_isogenyTargetEq_root :
    (isogenyTargetEq h φ).pullback (AdjoinRoot.root W₃.toAffine.polynomial) =
      φ.pullback (AdjoinRoot.root W₂.toAffine.polynomial) := by subst h; rfl

private lemma ker_pointMapHom_isogenyTargetEq [DecidableEq F]
    [W₁.IsElliptic] [W₂.IsElliptic] [W₃.IsElliptic] :
    (Hom.ofIsogeny (isogenyTargetEq h φ)).pointMapHom.ker =
      (Hom.ofIsogeny φ).pointMapHom.ker := by subst h; rfl

end IsogenyTargetEq

lemma baseChange_eq_baseChange_intermediate (W : WeierstrassCurve ℚ)
    (K : IntermediateField ℚ (AlgebraicClosure ℚ)) :
    W ⁄ (AlgebraicClosure ℚ) = (W ⁄ K) ⁄ (AlgebraicClosure ℚ) := by
  ext <;> simp [WeierstrassCurve.baseChange, WeierstrassCurve.map]

private lemma galoisConj_map_velu_fixed
    (K : IntermediateField ℚ (AlgebraicClosure ℚ))
    (W_K V : WeierstrassCurve K)
    (Φ' : AddSubgroup (((W_K ⁄ (AlgebraicClosure ℚ)) ⁄ (AlgebraicClosure ℚ)).toAffine.Point))
    [Finite Φ'] [W_K.IsElliptic]
    (hΦ' : ∀ (σ : AlgebraicClosure ℚ ≃ₐ[K] AlgebraicClosure ℚ)
      (P : (W_K ⁄ (AlgebraicClosure ℚ)).toAffine.Point),
      Affine.Point.equivBaseChangeSelf _ P ∈ Φ' →
      Affine.Point.equivBaseChangeSelf _ (Multiplicative.toAdd (W_K.pointGaloisAction σ) P) ∈ Φ')
    (hV : V ⁄ (AlgebraicClosure ℚ) = Affine.veluCurve (W_K ⁄ (AlgebraicClosure ℚ)).toAffine Φ')
    (σ : AlgebraicClosure ℚ ≃ₐ[K] AlgebraicClosure ℚ) :
    (isogenyTargetEq hV.symm (Affine.veluIsogeny (W_K ⁄ (AlgebraicClosure ℚ)).toAffine Φ')).galoisConj
        W_K V σ =
      isogenyTargetEq hV.symm (Affine.veluIsogeny (W_K ⁄ (AlgebraicClosure ℚ)).toAffine Φ') := by
  apply Isogeny.ext; apply Affine.CoordinateRing.algHom_ext
  · rw [galoisConj_pullback, CoordinatePullback.galoisConj_apply,
      coordinateRingGaloisAction_of, Polynomial.map_X, pullback_isogenyTargetEq_of_X,
      ← fieldPullback_algebraMap,
      show algebraMap _ _ (AdjoinRoot.of _ Polynomial.X) = Affine.genericX _ from by
        simp [Affine.genericX_def, Affine.CoordinateRing.mk, AdjoinRoot.mk_C],
      Affine.fieldPullback_veluIsogeny_genericX, functionFieldGaloisAction_veluX W_K Φ' (hΦ' σ)]
  · rw [galoisConj_pullback, CoordinatePullback.galoisConj_apply,
      coordinateRingGaloisAction_root, pullback_isogenyTargetEq_root,
      ← fieldPullback_algebraMap,
      show algebraMap _ _ (AdjoinRoot.root _) = Affine.genericY _ from by
        simp [Affine.genericY_def, Affine.CoordinateRing.mk, AdjoinRoot.mk_X],
      Affine.fieldPullback_veluIsogeny_genericY, functionFieldGaloisAction_veluY W_K Φ' (hΦ' σ)]

/-- Descend a finite `Gal(ℚ̄ / K)`-stable subgroup `Φ ≤ W(ℚ̄)` along Vélu's isogeny to a
`K`-isogeny `ψ : W_K → V`. -/
theorem velu_descent_isogeny (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (K : IntermediateField ℚ (AlgebraicClosure ℚ))
    (Φ : AddSubgroup (W ⁄ (AlgebraicClosure ℚ)).toAffine.Point) [Finite Φ]
    (hΦ : ∀ (σ : AlgebraicClosure ℚ ≃ₐ[K] AlgebraicClosure ℚ)
      (P : (W ⁄ (AlgebraicClosure ℚ)).toAffine.Point),
      P ∈ Φ → Affine.Point.map σ.toAlgHom P ∈ Φ) :
    let Ω := AlgebraicClosure ℚ
    ∃ (V : WeierstrassCurve K) (_ : V.IsElliptic)
      (ψ : Isogeny (W ⁄ K).toAffine V.toAffine),
      ψ.degree = Nat.card Φ ∧
      (Hom.ofIsogeny (ψ.map (algebraMap K Ω))).pointMapHom.ker =
        Φ.map (AddEquiv.cast (M := fun C : WeierstrassCurve Ω ↦ C.toAffine.Point)
          (baseChange_eq_baseChange_intermediate W K)).toAddMonoidHom := by
  let Ω := AlgebraicClosure ℚ
  have : IsGalois (↥K) Ω :=
    { to_isSeparable := Algebra.IsAlgebraic.isSeparable_of_perfectField
      to_normal := normal_iff.mpr fun x ↦
        ⟨(Algebra.IsAlgebraic.isAlgebraic x).isIntegral, IsAlgClosed.splits _⟩ }
  let eCast : (W ⁄ Ω).toAffine.Point ≃+ ((W ⁄ K) ⁄ Ω).toAffine.Point :=
    AddEquiv.cast (M := fun C : WeierstrassCurve Ω ↦ C.toAffine.Point)
      (baseChange_eq_baseChange_intermediate W K)
  let eSelf : ((W ⁄ K) ⁄ Ω).toAffine.Point ≃+ (((W ⁄ K) ⁄ Ω) ⁄ Ω).toAffine.Point :=
    Affine.Point.equivBaseChangeSelf ((W ⁄ K) ⁄ Ω)
  let Φ_K : AddSubgroup ((W ⁄ K) ⁄ Ω).toAffine.Point := Φ.map eCast.toAddMonoidHom
  let Φ' : AddSubgroup (((W ⁄ K) ⁄ Ω) ⁄ Ω).toAffine.Point := Φ_K.map eSelf.toAddMonoidHom
  have : Finite Φ_K := Finite.of_equiv Φ (Φ.equivMapOfInjective _ eCast.injective).toEquiv
  have : Finite Φ' := Finite.of_equiv Φ_K (Φ_K.equivMapOfInjective _ eSelf.injective).toEquiv
  have hΦ'_stab : ∀ (σ : Ω ≃ₐ[K] Ω) (P : ((W ⁄ K) ⁄ Ω).toAffine.Point),
      eSelf P ∈ Φ' → eSelf (Multiplicative.toAdd ((W ⁄ K).pointGaloisAction σ) P) ∈ Φ' := by
    intro σ P hP
    rw [AddSubgroup.mem_map_equiv, AddEquiv.symm_apply_apply, AddSubgroup.mem_map_equiv] at hP
    rw [AddSubgroup.mem_map_equiv, AddEquiv.symm_apply_apply]
    refine ⟨Affine.Point.map (σ.restrictScalars ℚ).toAlgHom (eCast.symm P),
      hΦ σ (eCast.symm P) hP, ?_⟩
    rw [pointGaloisAction_apply]
    have hP_eq := eCast.apply_symm_apply P
    rcases hP0 : eCast.symm P with _ | ⟨x, y, hns⟩
    · rw [← Affine.Point.zero_def] at hP0
      rw [← hP_eq, hP0]
      simp [← Affine.Point.zero_def]
    · rw [← hP_eq, hP0]; rfl
  obtain ⟨V, hV⟩ := WeierstrassCurve.exists_baseChange_eq_veluCurve (W ⁄ K) Φ' hΦ'_stab
  have hV_ell_Ω : (V ⁄ Ω).IsElliptic := by
    rw [hV]
    exact Affine.isElliptic_veluCurve (W := ((W ⁄ K) ⁄ Ω).toAffine) (Φ := Φ')
  have hV_ell : V.IsElliptic := by
    rw [WeierstrassCurve.isElliptic_iff] at hV_ell_Ω ⊢
    rw [WeierstrassCurve.baseChange, map_Δ] at hV_ell_Ω
    exact IsUnit.of_map (algebraMap K Ω) V.Δ hV_ell_Ω
  let φ : Isogeny ((W ⁄ K) ⁄ Ω).toAffine (V ⁄ Ω).toAffine :=
    isogenyTargetEq hV.symm (Affine.veluIsogeny ((W ⁄ K) ⁄ Ω).toAffine Φ')
  obtain ⟨ψ, hψ_map, -⟩ := (TauCeti.Isogeny.existsUnique_map_eq_iff_galoisFixed (W ⁄ K) V φ).mpr
    (galoisConj_map_velu_fixed K (W ⁄ K) V Φ' hΦ'_stab hV)
  have hdeg_ψ : ψ.degree = Nat.card Φ := by
    have h1 := TauCeti.Isogeny.degree_map ψ (algebraMap K Ω)
    have h2 : (ψ.map (algebraMap K Ω)).degree = φ.degree := congrArg Isogeny.degree hψ_map
    have h3 : φ.degree = (Affine.veluIsogeny ((W ⁄ K) ⁄ Ω).toAffine Φ').degree :=
      degree_isogenyTargetEq hV.symm _
    rw [← h1, h2, h3, Affine.degree_veluIsogeny,
      ← Nat.card_congr (Φ_K.equivMapOfInjective eSelf.toAddMonoidHom eSelf.injective).toEquiv,
      ← Nat.card_congr (Φ.equivMapOfInjective eCast.toAddMonoidHom eCast.injective).toEquiv]
  have hker_ψ : (Hom.ofIsogeny (ψ.map (algebraMap K Ω))).pointMapHom.ker = Φ_K := by
    have h1 : (Hom.ofIsogeny (ψ.map (algebraMap K Ω))).pointMapHom.ker =
        (Hom.ofIsogeny φ).pointMapHom.ker :=
      congrArg (fun f ↦ (Hom.ofIsogeny f).pointMapHom.ker) hψ_map
    rw [h1]
    dsimp only [φ]
    rw [ker_pointMapHom_isogenyTargetEq]
    ext P
    rw [Hom.mem_ker_pointMapHom_iff, Hom.pointMap_ofIsogeny_eq_toPointHom, ← AddMonoidHom.mem_ker,
      show P ∈ (Affine.veluIsogeny ((W ⁄ K) ⁄ Ω).toAffine Φ').toPointHom.ker ↔
        eSelf P ∈ (Affine.veluIsogeny ((W ⁄ K) ⁄ Ω).toAffine Φ').ker from by
          rw [ker_eq_map_ker_toPointHom, AddSubgroup.mem_map_equiv, AddEquiv.symm_apply_apply],
      Affine.ker_veluIsogeny, AddSubgroup.mem_map_equiv, AddEquiv.symm_apply_apply]
  exact ⟨V, hV_ell, ψ, hdeg_ψ, hker_ψ⟩

/-! ### Integrality of `j(V)` and Legendre parameterization over `K ⊔ ℚ(E[2])` -/

section IntegralityAndLegendre
variable (W : WeierstrassCurve ℚ) [W.IsElliptic] (hj : W.j.den = 1)
  (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [FiniteDimensional ℚ K]
  (V : WeierstrassCurve K) [V.IsElliptic] (ψ : Isogeny (W ⁄ K).toAffine V.toAffine)
include hj ψ

/-- If `W / ℚ` has `j(W) ∈ ℤ` and `ψ : W_K → V` is an isogeny over a number field `K`, then
`j(V) ∈ 𝒪_K`. -/
theorem j_isIntegral_of_isogeny :
    V.j ∈ Set.range (algebraMap (𝓞 K) K) := by
  have : NumberField K := ⟨⟩
  refine HeightOneSpectrum.mem_integers_of_valuation_le_one K V.j fun v ↦ ?_
  let Kv := v.adicCompletion K
  have : Finite (𝓞 K ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  have : IsNonarchimedeanLocalField Kv := inferInstance
  have hjq : W.j = (W.j.num : ℚ) := by
    have := W.j.num_div_den; rw [hj, Nat.cast_one, div_one] at this; exact this.symm
  have hjW_int : IsLocalization.IsInteger 𝒪[Kv] ((W ⁄ K) ⁄ Kv).j := by
    have hjKv : ((W ⁄ K) ⁄ Kv).j = algebraMap ℤ Kv W.j.num := by
      have h1 : ((W ⁄ K) ⁄ Kv).j = algebraMap K Kv (W ⁄ K).j := map_j (W ⁄ K) (algebraMap K Kv)
      have h2 : (W ⁄ K).j = algebraMap ℚ K W.j := map_j W (algebraMap ℚ K)
      rw [h1, h2, ← RingHom.comp_apply, ← IsScalarTower.algebraMap_eq ℚ K Kv, hjq]
      simp [map_intCast]
    exact ⟨algebraMap ℤ 𝒪[Kv] W.j.num, by rw [hjKv, ← IsScalarTower.algebraMap_apply ℤ 𝒪[Kv] Kv]⟩
  have hpotV : (V ⁄ Kv).HasPotentialGoodReduction 𝒪[Kv] :=
    (TauCeti.Isogeny.hasPotentialGoodReduction_iff (ψ.map (algebraMap K Kv))).mp
      (hasPotentialGoodReduction_of_isInteger_j 𝒪[Kv] hjW_int)
  obtain ⟨r, hr⟩ := hpotV.isInteger_j
  have hr_mem : algebraMap K Kv V.j ∈ v.adicCompletionIntegers K := by
    rw [show algebraMap K Kv V.j = algebraMap 𝒪[Kv] Kv r by
        simpa [WeierstrassCurve.baseChange, map_j] using hr.symm,
      Algebra.algebraMap_ofSubsemiring_apply 𝒪[Kv] r]
    exact (ValuationSubring.mem_toSubring _ _).mp
      (le_of_eq (v.integer_eq_adicCompletionIntegers (K := K)) r.2)
  have hv_le : Valued.v (algebraMap K Kv V.j) ≤ 1 :=
    (HeightOneSpectrum.mem_adicCompletionIntegers _ K v).mp hr_mem
  rwa [HeightOneSpectrum.algebraMap_adicCompletion, Function.comp_apply,
    v.valuedAdicCompletion_eq_valuation', Algebra.algebraMap_self_apply] at hv_le

/-- If `W / ℚ` has `j(W) ∈ ℤ` and `ψ : W_K → V` has odd degree, then `j(V)` lies in the
Legendre-integral set over `K₂ := K ⊔ divisionField W 2`. -/
theorem j_legendre_over_twoTorsionField (hodd : Odd ψ.degree) :
    let Ω := AlgebraicClosure ℚ
    let K₂ : IntermediateField ℚ Ω := K ⊔ divisionField W 2
    let ιK₂ : K →ₐ[ℚ] K₂ := IntermediateField.inclusion le_sup_left
    ιK₂ V.j ∈ Set.range (algebraMap (𝓞 K₂) K₂) ∧
      ∃ l : K₂, l ≠ 0 ∧ l ≠ 1 ∧
        ιK₂ V.j = 256 * (l ^ 2 - l + 1) ^ 3 / (l ^ 2 * (l - 1) ^ 2) := by
  intro Ω K₂ ιK₂
  have : FiniteDimensional ℚ K₂ := IntermediateField.finiteDimensional_sup K (divisionField W 2)
  have : NumberField K₂ := ⟨⟩
  refine ⟨?_, ?_⟩
  · rcases j_isIntegral_of_isogeny W hj K V ψ with ⟨r, hr⟩
    exact ⟨⟨ιK₂ (r : K), r.2.map (ιK₂.restrictScalars ℤ)⟩, by simp [hr]⟩
  · let φ : Isogeny ((W ⁄ K) ⁄ Ω).toAffine (V ⁄ Ω).toAffine := ψ.map (algebraMap K Ω)
    have hφ_odd : Odd φ.degree := by
      have hd : φ.degree = ψ.degree := TauCeti.Isogeny.degree_map ψ (algebraMap K Ω)
      rwa [hd]
    let restrictLeft (σ : Ω ≃ₐ[K₂] Ω) : Ω ≃ₐ[K] Ω :=
      { σ.toRingEquiv with
        commutes' := fun c ↦ σ.commutes ⟨c.1, (le_sup_left : K ≤ K₂) c.2⟩ }
    have hV2_fix : ∀ (σ : Ω ≃ₐ[K₂] Ω) (Q : (V ⁄ Ω).toAffine.Point),
        (2 : ℕ) • Q = 0 → Affine.Point.map (restrictLeft σ).toAlgHom Q = Q := by
      intro σ Q hQ2
      let σK : Ω ≃ₐ[K] Ω := restrictLeft σ
      let σℚ : Ω ≃ₐ[ℚ] Ω := { σ.toRingEquiv with commutes' := fun c ↦ σ.commutes (algebraMap ℚ K₂ c) }
      let P : ((W ⁄ K) ⁄ Ω).toAffine.Point := (Hom.ofIsogeny φ).dual.pointMap Q
      have hP2 : (2 : ℕ) • P = 0 := by
        simp [P, ← Hom.pointMap_nsmul, hQ2]
      have hPQ : (Hom.ofIsogeny φ).pointMap P = Q := by
        rcases hφ_odd with ⟨k, hk⟩
        rw [← Hom.comp_pointMap, Hom.comp_dual_self, Hom.degree_ofIsogeny,
          Hom.nsmul_pointMap, Hom.id_pointMap, hk, add_nsmul, mul_nsmul, hQ2,
          nsmul_zero, zero_add, one_nsmul]
      have hW_fix : Affine.Point.map σK.toAlgHom P = P := by
        let eCast : (W ⁄ Ω).toAffine.Point ≃+ ((W ⁄ K) ⁄ Ω).toAffine.Point :=
          AddEquiv.cast (M := fun C : WeierstrassCurve Ω ↦ C.toAffine.Point)
            (baseChange_eq_baseChange_intermediate W K)
        let P₀ : (W ⁄ Ω).toAffine.Point := eCast.symm P
        have hP₀2 : (2 : ℤ) • P₀ = 0 := by
          have hP2' : (2 : ℤ) • P = 0 := (natCast_zsmul P 2).trans hP2
          rw [← map_zsmul, hP2', map_zero]
        have hfixP₀ : Affine.Point.map σℚ.toAlgHom P₀ = P₀ := by
          rcases hP0 : P₀ with _ | ⟨x, y, hns⟩
          · rw [← Affine.Point.zero_def, map_zero]
          · obtain ⟨Q₀, hQ₀⟩ := exists_map_divisionField_eq W 2 hP₀2
            rcases Q₀ with _ | ⟨x', y', _⟩
            · simp [← Affine.Point.zero_def, hP0] at hQ₀
            · rw [Affine.Point.map_some, hP0, Affine.Point.some.injEq] at hQ₀
              simp only [Affine.Point.map_some, Affine.Point.some.injEq]
              exact ⟨σ.commutes ⟨x, (le_sup_right : divisionField W 2 ≤ K₂) (hQ₀.1 ▸ x'.2)⟩,
                σ.commutes ⟨y, (le_sup_right : divisionField W 2 ≤ K₂) (hQ₀.2 ▸ y'.2)⟩⟩
        have heq : Affine.Point.map σK.toAlgHom (eCast P₀) =
            eCast (Affine.Point.map σℚ.toAlgHom P₀) := by
          cases P₀ with
          | zero => rw [← Affine.Point.zero_def, map_zero, map_zero, map_zero, map_zero]
          | some x y hns => rfl
        rw [← eCast.apply_symm_apply P]; change Affine.Point.map σK.toAlgHom (eCast P₀) = eCast P₀
        rw [heq, hfixP₀]
      have hcomm := (Hom.pointMap_map_algebraMap_map (Hom.ofIsogeny ψ) σK.toAlgHom P).symm
      rw [Hom.ofIsogeny_map] at hcomm
      calc Affine.Point.map σK.toAlgHom Q
          = Affine.Point.map σK.toAlgHom ((Hom.ofIsogeny φ).pointMap P) := by rw [hPQ]
        _ = (Hom.ofIsogeny φ).pointMap (Affine.Point.map σK.toAlgHom P) := hcomm
        _ = Q := by rw [hW_fix, hPQ]
    let V_Ω := V ⁄ Ω
    have : V_Ω.IsElliptic := inferInstance
    let P2 := V_Ω.twoTorsionPolynomial
    have hPa : P2.a = 4 := by simp [P2, twoTorsionPolynomial]
    have ha : P2.a ≠ 0 := by rw [hPa]; norm_num
    have hsplit : (P2.toPoly.map (RingHom.id Ω)).Splits := by
      rw [Polynomial.map_id]; exact IsAlgClosed.splits _
    obtain ⟨e₁, e₂, e₃, h3⟩ := (Cubic.splits_iff_roots_eq_three ha).mp hsplit
    have hfac : P2.toPoly = Polynomial.C 4 * (Polynomial.X - Polynomial.C e₁) *
        (Polynomial.X - Polynomial.C e₂) * (Polynomial.X - Polynomial.C e₃) := by
      have h := Cubic.eq_prod_three_roots ha h3; rwa [hPa] at h
    have hdisc : P2.discr ≠ 0 := by
      rw [twoTorsionPolynomial_discr]; exact mul_ne_zero (by norm_num) V_Ω.isUnit_Δ.ne_zero
    obtain ⟨h12, h13, h23⟩ := (Cubic.discr_ne_zero_iff_roots_ne ha h3).mp hdisc
    have hroot_mem : ∀ e : Ω, P2.toPoly.IsRoot e → e ∈ Set.range (algebraMap K₂ Ω) := by
      intro e he
      obtain ⟨y, hns, hy⟩ := (Affine.Point.isRoot_twoTorsionPolynomial_iff
        (W := V_Ω.toAffine) ⟨by norm_num⟩ V_Ω.isUnit_Δ.ne_zero e).mp he
      refine mem_range_algebraMap_of_forall_algEquiv fun σ ↦ ?_
      have hfx := hV2_fix σ (.some e y hns) (by rw [two_nsmul]; exact hy)
      exact (by simpa [Affine.Point.map_some] using hfx :
        (restrictLeft σ) e = e ∧ (restrictLeft σ) y = y).1
    obtain ⟨l₁, hl₁⟩ := hroot_mem e₁ (by simp [hfac])
    obtain ⟨l₂, hl₂⟩ := hroot_mem e₂ (by simp [hfac])
    obtain ⟨l₃, hl₃⟩ := hroot_mem e₃ (by simp [hfac])
    have hl_ne {a b : K₂} {ea eb : Ω} (ha' : algebraMap K₂ Ω a = ea) (hb' : algebraMap K₂ Ω b = eb)
        (hab : ea ≠ eb) : a ≠ b := fun h ↦ hab (by rw [← ha', ← hb', h])
    have hl12 := hl_ne hl₂ hl₁ h12.symm
    have hl13 := hl_ne hl₃ hl₁ h13.symm
    have hl23 := hl_ne hl₃ hl₂ h23.symm
    let l : K₂ := (l₃ - l₁) / (l₂ - l₁)
    refine ⟨l, div_ne_zero (sub_ne_zero.mpr hl13) (sub_ne_zero.mpr hl12), fun h ↦ hl23 ?_, ?_⟩
    · have := (div_eq_one_iff_eq (sub_ne_zero.mpr hl12)).mp h; linear_combination this
    · obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (e₂ - e₁) two_pos
      obtain ⟨C, hC⟩ := exists_variableChange_smul_eq_freyCurve_one (by norm_num : (2 : Ω) ≠ 0) hfac
        h12.symm hu
      have : (freyCurve (1 : Ω) ((e₁ - e₃) / (e₂ - e₁))).IsElliptic := by rw [← hC]; infer_instance
      have hjΩ : V_Ω.j = (freyCurve 1 ((e₁ - e₃) / (e₂ - e₁))).j := by
        rw [← variableChange_j V_Ω C]
        simp only [hC]
      rw [freyCurve_j] at hjΩ
      have hl_map : algebraMap K₂ Ω l = (e₃ - e₁) / (e₂ - e₁) := by
        change (algebraMap K₂ Ω l₃ - algebraMap K₂ Ω l₁) /
          (algebraMap K₂ Ω l₂ - algebraMap K₂ Ω l₁) = (e₃ - e₁) / (e₂ - e₁)
        rw [hl₁, hl₂, hl₃]
      refine (algebraMap K₂ Ω).injective ?_
      rw [show algebraMap K₂ Ω (ιK₂ V.j) = V_Ω.j from (map_j V (algebraMap K Ω)).symm, hjΩ]
      simp only [map_div₀, map_mul, map_pow, map_add, map_sub, map_one, map_ofNat, hl_map]
      have he₂₁ : e₂ - e₁ ≠ 0 := sub_ne_zero.mpr h12.symm
      have he₃₁ : e₃ - e₁ ≠ 0 := sub_ne_zero.mpr h13.symm
      have he₃₂ : (e₃ - e₁) / (e₂ - e₁) - 1 ≠ 0 := by
        rw [div_sub_one he₂₁]
        exact div_ne_zero (fun h ↦ h23.symm (by linear_combination h)) he₂₁
      field_simp [he₂₁, he₃₁, he₃₂]
      ring

end IntegralityAndLegendre

/-! ### Exclusion of infinite distinct-prime and prime-power chains -/

private lemma not_mem_range_intCast_of_not_isSquare_degree
    {F : Type*} [Field F] {W : WeierstrassCurve.Affine F} [W.IsElliptic]
    (f : Hom W W) (hns : ¬ IsSquare f.degree) :
    f ∉ Set.range ((↑) : ℤ → Hom W W) := by
  rintro ⟨k, rfl⟩
  refine hns ⟨k.natAbs, ?_⟩
  rw [show ((k : ℤ) : Hom W W) = k • Hom.id W by simp,
    Hom.degree_zsmul, Hom.degree_id, mul_one, sq]

private lemma natCard_torsionBy_le_of_isAddCyclic {A : Type*} [AddCommGroup A] [Finite A]
    [IsAddCyclic A] {q : ℕ} (hq : 0 < q) :
    Nat.card (AddSubgroup.torsionBy A (q : ℤ)) ≤ q := by
  classical
  obtain ⟨g, hg⟩ := IsAddCyclic.exists_generator (α := A)
  let d := addOrderOf g
  have hd_pos : 0 < d := addOrderOf_pos_iff.mpr (isOfFinAddOrder_of_finite g)
  let c := Nat.gcd d q
  have hc_pos : 0 < c := Nat.gcd_pos_of_pos_right d hq
  let d' := d / c
  let q' := q / c
  have hd_eq : d' * c = d := Nat.div_mul_cancel (Nat.gcd_dvd_left d q)
  have hq_eq : q' * c = q := Nat.div_mul_cancel (Nat.gcd_dvd_right d q)
  let f : Fin c → AddSubgroup.torsionBy A (q : ℤ) := fun k ↦
    ⟨(k.1 * d') • g, by
      change (q : ℤ) • ((k.1 * d') • g) = 0
      rw [natCast_zsmul, smul_smul, show q * (k.1 * d') = (q' * k.1) * d by
          calc q * (k.1 * d') = (q' * c) * (k.1 * d') := by rw [hq_eq]
            _ = (q' * k.1) * (d' * c) := by ring
            _ = (q' * k.1) * d := by rw [hd_eq],
        mul_smul, addOrderOf_nsmul_eq_zero, smul_zero]⟩
  have hf_surj : Function.Surjective f := by
    rintro ⟨x, hx⟩
    change (q : ℤ) • x = 0 at hx
    obtain ⟨m, rfl⟩ := hg x
    dsimp only at hx
    have hdvd : (d : ℤ) ∣ (q : ℤ) * m := addOrderOf_dvd_iff_zsmul_eq_zero.mpr <| by
      rw [mul_zsmul]; exact hx
    have hd_z : (d' : ℤ) * c = d := by exact_mod_cast hd_eq
    have hq_z : (q' : ℤ) * c = q := by exact_mod_cast hq_eq
    have hdvd' : (d' : ℤ) ∣ (q' : ℤ) * m := by
      rcases hdvd with ⟨t, ht⟩
      refine ⟨t, mul_right_cancel₀ (Int.natCast_ne_zero.mpr hc_pos.ne') ?_⟩
      calc (q' : ℤ) * m * c = ((q' : ℤ) * c) * m := by ring
        _ = (q : ℤ) * m := by rw [hq_z]
        _ = (d : ℤ) * t := ht
        _ = ((d' : ℤ) * c) * t := by rw [hd_z]
        _ = (d' : ℤ) * t * c := by ring
    obtain ⟨t, rfl⟩ := ((Nat.coprime_div_gcd_div_gcd hc_pos).cast (R := ℤ)).dvd_of_dvd_mul_left hdvd'
    have hc_nz : (c : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hc_pos.ne'
    have hrem : (t % (c : ℤ)).toNat < c := by
      have := Int.emod_lt_of_pos t (Int.natCast_pos.mpr hc_pos)
      have h0 := Int.emod_nonneg t hc_nz
      omega
    refine ⟨⟨(t % (c : ℤ)).toNat, hrem⟩, Subtype.ext ?_⟩
    simp only [f]
    have hdiv : ((t % (c : ℤ)).toNat : ℤ) = t - (c : ℤ) * (t / (c : ℤ)) := by
      have h0 := Int.emod_nonneg t hc_nz
      linarith [Int.mul_ediv_add_emod t (c : ℤ), Int.toNat_of_nonneg h0]
    have hcalc : ((t % (c : ℤ)).toNat : ℤ) * (d' : ℤ) = t * (d' : ℤ) - (t / (c : ℤ)) * (d : ℤ) := by
      rw [hdiv]; linear_combination -(t / (c : ℤ)) * hd_z
    rw [← natCast_zsmul, Nat.cast_mul, hcalc, sub_zsmul, mul_zsmul, mul_zsmul]
    dsimp only [d]
    rw [natCast_zsmul g (addOrderOf g), addOrderOf_nsmul_eq_zero, smul_zero, neg_zero, add_zero,
      ← mul_zsmul, mul_comm t (d' : ℤ)]
  let : Fintype (AddSubgroup.torsionBy A (q : ℤ)) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card]
  exact (Fintype.card_le_of_surjective f hf_surj).trans
    (by simpa [Fintype.card_fin] using Nat.gcd_le_right d hq)

private lemma isAddCyclic_torsionBy_image_ker
    {F : Type*} [Field F] [IsAlgClosed F] [DecidableEq F]
    {W₁ W₂ W₃ : WeierstrassCurve.Affine F} [W₁.IsElliptic] [W₂.IsElliptic] [W₃.IsElliptic]
    (φ₁ : Isogeny W₁ W₂) (φ₂ : Isogeny W₁ W₃) (θ : Isogeny W₂ W₃) (hcomp : φ₂ = θ.comp φ₁)
    [IsAddCyclic (Hom.ofIsogeny φ₂).pointMapHom.ker] :
    IsAddCyclic (Hom.ofIsogeny θ).pointMapHom.ker := by
  let f₁ := (Hom.ofIsogeny φ₁).pointMapHom
  let f₂ := (Hom.ofIsogeny φ₂).pointMapHom
  let fθ := (Hom.ofIsogeny θ).pointMapHom
  have hcomp_hom : f₂ = fθ.comp f₁ := by
    dsimp only [f₂, fθ, f₁]; rw [hcomp, ← Hom.ofIsogeny_comp_ofIsogeny, Hom.comp_pointMapHom]
  have hsub : fθ.ker = f₂.ker.map f₁ := by
    ext Q
    rw [AddSubgroup.mem_map]
    refine ⟨fun hQ ↦ ?_, fun ⟨P, hP, hPQ⟩ ↦ by simpa [hPQ, hcomp_hom] using hP⟩
    obtain ⟨P, hP⟩ := Hom.pointMap_surjective (Hom.ofIsogeny_ne_zero φ₁) Q
    have hf1P : f₁ P = Q := (Hom.pointMapHom_apply _ P).trans hP
    exact ⟨P, show f₂ P = 0 by rw [hcomp_hom]; change fθ (f₁ P) = 0; rw [hf1P]; exact hQ, hf1P⟩
  rw [hsub]
  exact isAddCyclic_of_surjective
    ({ toFun := fun P ↦ ⟨f₁ P.1, AddSubgroup.mem_map_of_mem f₁ P.2⟩
       map_zero' := Subtype.ext (map_zero f₁)
       map_add' := fun a b ↦ Subtype.ext (map_add f₁ a.1 b.1) } : f₂.ker →+ f₂.ker.map f₁)
    fun ⟨_, hQ⟩ ↦ by rcases AddSubgroup.mem_map.mp hQ with ⟨P, hP, rfl⟩; exact ⟨⟨P, hP⟩, rfl⟩

section IntegralJExclusions
variable (W : WeierstrassCurve ℚ) [W.IsElliptic] (hj : W.j.den = 1)
  (hncm : ¬ W.HasGeometricCM) (K : IntermediateField ℚ (AlgebraicClosure ℚ))
  [FiniteDimensional ℚ K]
include hj hncm

omit hncm in
private lemma exists_descended_isogeny_lt_j_eq
    (Φ : ℕ → AddSubgroup (W ⁄ (AlgebraicClosure ℚ)).toAffine.Point) [∀ i, Finite (Φ i)]
    (hodd : ∀ i, Odd (Nat.card (Φ i)))
    (hΦ_stab : ∀ i (σ : AlgebraicClosure ℚ ≃ₐ[K] AlgebraicClosure ℚ)
      (P : (W ⁄ (AlgebraicClosure ℚ)).toAffine.Point),
      P ∈ Φ i → Affine.Point.map σ.toAlgHom P ∈ Φ i) :
    let Ω := AlgebraicClosure ℚ
    ∃ (V : ℕ → WeierstrassCurve K) (_ : ∀ i, (V i).IsElliptic)
      (ψ : ∀ i, Isogeny (W ⁄ K).toAffine (V i).toAffine),
      (∀ i, (ψ i).degree = Nat.card (Φ i)) ∧
      (∀ i, (Hom.ofIsogeny ((ψ i).map (algebraMap K Ω))).pointMapHom.ker =
        (Φ i).map (AddEquiv.cast (M := fun C : WeierstrassCurve Ω ↦ C.toAffine.Point)
          (baseChange_eq_baseChange_intermediate W K)).toAddMonoidHom) ∧
      ∃ i j : ℕ, i < j ∧ (V i).j = (V j).j := by
  intro Ω
  let K₂ : IntermediateField ℚ Ω := K ⊔ divisionField W 2
  let ιK₂ : K →ₐ[ℚ] K₂ := IntermediateField.inclusion le_sup_left
  have : FiniteDimensional ℚ K₂ := IntermediateField.finiteDimensional_sup K (divisionField W 2)
  have : NumberField K₂ := ⟨⟩
  choose V hV_ell ψ hψ_deg hψ_ker using fun i ↦ velu_descent_isogeny W K (Φ i) (hΦ_stab i)
  let S := { j : K₂ | j ∈ Set.range (algebraMap (𝓞 K₂) K₂) ∧
    ∃ l : K₂, l ≠ 0 ∧ l ≠ 1 ∧ j = 256 * (l ^ 2 - l + 1) ^ 3 / (l ^ 2 * (l - 1) ^ 2) }
  have : Finite S := Set.finite_coe_iff.mp (finite_legendre_jInvariant_of_isIntegral K₂)
  have hj_mem (i : ℕ) : ιK₂ (V i).j ∈ S := by
    have := hV_ell i
    exact j_legendre_over_twoTorsionField W hj K (V i) (ψ i) (by rw [hψ_deg i]; exact hodd i)
  obtain ⟨i₀, j₀, hij₀, heq_j⟩ :=
    Finite.exists_ne_map_eq_of_infinite (fun i ↦ (⟨ιK₂ (V i).j, hj_mem i⟩ : S))
  have hij_V : (V i₀).j = (V j₀).j := ιK₂.injective (Subtype.ext_iff.mp heq_j)
  refine ⟨V, hV_ell, ψ, hψ_deg, hψ_ker, ?_⟩
  rcases lt_trichotomy i₀ j₀ with hlt | rfl | hgt
  · exact ⟨i₀, j₀, hlt, hij_V⟩
  · exact absurd rfl hij₀
  · exact ⟨j₀, i₀, hgt, hij_V.symm⟩

/-- **Mode A (split Cartan normalizer exclusion)**: A non-CM curve `W / ℚ` with `j(W) ∈ ℤ`
cannot admit a fixed finite extension `K / ℚ` and an infinite strictly increasing sequence of
odd primes `ℓ i` such that `W(ℚ̄)` has a `Gal(ℚ̄/K)`-stable subgroup of order `ℓ i`. -/
theorem not_infinite_distinct_prime_isogenies_of_integral_j
    (ℓ : ℕ → ℕ) (hℓ_strict : StrictMono ℓ) (hℓ_prime : ∀ i, (ℓ i).Prime)
    (hℓ_odd : ∀ i, ℓ i ≠ 2)
    (Φ : ℕ → AddSubgroup (W ⁄ (AlgebraicClosure ℚ)).toAffine.Point)
    [∀ i, Finite (Φ i)]
    (hΦ_card : ∀ i, Nat.card (Φ i) = ℓ i)
    (hΦ_stab : ∀ i (σ : AlgebraicClosure ℚ ≃ₐ[K] AlgebraicClosure ℚ)
      (P : (W ⁄ (AlgebraicClosure ℚ)).toAffine.Point),
      P ∈ Φ i → Affine.Point.map σ.toAlgHom P ∈ Φ i) :
    False := by
  let Ω := AlgebraicClosure ℚ
  obtain ⟨V, hV_ell, ψ, hψ_deg, -, i, j, hij, hij_V⟩ :=
    exists_descended_isogeny_lt_j_eq W hj K Φ
      (fun i ↦ by rw [hΦ_card i]; exact (hℓ_prime i).odd_of_ne_two (hℓ_odd i)) hΦ_stab
  have := hV_ell i
  have := hV_ell j
  obtain ⟨C, hC⟩ := WeierstrassCurve.exists_variableChange_of_j_eq
    (E := (V i) ⁄ Ω) (E' := (V j) ⁄ Ω) (by simp [WeierstrassCurve.baseChange, map_j, hij_V])
  let α : Isogeny ((V i) ⁄ Ω).toAffine ((V j) ⁄ Ω).toAffine :=
    variableChangeIsogeny C (congrArg WeierstrassCurve.toAffine hC)
  let φi : Isogeny ((W ⁄ K) ⁄ Ω).toAffine ((V i) ⁄ Ω).toAffine := (ψ i).map (algebraMap K Ω)
  let φj : Isogeny ((W ⁄ K) ⁄ Ω).toAffine ((V j) ⁄ Ω).toAffine := (ψ j).map (algebraMap K Ω)
  let f_K : Hom ((W ⁄ K) ⁄ Ω).toAffine ((W ⁄ K) ⁄ Ω).toAffine :=
    Hom.ofIsogeny (φj.dual.comp (α.comp φi))
  have hdeg_f : f_K.degree = ℓ j * ℓ i := by
    have hi : φi.degree = ℓ i :=
      (TauCeti.Isogeny.degree_map (ψ i) (algebraMap K Ω)).trans ((hψ_deg i).trans (hΦ_card i))
    have hj' : φj.degree = ℓ j :=
      (TauCeti.Isogeny.degree_map (ψ j) (algebraMap K Ω)).trans ((hψ_deg j).trans (hΦ_card j))
    rw [Hom.degree_ofIsogeny, Isogeny.degree_comp, Isogeny.degree_dual, Isogeny.degree_comp,
      degree_variableChangeIsogeny, one_mul, hi, hj']
  have hns : ¬ IsSquare f_K.degree := by
    rw [hdeg_f]
    rintro ⟨m, hm⟩
    have hsq : ℓ i ∣ m ^ 2 := ⟨ℓ j, by linarith [sq m]⟩
    obtain ⟨k, rfl⟩ := (hℓ_prime i).dvd_of_dvd_pow hsq
    have hdvd_ij : ℓ i ∣ ℓ j := ⟨k ^ 2, mul_left_cancel₀ (hℓ_prime i).ne_zero (by linear_combination hm)⟩
    exact hℓ_strict.injective.ne hij.ne ((Nat.prime_dvd_prime_iff_eq (hℓ_prime i) (hℓ_prime j)).mp hdvd_ij)
  exact not_hasGeometricCM_of_baseChange_end W hncm K f_K
    (not_mem_range_intCast_of_not_isSquare_degree f_K hns)

/-- **Mode B (non-split Cartan normalizer exclusion)**: A non-CM curve `W / ℚ` with `j(W) ∈ ℤ`
cannot admit a fixed finite extension `K / ℚ`, an odd prime `q`, and an infinite ascending
chain `Φ i` of `Gal(ℚ̄/K)`-stable cyclic subgroups of `W(ℚ̄)` of order `q ^ (i + 1)`. -/
theorem not_infinite_prime_power_chain_isogenies_of_integral_j
    (q : ℕ) [hq : Fact q.Prime] (hq2 : q ≠ 2)
    (Φ : ℕ → AddSubgroup (W ⁄ (AlgebraicClosure ℚ)).toAffine.Point)
    [∀ i, Finite (Φ i)] [∀ i, IsAddCyclic (Φ i)]
    (hΦ_card : ∀ i, Nat.card (Φ i) = q ^ (i + 1))
    (hΦ_mono : ∀ i, Φ i ≤ Φ (i + 1))
    (hΦ_stab : ∀ i (σ : AlgebraicClosure ℚ ≃ₐ[K] AlgebraicClosure ℚ)
      (P : (W ⁄ (AlgebraicClosure ℚ)).toAffine.Point),
      P ∈ Φ i → Affine.Point.map σ.toAlgHom P ∈ Φ i) :
    False := by
  let Ω := AlgebraicClosure ℚ
  obtain ⟨V, hV_ell, ψ, hψ_deg, hψ_ker, i, j, hij, hij_V⟩ :=
    exists_descended_isogeny_lt_j_eq W hj K Φ
      (fun i ↦ by rw [hΦ_card i]; exact (hq.out.odd_of_ne_two hq2).pow) hΦ_stab
  have hΦ_le : Φ i ≤ Φ j := by
    have hm : ∀ k : ℕ, Φ i ≤ Φ (i + k) := fun k ↦ by
      induction k with
      | zero => exact le_rfl
      | succ k ih => exact ih.trans (hΦ_mono (i + k))
    rw [show j = i + (j - i) by omega]; exact hm (j - i)
  have := hV_ell i
  have := hV_ell j
  obtain ⟨C, hC⟩ := WeierstrassCurve.exists_variableChange_of_j_eq
    (E := (V i) ⁄ Ω) (E' := (V j) ⁄ Ω) (by simp [WeierstrassCurve.baseChange, map_j, hij_V])
  have hC' : C • ((V i) ⁄ Ω).toAffine = ((V j) ⁄ Ω).toAffine := congrArg WeierstrassCurve.toAffine hC
  have hCinv : C⁻¹ • ((V j) ⁄ Ω).toAffine = ((V i) ⁄ Ω).toAffine := by rw [← hC', inv_smul_smul]
  let α : Isogeny ((V i) ⁄ Ω).toAffine ((V j) ⁄ Ω).toAffine := variableChangeIsogeny C hC'
  let αinv : Isogeny ((V j) ⁄ Ω).toAffine ((V i) ⁄ Ω).toAffine := variableChangeIsogeny C⁻¹ hCinv
  let φi : Isogeny ((W ⁄ K) ⁄ Ω).toAffine ((V i) ⁄ Ω).toAffine := (ψ i).map (algebraMap K Ω)
  let φj : Isogeny ((W ⁄ K) ⁄ Ω).toAffine ((V j) ⁄ Ω).toAffine := (ψ j).map (algebraMap K Ω)
  have hker (m : ℕ) : ((ψ m).map (algebraMap K Ω)).ker =
      ((Φ m).map (AddEquiv.cast (M := fun C : WeierstrassCurve Ω ↦ C.toAffine.Point)
        (baseChange_eq_baseChange_intermediate W K)).toAddMonoidHom).map
        (Affine.Point.equivBaseChangeSelf ((W ⁄ K) ⁄ Ω)).toAddMonoidHom := by
    rw [ker_eq_map_ker_toPointHom, ← hψ_ker m]
    congr 1; ext P
    rw [AddMonoidHom.mem_ker, Hom.mem_ker_pointMapHom_iff, Hom.pointMap_ofIsogeny_eq_toPointHom]
  obtain ⟨θ, hθ_comp, -⟩ :=
    (Isogeny.existsUnique_comp_eq_iff_ker_le (φ := φi) (Isogeny.card_ker_eq_degree φi) φj).mpr
      (by rw [show φi.ker = _ from hker i, show φj.ker = _ from hker j]
          exact AddSubgroup.map_mono (AddSubgroup.map_mono hΦ_le))
  let θ' : Isogeny ((V i) ⁄ Ω).toAffine ((V i) ⁄ Ω).toAffine := αinv.comp θ
  have hθ_deg : θ.degree = q ^ (j - i) := by
    have hi : φi.degree = q ^ (i + 1) :=
      (TauCeti.Isogeny.degree_map (ψ i) (algebraMap K Ω)).trans ((hψ_deg i).trans (hΦ_card i))
    have hj' : φj.degree = q ^ (j + 1) :=
      (TauCeti.Isogeny.degree_map (ψ j) (algebraMap K Ω)).trans ((hψ_deg j).trans (hΦ_card j))
    have h1 : q ^ (j + 1) = θ.degree * q ^ (i + 1) := by
      have hd := (congrArg Isogeny.degree hθ_comp).symm.trans (Isogeny.degree_comp θ φi)
      rwa [hi, hj'] at hd
    have hpow : q ^ (i + 1) * q ^ (j - i) = q ^ (i + 1) * θ.degree := by
      rw [← pow_add, show i + 1 + (j - i) = j + 1 by omega, h1, mul_comm]
    exact (mul_left_cancel₀ (pow_ne_zero (i + 1) hq.out.ne_zero) hpow).symm
  have hθ'_not_int : Hom.ofIsogeny θ' ∉
      Set.range ((↑) : ℤ → Hom ((V i) ⁄ Ω).toAffine ((V i) ⁄ Ω).toAffine) := by
    rintro ⟨k, hk⟩
    have hdeg_k : k.natAbs ^ 2 = q ^ (j - i) := by
      have h1 := congrArg Hom.degree hk
      rw [show ((k : ℤ) : Hom ((V i) ⁄ Ω).toAffine ((V i) ⁄ Ω).toAffine) = k • Hom.id _ by simp,
        Hom.degree_zsmul, Hom.degree_id, mul_one, Hom.degree_ofIsogeny, Isogeny.degree_comp,
        degree_variableChangeIsogeny, one_mul, hθ_deg] at h1
      exact h1
    obtain ⟨m, hm⟩ := Int.natCast_dvd.mpr <|
      hq.out.dvd_of_dvd_pow (hdeg_k ▸ dvd_pow_self q (by omega : j - i ≠ 0))
    have hsub_ker : AddSubgroup.torsionBy ((V i) ⁄ Ω).toAffine.Point (q : ℤ) ≤
        (Hom.ofIsogeny θ).pointMapHom.ker := by
      intro Q hQ
      change (q : ℤ) • Q = 0 at hQ
      rw [Hom.mem_ker_pointMapHom_iff]
      have hθ'_Q : (Hom.ofIsogeny θ').pointMap Q = 0 := by
        have hk_eq : ((k : ℤ) : Hom ((V i) ⁄ Ω).toAffine ((V i) ⁄ Ω).toAffine) =
            m • ((q : ℤ) • Hom.id ((V i) ⁄ Ω).toAffine) := by
          rw [show ((k : ℤ) : Hom ((V i) ⁄ Ω).toAffine ((V i) ⁄ Ω).toAffine) =
              k • Hom.id _ by simp, hm, mul_comm (q : ℤ) m, mul_zsmul]
        rw [← hk, hk_eq, Hom.zsmul_pointMap, Hom.zsmul_pointMap, Hom.id_pointMap, hQ, smul_zero]
      have hcomp_id : α.comp θ' = θ := by
        have hCinv2 : (C⁻¹)⁻¹ • ((V i) ⁄ Ω).toAffine = ((V j) ⁄ Ω).toAffine := by rwa [inv_inv]
        have hα_id : α.comp αinv = Isogeny.id _ := by
          dsimp only [α, αinv]
          rw [show variableChangeIsogeny C hC' = variableChangeIsogeny (C⁻¹)⁻¹ hCinv2 by
              congr 1; exact (inv_inv C).symm]
          exact variableChangeIsogeny_inv_comp (W₁ := ((V j) ⁄ Ω).toAffine)
            (W₂ := ((V i) ⁄ Ω).toAffine) (C := C⁻¹) hCinv hCinv2
        rw [← Isogeny.comp_assoc, hα_id, Isogeny.id_comp]
      rw [← hcomp_id, ← Hom.ofIsogeny_comp_ofIsogeny, Hom.comp_pointMap, hθ'_Q, Hom.pointMap_zero]
    have : IsAddCyclic (Hom.ofIsogeny φj).pointMapHom.ker := by
      change IsAddCyclic (Hom.ofIsogeny ((ψ j).map (algebraMap K Ω))).pointMapHom.ker
      rw [hψ_ker j]
      let e_j := (Φ j).equivMapOfInjective (AddEquiv.cast (M := fun C : WeierstrassCurve Ω ↦ C.toAffine.Point)
        (baseChange_eq_baseChange_intermediate W K)).toAddMonoidHom
        (AddEquiv.cast (M := fun C : WeierstrassCurve Ω ↦ C.toAffine.Point)
          (baseChange_eq_baseChange_intermediate W K)).injective
      exact isAddCyclic_of_surjective e_j.toAddMonoidHom e_j.surjective
    have : IsAddCyclic (Hom.ofIsogeny θ).pointMapHom.ker :=
      isAddCyclic_torsionBy_image_ker φi φj θ hθ_comp.symm
    let H := (Hom.ofIsogeny θ).pointMapHom.ker
    have : Finite H := (Hom.ofIsogeny θ).finite_ker_pointMapHom (Hom.ofIsogeny_ne_zero θ)
    have hle_cyc : Nat.card (AddSubgroup.torsionBy ((V i) ⁄ Ω).toAffine.Point (q : ℤ)) ≤ q :=
      (Nat.card_le_card_of_injective
        (fun ⟨Q, hQ⟩ ↦ (⟨⟨Q, hsub_ker hQ⟩, Subtype.ext hQ⟩ : AddSubgroup.torsionBy H (q : ℤ)))
        (fun _ _ h ↦ Subtype.ext (congrArg (fun x : AddSubgroup.torsionBy H (q : ℤ) ↦ x.1.1) h))).trans
        (natCard_torsionBy_le_of_isAddCyclic hq.out.pos)
    have hcard_q2 : Nat.card (AddSubgroup.torsionBy ((V i) ⁄ Ω).toAffine.Point (q : ℤ)) = q ^ 2 :=
      ((V i) ⁄ Ω).natCard_torsionBy (n := (q : ℤ)) (by exact_mod_cast hq.out.ne_zero) |>.trans (by simp)
    have hq_ge3 : 3 ≤ q := by have := hq.out.two_le; omega
    nlinarith
  let φiH : Hom ((W ⁄ K) ⁄ Ω).toAffine ((V i) ⁄ Ω).toAffine := Hom.ofIsogeny φi
  let g_K : Hom ((W ⁄ K) ⁄ Ω).toAffine ((W ⁄ K) ⁄ Ω).toAffine :=
    φiH.dual.comp ((Hom.ofIsogeny θ').comp φiH)
  have hg_not : g_K ∉ Set.range ((↑) : ℤ → Hom ((W ⁄ K) ⁄ Ω).toAffine ((W ⁄ K) ⁄ Ω).toAffine) := by
    rintro ⟨m, hm⟩
    have hmult : φiH.comp g_K = ((φiH.degree : ℤ) • Hom.ofIsogeny θ').comp φiH := by
      rw [show g_K = φiH.dual.comp ((Hom.ofIsogeny θ').comp φiH) from rfl,
        ← Hom.comp_assoc, Hom.comp_dual_self, ← natCast_zsmul, Hom.zsmul_comp, Hom.id_comp,
        Hom.zsmul_comp]
    have hm_comp : ((φiH.degree : ℤ) • Hom.ofIsogeny θ').comp φiH =
        ((m : ℤ) : Hom ((V i) ⁄ Ω).toAffine ((V i) ⁄ Ω).toAffine).comp φiH := by
      rw [← hmult, ← hm, show ((m : ℤ) : Hom ((W ⁄ K) ⁄ Ω).toAffine ((W ⁄ K) ⁄ Ω).toAffine) =
          m • Hom.id _ by simp,
        show ((m : ℤ) : Hom ((V i) ⁄ Ω).toAffine ((V i) ⁄ Ω).toAffine) = m • Hom.id _ by simp,
        Hom.comp_zsmul, Hom.zsmul_comp, Hom.comp_id, Hom.id_comp]
    have hsmul_eq : (φiH.degree : ℤ) • Hom.ofIsogeny θ' = (m : ℤ) :=
      sub_eq_zero.mp ((Hom.comp_eq_zero_iff.mp (by rw [Hom.sub_comp, hm_comp, sub_self])).resolve_right
        (Hom.ofIsogeny_ne_zero φi))
    have hdeg_nz : (φiH.degree : ℤ) ≠ 0 :=
      Int.natCast_ne_zero.mpr (by rw [Hom.degree_ofIsogeny]; exact φi.degree_ne_zero)
    exact hθ'_not_int (TauCeti.Isogeny.Hom.mem_range_of_zsmul_mem_range (R := ℤ)
      (ι := Int.castRingHom (Hom ((V i) ⁄ Ω).toAffine ((V i) ⁄ Ω).toAffine))
      (f := Hom.ofIsogeny θ') Int.cast_injective hdeg_nz ⟨m, hsmul_eq.symm⟩)
  exact not_hasGeometricCM_of_baseChange_end W hncm K g_K hg_not

end IntegralJExclusions

end Kummer.Serre
