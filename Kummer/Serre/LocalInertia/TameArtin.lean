/-
Copyright (c) 2026 Kummer Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Kummer.Serre.LocalInertia.GoodPrime
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.FiniteExtension
public import TauCeti.NumberTheory.LocalField.NormResidueSymbol.Basic
public import TauCeti.NumberTheory.LocalField.NormResidueSymbol.Steinberg
public import TauCeti.NumberTheory.LocalField.NormResidueSymbol.Tame
public import TauCeti.NumberTheory.LocalField.Unramified.Inertia.Extension

import TauCeti.NumberTheory.LocalField.RamificationIndex
import TauCeti.NumberTheory.LocalField.TotallyRamified

/-!
# Tame local Artin–inertia compatibility (Serre §1.11)

Establishes the compatibility between the local Artin map on units (`TauCeti.ClassFieldTheory.artinMap`)
and the local Galois representation `localGalRepGL` at good odd primes:
* `Kummer.Serre.ordinary_inertia_artinMap_unit`: in the ordinary case, `Art_{ℚ_p}(u)` (for `u ∈ ℤ_pˣ`)
  maps into the Borel inertia subgroup with diagonal `(u⁻¹ mod p, 1)`.
* `Kummer.Serre.supersingular_inertia_artinMap_unit`: in the supersingular case (`p ≥ 3`), for
  `K₂ = ℚ_p^{ur,2}` and `u ∈ 𝒪[K₂]ˣ`, extending `Art_{K₂}(u)` to `G_{ℚ_p}` lands in inertia and
  acts via `φ ((residue 𝒪[K₂] u)⁻¹)` in the non-split Cartan model `φ : 𝓀[K₂] →+* M₂(𝔽_p)`.
-/

public section

noncomputable section

namespace Kummer.Serre

open WeierstrassCurve IntermediateField ValuativeRel IsLocalRing IsDedekindDomain
open scoped Classical Pointwise

section OrdinaryArtin

/-- **Ordinary local Artin–inertia compatibility (Serre §1.11)**:
At a good ordinary prime `p` of `W / ℚ`, any lift `σ ∈ G_{ℚ_p}` of `artinMap ℚ_[p] u` (`u ∈ ℤ_[p]ˣ`)
lies in inertia and acts in an adapted basis as upper-triangular `(u⁻¹ mod p, 1)`. -/
theorem ordinary_inertia_artinMap_unit (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (p : ℕ) [hp : Fact p.Prime] (ι : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure ℚ_[p])
    (hord : ((W.baseChange ℚ_[p]).minimal 𝒪[ℚ_[p]]).HasGoodOrdinaryReduction 𝒪[ℚ_[p]] p)
    (b : Module.Basis (Fin 2) (ZMod p)
      (AddSubgroup.torsionBy (W ⁄ (AlgebraicClosure ℚ)).toAffine.Point (p : ℤ))) :
    ∃ g : GL (Fin 2) (ZMod p),
      ∀ (u : ℤ_[p]ˣ) (σ : Field.absoluteGaloisGroup ℚ_[p]),
        (σ : Field.absoluteGaloisGroupAbelianization ℚ_[p]) =
          TauCeti.ClassFieldTheory.artinMap ℚ_[p]
            (Units.map (algebraMap ℤ_[p] ℚ_[p]).toMonoidHom u) →
        σ ∈ TauCeti.inertiaSubgroup ℚ_[p] ∧
        (g * localGalRepGL W p b ι σ * g⁻¹).val 1 0 = 0 ∧
        (g * localGalRepGL W p b ι σ * g⁻¹).val 1 1 = 1 ∧
        (g * localGalRepGL W p b ι σ * g⁻¹).val 0 0 = PadicInt.toZMod ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) := by
  obtain ⟨g, hg⟩ := ordinary_inertia_upper_triangular W p ι hord b
  refine ⟨g, fun u σ hσ ↦ ?_⟩
  have hσ_in : σ ∈ TauCeti.inertiaSubgroup ℚ_[p] :=
    TauCeti.ClassFieldTheory.mem_inertiaSubgroup_of_mk_eq_artinMap ℚ_[p] _
      (TauCeti.Padic.valuation_eq_one_of_coe_eq (u := u) rfl) σ hσ
  obtain ⟨h10, h11, h00⟩ := hg σ hσ_in
  exact ⟨hσ_in, h10, h11, by rw [h00, TauCeti.ClassFieldTheory.localCyclotomicCharacter_artinMap_padic p u σ hσ]⟩

end OrdinaryArtin

section Unramified2Helpers

/-- The canonical embedding `unramifiedExtension ℚ_[p] (AlgebraicClosure ℚ_[p]) 2 →ₐ[ℚ_[p]] SeparableClosure ℚ_[p]`. -/
@[expose]
def unramified2SeparableEmbedding (p : ℕ) [Fact p.Prime] :
    TauCeti.unramifiedExtension ℚ_[p] (AlgebraicClosure ℚ_[p]) 2 →ₐ[ℚ_[p]]
      SeparableClosure ℚ_[p] where
  toFun x := ⟨x.1, Algebra.IsSeparable.isSeparable ℚ_[p] x.1⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

private lemma hasEnoughRootsOfUnity_unramified2 (p : ℕ) [hp : Fact p.Prime] :
    HasEnoughRootsOfUnity
      (TauCeti.unramifiedExtension ℚ_[p] (AlgebraicClosure ℚ_[p]) 2) (p ^ 2 - 1) := by
  let K₂ := TauCeti.unramifiedExtension ℚ_[p] (AlgebraicClosure ℚ_[p]) 2
  obtain ⟨ζ₂, hζ₂⟩ := TauCeti.exists_isPrimitiveRoot_natCard_pow_sub_one
    (K := ℚ_[p]) (Ω := AlgebraicClosure ℚ_[p]) (f := 2) (by decide)
  have hζ₂' : IsPrimitiveRoot ζ₂ (p ^ 2 - 1) := by
    simpa [_root_.Padic.natCard_residueField] using hζ₂
  have hζ₂_mem : ζ₂ ∈ K₂ := by
    dsimp only [K₂]
    rw [TauCeti.unramifiedExtension_eq_adjoin_simple (by decide) hζ₂]
    exact IntermediateField.mem_adjoin_simple_self ℚ_[p] ζ₂
  have hζ₂_K₂ : IsPrimitiveRoot (⟨ζ₂, hζ₂_mem⟩ : K₂) (p ^ 2 - 1) :=
    (IsPrimitiveRoot.iff_def _ _).mpr
      ⟨Subtype.ext (by simpa using hζ₂'.pow_eq_one),
        fun l hl ↦ hζ₂'.dvd_of_pow_eq_one l (by simpa using congrArg Subtype.val hl)⟩
  have : NeZero (p ^ 2 - 1) := ⟨Nat.sub_ne_zero_of_lt (Nat.one_lt_pow two_ne_zero hp.out.one_lt)⟩
  exact ⟨⟨⟨ζ₂, hζ₂_mem⟩, hζ₂_K₂⟩, inferInstance⟩

private lemma supersingular_inertia_nrs_eq (p : ℕ) [hp : Fact p.Prime]
    [ValuativeRel (TauCeti.unramifiedExtension ℚ_[p] (AlgebraicClosure ℚ_[p]) 2)]
    [TopologicalSpace (TauCeti.unramifiedExtension ℚ_[p] (AlgebraicClosure ℚ_[p]) 2)]
    [IsNonarchimedeanLocalField (TauCeti.unramifiedExtension ℚ_[p] (AlgebraicClosure ℚ_[p]) 2)]
    [ValuativeExtension ℚ_[p] (TauCeti.unramifiedExtension ℚ_[p] (AlgebraicClosure ℚ_[p]) 2)]
    [NeZero (p ^ 2 - 1)]
    [HasEnoughRootsOfUnity (TauCeti.unramifiedExtension ℚ_[p] (AlgebraicClosure ℚ_[p]) 2) (p ^ 2 - 1)]
    (hcard_K2 : Nat.card 𝓀[↥(TauCeti.unramifiedExtension ℚ_[p] (AlgebraicClosure ℚ_[p]) 2)] = p ^ 2)
    (hp_ndvd_K2 : ¬ ringChar 𝓀[↥(TauCeti.unramifiedExtension ℚ_[p] (AlgebraicClosure ℚ_[p]) 2)] ∣ (p ^ 2 - 1))
    (hcop : (p ^ 2 - 1).Coprime (ringChar 𝓀[ℚ_[p]]))
    (u : (TauCeti.unramifiedExtension ℚ_[p] (AlgebraicClosure ℚ_[p]) 2)ˣ)
    (hu : u ∈ TauCeti.unitFiltration (TauCeti.unramifiedExtension ℚ_[p] (AlgebraicClosure ℚ_[p]) 2) 0)
    (τ : Field.absoluteGaloisGroup (TauCeti.unramifiedExtension ℚ_[p] (AlgebraicClosure ℚ_[p]) 2))
    (hτ : (τ : Field.absoluteGaloisGroupAbelianization
      (TauCeti.unramifiedExtension ℚ_[p] (AlgebraicClosure ℚ_[p]) 2)) =
        TauCeti.ClassFieldTheory.artinMap _ u) :
    let K₂ := TauCeti.unramifiedExtension ℚ_[p] (AlgebraicClosure ℚ_[p]) 2
    let σ := TauCeti.absoluteGaloisGroupExtend ℚ_[p] K₂ (unramified2SeparableEmbedding p) τ
    ∃ (hσ_inert : σ ∈ TauCeti.inertiaSubgroup ℚ_[p]) (z : 𝒪[K₂]),
      ((z : K₂) : AlgebraicClosure ℚ_[p]) =
        ((TauCeti.inertiaKummerCharacter ℚ_[p] (p ^ 2 - 1) hcop
          (Units.mk0 (p : ℚ_[p]) (Nat.cast_ne_zero.mpr hp.out.ne_zero)) ⟨σ, hσ_inert⟩ :
          (AlgebraicClosure ℚ_[p])ˣ) : AlgebraicClosure ℚ_[p]) ∧
      ∀ hmem : (u⁻¹ : K₂ˣ).1 ∈ 𝒪[K₂],
        residue 𝒪[K₂] z = residue 𝒪[K₂] ⟨(u⁻¹ : K₂ˣ).1, hmem⟩ := by
  let K₂ := TauCeti.unramifiedExtension ℚ_[p] (AlgebraicClosure ℚ_[p]) 2
  let κ := unramified2SeparableEmbedding p
  have : FiniteDimensional ℚ_[p] K₂ := TauCeti.finiteDimensional_unramifiedExtension ℚ_[p] _ 2
  have : TauCeti.IsUnramified ℚ_[p] K₂ := TauCeti.isUnramified_unramifiedExtension
  have hp2 : 2 ≤ p ^ 2 := by nlinarith [hp.out.two_le]
  let σ := TauCeti.absoluteGaloisGroupExtend ℚ_[p] K₂ κ τ
  have hσ_inert : σ ∈ TauCeti.inertiaSubgroup ℚ_[p] :=
    (TauCeti.absoluteGaloisGroupExtend_mem_inertiaSubgroup_iff κ).mpr
      (TauCeti.ClassFieldTheory.mem_inertiaSubgroup_of_mk_eq_artinMap K₂ u
        ((TauCeti.mem_unitFiltration_zero u).1 hu) τ hτ)
  let π_p : ℚ_[p]ˣ := Units.mk0 (p : ℚ_[p]) (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  let π_K2 : K₂ˣ := Units.map (algebraMap ℚ_[p] K₂ : ℚ_[p] →* K₂) π_p
  have hπ_K2_add : (TauCeti.normalizedValuation K₂ π_K2).toAdd = 1 := by
    rw [TauCeti.normalizedValuation_algebraMap, TauCeti.IsUnramified.ramificationIndex_eq_one,
      pow_one, (TauCeti.isUniformizer_def π_p).mp (TauCeti.Padic.isUniformizer_natCast_self p),
      toAdd_ofAdd]
  let nrs := TauCeti.normResidueSymbol K₂ (p ^ 2 - 1) u π_K2
  have hcong : ((TauCeti.normResidueSymbol K₂ (p ^ 2 - 1) π_K2 u : K₂ˣ) * u⁻¹) ∈
      TauCeti.unitFiltration K₂ 1 := by
    have h := TauCeti.normResidueSymbol_mul_inv_zpow_mem_unitFiltration_one
      (K := K₂) (n := p ^ 2 - 1) hp_ndvd_K2 π_K2 hu
    rwa [hπ_K2_add, hcard_K2, Nat.div_self (by omega), Nat.cast_one, mul_one, zpow_one] at h
  have hcong_inv : ((nrs : K₂ˣ) * (u⁻¹)⁻¹) ∈ TauCeti.unitFiltration K₂ 1 := by
    dsimp only [nrs]
    rw [TauCeti.normResidueSymbol_swap π_K2 u, InvMemClass.coe_inv]
    simpa [inv_mul_cancel_comm, div_eq_mul_inv, mul_comm] using inv_mem hcong
  have hz_pow : ((nrs : K₂ˣ) : K₂) ^ (p ^ 2 - 1) = 1 :=
    congrArg Units.val ((mem_rootsOfUnity (p ^ 2 - 1) _).mp nrs.2)
  have hz_mem_O : ((nrs : K₂ˣ) : K₂) ∈ 𝒪[K₂] := by
    rw [Valuation.mem_integer_iff]
    exact (pow_le_one_iff_of_nonneg (zero_le (a := ValuativeRel.valuation K₂ _))
      (by omega : p ^ 2 - 1 ≠ 0)).mp (by rw [← map_pow, hz_pow, map_one])
  let z : 𝒪[K₂] := ⟨((nrs : K₂ˣ) : K₂), hz_mem_O⟩
  obtain ⟨β_alg, hβ_alg⟩ := IsAlgClosed.exists_pow_nat_eq
    (algebraMap K₂ (AlgebraicClosure K₂) (π_K2 : K₂)) (by omega : 0 < p ^ 2 - 1)
  let β_s : SeparableClosure K₂ := ⟨β_alg, Algebra.IsSeparable.isSeparable K₂ β_alg⟩
  have hβ_s : β_s ^ (p ^ 2 - 1) = algebraMap K₂ (SeparableClosure K₂) (π_K2 : K₂) :=
    Subtype.ext (by rw [SubmonoidClass.coe_pow]; exact hβ_alg)
  let e := TauCeti.separableClosureRingEquiv ℚ_[p] K₂ κ
  let α : AlgebraicClosure ℚ_[p] := ((e β_s : SeparableClosure ℚ_[p]) : AlgebraicClosure ℚ_[p])
  have hα_pow : α ^ (p ^ 2 - 1) = algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p]) (π_p : ℚ_[p]) := by
    change ((e β_s ^ (p ^ 2 - 1) : SeparableClosure ℚ_[p]) : AlgebraicClosure ℚ_[p]) = _
    rw [← map_pow, hβ_s, TauCeti.separableClosureRingEquiv_algebraMap]
    rfl
  have hα_ne0 : α ≠ 0 := fun h0 ↦ by
    have h0' : α ^ (p ^ 2 - 1) = 0 := by rw [h0, zero_pow (by omega)]
    rw [hα_pow] at h0'
    exact π_p.ne_zero ((algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p])).injective
      (h0'.trans (map_zero _).symm))
  have hτβ_s : TauCeti.absoluteGaloisGroupRestrictEquiv K₂ τ β_s =
      algebraMap K₂ (SeparableClosure K₂) ((nrs : K₂ˣ) : K₂) * β_s := by
    rw [← Subtype.coe_inj, TauCeti.coe_absoluteGaloisGroupRestrictEquiv_apply K₂ τ β_s,
      MulMemClass.coe_mul]
    exact TauCeti.normResidueSymbol_spec u π_K2 τ hτ hβ_alg
  have hσα : DFunLike.coe (F := AlgebraicClosure ℚ_[p] ≃ₐ[ℚ_[p]] AlgebraicClosure ℚ_[p]) σ α =
      ((z : K₂) : AlgebraicClosure ℚ_[p]) * α := by
    calc DFunLike.coe (F := AlgebraicClosure ℚ_[p] ≃ₐ[ℚ_[p]] AlgebraicClosure ℚ_[p]) σ α
        = ((TauCeti.absoluteGaloisGroupRestrictEquiv ℚ_[p] σ (e β_s) : SeparableClosure ℚ_[p]) :
            AlgebraicClosure ℚ_[p]) :=
          (TauCeti.coe_absoluteGaloisGroupRestrictEquiv_apply ℚ_[p] σ (e β_s)).symm
      _ = ((e (TauCeti.absoluteGaloisGroupRestrictEquiv K₂ τ β_s) : SeparableClosure ℚ_[p]) :
            AlgebraicClosure ℚ_[p]) :=
          congrArg Subtype.val
            (TauCeti.absoluteGaloisGroupExtend_apply_separableClosureRingEquiv ℚ_[p] K₂ κ τ β_s)
      _ = ((z : K₂) : AlgebraicClosure ℚ_[p]) * α := by
          rw [hτβ_s, map_mul, TauCeti.separableClosureRingEquiv_algebraMap]; rfl
  have hz_eq : ((z : K₂) : AlgebraicClosure ℚ_[p]) =
      ((TauCeti.inertiaKummerCharacter ℚ_[p] (p ^ 2 - 1) hcop π_p ⟨σ, hσ_inert⟩ :
        (AlgebraicClosure ℚ_[p])ˣ) : AlgebraicClosure ℚ_[p]) := by
    rw [TauCeti.coe_inertiaKummerCharacter_apply hσ_inert hα_pow, hσα, mul_div_cancel_right₀ _ hα_ne0]
  refine ⟨hσ_inert, z, hz_eq, fun hmem ↦ ?_⟩
  let uinv_O : 𝒪[K₂] := ⟨(u⁻¹ : K₂ˣ).1, hmem⟩
  let u_O : 𝒪[K₂] := ⟨u.1, (Valuation.mem_integer_iff _ _).mpr ((TauCeti.mem_unitFiltration_zero u).1 hu).le⟩
  have hz_unit : IsUnit z := isUnit_iff_exists_inv.mpr ⟨z ^ (p ^ 2 - 2), by
    rw [← pow_succ', show p ^ 2 - 2 + 1 = p ^ 2 - 1 by omega]
    exact Subtype.ext hz_pow⟩
  have hu_unit : IsUnit u_O := ⟨⟨u_O, uinv_O, Subtype.ext u.mul_inv, Subtype.ext u.inv_mul⟩, rfl⟩
  let zu_unit : 𝒪[K₂]ˣ := hz_unit.unit * hu_unit.unit
  have hzu_eq : Units.map (Subring.subtype 𝒪[K₂] : 𝒪[K₂] →* K₂) zu_unit =
      (nrs : K₂ˣ) * (u⁻¹)⁻¹ := Units.ext (by simp [zu_unit, z, u_O])
  have hzu_mul : residue 𝒪[K₂] z * residue 𝒪[K₂] u_O = 1 := by
    simpa [zu_unit, map_mul] using
      (TauCeti.mem_unitFiltration_one_iff_residue_eq_one zu_unit).mp (hzu_eq ▸ hcong_inv)
  have hu_mul : residue 𝒪[K₂] uinv_O * residue 𝒪[K₂] u_O = 1 := by
    rw [← map_mul, show uinv_O * u_O = 1 from Subtype.ext u.inv_mul, map_one]
  have hu_res_ne0 : residue 𝒪[K₂] u_O ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero] at hu_mul; exact zero_ne_one hu_mul
  exact mul_right_cancel₀ hu_res_ne0 (hzu_mul.trans hu_mul.symm)

end Unramified2Helpers

section SupersingularArtin

/-- **Supersingular local Artin–inertia compatibility (Serre §1.11)**:
At a good supersingular prime `p ≥ 3` of `W / ℚ`, let `K₂` be the quadratic unramified extension
of `ℚ_[p]` inside `AlgebraicClosure ℚ_[p]` and `κ := unramified2SeparableEmbedding p`.
For every unit `u ∈ unitFiltration K₂ 0` and every `τ ∈ G_{K₂}` lifting `artinMap K₂ u`,
the extended automorphism `σ := absoluteGaloisGroupExtend ℚ_[p] K₂ κ τ ∈ I_{ℚ_p}` maps under
the conjugated mod-`p` representation to `φ ((residue 𝒪[K₂] u_int)⁻¹)`. -/
theorem supersingular_inertia_artinMap_unit (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (p : ℕ) [hp : Fact p.Prime] (hp3 : 3 ≤ p)
    (d : ZMod p) (hd : ¬ IsSquare d)
    (ι : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure ℚ_[p])
    (hss : ((W.baseChange ℚ_[p]).minimal 𝒪[ℚ_[p]]).HasGoodSupersingularReduction 𝒪[ℚ_[p]] p)
    (b : Module.Basis (Fin 2) (ZMod p)
      (AddSubgroup.torsionBy (W ⁄ (AlgebraicClosure ℚ)).toAffine.Point (p : ℤ)))
    [ValuativeRel (TauCeti.unramifiedExtension ℚ_[p] (AlgebraicClosure ℚ_[p]) 2)]
    [TopologicalSpace (TauCeti.unramifiedExtension ℚ_[p] (AlgebraicClosure ℚ_[p]) 2)]
    [IsNonarchimedeanLocalField (TauCeti.unramifiedExtension ℚ_[p] (AlgebraicClosure ℚ_[p]) 2)]
    [ValuativeExtension ℚ_[p] (TauCeti.unramifiedExtension ℚ_[p] (AlgebraicClosure ℚ_[p]) 2)] :
    let K₂ := TauCeti.unramifiedExtension ℚ_[p] (AlgebraicClosure ℚ_[p]) 2
    ∃ (g : GL (Fin 2) (ZMod p)) (φ : 𝓀[K₂] →+* Matrix (Fin 2) (Fin 2) (ZMod p)),
      Function.Injective φ ∧
      (∀ u : 𝓀[K₂]ˣ, ∃ M ∈ nonSplitCartan p d hd, M.val = φ u.1) ∧
      (∀ M ∈ nonSplitCartan p d hd, ∃ u : 𝓀[K₂]ˣ, M.val = φ u.1) ∧
      (∀ (u : K₂ˣ), u ∈ TauCeti.unitFiltration K₂ 0 →
        ∀ (τ : Field.absoluteGaloisGroup K₂),
        (τ : Field.absoluteGaloisGroupAbelianization K₂) = TauCeti.ClassFieldTheory.artinMap K₂ u →
        let σ := TauCeti.absoluteGaloisGroupExtend ℚ_[p] K₂ (unramified2SeparableEmbedding p) τ
        σ ∈ TauCeti.inertiaSubgroup ℚ_[p] ∧
        g * localGalRepGL W p b ι σ * g⁻¹ ∈ nonSplitCartan p d hd ∧
        ∀ hmem : (u⁻¹ : K₂ˣ).1 ∈ 𝒪[K₂],
          (g * localGalRepGL W p b ι σ * g⁻¹).val = φ (residue 𝒪[K₂] ⟨(u⁻¹ : K₂ˣ).1, hmem⟩)) := by
  let K₂ := TauCeti.unramifiedExtension ℚ_[p] (AlgebraicClosure ℚ_[p]) 2
  have hcard_K2 : Nat.card 𝓀[K₂] = p ^ 2 := natCard_residueField_unramified2 p
  have : CharP 𝓀[ℚ_[p]] p := charP_residueField_of_valuativeExtension ℚ_[p]
  have : CharP 𝓀[K₂] p := charP_residueField_of_valuativeExtension K₂
  have hcop : (p ^ 2 - 1).Coprime (ringChar 𝓀[ℚ_[p]]) :=
    coprime_sq_sub_one_ringChar_padic p 𝓀[ℚ_[p]]
  have hp_ndvd_K2 : ¬ ringChar 𝓀[K₂] ∣ (p ^ 2 - 1) :=
    (Nat.Prime.coprime_iff_not_dvd (by rw [ringChar.eq 𝓀[K₂] p]; exact hp.out)).mp
      (coprime_sq_sub_one_ringChar_padic p 𝓀[K₂]).symm
  have : NeZero (p ^ 2 - 1) := ⟨Nat.sub_ne_zero_of_lt (Nat.one_lt_pow two_ne_zero hp.out.one_lt)⟩
  have : HasEnoughRootsOfUnity K₂ (p ^ 2 - 1) := hasEnoughRootsOfUnity_unramified2 p
  obtain ⟨g, φ, hφ_inj, hφ_units, hφ_surj, hchar⟩ :=
    supersingular_inertia_level2_char W p hp3 d hd ι hss b
  refine ⟨g, φ, hφ_inj, hφ_units, hφ_surj, fun u hu τ hτ ↦ ?_⟩
  obtain ⟨hσ_inert, z, hz_eq, hz_res⟩ :=
    supersingular_inertia_nrs_eq p hcard_K2 hp_ndvd_K2 hcop u hu τ hτ
  have hres := hchar _ hσ_inert z hcop hz_eq
  exact ⟨hσ_inert, hres.1, fun hmem ↦ by rw [hres.2, hz_res hmem]⟩

end SupersingularArtin

end Kummer.Serre
