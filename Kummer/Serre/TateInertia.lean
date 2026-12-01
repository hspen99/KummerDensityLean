/-
Copyright (c) 2026 Kummer Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Kummer contributors
-/
module

public import Kummer.Serre.Dickson
public import Kummer.Serre.LocalInertia

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Padics.Complex
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.VariableChange
import TauCeti.AlgebraicGeometry.EllipticCurve.QuadraticTwist.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.QuadraticTwist.Classification
import TauCeti.AlgebraicGeometry.EllipticCurve.TateCurve.JInvariant
import TauCeti.AlgebraicGeometry.EllipticCurve.TateCurve.Torsion.Galois
import TauCeti.NumberTheory.LocalField.RamificationIndex
import TauCeti.NumberTheory.Padics.AlgebraicClosure

/-!
# Tate Curve Inertia at Non-Integral `j`-Invariant Primes

Establishes the Galois inertia action on `W[ℓ]` at primes `p ∣ W.j.den` via the Tate curve `E_q`
with `j(E_q) = j(W)` in `ℚ_p` and quadratic twist classification:
* `Kummer.Serre.tate_inertia_quadratic_unipotent`: at `p ∣ W.j.den`, for `ℓ ≠ p` odd prime,
  every `σ ∈ I_{ℚ_p}` acts quadratically unipotently `(ρ(σ) - ε I)² = 0` for some `ε ∈ {±1}`,
  and if `ℓ ∤ v_p(j⁻¹)` then `I_{ℚ_p}` contains an element whose image in `GL₂(𝔽_ℓ)` has
  order `ℓ`.
* `Kummer.Serre.nonIntegral_j_sl2_or_borel`: if `W.j ∉ ℤ` (`W.j.den ≠ 1`), then for all
  sufficiently large primes `ℓ`, either `im(ρ_{W,ℓ}) = GL₂(𝔽_ℓ)` or `im(ρ_{W,ℓ})` is contained
  in a Borel subgroup.
-/

public section

noncomputable section

namespace Kummer.Serre

open WeierstrassCurve IntermediateField ValuativeRel IsLocalRing IsDedekindDomain
open scoped Classical Pointwise

/-! ### `p`-adic valuation of rational `j`-invariants and Tate parameters -/

section TatePadicJ
variable (p : ℕ) [hp : Fact p.Prime]

private lemma padic_norm_ratCast_of_dvd_den {r : ℚ} (hden : p ∣ r.den) :
    ‖(r : ℚ_[p])‖ = (p : ℝ) ^ (r.den.factorization p : ℤ) ∧ 1 < ‖(r : ℚ_[p])‖ := by
  have hncop_int : ¬ (p : ℤ) ∣ r.num := fun hd ↦ hp.out.not_dvd_one
    (r.reduced.symm ▸ Nat.dvd_gcd hden (Int.natCast_dvd.mp hd))
  have hnum_norm : ‖(r.num : ℚ_[p])‖ = 1 := le_antisymm (Padic.norm_int_le_one r.num)
    (not_lt.mp (Padic.norm_intCast_lt_one_iff.not.mpr hncop_int))
  let k := r.den.factorization p
  let m := r.den / p ^ k
  have hden_eq : p ^ k * m = r.den := Nat.mul_div_cancel' (Nat.ordProj_dvd r.den p)
  have hncop_m : ¬ p ∣ m := fun hm_dvd ↦ by
    have := (hp.out.pow_dvd_iff_le_factorization r.den_nz).mp
      (hden_eq ▸ pow_succ p k ▸ mul_dvd_mul_left (p ^ k) hm_dvd)
    omega
  have hm_norm : ‖((m : ℕ) : ℚ_[p])‖ = 1 := le_antisymm
    (by simpa using Padic.norm_int_le_one (p := p) (m : ℤ))
    (not_lt.mp (Padic.norm_natCast_lt_one_iff.not.mpr hncop_m))
  have hden_norm : ‖(r.den : ℚ_[p])‖ = (p : ℝ) ^ (-(k : ℤ)) := by
    rw [show (r.den : ℚ_[p]) = ((p ^ k : ℕ) : ℚ_[p]) * ((m : ℕ) : ℚ_[p]) from by exact_mod_cast hden_eq.symm,
      norm_mul, show ((p ^ k : ℕ) : ℚ_[p]) = (p : ℚ_[p]) ^ k by push_cast; rfl,
      Padic.norm_p_pow, hm_norm, mul_one]
  have hnorm : ‖(r : ℚ_[p])‖ = (p : ℝ) ^ (k : ℤ) := by
    rw [Rat.cast_def, norm_div, hnum_norm, hden_norm, one_div, ← zpow_neg, neg_neg]
  refine ⟨hnorm, ?_⟩
  rw [hnorm, zpow_natCast]
  exact one_lt_pow₀ (by exact_mod_cast hp.out.one_lt)
    (hp.out.factorization_pos_of_dvd r.den_nz hden).ne'

private lemma padic_norm_baseChange_j_gt_one (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (hden : p ∣ W.j.den) :
    1 < ‖(W.baseChange ℚ_[p]).j‖ ∧ (W.baseChange ℚ_[p]).j ≠ 0 ∧
      (W.baseChange ℚ_[p]).j ≠ 1728 := by
  have hj_eq : (W.baseChange ℚ_[p]).j = (W.j : ℚ_[p]) := by simp [WeierstrassCurve.baseChange, eq_ratCast]
  have hgt' : 1 < ‖(W.baseChange ℚ_[p]).j‖ := hj_eq ▸ (padic_norm_ratCast_of_dvd_den p hden).2
  refine ⟨hgt', fun h0 ↦ by simp [h0] at hgt'; linarith, fun h1728 ↦ ?_⟩
  have hle : ‖(1728 : ℚ_[p])‖ ≤ 1 := by simpa using Padic.norm_int_le_one (p := p) 1728
  linarith [h1728 ▸ hgt']

private lemma toAdd_normalizedValuation_tateParameter {j : ℚ} (hden : p ∣ j.den)
    (hj1 : 1 < ‖(j : ℚ_[p])‖) :
    (TauCeti.normalizedValuation ℚ_[p] (TauCeti.tateParameterOfJ (j : ℚ_[p]) hj1)).toAdd =
      (j.den.factorization p : ℤ) := by
  let q := TauCeti.tateParameterOfJ (j : ℚ_[p]) hj1
  have hnorm_q : ‖(q : ℚ_[p])‖ = (p : ℝ) ^ (-(j.den.factorization p : ℤ)) := by
    rw [TauCeti.norm_tateParameterOfJ, (padic_norm_ratCast_of_dvd_den p hden).1, zpow_neg, zpow_natCast]
  have hv_eq : -(q : ℚ_[p]).valuation = -(j.den.factorization p : ℤ) :=
    (zpow_right_strictMono₀ (by exact_mod_cast hp.out.one_lt : (1 : ℝ) < p)).injective
      ((Padic.norm_eq_zpow_neg_valuation q.ne_zero).symm.trans hnorm_q)
  rw [_root_.Padic.toAdd_normalizedValuation_eq_valuation]
  linarith

end TatePadicJ

/-! ### Normed and complete structures on finite subfields of `AlgebraicClosure ℚ_[p]` -/

private lemma coprime_ringChar_padic (p ℓ : ℕ) [hp : Fact p.Prime] [hℓ : Fact ℓ.Prime]
    (hℓp : ℓ ≠ p) : ℓ.Coprime (ringChar 𝓀[ℚ_[p]]) := by
  have : CharP 𝓀[ℚ_[p]] p := charP_residueField_of_valuativeExtension ℚ_[p]
  rw [ringChar.eq 𝓀[ℚ_[p]] p, hℓ.out.coprime_iff_not_dvd]
  exact fun hdvd ↦ hℓp ((Nat.prime_dvd_prime_iff_eq hℓ.out hp.out).mp hdvd)

private lemma ne_zero_of_pow_eq_algebraMap {p ℓ : ℕ} [Fact p.Prime] [hℓ : Fact ℓ.Prime] {q : ℚ_[p]ˣ}
    {u_alg : AlgebraicClosure ℚ_[p]}
    (hu_alg : u_alg ^ ℓ = algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p]) (q : ℚ_[p])) :
    u_alg ≠ 0 := fun h0 ↦ by
  have h0' : u_alg ^ ℓ = 0 := by rw [h0, zero_pow hℓ.out.ne_zero]
  exact q.ne_zero ((algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p])).injective
    (hu_alg ▸ h0' |>.trans (map_zero _).symm))

section TateLocal
variable (p ℓ : ℕ) [hp : Fact p.Prime] [hℓ : Fact ℓ.Prime]

private lemma tate_torsionCoords_finite (q : ℚ_[p]ˣ) (hq : ‖(q : ℚ_[p])‖ < 1) :
    {z : AlgebraicClosure ℚ_[p] |
      ∃ P : ((TauCeti.tateCurveAt q hq) ⁄ (AlgebraicClosure ℚ_[p])).toAffine.Point,
        (ℓ : ℤ) • P = 0 ∧
        (z = Affine.Point.xCoord P ∨ z = Affine.Point.yCoord P)}.Finite := by
  let Wbar := (TauCeti.tateCurveAt q hq) ⁄ (AlgebraicClosure ℚ_[p])
  obtain ⟨b⟩ := WeierstrassCurve.nonempty_basis_torsionBy Wbar ℓ (by simp [hℓ.out.ne_zero])
  have : Finite (AddSubgroup.torsionBy Wbar.toAffine.Point (ℓ : ℤ)) :=
    Finite.of_equiv (Fin 2 → ZMod ℓ) b.equivFun.symm.toEquiv
  refine (Set.finite_iUnion fun (P : AddSubgroup.torsionBy Wbar.toAffine.Point (ℓ : ℤ)) ↦
    Finset.finite_toSet ({Affine.Point.xCoord P.1, Affine.Point.yCoord P.1} :
      Finset (AlgebraicClosure ℚ_[p]))).subset ?_
  rintro z ⟨P, hP, hxy⟩
  refine Set.mem_iUnion.mpr ⟨⟨P, hP⟩, ?_⟩
  rcases hxy with rfl | rfl <;> simp

section TateAction
variable (hℓp : ℓ ≠ p) (q : ℚ_[p]ˣ) (hq : ‖(q : ℚ_[p])‖ < 1)
  (u_alg : AlgebraicClosure ℚ_[p])
  (hu_alg : u_alg ^ ℓ = algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p]) (q : ℚ_[p]))
  (σ : Field.absoluteGaloisGroup ℚ_[p]) (hσ : σ ∈ TauCeti.inertiaSubgroup ℚ_[p])
include hℓp hu_alg hσ

private lemma tate_finite_splitting_sq_eq_zero
    (L : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p]))
    [FiniteDimensional ℚ_[p] L] [Normal ℚ_[p] L]
    (hu_in_L : u_alg ∈ L)
    (htors_in_L : ∀ P : ((TauCeti.tateCurveAt q hq) ⁄ (AlgebraicClosure ℚ_[p])).toAffine.Point,
      (ℓ : ℤ) • P = 0 →
      ∀ z : AlgebraicClosure ℚ_[p],
        z = Affine.Point.xCoord P ∨ z = Affine.Point.yCoord P → z ∈ L) :
    let W_q := TauCeti.tateCurveAt q hq
    let T_σ := torsionLinearEquivOfAlgEquiv W_q ℓ (σ : AlgebraicClosure ℚ_[p] ≃ₐ[ℚ_[p]] AlgebraicClosure ℚ_[p])
    ((T_σ.toLinearMap - LinearMap.id) ^ 2 = 0) ∧
    (DFunLike.coe (F := AlgebraicClosure ℚ_[p] ≃ₐ[ℚ_[p]] AlgebraicClosure ℚ_[p]) σ u_alg ≠ u_alg →
      T_σ ≠ LinearEquiv.refl (ZMod ℓ) _) := by
  let W_q := TauCeti.tateCurveAt q hq
  let : NormedAlgebra ℚ_[p] L :=
    { algebraMap := algebraMap ℚ_[p] L
      commutes' := Algebra.commutes
      smul_def' := Algebra.smul_def
      norm_smul_le := fun a x ↦ by
        change ‖((a • x : L) : AlgebraicClosure ℚ_[p])‖ ≤ ‖a‖ * ‖(x : AlgebraicClosure ℚ_[p])‖
        rw [IntermediateField.coe_smul]
        exact norm_smul_le a (x : AlgebraicClosure ℚ_[p]) }
  have : IsUltrametricDist L := IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm
    fun x y ↦ IsUltrametricDist.norm_add_le_max (x : AlgebraicClosure ℚ_[p]) y
  have : CompleteSpace L := FiniteDimensional.completeSpace ℚ_[p] L
  let σ_L : L ≃ₐ[ℚ_[p]] L := AlgEquiv.restrictNormal σ L
  have hσ_cont : Continuous (σ_L : L →ₐ[ℚ_[p]] L) :=
    LinearMap.continuous_of_finiteDimensional σ_L.toLinearMap
  have hζ_fix : ∀ ζ : rootsOfUnity ℓ L, _root_.restrictRootsOfUnity σ_L.toAlgHom ℓ ζ = ζ := by
    intro ζ
    apply Subtype.ext; apply Units.ext; apply Subtype.ext
    have hpow : ((ζ : Lˣ) : AlgebraicClosure ℚ_[p]) ^ ℓ = 1 := by
      simpa using congrArg (L.val : L → AlgebraicClosure ℚ_[p])
        (congrArg Units.val ((mem_rootsOfUnity ℓ _).mp ζ.2))
    exact (AlgEquiv.restrictNormal_commutes σ L ((ζ : Lˣ) : L)).trans
      (TauCeti.apply_eq_self_of_mem_inertiaSubgroup_of_pow_eq_one hσ
        (coprime_ringChar_padic p ℓ hℓp) hpow)
  have hsq_L := TauCeti.torsionByMap_tateCurveAt_sub_id_sq_eq_zero q hq ℓ σ_L.toAlgHom hσ_cont hζ_fix
  let ι_L : L →ₐ[ℚ_[p]] AlgebraicClosure ℚ_[p] := L.val
  let mapPtsAdd : AddSubgroup.torsionBy (W_q ⁄ L).toAffine.Point (ℓ : ℤ) →+
      AddSubgroup.torsionBy (W_q ⁄ (AlgebraicClosure ℚ_[p])).toAffine.Point (ℓ : ℤ) :=
    { toFun := fun P ↦ ⟨Affine.Point.map ι_L P.1, by
        have hP2 : (ℓ : ℤ) • P.1 = 0 := P.2
        change (ℓ : ℤ) • Affine.Point.map ι_L P.1 = 0
        rw [← map_zsmul, hP2, map_zero]⟩
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun P Q ↦ Subtype.ext (map_add _ P.1 Q.1) }
  let mapPts : AddSubgroup.torsionBy (W_q ⁄ L).toAffine.Point (ℓ : ℤ) →ₗ[ZMod ℓ]
      AddSubgroup.torsionBy (W_q ⁄ (AlgebraicClosure ℚ_[p])).toAffine.Point (ℓ : ℤ) :=
    { __ := mapPtsAdd
      map_smul' := fun c P ↦ ZMod.map_smul mapPtsAdd c P }
  have hmapPts_surj : Function.Surjective mapPts := by
    intro P
    rcases hP : P.1 with _ | ⟨x, y, hns⟩
    · exact ⟨0, Subtype.ext (by simp [mapPts, ← Affine.Point.zero_def, hP])⟩
    · have hx_mem : x ∈ L := htors_in_L P.1 P.2 x (Or.inl (by simp [hP]))
      have hy_mem : y ∈ L := htors_in_L P.1 P.2 y (Or.inr (by simp [hP]))
      have hns_L : (W_q ⁄ L).toAffine.Nonsingular ⟨x, hx_mem⟩ ⟨y, hy_mem⟩ :=
        (W_q ⁄ L).toAffine.equation_iff_nonsingular.mp <| by
          rw [WeierstrassCurve.Affine.equation_iff]
          apply ι_L.injective
          simpa [WeierstrassCurve.baseChange, WeierstrassCurve.map, ι_L,
            WeierstrassCurve.Affine.equation_iff] using hns.1
      have hmem_L : .some ⟨x, hx_mem⟩ ⟨y, hy_mem⟩ hns_L ∈
          AddSubgroup.torsionBy (W_q ⁄ L).toAffine.Point (ℓ : ℤ) := by
        change (ℓ : ℤ) • (.some (⟨x, hx_mem⟩ : L) (⟨y, hy_mem⟩ : L) hns_L :
          (W_q ⁄ L).toAffine.Point) = 0
        apply Affine.Point.map_injective ι_L
        have hmap_eq : Affine.Point.map ι_L (.some ⟨x, hx_mem⟩ ⟨y, hy_mem⟩ hns_L) = P.1 := by
          change Affine.Point.some (ι_L ⟨x, hx_mem⟩) (ι_L ⟨y, hy_mem⟩) _ = P.1
          rw [hP]; rfl
        rw [map_zsmul, map_zero, hmap_eq]
        exact P.2
      exact ⟨⟨_, hmem_L⟩, Subtype.ext (by rw [hP]; rfl)⟩
  let σe : AlgebraicClosure ℚ_[p] ≃ₐ[ℚ_[p]] AlgebraicClosure ℚ_[p] := σ
  have hcomm : ∀ Q : AddSubgroup.torsionBy (W_q ⁄ L).toAffine.Point (ℓ : ℤ),
      torsionLinearEquivOfAlgEquiv W_q ℓ σe (mapPts Q) =
        mapPts (TauCeti.torsionByMap (ℓ : ℤ)
          (Affine.Point.map (W' := W_q.toAffine) σ_L.toAlgHom).toIntLinearMap Q) := by
    intro Q
    apply Subtype.ext
    rw [coe_torsionLinearEquivOfAlgEquiv_apply, show (mapPts Q).1 = Affine.Point.map ι_L Q.1 from rfl,
      show (mapPts _).1 = Affine.Point.map ι_L _ from rfl, TauCeti.coe_torsionByMap_apply]
    rcases Q.1 with _ | ⟨x, y, h⟩
    · simp [← Affine.Point.zero_def]
    · change Affine.Point.map σe.toAlgHom (Affine.Point.map ι_L (.some x y h)) =
        Affine.Point.map ι_L (Affine.Point.map σ_L.toAlgHom (.some x y h))
      simp only [Affine.Point.map_some, Affine.Point.some.injEq]
      exact ⟨(AlgEquiv.restrictNormal_commutes σ L x).symm,
        (AlgEquiv.restrictNormal_commutes σ L y).symm⟩
  constructor
  · apply LinearMap.ext; intro P
    obtain ⟨Q, rfl⟩ := hmapPts_surj P
    let gL : Module.End ℤ (AddSubgroup.torsionBy (W_q ⁄ L).toAffine.Point (ℓ : ℤ)) :=
      TauCeti.torsionByMap (ℓ : ℤ) (Affine.Point.map (W' := W_q.toAffine) σ_L.toAlgHom).toIntLinearMap
    have hQ0 : (gL - 1) ((gL - 1) Q) = 0 :=
      LinearMap.congr_fun (by simpa [Module.End.one_eq_id] using hsq_L) Q
    let T_σ : Module.End (ZMod ℓ)
        (AddSubgroup.torsionBy (W_q ⁄ (AlgebraicClosure ℚ_[p])).toAffine.Point (ℓ : ℤ)) :=
      (torsionLinearEquivOfAlgEquiv W_q ℓ σe).toLinearMap
    rw [pow_two]
    change T_σ (T_σ (mapPts Q) - mapPts Q) - (T_σ (mapPts Q) - mapPts Q) = 0
    rw [show T_σ (mapPts Q) = torsionLinearEquivOfAlgEquiv W_q ℓ σe (mapPts Q) from rfl,
      hcomm Q, ← map_sub mapPts,
      show T_σ (mapPts _) = torsionLinearEquivOfAlgEquiv W_q ℓ σe (mapPts _) from rfl,
      hcomm, ← map_sub mapPts]
    simpa [gL, Module.End.one_eq_id] using congrArg mapPts hQ0
  · intro hne heq1
    let u_L : Lˣ := Units.mk0 ⟨u_alg, hu_in_L⟩
      (fun h0 ↦ ne_zero_of_pow_eq_algebraMap hu_alg (congrArg Subtype.val h0))
    have hu_L_pow : u_L ^ ℓ = Units.map (algebraMap ℚ_[p] L : ℚ_[p] →* L) q :=
      Units.ext (Subtype.ext (by simpa [u_L] using hu_alg))
    let P_u := TauCeti.tateDivisionPoint q hq ℓ u_L hu_L_pow
    have hP_fix : mapPts (TauCeti.torsionByMap (ℓ : ℤ)
        (Affine.Point.map (W' := W_q.toAffine) σ_L.toAlgHom).toIntLinearMap P_u) = mapPts P_u := by
      rw [← hcomm]; exact congrArg (fun f ↦ f (mapPts P_u)) heq1
    have hP_L : TauCeti.torsionByMap (ℓ : ℤ)
        (Affine.Point.map (W' := W_q.toAffine) σ_L.toAlgHom).toIntLinearMap P_u = P_u :=
      Subtype.ext (Affine.Point.map_injective ι_L (Subtype.ext_iff.mp hP_fix))
    have hu_L_fix := (TauCeti.torsionByMap_tateDivisionPoint_eq_self_iff
      q hq ℓ σ_L.toAlgHom hσ_cont u_L hu_L_pow).mp hP_L
    exact hne <| (AlgEquiv.restrictNormal_commutes σ L ⟨u_alg, hu_in_L⟩).symm.trans <| by
      simpa [u_L] using congrArg (fun x : Lˣ ↦ ((x : L) : AlgebraicClosure ℚ_[p])) hu_L_fix

private lemma tate_algClosure_action_properties :
    let W_q := TauCeti.tateCurveAt q hq
    let T_σ := torsionLinearEquivOfAlgEquiv W_q ℓ (σ : AlgebraicClosure ℚ_[p] ≃ₐ[ℚ_[p]] AlgebraicClosure ℚ_[p])
    ((T_σ.toLinearMap - LinearMap.id) ^ 2 = 0) ∧
    (DFunLike.coe (F := AlgebraicClosure ℚ_[p] ≃ₐ[ℚ_[p]] AlgebraicClosure ℚ_[p]) σ u_alg ≠ u_alg →
      T_σ ≠ LinearEquiv.refl (ZMod ℓ) _) := by
  let S_coords : Set (AlgebraicClosure ℚ_[p]) :=
    {u_alg} ∪ {z : AlgebraicClosure ℚ_[p] |
      ∃ P : ((TauCeti.tateCurveAt q hq) ⁄ (AlgebraicClosure ℚ_[p])).toAffine.Point,
        (ℓ : ℤ) • P = 0 ∧ (z = Affine.Point.xCoord P ∨ z = Affine.Point.yCoord P)}
  have : Finite S_coords := ((Set.finite_singleton u_alg).union (tate_torsionCoords_finite p ℓ q hq)).to_subtype
  let E_sub := IntermediateField.adjoin ℚ_[p] S_coords
  have : FiniteDimensional ℚ_[p] E_sub :=
    IntermediateField.finiteDimensional_adjoin fun z _ ↦ Algebra.IsIntegral.isIntegral z
  let L := IntermediateField.normalClosure ℚ_[p] E_sub (AlgebraicClosure ℚ_[p])
  have hEL : E_sub ≤ L := IntermediateField.le_normalClosure E_sub
  exact tate_finite_splitting_sq_eq_zero p ℓ hℓp q hq u_alg hu_alg σ hσ L
    (hEL (IntermediateField.subset_adjoin ℚ_[p] _ (Or.inl rfl)))
    (fun P hP z hz ↦ hEL (IntermediateField.subset_adjoin ℚ_[p] _ (Or.inr ⟨P, hP, hz⟩)))

end TateAction

private lemma exists_mem_inertiaSubgroup_root_ne_self (q : ℚ_[p]ˣ)
    (hndvd : ¬ ((ℓ : ℤ) ∣ (TauCeti.normalizedValuation ℚ_[p] q).toAdd))
    (u_alg : AlgebraicClosure ℚ_[p])
    (hu_alg : u_alg ^ ℓ = algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p]) (q : ℚ_[p])) :
    ∃ σ ∈ TauCeti.inertiaSubgroup ℚ_[p],
      DFunLike.coe (F := AlgebraicClosure ℚ_[p] ≃ₐ[ℚ_[p]] AlgebraicClosure ℚ_[p]) σ u_alg ≠ u_alg := by
  by_contra! hall
  let K_u : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p]) := ℚ_[p]⟮u_alg⟯
  have : FiniteDimensional ℚ_[p] K_u :=
    IntermediateField.finiteDimensional_adjoin fun z _ ↦ Algebra.IsIntegral.isIntegral z
  let := TauCeti.finiteIntermediateFieldValuativeRel ℚ_[p] (AlgebraicClosure ℚ_[p]) K_u
  let := TauCeti.finiteIntermediateFieldTopology ℚ_[p] (AlgebraicClosure ℚ_[p]) K_u
  have : ValuativeExtension ℚ_[p] K_u := TauCeti.finiteIntermediateField_valuativeExtension ℚ_[p] _ K_u
  have : IsNonarchimedeanLocalField K_u :=
    TauCeti.finiteIntermediateField_isNonarchimedeanLocalField ℚ_[p] _ K_u
  have hinert : TauCeti.inertiaSubgroup ℚ_[p] ≤ K_u.fixingSubgroup := fun σ hσ ↦
    (IntermediateField.mem_fixingSubgroup_iff K_u _).mpr fun x hx ↦
      (IntermediateField.mem_fixedField_zpowers_iff
        (σ : AlgebraicClosure ℚ_[p] ≃ₐ[ℚ_[p]] AlgebraicClosure ℚ_[p]) x).mp <|
        (IntermediateField.adjoin_le_iff.mpr fun y hy ↦ by
          rw [Set.mem_singleton_iff.mp hy]
          exact (IntermediateField.mem_fixedField_zpowers_iff _ _).mpr (hall σ hσ)) hx
  have hunr : TauCeti.IsUnramified ℚ_[p] K_u :=
    (TauCeti.inertiaSubgroup_le_fixingSubgroup_iff K_u).mp hinert
  let u_K : K_uˣ := Units.mk0 ⟨u_alg, IntermediateField.mem_adjoin_simple_self ℚ_[p] u_alg⟩
    (fun h0 ↦ ne_zero_of_pow_eq_algebraMap hu_alg (congrArg Subtype.val h0))
  have hu_pow : u_K ^ ℓ = Units.map (algebraMap ℚ_[p] K_u : ℚ_[p] →* K_u) q :=
    Units.ext (Subtype.ext (by simpa [u_K] using hu_alg))
  have hval := congrArg Multiplicative.toAdd (congrArg (TauCeti.normalizedValuation K_u) hu_pow)
  rw [TauCeti.normalizedValuation_algebraMap q, hunr.ramificationIndex_eq_one, pow_one,
    map_pow, toAdd_pow, nsmul_eq_mul] at hval
  exact hndvd ⟨(TauCeti.normalizedValuation K_u u_K).toAdd, hval.symm⟩

end TateLocal

/-! ### Conjugation to `W` and quadratic-unipotent inertia matrices -/

private noncomputable def torsionByLinearEquivOfAddEquiv {ℓ : ℕ} {A B : Type*}
    [AddCommGroup A] [AddCommGroup B]
    [Module (ZMod ℓ) (AddSubgroup.torsionBy A (ℓ : ℤ))]
    [Module (ZMod ℓ) (AddSubgroup.torsionBy B (ℓ : ℤ))] (e : A ≃+ B) :
    AddSubgroup.torsionBy A (ℓ : ℤ) ≃ₗ[ZMod ℓ] AddSubgroup.torsionBy B (ℓ : ℤ) :=
  let e_add : AddSubgroup.torsionBy A (ℓ : ℤ) →+ AddSubgroup.torsionBy B (ℓ : ℤ) :=
    { toFun := fun Q ↦ ⟨e Q.1, by
        have hQ : (ℓ : ℤ) • Q.1 = 0 := Q.2
        change (ℓ : ℤ) • e Q.1 = 0
        rw [← map_zsmul, hQ, map_zero]⟩
      map_zero' := Subtype.ext (map_zero e)
      map_add' := fun Q₁ Q₂ ↦ Subtype.ext (map_add e Q₁.1 Q₂.1) }
  { __ := e_add
    map_smul' := fun c Q ↦ ZMod.map_smul e_add c Q
    invFun := fun P ↦ ⟨e.symm P.1, by
      have hP : (ℓ : ℤ) • P.1 = 0 := P.2
      change (ℓ : ℤ) • e.symm P.1 = 0
      rw [← map_zsmul, hP, map_zero]⟩
    left_inv := fun Q ↦ Subtype.ext (e.symm_apply_apply Q.1)
    right_inv := fun P ↦ Subtype.ext (e.apply_symm_apply P.1) }

section TateGlobal
variable (W : WeierstrassCurve ℚ) [W.IsElliptic]

omit [W.IsElliptic] in
private lemma baseChange_algClosure_eq (p : ℕ) [Fact p.Prime] :
    W ⁄ (AlgebraicClosure ℚ_[p]) = (W.baseChange ℚ_[p]) ⁄ (AlgebraicClosure ℚ_[p]) := by
  ext <;> simp [baseChange, WeierstrassCurve.map]

omit [W.IsElliptic] in
private noncomputable def localTorsionMap (p ℓ : ℕ) [Fact p.Prime]
    (ι : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure ℚ_[p]) :
    AddSubgroup.torsionBy (W ⁄ (AlgebraicClosure ℚ)).toAffine.Point (ℓ : ℤ) →ₗ[ZMod ℓ]
      AddSubgroup.torsionBy ((W.baseChange ℚ_[p]) ⁄ (AlgebraicClosure ℚ_[p])).toAffine.Point (ℓ : ℤ) :=
  let φ_add : AddSubgroup.torsionBy (W ⁄ (AlgebraicClosure ℚ)).toAffine.Point (ℓ : ℤ) →+
      AddSubgroup.torsionBy ((W.baseChange ℚ_[p]) ⁄ (AlgebraicClosure ℚ_[p])).toAffine.Point (ℓ : ℤ) :=
    { toFun := fun P ↦ ⟨pointCastEquiv (baseChange_algClosure_eq W p) (Affine.Point.map ι P.1), by
        have hP : (ℓ : ℤ) • P.1 = 0 := P.2
        change (ℓ : ℤ) • pointCastEquiv _ (Affine.Point.map ι P.1) = 0
        rw [← map_zsmul, ← map_zsmul, hP, map_zero, map_zero]⟩
      map_zero' := Subtype.ext (by simp)
      map_add' := fun P Q ↦ Subtype.ext (by simp [map_add]) }
  { __ := φ_add
    map_smul' := fun c P ↦ ZMod.map_smul φ_add c P }

omit [W.IsElliptic] in
private lemma localTorsionMap_injective {p ℓ : ℕ} [Fact p.Prime]
    (ι : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure ℚ_[p]) :
    Function.Injective (localTorsionMap W p ℓ ι) := fun _ _ hP ↦
  Subtype.ext (Affine.Point.map_injective ι
    ((pointCastEquiv (baseChange_algClosure_eq W p)).injective (Subtype.ext_iff.mp hP)))

private lemma localTorsionMap_bijective {p ℓ : ℕ} [Fact p.Prime] [hℓ : Fact ℓ.Prime]
    (ι : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure ℚ_[p])
    (b : Module.Basis (Fin 2) (ZMod ℓ)
      (AddSubgroup.torsionBy (W ⁄ (AlgebraicClosure ℚ)).toAffine.Point (ℓ : ℤ))) :
    Function.Bijective (localTorsionMap W p ℓ ι) := by
  have : (W.baseChange ℚ_[p]).IsElliptic := inferInstance
  obtain ⟨bp⟩ := WeierstrassCurve.nonempty_basis_torsionBy
    ((W.baseChange ℚ_[p]) ⁄ (AlgebraicClosure ℚ_[p])) ℓ (by simp [hℓ.out.ne_zero])
  have hsurj : Function.Surjective (bp.equivFun ∘ localTorsionMap W p ℓ ι ∘ b.equivFun.symm) :=
    Finite.injective_iff_surjective.mp
      (bp.equivFun.injective.comp ((localTorsionMap_injective W ι).comp b.equivFun.symm.injective))
  refine ⟨localTorsionMap_injective W ι, fun Q ↦ ?_⟩
  obtain ⟨x, hx⟩ := hsurj (bp.equivFun Q)
  exact ⟨b.equivFun.symm x, bp.equivFun.injective hx⟩

omit [W.IsElliptic] in
private lemma localTorsionMap_comm {p ℓ : ℕ} [Fact p.Prime]
    (ι : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure ℚ_[p])
    (σ : Field.absoluteGaloisGroup ℚ_[p]) (P) :
    localTorsionMap W p ℓ ι (torsionLinearEquivOfAlgEquiv W ℓ (restrictAlgEquivFromLocal ι σ) P) =
      torsionLinearEquivOfAlgEquiv (W.baseChange ℚ_[p]) ℓ
        (σ : AlgebraicClosure ℚ_[p] ≃ₐ[ℚ_[p]] AlgebraicClosure ℚ_[p]) (localTorsionMap W p ℓ ι P) := by
  apply Subtype.ext
  let σe : AlgebraicClosure ℚ_[p] ≃ₐ[ℚ_[p]] AlgebraicClosure ℚ_[p] := σ
  rcases hP : P.1 with _ | ⟨x, y, hns⟩
  · have hP0 : P = 0 := Subtype.ext (hP.trans Affine.Point.zero_def.symm)
    simp [hP0]
  · change pointCastEquiv (baseChange_algClosure_eq W p) (Affine.Point.map ι
        ((torsionLinearEquivOfAlgEquiv W ℓ (restrictAlgEquivFromLocal ι σ) P).1)) =
      (torsionLinearEquivOfAlgEquiv (W.baseChange ℚ_[p]) ℓ σe (localTorsionMap W p ℓ ι P)).1
    rw [coe_torsionLinearEquivOfAlgEquiv_apply, coe_torsionLinearEquivOfAlgEquiv_apply]
    change pointCastEquiv (baseChange_algClosure_eq W p)
        (Affine.Point.map ι (Affine.Point.map (restrictAlgEquivFromLocal ι σ).toAlgHom P.1)) =
      Affine.Point.map σe.toAlgHom
        (pointCastEquiv (baseChange_algClosure_eq W p) (Affine.Point.map ι P.1))
    rw [hP]
    simp only [Affine.Point.map_some, pointCastEquiv_some, Affine.Point.some.injEq]
    exact ⟨restrictAlgEquivFromLocal_apply ι σ x, restrictAlgEquivFromLocal_apply ι σ y⟩

omit [W.IsElliptic] in
private lemma tate_matrix_transfer {p ℓ : ℕ} [Fact p.Prime]
    (b : Module.Basis (Fin 2) (ZMod ℓ)
      (AddSubgroup.torsionBy (W ⁄ (AlgebraicClosure ℚ)).toAffine.Point (ℓ : ℤ)))
    (ι : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure ℚ_[p])
    {W' : WeierstrassCurve ℚ_[p]}
    (e_pt : AddSubgroup.torsionBy (W'.baseChange (AlgebraicClosure ℚ_[p])).toAffine.Point (ℓ : ℤ) ≃ₗ[ZMod ℓ]
      AddSubgroup.torsionBy ((W.baseChange ℚ_[p]).baseChange (AlgebraicClosure ℚ_[p])).toAffine.Point (ℓ : ℤ))
    (σ : Field.absoluteGaloisGroup ℚ_[p]) (ε : ZMod ℓ)
    (he_comm : ∀ Q, torsionLinearEquivOfAlgEquiv (W.baseChange ℚ_[p]) ℓ
        (σ : AlgebraicClosure ℚ_[p] ≃ₐ[ℚ_[p]] AlgebraicClosure ℚ_[p]) (e_pt Q) =
        ε • e_pt (torsionLinearEquivOfAlgEquiv W' ℓ
          (σ : AlgebraicClosure ℚ_[p] ≃ₐ[ℚ_[p]] AlgebraicClosure ℚ_[p]) Q))
    (hsq : ((torsionLinearEquivOfAlgEquiv W' ℓ
        (σ : AlgebraicClosure ℚ_[p] ≃ₐ[ℚ_[p]] AlgebraicClosure ℚ_[p])).toLinearMap -
        LinearMap.id) ^ 2 = 0) :
    ((localGalRepGL W ℓ b ι σ).val - ε • 1) ^ 2 = 0 := by
  let φ_ι := localTorsionMap W p ℓ ι
  let T_Q : Module.End (ZMod ℓ)
      (AddSubgroup.torsionBy (W ⁄ (AlgebraicClosure ℚ)).toAffine.Point (ℓ : ℤ)) :=
    (torsionLinearEquivOfAlgEquiv W ℓ (restrictAlgEquivFromLocal ι σ)).toLinearMap
  let T' : Module.End (ZMod ℓ)
      (AddSubgroup.torsionBy (W' ⁄ (AlgebraicClosure ℚ_[p])).toAffine.Point (ℓ : ℤ)) :=
    (torsionLinearEquivOfAlgEquiv W' ℓ
      (σ : AlgebraicClosure ℚ_[p] ≃ₐ[ℚ_[p]] AlgebraicClosure ℚ_[p])).toLinearMap
  have hT_sq : (T_Q - ε • 1) ^ 2 = 0 := by
    apply LinearMap.ext; intro P; apply localTorsionMap_injective W ι
    rw [LinearMap.zero_apply, map_zero]
    have hstep1 : ∀ R, φ_ι ((T_Q - ε • 1) R) =
        ε • e_pt ((T' - 1) (e_pt.symm (φ_ι R))) := fun R ↦ by
      rw [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_eq_id, LinearMap.id_apply,
        map_sub, map_smul]
      change φ_ι (torsionLinearEquivOfAlgEquiv W ℓ (restrictAlgEquivFromLocal ι σ) R) - ε • φ_ι R = _
      rw [localTorsionMap_comm, show φ_ι R = e_pt (e_pt.symm (φ_ι R)) from (e_pt.apply_symm_apply _).symm,
        he_comm, LinearMap.sub_apply, Module.End.one_eq_id, LinearMap.id_apply, map_sub, smul_sub]
      simp only [T', LinearEquiv.coe_coe, e_pt.apply_symm_apply]
    have h1 := hstep1 ((T_Q - ε • 1) P)
    rw [hstep1 P, map_smul e_pt.symm, e_pt.symm_apply_apply, map_smul, map_smul e_pt,
      smul_smul, ← pow_two] at h1
    have h2 : (T' - 1) ((T' - 1) (e_pt.symm (φ_ι P))) = 0 :=
      LinearMap.congr_fun (by simpa [Module.End.one_eq_id] using hsq) _
    rw [pow_two]
    change φ_ι ((T_Q - ε • 1) ((T_Q - ε • 1) P)) = 0
    rw [h1, h2, map_zero, smul_zero]
  have hmat := congrArg (LinearMap.toMatrixAlgEquiv b) hT_sq
  rw [map_pow, map_sub, map_smul, map_one, map_zero] at hmat
  have hTmat : (LinearMap.toMatrixAlgEquiv b) T_Q = (localGalRepGL W ℓ b ι σ).val := by
    ext i j; simp [LinearMap.toMatrixAlgEquiv_apply, LinearMap.toMatrix_apply,
      localGalRepGL_apply, coe_galRepGL, T_Q]
  rwa [hTmat] at hmat

/-- **Tate-curve inertia dichotomy and unipotency**:
At a prime `p ∣ W.j.den` and any odd prime `ℓ ≠ p`:
1. Every `σ ∈ I_{ℚ_p}` acts quadratically unipotently `(localGalRepGL W ℓ b ι σ - ε I)² = 0`
   with `ε² = 1`.
2. If `ℓ ∤ (W.j.den.factorization p)`, there exists `σ ∈ I_{ℚ_p}` whose image in `GL₂(𝔽_ℓ)` has
   exact order `ℓ`. -/
theorem tate_inertia_quadratic_unipotent
    {p ℓ : ℕ} [hp : Fact p.Prime] [hℓ : Fact ℓ.Prime] (hpℓ : p ≠ ℓ) (hℓ3 : 3 ≤ ℓ)
    (hden : p ∣ W.j.den) (ι : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure ℚ_[p])
    (b : Module.Basis (Fin 2) (ZMod ℓ)
      (AddSubgroup.torsionBy (W ⁄ (AlgebraicClosure ℚ)).toAffine.Point (ℓ : ℤ))) :
    (∀ σ ∈ TauCeti.inertiaSubgroup ℚ_[p], ∃ ε : ZMod ℓ, ε ^ 2 = 1 ∧
      ((localGalRepGL W ℓ b ι σ).val - ε • 1) ^ 2 = 0) ∧
    (¬ (ℓ ∣ W.j.den.factorization p) →
      ∃ σ ∈ TauCeti.inertiaSubgroup ℚ_[p], orderOf (localGalRepGL W ℓ b ι σ) = ℓ) := by
  obtain ⟨hj1, hj0, hj1728⟩ := padic_norm_baseChange_j_gt_one p W hden
  let W_p := W.baseChange ℚ_[p]
  have : W_p.IsElliptic := inferInstance
  let q := TauCeti.tateParameterOfJ W_p.j hj1
  have hq : ‖(q : ℚ_[p])‖ < 1 := TauCeti.norm_tateParameterOfJ_lt_one W_p.j hj1
  let W_q := TauCeti.tateCurveAt q hq
  have hj_eq : W_p.j = W_q.j := (TauCeti.j_tateCurveAt_tateParameterOfJ W_p.j hj1).symm
  obtain ⟨u_alg, hu_alg⟩ := IsAlgClosed.exists_pow_nat_eq
    (algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p]) (q : ℚ_[p])) hℓ.out.pos
  have hℓp : ℓ ≠ p := hpℓ.symm
  have hdata : ∃ (e_pt : AddSubgroup.torsionBy (W_q ⁄ (AlgebraicClosure ℚ_[p])).toAffine.Point (ℓ : ℤ) ≃ₗ[ZMod ℓ]
        AddSubgroup.torsionBy (W_p ⁄ (AlgebraicClosure ℚ_[p])).toAffine.Point (ℓ : ℤ))
      (χ : Field.absoluteGaloisGroup ℚ_[p] →* ℤˣ),
      ∀ (σ : Field.absoluteGaloisGroup ℚ_[p]) (Q),
        torsionLinearEquivOfAlgEquiv W_p ℓ (σ : AlgebraicClosure ℚ_[p] ≃ₐ[ℚ_[p]] AlgebraicClosure ℚ_[p])
          (e_pt Q) =
          ((χ σ : ℤ) : ZMod ℓ) • e_pt (torsionLinearEquivOfAlgEquiv W_q ℓ
            (σ : AlgebraicClosure ℚ_[p] ≃ₐ[ℚ_[p]] AlgebraicClosure ℚ_[p]) Q) := by
    rcases W_q.exists_smul_eq_or_exists_smul_eq_quadraticTwist_of_j_eq
        (Ω := AlgebraicClosure ℚ_[p]) (hj_eq ▸ hj0) (hj_eq ▸ hj1728) W_p hj_eq with
      ⟨C, hC⟩ | ⟨F_tw, hF_tw, C, hC⟩
    · have hC_alg : W_q ⁄ (AlgebraicClosure ℚ_[p]) = (C • W_p) ⁄ (AlgebraicClosure ℚ_[p]) :=
        congrArg (fun V : WeierstrassCurve ℚ_[p] ↦ V.baseChange (AlgebraicClosure ℚ_[p])) hC.symm
      let e_add_equiv := (pointCastEquiv hC_alg).trans (W_p.pointEquivVariableChange (AlgebraicClosure ℚ_[p]) C)
      refine ⟨torsionByLinearEquivOfAddEquiv e_add_equiv, 1, fun σ Q ↦ Subtype.ext ?_⟩
      rw [MonoidHom.one_apply, Units.val_one, Int.cast_one, one_smul]
      change Affine.Point.map (σ : AlgebraicClosure ℚ_[p] ≃ₐ[ℚ_[p]] AlgebraicClosure ℚ_[p]).toAlgHom
          (e_add_equiv Q.1) =
        e_add_equiv (Affine.Point.map
          (σ : AlgebraicClosure ℚ_[p] ≃ₐ[ℚ_[p]] AlgebraicClosure ℚ_[p]).toAlgHom Q.1)
      simp only [e_add_equiv, AddEquiv.trans_apply, W_p.map_pointEquivVariableChange]
      rcases Q.1 with _ | ⟨x, y, h⟩
      · simp [← Affine.Point.zero_def]
      · simp [Affine.Point.map_some, pointCastEquiv_some]
    · have := hF_tw
      let e_C := W_p.pointEquivVariableChange (AlgebraicClosure ℚ_[p]) C
      let e_tw := W_q.quadraticTwistPointEquiv F_tw (AlgebraicClosure ℚ_[p])
      have hC_tw : (W_q.quadraticTwist F_tw).baseChange (AlgebraicClosure ℚ_[p]) =
          (C • W_p).baseChange (AlgebraicClosure ℚ_[p]) :=
        congrArg (fun V : WeierstrassCurve ℚ_[p] ↦ V.baseChange (AlgebraicClosure ℚ_[p])) hC.symm
      refine ⟨torsionByLinearEquivOfAddEquiv (e_tw.symm.trans ((pointCastEquiv hC_tw).trans e_C)),
        (Algebra.IsQuadraticExtension.quadraticCharacter ℚ_[p] F_tw).comp (AlgEquiv.restrictNormalHom F_tw),
        fun σ Q ↦ Subtype.ext ?_⟩
      let σe : AlgebraicClosure ℚ_[p] ≃ₐ[ℚ_[p]] AlgebraicClosure ℚ_[p] := σ
      have htw := W_q.quadraticTwistPointEquiv_map_eq_quadraticCharacter_smul_map
        (L := F_tw) (M := AlgebraicClosure ℚ_[p]) σe (e_tw.symm Q.1)
      rw [e_tw.apply_symm_apply] at htw
      have htw' : Affine.Point.map σe.toAlgHom (e_tw.symm Q.1) =
          (Algebra.IsQuadraticExtension.quadraticCharacter ℚ_[p] F_tw (σ.restrictNormal F_tw) : ℤ) •
            e_tw.symm (Affine.Point.map σe.toAlgHom Q.1) := by
        rw [← e_tw.symm_apply_apply (Affine.Point.map σe.toAlgHom (e_tw.symm Q.1)), htw, map_zsmul]
      rw [Int.cast_smul_eq_zsmul (ZMod ℓ), AddSubgroupClass.coe_zsmul]
      change Affine.Point.map σe.toAlgHom (e_C (pointCastEquiv hC_tw (e_tw.symm Q.1))) =
        (Algebra.IsQuadraticExtension.quadraticCharacter ℚ_[p] F_tw (σ.restrictNormal F_tw) : ℤ) •
          e_C (pointCastEquiv hC_tw (e_tw.symm (Affine.Point.map σe.toAlgHom Q.1)))
      have hcast_map : ∀ R : ((W_q.quadraticTwist F_tw).baseChange (AlgebraicClosure ℚ_[p])).toAffine.Point,
          Affine.Point.map σe.toAlgHom (pointCastEquiv hC_tw R) =
            pointCastEquiv hC_tw (Affine.Point.map σe.toAlgHom R) := fun R ↦ by
        rcases R with _ | ⟨x, y, h⟩
        · simp [← Affine.Point.zero_def]
        · simp [Affine.Point.map_some, pointCastEquiv_some]
      rw [W_p.map_pointEquivVariableChange, hcast_map, htw', map_zsmul, map_zsmul]
  obtain ⟨e_pt, χ, he_comm⟩ := hdata
  refine ⟨fun σ hσ ↦ ⟨((χ σ : ℤ) : ZMod ℓ),
      by rcases Int.units_eq_one_or (χ σ) with h | h <;> simp [h],
      tate_matrix_transfer W b ι (e_pt := e_pt) σ ((χ σ : ℤ) : ZMod ℓ) (he_comm σ)
        (tate_algClosure_action_properties p ℓ hℓp q hq u_alg hu_alg σ hσ).1⟩,
    fun hndvd ↦ ?_⟩
  have hq_val : ¬ ((ℓ : ℤ) ∣ (TauCeti.normalizedValuation ℚ_[p] q).toAdd) := by
    have hj_q : W_p.j = (W.j : ℚ_[p]) := by simp [W_p, WeierstrassCurve.baseChange, eq_ratCast]
    obtain ⟨_, hj1_q⟩ := padic_norm_ratCast_of_dvd_den p hden
    have hq_eq : q = TauCeti.tateParameterOfJ (W.j : ℚ_[p]) hj1_q := by
      have h : ∀ (x y : ℚ_[p]) (hx : 1 < ‖x‖) (hy : 1 < ‖y‖), x = y →
          TauCeti.tateParameterOfJ x hx = TauCeti.tateParameterOfJ y hy := by rintro x y hx hy rfl; rfl
      exact h W_p.j (W.j : ℚ_[p]) hj1 hj1_q hj_q
    rw [hq_eq, toAdd_normalizedValuation_tateParameter p hden hj1_q]
    exact fun ⟨k, hk⟩ ↦ hndvd ⟨k.natAbs, by simpa [Int.natAbs_mul] using congrArg Int.natAbs hk⟩
  obtain ⟨σ, hσ, hu_ne⟩ := exists_mem_inertiaSubgroup_root_ne_self p ℓ q hq_val u_alg hu_alg
  have hu0 : u_alg ≠ 0 := ne_zero_of_pow_eq_algebraMap hu_alg
  have hu_sq : DFunLike.coe (F := AlgebraicClosure ℚ_[p] ≃ₐ[ℚ_[p]] AlgebraicClosure ℚ_[p])
      (σ ^ 2) u_alg ≠ u_alg := by
    let σe : AlgebraicClosure ℚ_[p] ≃ₐ[ℚ_[p]] AlgebraicClosure ℚ_[p] := σ
    have hpow_rat : (σe u_alg / u_alg) ^ ℓ = 1 := by
      rw [div_pow, ← map_pow, hu_alg, σe.commutes, div_self]; simp
    have hζ_fix := TauCeti.apply_eq_self_of_mem_inertiaSubgroup_of_pow_eq_one hσ
      (coprime_ringChar_padic p ℓ hℓp) hpow_rat
    have hσ2 : σe (σe u_alg) = (σe u_alg / u_alg) ^ 2 * u_alg := by
      have hstep : σe u_alg = (σe u_alg / u_alg) * u_alg := (div_mul_cancel₀ _ hu0).symm
      conv_lhs => rw [hstep, map_mul, hζ_fix, hstep]
      field_simp [hu0]
    intro heq
    have hsq1 : (σe u_alg / u_alg) ^ 2 = 1 :=
      mul_right_cancel₀ hu0 (by simpa using (hσ2.symm.trans heq))
    obtain ⟨k, hk⟩ := hℓ.out.odd_of_ne_two (by omega)
    have h1 : σe u_alg / u_alg = 1 := by
      calc σe u_alg / u_alg = ((σe u_alg / u_alg) ^ 2) ^ k * (σe u_alg / u_alg) := by
            rw [hsq1, one_pow, one_mul]
        _ = (σe u_alg / u_alg) ^ ℓ := by rw [hk, pow_add, pow_mul, pow_one]
        _ = 1 := hpow_rat
    exact hu_ne ((div_eq_one_iff_eq hu0).mp h1)
  let σ' := σ ^ 2
  have hσ' : σ' ∈ TauCeti.inertiaSubgroup ℚ_[p] := Subgroup.pow_mem _ hσ 2
  obtain ⟨hsq, hne⟩ := tate_algClosure_action_properties p ℓ hℓp q hq u_alg hu_alg σ' hσ'
  refine ⟨σ', hσ', ?_⟩
  have hχ' : ((χ σ' : ℤ) : ZMod ℓ) = 1 := by simp [σ', map_pow, Int.units_sq]
  have hM_sq : ((localGalRepGL W ℓ b ι σ').val - 1) ^ 2 = 0 := by
    simpa using tate_matrix_transfer W b ι (e_pt := e_pt) σ' 1
      (fun Q ↦ by simpa [hχ'] using he_comm σ' Q) hsq
  have hM_ne1 : localGalRepGL W ℓ b ι σ' ≠ 1 := fun hM1 ↦ by
    have hT1 : torsionLinearEquivOfAlgEquiv W ℓ (restrictAlgEquivFromLocal ι σ') =
        LinearEquiv.refl (ZMod ℓ) _ := by
      have hmat := congrArg Units.val hM1
      rw [localGalRepGL_apply, coe_galRepGL, Units.val_one, ← LinearMap.toMatrix_id (v₁ := b)] at hmat
      ext P; exact congrArg (fun M ↦ (M P).1) ((LinearMap.toMatrix b b).injective hmat)
    apply hne hu_sq; ext Q
    obtain ⟨P, hP⟩ := (localTorsionMap_bijective W ι b).2 (e_pt Q)
    have h1 : localTorsionMap W p ℓ ι
        (torsionLinearEquivOfAlgEquiv W ℓ (restrictAlgEquivFromLocal ι σ') P) =
        localTorsionMap W p ℓ ι P := by rw [hT1]; rfl
    rw [localTorsionMap_comm, hP, he_comm σ' Q, hχ', one_smul] at h1
    exact congrArg Subtype.val (e_pt.injective h1)
  let M := localGalRepGL W ℓ b ι σ'
  have hpow_mat : ∀ k : ℕ, M.val ^ k = 1 + (k : ZMod ℓ) • (M.val - 1) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      conv_lhs => rw [pow_succ, ih]; arg 2; rw [show M.val = 1 + (M.val - 1) by abel]
      rw [add_mul, mul_add, mul_add, one_mul, mul_one, one_mul, smul_mul_assoc,
        ← pow_two, hM_sq, smul_zero, add_zero, Nat.cast_add, Nat.cast_one, add_smul, one_smul]
      abel
  exact orderOf_eq_prime (Units.ext <| by
    rw [Units.val_pow_eq_pow_val]; change M.val ^ ℓ = 1
    simpa [ZMod.natCast_self] using hpow_mat ℓ) hM_ne1

/-- **Non-integral `j`-invariant: image is `GL₂(𝔽_ℓ)` or contained in a Borel subgroup**
for all sufficiently large primes `ℓ`. -/
theorem nonIntegral_j_sl2_or_borel (hj : W.j.den ≠ 1) :
    ∃ B : ℕ, ∀ (ℓ : ℕ) [Fact ℓ.Prime], B < ℓ →
      ∀ (b : Module.Basis (Fin 2) (ZMod ℓ)
        (AddSubgroup.torsionBy (W ⁄ (AlgebraicClosure ℚ)).toAffine.Point (ℓ : ℤ))),
        (galRepGL W ℓ b).range = ⊤ ∨
        ∃ g : GL (Fin 2) (ZMod ℓ), ∀ x ∈ (galRepGL W ℓ b).range,
          g * x * g⁻¹ ∈ TauCeti.GL2Borel (ZMod ℓ) := by
  let p := W.j.den.minFac
  have hp : Fact p.Prime := ⟨Nat.minFac_prime hj⟩
  have hden : p ∣ W.j.den := Nat.minFac_dvd W.j.den
  refine ⟨max 3 (max p (W.j.den.factorization p)), fun ℓ hℓ hB b ↦ ?_⟩
  have hℓ3 : 3 ≤ ℓ := le_of_lt (lt_of_le_of_lt (le_max_left _ _) hB)
  have hpℓ : p ≠ ℓ := ne_of_lt (lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hB)
  have hndvd : ¬ (ℓ ∣ W.j.den.factorization p) := fun hdvd ↦ by
    have hle := Nat.le_of_dvd (hp.out.factorization_pos_of_dvd W.j.den_nz hden) hdvd
    have hlt := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hB
    omega
  let ι : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure ℚ_[p] := IsAlgClosed.lift
  obtain ⟨σ, _, hord⟩ := (tate_inertia_quadratic_unipotent W hpℓ hℓ3 hden ι b).2 hndvd
  have hdvd_card : ℓ ∣ Nat.card (galRepGL W ℓ b).range := by
    let g_im : (galRepGL W ℓ b).range :=
      ⟨localGalRepGL W ℓ b ι σ, ⟨restrictAlgEquivFromLocal ι σ, rfl⟩⟩
    have hord' : orderOf g_im = ℓ :=
      (orderOf_injective (galRepGL W ℓ b).range.subtype Subtype.val_injective g_im).symm.trans hord
    have hdvd := orderOf_dvd_natCard g_im
    rwa [hord'] at hdvd
  obtain ⟨d, hd⟩ := FiniteField.exists_nonsquare (by rw [ZMod.ringChar_zmod_n]; omega : ringChar (ZMod ℓ) ≠ 2)
  rcases dickson_case_p_dvd hℓ3 d hd (galRepGL W ℓ b).range hdvd_card with hsl2 | hborel
  · exact Or.inl (range_galRepGL_eq_top_of_sl2_le W ℓ b hsl2)
  · exact Or.inr hborel

end TateGlobal

end Kummer.Serre
