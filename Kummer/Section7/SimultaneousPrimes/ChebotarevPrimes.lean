/-
Copyright (c) 2026 Kummer Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Kummer.Section7.MestreForm
public import Kummer.Section2.KummerSurface
public import Kummer.Section6
import Kummer.Serre.DivisionField
import Kummer.Serre.ModLSurjective

import Mathlib.Data.ZMod.QuotientRing
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.NumberTheory.Padics.Hensel
import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.PairEval
import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Point.Range
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Charpoly
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Torsion.Structure
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.WeilPairing.BaseChange
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.WeilPairing.Bilinear
import TauCeti.NumberTheory.Chebotarev.Density.Chebotarev
import TauCeti.NumberTheory.Chebotarev.FrobeniusPrimeSet
import TauCeti.NumberTheory.NumberField.Cyclotomic.Frobenius
import TauCeti.NumberTheory.NumberField.Frobenius
import TauCeti.NumberTheory.NumberField.Frobenius.Tower
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.RingTheory.DedekindDomain.SInteger.Quotient

/-!
# Simultaneous Good-Reduction Primes and Proof of Theorem 1.3 (§7.2–7.3)

This file formalises Section 7.2–7.3 of Konstantinou–Navone–Spencer, culminating in **Theorem 1.3**:
for every non-CM elliptic curve `E / ℚ` with `E(ℚ)[2] = {O}`, unconditionally, there exists
an infinite set `S` of primes such that for every finite subset `S' ⊆ S`, `Kum(E × E)(ℚ)` is dense in
`∏_{p ∈ S'} Kum(E × E)(ℚ_p)`.
-/

@[expose] public section

open Filter Function IsDedekindDomain NumberField Polynomial Set Topology WeierstrassCurve
open scoped Classical IntermediateField NumberField Pointwise

namespace Kummer

/-! ## Section 1: Division Fields, Arithmetic Frobenius, Trace, and Determinant -/

section FrobeniusDivisionField

private lemma det_and_trace_torsion_eq_of_isArithFrobAt
    (E : EllipticModelℤ) (M : ℕ) [NeZero M]
    (b : Module.Basis (Fin 2) (ZMod M)
      (AddSubgroup.torsionBy ((E.toWeierstrassCurve ℚ) ⁄ (AlgebraicClosure ℚ)).toAffine.Point (M : ℤ)))
    (σ_alg : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)
    {v : HeightOneSpectrum (𝓞 ℚ)}
    (Q : HeightOneSpectrum (𝓞 (Kummer.Serre.divisionField (E.toWeierstrassCurve ℚ) M)))
    [Q.asIdeal.LiesOver v.asIdeal]
    {τ_L : Kummer.Serre.divisionField (E.toWeierstrassCurve ℚ) M ≃ₐ[ℚ]
        Kummer.Serre.divisionField (E.toWeierstrassCurve ℚ) M}
    (hconj : ConjClasses.mk τ_L =
      ConjClasses.mk (Kummer.Serre.restrictToDivisionField (E.toWeierstrassCurve ℚ) M σ_alg))
    (hτ : _root_.IsArithFrobAt (𝓞 ℚ) τ_L Q.asIdeal)
    (hgood : E.HasGoodReductionAt (Ideal.absNorm v.asIdeal))
    (hpM : ¬ Ideal.absNorm v.asIdeal ∣ M) :
    let A := LinearMap.toMatrix b b
      (torsionLinearEquivOfAlgEquiv (E.toWeierstrassCurve ℚ) M σ_alg).toLinearMap
    A.det = (Ideal.absNorm v.asIdeal : ZMod M) ∧
      A.trace = (E.frobeniusTrace (Ideal.absNorm v.asIdeal) : ZMod M) := by
  intro A
  let W := E.toWeierstrassCurve ℚ
  have : W.IsElliptic := E.isElliptic_of_charZero
  obtain ⟨g, hg⟩ := ConjClasses.mk_eq_mk_iff_isConj.mp hconj
  let g₀ : Kummer.Serre.divisionField W M ≃ₐ[ℚ] Kummer.Serre.divisionField W M := ↑g
  let G_τ := Kummer.Serre.divisionFieldRepGL W M b τ_L
  let G_σ := Kummer.Serre.galRepGL W M b σ_alg
  let G_g := Kummer.Serre.divisionFieldRepGL W M b g₀
  have hG_conj : G_τ = G_g⁻¹ * G_σ * G_g := by
    have hmul : G_g * G_τ = G_σ * G_g := by
      dsimp only [G_g, G_τ, G_σ]
      rw [Kummer.Serre.galRepGL_eq_divisionFieldRepGL_comp W M b σ_alg, ← map_mul, ← map_mul]
      exact congrArg (Kummer.Serre.divisionFieldRepGL W M b) hg
    rw [mul_assoc, ← hmul, ← mul_assoc, inv_mul_cancel, one_mul]
  have hA : A = G_σ.val := (Kummer.Serre.coe_galRepGL W M b σ_alg).symm
  have hGinv : G_g⁻¹.val * G_g.val = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hGmul : G_g.val * G_g⁻¹.val = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hdet : G_τ.val.det = A.det := by
    rw [hG_conj, Units.val_mul, Units.val_mul, hA, Matrix.det_mul, Matrix.det_mul,
      mul_right_comm, ← Matrix.det_mul, hGinv, Matrix.det_one, one_mul]
  have htr : G_τ.val.trace = A.trace := by
    rw [hG_conj, Units.val_mul, Units.val_mul, hA, Matrix.trace_mul_cycle, hGmul, Matrix.one_mul]
  have hfrob := Kummer.Serre.frobenius_charpoly_trace_det E M b Q hτ hgood hpM
  exact ⟨hdet.symm.trans hfrob.1, htr.symm.trans hfrob.2⟩

private lemma absNorm_eq_of_isArithFrobAt_one {L : Type*} [Field L] [NumberField L]
    (v : HeightOneSpectrum (𝓞 ℚ)) (Q : HeightOneSpectrum (𝓞 L))
    [Q.asIdeal.LiesOver v.asIdeal]
    (h1 : _root_.IsArithFrobAt (𝓞 ℚ) (1 : L ≃ₐ[ℚ] L) Q.asIdeal) :
    Ideal.absNorm Q.asIdeal = Ideal.absNorm v.asIdeal := by
  have := Rat.HeightOneSpectrum.liesOver_span_absNorm v Q.asIdeal
  have hdvd := Ideal.inertiaDeg_dvd_orderOf Q.asIdeal
    ((Ideal.isArithFrobAt_ringOfIntegers_rat_iff (1 : L ≃ₐ[ℚ] L) Q.asIdeal).mp h1)
  rw [orderOf_one, Nat.dvd_one] at hdvd
  simpa [hdvd] using (Ideal.natAbs_pow_inertiaDeg (Ideal.absNorm v.asIdeal : ℤ) Q.asIdeal).symm

end FrobeniusDivisionField

section SimultaneousLemma78

open WeierstrassCurve
open scoped Matrix

private lemma perm_fin3_aux (g₀ h : Equiv.Perm (Fin 3)) (x₀ y w : Fin 3)
    (hg₀_ne : g₀ ≠ 1) (hx₀ : g₀ x₀ = x₀) (hhx₀ : h x₀ ≠ x₀) (hy : h y = y) (hw : (h * g₀) w = w) :
    False := by
  have hyx₀ : y ≠ x₀ := fun h1 ↦ hhx₀ (h1 ▸ hy)
  let z : Fin 3 := -(x₀ + y)
  have hzx₀ : z ≠ x₀ := by fin_cases x₀ <;> fin_cases y <;> revert hyx₀ <;> decide
  have hzy : z ≠ y := by fin_cases x₀ <;> fin_cases y <;> revert hyx₀ <;> decide
  have huniv : ∀ u : Fin 3, u = x₀ ∨ u = y ∨ u = z := fun u ↦ by
    fin_cases x₀ <;> fin_cases y <;> fin_cases u <;> revert hyx₀ <;> decide
  have hother : ∀ (σ : Equiv.Perm (Fin 3)) (a b c : Fin 3),
      a ≠ b → a ≠ c → b ≠ c → (∀ u, u = a ∨ u = b ∨ u = c) →
      σ ≠ 1 → σ a = a → σ b = c ∧ σ c = b := fun σ a b c hab hac hbc hall hσ hσa ↦ by
    have hinj : ∀ {u v}, σ u = v → σ a = a → u ≠ a → v ≠ a := fun huv h1 hua hva ↦
      hua (σ.injective (huv.trans (hva ▸ h1.symm)))
    have hσb : σ b = c := by
      rcases hall (σ b) with h1 | h1 | h1
      · exact absurd (σ.injective (h1.trans hσa.symm)) hab.symm
      · exfalso; apply hσ; refine Equiv.ext fun u ↦ ?_; rcases hall u with rfl | rfl | rfl
        · exact hσa
        · exact h1
        · exact ((hall (σ u)).resolve_left (hinj rfl hσa hac.symm)).resolve_left
            fun hu ↦ hbc (σ.injective (hu.trans h1.symm)).symm
      · exact h1
    exact ⟨hσb, ((hall (σ c)).resolve_left (hinj rfl hσa hac.symm)).resolve_right
      fun h1 ↦ hbc.symm (σ.injective (h1.trans hσb.symm))⟩
  obtain ⟨hg₀y, hg₀z⟩ := hother g₀ x₀ y z hyx₀.symm hzx₀.symm hzy.symm huniv hg₀_ne hx₀
  have hh_ne : h ≠ 1 := fun h1 ↦ hhx₀ (by simp [h1])
  obtain ⟨hhx, hhz⟩ := hother h y x₀ z hyx₀ hzy.symm hzx₀.symm (fun u ↦ by rcases huniv u with h1 | h1 | h1 <;> tauto) hh_ne hy
  rcases huniv w with rfl | rfl | rfl <;> simp only [Equiv.Perm.mul_apply] at hw
  · rw [hx₀, hhx] at hw; exact hzx₀ hw
  · rw [hg₀y, hhz] at hw; exact hyx₀ hw.symm
  · rw [hg₀z, hy] at hw; exact hzy hw.symm

private lemma exists_fixed_of_perm_fin3_every_has_fixed {X : Type*} [Fintype X] [DecidableEq X]
    (hX : Fintype.card X = 3) (H : Subgroup (Equiv.Perm X))
    (hfix : ∀ g ∈ H, ∃ x : X, g x = x) :
    ∃ x₀ : X, ∀ g ∈ H, g x₀ = x₀ := by
  by_cases hall : ∀ g ∈ H, g = 1
  · obtain ⟨x₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card X)
    exact ⟨x₀, fun g hg ↦ by rw [hall g hg]; rfl⟩
  · push Not at hall
    obtain ⟨g₀, hg₀, hg₀_ne⟩ := hall
    obtain ⟨x₀, hx₀⟩ := hfix g₀ hg₀
    refine ⟨x₀, fun h hh ↦ by_contra fun hx₀_h ↦ ?_⟩
    obtain ⟨y, hy⟩ := hfix h hh
    obtain ⟨w, hw⟩ := hfix (h * g₀) (H.mul_mem hh hg₀)
    let e := Fintype.equivFinOfCardEq hX
    let φ := Equiv.permCongr e
    exact perm_fin3_aux (φ g₀) (φ h) (e x₀) (e y) (e w)
      (fun h1 ↦ hg₀_ne (Equiv.ext fun x ↦ e.injective (by simpa [φ] using Equiv.congr_fun h1 (e x))))
      (by simp [φ, hx₀]) (fun h1 ↦ hx₀_h (e.injective (by simpa [φ] using h1)))
      (by simp [φ, hy]) (by simpa [φ] using congrArg e hw)

section DivisionField4

variable (W : WeierstrassCurve ℚ) [W.IsElliptic]

private lemma det_torsion_eq_one_mod_four_of_fixes_mu4
    (M : ℕ) [NeZero M] (h4 : 4 ∣ M)
    (b : Module.Basis (Fin 2) (ZMod M)
      (AddSubgroup.torsionBy (W ⁄ (AlgebraicClosure ℚ)).toAffine.Point (M : ℤ)))
    (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)
    (hfix : ∀ ζ : AlgebraicClosure ℚ, ζ ^ 4 = 1 → σ ζ = ζ) :
    ((LinearMap.toMatrix b b (torsionLinearEquivOfAlgEquiv W M σ).toLinearMap).det.val : ZMod 4) = 1 := by
  have hM : ((M : ℕ) : AlgebraicClosure ℚ) ≠ 0 := by simp [NeZero.ne M]
  set ζ : AlgebraicClosure ℚ :=
    ((((TauCeti.Isogeny.weilPairing (W ⁄ (AlgebraicClosure ℚ)) M hM (b 0) (b 1)).toMul :
      rootsOfUnity M (AlgebraicClosure ℚ)) : (AlgebraicClosure ℚ)ˣ) : AlgebraicClosure ℚ)
  have hprim : IsPrimitiveRoot ζ M := isPrimitiveRoot_weilPairing_basis (W ⁄ (AlgebraicClosure ℚ)) M hM b
  obtain ⟨k, hk⟩ := h4
  set ζ₄ : AlgebraicClosure ℚ := ζ ^ k
  have hζ₄_prim : IsPrimitiveRoot ζ₄ 4 :=
    hprim.pow (NeZero.pos M) (by rw [hk, mul_comm])
  have hζ₄_pow : ζ₄ ^ 4 = 1 := hζ₄_prim.pow_eq_one
  have hσ_ζ := det_torsionMatrix_of_algEquiv_weilPairing W M b σ
  set d := (LinearMap.toMatrix b b (torsionLinearEquivOfAlgEquiv W M σ).toLinearMap).det
  have hpow_eq : ζ₄ ^ d.val = ζ₄ := by
    calc ζ₄ ^ d.val = (ζ ^ d.val) ^ k := by dsimp [ζ₄]; rw [← pow_mul, mul_comm, pow_mul]
      _ = (σ ζ) ^ k := by rw [← hσ_ζ]
      _ = σ ζ₄ := by rw [← map_pow]
      _ = ζ₄ := hfix ζ₄ hζ₄_pow
  have hpow_1 : ζ₄ ^ (d.val + 3) = 1 := by
    rw [pow_add, hpow_eq, ← pow_succ' ζ₄ 3]; exact hζ₄_pow
  obtain ⟨q, hq⟩ := (hζ₄_prim.pow_eq_one_iff_dvd _).mp hpow_1
  have hz : (((d.val - 1 : ℤ)) : ZMod 4) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mpr ⟨(q : ℤ) - 1, by omega⟩
  push_cast at hz; exact sub_eq_zero.mp hz

private lemma exists_zeta4_mem_divisionField :
    ∃ ζ₄ : AlgebraicClosure ℚ,
      IsPrimitiveRoot ζ₄ 4 ∧ ζ₄ ^ 2 = -1 ∧ ζ₄ ∈ Kummer.Serre.divisionField W 4 := by
  have h4ne : ((4 : ℕ) : AlgebraicClosure ℚ) ≠ 0 := by norm_num
  obtain ⟨b4⟩ := WeierstrassCurve.nonempty_basis_torsionBy (W ⁄ (AlgebraicClosure ℚ)) 4 h4ne
  let ζ₄ : AlgebraicClosure ℚ :=
    ((((TauCeti.Isogeny.weilPairing (W ⁄ (AlgebraicClosure ℚ)) 4 h4ne (b4 0) (b4 1)).toMul :
      rootsOfUnity 4 (AlgebraicClosure ℚ)) : (AlgebraicClosure ℚ)ˣ) : AlgebraicClosure ℚ)
  have hζ₄_prim : IsPrimitiveRoot ζ₄ 4 :=
    isPrimitiveRoot_weilPairing_basis (W ⁄ (AlgebraicClosure ℚ)) 4 h4ne b4
  have hζ₄_sq : ζ₄ ^ 2 = -1 :=
    (sq_eq_one_iff.mp (by rw [← pow_mul]; exact hζ₄_prim.pow_eq_one)).resolve_left
      (hζ₄_prim.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num))
  have hζ₄_mem : ζ₄ ∈ Kummer.Serre.divisionField W 4 := by
    let L := Kummer.Serre.divisionField W 4
    have : Algebra.IsAlgebraic L (AlgebraicClosure ℚ) := Algebra.IsAlgebraic.tower_top (K := ℚ) L
    have hrange : ζ₄ ∈ Set.range (algebraMap L (AlgebraicClosure ℚ)) := by
      refine mem_range_algebraMap_of_forall_algEquiv (K := L) (Ω := AlgebraicClosure ℚ) fun τ ↦ ?_
      let τQ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ := τ.restrictScalars ℚ
      have hfix : Kummer.Serre.restrictToDivisionField W 4 τQ = 1 :=
        AlgEquiv.ext fun x ↦ Subtype.ext <|
          (AlgEquiv.restrictNormal_commutes τQ _ x).trans (τ.commutes x)
      have hgal : Kummer.Serre.galRepGL W 4 b4 τQ = 1 := by
        rw [Kummer.Serre.galRepGL_eq_divisionFieldRepGL_comp W 4 b4 τQ, hfix, map_one]
      have hdet := Kummer.Serre.det_galRepGL_weilPairing W 4 b4 τQ
      change τQ ζ₄ = ζ₄ ^ (Kummer.Serre.galRepGL W 4 b4 τQ).val.det.val at hdet
      rw [hgal, Units.val_one, Matrix.det_one, show (1 : ZMod 4).val = 1 from rfl, pow_one] at hdet
      exact hdet
    rcases hrange with ⟨⟨z, hz⟩, hzeq⟩
    exact hzeq ▸ hz
  exact ⟨ζ₄, hζ₄_prim, hζ₄_sq, hζ₄_mem⟩

private lemma root4_mem_divisionField {ζ : AlgebraicClosure ℚ} (hζ : ζ ^ 4 = 1) :
    ζ ∈ Kummer.Serre.divisionField W 4 := by
  obtain ⟨ζ₄, _, hζ₄_sq, hζ₄_mem⟩ := exists_zeta4_mem_divisionField W
  have hroots : (ζ - 1) * (ζ + 1) * (ζ - ζ₄) * (ζ + ζ₄) = 0 := by
    linear_combination hζ - (ζ ^ 2 - 1) * hζ₄_sq
  rcases mul_eq_zero.mp hroots with h123 | h4
  · rcases mul_eq_zero.mp h123 with h12 | h3
    · rcases mul_eq_zero.mp h12 with h1 | h2
      · rw [sub_eq_zero.mp h1]; exact one_mem _
      · rw [eq_neg_of_add_eq_zero_left h2]; exact neg_mem (one_mem _)
    · rw [sub_eq_zero.mp h3]; exact hζ₄_mem
  · rw [eq_neg_of_add_eq_zero_left h4]; exact neg_mem hζ₄_mem

private lemma exists_galois_fixes_zeta4_no_fixed_twoTorsion
    (h2tor : ∀ T : W.toAffine.Point, (2 : ℕ) • T = 0 → T = 0)
    (ζ₄ : AlgebraicClosure ℚ) (hζ₄_sq : ζ₄ ^ 2 = -1)
    (hζ₄_mem : ζ₄ ∈ Kummer.Serre.divisionField W 4) :
    ∃ g₀ : Kummer.Serre.divisionField W 4 ≃ₐ[ℚ] Kummer.Serre.divisionField W 4,
      g₀ ⟨ζ₄, hζ₄_mem⟩ = ⟨ζ₄, hζ₄_mem⟩ ∧
      ∀ Q : AddSubgroup.torsionBy (W ⁄ (Kummer.Serre.divisionField W 4)).toAffine.Point (2 : ℤ),
        Q ≠ 0 → Affine.Point.map g₀.toAlgHom Q.1 ≠ Q.1 := by
  classical
  let Wbar := W ⁄ (AlgebraicClosure ℚ)
  let L := Kummer.Serre.divisionField W 4
  let ζ₄L : L := ⟨ζ₄, hζ₄_mem⟩
  let H : Subgroup (L ≃ₐ[ℚ] L) := MulAction.stabilizer (L ≃ₐ[ℚ] L) ζ₄L
  have hmem_H : ∀ σ : L ≃ₐ[ℚ] L, σ ∈ H ↔ σ ζ₄L = ζ₄L := fun _ ↦ Iff.rfl
  have hσ_zeta_pm : ∀ σ : L ≃ₐ[ℚ] L, σ ζ₄L = ζ₄L ∨ σ ζ₄L = -ζ₄L := fun σ ↦ by
    have hsqL : ζ₄L ^ 2 = -1 := Subtype.ext hζ₄_sq
    exact sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [← map_pow, hsqL, map_neg, map_one])
  let T2 := AddSubgroup.torsionBy Wbar.toAffine.Point (2 : ℤ)
  obtain ⟨b2⟩ := WeierstrassCurve.nonempty_basis_torsionBy Wbar 2 (by norm_num)
  let _ : Fintype T2 := Fintype.ofEquiv (Fin 2 → ZMod 2) b2.equivFun.toEquiv.symm
  have hT2_card : Fintype.card T2 = 4 := by
    change Fintype.card (AddSubgroup.torsionBy Wbar.toAffine.Point ((2 : ℕ) : ℤ)) = 4
    rw [Fintype.card_congr b2.equivFun.toEquiv, Fintype.card_fun, ZMod.card, Fintype.card_fin]; norm_num
  have hT2_sub_4 : ∀ P : T2, P.1 ∈ AddSubgroup.torsionBy Wbar.toAffine.Point (4 : ℤ) := fun P ↦ by
    change (4 : ℤ) • P.1 = 0
    rw [show (4 : ℤ) = 2 * 2 by norm_num, mul_smul, show (2 : ℤ) • P.1 = 0 from P.2, zsmul_zero]
  let WL := W ⁄ L
  let T2_L := AddSubgroup.torsionBy WL.toAffine.Point (2 : ℤ)
  let toT2 : T2_L → T2 := fun Q ↦ ⟨Affine.Point.map L.val Q.1, by
    change (2 : ℤ) • Affine.Point.map L.val Q.1 = 0
    rw [← map_zsmul (Affine.Point.map L.val) (2 : ℤ) Q.1, show (2 : ℤ) • Q.1 = 0 from Q.2, Affine.Point.map_zero]⟩
  let e2 := Equiv.ofBijective toT2
    ⟨fun _ _ hQ ↦ Subtype.ext (Affine.Point.map_injective L.val (congrArg (fun x : T2 ↦ x.1) hQ)),
     fun P ↦ let ⟨Q0, hQ0⟩ := Kummer.Serre.exists_map_divisionField_eq W 4 (hT2_sub_4 P)
       ⟨⟨Q0, Affine.Point.map_injective L.val (by
         change Affine.Point.map L.val ((2 : ℤ) • Q0) = Affine.Point.map L.val 0
         rw [map_zsmul, hQ0, show (2 : ℤ) • P.1 = 0 from P.2, Affine.Point.map_zero])⟩, Subtype.ext hQ0⟩⟩
  let _ : Fintype T2_L := Fintype.ofEquiv T2 e2.symm
  let X_L := {Q : T2_L // Q ≠ 0}
  have hXL_card : Fintype.card X_L = 3 := by
    have h1 := Fintype.card_subtype_compl (fun Q : T2_L ↦ Q = 0)
    rw [(Fintype.card_congr e2).trans hT2_card, Fintype.card_subtype_eq] at h1; omega
  let actL : (L ≃ₐ[ℚ] L) →* Equiv.Perm X_L :=
    { toFun := fun g ↦ Equiv.subtypeEquiv (torsionLinearEquivOfAlgEquiv W 2 g).toEquiv fun Q ↦ by
        change Q ≠ 0 ↔ torsionLinearEquivOfAlgEquiv W 2 g Q ≠ 0; simp
      map_one' := by ext ⟨⟨Q0, _⟩, _⟩; cases Q0 <;> rfl
      map_mul' := fun g₁ g₂ ↦ by ext ⟨⟨Q0, _⟩, _⟩; simp [Equiv.Perm.mul_apply, torsionLinearEquivOfAlgEquiv_mul] }
  have hQ_rational_contra : ∀ Q : X_L, (∀ g : L ≃ₐ[ℚ] L, actL g Q = Q) → False := by
    intro ⟨⟨Q0, hQ0_tor⟩, hQ0_ne⟩ hfixQ
    rcases Q0 with _ | ⟨xL, yL, hnsL⟩
    · exact hQ0_ne rfl
    · have hfix_xy : ∀ g : L ≃ₐ[ℚ] L, g xL = xL ∧ g yL = yL := fun g ↦ by
        have hval : Affine.Point.map g.toAlgHom (.some xL yL hnsL) = .some xL yL hnsL :=
          congrArg (fun x : X_L ↦ x.1.1) (hfixQ g)
        rwa [Affine.Point.map_some, Affine.Point.some.injEq] at hval
      have : Algebra.IsAlgebraic ℚ (AlgebraicClosure ℚ) := inferInstance
      obtain ⟨xℚ, hxℚ⟩ := mem_range_algebraMap_of_forall_algEquiv (K := ℚ) (Ω := AlgebraicClosure ℚ)
        fun σ ↦ (AlgEquiv.restrictNormal_commutes σ L xL).symm.trans
          (congrArg Subtype.val (hfix_xy (Kummer.Serre.restrictToDivisionField W 4 σ)).1)
      obtain ⟨yℚ, hyℚ⟩ := mem_range_algebraMap_of_forall_algEquiv (K := ℚ) (Ω := AlgebraicClosure ℚ)
        fun σ ↦ (AlgEquiv.restrictNormal_commutes σ L yL).symm.trans
          (congrArg Subtype.val (hfix_xy (Kummer.Serre.restrictToDivisionField W 4 σ)).2)
      have hxℚ' : (algebraMap ℚ (AlgebraicClosure ℚ)) xℚ = L.val xL := hxℚ
      have hyℚ' : (algebraMap ℚ (AlgebraicClosure ℚ)) yℚ = L.val yL := hyℚ
      have hnsℚ : W.toAffine.Nonsingular xℚ yℚ := W.toAffine.equation_iff_nonsingular.mp <| by
        have heq := hnsL.left
        rw [Affine.equation_iff'] at heq ⊢
        have heq' := congrArg L.val heq
        simp only [WL, Affine.baseChange_a₁, Affine.baseChange_a₂, Affine.baseChange_a₃,
          Affine.baseChange_a₄, Affine.baseChange_a₆, map_sub, map_add, map_mul, map_pow,
          map_zero, AlgHom.commutes, ← hxℚ', ← hyℚ'] at heq'
        exact (algebraMap ℚ (AlgebraicClosure ℚ)).injective <| by
          simpa only [WeierstrassCurve.toAffine, map_sub, map_add, map_mul, map_pow, map_zero] using heq'
      let Pℚ : W.toAffine.Point := .some xℚ yℚ hnsℚ
      have hPℚ_tor : (2 : ℕ) • Pℚ = 0 := by
        have hnegL := (eq_neg_of_add_eq_zero_left
          (by rwa [← two_zsmul (.some xL yL hnsL : WL.toAffine.Point)] :
            (.some xL yL hnsL : WL.toAffine.Point) + .some xL yL hnsL = 0)).symm
        rw [Affine.Point.neg_some, Affine.Point.some.injEq] at hnegL
        have hneg_bar := congrArg L.val hnegL.2
        simp only [WL, Affine.negY, Affine.baseChange_a₁, Affine.baseChange_a₃,
          map_sub, map_neg, map_mul, AlgHom.commutes, ← hxℚ', ← hyℚ'] at hneg_bar
        have hneg_yℚ : W.toAffine.negY xℚ yℚ = yℚ := (algebraMap ℚ (AlgebraicClosure ℚ)).injective <| by
          simpa only [Affine.negY, WeierstrassCurve.toAffine, map_sub, map_neg, map_mul] using hneg_bar
        have hPℚ_neg : -Pℚ = Pℚ := by dsimp only [Pℚ]; rw [Affine.Point.neg_some]; congr 1
        rw [two_smul]; calc Pℚ + Pℚ = Pℚ + -Pℚ := by rw [hPℚ_neg]
          _ = 0 := add_neg_cancel Pℚ
      exact Affine.Point.some_ne_zero hnsℚ (h2tor Pℚ hPℚ_tor)
  have hex_good_g : ∃ g ∈ H, ∀ Q : X_L, actL g Q ≠ Q := by
    by_contra hnone; push Not at hnone
    obtain ⟨Q₀, hQ₀⟩ := exists_fixed_of_perm_fin3_every_has_fixed hXL_card (H.map actL)
      (by rintro _ ⟨g, hg, rfl⟩; exact hnone g hg)
    have hQ₀_H : ∀ g ∈ H, actL g Q₀ = Q₀ := fun g hg ↦ hQ₀ (actL g) ⟨g, hg, rfl⟩
    by_cases hallH : ∀ g : L ≃ₐ[ℚ] L, g ∈ H
    · exact hQ_rational_contra Q₀ fun g ↦ hQ₀_H g (hallH g)
    · obtain ⟨τ, hτ_not⟩ := not_forall.mp hallH
      have hτ_zeta : τ ζ₄L = -ζ₄L := (hσ_zeta_pm τ).resolve_left hτ_not
      have hτ_sq_H : τ * τ ∈ H := by change (τ * τ) ζ₄L = ζ₄L; simp [AlgEquiv.mul_apply, hτ_zeta]
      have htg_H : ∀ g : L ≃ₐ[ℚ] L, g ∉ H → τ⁻¹ * g ∈ H := fun g hg ↦ by
        change (τ⁻¹ * g) ζ₄L = ζ₄L; simp [AlgEquiv.mul_apply, (hσ_zeta_pm g).resolve_left hg, ← hτ_zeta]
      have hconj_H : ∀ h ∈ H, τ⁻¹ * h * τ ∈ H := fun h hh ↦ by
        change (τ⁻¹ * h * τ) ζ₄L = ζ₄L
        rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, hτ_zeta, map_neg, (hmem_H h).mp hh]
        exact τ.symm_apply_eq.mpr hτ_zeta.symm
      have h_all_of_H_tau : ∀ T : X_L, (∀ h ∈ H, actL h T = T) → actL τ T = T →
          ∀ g : L ≃ₐ[ℚ] L, actL g T = T := fun T hTH hTτ g ↦ by
        by_cases hg : g ∈ H
        · exact hTH g hg
        · rw [show g = τ * (τ⁻¹ * g) by simp, map_mul, Equiv.Perm.mul_apply, hTH _ (htg_H g hg), hTτ]
      by_cases hτQ₀ : actL τ Q₀ = Q₀
      · exact hQ_rational_contra Q₀ (h_all_of_H_tau Q₀ hQ₀_H hτQ₀)
      · let T_sum : T2_L := Q₀.1 + (actL τ Q₀).1
        have hT_ne : T_sum ≠ 0 := fun hzero ↦ by
          have h2Q : Q₀.1 + Q₀.1 = 0 := Subtype.ext (by change Q₀.1.1 + Q₀.1.1 = 0; rw [← two_zsmul]; exact Q₀.1.2)
          exact hτQ₀ (Subtype.ext ((eq_neg_of_add_eq_zero_right hzero).trans (eq_neg_of_add_eq_zero_left h2Q).symm))
        refine hQ_rational_contra ⟨T_sum, hT_ne⟩ (h_all_of_H_tau ⟨T_sum, hT_ne⟩ (fun h hh ↦ ?_) ?_)
        · apply Subtype.ext; apply Subtype.ext
          change Affine.Point.map h.toAlgHom (Q₀.1.1 + (actL τ Q₀).1.1) = Q₀.1.1 + (actL τ Q₀).1.1
          have h1 : Affine.Point.map h.toAlgHom Q₀.1.1 = Q₀.1.1 := congrArg (fun x : X_L ↦ x.1.1) (hQ₀_H h hh)
          have h2 : Affine.Point.map h.toAlgHom (actL τ Q₀).1.1 = (actL τ Q₀).1.1 := congrArg (fun x : X_L ↦ x.1.1) <| by
            simpa [map_mul, Equiv.Perm.mul_apply] using congrArg (actL τ) (hQ₀_H _ (hconj_H h hh))
          rw [map_add, h1, h2]
        · apply Subtype.ext; apply Subtype.ext
          change Affine.Point.map τ.toAlgHom (Q₀.1.1 + (actL τ Q₀).1.1) = Q₀.1.1 + (actL τ Q₀).1.1
          have h2 : Affine.Point.map τ.toAlgHom (actL τ Q₀).1.1 = Q₀.1.1 := by
            have hmul : (actL (τ * τ) Q₀).1.1 = Affine.Point.map τ.toAlgHom (actL τ Q₀).1.1 := by
              rw [map_mul, Equiv.Perm.mul_apply]; rfl
            exact hmul.symm.trans (congrArg (fun x : X_L ↦ x.1.1) (hQ₀_H (τ * τ) hτ_sq_H))
          rw [map_add, h2, add_comm]; rfl
  obtain ⟨g₀, hg₀_H, hg₀_nofix⟩ := hex_good_g
  exact ⟨g₀, hg₀_H, fun Q hQne hfix ↦ hg₀_nofix ⟨Q, hQne⟩ (Subtype.ext (Subtype.ext hfix))⟩

end DivisionField4

private lemma exists_algEquiv_fixes_mu4_no_fixed_twoTorsion
    (E : EllipticModelℤ)
    (h2tor : ∀ T : (E.toWeierstrassCurve ℚ).toAffine.Point, (2 : ℕ) • T = 0 → T = 0) :
    ∃ σ₀ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ,
      (∀ ζ : AlgebraicClosure ℚ, ζ ^ 4 = 1 → σ₀ ζ = ζ) ∧
      (∀ P : ((E.toWeierstrassCurve ℚ) ⁄ (AlgebraicClosure ℚ)).toAffine.Point,
        (2 : ℕ) • P = 0 → Affine.Point.map σ₀.toAlgHom P = P → P = 0) := by
  classical
  let W := E.toWeierstrassCurve ℚ
  have : W.IsElliptic := E.isElliptic_of_charZero
  let L := Kummer.Serre.divisionField W 4
  obtain ⟨ζ₄, _, hζ₄_sq, hζ₄_mem⟩ := exists_zeta4_mem_divisionField W
  obtain ⟨g₀, hg₀_H, hg₀_nofix⟩ :=
    exists_galois_fixes_zeta4_no_fixed_twoTorsion W h2tor ζ₄ hζ₄_sq hζ₄_mem
  obtain ⟨σ₀, hσ₀⟩ := Kummer.Serre.lift_algEquiv_of_divisionField W 4 g₀
  have hfix_L : ∀ {x : AlgebraicClosure ℚ} (hx : x ∈ L), σ₀ x = (g₀ ⟨x, hx⟩ : AlgebraicClosure ℚ) :=
    fun hx ↦ by
      have h1 := congrArg (fun f : L ≃ₐ[ℚ] L ↦ (f ⟨_, hx⟩ : AlgebraicClosure ℚ)) hσ₀
      exact (AlgEquiv.restrictNormal_commutes σ₀ L ⟨_, hx⟩).symm.trans h1
  refine ⟨σ₀, fun ζ hζ ↦ ?_, fun P hP_tor hP_fix ↦ ?_⟩
  · have hroots : (ζ - 1) * (ζ + 1) * (ζ - ζ₄) * (ζ + ζ₄) = 0 := by linear_combination hζ - (ζ ^ 2 - 1) * hζ₄_sq
    have hσ₀_ζ₄ : σ₀ ζ₄ = ζ₄ := (hfix_L hζ₄_mem).trans (congrArg Subtype.val hg₀_H)
    rcases mul_eq_zero.mp hroots with h123 | h4
    · rcases mul_eq_zero.mp h123 with h12 | h3
      · rcases mul_eq_zero.mp h12 with h1 | h2
        · rw [sub_eq_zero.mp h1, map_one]
        · rw [eq_neg_of_add_eq_zero_left h2, map_neg, map_one]
      · rw [sub_eq_zero.mp h3, hσ₀_ζ₄]
    · rw [eq_neg_of_add_eq_zero_left h4, map_neg, hσ₀_ζ₄]
  · have h2P : (2 : ℤ) • P = 0 := by
      rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, natCast_zsmul]; exact hP_tor
    obtain ⟨Q0, hQ0⟩ := Kummer.Serre.exists_map_divisionField_eq W 4 <| by
      change (4 : ℤ) • P = 0; rw [show (4 : ℤ) = 2 * 2 by norm_num, mul_smul, h2P, zsmul_zero]
    let Q : AddSubgroup.torsionBy (W ⁄ L).toAffine.Point (2 : ℤ) :=
      ⟨Q0, Affine.Point.map_injective L.val (by
        change Affine.Point.map L.val ((2 : ℤ) • Q0) = Affine.Point.map L.val 0
        rw [map_zsmul, hQ0, h2P, Affine.Point.map_zero])⟩
    by_contra hP_ne
    have hQ_fix : Affine.Point.map g₀.toAlgHom Q.1 = Q.1 := Affine.Point.map_injective L.val <| by
      have hLσ : Affine.Point.map L.val (Affine.Point.map g₀.toAlgHom Q.1) =
          Affine.Point.map σ₀.toAlgHom (Affine.Point.map L.val Q.1) := by
        rw [Affine.Point.map_map, Affine.Point.map_map]
        exact congrArg (fun φ : L →ₐ[ℚ] AlgebraicClosure ℚ ↦ Affine.Point.map φ Q.1)
          (AlgHom.ext fun y ↦ (hfix_L y.2).symm)
      rw [hLσ, hQ0, hP_fix]
    exact hg₀_nofix Q (fun hQ0z ↦ by
      have h1 : Q0 = 0 := congrArg Subtype.val hQ0z
      exact hP_ne (by rw [← hQ0, h1, Affine.Point.map_zero])) hQ_fix

private lemma trace_eq_one_of_det_eq_one_no_fixed_zmod2
    (A : Matrix (Fin 2) (Fin 2) (ZMod 2)) (hdet : A.det = 1)
    (hnofix : ∀ v : Fin 2 → ZMod 2, A *ᵥ v = v → v = 0) :
    A.trace = 1 := by
  have hz2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := fun x ↦ by fin_cases x <;> [exact Or.inl rfl; exact Or.inr rfl]
  have hneg : ∀ x : ZMod 2, -x = x := by decide
  by_contra htr
  have htr0 : A.trace = 0 := (hz2 A.trace).resolve_right htr
  have ha11 : A 1 1 = A 0 0 := by
    have hsum : A 0 0 + A 1 1 = 0 := by simpa [Matrix.trace_fin_two] using htr0
    rw [eq_neg_of_add_eq_zero_right hsum, hneg]
  have hdet' : A 0 0 * A 0 0 - A 0 1 * A 1 0 = 1 := by simpa [Matrix.det_fin_two, ha11] using hdet
  rcases hz2 (A 0 0) with h00 | h00
  · have hprod : A 0 1 * A 1 0 = 1 := by rwa [h00, zero_mul, zero_sub, hneg] at hdet'
    rcases hz2 (A 0 1) with h01 | h01; · simp [h01] at hprod
    rcases hz2 (A 1 0) with h10 | h10; · simp [h10] at hprod
    exact absurd (congrFun (hnofix ![1, 1] (by
      ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, h00, ha11, h01, h10])) 0) one_ne_zero
  · have hprod : A 0 1 * A 1 0 = 0 := by rw [h00, one_mul] at hdet'; exact sub_eq_self.mp hdet'
    rcases mul_eq_zero.mp hprod with h01 | h10
    · exact absurd (congrFun (hnofix ![0, 1] (by
        ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, h00, ha11, h01])) 1) one_ne_zero
    · exact absurd (congrFun (hnofix ![1, 0] (by
        ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, h00, ha11, h10])) 0) one_ne_zero

private lemma matrix_det_sub_one {R : Type*} [CommRing R] (A : Matrix (Fin 2) (Fin 2) R) :
    (A - 1).det = A.det + 1 - A.trace := by
  simp [Matrix.det_fin_two, Matrix.trace_fin_two]
  ring

private lemma matrix_det_add_one {R : Type*} [CommRing R] (A : Matrix (Fin 2) (Fin 2) R) :
    (A + 1).det = A.det + 1 + A.trace := by
  simp [Matrix.det_fin_two, Matrix.trace_fin_two]
  ring

private lemma zmod_padicValNat_eq_of_eq_ne_zero {ℓ k n : ℕ} (hℓ : ℓ.Prime) (hn : 0 < n)
    {z : ZMod (ℓ ^ k)} (hz : z ≠ 0) (heq : (n : ZMod (ℓ ^ k)) = z) :
    padicValNat ℓ n = padicValNat ℓ z.val := by
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have : NeZero (ℓ ^ k) := ⟨pow_ne_zero _ hℓ.ne_zero⟩
  have hz_pos : 0 < z.val := Nat.pos_of_ne_zero fun h0 ↦ hz (by simpa [ZMod.val_eq_zero] using h0)
  have hk_lt : padicValNat ℓ z.val < k := Nat.lt_of_not_ge fun hle ↦
    absurd (Nat.le_of_dvd hz_pos ((multiplicity_dvd_iff_le hz_pos.ne').mpr (by rwa [← Nat.padicValNat_def])))
      (not_le.mpr (ZMod.val_lt z))
  have hdvd_diff : (((ℓ ^ k : ℕ) : ℤ)) ∣ (n : ℤ) - z.val :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by push_cast; rw [ZMod.natCast_zmod_val, heq, sub_self])
  have hdvd_iff : ∀ m ≤ k, ℓ ^ m ∣ n ↔ ℓ ^ m ∣ z.val := fun m hm ↦ by
    have hd : ((ℓ ^ m : ℕ) : ℤ) ∣ (n : ℤ) - z.val :=
      dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow ℓ hm)) hdvd_diff
    constructor <;> intro h <;> rw [← Int.natCast_dvd_natCast] at h ⊢
    · simpa using dvd_sub h hd
    · simpa using dvd_add hd h
  refine le_antisymm (Nat.lt_succ_iff.mp <| Nat.lt_of_not_ge fun hge ↦ ?_) ?_
  · have hle := (multiplicity_dvd_iff_le hz_pos.ne').mp ((hdvd_iff _ hk_lt).mp
      (by rw [multiplicity_dvd_iff_le hn.ne', ← Nat.padicValNat_def]; exact hge))
    rw [← Nat.padicValNat_def] at hle; omega
  · have hle := (multiplicity_dvd_iff_le hn.ne').mp
      ((hdvd_iff _ hk_lt.le).mpr (by rw [Nat.padicValNat_def]; exact pow_multiplicity_dvd ℓ z.val))
    rwa [← Nat.padicValNat_def] at hle

section GoodPrimeBounds

variable (E : EllipticModelℤ) {p : ℕ} [Fact p.Prime] (hp_good : E.HasGoodReductionAt p)
include hp_good

private lemma elliptic_frobeniusTrace_abs_sq_le_four_mul :
    (E.frobeniusTrace p) ^ 2 ≤ 4 * (p : ℤ) := by
  let W := E.toWeierstrassCurve (ZMod p)
  have : W.IsElliptic := E.isElliptic_zmod hp_good
  have h := W.frobeniusTrace_sq_le_four_mul_card
  rw [Nat.card_zmod] at h
  simpa only [EllipticModelℤ.frobeniusTrace, Fact.out, hp_good, ↓reduceDIte] using h

private lemma hasse_pos_and_not_dvd_of_ge_seven
    (hp7 : 7 ≤ p) (h_ne_pm1 : E.frobeniusTrace p ≠ 1 ∧ E.frobeniusTrace p ≠ -1) :
    0 < (p : ℤ) + 1 - E.frobeniusTrace p ∧
      0 < (p : ℤ) + 1 + E.frobeniusTrace p ∧
      ¬ p ∣ ((p : ℤ) + 1 - E.frobeniusTrace p).natAbs ∧
      ¬ p ∣ ((p : ℤ) + 1 + E.frobeniusTrace p).natAbs := by
  have hsq := elliptic_frobeniusTrace_abs_sq_le_four_mul E hp_good
  set a := E.frobeniusTrace p
  have hp_z : (7 : ℤ) ≤ p := by exact_mod_cast hp7
  have hbound : a ^ 2 < ((p : ℤ) - 1) ^ 2 := by nlinarith
  have ha_lt : a < (p : ℤ) - 1 := by nlinarith
  have hneg_ha_lt : -a < (p : ℤ) - 1 := by nlinarith
  have hndvd (ε : ℤ) (hpos : 0 < (p : ℤ) + 1 + ε * a) (hlt : (p : ℤ) + 1 + ε * a < 2 * p)
      (hne : ε * a ≠ -1) : ¬ p ∣ ((p : ℤ) + 1 + ε * a).natAbs := by
    rintro hdvd
    have hdz : (p : ℤ) ∣ (p : ℤ) + 1 + ε * a := by
      have := Int.natCast_dvd_natCast.mpr hdvd
      rwa [Int.natAbs_of_nonneg hpos.le] at this
    rcases hdz with ⟨k, hk⟩
    have : k = 1 := by nlinarith
    exact hne (by subst this; omega)
  refine ⟨by omega, by omega, ?_, ?_⟩
  · simpa [neg_one_mul, ← sub_eq_add_neg] using
      hndvd (-1) (by omega) (by omega) (fun h ↦ h_ne_pm1.1 (by omega))
  · simpa [one_mul] using hndvd 1 (by omega) (by omega) (fun h ↦ h_ne_pm1.2 (by omega))

end GoodPrimeBounds

private lemma pigeonhole_det_add_sub_ne_zero
    (ℓ e p : ℕ) (a : ℤ)
    (hℓ : ℓ.Prime) (hp7 : 7 ≤ p) (hcop_pℓ : Nat.Coprime p ℓ) (hsq : a ^ 2 ≤ 4 * (p : ℤ))
    (he : padicValNat ℓ
      (((p : ℤ) + 1 - a).natAbs * ((p : ℤ) + 1 + a).natAbs *
        ((p : ℤ) - 1 - a).natAbs * ((p : ℤ) - 1 + a).natAbs *
        ∏ j ∈ Finset.Icc 1 8, (p ^ j - 1)) < e)
    (B A : Matrix (Fin 2) (Fin 2) (ZMod (ℓ ^ e)))
    (hA_unit : IsUnit A.det) (hB_det : B.det = p) (hB_tr : B.trace = a) :
    ∃ n : Fin 11, (B ^ n.1 * A - 1).det ≠ 0 ∧ (B ^ n.1 * A + 1).det ≠ 0 := by
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have he_pos : 1 ≤ e := by omega
  have : NeZero (ℓ ^ e) := ⟨pow_ne_zero _ hℓ.ne_zero⟩
  have hp_z : (7 : ℤ) ≤ p := by exact_mod_cast hp7
  have hbound : a ^ 2 < ((p : ℤ) - 1) ^ 2 := by nlinarith
  have hpos₁ : 0 < (p : ℤ) + 1 - a := by nlinarith
  have hpos₂ : 0 < (p : ℤ) + 1 + a := by nlinarith
  have hpos₃ : 0 < (p : ℤ) - 1 - a := by nlinarith
  have hpos₄ : 0 < (p : ℤ) - 1 + a := by nlinarith
  by_contra hnone
  push Not at hnone
  let sZ : Bool → ℤ := fun b ↦ if b then 1 else -1
  have hsign : ∀ k : Fin 11, ∃ b : Bool,
      (B ^ k.1 * A).trace = (sZ b : ZMod (ℓ ^ e)) * (1 + A.det * (p : ZMod (ℓ ^ e)) ^ k.1) := by
    intro k
    have hdet_k : (B ^ k.1 * A).det = A.det * (p : ZMod (ℓ ^ e)) ^ k.1 := by
      rw [Matrix.det_mul, Matrix.det_pow, hB_det, mul_comm]
    by_cases hm : (B ^ k.1 * A - 1).det = 0
    · refine ⟨true, ?_⟩
      rw [matrix_det_sub_one, hdet_k] at hm
      simp only [sZ, ↓reduceIte, Int.cast_one, one_mul]; linear_combination -hm
    · refine ⟨false, ?_⟩
      have hp := hnone k hm
      rw [matrix_det_add_one, hdet_k] at hp
      simp only [sZ, Bool.false_eq_true, ↓reduceIte, Int.cast_neg, Int.cast_one]; linear_combination hp
  let bk : Fin 11 → Bool := fun k ↦ (hsign k).choose
  have hs_spec : ∀ k : Fin 11, (B ^ k.1 * A).trace =
      (sZ (bk k) : ZMod (ℓ ^ e)) * (1 + A.det * (p : ZMod (ℓ ^ e)) ^ k.1) :=
    fun k ↦ (hsign k).choose_spec
  let f : Fin 9 → Bool × Bool × Bool := fun i ↦
    (bk ⟨i.1, by omega⟩, bk ⟨i.1 + 1, by omega⟩, bk ⟨i.1 + 2, by omega⟩)
  obtain ⟨i₁, i₂, hi_ne, hi_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by decide)
  have hval_ne : i₁.1 ≠ i₂.1 := fun heq ↦ hi_ne (Fin.ext heq)
  let k : ℕ := min i₁.1 i₂.1
  let n : ℕ := max i₁.1 i₂.1
  have hkn : k < n := by omega
  have hn8 : n ≤ 8 := by omega
  have hfk_eq_fn : (bk ⟨k, by omega⟩, bk ⟨k + 1, by omega⟩, bk ⟨k + 2, by omega⟩) =
      (bk ⟨n, by omega⟩, bk ⟨n + 1, by omega⟩, bk ⟨n + 2, by omega⟩) := by
    rcases lt_or_gt_of_ne hval_ne with hlt | hlt
    · have hk1 : k = i₁.1 := min_eq_left hlt.le
      have hn1 : n = i₂.1 := max_eq_right hlt.le
      simpa only [f, hk1, hn1] using hi_eq
    · have hk1 : k = i₂.1 := min_eq_right hlt.le
      have hn1 : n = i₁.1 := max_eq_left hlt.le
      simpa only [f, hk1, hn1] using hi_eq.symm
  have hb₀ : bk ⟨k, by omega⟩ = bk ⟨n, by omega⟩ := congrArg Prod.fst hfk_eq_fn
  have hb₁ : bk ⟨k + 1, by omega⟩ = bk ⟨n + 1, by omega⟩ := congrArg (fun t ↦ t.2.1) hfk_eq_fn
  have hb₂ : bk ⟨k + 2, by omega⟩ = bk ⟨n + 2, by omega⟩ := congrArg (fun t ↦ t.2.2) hfk_eq_fn
  have hrec : ∀ (m : ℕ) (hm : m + 2 < 11),
      ((sZ (bk ⟨m + 2, hm⟩) : ZMod (ℓ ^ e)) - (a : ZMod (ℓ ^ e)) * sZ (bk ⟨m + 1, by omega⟩) +
          (p : ZMod (ℓ ^ e)) * sZ (bk ⟨m, by omega⟩)) +
        A.det * (p : ZMod (ℓ ^ e)) ^ (m + 1) *
          ((sZ (bk ⟨m + 2, hm⟩) : ZMod (ℓ ^ e)) * (p : ZMod (ℓ ^ e)) -
            (a : ZMod (ℓ ^ e)) * sZ (bk ⟨m + 1, by omega⟩) + sZ (bk ⟨m, by omega⟩)) = 0 := fun m hm ↦ by
    have hCH := cayley_hamilton_twoByTwo B
    rw [hB_det, hB_tr] at hCH
    have hmul := congrArg (· * (B ^ m * A)) hCH
    rw [Matrix.zero_mul, Matrix.add_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul,
      show (B * B) * (B ^ m * A) = B ^ (m + 2) * A by
        rw [Matrix.mul_assoc B B _, ← Matrix.mul_assoc B (B ^ m) A, ← pow_succ' B m, ← Matrix.mul_assoc, ← pow_succ' B (m + 1)],
      show B * (B ^ m * A) = B ^ (m + 1) * A by rw [← Matrix.mul_assoc B (B ^ m) A, ← pow_succ' B m]] at hmul
    have htr := congrArg Matrix.trace hmul
    simp only [Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_zero, smul_eq_mul] at htr
    rw [hs_spec ⟨m + 2, hm⟩, hs_spec ⟨m + 1, by omega⟩, hs_spec ⟨m, by omega⟩] at htr
    linear_combination htr
  have hk_rec := hrec k (by omega)
  have hn_rec := hrec n (by omega)
  rw [← hb₀, ← hb₁, ← hb₂] at hn_rec
  have hsub_rec : (A.det * (p : ZMod (ℓ ^ e)) ^ (k + 1)) * (((p : ZMod (ℓ ^ e)) ^ (n - k) - 1) *
      ((sZ (bk ⟨k + 2, by omega⟩) : ZMod (ℓ ^ e)) * (p : ZMod (ℓ ^ e)) -
        (a : ZMod (ℓ ^ e)) * sZ (bk ⟨k + 1, by omega⟩) + sZ (bk ⟨k, by omega⟩))) = 0 := by
    rw [show (p : ZMod (ℓ ^ e)) ^ (n + 1) = (p : ZMod (ℓ ^ e)) ^ (k + 1) * (p : ZMod (ℓ ^ e)) ^ (n - k) by
      rw [← pow_add, show k + 1 + (n - k) = n + 1 by omega]] at hn_rec
    linear_combination hn_rec - hk_rec
  have hp_unit : IsUnit (p : ZMod (ℓ ^ e)) := ⟨ZMod.unitOfCoprime p (hcop_pℓ.pow_right e), ZMod.coe_unitOfCoprime p _⟩
  have hzero_zmod := (hA_unit.mul (hp_unit.pow (k + 1))).mul_right_eq_zero.mp hsub_rec
  have hdvd_nat : ℓ ^ e ∣ (p ^ (n - k) - 1) *
      (sZ (bk ⟨k + 2, by omega⟩) * (p : ℤ) - a * sZ (bk ⟨k + 1, by omega⟩) + sZ (bk ⟨k, by omega⟩)).natAbs := by
    have hzero_int : ((((p ^ (n - k) - 1 : ℕ) : ℤ) *
        (sZ (bk ⟨k + 2, by omega⟩) * (p : ℤ) - a * sZ (bk ⟨k + 1, by omega⟩) + sZ (bk ⟨k, by omega⟩)) : ℤ) :
        ZMod (ℓ ^ e)) = 0 := by
      push_cast [Nat.cast_sub (Nat.one_le_pow (n - k) p (by omega))]; exact hzero_zmod
    simpa [Int.natAbs_mul] using Int.natAbs_dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ (ℓ ^ e)).mp hzero_int)
  have hdvd_lin : (sZ (bk ⟨k + 2, by omega⟩) * (p : ℤ) -
      a * sZ (bk ⟨k + 1, by omega⟩) + sZ (bk ⟨k, by omega⟩)).natAbs ∣
      ((p : ℤ) + 1 - a).natAbs * ((p : ℤ) + 1 + a).natAbs *
        ((p : ℤ) - 1 - a).natAbs * ((p : ℤ) - 1 + a).natAbs := by
    have hsZ_pm : ∀ b : Bool, sZ b = 1 ∨ sZ b = -1 := fun b ↦ by cases b <;> simp [sZ]
    have hdvd_pm : ∀ (ε δ : ℤ), (ε = 1 ∨ ε = -1) → (δ = 1 ∨ δ = -1) →
        ((p : ℤ) + ε + δ * a).natAbs ∣ ((p : ℤ) + 1 - a).natAbs * ((p : ℤ) + 1 + a).natAbs *
          ((p : ℤ) - 1 - a).natAbs * ((p : ℤ) - 1 + a).natAbs := by
      rintro ε δ (rfl | rfl) (rfl | rfl) <;> simp only [one_mul, neg_mul, ← sub_eq_add_neg]
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
      · exact dvd_mul_left _ _
      · exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    set c₂ := sZ (bk ⟨k + 2, by omega⟩); set c₁ := sZ (bk ⟨k + 1, by omega⟩); set c₀ := sZ (bk ⟨k, by omega⟩)
    have hc₂' : c₂ = 1 ∨ c₂ = -1 := hsZ_pm _
    have hc₁' : c₁ = 1 ∨ c₁ = -1 := hsZ_pm _
    have hc₀' : c₀ = 1 ∨ c₀ = -1 := hsZ_pm _
    rcases hc₂' with hc₂ | hc₂ <;>
    · have hc2a : c₂.natAbs = 1 := by rw [hc₂]; rfl
      rw [show c₂ * (p : ℤ) - a * c₁ + c₀ = c₂ * ((p : ℤ) + c₂ * c₀ + -(c₂ * c₁) * a) by rw [hc₂]; ring,
        Int.natAbs_mul, hc2a, one_mul]
      refine hdvd_pm _ _ (by rcases hc₀' with h0 | h0 <;> rw [hc₂, h0] <;> simp)
        (by rcases hc₁' with h1 | h1 <;> rw [hc₂, h1] <;> simp)
  set N_prod := ((p : ℤ) + 1 - a).natAbs * ((p : ℤ) + 1 + a).natAbs *
    ((p : ℤ) - 1 - a).natAbs * ((p : ℤ) - 1 + a).natAbs * ∏ j ∈ Finset.Icc 1 8, (p ^ j - 1)
  have hN_pos : 0 < N_prod := mul_pos (mul_pos (mul_pos (mul_pos (by omega) (by omega)) (by omega)) (by omega))
    (Finset.prod_pos fun j hj ↦ Nat.sub_pos_of_lt (one_lt_pow₀ (by omega) (by have := (Finset.mem_Icc.mp hj).1; omega)))
  have hle_val := (multiplicity_dvd_iff_le hN_pos.ne').mp <| dvd_trans hdvd_nat <| by
    rw [mul_comm (p ^ (n - k) - 1)]
    exact mul_dvd_mul hdvd_lin (Finset.dvd_prod_of_mem _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
  rw [← Nat.padicValNat_def] at hle_val; omega

section NonCMExtend

variable (E : EllipticModelℤ) (hncm : E.IsNonCM)
include hncm

private lemma exists_det_pm_one_ne_zero_extend
    (L : IntermediateField ℚ (AlgebraicClosure ℚ)) [FiniteDimensional ℚ L] [IsGalois ℚ L]
    (σ_prev : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)
    (ℓ : ℕ) (hℓ_pr : ℓ.Prime) :
    ∃ (e : ℕ) (_he : 1 ≤ e) (σ_next : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ),
      (∀ x ∈ L, σ_next x = σ_prev x) ∧
      ∀ [NeZero (ℓ ^ e)]
        (b_ℓ : Module.Basis (Fin 2) (ZMod (ℓ ^ e))
          (AddSubgroup.torsionBy ((E.toWeierstrassCurve ℚ) ⁄ (AlgebraicClosure ℚ)).toAffine.Point ((ℓ ^ e : ℕ) : ℤ))),
        ((Kummer.Serre.galRepGL (E.toWeierstrassCurve ℚ) (ℓ ^ e) b_ℓ σ_next).val - 1).det ≠ 0 ∧
        ((Kummer.Serre.galRepGL (E.toWeierstrassCurve ℚ) (ℓ ^ e) b_ℓ σ_next).val + 1).det ≠ 0 := by
  classical
  let W := E.toWeierstrassCurve ℚ
  have : W.IsElliptic := E.isElliptic_of_charZero
  let Wbar := W ⁄ (AlgebraicClosure ℚ)
  have : NumberField L := ⟨⟩
  have hinf := NumberField.Chebotarev.infinite_frobeniusPrimeSet ℚ L (ConjClasses.mk (1 : L ≃ₐ[ℚ] L))
  let N_bad := max 7 (max ℓ (mestreBadConst E).natAbs)
  have hbad_fin : {v : HeightOneSpectrum (𝓞 ℚ) | Ideal.absNorm v.asIdeal ≤ N_bad}.Finite :=
    Set.Finite.preimage Rat.HeightOneSpectrum.absNorm_asIdeal_injective.injOn (Set.finite_le_nat N_bad)
  obtain ⟨v, hv_frob, hv_not_bad⟩ := (hinf.sdiff hbad_fin).nonempty
  set p := Ideal.absNorm v.asIdeal
  have hp_gt_bad : N_bad < p := Nat.lt_of_not_ge hv_not_bad
  have hp_prime : p.Prime := by
    simpa only [p, Rat.HeightOneSpectrum.absNorm_asIdeal] using Rat.HeightOneSpectrum.prime_natGenerator v
  have hp7 : 7 ≤ p := (le_max_left _ _).trans hp_gt_bad.le
  have hp_gt_ℓ : ℓ < p := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hp_gt_bad
  have hp_not_dvd_bad : ¬ ((p : ℤ) ∣ mestreBadConst E) := by
    have h_ab := nonCM_imp_ab_ne_zero E hncm
    exact not_dvd_mestreBadConst_of_le h_ab.1 h_ab.2 <|
      Nat.succ_le_of_lt <| lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hp_gt_bad
  have hp_good : E.HasGoodReductionAt p :=
    (elliptic_hasGoodReductionAt_of_not_dvd_mestreBadConst hp_prime hp_not_dvd_bad).2.1
  obtain ⟨Q_L, hQ_L_arith⟩ := NumberField.Chebotarev.exists_isArithFrobAt_of_mem_frobeniusPrimeSet_mk hv_frob
  let Q_L_spec : HeightOneSpectrum (𝓞 L) := ⟨Q_L.1, Q_L.2.1, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q_L.1⟩
  have : Q_L_spec.asIdeal.LiesOver v.asIdeal := Q_L.2.2
  have hnorm_QL : Ideal.absNorm Q_L_spec.asIdeal = p :=
    absNorm_eq_of_isArithFrobAt_one v Q_L_spec hQ_L_arith
  have : Fact p.Prime := ⟨hp_prime⟩
  have hsq : (E.frobeniusTrace p) ^ 2 ≤ 4 * (p : ℤ) :=
    elliptic_frobeniusTrace_abs_sq_le_four_mul E hp_good
  let N_prod := ((p : ℤ) + 1 - E.frobeniusTrace p).natAbs * ((p : ℤ) + 1 + E.frobeniusTrace p).natAbs *
    ((p : ℤ) - 1 - E.frobeniusTrace p).natAbs * ((p : ℤ) - 1 + E.frobeniusTrace p).natAbs *
    ∏ j ∈ Finset.Icc 1 8, (p ^ j - 1)
  let e : ℕ := padicValNat ℓ N_prod + 1
  have he_ge1 : 1 ≤ e := Nat.le_add_left 1 _
  have he_lt : padicValNat ℓ N_prod < e := Nat.lt_succ_self _
  have : NeZero (ℓ ^ e) := ⟨pow_ne_zero _ hℓ_pr.ne_zero⟩
  have hp_not_dvd_ℓe : ¬ p ∣ ℓ ^ e := fun hdvd ↦
    Nat.not_dvd_of_pos_of_lt hℓ_pr.pos hp_gt_ℓ (hp_prime.dvd_of_dvd_pow hdvd)
  let K := Kummer.Serre.divisionField W (ℓ ^ e)
  let K' := L ⊔ K
  have : FiniteDimensional ℚ K' := IntermediateField.finiteDimensional_sup L K
  have : NumberField K' := ⟨⟩
  have : Normal ℚ K' := inferInstance
  have : IsGalois ℚ K' :=
    { to_isSeparable := Algebra.IsAlgebraic.isSeparable_of_perfectField, to_normal := inferInstance }
  obtain ⟨Q_K'_id, hQ_K'_prime, hQ_K'_lies, τ_K', hτ_K'_arith, hτ_K'_fix⟩ :
      ∃ (Q_K'_id : Ideal (𝓞 K')) (_ : Q_K'_id.IsPrime) (_ : Q_K'_id.LiesOver v.asIdeal)
        (τ_K' : K' ≃ₐ[ℚ] K'),
        _root_.IsArithFrobAt (𝓞 ℚ) τ_K' Q_K'_id ∧
        (∀ x (hx : x ∈ L), (τ_K' ⟨x, (le_sup_left : L ≤ K') hx⟩ : AlgebraicClosure ℚ) = x) := by
    let incl : L →ₐ[ℚ] K' := IntermediateField.inclusion le_sup_left
    let _ : Algebra L K' := incl.toRingHom.toAlgebra
    have : IsScalarTower ℚ L K' := IsScalarTower.of_algebraMap_eq fun c ↦ (incl.commutes c).symm
    have : IsGalois L K' := IsGalois.tower_top_of_isGalois ℚ L K'
    obtain ⟨Q_K'_id, -, hQ_K'_prime, hQ_K'_lies⟩ :=
      Ideal.exists_ideal_over_prime_of_isIntegral Q_L_spec.asIdeal (⊥ : Ideal (𝓞 K'))
        (by simp [Ideal.comap_bot_of_injective _ (FaithfulSMul.algebraMap_injective (𝓞 L) (𝓞 K'))])
    have : Q_K'_id.IsPrime := hQ_K'_prime
    have : Q_K'_id.LiesOver Q_L_spec.asIdeal := ⟨hQ_K'_lies.symm⟩
    have hLies_v : Q_K'_id.LiesOver v.asIdeal := Ideal.LiesOver.trans Q_K'_id Q_L_spec.asIdeal v.asIdeal
    have hbot : Q_K'_id ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot Q_L_spec.ne_bot Q_K'_id
    obtain ⟨τ_rel, hτ_rel⟩ := NumberField.exists_isArithFrobAt L Q_K'_id hbot
    have : Q_L_spec.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) :=
      Rat.HeightOneSpectrum.liesOver_span_absNorm v Q_L_spec.asIdeal
    let τ_K' : K' ≃ₐ[ℚ] K' := τ_rel.restrictScalars ℚ
    have hτ_K'_arith : _root_.IsArithFrobAt (𝓞 ℚ) τ_K' Q_K'_id :=
      (Ideal.isArithFrobAt_ringOfIntegers_rat_iff τ_K' Q_K'_id).mpr
        (NumberField.isArithFrobAt_int_of_absNorm_eq Q_L_spec.asIdeal hnorm_QL Q_K'_id hτ_rel)
    exact ⟨Q_K'_id, hQ_K'_prime, hLies_v, τ_K', hτ_K'_arith,
      fun x hx ↦ congrArg Subtype.val (τ_rel.commutes ⟨x, hx⟩)⟩
  have : Normal ℚ (AlgebraicClosure ℚ) :=
    normal_iff.mpr fun x ↦ ⟨(Algebra.IsAlgebraic.isAlgebraic x).isIntegral, IsAlgClosed.splits _⟩
  obtain ⟨τ, hτ_res⟩ := AlgEquiv.restrictNormalHom_surjective (F := ℚ) (K₁ := K') (E := AlgebraicClosure ℚ) τ_K'
  have hτ_fix_L : ∀ x ∈ L, τ x = x := fun x hx ↦ by
    have h1 := AlgEquiv.restrictNormal_commutes τ K' ⟨x, (le_sup_left : L ≤ K') hx⟩
    change (AlgEquiv.restrictNormalHom K' τ ⟨x, (le_sup_left : L ≤ K') hx⟩ : AlgebraicClosure ℚ) = τ x at h1
    rw [hτ_res] at h1
    exact h1.symm.trans (hτ_K'_fix x hx)
  obtain ⟨b_ℓ0⟩ := WeierstrassCurve.nonempty_basis_torsionBy Wbar (ℓ ^ e)
    (Nat.cast_ne_zero.mpr (NeZero.ne (ℓ ^ e)))
  have hB_det_tr : (Kummer.Serre.galRepGL W (ℓ ^ e) b_ℓ0 τ).val.det = p ∧
      (Kummer.Serre.galRepGL W (ℓ ^ e) b_ℓ0 τ).val.trace = E.frobeniusTrace p := by
    let inclK : K →ₐ[ℚ] K' := IntermediateField.inclusion le_sup_right
    let _ : Algebra K K' := inclK.toRingHom.toAlgebra
    have : IsScalarTower ℚ K K' := IsScalarTower.of_algebraMap_eq fun c ↦ (inclK.commutes c).symm
    have : Q_K'_id.IsPrime := hQ_K'_prime
    have : Q_K'_id.LiesOver v.asIdeal := hQ_K'_lies
    let Q_K : HeightOneSpectrum (𝓞 K) :=
      ⟨Q_K'_id.under (𝓞 K), inferInstance, Ideal.under_ne_bot (𝓞 K) (Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q_K'_id)⟩
    have : Q_K.asIdeal.LiesOver v.asIdeal :=
      ⟨by rw [Ideal.LiesOver.over (P := Q_K'_id) (p := v.asIdeal), Ideal.under_under]⟩
    have hτ_K_arith : _root_.IsArithFrobAt (𝓞 ℚ) (τ_K'.restrictNormal K) Q_K.asIdeal :=
      hτ_K'_arith.restrictNormal
    have hres_eq : Kummer.Serre.restrictToDivisionField W (ℓ ^ e) τ = τ_K'.restrictNormal K :=
      AlgEquiv.ext fun x ↦ Subtype.ext <| by
        have h1 := AlgEquiv.restrictNormal_commutes τ K x
        have h2 := AlgEquiv.restrictNormal_commutes τ K' ⟨x.1, (le_sup_right : K ≤ K') x.2⟩
        have h3 := AlgEquiv.restrictNormal_commutes τ_K' K x
        change (AlgEquiv.restrictNormalHom K τ x : AlgebraicClosure ℚ) = τ x.1 at h1
        change (AlgEquiv.restrictNormalHom K' τ ⟨x.1, (le_sup_right : K ≤ K') x.2⟩ : AlgebraicClosure ℚ) = τ x.1 at h2
        rw [hτ_res] at h2; exact h1.trans (h2.symm.trans (congrArg Subtype.val h3.symm))
    rw [Kummer.Serre.galRepGL_eq_divisionFieldRepGL_comp, hres_eq]
    exact Kummer.Serre.frobenius_charpoly_trace_det E (ℓ ^ e) b_ℓ0 Q_K hτ_K_arith hp_good hp_not_dvd_ℓe
  have hcop_pℓ : Nat.Coprime p ℓ := hp_prime.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hℓ_pr.pos hp_gt_ℓ)
  have hA_unit : IsUnit (Kummer.Serre.galRepGL W (ℓ ^ e) b_ℓ0 σ_prev).val.det :=
    Matrix.isUnit_det_of_left_inverse (Kummer.Serre.galRepGL W (ℓ ^ e) b_ℓ0 σ_prev).inv_mul
  obtain ⟨n, hnm, hnp⟩ := pigeonhole_det_add_sub_ne_zero ℓ e p (E.frobeniusTrace p) hℓ_pr hp7
    hcop_pℓ hsq he_lt (Kummer.Serre.galRepGL W (ℓ ^ e) b_ℓ0 τ).val
    (Kummer.Serre.galRepGL W (ℓ ^ e) b_ℓ0 σ_prev).val hA_unit hB_det_tr.1 hB_det_tr.2
  refine ⟨e, he_ge1, τ ^ n.1 * σ_prev, ?_, ?_⟩
  · intro x hx
    change (τ ^ n.1) (σ_prev x) = σ_prev x
    have hσx : σ_prev x ∈ L := by
      have : Normal ℚ L := inferInstance
      have hcomm := AlgEquiv.restrictNormal_commutes σ_prev L ⟨x, hx⟩
      change (AlgEquiv.restrictNormal σ_prev L ⟨x, hx⟩ : AlgebraicClosure ℚ) = σ_prev x at hcomm
      exact hcomm ▸ (AlgEquiv.restrictNormal σ_prev L ⟨x, hx⟩).2
    clear hB_det_tr hnm hnp
    induction n.1 with
    | zero => rfl
    | succ k ih => rw [pow_succ, AlgEquiv.mul_apply, hτ_fix_L _ hσx, ih]
  · intro _ b_ℓ
    obtain ⟨P, hP_all⟩ := Kummer.Serre.galRepGL_conj_basis W (ℓ ^ e) b_ℓ0 b_ℓ
    let G0 := (Kummer.Serre.galRepGL W (ℓ ^ e) b_ℓ0 (τ ^ n.1 * σ_prev)).val
    have hG0 : G0 = (Kummer.Serre.galRepGL W (ℓ ^ e) b_ℓ0 τ).val ^ n.1 *
        (Kummer.Serre.galRepGL W (ℓ ^ e) b_ℓ0 σ_prev).val := by
      dsimp only [G0]; rw [map_mul, map_pow, Units.val_mul, Units.val_pow_eq_pow_val]
    have hPmul : P.val * P⁻¹.val = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    have hPdet : P.val.det * P⁻¹.val.det = 1 := by rw [← Matrix.det_mul, hPmul, Matrix.det_one]
    have hP_val : (Kummer.Serre.galRepGL W (ℓ ^ e) b_ℓ (τ ^ n.1 * σ_prev)).val = P.val * G0 * P⁻¹.val := by
      rw [hP_all _, Units.val_mul, Units.val_mul]
    exact ⟨by rw [hP_val, show P.val * G0 * P⁻¹.val - 1 = P.val * (G0 - 1) * P⁻¹.val by
          rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hPmul],
        Matrix.det_mul, Matrix.det_mul, mul_right_comm, hPdet, one_mul, hG0]; exact hnm,
      by rw [hP_val, show P.val * G0 * P⁻¹.val + 1 = P.val * (G0 + 1) * P⁻¹.val by
          rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hPmul],
        Matrix.det_mul, Matrix.det_mul, mul_right_comm, hPdet, one_mul, hG0]; exact hnp⟩

private lemma exists_sigma_base_odd_primes
    (U : Finset ℕ) (hU : ∀ ℓ ∈ U, ℓ.Prime ∧ ℓ ≠ 2)
    (σ₀ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) :
    ∃ (M₀ : ℕ) (σ_base : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ),
      4 ∣ M₀ ∧ 1 ≤ M₀ ∧ (∀ p : ℕ, p.Prime → p ∣ M₀ → p = 2 ∨ p ∈ U) ∧
      (∀ x ∈ Kummer.Serre.divisionField (E.toWeierstrassCurve ℚ) 4, σ_base x = σ₀ x) ∧
      ∀ ℓ ∈ U, ∃ (e : ℕ) (_hdvd : ℓ ^ e ∣ M₀), 1 ≤ e ∧
        ∀ [NeZero (ℓ ^ e)]
          (b_ℓ : Module.Basis (Fin 2) (ZMod (ℓ ^ e))
            (AddSubgroup.torsionBy ((E.toWeierstrassCurve ℚ) ⁄ (AlgebraicClosure ℚ)).toAffine.Point ((ℓ ^ e : ℕ) : ℤ))),
          ((Kummer.Serre.galRepGL (E.toWeierstrassCurve ℚ) (ℓ ^ e) b_ℓ σ_base).val - 1).det ≠ 0 ∧
          ((Kummer.Serre.galRepGL (E.toWeierstrassCurve ℚ) (ℓ ^ e) b_ℓ σ_base).val + 1).det ≠ 0 := by
  classical
  let W := E.toWeierstrassCurve ℚ
  have : W.IsElliptic := E.isElliptic_of_charZero
  have hrec : ∃ (M₀ : ℕ) (L : IntermediateField ℚ (AlgebraicClosure ℚ))
      (σ_base : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ),
      FiniteDimensional ℚ L ∧ IsGalois ℚ L ∧
      Kummer.Serre.divisionField W 4 ≤ L ∧
      4 ∣ M₀ ∧ 1 ≤ M₀ ∧ (∀ p : ℕ, p.Prime → p ∣ M₀ → p = 2 ∨ p ∈ U) ∧
      (∀ x ∈ Kummer.Serre.divisionField W 4, σ_base x = σ₀ x) ∧
      ∀ ℓ ∈ U, ∃ (e : ℕ) (_hdvd : ℓ ^ e ∣ M₀), 1 ≤ e ∧
        Kummer.Serre.divisionField W (ℓ ^ e) ≤ L ∧
        ∀ [NeZero (ℓ ^ e)]
          (b_ℓ : Module.Basis (Fin 2) (ZMod (ℓ ^ e))
            (AddSubgroup.torsionBy (W ⁄ (AlgebraicClosure ℚ)).toAffine.Point ((ℓ ^ e : ℕ) : ℤ))),
          ((Kummer.Serre.galRepGL W (ℓ ^ e) b_ℓ σ_base).val - 1).det ≠ 0 ∧
          ((Kummer.Serre.galRepGL W (ℓ ^ e) b_ℓ σ_base).val + 1).det ≠ 0 := by
    induction U using Finset.induction_on with
    | empty =>
      refine ⟨4, Kummer.Serre.divisionField W 4, σ₀, inferInstance, inferInstance, le_rfl,
        dvd_rfl, by omega, ?_, fun _ _ ↦ rfl, fun _ h ↦ absurd h (Finset.notMem_empty _)⟩
      intro p hp hdvd
      exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
        (hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 by simpa using hdvd)))
    | @insert ℓ T hℓT ih =>
      obtain ⟨M_prev, L_prev, σ_prev, hfin_prev, hgal_prev, h4_L, h4_prev, hM_prev_pos,
        hprime_prev, hfix4_prev, hodd_prev⟩ := ih fun r hr ↦ hU r (Finset.mem_insert_of_mem hr)
      have hℓ_pr : ℓ.Prime := (hU ℓ (Finset.mem_insert_self ℓ T)).1
      obtain ⟨e, he1, σ_next, hfix_prev, hℓ_spec⟩ :=
        exists_det_pm_one_ne_zero_extend E hncm L_prev σ_prev ℓ hℓ_pr
      have : NeZero (ℓ ^ e) := ⟨pow_ne_zero _ hℓ_pr.ne_zero⟩
      let K_ℓ := Kummer.Serre.divisionField W (ℓ ^ e)
      let L_next := L_prev ⊔ K_ℓ
      have : Normal ℚ L_next := inferInstance
      refine ⟨M_prev * ℓ ^ e, L_next, σ_next, IntermediateField.finiteDimensional_sup L_prev K_ℓ,
        { to_isSeparable := Algebra.IsAlgebraic.isSeparable_of_perfectField, to_normal := inferInstance },
        h4_L.trans le_sup_left, dvd_mul_of_dvd_left h4_prev _,
        mul_pos hM_prev_pos (pow_pos hℓ_pr.pos _), ?_, ?_, ?_⟩
      · intro p hp hdvd
        rcases hp.dvd_mul.mp hdvd with hp_M | hp_pow
        · exact (hprime_prev p hp hp_M).imp_right Finset.mem_insert_of_mem
        · exact Or.inr (by
            rw [(Nat.prime_dvd_prime_iff_eq hp hℓ_pr).mp (hp.dvd_of_dvd_pow hp_pow)]
            exact Finset.mem_insert_self ℓ T)
      · intro x hx; rw [hfix_prev x (h4_L hx)]; exact hfix4_prev x hx
      · intro r hr
        rcases Finset.mem_insert.mp hr with heq | hrT
        · subst heq; exact ⟨e, dvd_mul_left (r ^ e) M_prev, he1, le_sup_right, hℓ_spec⟩
        · obtain ⟨e_r, hdvd_r, he_r1, hK_L, hr_spec⟩ := hodd_prev r hrT
          refine ⟨e_r, dvd_mul_of_dvd_left hdvd_r _, he_r1, hK_L.trans le_sup_left, fun b_r ↦ ?_⟩
          have hres : Kummer.Serre.restrictToDivisionField W (r ^ e_r) σ_next =
              Kummer.Serre.restrictToDivisionField W (r ^ e_r) σ_prev :=
            AlgEquiv.ext fun x ↦ Subtype.ext <| (AlgEquiv.restrictNormal_commutes σ_next _ x).trans
              ((hfix_prev x.1 (hK_L x.2)).trans (AlgEquiv.restrictNormal_commutes σ_prev _ x).symm)
          have hgal_eq : Kummer.Serre.galRepGL W (r ^ e_r) b_r σ_next =
              Kummer.Serre.galRepGL W (r ^ e_r) b_r σ_prev := Units.ext <| by
            rw [Kummer.Serre.coe_galRepGL, Kummer.Serre.coe_galRepGL]; congr 1; ext P
            exact congrArg Subtype.val (Kummer.Serre.torsionLinearEquiv_eq_of_restrict_eq W (r ^ e_r) σ_next σ_prev hres P)
          rw [hgal_eq]; exact hr_spec b_r
  obtain ⟨M₀, _, σ_base, _, _, _, h4, hM₀, hpr, hfix4, hodd⟩ := hrec
  exact ⟨M₀, σ_base, h4, hM₀, hpr, hfix4, fun ℓ hℓ ↦
    let ⟨e, hdvd, he1, _, hspec⟩ := hodd ℓ hℓ; ⟨e, hdvd, he1, hspec⟩⟩

/-- Base Galois automorphism, modulus `M₀`, and basis `b₀` with det 1 mod 4 and odd trace. -/
private lemma lemma_7_8_base_matrix
    (h2tor : ∀ T : (E.toWeierstrassCurve ℚ).toAffine.Point, (2 : ℕ) • T = 0 → T = 0)
    (B_E : ℕ) (hBE_5 : 5 ≤ B_E) (P_odd : Finset ℕ)
    (hP_odd : ∀ ℓ ∈ P_odd, ℓ.Prime ∧ ℓ ≠ 2)
    (hP_odd_le : ∀ ℓ ∈ P_odd, ℓ ≤ B_E) :
    ∃ (M₀ : ℕ) (σ_base : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)
      (b₀ : Module.Basis (Fin 2) (ZMod M₀)
        (AddSubgroup.torsionBy
          ((E.toWeierstrassCurve ℚ) ⁄ (AlgebraicClosure ℚ)).toAffine.Point (M₀ : ℤ))),
      4 ∣ M₀ ∧ 1 ≤ M₀ ∧ (∀ p : ℕ, p.Prime → p ∣ M₀ → p ≤ B_E) ∧
      (∀ ℓ ∈ P_odd, ∃ (e : ℕ) (_hdvd : ℓ ^ e ∣ M₀), 1 ≤ e ∧
        ∀ [NeZero (ℓ ^ e)]
          (b_ℓ : Module.Basis (Fin 2) (ZMod (ℓ ^ e))
            (AddSubgroup.torsionBy
              ((E.toWeierstrassCurve ℚ) ⁄ (AlgebraicClosure ℚ)).toAffine.Point
              ((ℓ ^ e : ℕ) : ℤ))),
          ((Kummer.Serre.galRepGL (E.toWeierstrassCurve ℚ) (ℓ ^ e) b_ℓ σ_base).val - 1).det
            ≠ 0 ∧
          ((Kummer.Serre.galRepGL (E.toWeierstrassCurve ℚ) (ℓ ^ e) b_ℓ σ_base).val + 1).det
            ≠ 0) ∧
      ∀ [NeZero M₀] (h4 : 4 ∣ M₀),
        ((Kummer.Serre.galRepGL (E.toWeierstrassCurve ℚ) M₀ b₀ σ_base).val.det.val :
            ZMod 4) = 1 ∧
          ((Kummer.Serre.galRepGL (E.toWeierstrassCurve ℚ) M₀ b₀ σ_base).val.map
            (ZMod.castHom (dvd_trans (by norm_num) h4) (ZMod 2))).trace = 1 := by
  classical
  let W := E.toWeierstrassCurve ℚ
  have : W.IsElliptic := E.isElliptic_of_charZero
  let Wbar := W ⁄ (AlgebraicClosure ℚ)
  obtain ⟨σ₀, hσ₀_mu4, hσ₀_two⟩ :=
    exists_algEquiv_fixes_mu4_no_fixed_twoTorsion E h2tor
  obtain ⟨M₀, σ_base, h4_dvd_M₀, hM₀_ge1, hprime_M₀, hfix4, hodd_M₀⟩ :=
    exists_sigma_base_odd_primes E hncm P_odd hP_odd σ₀
  have hM₀_pos : 0 < M₀ := by omega
  have : NeZero M₀ := ⟨hM₀_pos.ne'⟩
  have hlt_M₀ : ∀ p : ℕ, p.Prime → p ∣ M₀ → p ≤ B_E := fun p hp hdvd ↦ by
    rcases hprime_M₀ p hp hdvd with rfl | hP
    · omega
    · exact hP_odd_le p hP
  have hσbase_mu4 : ∀ ζ : AlgebraicClosure ℚ, ζ ^ 4 = 1 → σ_base ζ = ζ :=
    fun ζ hζ ↦ by
      rw [hfix4 ζ (root4_mem_divisionField W hζ)]
      exact hσ₀_mu4 ζ hζ
  have hσbase_two : ∀ P : Wbar.toAffine.Point,
      (2 : ℕ) • P = 0 → Affine.Point.map σ_base.toAlgHom P = P → P = 0 :=
    fun P hP2 hPfix ↦ by
      have hP4 : P ∈ AddSubgroup.torsionBy Wbar.toAffine.Point (4 : ℤ) := by
        change (4 : ℤ) • P = 0
        rw [show (4 : ℤ) = ((2 * 2 : ℕ) : ℤ) from by norm_num, natCast_zsmul, mul_nsmul',
          hP2, nsmul_zero]
      have hsig : ∀ (Q : Wbar.toAffine.Point),
          Q ∈ AddSubgroup.torsionBy Wbar.toAffine.Point (4 : ℤ) →
          Affine.Point.map σ_base.toAlgHom Q = Affine.Point.map σ₀.toAlgHom Q :=
        fun Q hQ4 ↦
          congrArg Subtype.val
            (Kummer.Serre.torsionLinearEquiv_eq_of_restrict_eq W 4 σ_base σ₀
              (AlgEquiv.ext fun x ↦ Subtype.ext <|
                (AlgEquiv.restrictNormal_commutes σ_base _ x).trans
                  ((hfix4 x.1 x.2).trans (AlgEquiv.restrictNormal_commutes σ₀ _ x).symm))
              ⟨Q, hQ4⟩)
      exact hσ₀_two P hP2 (hsig P hP4 ▸ hPfix)
  obtain ⟨b₀⟩ :=
    WeierstrassCurve.nonempty_basis_torsionBy Wbar M₀ (by simp [NeZero.ne M₀])
  refine ⟨M₀, σ_base, b₀, h4_dvd_M₀, hM₀_ge1, hlt_M₀, hodd_M₀, ?_⟩
  intro _ h4
  let B₀ : Matrix (Fin 2) (Fin 2) (ZMod M₀) := (Kummer.Serre.galRepGL W M₀ b₀ σ_base).val
  have hB₀_lm : B₀ = LinearMap.toMatrix b₀ b₀
      (torsionLinearEquivOfAlgEquiv W M₀ σ_base).toLinearMap :=
    Kummer.Serre.coe_galRepGL W M₀ b₀ σ_base
  have hdetB₀_mod4 : (B₀.det.val : ZMod 4) = 1 :=
    hB₀_lm ▸ det_torsion_eq_one_mod_four_of_fixes_mu4 W M₀ h4 b₀ σ_base hσbase_mu4
  have hB₀_mod2_trace :
      (B₀.map (ZMod.castHom (dvd_trans (by norm_num) h4) (ZMod 2))).trace = 1 := by
    let π2 := ZMod.castHom (dvd_trans (by norm_num) h4) (ZMod 2)
    apply trace_eq_one_of_det_eq_one_no_fixed_zmod2 (B₀.map π2)
    · rw [← RingHom.mapMatrix_apply, ← RingHom.map_det π2 B₀]
      rw [← ZMod.natCast_zmod_val B₀.det, map_natCast]
      have h2 := congrArg ZMod.val hdetB₀_mod4
      rw [ZMod.val_natCast, show (1 : ZMod 4).val = 1 from rfl] at h2
      rw [← ZMod.natCast_mod, show B₀.det.val % 2 = 1 by omega]
      rfl
    · intro v hv
      let K2 := M₀ / 2
      have h2K2 : 2 * K2 = M₀ := Nat.mul_div_cancel' (dvd_trans (by norm_num) h4)
      let vtilde : Fin 2 → ZMod M₀ := fun i ↦ (K2 : ZMod M₀) * ((v i).val : ZMod M₀)
      let P₀ : AddSubgroup.torsionBy Wbar.toAffine.Point (M₀ : ℤ) := b₀.equivFun.symm vtilde
      have hK2_2 : (2 : ZMod M₀) * K2 = 0 := by
        rw [← Nat.cast_ofNat, ← Nat.cast_mul, h2K2, ZMod.natCast_self]
      have hP₀_2 : (2 : ℕ) • P₀.1 = 0 := by
        have h2P : (2 : ZMod M₀) • P₀ = 0 := by
          rw [← b₀.equivFun.injective.eq_iff, map_smul, LinearEquiv.apply_symm_apply, map_zero]
          ext i
          simp [vtilde, ← mul_assoc, hK2_2]
        have h2P_nsmul : (2 : ℕ) • P₀ = 0 := by
          rwa [← Nat.cast_smul_eq_nsmul (ZMod M₀), Nat.cast_ofNat]
        exact congrArg Subtype.val h2P_nsmul
      have hP₀_fix : Affine.Point.map σ_base.toAlgHom P₀.1 = P₀.1 := by
        have hv_eq : B₀ *ᵥ vtilde = vtilde := by
          ext i
          have hvi := congrFun hv i
          simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply, π2]
            at hvi ⊢
          set x : ZMod M₀ := B₀ i 0 * (v 0).val + B₀ i 1 * (v 1).val
          have h2mod : x.val % 2 = (v i).val := by
            have h1 := congrArg ZMod.val (show π2 x = v i by
              simpa only [x, map_add, map_mul, map_natCast, ZMod.natCast_zmod_val] using hvi)
            rwa [← ZMod.natCast_zmod_val x, map_natCast, ZMod.val_natCast] at h1
          obtain ⟨t, ht⟩ : (2 : ℤ) ∣ (x.val : ℤ) - (v i).val := by omega
          have hdiff : (K2 : ZMod M₀) * (x - ((v i).val : ZMod M₀)) = 0 := by
            have hcast := congrArg ((↑) : ℤ → ZMod M₀) ht
            push_cast at hcast
            rw [ZMod.natCast_zmod_val] at hcast
            rw [hcast, ← mul_assoc, mul_comm (K2 : ZMod M₀) 2, hK2_2, zero_mul]
          have hmul_x :
              B₀ i 0 * ((K2 : ZMod M₀) * ((v 0).val : ZMod M₀)) +
                B₀ i 1 * ((K2 : ZMod M₀) * ((v 1).val : ZMod M₀)) = (K2 : ZMod M₀) * x := by
            dsimp [x]
            ring
          rw [hmul_x]
          exact sub_eq_zero.mp (by linear_combination hdiff)
        have hmat :
            b₀.equivFun ((torsionLinearEquivOfAlgEquiv W M₀ σ_base) P₀) =
              B₀ *ᵥ vtilde := by
          rw [← b₀.equivFun.apply_symm_apply vtilde, b₀.equivFun_apply, b₀.equivFun_apply]
          rw [hB₀_lm]
          exact (LinearMap.toMatrix_mulVec_repr b₀ b₀
            (torsionLinearEquivOfAlgEquiv W M₀ σ_base).toLinearMap P₀).symm
        rw [← hmat] at hv_eq
        have h1 := congrArg b₀.equivFun.symm hv_eq
        rw [b₀.equivFun.symm_apply_apply] at h1
        exact congrArg Subtype.val h1
      have hv_0 : vtilde = 0 := by
        have hP₀_zero : P₀ = 0 := Subtype.ext (hσbase_two P₀.1 hP₀_2 hP₀_fix)
        have h2 : b₀.equivFun P₀ = 0 := by rw [hP₀_zero, map_zero]
        rwa [b₀.equivFun.apply_symm_apply] at h2
      ext i
      have hv_0_cast : ((K2 * (v i).val : ℕ) : ZMod M₀) = 0 := by
        push_cast
        exact congrFun hv_0 i
      have hdvd_M0 : M₀ ∣ K2 * (v i).val :=
        (ZMod.natCast_eq_zero_iff (K2 * (v i).val) M₀).mp hv_0_cast
      have hdvd_2 : 2 ∣ (v i).val :=
        Nat.dvd_of_mul_dvd_mul_left (by omega : 0 < K2) (by rwa [mul_comm K2 2, h2K2])
      have hlt2 : (v i).val < 2 := ZMod.val_lt (v i)
      rcases hdvd_2 with ⟨q, hq⟩
      exact (ZMod.val_eq_zero (v i)).mp (by omega)
  exact ⟨hdetB₀_mod4, hB₀_mod2_trace⟩

omit hncm in
/-- CRT lift of `BStar` mod `M₀` and `J` mod `q ∈ S` into `GL₂(ZMod (M₀ * M_S))`. -/
private lemma lemma_7_8_target_matrix
    (M₀ M_S : ℕ) (hcop : Nat.Coprime M₀ M_S)
    (S : Finset ℕ) (hS_dvd : ∀ q ∈ S, q ∣ M_S)
    (BStar : GL (Fin 2) (ZMod (M₀ * M_S))) :
    ∃ A_target : GL (Fin 2) (ZMod (M₀ * M_S)),
      A_target.val.map (ZMod.castHom (dvd_mul_right M₀ M_S) (ZMod M₀)) =
        BStar.val.map (ZMod.castHom (dvd_mul_right M₀ M_S) (ZMod M₀)) ∧
      Matrix.GeneralLinearGroup.map
          (ZMod.castHom (dvd_mul_right M₀ M_S) (ZMod M₀)) A_target =
        Matrix.GeneralLinearGroup.map
          (ZMod.castHom (dvd_mul_right M₀ M_S) (ZMod M₀)) BStar ∧
      ∀ q (hq : q ∈ S),
        A_target.val.map
            (ZMod.castHom (dvd_trans (hS_dvd q hq) (dvd_mul_left M_S M₀)) (ZMod q)) =
          !![0, -1; 1, 0] := by
  let A_MS : Matrix (Fin 2) (Fin 2) (ZMod M_S) := !![0, -1; 1, 0]
  let crM := ZMod.chineseRemainder hcop
  let projM₀ := ZMod.castHom (dvd_mul_right M₀ M_S) (ZMod M₀)
  let projMS := ZMod.castHom (dvd_mul_left M_S M₀) (ZMod M_S)
  let A_target_mat : Matrix (Fin 2) (Fin 2) (ZMod (M₀ * M_S)) :=
    Matrix.of fun i j ↦ crM.symm ((BStar.val.map projM₀) i j, A_MS i j)
  have hfst : (RingHom.fst (ZMod M₀) (ZMod M_S)).comp crM.toRingHom = projM₀ :=
    Subsingleton.elim _ _
  have hsnd : (RingHom.snd (ZMod M₀) (ZMod M_S)).comp crM.toRingHom = projMS :=
    Subsingleton.elim _ _
  have hA_target_M₀ : A_target_mat.map projM₀ = BStar.val.map projM₀ := by
    ext i j
    have h1 := congrArg (fun f : ZMod (M₀ * M_S) →+* ZMod M₀ ↦ f (A_target_mat i j)) hfst
    simpa [A_target_mat, crM] using h1.symm
  have hA_target_MS : A_target_mat.map projMS = A_MS := by
    ext i j
    have h1 := congrArg (fun f : ZMod (M₀ * M_S) →+* ZMod M_S ↦ f (A_target_mat i j)) hsnd
    simpa [A_target_mat, crM] using h1.symm
  have hA_target_q : ∀ q (hq : q ∈ S),
      A_target_mat.map
          (ZMod.castHom (dvd_trans (hS_dvd q hq) (dvd_mul_left M_S M₀)) (ZMod q)) =
        !![0, -1; 1, 0] := fun q hq ↦ by
    have hcomp : (ZMod.castHom (hS_dvd q hq) (ZMod q)).comp projMS =
        ZMod.castHom (dvd_trans (hS_dvd q hq) (dvd_mul_left M_S M₀)) (ZMod q) :=
      Subsingleton.elim _ _
    ext i j
    dsimp only [Matrix.map_apply]
    rw [← hcomp, RingHom.comp_apply]
    change ZMod.castHom (hS_dvd q hq) (ZMod q) ((A_target_mat.map projMS) i j) = _
    rw [hA_target_MS]
    fin_cases i <;> fin_cases j <;> simp [A_MS, map_neg, map_one, map_zero]
  have hBStar_unit : IsUnit BStar.val.det :=
    Matrix.isUnit_det_of_left_inverse BStar.inv_mul
  have hdet_unit : IsUnit A_target_mat.det := by
    have hcr : crM A_target_mat.det = (projM₀ BStar.val.det, (1 : ZMod M_S)) := by
      refine Prod.ext ?_ ?_
      · change ((RingHom.fst (ZMod M₀) (ZMod M_S)).comp crM.toRingHom) A_target_mat.det =
          projM₀ BStar.val.det
        rw [hfst, RingHom.map_det, RingHom.mapMatrix_apply, hA_target_M₀]
        rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
      · change ((RingHom.snd (ZMod M₀) (ZMod M_S)).comp crM.toRingHom) A_target_mat.det = 1
        rw [hsnd, RingHom.map_det, RingHom.mapMatrix_apply, hA_target_MS]
        simp [A_MS, Matrix.det_fin_two]
    have hu : IsUnit (crM A_target_mat.det) :=
      hcr ▸ Prod.isUnit_iff.mpr ⟨hBStar_unit.map projM₀, isUnit_one⟩
    simpa using hu.map crM.symm.toMonoidHom
  let A_target : GL (Fin 2) (ZMod (M₀ * M_S)) :=
    Matrix.nonsingInvUnit A_target_mat hdet_unit
  have hmod_M₀_GL : Matrix.GeneralLinearGroup.map projM₀ A_target =
      Matrix.GeneralLinearGroup.map projM₀ BStar := by
    apply Units.ext
    ext i j
    exact congrArg (fun X : Matrix (Fin 2) (Fin 2) (ZMod M₀) ↦ X i j) hA_target_M₀
  exact ⟨A_target, hA_target_M₀, hmod_M₀_GL, hA_target_q⟩

/-- Chebotarev selection of a good prime `p ≥ B` realizing the target Frobenius class. -/
private lemma lemma_7_8_chebotarev_prime
    (M₀ M_S : ℕ) [NeZero M₀] [NeZero (M₀ * M_S)]
    (h4_dvd_M₀ : 4 ∣ M₀) (S : Finset ℕ) (hS_dvd : ∀ q ∈ S, q ∣ M_S)
    (ℓ₀ : ℕ) (hℓ₀_S : ℓ₀ ∈ S) (hℓ₀_prime : ℓ₀.Prime) (B : ℕ)
    (σ_base σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)
    (b₀ : Module.Basis (Fin 2) (ZMod M₀)
      (AddSubgroup.torsionBy
        ((E.toWeierstrassCurve ℚ) ⁄ (AlgebraicClosure ℚ)).toAffine.Point (M₀ : ℤ)))
    (b : Module.Basis (Fin 2) (ZMod (M₀ * M_S))
      (AddSubgroup.torsionBy
        ((E.toWeierstrassCurve ℚ) ⁄ (AlgebraicClosure ℚ)).toAffine.Point
        ((M₀ * M_S : ℕ) : ℤ)))
    (A_target : GL (Fin 2) (ZMod (M₀ * M_S)))
    (hσ_gal : Kummer.Serre.galRepGL (E.toWeierstrassCurve ℚ) (M₀ * M_S) b σ = A_target)
    (hA_target_M₀ :
      A_target.val.map (ZMod.castHom (dvd_mul_right M₀ M_S) (ZMod M₀)) =
        (Kummer.Serre.galRepGL (E.toWeierstrassCurve ℚ) (M₀ * M_S) b σ_base).val.map
          (ZMod.castHom (dvd_mul_right M₀ M_S) (ZMod M₀)))
    (hA_target_q : ∀ q (hq : q ∈ S),
      A_target.val.map
          (ZMod.castHom (dvd_trans (hS_dvd q hq) (dvd_mul_left M_S M₀)) (ZMod q)) =
        !![0, -1; 1, 0])
    (hdetB₀_mod4 :
      ((Kummer.Serre.galRepGL (E.toWeierstrassCurve ℚ) M₀ b₀ σ_base).val.det.val :
        ZMod 4) = 1)
    (hB₀_mod2_trace :
      ((Kummer.Serre.galRepGL (E.toWeierstrassCurve ℚ) M₀ b₀ σ_base).val.map
        (ZMod.castHom (dvd_trans (by norm_num) h4_dvd_M₀) (ZMod 2))).trace = 1) :
    ∃ p : ℕ, B ≤ p ∧ Nat.Prime p ∧
      p ≠ 2 ∧ E.HasGoodReductionAt p ∧ ¬ ((p : ℤ) ∣ mestreBadConst E) ∧
      p % 4 = 1 ∧ Odd (E.frobeniusTrace p) ∧
      0 < (p : ℤ) + 1 - E.frobeniusTrace p ∧
      0 < (p : ℤ) + 1 + E.frobeniusTrace p ∧
      (p : ZMod M₀) =
        (Kummer.Serre.galRepGL (E.toWeierstrassCurve ℚ) M₀ b₀ σ_base).val.det ∧
      (E.frobeniusTrace p : ZMod M₀) =
        (Kummer.Serre.galRepGL (E.toWeierstrassCurve ℚ) M₀ b₀ σ_base).val.trace ∧
      (∀ q ∈ S, (p : ZMod q) = 1 ∧ (E.frobeniusTrace p : ZMod q) = 0) := by
  let W := E.toWeierstrassCurve ℚ
  have : W.IsElliptic := E.isElliptic_of_charZero
  let M := M₀ * M_S
  have hM_pos : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  have hM₀_dvd_M : M₀ ∣ M := dvd_mul_right M₀ M_S
  let projM₀ := ZMod.castHom hM₀_dvd_M (ZMod M₀)
  let B₀ := (Kummer.Serre.galRepGL W M₀ b₀ σ_base).val
  let BStar := (Kummer.Serre.galRepGL W M b σ_base).val
  have hσ_mat :
      LinearMap.toMatrix b b (torsionLinearEquivOfAlgEquiv W M σ).toLinearMap = A_target.val := by
    rw [← Kummer.Serre.coe_galRepGL W M b σ, hσ_gal]
  let L_M := Kummer.Serre.divisionField W M
  let σ_L := Kummer.Serre.restrictToDivisionField W M σ
  have hinf := NumberField.Chebotarev.infinite_frobeniusPrimeSet ℚ L_M (ConjClasses.mk σ_L)
  let N_bad := max B (max 7 (max M (mestreBadConst E).natAbs))
  have hbad_fin : {v : HeightOneSpectrum (𝓞 ℚ) | Ideal.absNorm v.asIdeal ≤ N_bad}.Finite :=
    Set.Finite.preimage Rat.HeightOneSpectrum.absNorm_asIdeal_injective.injOn
      (Set.finite_le_nat N_bad)
  obtain ⟨v, hv_frob, hv_not_bad⟩ := (hinf.sdiff hbad_fin).nonempty
  set p := Ideal.absNorm v.asIdeal
  have hp_gt_bad : N_bad < p := Nat.lt_of_not_ge hv_not_bad
  have hp_prime : p.Prime := by
    simpa only [p, Rat.HeightOneSpectrum.absNorm_asIdeal] using
      Rat.HeightOneSpectrum.prime_natGenerator v
  have hp_geB : B ≤ p := (le_max_left _ _).trans hp_gt_bad.le
  have hp_ge7 : 7 ≤ p := ((le_max_left _ _).trans (le_max_right _ _)).trans hp_gt_bad.le
  have hp_ne2 : p ≠ 2 := by omega
  have hp_gtM : M < p := lt_of_le_of_lt
    ((le_max_left M _).trans ((le_max_right 7 _).trans (le_max_right B _))) hp_gt_bad
  have hp_not_dvdM : ¬ p ∣ M := Nat.not_dvd_of_pos_of_lt hM_pos hp_gtM
  have hp_not_dvd_bad : ¬ ((p : ℤ) ∣ mestreBadConst E) := by
    have h_ab := nonCM_imp_ab_ne_zero E hncm
    exact not_dvd_mestreBadConst_of_le h_ab.1 h_ab.2 <| Nat.succ_le_of_lt <| lt_of_le_of_lt
      ((le_max_right M _).trans ((le_max_right 7 _).trans (le_max_right B _))) hp_gt_bad
  have hp_good : E.HasGoodReductionAt p :=
    (elliptic_hasGoodReductionAt_of_not_dvd_mestreBadConst hp_prime hp_not_dvd_bad).2.1
  obtain ⟨Q, hQ_arith⟩ :=
    NumberField.Chebotarev.exists_isArithFrobAt_of_mem_frobeniusPrimeSet_mk hv_frob
  let Q_spec : HeightOneSpectrum (𝓞 L_M) :=
    ⟨Q.1, Q.2.1, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q.1⟩
  have : Q_spec.asIdeal.LiesOver v.asIdeal := Q.2.2
  have hdet_tr_p := det_and_trace_torsion_eq_of_isArithFrobAt
    E M b σ Q_spec rfl hQ_arith hp_good hp_not_dvdM
  rw [hσ_mat] at hdet_tr_p
  obtain ⟨hdet_p, htr_p⟩ := hdet_tr_p
  obtain ⟨b_M₀, hb_M₀⟩ := Kummer.Serre.exists_basis_div_eq_map_galRepGL W hM₀_dvd_M b
  obtain ⟨P_conj, hP_conj_all⟩ := Kummer.Serre.galRepGL_conj_basis W M₀ b₀ b_M₀
  have hmap_M₀ : BStar.map projM₀ = P_conj.val * B₀ * P_conj⁻¹.val :=
    (congrArg Units.val (hb_M₀ σ_base)).trans (congrArg Units.val (hP_conj_all σ_base))
  have hPinv : P_conj⁻¹.val * P_conj.val = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hdet_BStar_M₀ : (BStar.map projM₀).det = B₀.det := by
    have hPmul : P_conj.val * P_conj⁻¹.val = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    rw [hmap_M₀, Matrix.det_mul, Matrix.det_mul, mul_right_comm]
    rw [← Matrix.det_mul, hPmul, Matrix.det_one, one_mul]
  have htr_BStar_M₀ : (BStar.map projM₀).trace = B₀.trace := by
    rw [hmap_M₀, Matrix.trace_mul_cycle, hPinv, Matrix.one_mul]
  have hdet_p_M₀ : (p : ZMod M₀) = B₀.det := by
    have h1 := congrArg projM₀ hdet_p
    rwa [map_natCast, RingHom.map_det, RingHom.mapMatrix_apply,
      hA_target_M₀, hdet_BStar_M₀, eq_comm] at h1
  have htr_p_M₀ : (E.frobeniusTrace p : ZMod M₀) = B₀.trace := by
    have h1 := congrArg projM₀ htr_p
    have htr_proj : projM₀ A_target.val.trace = (A_target.val.map projM₀).trace := by
      simp [Matrix.trace_fin_two]
    rwa [map_intCast, htr_proj, hA_target_M₀, htr_BStar_M₀, eq_comm] at h1
  have hp_mod4 : p % 4 = 1 := by
    have hcast4 := congrArg (ZMod.castHom h4_dvd_M₀ (ZMod 4)) hdet_p_M₀
    rw [map_natCast, ← ZMod.natCast_zmod_val B₀.det, map_natCast, hdetB₀_mod4] at hcast4
    simpa [ZMod.val_natCast, show (1 : ZMod 4).val = 1 from rfl] using congrArg ZMod.val hcast4
  have ha_odd : Odd (E.frobeniusTrace p) := by
    have hdvd2 : 2 ∣ M₀ := dvd_trans (by norm_num) h4_dvd_M₀
    have hcast2 := congrArg (ZMod.castHom hdvd2 (ZMod 2)) htr_p_M₀
    have htr_cast : (ZMod.castHom hdvd2 (ZMod 2)) B₀.trace =
        (B₀.map (ZMod.castHom hdvd2 (ZMod 2))).trace := by
      simp [Matrix.trace_fin_two, map_add]
    rw [map_intCast, htr_cast, hB₀_mod2_trace] at hcast2
    rw [Int.odd_iff]
    have hcast2' : ((E.frobeniusTrace p - 1 : ℤ) : ZMod 2) = 0 := by
      rw [Int.cast_sub, Int.cast_one, sub_eq_zero]
      exact hcast2
    have hdvd := (ZMod.intCast_zmod_eq_zero_iff_dvd (E.frobeniusTrace p - 1) 2).mp hcast2'
    omega
  have hmod_S : ∀ q ∈ S, (p : ZMod q) = 1 ∧ (E.frobeniusTrace p : ZMod q) = 0 :=
    fun q hq ↦ by
      let πq := ZMod.castHom (dvd_trans (hS_dvd q hq) (dvd_mul_left M_S M₀)) (ZMod q)
      have hp_q := congrArg πq hdet_p
      have ha_q := congrArg πq htr_p
      have hdet_J : (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) (ZMod q)).det = 1 := by
        simp [Matrix.det_fin_two]
      have htr_J : (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) (ZMod q)).trace = 0 := by
        simp [Matrix.trace_fin_two]
      have htr_π : πq A_target.val.trace = (A_target.val.map πq).trace := by
        simp [Matrix.trace_fin_two]
      rw [RingHom.map_det πq A_target.val, RingHom.mapMatrix_apply] at hp_q
      rw [hA_target_q q hq, hdet_J, map_natCast] at hp_q
      rw [htr_π, hA_target_q q hq, htr_J, map_intCast] at ha_q
      exact ⟨hp_q.symm, ha_q.symm⟩
  obtain ⟨_, ha_mod_ℓ₀⟩ := hmod_S ℓ₀ hℓ₀_S
  have : NeZero ℓ₀ := ⟨hℓ₀_prime.ne_zero⟩
  have : Fact (1 < ℓ₀) := ⟨hℓ₀_prime.one_lt⟩
  have ha_ne_pm1 : E.frobeniusTrace p ≠ 1 ∧ E.frobeniusTrace p ≠ -1 :=
    ⟨fun h1 ↦ one_ne_zero (by rwa [h1, Int.cast_one] at ha_mod_ℓ₀),
     fun h1 ↦ one_ne_zero
       (by rwa [h1, Int.cast_neg, Int.cast_one, neg_eq_zero] at ha_mod_ℓ₀)⟩
  have : Fact p.Prime := ⟨hp_prime⟩
  obtain ⟨hpos_m, hpos_p, _, _⟩ := hasse_pos_and_not_dvd_of_ge_seven E hp_good hp_ge7 ha_ne_pm1
  refine ⟨p, hp_geB, hp_prime, hp_ne2, hp_good, hp_not_dvd_bad, hp_mod4, ha_odd,
    hpos_m, hpos_p, hdet_p_M₀, htr_p_M₀, hmod_S⟩

omit hncm in
/-- Matches `ℓ`-adic valuations of `p + 1 ± a_p` with `k ℓ` on `N_E.primeFactors`. -/
private lemma lemma_7_8_padicVal_match
    (M₀ : ℕ) [NeZero M₀]
    (σ_base : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)
    (b₀ : Module.Basis (Fin 2) (ZMod M₀)
      (AddSubgroup.torsionBy
        ((E.toWeierstrassCurve ℚ) ⁄ (AlgebraicClosure ℚ)).toAffine.Point (M₀ : ℤ)))
    (P_odd : Finset ℕ) (N_E : ℕ) (k : ℕ → ℕ)
    (hNE_pf : ∀ ℓ ∈ N_E.primeFactors, ℓ = 2 ∨ ℓ ∈ P_odd)
    (hk2 : ∀ ℓ ∈ N_E.primeFactors, ℓ = 2 → k ℓ = 0)
    (hodd_M₀ : ∀ ℓ ∈ P_odd, ∃ (e : ℕ) (_hdvd : ℓ ^ e ∣ M₀), 1 ≤ e ∧
      ∀ [NeZero (ℓ ^ e)]
        (b_ℓ : Module.Basis (Fin 2) (ZMod (ℓ ^ e))
          (AddSubgroup.torsionBy
            ((E.toWeierstrassCurve ℚ) ⁄ (AlgebraicClosure ℚ)).toAffine.Point
            ((ℓ ^ e : ℕ) : ℤ))),
        ((Kummer.Serre.galRepGL (E.toWeierstrassCurve ℚ) (ℓ ^ e) b_ℓ σ_base).val - 1).det
          ≠ 0 ∧
        ((Kummer.Serre.galRepGL (E.toWeierstrassCurve ℚ) (ℓ ^ e) b_ℓ σ_base).val + 1).det
          ≠ 0)
    (hk_odd : ∀ (ℓ : ℕ) (hℓ : ℓ ∈ P_odd),
      let e := (hodd_M₀ ℓ hℓ).choose
      let hdvd := (hodd_M₀ ℓ hℓ).choose_spec.choose
      let A_ℓ := (Kummer.Serre.galRepGL (E.toWeierstrassCurve ℚ) M₀ b₀ σ_base).val.map
        (ZMod.castHom hdvd (ZMod (ℓ ^ e)))
      k ℓ = padicValNat ℓ (A_ℓ - 1).det.val + padicValNat ℓ (A_ℓ + 1).det.val)
    (p : ℕ) (hp_mod4 : p % 4 = 1) (ha_odd : Odd (E.frobeniusTrace p))
    (hpos_m : 0 < (p : ℤ) + 1 - E.frobeniusTrace p)
    (hpos_p : 0 < (p : ℤ) + 1 + E.frobeniusTrace p)
    (hdet_p_M₀ :
      (p : ZMod M₀) =
        (Kummer.Serre.galRepGL (E.toWeierstrassCurve ℚ) M₀ b₀ σ_base).val.det)
    (htr_p_M₀ :
      (E.frobeniusTrace p : ZMod M₀) =
        (Kummer.Serre.galRepGL (E.toWeierstrassCurve ℚ) M₀ b₀ σ_base).val.trace) :
    ∀ ℓ ∈ N_E.primeFactors,
      padicValNat ℓ ((p : ℤ) + 1 - E.frobeniusTrace p).natAbs +
        padicValNat ℓ ((p : ℤ) + 1 + E.frobeniusTrace p).natAbs = k ℓ := by
  intro ℓ hℓ
  let W := E.toWeierstrassCurve ℚ
  have : W.IsElliptic := E.isElliptic_of_charZero
  let B₀ := (Kummer.Serre.galRepGL W M₀ b₀ σ_base).val
  have hℓ_pr := Nat.prime_of_mem_primeFactors hℓ
  rcases hNE_pf ℓ hℓ with rfl | hℓ_odd
  · rw [hk2 2 hℓ rfl]
    have hodd_sgn : ∀ ε : ℤ, (ε = 1 ∨ ε = -1) →
        0 < (p : ℤ) + 1 + ε * E.frobeniusTrace p →
        ¬ 2 ∣ ((p : ℤ) + 1 + ε * E.frobeniusTrace p).natAbs := fun ε hε hpos hdvd ↦ by
      have hdz := Int.natCast_dvd_natCast.mpr hdvd
      rw [Int.natAbs_of_nonneg hpos.le] at hdz
      have ha_mod2 : E.frobeniusTrace p % 2 = 1 := Int.odd_iff.mp ha_odd
      have hmod := Int.emod_eq_zero_of_dvd hdz
      rcases hε with rfl | rfl <;> omega
    have hm_nd := hodd_sgn (-1) (Or.inr rfl) (by omega)
    have hp_nd := hodd_sgn 1 (Or.inl rfl) (by omega)
    simp only [neg_one_mul, one_mul, ← sub_eq_add_neg] at hm_nd hp_nd
    rw [Nat.padicValNat_def, Nat.padicValNat_def,
      multiplicity_eq_zero_of_not_dvd hm_nd, multiplicity_eq_zero_of_not_dvd hp_nd]
  · set pow := (hodd_M₀ ℓ hℓ_odd).choose
    have hdvd_ℓ := (hodd_M₀ ℓ hℓ_odd).choose_spec.choose
    have : NeZero (ℓ ^ pow) := ⟨pow_ne_zero _ hℓ_pr.ne_zero⟩
    obtain ⟨b_ℓ, hb_ℓ⟩ := Kummer.Serre.exists_basis_div_eq_map_galRepGL W hdvd_ℓ b₀
    have hspec_ℓ := (hodd_M₀ ℓ hℓ_odd).choose_spec.choose_spec.2 b_ℓ
    have hB_map : (Kummer.Serre.galRepGL W (ℓ ^ pow) b_ℓ σ_base).val =
        B₀.map (ZMod.castHom hdvd_ℓ (ZMod (ℓ ^ pow))) :=
      (congrArg Units.val (hb_ℓ σ_base)).symm
    rw [hB_map] at hspec_ℓ
    obtain ⟨hm_ne, hp_ne⟩ := hspec_ℓ
    let π := ZMod.castHom hdvd_ℓ (ZMod (ℓ ^ pow))
    let A_ℓ := B₀.map π
    have hk_eq :
        k ℓ = padicValNat ℓ (A_ℓ - 1).det.val + padicValNat ℓ (A_ℓ + 1).det.val :=
      hk_odd ℓ hℓ_odd
    have hdet_ℓ : A_ℓ.det = π B₀.det := by
      rw [show A_ℓ = B₀.map π from rfl, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    have htr_ℓ : A_ℓ.trace = π B₀.trace := by simp [A_ℓ, Matrix.trace_fin_two]
    have hm_cong :
        (((p : ℤ) + 1 - E.frobeniusTrace p).natAbs : ZMod (ℓ ^ pow)) = (A_ℓ - 1).det := by
      rw [← Int.cast_natCast (R := ZMod (ℓ ^ pow)), Int.natAbs_of_nonneg hpos_m.le]
      rw [matrix_det_sub_one, hdet_ℓ, htr_ℓ, ← hdet_p_M₀, ← htr_p_M₀]
      rw [map_natCast, map_intCast]
      push_cast
      ring
    have hp_cong :
        (((p : ℤ) + 1 + E.frobeniusTrace p).natAbs : ZMod (ℓ ^ pow)) = (A_ℓ + 1).det := by
      rw [← Int.cast_natCast (R := ZMod (ℓ ^ pow)), Int.natAbs_of_nonneg hpos_p.le]
      rw [matrix_det_add_one, hdet_ℓ, htr_ℓ, ← hdet_p_M₀, ← htr_p_M₀]
      rw [map_natCast, map_intCast]
      push_cast
      ring
    rw [hk_eq, zmod_padicValNat_eq_of_eq_ne_zero hℓ_pr (by omega) hm_ne hm_cong]
    rw [zmod_padicValNat_eq_of_eq_ne_zero hℓ_pr (by omega) hp_ne hp_cong]

/-- **Lemma 7.8** (Chebotarev simultaneous prime selection using `ModLSurjective` unconditionally):
Given a non-CM elliptic curve `E` over `ℚ` with trivial rational 2-torsion (`E(ℚ)[2] = 0`),
there exist an integer modulus `N_E ≥ 1` (`4 ∣ N_E`), an odd prime `ℓ₀ ∉ N_E.primeFactors`,
and fixed `ℓ`-adic exponents `k(ℓ)` (`k(2) = 0`) such that for any lower bound `B` and any
finite set of primes `R` disjoint from `N_E.primeFactors ∪ {ℓ₀}`, there exists a good prime `p ≥ B`
satisfying `p ≡ 1 (mod 4)`, `a_p` odd, `ℓ₀ ∣ a_p`, `v_ℓ((p+1-a_p)(p+1+a_p)) = k(ℓ)` for all `ℓ ∣ N_E`,
and `(p, a_p) ≡ (1, 0) (mod r)` for all `r ∈ R`. -/
theorem lemma_7_8
    (h2tor : ∀ T : (E.toWeierstrassCurve ℚ).toAffine.Point, (2 : ℕ) • T = 0 → T = 0) :
    ∃ (N_E ℓ₀ : ℕ) (k : ℕ → ℕ),
      1 ≤ N_E ∧ 4 ∣ N_E ∧ ℓ₀.Prime ∧ 2 < ℓ₀ ∧ ℓ₀ ∉ N_E.primeFactors ∧
      (∀ ℓ ∈ N_E.primeFactors, ℓ = 2 → k ℓ = 0) ∧
      ∀ (B : ℕ) (R : Finset ℕ),
        (∀ r ∈ R, r.Prime ∧ r ∉ N_E.primeFactors ∧ r ≠ ℓ₀) →
        ∃ p : ℕ, B ≤ p ∧ Nat.Prime p ∧
          p ≠ 2 ∧ E.HasGoodReductionAt p ∧ ¬ ((p : ℤ) ∣ mestreBadConst E) ∧
          p % 4 = 1 ∧ Odd (E.frobeniusTrace p) ∧
          (p : ZMod ℓ₀) = 1 ∧ (E.frobeniusTrace p : ZMod ℓ₀) = 0 ∧
          (∀ ℓ ∈ N_E.primeFactors,
            padicValNat ℓ ((p : ℤ) + 1 - E.frobeniusTrace p).natAbs +
              padicValNat ℓ ((p : ℤ) + 1 + E.frobeniusTrace p).natAbs = k ℓ) ∧
          (∀ r ∈ R, (p : ZMod r) = 1 ∧ (E.frobeniusTrace p : ZMod r) = 0) := by
  classical
  -- Step 1: Set up `N_E`, `P_odd`, and pick an odd prime `ℓ₀ > B_E`.
  let W := E.toWeierstrassCurve ℚ
  have : W.IsElliptic := E.isElliptic_of_charZero
  let Wbar := W ⁄ (AlgebraicClosure ℚ)
  obtain ⟨B_E, hBE_5, _, h_surj⟩ := Kummer.Serre.exists_galRepGL_mul_eq_on_primes E hncm
  let P_odd : Finset ℕ := (Finset.Icc 3 B_E).filter Nat.Prime
  have hP_odd : ∀ ℓ ∈ P_odd, ℓ.Prime ∧ ℓ ≠ 2 := fun ℓ hℓ ↦ by
    have hm := Finset.mem_filter.mp hℓ
    have hge3 : 3 ≤ ℓ := (Finset.mem_Icc.mp hm.1).1
    exact ⟨hm.2, by omega⟩
  have hP_odd_le : ∀ ℓ ∈ P_odd, ℓ ≤ B_E := fun ℓ hℓ ↦
    (Finset.mem_Icc.mp (Finset.mem_filter.mp hℓ).1).2
  let N_E : ℕ := 4 * ∏ ℓ ∈ P_odd, ℓ
  have h4_dvd : 4 ∣ N_E := dvd_mul_right 4 _
  have hN_ge1 : 1 ≤ N_E :=
    le_trans (by omega)
      (Nat.mul_le_mul_left 4 (Finset.prod_pos fun ℓ hℓ ↦ (hP_odd ℓ hℓ).1.pos))
  have hNE_pf : ∀ ℓ ∈ N_E.primeFactors, ℓ ≤ B_E ∧ (ℓ = 2 ∨ ℓ ∈ P_odd) := by
    intro ℓ hℓ
    have hℓ_pr := Nat.prime_of_mem_primeFactors hℓ
    rcases hℓ_pr.dvd_mul.mp (Nat.dvd_of_mem_primeFactors hℓ) with h4 | hprod
    · have h2 : ℓ = 2 := (Nat.prime_dvd_prime_iff_eq hℓ_pr Nat.prime_two).mp
        (hℓ_pr.dvd_of_dvd_pow (show ℓ ∣ 2 ^ 2 by simpa using h4))
      exact ⟨by omega, Or.inl h2⟩
    · obtain ⟨q, hq, hℓq⟩ := (hℓ_pr.prime.dvd_finsetProd_iff _).mp hprod
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hℓ_pr (hP_odd q hq).1).mp hℓq
      exact ⟨hP_odd_le ℓ hq, Or.inr hq⟩
  obtain ⟨ℓ₀, hℓ₀_ge, hℓ₀_prime⟩ := Nat.exists_infinite_primes (B_E + 1)
  have hℓ₀_gt_BE : B_E < ℓ₀ := by omega
  have hℓ₀_gt2 : 2 < ℓ₀ := by omega
  have hℓ₀_not_mem : ℓ₀ ∉ N_E.primeFactors := fun hmem ↦
    Nat.not_le_of_gt hℓ₀_gt_BE (hNE_pf ℓ₀ hmem).1
  -- Step 2: Obtain base modulus `M₀`, `σ_base`, and basis `b₀`.
  obtain ⟨M₀, σ_base, b₀, h4_dvd_M₀, hM₀_ge1, hlt_M₀, hodd_M₀, hbase_mod⟩ :=
    lemma_7_8_base_matrix E hncm h2tor B_E hBE_5 P_odd hP_odd hP_odd_le
  have hM₀_pos : 0 < M₀ := by omega
  have : NeZero M₀ := ⟨hM₀_pos.ne'⟩
  obtain ⟨hdetB₀_mod4, hB₀_mod2_trace⟩ := hbase_mod h4_dvd_M₀
  let B₀ : Matrix (Fin 2) (Fin 2) (ZMod M₀) := (Kummer.Serre.galRepGL W M₀ b₀ σ_base).val
  -- Step 3: Define `k` and prove `k 2 = 0`.
  let k : ℕ → ℕ := fun ℓ ↦
    if hℓ : ℓ ∈ P_odd then
      let e := (hodd_M₀ ℓ hℓ).choose
      have hdvd := (hodd_M₀ ℓ hℓ).choose_spec.choose
      let A_ℓ := B₀.map (ZMod.castHom hdvd (ZMod (ℓ ^ e)))
      padicValNat ℓ (A_ℓ - 1).det.val + padicValNat ℓ (A_ℓ + 1).det.val
    else 0
  have hk2 : ∀ ℓ ∈ N_E.primeFactors, ℓ = 2 → k ℓ = 0 := by
    intro ℓ _ h2
    subst h2
    have hnot : (2 : ℕ) ∉ P_odd := fun h ↦ by
      have := (Finset.mem_Icc.mp (Finset.mem_filter.mp h).1).1
      omega
    simp [k, hnot]
  refine ⟨N_E, ℓ₀, k, hN_ge1, h4_dvd, hℓ₀_prime, hℓ₀_gt2, hℓ₀_not_mem, hk2, ?_⟩
  -- Step 4: Given `B` and `R`, build CRT target matrix and lift via `h_surj`.
  intro B R hR
  let S : Finset ℕ := insert ℓ₀ R
  have hS : ∀ q ∈ S, q.Prime ∧ B_E < q := fun q hq ↦ by
    rcases Finset.mem_insert.mp hq with rfl | hqR
    · exact ⟨hℓ₀_prime, hℓ₀_gt_BE⟩
    · obtain ⟨hq_pr, hq_not_NE, _⟩ := hR q hqR
      refine ⟨hq_pr, by_contra fun hle ↦ hq_not_NE ?_⟩
      push Not at hle
      by_cases hq2 : q = 2
      · subst hq2
        exact Nat.mem_primeFactors.mpr
          ⟨Nat.prime_two, dvd_trans (by norm_num) h4_dvd, by omega⟩
      · have hq_ge2 : 2 ≤ q := hq_pr.two_le
        have hq_odd : q ∈ P_odd := Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨by omega, hle⟩, hq_pr⟩
        exact Nat.mem_primeFactors.mpr
          ⟨hq_pr, dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem id hq_odd) 4, by omega⟩
  let M_S : ℕ := ∏ q ∈ S, q
  have hM_S_pos : 0 < M_S := Finset.prod_pos fun q hq ↦ (hS q hq).1.pos
  have hS_dvd : ∀ q ∈ S, q ∣ M_S := fun q hq ↦ Finset.dvd_prod_of_mem id hq
  have hcop_M₀_MS : Nat.Coprime M₀ M_S := Nat.Coprime.prod_right fun q hq ↦
    ((hS q hq).1.coprime_iff_not_dvd.mpr fun h ↦
      Nat.not_le_of_gt (hS q hq).2 (hlt_M₀ q (hS q hq).1 h)).symm
  let M : ℕ := M₀ * M_S
  have hM_pos : 0 < M := mul_pos hM₀_pos hM_S_pos
  have : NeZero M := ⟨hM_pos.ne'⟩
  obtain ⟨b⟩ := WeierstrassCurve.nonempty_basis_torsionBy Wbar M (by simp [NeZero.ne M])
  let BStar_GL : GL (Fin 2) (ZMod M) := Kummer.Serre.galRepGL W M b σ_base
  obtain ⟨A_target, hA_target_M₀, hmod_M₀_GL, hA_target_q⟩ :=
    lemma_7_8_target_matrix M₀ M_S hcop_M₀_MS S hS_dvd BStar_GL
  obtain ⟨σ, hσ_gal⟩ :=
    h_surj M₀ hM₀_ge1 hlt_M₀ S hS b σ_base A_target hmod_M₀_GL
  -- Step 5: Pick Chebotarev prime `p ≥ B` realizing the target conjugacy class.
  obtain ⟨p, hp_geB, hp_prime, hp_ne2, hp_good, hp_not_dvd_bad, hp_mod4, ha_odd,
      hpos_m, hpos_p, hdet_p_M₀, htr_p_M₀, hmod_S⟩ :=
    lemma_7_8_chebotarev_prime E hncm M₀ M_S h4_dvd_M₀ S hS_dvd
      ℓ₀ (Finset.mem_insert_self ℓ₀ R) hℓ₀_prime B σ_base σ b₀ b
      A_target hσ_gal hA_target_M₀ hA_target_q hdetB₀_mod4 hB₀_mod2_trace
  obtain ⟨hp_mod_ℓ₀, ha_mod_ℓ₀⟩ := hmod_S ℓ₀ (Finset.mem_insert_self ℓ₀ R)
  -- Step 6: Verify `ℓ`-adic valuations match `k ℓ` for all `ℓ ∈ N_E.primeFactors`.
  refine ⟨p, hp_geB, hp_prime, hp_ne2, hp_good, hp_not_dvd_bad,
    hp_mod4, ha_odd, hp_mod_ℓ₀, ha_mod_ℓ₀, ?_,
    fun r hr ↦ hmod_S r (Finset.mem_insert_of_mem hr)⟩
  exact lemma_7_8_padicVal_match E M₀ σ_base b₀ P_odd N_E k
    (fun ℓ hℓ ↦ (hNE_pf ℓ hℓ).2) hk2 hodd_M₀
    (fun ℓ hℓ ↦ dite_eq_left_of_eq_true (eq_true hℓ))
    p hp_mod4 ha_odd hpos_m hpos_p hdet_p_M₀ htr_p_M₀

end NonCMExtend

end SimultaneousLemma78

section SimultaneousPrimeSet

open WeierstrassCurve

/-- Product `p * N_p^+ * N_p^-` associated to `E` at a good prime `p`. -/
noncomputable def piPrimeProd (E : EllipticModelℤ) (p : ℕ) : ℕ :=
  p * ((p : ℤ) + 1 - E.frobeniusTrace p).natAbs * ((p : ℤ) + 1 + E.frobeniusTrace p).natAbs

/-- Uniform upper bound `κ(Λ, k) = ∏ ℓ ∈ Λ, ℓ ^ k ℓ` on the `Λ`-primary part of `E_d(𝔽_p)`. -/
def kappaBound (Λ : Finset ℕ) (k : ℕ → ℕ) : ℕ :=
  ∏ ℓ ∈ Λ, ℓ ^ k ℓ

lemma kappaBound_pos {Λ : Finset ℕ} (hΛ : ∀ ℓ ∈ Λ, ℓ.Prime) (k : ℕ → ℕ) :
    1 ≤ kappaBound Λ k :=
  Finset.prod_pos fun ℓ hℓ ↦ pow_pos (hΛ ℓ hℓ).pos _

section GoodPrimeCurve

variable (E : EllipticModelℤ) {p : ℕ} [Fact p.Prime]

private lemma card_point_eq_sub_frobeniusTrace (hp_good : E.HasGoodReductionAt p) :
    (Nat.card (E.toWeierstrassCurve (ZMod p)).toAffine.Point : ℤ) =
      (p : ℤ) + 1 - E.frobeniusTrace p := by
  let W := E.toWeierstrassCurve (ZMod p)
  have : W.IsElliptic := E.isElliptic_zmod hp_good
  have htr := W.frobeniusTrace_eq_card_point
  rw [Nat.card_zmod] at htr
  simp only [EllipticModelℤ.frobeniusTrace, Fact.out, hp_good, ↓reduceDIte]
  linarith

section TwistCard

variable (hp2 : p ≠ 2) (hp_good : E.HasGoodReductionAt p) {d₀ : ZMod p} (hd₀ : d₀ ≠ 0)
include hp2 hp_good hd₀

lemma twistCurve_card_eq_add_or_sub :
    Nat.card (E.twistCurve d₀).toAffine.Point = ((p : ℤ) + 1 - E.frobeniusTrace p).natAbs ∨
      Nat.card (E.twistCurve d₀).toAffine.Point = ((p : ℤ) + 1 + E.frobeniusTrace p).natAbs := by
  let W := E.toWeierstrassCurve (ZMod p)
  let W' := E.twistCurve d₀
  have : W.IsElliptic := E.isElliptic_zmod hp_good
  have : W'.IsElliptic := isElliptic_twist_of_isElliptic E hd₀
  have hcardW := card_point_eq_sub_frobeniusTrace E hp_good
  by_cases hsq : IsSquare d₀
  · left
    rcases hsq with ⟨u, hu_eq⟩
    have hu_ne : u ≠ 0 := fun hu0 ↦ hd₀ (by simp [hu_eq, hu0])
    have heq_W : W = E.twistCurve (1 : ZMod p) := by
      ext <;> simp [W, EllipticModelℤ.toWeierstrassCurve, EllipticModelℤ.twistCurve]
    have e := (AddEquiv.cast (M := fun V : WeierstrassCurve (ZMod p) ↦ V.toAffine.Point) heq_W).toEquiv.trans
      (twistIso E (1 : ZMod p) d₀ u hu_ne (by rw [hu_eq, mul_one, sq]))
    rw [Nat.card_congr e.symm]
    have hnonneg : 0 ≤ (p : ℤ) + 1 - E.frobeniusTrace p := hcardW ▸ Int.natCast_nonneg _
    exact_mod_cast (by rw [Int.natAbs_of_nonneg hnonneg]; exact hcardW :
      (Nat.card W.toAffine.Point : ℤ) = ((p : ℤ) + 1 - E.frobeniusTrace p).natAbs)
  · right
    have h2ne : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp2
    let countEq (f : ZMod p) : ℕ := Fintype.card {y : ZMod p // y ^ 2 = f}
    have hcard_weier : ∀ (V : WeierstrassCurve (ZMod p)) [V.IsElliptic],
        V.a₁ = 0 → V.a₂ = 0 → V.a₃ = 0 →
        Nat.card V.toAffine.Point = 1 + ∑ x : ZMod p, countEq (x ^ 3 + V.a₄ * x + V.a₆) := by
      intro V _ h1 h2 h3
      let e : V.toAffine.Point ≃ Option (Σ x : ZMod p, {y : ZMod p // y ^ 2 = x ^ 3 + V.a₄ * x + V.a₆}) :=
        { toFun := fun P ↦ match P with
            | 0 => none
            | .some x y h => some ⟨x, ⟨y, by
                have := h.left; rw [Affine.equation_iff', h1, h2, h3] at this
                linear_combination this⟩⟩
          invFun := fun o ↦ match o with
            | none => 0
            | some ⟨x, ⟨y, hy⟩⟩ => .some x y (V.toAffine.equation_iff_nonsingular.mp (by
                rw [Affine.equation_iff', h1, h2, h3]; linear_combination hy))
          left_inv := fun P ↦ by cases P <;> rfl
          right_inv := fun o ↦ by rcases o with _ | ⟨x, ⟨y, _⟩⟩ <;> rfl }
      rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_sigma, add_comm]
    have hpoint_W : Nat.card W.toAffine.Point =
        1 + ∑ x : ZMod p, countEq (x ^ 3 + (E.a : ZMod p) * x + (E.b : ZMod p)) :=
      hcard_weier W rfl rfl rfl
    have hpoint_W' : Nat.card W'.toAffine.Point =
        1 + ∑ x : ZMod p, countEq (d₀ ^ 3 * (x ^ 3 + (E.a : ZMod p) * x + (E.b : ZMod p))) := by
      rw [hcard_weier W' rfl rfl rfl]
      refine congrArg (1 + ·) (Finset.sum_equiv (Equiv.mulLeft₀ d₀ hd₀) (by simp) fun x _ ↦ ?_).symm
      exact congrArg countEq (by simp [W', EllipticModelℤ.twistCurve]; ring)
    have hsum_two : ∀ v : ZMod p, countEq v + countEq (d₀ ^ 3 * v) = 2 := by
      have hcount_zero : countEq 0 = 1 :=
        Fintype.card_eq_one_iff.mpr ⟨⟨0, by simp⟩, fun ⟨y, hy⟩ ↦ Subtype.ext (sq_eq_zero_iff.mp hy)⟩
      have hcount_sq : ∀ {c : ZMod p}, c ≠ 0 → IsSquare c → countEq c = 2 := by
        rintro c hc ⟨r, hr⟩
        have hr0 : r ≠ 0 := fun h ↦ hc (by simp [hr, h])
        have hr_neg' : r ≠ -r := fun h ↦ hr0 ((mul_eq_zero.mp (by linear_combination h)).resolve_left h2ne)
        let e2 : {y : ZMod p // y ^ 2 = c} ≃ Bool :=
          { toFun := fun y ↦ decide (y.1 = r)
            invFun := fun b ↦ if b then ⟨r, by rw [hr, sq]⟩ else ⟨-r, by rw [hr]; ring⟩
            left_inv := fun ⟨y, hy⟩ ↦ Subtype.ext <| by
              rcases (sq_eq_sq_iff_eq_or_eq_neg (a := y) (b := r)).mp (by rw [hy, hr, sq]) with h | h
              · simp [h]
              · simp [h, hr_neg'.symm]
            right_inv := fun | true => by simp | false => by simp [hr_neg'.symm] }
        exact (Fintype.card_congr e2).trans Fintype.card_bool
      have hcount_nonsq : ∀ {c : ZMod p}, ¬ IsSquare c → countEq c = 0 := fun hnsq ↦
        Fintype.card_eq_zero_iff.mpr ⟨fun ⟨y, hy⟩ ↦ hnsq ⟨y, by rw [← sq, hy]⟩⟩
      intro v
      by_cases hv0 : v = 0
      · simp [hv0, hcount_zero]
      · have hd3_nsq : ¬ IsSquare (d₀ ^ 3) := fun ⟨w, hw⟩ ↦ hsq ⟨w / d₀, by
          calc d₀ = d₀ ^ 3 / d₀ ^ 2 := by field_simp [hd₀]
            _ = (w * w) / d₀ ^ 2 := by rw [hw]
            _ = (w / d₀) * (w / d₀) := by ring⟩
        by_cases hv_sq : IsSquare v
        · have hprod_nsq : ¬ IsSquare (d₀ ^ 3 * v) := fun ⟨w, hw⟩ ↦ by
            rcases hv_sq with ⟨u, hu⟩
            have hu0 : u ≠ 0 := fun h ↦ hv0 (by simp [hu, h])
            exact hd3_nsq ⟨w / u, by field_simp [hu0]; rw [sq, ← hu, hw, ← sq]⟩
          rw [hcount_sq hv0 hv_sq, hcount_nonsq hprod_nsq]
        · have hprod_sq : IsSquare (d₀ ^ 3 * v) := by
            have hd_leg : legendreSym p (d₀.val : ℤ) = -1 := by
              rw [legendreSym.eq_neg_one_iff]; simpa [ZMod.natCast_zmod_val] using hsq
            have hv_leg : legendreSym p (v.val : ℤ) = -1 := by
              rw [legendreSym.eq_neg_one_iff]; simpa [ZMod.natCast_zmod_val] using hv_sq
            have hnz : ((d₀.val ^ 3 * v.val : ℕ) : ZMod p) ≠ 0 := by push_cast; simp [hd₀, hv0]
            simpa [ZMod.natCast_zmod_val] using (legendreSym.eq_one_iff' p hnz).mp (by
              push_cast; rw [pow_three, legendreSym.mul, legendreSym.mul, legendreSym.mul, hd_leg, hv_leg]; norm_num)
          rw [hcount_nonsq hv_sq, hcount_sq (mul_ne_zero (pow_ne_zero 3 hd₀) hv0) hprod_sq]
    have hsum_eq : Nat.card W.toAffine.Point + Nat.card W'.toAffine.Point = 2 * p + 2 := by
      have htot : ∑ x : ZMod p, (countEq (x ^ 3 + (E.a : ZMod p) * x + (E.b : ZMod p)) +
          countEq (d₀ ^ 3 * (x ^ 3 + (E.a : ZMod p) * x + (E.b : ZMod p)))) = 2 * p := by
        simp_rw [hsum_two, Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul]; ring
      rw [Finset.sum_add_distrib] at htot; rw [hpoint_W, hpoint_W']; omega
    have hcardW' : (Nat.card W'.toAffine.Point : ℤ) = (p : ℤ) + 1 + E.frobeniusTrace p := by
      have : (Nat.card W.toAffine.Point : ℤ) + (Nat.card W'.toAffine.Point : ℤ) = 2 * (p : ℤ) + 2 := by
        exact_mod_cast hsum_eq
      linarith
    exact_mod_cast (by rw [Int.natAbs_of_nonneg (hcardW' ▸ Int.natCast_nonneg _)]; exact hcardW' :
      (Nat.card W'.toAffine.Point : ℤ) = ((p : ℤ) + 1 + E.frobeniusTrace p).natAbs)

lemma twistCurve_card_dvd_piPrimeProd :
    Nat.card (E.twistCurve d₀).toAffine.Point ∣ piPrimeProd E p := by
  dsimp only [piPrimeProd]
  rcases twistCurve_card_eq_add_or_sub E hp2 hp_good hd₀ with h | h <;> rw [h]
  · exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  · exact dvd_mul_left _ _

end TwistCard

private lemma odd_trace_ramifiedGoodSubgroup_eq_top
    (hp2 : p ≠ 2)
    (hp_good : E.HasGoodReductionAt p) (hp_odd : p % 2 = 1) (ha_odd : Odd (E.frobeniusTrace p))
    (d : ℚ_[p]) (hd : d ≠ 0) (hdv : d.valuation = 1) :
    ramifiedGoodSubgroup E hp2 d = ⊤ := by
  rw [AddSubgroup.eq_top_iff']
  intro P
  rw [mem_ramifiedGoodSubgroup_iff hp2 hd hdv P]
  cases P with
  | zero => exact Or.inl rfl
  | some x y hns =>
    right
    by_contra hbad
    let x₀ : ℚ_[p] := x / d
    have hx₀_norm : ‖x₀‖ ≤ 1 := by
      by_cases hx0 : x = 0
      · simp [x₀, hx0]
      · refine (Padic.norm_le_one_iff_val_nonneg x₀).mpr ?_
        have hgt : 0 < x.valuation := lt_of_not_ge fun hle ↦
          hbad ⟨by simpa [Affine.Point.xCoord_some] using hx0, by simpa [Affine.Point.xCoord_some] using hle⟩
        simp only [x₀, div_eq_mul_inv, Padic.valuation_mul hx0 (inv_ne_zero hd), Padic.valuation_inv d, hdv]
        omega
    let x₀_int : ℤ_[p] := ⟨x₀, hx₀_norm⟩
    have heq_cubic : y ^ 2 / d ^ 3 = x₀ ^ 3 + (E.a : ℚ_[p]) * x₀ + (E.b : ℚ_[p]) := by
      have h1 := hns.left; rw [Affine.equation_iff'] at h1
      simp only [EllipticModelℤ.twistCurve] at h1
      simp only [x₀]; field_simp [hd]; linear_combination h1
    have hy_val : y = 0 ∨ 1 ≤ (y ^ 2 / d ^ 3).valuation := by
      by_cases hy0 : y = 0
      · exact Or.inl hy0
      · right
        have hnorm_rhs : ‖y ^ 2 / d ^ 3‖ ≤ 1 := by
          rw [heq_cubic]
          refine le_trans (IsUltrametricDist.norm_add_le_max _ _) (max_le ?_ (Padic.norm_int_le_one _))
          refine le_trans (IsUltrametricDist.norm_add_le_max _ _) (max_le ?_ ?_)
          · rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hx₀_norm
          · rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (Padic.norm_int_le_one _)).trans hx₀_norm
        have hv_div := (Padic.norm_le_one_iff_val_nonneg (y ^ 2 / d ^ 3)).mp hnorm_rhs
        have hv_eq : (y ^ 2 / d ^ 3).valuation = 2 * y.valuation - 3 := by
          rw [div_eq_mul_inv, Padic.valuation_mul (pow_ne_zero 2 hy0) (inv_ne_zero (pow_ne_zero 3 hd)),
            Padic.valuation_inv (d ^ 3), Padic.valuation_pow y 2, Padic.valuation_pow d 3, hdv]; ring
        omega
    have hr_root : (x₀_int.toZMod) ^ 3 + (E.a : ZMod p) * (x₀_int.toZMod) + (E.b : ZMod p) = 0 := by
      have hcoe : ((x₀_int ^ 3 + (E.a : ℤ_[p]) * x₀_int + (E.b : ℤ_[p]) : ℤ_[p]) : ℚ_[p]) =
          x₀ ^ 3 + (E.a : ℚ_[p]) * x₀ + (E.b : ℚ_[p]) := by
        simp only [PadicInt.coe_add, PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_intCast]; rfl
      have hint_cubic : (x₀_int ^ 3 + (E.a : ℤ_[p]) * x₀_int + (E.b : ℤ_[p])).toZMod = 0 := by
        rcases hy_val with hy0 | hval1
        · rw [show x₀_int ^ 3 + (E.a : ℤ_[p]) * x₀_int + (E.b : ℤ_[p]) = 0 from Subtype.ext <| by
            change ((_ : ℤ_[p]) : ℚ_[p]) = 0; rw [hcoe, ← heq_cubic, hy0]; simp, map_zero]
        · rw [padicInt_toZMod_eq_zero_iff, PadicInt.isUnit_iff]
          have hne0 : y ^ 2 / d ^ 3 ≠ 0 := fun h0 ↦ by rw [h0, Padic.valuation_zero] at hval1; omega
          exact ne_of_lt <| by
            change ‖((x₀_int ^ 3 + (E.a : ℤ_[p]) * x₀_int + (E.b : ℤ_[p]) : ℤ_[p]) : ℚ_[p])‖ < 1
            rw [hcoe, ← heq_cubic, Padic.norm_eq_zpow_neg_valuation hne0]
            exact (zpow_lt_one_iff_right₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt : (1 : ℝ) < p)).mpr (by omega)
      simpa only [map_add, map_mul, map_pow, map_intCast] using hint_cubic
    let r := x₀_int.toZMod
    let W := E.toWeierstrassCurve (ZMod p)
    have : W.IsElliptic := E.isElliptic_zmod hp_good
    have hns_r : W.toAffine.Nonsingular r 0 := W.toAffine.equation_iff_nonsingular.mp (by
      rw [Affine.equation_iff']; simp only [W, EllipticModelℤ.toWeierstrassCurve]; linear_combination hr_root.symm)
    let T : W.toAffine.Point := .some r 0 hns_r
    have hT_two : (2 : ℕ) • T = 0 := by
      have hneg : -T = T := by
        dsimp only [T]; rw [Affine.Point.neg_some]; congr 1; simp [W, EllipticModelℤ.toWeierstrassCurve, Affine.negY]
      rw [two_nsmul]; calc T + T = T + -T := by rw [hneg]
        _ = 0 := add_neg_cancel T
    have hord2 : addOrderOf T = 2 :=
      (Nat.dvd_prime Nat.prime_two).mp (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hT_two) |>.resolve_left fun h1 ↦
        Affine.Point.some_ne_zero hns_r (by
          have h1T : (1 : ℕ) • T = 0 := h1 ▸ addOrderOf_nsmul_eq_zero T
          rwa [one_nsmul] at h1T)
    have hdvd_card : 2 ∣ Nat.card W.toAffine.Point := hord2 ▸ addOrderOf_dvd_natCard T
    have hdvd_z : (2 : ℤ) ∣ (p : ℤ) + 1 - E.frobeniusTrace p :=
      card_point_eq_sub_frobeniusTrace E hp_good ▸ Int.natCast_dvd_natCast.mpr hdvd_card
    have ha_mod2 : E.frobeniusTrace p % 2 = 1 := Int.odd_iff.mp ha_odd
    have hmod2 : ((p : ℤ) + 1 - E.frobeniusTrace p) % 2 = 0 := Int.emod_eq_zero_of_dvd hdvd_z
    omega

end GoodPrimeCurve

/-- **Notation 7.9 & Lemma 7.10** (Construction of an infinite set `S` of simultaneous primes,
unconditionally):
There exist a finite set of primes `Λ`, uniform constants `κ ≥ 1` and `P₀ ≥ 16`, and an infinite
set of primes `S : Set ℕ` such that every `p ∈ S` has good reduction for `E` and `mestreBadConst E`,
lies above `P₀`, satisfies `p ≡ 1 (mod 4)`, `Odd (E.frobeniusTrace p)`, `p ∤ #E_{d₀}(𝔽_p)` and
`Nat.card (lambdaPartQuot E_{d₀}(𝔽_p) Λ) ≤ κ` for every `d₀ ∈ (ZMod p)ˣ`, has
`ramifiedGoodSubgroup E hp2 d = ⊤` for `d.valuation = 1`, and for distinct `p ≠ q` in `S`,
`p ∉ Λ` and `piPrimeProd E p` and `piPrimeProd E q` share only prime factors in `Λ`. -/
theorem lemma_7_10 (E : EllipticModelℤ)
    (hncm : E.IsNonCM)
    (h2tor : ∀ T : (E.toWeierstrassCurve ℚ).toAffine.Point, (2 : ℕ) • T = 0 → T = 0) :
    ∃ (Λ : Finset ℕ) (κ P₀ : ℕ) (S : Set ℕ),
      (∀ ℓ ∈ Λ, ℓ.Prime) ∧
      1 ≤ κ ∧
      16 ≤ P₀ ∧ 7 ≤ P₀ ∧
      let H := mestreHypothesesH0ToH2OfNonCM E hncm
      (∃ P₀_mestre : ℕ, 16 ≤ P₀_mestre ∧ P₀_mestre ≤ P₀ ∧
        ∀ {p : ℕ} [Fact p.Prime], P₀_mestre ≤ p →
          ∀ {d₀ : ZMod p} (hd₀ : d₀ ≠ 0)
            (R : lambdaPartQuot (E.twistCurve d₀).toAffine.Point Λ ×
              lambdaPartQuot (E.twistCurve d₀).toAffine.Point Λ),
            ¬ p ∣ Nat.card (E.twistCurve d₀).toAffine.Point →
            Nat.card (lambdaPartQuot (E.twistCurve d₀).toAffine.Point Λ) ≤ κ →
            ∃ (hp₁ : H.ϕ₁.HasGoodReductionAt p) (hp₂ : H.ϕ₂.HasGoodReductionAt p),
              let G := (E.twistCurve d₀).toAffine.Point
              let n := ∏ ℓ ∈ (Nat.card G).primeFactors \ Λ, ℓ
              ∃ c ∈ cnRSet H.ϕ₁ H.ϕ₂ hp₁ hp₂ hd₀ Λ R n, c.w ≠ 0 ∧ H.ϕ₁.IsUnramifiedAt hp₁ hd₀ c) ∧
      S.Infinite ∧
      (∀ p ∈ S,
        p.Prime ∧ P₀ ≤ p ∧ 5 ≤ p ∧ p ≠ 2 ∧ p ∉ Λ ∧
        E.HasGoodReductionAt p ∧ ¬ ((p : ℤ) ∣ mestreBadConst E) ∧
        p % 4 = 1 ∧ Odd (E.frobeniusTrace p) ∧
        (∀ _hp_prime : Fact p.Prime, ∀ d₀ : (ZMod p)ˣ,
          ¬ p ∣ Nat.card (E.twistCurve (d₀ : ZMod p)).toAffine.Point ∧
          Nat.card (lambdaPartQuot (E.twistCurve (d₀ : ZMod p)).toAffine.Point Λ) ≤ κ) ∧
        (∀ _hp_prime : Fact p.Prime, ∀ hp2 : p ≠ 2, ∀ d : ℚ_[p], d ≠ 0 → d.valuation = 1 →
          ramifiedGoodSubgroup E hp2 d = ⊤)) ∧
      (∀ p ∈ S, ∀ q ∈ S, p ≠ q →
        ∀ r : ℕ, r.Prime → r ∉ Λ → r ∣ piPrimeProd E p → ¬ r ∣ piPrimeProd E q) := by
  classical
  obtain ⟨N_E, ℓ₀, k, hN_ge1, h4_dvd, hℓ₀_prime, hℓ₀_gt2, hℓ₀_not_mem, _, h78⟩ :=
    lemma_7_8 E hncm h2tor
  let Λ : Finset ℕ := N_E.primeFactors
  have hΛ_prime : ∀ ℓ ∈ Λ, ℓ.Prime := fun ℓ hℓ ↦ Nat.prime_of_mem_primeFactors hℓ
  let κ : ℕ := kappaBound Λ k
  have hκ_ge1 : 1 ≤ κ := kappaBound_pos hΛ_prime k
  let H := mestreHypothesesH0ToH2OfNonCM E hncm
  have hH3 := mestreHypothesisH3_of_nonCM E hncm
  obtain ⟨P₀_mestre, hPm_16, hPm_prop⟩ := prop_6_11_exists_unramified H hH3 hncm κ hκ_ge1
  let P₀ : ℕ := max P₀_mestre (max (Λ.sup id + 1) (max (ℓ₀ + 1) (max 16 ((mestreBadConst E).natAbs + 1))))
  have hP₀_16 : 16 ≤ P₀ := le_trans (by omega) (le_max_right P₀_mestre _)
  have hP₀_7 : 7 ≤ P₀ := by omega
  let nextPrime (prev : Finset ℕ) :
      {p : ℕ // p.Prime ∧ P₀ ≤ p ∧ prev.sup id < p ∧
        p ≠ 2 ∧ E.HasGoodReductionAt p ∧ ¬ ((p : ℤ) ∣ mestreBadConst E) ∧
        p % 4 = 1 ∧ Odd (E.frobeniusTrace p) ∧
        (p : ZMod ℓ₀) = 1 ∧ (E.frobeniusTrace p : ZMod ℓ₀) = 0 ∧
        (∀ ℓ ∈ Λ, padicValNat ℓ ((p : ℤ) + 1 - E.frobeniusTrace p).natAbs +
          padicValNat ℓ ((p : ℤ) + 1 + E.frobeniusTrace p).natAbs = k ℓ) ∧
        (∀ r ∈ (∏ q ∈ prev, piPrimeProd E q).primeFactors \ insert ℓ₀ Λ,
          (p : ZMod r) = 1 ∧ (E.frobeniusTrace p : ZMod r) = 0)} :=
    let R := (∏ q ∈ prev, piPrimeProd E q).primeFactors \ insert ℓ₀ Λ
    have hR : ∀ r ∈ R, r.Prime ∧ r ∉ Λ ∧ r ≠ ℓ₀ := fun r hr ↦ by
      rcases Finset.mem_sdiff.mp hr with ⟨hr_pf, hr_not⟩
      exact ⟨Nat.prime_of_mem_primeFactors hr_pf,
        fun h ↦ hr_not (Finset.mem_insert_of_mem h), fun h ↦ hr_not (h ▸ Finset.mem_insert_self _ _)⟩
    have hex := h78 (max P₀ (prev.sup id + 1)) R hR
    have hp := Classical.choose_spec hex
    ⟨Classical.choose hex, hp.2.1, (le_max_left _ _).trans hp.1,
      by have := (le_max_right P₀ (prev.sup id + 1)).trans hp.1; omega,
      hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1, hp.2.2.2.2.2.2.1,
      hp.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2⟩
  let chain : ℕ → Finset ℕ := Nat.rec ∅ (fun _ prev ↦ insert (nextPrime prev).1 prev)
  let p_seq : ℕ → ℕ := fun n ↦ (nextPrime (chain n)).1
  have hmem_chain : ∀ {m n : ℕ}, m < n → p_seq m ∈ chain n := fun {m n} hmn ↦ by
    induction n with
    | zero => omega
    | succ n ih => rcases Nat.lt_succ_iff_lt_or_eq.mp hmn with hlt | rfl <;>
                     [exact Finset.mem_insert_of_mem (ih hlt); exact Finset.mem_insert_self _ _]
  have hp_seq_mono : StrictMono p_seq := strictMono_nat_of_lt_succ fun n ↦
    lt_of_le_of_lt (Finset.le_sup (f := id) (Finset.mem_insert_self _ _)) (nextPrime (chain (n + 1))).2.2.2.1
  have hhasse_seq : ∀ (q : ℕ) [Fact q.Prime], P₀ ≤ q → E.HasGoodReductionAt q →
      (E.frobeniusTrace q : ZMod ℓ₀) = 0 →
      0 < (q : ℤ) + 1 - E.frobeniusTrace q ∧ 0 < (q : ℤ) + 1 + E.frobeniusTrace q ∧
      ¬ q ∣ ((q : ℤ) + 1 - E.frobeniusTrace q).natAbs ∧
      ¬ q ∣ ((q : ℤ) + 1 + E.frobeniusTrace q).natAbs := fun q _ hq_P₀ hq_good ha_mod ↦ by
    have : NeZero ℓ₀ := ⟨hℓ₀_prime.ne_zero⟩
    have : Fact (1 < ℓ₀) := ⟨hℓ₀_prime.one_lt⟩
    exact hasse_pos_and_not_dvd_of_ge_seven E hq_good (by omega)
      ⟨fun h1 ↦ one_ne_zero (by rwa [h1, Int.cast_one] at ha_mod),
       fun h1 ↦ one_ne_zero (by rwa [h1, Int.cast_neg, Int.cast_one, neg_eq_zero] at ha_mod)⟩
  refine ⟨Λ, κ, P₀, Set.range p_seq, hΛ_prime, hκ_ge1, hP₀_16, hP₀_7,
    ⟨P₀_mestre, hPm_16, le_max_left _ _, fun {p} _ hp_m {d₀} hd₀ R hnp hκ ↦ hPm_prop hp_m hd₀ Λ R hΛ_prime hnp hκ⟩,
    Set.infinite_range_of_injective hp_seq_mono.injective, ?_, ?_⟩
  · rintro p ⟨n, rfl⟩
    set pn := p_seq n
    obtain ⟨hpn_p, hpn_P₀, _, hpn_ne2, hpn_good, hpn_bad, hpn_mod4, hpn_odd,
      _, ha_mod_ℓ₀, hpn_val, _⟩ := (nextPrime (chain n)).2
    have hpn_not_Λ : pn ∉ Λ := fun hmem ↦
      absurd ((le_max_left (Λ.sup id + 1) _).trans (le_max_right P₀_mestre _) |>.trans
        (hpn_P₀.trans (Finset.le_sup (f := id) hmem))) (Nat.not_succ_le_self _)
    refine ⟨hpn_p, hpn_P₀, le_trans (by norm_num) (hP₀_16.trans hpn_P₀), hpn_ne2, hpn_not_Λ, hpn_good, hpn_bad, hpn_mod4, hpn_odd, ?_, ?_⟩
    · intro _ d₀
      have : Fact pn.Prime := ⟨hpn_p⟩
      obtain ⟨hpos_m, hpos_p, hnd_m, hnd_p⟩ := hhasse_seq pn hpn_P₀ hpn_good ha_mod_ℓ₀
      have hcard_alt := twistCurve_card_eq_add_or_sub E hpn_ne2 hpn_good d₀.ne_zero
      refine ⟨by rcases hcard_alt with h | h <;> rw [h] <;> assumption, ?_⟩
      let G := (E.twistCurve (d₀ : ZMod pn)).toAffine.Point
      have : Finite G := finite_point_of_finite (E.twistCurve (d₀ : ZMod pn))
      rw [natCard_lambdaPartQuot]
      change lambdaPartNat G Λ ≤ kappaBound Λ k
      rw [lambdaPartNat, kappaBound]
      refine le_trans (Finset.prod_le_prod fun ℓ hℓ' ↦ ?_)
        (Finset.prod_le_prod_of_subset_of_one_le Finset.inter_subset_right fun ℓ hℓ _ ↦ Nat.one_le_pow _ _ (hΛ_prime ℓ hℓ).pos)
      have hℓ : ℓ ∈ Λ := (Finset.mem_inter.mp hℓ').2
      refine Nat.pow_le_pow_right (hΛ_prime ℓ hℓ).pos ?_
      have hm_ne : ((pn : ℤ) + 1 - E.frobeniusTrace pn).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hpos_m.ne'
      have hp_ne : ((pn : ℤ) + 1 + E.frobeniusTrace pn).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hpos_p.ne'
      rw [Nat.factorization_def _ (hΛ_prime ℓ hℓ), ← Nat.padicValNat_def]
      have h2 := hpn_val ℓ hℓ
      rcases hcard_alt with hG_eq | hG_eq <;> rw [hG_eq] <;> omega
    · intro _ hp2 d hd hdv
      exact odd_trace_ramifiedGoodSubgroup_eq_top E hp2 hpn_good
        (hpn_p.eq_two_or_odd.resolve_left hpn_ne2) hpn_odd d hd hdv
  · rintro p ⟨m, rfl⟩ q ⟨n, rfl⟩ hpq r hr_p hr_Λ hr_dvd_p hr_dvd_q
    wlog hmn : m < n generalizing m n
    · exact this n m hpq.symm hr_dvd_q hr_dvd_p (lt_of_le_of_ne (not_lt.mp hmn) fun h ↦ hpq (congrArg p_seq h.symm))
    have h2_mem_Λ : 2 ∈ Λ := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, dvd_trans (by norm_num) h4_dvd, by omega⟩
    have hr_ne_2 : r ≠ 2 := fun h2 ↦ hr_Λ (h2 ▸ h2_mem_Λ)
    have hcontra_mod : ∀ (i s : ℕ), s.Prime → s ≠ 2 → (p_seq i : ZMod s) = 1 →
        (E.frobeniusTrace (p_seq i) : ZMod s) = 0 → s ∣ piPrimeProd E (p_seq i) → False :=
      fun i s hs_pr hs_ne2 hp_s ha_s hs_dvd ↦ by
        obtain ⟨hi_p, hi_P₀, _, _, hi_good, _, _, _, _, ha_mod_i, _, _⟩ := (nextPrime (chain i)).2
        have : Fact (p_seq i).Prime := ⟨hi_p⟩
        obtain ⟨hpos_m, hpos_p, _, _⟩ := hhasse_seq (p_seq i) hi_P₀ hi_good ha_mod_i
        have hprod_zmod : (piPrimeProd E (p_seq i) : ZMod s) = 4 := by
          dsimp only [piPrimeProd]; push_cast
          have h1 : (((p_seq i : ℤ) + 1 - E.frobeniusTrace (p_seq i)).natAbs : ZMod s) = 2 := by
            rw [← Int.cast_natCast (R := ZMod s), Int.natAbs_of_nonneg hpos_m.le]; push_cast; rw [hp_s, ha_s]; ring
          have h2 : (((p_seq i : ℤ) + 1 + E.frobeniusTrace (p_seq i)).natAbs : ZMod s) = 2 := by
            rw [← Int.cast_natCast (R := ZMod s), Int.natAbs_of_nonneg hpos_p.le]; push_cast; rw [hp_s, ha_s]; ring
          rw [hp_s, h1, h2]; ring
        have : Fact (1 < s) := ⟨hs_pr.one_lt⟩
        have hdvd4 : s ∣ 4 := (ZMod.natCast_eq_zero_iff 4 s).mp <| by
          simpa [(ZMod.natCast_eq_zero_iff _ _).mpr hs_dvd] using hprod_zmod.symm
        exact hs_ne2 ((Nat.prime_dvd_prime_iff_eq hs_pr Nat.prime_two).mp
          (hs_pr.dvd_of_dvd_pow (show s ∣ 2 ^ 2 by omega)))
    have hprod_pos : 0 < ∏ u ∈ chain n, piPrimeProd E u := by
      refine Finset.prod_pos fun u hu ↦ ?_
      have hchain_ex : ∀ k, u ∈ chain k → ∃ i, u = p_seq i := fun k ↦ by
        induction k with
        | zero => simp [chain]
        | succ k ih => intro hu'; rcases Finset.mem_insert.mp hu' with rfl | hu'' <;>
                         [exact ⟨k, rfl⟩; exact ih hu'']
      obtain ⟨i, rfl⟩ := hchain_ex n hu
      obtain ⟨hi_p, hi_P₀, _, _, hi_good, _, _, _, _, ha_mod_i, _, _⟩ := (nextPrime (chain i)).2
      have : Fact (p_seq i).Prime := ⟨hi_p⟩
      obtain ⟨h1, h2, _, _⟩ := hhasse_seq (p_seq i) hi_P₀ hi_good ha_mod_i
      exact mul_pos (mul_pos hi_p.pos (Int.natAbs_pos.mpr h1.ne')) (Int.natAbs_pos.mpr h2.ne')
    have hr_ne_ℓ₀ : r ≠ ℓ₀ := fun hr_eq ↦ by
      obtain ⟨_, _, _, _, _, _, _, _, hp_mod, ha_mod, _, _⟩ := (nextPrime (chain m)).2
      exact hcontra_mod m ℓ₀ hℓ₀_prime hℓ₀_gt2.ne' hp_mod ha_mod (hr_eq ▸ hr_dvd_p)
    have hr_mem_R : r ∈ (∏ u ∈ chain n, piPrimeProd E u).primeFactors \ insert ℓ₀ Λ :=
      Finset.mem_sdiff.mpr ⟨Nat.mem_primeFactors.mpr ⟨hr_p, dvd_trans hr_dvd_p (Finset.dvd_prod_of_mem _ (hmem_chain hmn)),
        hprod_pos.ne'⟩, by simp [hr_ne_ℓ₀, hr_Λ]⟩
    obtain ⟨hq_mod, haq_mod⟩ := (nextPrime (chain n)).2.2.2.2.2.2.2.2.2.2.2.2 r hr_mem_R
    exact hcontra_mod n r hr_p hr_ne_2 hq_mod haq_mod hr_dvd_q

end SimultaneousPrimeSet

end Kummer
