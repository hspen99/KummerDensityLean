/-
Copyright (c) 2026 Kummer Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Kummer.External
import Kummer.Serre.DivisionField

import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.Topology.Compactness.Compact
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Frobenius.Reduction
import TauCeti.AlgebraicGeometry.EllipticCurve.HasseBound
import TauCeti.AlgebraicGeometry.EllipticCurve.IntegralModel
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Torsion.Structure
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.WeilPairing.BaseChange
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.WeilPairing.Bilinear
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Prime.Rat
import TauCeti.NumberTheory.Chebotarev.PrimeCounting.FrobeniusPrimeCount
import TauCeti.NumberTheory.NumberField.Cyclotomic.Frobenius
import TauCeti.NumberTheory.NumberField.Frobenius
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.NumberTheory.Padics.ExpLog
import TauCeti.NumberTheory.Padics.Factorial
import TauCeti.NumberTheory.Padics.PadicIntegers
import TauCeti.RingTheory.DedekindDomain.SInteger.Quotient
import TauCeti.RingTheory.PowerSeries.Weierstrass.Strassmann

/-!
# Serre's Trace Density Zero Theorem for Nonzero Traces (`[22, Thm. 20]`)

This file proves unconditionally (without assuming `[SerreTraceDensityZero]`, and without CM
restrictions) that for every elliptic curve `E / ℚ` given by an integral short-Weierstrass model
`EllipticModelℤ` and every nonzero integer `a ≠ 0`, the set of primes of good reduction with
Frobenius trace `a_p(E) = a` has natural density `0`:

```lean
theorem Kummer.serre_trace_ne_zero_density_zero
    (E : EllipticModelℤ) (a : ℤ) (ha : a ≠ 0) :
    HasPrimeNaturalDensity {p : ℕ | E.HasGoodReductionAt p ∧ E.frobeniusTrace p = a} 0
```

## Proof Outline

1. Pick one prime `q ≥ 5` of good reduction for `E`. By Hasse's bound and the fact that `4q` is not
   a square, `D₀ = 4q - a_q² > 0`. Pick one prime `ℓ ≥ 7` with `ℓ ∤ a · E.discr · q · D₀` such that
   `-D₀ = a_q² - 4q` is a nonzero square modulo `ℓ`.
2. By Hensel's lemma, `X² - a_q X + q` splits over `ℤ_[ℓ]` into units `λ₁, λ₂` with unit difference
   `δ = λ₁ - λ₂`. Raising to `L = ℓ(ℓ - 1)` produces principal units `u₁, u₂ ∈ 1 + ℓ² ℤ_[ℓ]`, and
   the Lucas-sequence bound `|λ₁^L + λ₂^L| ≤ 2 q^{L/2} < q^L` shows
   `(1 - u₁)(1 - u₂) = N_L > 0` in `ℤ`, fixing a finite valuation bound `v₀ = v_ℓ(a · N_L)`.
3. For every `(α, δ) ∈ ℤ_[ℓ] × ℤ_[ℓ]`, the restricted `ℓ`-adic power series
   `F_{α,δ}(t) = α exp(t log u₁) + δ exp(t log u₂) - a` agrees with `α u₁^t + δ u₂^t - a` at
   every `t : ℕ`, has Gauss norm at least `ℓ^{-v₀}` (by the 3-term recurrence at `t = 0, 1, 2`),
   and coefficients `‖c_m‖ ≤ ℓ^{-m}` for `m ≥ 1`. By Strassmann's theorem, `F_{α,δ}` has at most
   `v₀` zeros in `ℤ_[ℓ]`. By compactness of `ℤ_[ℓ] × ℤ_[ℓ]`, for every `k : ℕ` there exists
   `n_k ≥ 1` such that for all `(α, δ) ∈ ℤ_[ℓ] × ℤ_[ℓ]`, at most `v₀` integers `t < ℓ^k` satisfy
   `‖F_{α,δ}(t)‖ ≤ ℓ^{-n_k}`.
4. On the `M = ℓ^{n_k}` division field `K_M = ℚ(E[M])`, an arithmetic Frobenius `σ_q` at `q`
   satisfies `g_q² - a_q g_q + q I = 0`, so its powers decompose via two spectral projectors
   `P₁, P₂` as `g_q^m = λ₁^m P₁ + λ₂^m P₂`. Setting `h = σ_q^L`, double-counting pairs
   `(x, t) ∈ Gal(K_M / ℚ) × {0, ..., ℓ^k - 1}` with `tr(ρ(x h^t)) = a (mod M)` yields
   `#{g ∈ Gal(K_M / ℚ) | tr(ρ(g)) = a (mod M)} / #Gal(K_M / ℚ) ≤ v₀ / ℓ^k`.
5. Applying Chebotarev's natural density theorem (`NumberField.Chebotarev.hasNaturalDensity_frobeniusPrimeSet`)
   and letting `k → ∞` squeezes the natural density of `{p | E.HasGoodReductionAt p ∧ a_p = a}` to `0`.
-/

open Filter Function IsDedekindDomain NumberField Polynomial Set Topology WeierstrassCurve
open scoped Classical IntermediateField NumberField Pointwise

namespace Kummer

/-! ## Section 1: Division Field, Galois Representation, and Frobenius Trace -/

section DivisionFieldFrobenius

section DivisionFieldRep
variable (W : WeierstrassCurve ℚ) (M : ℕ)

private lemma map_torsion_eq_of_restrict_eq
    {σ₁ σ₂ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ}
    (h : restrictToDivisionFieldAlg W M σ₁ = restrictToDivisionFieldAlg W M σ₂)
    (P : AddSubgroup.torsionBy (W ⁄ (AlgebraicClosure ℚ)).toAffine.Point (M : ℤ)) :
    Affine.Point.map σ₁.toAlgHom P.1 = Affine.Point.map σ₂.toAlgHom P.1 := by
  let L := divisionFieldAlg W M
  obtain ⟨P_L, hPL⟩ := exists_map_divisionFieldAlg_eq P.2
  rw [← hPL, Affine.Point.map_map, Affine.Point.map_map]
  exact congrArg (fun φ : L →ₐ[ℚ] AlgebraicClosure ℚ ↦ Affine.Point.map φ P_L)
    (AlgHom.ext fun y ↦ congrArg (fun ρ : L ≃ₐ[ℚ] L ↦ (ρ y : AlgebraicClosure ℚ)) h)

section Basis
variable (b_alg : Module.Basis (Fin 2) (ZMod M)
  (AddSubgroup.torsionBy (W ⁄ (AlgebraicClosure ℚ)).toAffine.Point (M : ℤ)))
include b_alg

private noncomputable def divisionFieldRep :
    (divisionFieldAlg W M ≃ₐ[ℚ] divisionFieldAlg W M) →* Matrix (Fin 2) (Fin 2) (ZMod M) where
  toFun σ_L := LinearMap.toMatrix b_alg b_alg
    (torsionLinearEquivOfAlgEquiv W M
      (lift_algEquiv_of_divisionFieldAlg W M σ_L).choose).toLinearMap
  map_one' := by
    have h1 : (torsionLinearEquivOfAlgEquiv W M
        (lift_algEquiv_of_divisionFieldAlg W M 1).choose).toLinearMap = LinearMap.id := by
      apply LinearMap.ext; intro P; apply Subtype.ext
      have hres : restrictToDivisionFieldAlg W M
          (lift_algEquiv_of_divisionFieldAlg W M 1).choose = restrictToDivisionFieldAlg W M 1 := by
        rw [(lift_algEquiv_of_divisionFieldAlg W M 1).choose_spec, map_one]
      change Affine.Point.map _ P.1 = P.1
      rw [map_torsion_eq_of_restrict_eq W M hres P]
      cases P.1 with
      | zero => rfl
      | some => simp [Affine.Point.map_some]
    rw [h1, LinearMap.toMatrix_id]
  map_mul' σ_L τ_L := by
    rw [← LinearMap.toMatrix_comp b_alg b_alg b_alg]
    congr 1; apply LinearMap.ext; intro P; apply Subtype.ext
    have hres : restrictToDivisionFieldAlg W M
        (lift_algEquiv_of_divisionFieldAlg W M (σ_L * τ_L)).choose =
        restrictToDivisionFieldAlg W M
          ((lift_algEquiv_of_divisionFieldAlg W M σ_L).choose *
           (lift_algEquiv_of_divisionFieldAlg W M τ_L).choose) := by
      rw [(lift_algEquiv_of_divisionFieldAlg W M (σ_L * τ_L)).choose_spec, map_mul,
        (lift_algEquiv_of_divisionFieldAlg W M σ_L).choose_spec,
        (lift_algEquiv_of_divisionFieldAlg W M τ_L).choose_spec]
    change Affine.Point.map _ P.1 = Affine.Point.map _ (Affine.Point.map _ P.1)
    rw [map_torsion_eq_of_restrict_eq W M hres P]
    cases P.1 with
    | zero =>
      rw [show (Affine.Point.zero : (W ⁄ (AlgebraicClosure ℚ)).toAffine.Point) = 0 from rfl,
        Affine.Point.map_zero, Affine.Point.map_zero, Affine.Point.map_zero]
    | some => simp [Affine.Point.map_some, AlgEquiv.mul_apply]

private lemma divisionFieldRep_apply_eq
    {σ_L : divisionFieldAlg W M ≃ₐ[ℚ] divisionFieldAlg W M}
    {σ_alg : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ}
    (hres : restrictToDivisionFieldAlg W M σ_alg = σ_L) :
    divisionFieldRep W M b_alg σ_L =
      LinearMap.toMatrix b_alg b_alg (torsionLinearEquivOfAlgEquiv W M σ_alg).toLinearMap := by
  change LinearMap.toMatrix b_alg b_alg _ = _
  congr 1; apply LinearMap.ext; intro P; apply Subtype.ext
  have hres' : restrictToDivisionFieldAlg W M
      (lift_algEquiv_of_divisionFieldAlg W M σ_L).choose = restrictToDivisionFieldAlg W M σ_alg := by
    rw [(lift_algEquiv_of_divisionFieldAlg W M σ_L).choose_spec, hres]
  exact map_torsion_eq_of_restrict_eq W M hres' P

end Basis
end DivisionFieldRep

private lemma frobenius_charpoly_and_trace
    (E : EllipticModelℤ) (M : ℕ) [NeZero M]
    [(E.toWeierstrassCurve ℚ).IsElliptic]
    (b_alg : Module.Basis (Fin 2) (ZMod M)
      (AddSubgroup.torsionBy ((E.toWeierstrassCurve ℚ) ⁄ (AlgebraicClosure ℚ)).toAffine.Point (M : ℤ)))
    {v : HeightOneSpectrum (𝓞 ℚ)}
    (Q : HeightOneSpectrum (𝓞 (divisionFieldAlg (E.toWeierstrassCurve ℚ) M)))
    [Q.asIdeal.LiesOver v.asIdeal]
    {τ_L : divisionFieldAlg (E.toWeierstrassCurve ℚ) M ≃ₐ[ℚ]
        divisionFieldAlg (E.toWeierstrassCurve ℚ) M}
    (hτ : _root_.IsArithFrobAt (𝓞 ℚ) τ_L Q.asIdeal)
    (hgood : E.HasGoodReductionAt (Ideal.absNorm v.asIdeal))
    (hpM : ¬ Ideal.absNorm v.asIdeal ∣ M) :
    let W := E.toWeierstrassCurve ℚ
    let A := divisionFieldRep W M b_alg τ_L
    (A * A - (E.frobeniusTrace (Ideal.absNorm v.asIdeal) : ZMod M) • A +
      (Ideal.absNorm v.asIdeal : ZMod M) • (1 : Matrix (Fin 2) (Fin 2) (ZMod M)) = 0) ∧
    A.trace = (E.frobeniusTrace (Ideal.absNorm v.asIdeal) : ZMod M) := by
  intro W A
  let L := divisionFieldAlg W M
  have : FiniteDimensional ℚ L := finiteDimensional_divisionFieldAlg W M
  have : NumberField L := ⟨⟩
  have : IsGalois ℚ L := isGalois_divisionFieldAlg W M
  have hM_ne : ((M : ℕ) : AlgebraicClosure ℚ) ≠ 0 := by simp [NeZero.ne M]
  set p := Ideal.absNorm v.asIdeal
  obtain ⟨τ_alg, hτ_res⟩ := lift_algEquiv_of_divisionFieldAlg W M τ_L
  let T_alg := (torsionLinearEquivOfAlgEquiv W M τ_alg).toLinearMap
  have hA_eq_alg : A = LinearMap.toMatrix b_alg b_alg T_alg :=
    divisionFieldRep_apply_eq W M b_alg hτ_res
  have hcomm (R : (W ⁄ L).toAffine.Point) :
      Affine.Point.map L.val (Affine.Point.map τ_L.toAlgHom R) =
        Affine.Point.map τ_alg.toAlgHom (Affine.Point.map L.val R) := by
    rw [Affine.Point.map_map, Affine.Point.map_map]
    exact congrArg (fun φ : L →ₐ[ℚ] AlgebraicClosure ℚ ↦ Affine.Point.map φ R)
      (AlgHom.ext fun y ↦ congrArg (fun ρ : L ≃ₐ[ℚ] L ↦ (ρ y : AlgebraicClosure ℚ)) hτ_res.symm)
  have hT_quad : T_alg ∘ₗ T_alg - (E.frobeniusTrace p : ZMod M) • T_alg +
      (p : ZMod M) • LinearMap.id = 0 := by
    apply LinearMap.ext; intro P; apply Subtype.ext
    obtain ⟨P_L, hPL⟩ := exists_map_divisionFieldAlg_eq P.2
    have hPM_L : M • P_L = 0 := by
      apply Affine.Point.map_injective L.val
      rw [map_nsmul, hPL, map_zero, ← natCast_zsmul]
      exact P.2
    have hq_alg := congrArg (Affine.Point.map L.val)
      (charpoly_torsion_of_isArithFrobAt E v Q hτ hgood hpM P_L hPM_L)
    rw [map_sub, map_zsmul, map_nsmul, hcomm, hcomm, hPL] at hq_alg
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
      LinearMap.smul_apply, LinearMap.id_apply, LinearMap.zero_apply,
      AddSubgroup.coe_add, AddSubgroup.coe_sub, Int.cast_smul_eq_zsmul (ZMod M),
      Nat.cast_smul_eq_nsmul (ZMod M), AddSubgroup.coe_zsmul, AddSubgroup.coe_nsmul]
    change Affine.Point.map τ_alg.toAlgHom (Affine.Point.map τ_alg.toAlgHom P.1) -
        E.frobeniusTrace p • Affine.Point.map τ_alg.toAlgHom P.1 + p • P.1 = 0
    rw [hq_alg]; abel
  have hA_quad : A * A - (E.frobeniusTrace p : ZMod M) • A +
      (p : ZMod M) • (1 : Matrix (Fin 2) (Fin 2) (ZMod M)) = 0 := by
    have hm := congrArg (LinearMap.toMatrix b_alg b_alg) hT_quad
    simpa [hA_eq_alg, LinearMap.toMatrix_comp b_alg b_alg b_alg, LinearMap.toMatrix_id] using hm
  refine ⟨hA_quad, ?_⟩
  set w := TauCeti.Isogeny.weilPairing (W ⁄ (AlgebraicClosure ℚ)) M hM_ne (b_alg 0) (b_alg 1)
  set ζ_alg : AlgebraicClosure ℚ :=
    (((w.toMul : rootsOfUnity M (AlgebraicClosure ℚ)) : (AlgebraicClosure ℚ)ˣ) : AlgebraicClosure ℚ)
  have hprim : IsPrimitiveRoot ζ_alg M :=
    isPrimitiveRoot_weilPairing_basis (W ⁄ (AlgebraicClosure ℚ)) M hM_ne b_alg
  have hζ_in_L : ζ_alg ∈ Set.range (algebraMap L (AlgebraicClosure ℚ)) := by
    have : Algebra.IsAlgebraic L (AlgebraicClosure ℚ) := Algebra.IsAlgebraic.tower_top (K := ℚ) L
    refine mem_range_algebraMap_of_forall_algEquiv (K := L) (Ω := AlgebraicClosure ℚ) fun ρ ↦ ?_
    let ρ_Q : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ := ρ.restrictScalars ℚ
    have hW_map : (W ⁄ (AlgebraicClosure ℚ)).map ρ_Q.toRingHom = W ⁄ (AlgebraicClosure ℚ) := by
      ext <;> simp [WeierstrassCurve.baseChange, WeierstrassCurve.map]
    have hfix_pt (P : AddSubgroup.torsionBy (W ⁄ (AlgebraicClosure ℚ)).toAffine.Point (M : ℤ)) :
        Affine.Point.map ρ_Q.toAlgHom P.1 = P.1 := by
      obtain ⟨P_L, hPL⟩ := exists_map_divisionFieldAlg_eq P.2
      rw [← hPL, Affine.Point.map_map]
      exact congrArg (fun φ : L →ₐ[ℚ] AlgebraicClosure ℚ ↦ Affine.Point.map φ P_L)
        (AlgHom.ext fun y ↦ ρ.commutes y)
    have hT (i : Fin 2) : AddEquiv.torsionByCongr
        (AddEquiv.cast (M := fun V : WeierstrassCurve (AlgebraicClosure ℚ) ↦ V.toAffine.Point) hW_map)
        M ((W ⁄ (AlgebraicClosure ℚ)).torsionMapAlong ρ_Q.toRingHom M (b_alg i)) = b_alg i :=
      Subtype.ext <| by
        rw [AddEquiv.torsionByCongr_apply_coe, WeierstrassCurve.coe_torsionMapAlong_apply,
          cast_mapAlong_eq_map_algEquiv, hfix_pt]
    have hweil' : w = Additive.ofMul (restrictRootsOfUnity ρ_Q.toRingHom M w.toMul) := by
      have hweil := (W ⁄ (AlgebraicClosure ℚ)).weilPairing_torsionMapAlong ρ_Q.toRingHom M hM_ne
        (b_alg 0) (b_alg 1)
      have hcast := WeierstrassCurve.weilPairing_torsionByCongr_cast hW_map M hM_ne
        ((W ⁄ (AlgebraicClosure ℚ)).torsionMapAlong ρ_Q.toRingHom M (b_alg 0))
        ((W ⁄ (AlgebraicClosure ℚ)).torsionMapAlong ρ_Q.toRingHom M (b_alg 1))
      change TauCeti.Isogeny.weilPairing (W ⁄ (AlgebraicClosure ℚ)) M hM_ne (b_alg 0) (b_alg 1) = _
      conv_lhs => rw [← hT 0, ← hT 1, hcast]
      exact hweil
    simpa [ζ_alg, ρ_Q, restrictRootsOfUnity_coe_apply] using (congrArg (fun x : Additive
      (rootsOfUnity M (AlgebraicClosure ℚ)) ↦
      (((x.toMul : rootsOfUnity M (AlgebraicClosure ℚ)) : (AlgebraicClosure ℚ)ˣ) :
        AlgebraicClosure ℚ)) hweil').symm
  obtain ⟨ζ_L, hζ_L_val⟩ := hζ_in_L
  have hζ_L_pow : ζ_L ^ M = 1 := L.val.injective
    (by simpa [show (ζ_L : AlgebraicClosure ℚ) = ζ_alg from hζ_L_val] using hprim.pow_eq_one)
  have hMp : (M : 𝓞 ℚ) ∉ v.asIdeal := by
    rw [Rat.HeightOneSpectrum.natCast_mem_iff_absNorm_asIdeal_dvd]; exact hpM
  have hτ_ζL : τ_L ζ_L = ζ_L ^ p :=
    AlgHom.IsArithFrobAt.apply_eq_pow_absNorm_of_pow_eq_one hζ_L_pow v hMp Q.asIdeal hτ
  have hτ_ζalg : τ_alg ζ_alg = ζ_alg ^ p := by
    have hcomm_ζ := congrArg (fun z : L ↦ (z : AlgebraicClosure ℚ)) hτ_ζL
    have hres : (τ_L ζ_L : AlgebraicClosure ℚ) = τ_alg (ζ_L : AlgebraicClosure ℚ) :=
      (congrArg (fun ρ : L ≃ₐ[ℚ] L ↦ (ρ ζ_L : AlgebraicClosure ℚ)) hτ_res).symm
    rw [hres, show ((ζ_L ^ p : L) : AlgebraicClosure ℚ) =
      (ζ_L : AlgebraicClosure ℚ) ^ p from map_pow L.val _ _,
      show (ζ_L : AlgebraicClosure ℚ) = ζ_alg from hζ_L_val] at hcomm_ζ
    exact hcomm_ζ
  have hdet_τ : τ_alg ζ_alg = ζ_alg ^ A.det.val := by
    rw [hA_eq_alg]; exact det_torsionMatrix_of_algEquiv_weilPairing W M b_alg τ_alg
  have hp_det_zmod : (p : ZMod M) = A.det := by
    have hpow_1 : ζ_alg ^ (p + (M - A.det.val)) = 1 := by
      rw [pow_add, ← hτ_ζalg, hdet_τ, ← pow_add,
        Nat.add_sub_of_le (ZMod.val_lt A.det).le, hprim.pow_eq_one]
    obtain ⟨q, hq⟩ := (hprim.pow_eq_one_iff_dvd _).mp hpow_1
    have hdvd : (M : ℤ) ∣ ((p : ℤ) - A.det.val) :=
      ⟨(q : ℤ) - 1, by zify [(ZMod.val_lt A.det).le] at hq; linarith⟩
    have hz : (((p : ℤ) - A.det.val : ℤ) : ZMod M) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd
    push_cast at hz; rw [ZMod.natCast_zmod_val] at hz
    exact sub_eq_zero.mp hz
  have hdiff : (A.trace - (E.frobeniusTrace p : ZMod M)) • A = 0 := by
    have hsub := congrArg₂ (· - ·) hA_quad (cayley_hamilton_twoByTwo A)
    rw [sub_zero, hp_det_zmod] at hsub
    rwa [show (A * A - (E.frobeniusTrace p : ZMod M) • A + A.det • 1) -
        (A * A - A.trace • A + A.det • 1) = (A.trace - (E.frobeniusTrace p : ZMod M)) • A by
      rw [sub_smul]; abel] at hsub
  have hA_inv : A * divisionFieldRep W M b_alg τ_L⁻¹ = 1 := by
    change divisionFieldRep W M b_alg τ_L * divisionFieldRep W M b_alg τ_L⁻¹ = 1
    rw [← map_mul, mul_inv_cancel, map_one]
  have hsmul_id : (A.trace - (E.frobeniusTrace p : ZMod M)) •
      (1 : Matrix (Fin 2) (Fin 2) (ZMod M)) = 0 := by
    have := congrArg (· * divisionFieldRep W M b_alg τ_L⁻¹) hdiff
    rw [smul_mul_assoc, hA_inv, zero_mul] at this
    exact this
  have h00 := congrArg (fun X : Matrix (Fin 2) (Fin 2) (ZMod M) ↦ X 0 0) hsmul_id
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, Matrix.zero_apply] at h00
  exact sub_eq_zero.mp h00

end DivisionFieldFrobenius

/-! ## Section 2: Good Prime `q ≥ 5`, Splitting Prime `ℓ ≥ 7`, and `ℓ`-Adic Eigenvalues -/

section EigenvaluesAndLucas

private lemma exists_good_prime_and_splitting_prime
    (E : EllipticModelℤ) (a : ℤ) (ha : a ≠ 0) :
    ∃ (q ℓ : ℕ) (r : ℤ),
      q.Prime ∧ 5 ≤ q ∧ E.HasGoodReductionAt q ∧
      0 < 4 * (q : ℤ) - (E.frobeniusTrace q) ^ 2 ∧
      ℓ.Prime ∧ 7 ≤ ℓ ∧ ℓ ≠ q ∧
      ¬ ((ℓ : ℤ) ∣ a) ∧ ¬ ((ℓ : ℤ) ∣ E.discr) ∧
      ¬ ((ℓ : ℤ) ∣ 4 * (q : ℤ) - (E.frobeniusTrace q) ^ 2) ∧
      ((ℓ : ℤ) ∣ r ^ 2 - ((E.frobeniusTrace q) ^ 2 - 4 * (q : ℤ))) ∧
      ¬ ((ℓ : ℤ) ∣ r) := by
  obtain ⟨q, hq_ge, hq_prime⟩ := Nat.exists_infinite_primes (max 5 (E.discr.natAbs + 1))
  have hq5 : 5 ≤ q := (le_max_left _ _).trans hq_ge
  have hq_discr_lt : E.discr.natAbs < q := by
    have := (le_max_right 5 (E.discr.natAbs + 1)).trans hq_ge; omega
  have hq_good : E.HasGoodReductionAt q := ⟨hq_prime, fun hdvd ↦
    absurd (Nat.le_of_dvd (Int.natAbs_pos.mpr E.discr_ne_zero') (Int.natCast_dvd.mp hdvd)) (by omega)⟩
  set a_q : ℤ := E.frobeniusTrace q
  have hhasse : a_q ^ 2 ≤ 4 * (q : ℤ) := by
    have : Fact q.Prime := ⟨hq_prime⟩
    have : (E.toWeierstrassCurve (ZMod q)).IsElliptic := E.isElliptic_zmod hq_good
    have h := (E.toWeierstrassCurve (ZMod q)).frobeniusTrace_sq_le_four_mul_card
    rw [Nat.card_zmod] at h
    simpa [a_q, EllipticModelℤ.frobeniusTrace, hq_prime, hq_good] using h
  have hne_sq : a_q ^ 2 ≠ 4 * (q : ℤ) := by
    intro heq
    have hnat : a_q.natAbs ^ 2 = 4 * q := by
      simpa [Int.natAbs_pow, Int.natAbs_mul] using congrArg Int.natAbs heq
    obtain ⟨k, hk⟩ := hq_prime.dvd_of_dvd_pow (⟨4, by linarith⟩ : q ∣ a_q.natAbs ^ 2)
    have h1 : q * (q * k ^ 2) = q * 4 := by rw [hk] at hnat; linarith
    have hqk : q * k ^ 2 = 4 := Nat.eq_of_mul_eq_mul_left hq_prime.pos h1
    have hqle : q ≤ 4 := Nat.le_of_dvd (by decide) ⟨k ^ 2, hqk.symm⟩
    omega
  set D₀ : ℤ := 4 * (q : ℤ) - a_q ^ 2
  have hD₀_pos : 0 < D₀ := by omega
  let M_bound : ℕ := max 5 (max a.natAbs (max E.discr.natAbs (max q D₀.natAbs)))
  let B_big : ℕ := M_bound.factorial
  let N_aux : ℕ := D₀.natAbs * B_big ^ 2 + 1
  have hN_ne1 : N_aux ≠ 1 := by
    have hmul : 1 ≤ D₀.natAbs * B_big ^ 2 :=
      Nat.mul_pos (Int.natAbs_pos.mpr hD₀_pos.ne') (pow_pos (Nat.factorial_pos M_bound) 2)
    omega
  let ℓ : ℕ := N_aux.minFac
  have hℓ_prime : ℓ.Prime := Nat.minFac_prime hN_ne1
  have hℓ_dvd : ℓ ∣ N_aux := Nat.minFac_dvd N_aux
  have hℓ_ndvd_B : ¬ ℓ ∣ B_big := fun hℓ_B ↦ hℓ_prime.not_dvd_one
    ((Nat.dvd_add_right (dvd_mul_of_dvd_right (dvd_pow hℓ_B two_ne_zero) D₀.natAbs)).mp hℓ_dvd)
  have hM_lt_ℓ : M_bound < ℓ := by
    by_contra hle; exact hℓ_ndvd_B (Nat.dvd_factorial hℓ_prime.pos (by omega))
  have hℓ7 : 7 ≤ ℓ := by
    have hne6 : ℓ ≠ 6 := fun h6 ↦ absurd (h6 ▸ hℓ_prime) (by decide)
    omega
  have hndvd : ∀ {z : ℤ}, z ≠ 0 → z.natAbs < ℓ → ¬ ((ℓ : ℤ) ∣ z) := fun hz hlt h ↦
    absurd (Nat.le_of_dvd (Int.natAbs_pos.mpr hz) (Int.natCast_dvd.mp h)) (by omega)
  have hℓ_ndvd_a := hndvd ha (by omega)
  have hℓ_ndvd_discr := hndvd E.discr_ne_zero' (by omega)
  have hℓ_ndvd_D₀ := hndvd hD₀_pos.ne' (by omega)
  let r : ℤ := D₀ * (B_big : ℤ)
  have hr_sq : (ℓ : ℤ) ∣ r ^ 2 - (a_q ^ 2 - 4 * (q : ℤ)) := by
    have hdvd_z : (ℓ : ℤ) ∣ D₀ * (B_big : ℤ) ^ 2 + 1 := by
      simpa [N_aux, Int.natAbs_of_nonneg hD₀_pos.le] using Int.natCast_dvd_natCast.mpr hℓ_dvd
    rw [show r ^ 2 - (a_q ^ 2 - 4 * (q : ℤ)) = D₀ * (D₀ * (B_big : ℤ) ^ 2 + 1) by
      dsimp only [r, D₀]; ring]
    exact dvd_mul_of_dvd_right hdvd_z D₀
  have hℓ_ndvd_r : ¬ ((ℓ : ℤ) ∣ r) := fun h ↦ by
    rcases (Nat.prime_iff_prime_int.mp hℓ_prime).dvd_or_dvd h with hD | hB
    · exact hℓ_ndvd_D₀ hD
    · exact hℓ_ndvd_B (Int.natCast_dvd_natCast.mp hB)
  exact ⟨q, ℓ, r, hq_prime, hq5, hq_good, hD₀_pos, hℓ_prime, hℓ7, by omega,
    hℓ_ndvd_a, hℓ_ndvd_discr, hℓ_ndvd_D₀, hr_sq, hℓ_ndvd_r⟩

private lemma exists_padic_eigenvalues
    {q ℓ : ℕ} [Fact ℓ.Prime] (hℓ7 : 7 ≤ ℓ) (hq_prime : q.Prime) (hℓq : ℓ ≠ q)
    {a_q r : ℤ} (hr_sq : (ℓ : ℤ) ∣ r ^ 2 - (a_q ^ 2 - 4 * (q : ℤ)))
    (hℓ_ndvd_r : ¬ ((ℓ : ℤ) ∣ r)) :
    ∃ (δ lam₁ lam₂ : ℤ_[ℓ]),
      IsUnit δ ∧ IsUnit lam₁ ∧ IsUnit lam₂ ∧
      lam₁ + lam₂ = (a_q : ℤ_[ℓ]) ∧
      lam₁ * lam₂ = (q : ℤ_[ℓ]) ∧
      lam₁ - lam₂ = δ := by
  have hℓ2 : ℓ ≠ 2 := by omega
  let F : Polynomial ℤ_[ℓ] := Polynomial.X ^ 2 - Polynomial.C ((a_q ^ 2 - 4 * (q : ℤ) : ℤ) : ℤ_[ℓ])
  have hF_deriv : F.derivative = 2 * Polynomial.X := by
    simp [F, Polynomial.derivative_sub, Polynomial.derivative_pow, map_ofNat]
  have hnorm_eval : ‖F.aeval (r : ℤ_[ℓ])‖ < 1 := by
    rw [show F.aeval (r : ℤ_[ℓ]) = ((r ^ 2 - (a_q ^ 2 - 4 * (q : ℤ)) : ℤ) : ℤ_[ℓ]) by simp [F],
      PadicInt.norm_intCast_lt_one_iff]
    exact hr_sq
  have hnorm_deriv : ‖F.derivative.aeval (r : ℤ_[ℓ])‖ = 1 := by
    rw [hF_deriv, show (2 * Polynomial.X : Polynomial ℤ_[ℓ]).aeval (r : ℤ_[ℓ]) =
      (2 : ℤ_[ℓ]) * (r : ℤ_[ℓ]) by simp, ← PadicInt.isUnit_iff]
    exact (PadicInt.isUnit_two hℓ2).mul (PadicInt.isUnit_intCast_iff.mpr hℓ_ndvd_r)
  obtain ⟨δ, hδ_root, _, hδ_deriv, _⟩ := hensels_lemma
    (show ‖F.aeval (r : ℤ_[ℓ])‖ < ‖F.derivative.aeval (r : ℤ_[ℓ])‖ ^ 2 by
      rw [hnorm_deriv, one_pow]; exact hnorm_eval)
  have hδ_sq : δ ^ 2 = (a_q : ℤ_[ℓ]) ^ 2 - 4 * (q : ℤ_[ℓ]) :=
    sub_eq_zero.mp (by simpa [F] using hδ_root)
  have hδ_unit : IsUnit δ := by
    rw [hnorm_deriv, hF_deriv,
      show (2 * Polynomial.X : Polynomial ℤ_[ℓ]).aeval δ = (2 : ℤ_[ℓ]) * δ by simp,
      ← PadicInt.isUnit_iff] at hδ_deriv
    exact isUnit_of_mul_isUnit_right hδ_deriv
  have h2_unit : IsUnit (2 : ℤ_[ℓ]) := PadicInt.isUnit_two hℓ2
  let inv2 : ℤ_[ℓ] := ↑h2_unit.unit⁻¹
  have h2_mul : (2 : ℤ_[ℓ]) * inv2 = 1 := h2_unit.mul_val_inv
  let lam₁ : ℤ_[ℓ] := ((a_q : ℤ_[ℓ]) + δ) * inv2
  let lam₂ : ℤ_[ℓ] := ((a_q : ℤ_[ℓ]) - δ) * inv2
  have hsum : lam₁ + lam₂ = (a_q : ℤ_[ℓ]) := by
    dsimp only [lam₁, lam₂]; linear_combination (a_q : ℤ_[ℓ]) * h2_mul
  have hdiff : lam₁ - lam₂ = δ := by
    dsimp only [lam₁, lam₂]; linear_combination δ * h2_mul
  have hprod : lam₁ * lam₂ = (q : ℤ_[ℓ]) := by
    dsimp only [lam₁, lam₂]
    linear_combination (q : ℤ_[ℓ]) * (2 * inv2 + 1) * h2_mul - inv2 ^ 2 * hδ_sq
  have hq_unit : IsUnit (q : ℤ_[ℓ]) :=
    PadicInt.isUnit_natCast_of_coprime ((Nat.coprime_primes Fact.out hq_prime).mpr hℓq)
  exact ⟨δ, lam₁, lam₂, hδ_unit, isUnit_of_mul_isUnit_left (hprod.symm ▸ hq_unit),
    isUnit_of_mul_isUnit_right (hprod.symm ▸ hq_unit), hsum, hprod, hdiff⟩

private lemma norm_pow_mul_pred_sub_one_le
    {ℓ : ℕ} [hp : Fact ℓ.Prime] {x : ℤ_[ℓ]} (hx : IsUnit x) :
    ‖((x ^ (ℓ * (ℓ - 1)) : ℤ_[ℓ]) : ℚ_[ℓ]) - 1‖ ≤ (ℓ : ℝ) ^ (-2 : ℤ) := by
  have hfermat : (PadicInt.toZMod x) ^ (ℓ - 1) = 1 :=
    ZMod.pow_card_sub_one_eq_one (hx.map PadicInt.toZMod).ne_zero
  have hsub_mem : x ^ (ℓ - 1) - 1 ∈ IsLocalRing.maximalIdeal ℤ_[ℓ] := by
    have hsub_zmod : PadicInt.toZMod (x ^ (ℓ - 1) - 1) = 0 := by
      rw [map_sub, map_pow, map_one, hfermat, sub_self]
    rw [← IsLocalRing.residue_eq_zero_iff]
    apply PadicInt.residueField.injective
    simpa [PadicInt.toZMod_eq_residueField_comp_residue] using hsub_zmod
  rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at hsub_mem
  obtain ⟨y, hy⟩ := hsub_mem
  have hdvd2 : (ℓ : ℤ_[ℓ]) ^ 2 ∣ x ^ (ℓ * (ℓ - 1)) - 1 := by
    rw [mul_comm, pow_mul, show x ^ (ℓ - 1) = (ℓ : ℤ_[ℓ]) * y + 1 by linear_combination hy, add_pow]
    simp only [Finset.sum_range_succ', pow_zero, one_pow, mul_one, Nat.choose_zero_right,
      Nat.cast_one, add_sub_cancel_right]
    refine Finset.dvd_sum fun m _ ↦ ?_
    cases m with
    | zero => simp only [Nat.zero_add, pow_one, Nat.choose_one_right]; exact ⟨y, by ring⟩
    | succ k => exact ⟨(ℓ : ℤ_[ℓ]) ^ k * y ^ (k + 2) * (ℓ.choose (k + 2) : ℤ_[ℓ]), by ring⟩
  simpa [PadicInt.norm_def] using
    (PadicInt.norm_le_pow_iff_mem_span_pow (x ^ (ℓ * (ℓ - 1)) - 1) 2).mpr
      (Ideal.mem_span_singleton.mpr hdvd2)

private def lucasSeq (a_q q : ℤ) : ℕ → ℤ
  | 0 => 2
  | 1 => a_q
  | n + 2 => a_q * lucasSeq a_q q (n + 1) - q * lucasSeq a_q q n

private lemma lucasSeq_cast_commRing {R : Type*} [CommRing R] {a_q q : ℤ} {x₁ x₂ : R}
    (hsum : x₁ + x₂ = (a_q : R)) (hprod : x₁ * x₂ = (q : R)) (n : ℕ) :
    (lucasSeq a_q q n : R) = x₁ ^ n + x₂ ^ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp [lucasSeq]; norm_num
    | 1 => simpa [lucasSeq] using hsum.symm
    | m + 2 =>
      simp only [lucasSeq, Int.cast_sub, Int.cast_mul]
      rw [ih (m + 1) (by omega), ih m (by omega), ← hsum, ← hprod]
      ring

private lemma lucasSeq_abs_le {q : ℕ} {a_q : ℤ} (hD₀ : 0 < 4 * (q : ℤ) - a_q ^ 2) (n : ℕ) :
    |(lucasSeq a_q (q : ℤ) n : ℝ)| ≤ 2 * (Real.sqrt (q : ℝ)) ^ n := by
  set D₀ : ℝ := 4 * (q : ℝ) - (a_q : ℝ) ^ 2
  have hD₀_pos : 0 < D₀ := by dsimp only [D₀]; exact_mod_cast hD₀
  let z : ℂ := ⟨(a_q : ℝ) / 2, Real.sqrt D₀ / 2⟩
  have hsum : z + starRingEnd ℂ z = (a_q : ℂ) := by apply Complex.ext <;> simp [z]
  have hprod : z * starRingEnd ℂ z = ((q : ℤ) : ℂ) := by
    have hsq : Real.sqrt D₀ ^ 2 = 4 * (q : ℝ) - (a_q : ℝ) ^ 2 := Real.sq_sqrt hD₀_pos.le
    apply Complex.ext
    · simp only [z, Complex.mul_re, Complex.conj_re, Complex.conj_im, Int.cast_natCast]
      linear_combination hsq / 4
    · simp only [z, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.intCast_im]; ring
  have hnorm_z : ‖z‖ = Real.sqrt (q : ℝ) := by
    have hsq : ‖z‖ ^ 2 = (q : ℝ) := by
      rw [← Complex.normSq_eq_norm_sq]
      have hre := congrArg Complex.re hprod
      rw [Complex.mul_conj] at hre
      simpa using hre
    exact (sq_eq_sq₀ (norm_nonneg z) (Real.sqrt_nonneg _)).mp
      (hsq.trans (Real.sq_sqrt (Nat.cast_nonneg q)).symm)
  calc |(lucasSeq a_q (q : ℤ) n : ℝ)|
      = ‖(lucasSeq a_q (q : ℤ) n : ℂ)‖ := by rw [Complex.norm_intCast]
    _ = ‖z ^ n + (starRingEnd ℂ z) ^ n‖ := by rw [lucasSeq_cast_commRing hsum hprod n]
    _ ≤ ‖z ^ n‖ + ‖(starRingEnd ℂ z) ^ n‖ := norm_add_le _ _
    _ = 2 * (Real.sqrt (q : ℝ)) ^ n := by rw [norm_pow, norm_pow, Complex.norm_conj, hnorm_z]; ring

private lemma lucas_one_sub_u_pos {q L : ℕ} {a_q : ℤ} (hq5 : 5 ≤ q) (hL2 : 2 ≤ L)
    (hD₀ : 0 < 4 * (q : ℤ) - a_q ^ 2) :
    0 < 1 - lucasSeq a_q (q : ℤ) L + (q : ℤ) ^ L := by
  have hsq : (Real.sqrt (q : ℝ)) ^ 2 = (q : ℝ) := Real.sq_sqrt (Nat.cast_nonneg q)
  have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt (q : ℝ) :=
    Real.sqrt_one ▸ Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ q))
  have hpow_ge : (q : ℝ) ≤ (Real.sqrt (q : ℝ)) ^ L := by
    calc (q : ℝ) = (Real.sqrt (q : ℝ)) ^ 2 := hsq.symm
      _ ≤ (Real.sqrt (q : ℝ)) ^ L := pow_le_pow_right₀ hsqrt_ge1 hL2
  have h2_lt : 2 * (Real.sqrt (q : ℝ)) ^ L < (q : ℝ) ^ L := by
    rw [show (q : ℝ) ^ L = (Real.sqrt (q : ℝ)) ^ L * (Real.sqrt (q : ℝ)) ^ L by
      rw [← mul_pow, ← sq, hsq]]
    have hq_gt2 : (2 : ℝ) < (Real.sqrt (q : ℝ)) ^ L :=
      lt_of_lt_of_le (by exact_mod_cast (by omega : 2 < q)) hpow_ge
    nlinarith
  have hreal : (0 : ℝ) < ((1 - lucasSeq a_q (q : ℤ) L + (q : ℤ) ^ L : ℤ) : ℝ) := by
    push_cast; linarith [(le_abs_self _).trans (lucasSeq_abs_le hD₀ L)]
  exact_mod_cast hreal

end EigenvaluesAndLucas

/-! ## Section 3: `ℓ`-Adic Exponential Series, Strassmann Bound, and Uniform Compactness -/

section PadicAnalyticStrassmann
variable {ℓ : ℕ} [hp : Fact ℓ.Prime]

private lemma padic_log_pow_nat (hℓ7 : 7 ≤ ℓ)
    {u : ℚ_[ℓ]} (hu : ‖u - 1‖ ≤ (ℓ : ℝ) ^ (-2 : ℤ)) (k : ℕ) :
    ‖u ^ k - 1‖ ≤ (ℓ : ℝ) ^ (-2 : ℤ) ∧ NormedSpace.log (u ^ k) = (k : ℚ_[ℓ]) * NormedSpace.log u := by
  have hi : 1 < (ℓ - 1) * 2 := by omega
  have hℓ_gt1 : (1 : ℝ) < ℓ := by exact_mod_cast hp.out.one_lt
  have hnorm_u : ‖u‖ ≤ 1 := by
    have h1 : (ℓ : ℝ) ^ (-2 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ hℓ_gt1.le (by omega)
    calc ‖u‖ = ‖(u - 1) + 1‖ := by ring_nf
      _ ≤ max ‖u - 1‖ ‖(1 : ℚ_[ℓ])‖ := IsUltrametricDist.norm_add_le_max _ _
      _ ≤ 1 := max_le (hu.trans h1) (by simp)
  induction k with
  | zero =>
    refine ⟨by simp, ?_⟩
    have h0 : ‖NormedSpace.log (1 : ℚ_[ℓ])‖ = 0 := by
      have h1 : ‖(1 : ℚ_[ℓ]) - 1‖ ≤ (ℓ : ℝ) ^ (-2 : ℤ) := by simp
      rw [Padic.norm_log hi h1]; simp
    simp [norm_eq_zero.mp h0]
  | succ k ih =>
    have hpow_bound : ‖u ^ (k + 1) - 1‖ ≤ (ℓ : ℝ) ^ (-2 : ℤ) := by
      rw [show u ^ (k + 1) - 1 = u * (u ^ k - 1) + (u - 1) by ring]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ hu)
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hnorm_u).trans ih.1
    refine ⟨hpow_bound, ?_⟩
    rw [pow_succ, Padic.log_mul hi ih.1 hu, ih.2]; push_cast; ring

private lemma expRescale_evalAt_eq_exp (L_u t : ℚ_[ℓ]) :
    (PowerSeries.rescale L_u (PowerSeries.exp ℚ_[ℓ])).evalAt t =
      NormedSpace.exp (t * L_u) := by
  rw [PowerSeries.evalAt_def, NormedSpace.exp_eq_expSeries_sum ℚ_[ℓ],
    NormedSpace.expSeries_sum_eq_div]
  refine tsum_congr fun n ↦ ?_
  rw [PowerSeries.coeff_rescale, PowerSeries.coeff_exp, smul_eq_mul,
    show algebraMap ℚ ℚ_[ℓ] (1 / (n.factorial : ℚ)) = (n.factorial : ℚ_[ℓ])⁻¹ by simp [one_div],
    mul_pow, div_eq_mul_inv]
  ring

private lemma expRescale_evalAt_natCast_eq_pow (hℓ7 : 7 ≤ ℓ)
    {u : ℚ_[ℓ]} (hu : ‖u - 1‖ ≤ (ℓ : ℝ) ^ (-2 : ℤ)) (k : ℕ) :
    (PowerSeries.rescale (NormedSpace.log u) (PowerSeries.exp ℚ_[ℓ])).evalAt (k : ℚ_[ℓ]) =
      u ^ k := by
  have hi : 1 < (ℓ - 1) * 2 := by omega
  obtain ⟨hpow_bd, hlog_pow⟩ := padic_log_pow_nat hℓ7 hu k
  rw [expRescale_evalAt_eq_exp, ← hlog_pow, Padic.exp_log hi hpow_bd]

section ExpRescale
variable {L_u : ℚ_[ℓ]} (hL : ‖L_u‖ ≤ (ℓ : ℝ) ^ (-2 : ℤ))
include hL

private lemma expRescale_coeff_norm_le (m : ℕ) :
    ‖(PowerSeries.rescale L_u (PowerSeries.exp ℚ_[ℓ])).coeff m‖ ≤ (ℓ : ℝ) ^ (-(m : ℤ)) := by
  have hℓ_gt1 : (1 : ℝ) < ℓ := by exact_mod_cast hp.out.one_lt
  have hℓ_pos : (0 : ℝ) < ℓ := lt_trans zero_lt_one hℓ_gt1
  rw [PowerSeries.coeff_rescale, PowerSeries.coeff_exp,
    show algebraMap ℚ ℚ_[ℓ] (1 / (m.factorial : ℚ)) = (m.factorial : ℚ_[ℓ])⁻¹ by simp [one_div],
    norm_mul, norm_pow, norm_inv]
  have hfac_le : (ℓ : ℝ) ^ (-(m : ℤ)) ≤ ‖(m.factorial : ℚ_[ℓ])‖ := by
    refine le_trans ?_ (Padic.rpow_neg_div_le_norm_factorial (p := ℓ) m)
    rw [← Real.rpow_intCast]
    refine Real.rpow_le_rpow_of_exponent_le hℓ_gt1.le ?_
    simp only [Int.cast_neg, Int.cast_natCast, neg_le_neg_iff]
    exact div_le_self (Nat.cast_nonneg m)
      (by linarith [show (2 : ℝ) ≤ ℓ by exact_mod_cast hp.out.two_le])
  have hfac_pos : 0 < ‖(m.factorial : ℚ_[ℓ])‖ :=
    norm_pos_iff.mpr (Nat.cast_ne_zero.mpr m.factorial_ne_zero)
  have hinv_le : ‖(m.factorial : ℚ_[ℓ])‖⁻¹ ≤ (ℓ : ℝ) ^ (m : ℤ) := by
    rw [inv_le_comm₀ hfac_pos (zpow_pos hℓ_pos _), ← zpow_neg]; exact hfac_le
  have hpow_le : ‖L_u‖ ^ m ≤ (ℓ : ℝ) ^ (-(2 * (m : ℤ))) :=
    (pow_le_pow_left₀ (norm_nonneg _) hL m).trans_eq (by rw [← zpow_natCast, ← zpow_mul, neg_mul])
  calc ‖L_u‖ ^ m * ‖(m.factorial : ℚ_[ℓ])‖⁻¹
      ≤ (ℓ : ℝ) ^ (-(2 * (m : ℤ))) * (ℓ : ℝ) ^ (m : ℤ) :=
        mul_le_mul hpow_le hinv_le (by positivity) (zpow_nonneg hℓ_pos.le _)
    _ = (ℓ : ℝ) ^ (-(m : ℤ)) := by rw [← zpow_add₀ hℓ_pos.ne']; congr 1; ring

private lemma expRescale_isRestricted :
    (PowerSeries.rescale L_u (PowerSeries.exp ℚ_[ℓ])).IsRestricted 1 := by
  rw [PowerSeries.isRestricted_iff']
  have hℓ_gt1 : (1 : ℝ) < ℓ := by exact_mod_cast hp.out.one_lt
  have hlim : Tendsto (fun n : ℕ ↦ ((ℓ : ℝ)⁻¹) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hℓ_gt1)
  refine squeeze_zero (fun n ↦ by positivity) (fun n ↦ ?_) hlim
  rw [one_pow, mul_one, inv_pow, ← zpow_natCast, ← zpow_neg]
  exact expRescale_coeff_norm_le hL n

private lemma expRescale_continuous_on_padicInt :
    Continuous (fun t : ℤ_[ℓ] ↦
      (PowerSeries.rescale L_u (PowerSeries.exp ℚ_[ℓ])).evalAt (t : ℚ_[ℓ])) := by
  have hℓ_gt1 : (1 : ℝ) < ℓ := by exact_mod_cast hp.out.one_lt
  have hsum : Summable (fun m : ℕ ↦ ((ℓ : ℝ)⁻¹) ^ m) :=
    summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hℓ_gt1)
  have hcont : Continuous (fun t : ℤ_[ℓ] ↦
      ∑' m : ℕ, (PowerSeries.rescale L_u (PowerSeries.exp ℚ_[ℓ])).coeff m * (t : ℚ_[ℓ]) ^ m) :=
    continuous_tsum (fun m ↦ continuous_const.mul (continuous_subtype_val.pow m)) hsum fun m t ↦ by
      rw [norm_mul, norm_pow]
      have ht1 : ‖(t : ℚ_[ℓ])‖ ^ m ≤ 1 := pow_le_one₀ (norm_nonneg _) (PadicInt.norm_le_one t)
      calc ‖(PowerSeries.rescale L_u (PowerSeries.exp ℚ_[ℓ])).coeff m‖ * ‖(t : ℚ_[ℓ])‖ ^ m
          ≤ ‖(PowerSeries.rescale L_u (PowerSeries.exp ℚ_[ℓ])).coeff m‖ :=
            mul_le_of_le_one_right (norm_nonneg _) ht1
        _ ≤ (ℓ : ℝ) ^ (-(m : ℤ)) := expRescale_coeff_norm_le hL m
        _ = ((ℓ : ℝ)⁻¹) ^ m := by rw [zpow_neg, zpow_natCast, inv_pow]
  simpa only [PowerSeries.evalAt_def, smul_eq_mul] using hcont

private lemma expRescale_evalAt_norm_le_one (t : ℤ_[ℓ]) :
    ‖(PowerSeries.rescale L_u (PowerSeries.exp ℚ_[ℓ])).evalAt (t : ℚ_[ℓ])‖ ≤ 1 := by
  have hℓ_gt1 : (1 : ℝ) < ℓ := by exact_mod_cast hp.out.one_lt
  rw [PowerSeries.evalAt_def]
  refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg zero_le_one fun m ↦ ?_
  rw [smul_eq_mul, norm_mul, norm_pow]
  have ht1 : ‖(t : ℚ_[ℓ])‖ ^ m ≤ 1 := pow_le_one₀ (norm_nonneg _) (PadicInt.norm_le_one t)
  have hcm : ‖(PowerSeries.rescale L_u (PowerSeries.exp ℚ_[ℓ])).coeff m‖ ≤ 1 :=
    (expRescale_coeff_norm_le hL m).trans (zpow_le_one_of_nonpos₀ hℓ_gt1.le (by omega))
  exact (mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) m) hcm).trans ht1

end ExpRescale

private lemma uniform_compactness_fiber_bound (hℓ7 : 7 ≤ ℓ)
    {a : ℤ} {u₁ u₂ : ℤ_[ℓ]} {v₀ : ℕ}
    (hu₁ : ‖(u₁ : ℚ_[ℓ]) - 1‖ ≤ (ℓ : ℝ) ^ (-2 : ℤ))
    (hu₂ : ‖(u₂ : ℚ_[ℓ]) - 1‖ ≤ (ℓ : ℝ) ^ (-2 : ℤ))
    (hnorm_prod : ‖(a : ℚ_[ℓ]) * (1 - (u₁ : ℚ_[ℓ])) * (1 - (u₂ : ℚ_[ℓ]))‖ = (ℓ : ℝ) ^ (-(v₀ : ℤ)))
    (k : ℕ) :
    ∃ n_k : ℕ, 1 ≤ n_k ∧
      ∀ p : ℤ_[ℓ] × ℤ_[ℓ],
        ((Finset.range (ℓ ^ k)).filter (fun t : ℕ ↦
          ‖((p.1 : ℚ_[ℓ]) * (u₁ : ℚ_[ℓ]) ^ t + (p.2 : ℚ_[ℓ]) * (u₂ : ℚ_[ℓ]) ^ t - (a : ℚ_[ℓ]))‖ ≤
            (ℓ : ℝ) ^ (-(n_k : ℤ)))).card ≤ v₀ := by
  have hℓ_gt1 : (1 : ℝ) < ℓ := by exact_mod_cast hp.out.one_lt
  have hℓ_pos : (0 : ℝ) < ℓ := lt_trans zero_lt_one hℓ_gt1
  have hi : 1 < (ℓ - 1) * 2 := by omega
  let L₁ : ℚ_[ℓ] := NormedSpace.log (u₁ : ℚ_[ℓ])
  let L₂ : ℚ_[ℓ] := NormedSpace.log (u₂ : ℚ_[ℓ])
  have hL₁ : ‖L₁‖ ≤ (ℓ : ℝ) ^ (-2 : ℤ) := by rw [Padic.norm_log hi hu₁]; exact hu₁
  have hL₂ : ‖L₂‖ ≤ (ℓ : ℝ) ^ (-2 : ℤ) := by rw [Padic.norm_log hi hu₂]; exact hu₂
  let E₁ : PowerSeries ℚ_[ℓ] := PowerSeries.rescale L₁ (PowerSeries.exp ℚ_[ℓ])
  let E₂ : PowerSeries ℚ_[ℓ] := PowerSeries.rescale L₂ (PowerSeries.exp ℚ_[ℓ])
  have hE₁_rest : E₁.IsRestricted 1 := expRescale_isRestricted hL₁
  have hE₂_rest : E₂.IsRestricted 1 := expRescale_isRestricted hL₂
  let F : ℤ_[ℓ] × ℤ_[ℓ] → PowerSeries ℚ_[ℓ] := fun p ↦
    PowerSeries.C (p.1 : ℚ_[ℓ]) * E₁ + PowerSeries.C (p.2 : ℚ_[ℓ]) * E₂ - PowerSeries.C (a : ℚ_[ℓ])
  have hF_coeff_le (p : ℤ_[ℓ] × ℤ_[ℓ]) {m : ℕ} (hm : 1 ≤ m) :
      ‖(F p).coeff m‖ ≤ (ℓ : ℝ) ^ (-(m : ℤ)) := by
    have hcoeff : (F p).coeff m = (p.1 : ℚ_[ℓ]) * E₁.coeff m + (p.2 : ℚ_[ℓ]) * E₂.coeff m := by
      dsimp only [F]
      rw [map_sub, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_C]
      simp [show m ≠ 0 by omega]
    rw [hcoeff]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one _)).trans
        (expRescale_coeff_norm_le hL₁ m)
    · rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one _)).trans
        (expRescale_coeff_norm_le hL₂ m)
  have hC : ∀ c : ℚ_[ℓ], (PowerSeries.C c).IsRestricted 1 := PowerSeries.isRestricted_C 1
  have hF_rest (p : ℤ_[ℓ] × ℤ_[ℓ]) : (F p).IsRestricted 1 :=
    (((hC _).mul hE₁_rest).add ((hC _).mul hE₂_rest)).sub (hC _)
  let evalF : ℤ_[ℓ] × ℤ_[ℓ] → ℤ_[ℓ] → ℚ_[ℓ] := fun p t ↦ (F p).evalAt (t : ℚ_[ℓ])
  have hevalF_eq (p : ℤ_[ℓ] × ℤ_[ℓ]) (t : ℤ_[ℓ]) :
      evalF p t = (p.1 : ℚ_[ℓ]) * E₁.evalAt (t : ℚ_[ℓ]) +
        (p.2 : ℚ_[ℓ]) * E₂.evalAt (t : ℚ_[ℓ]) - (a : ℚ_[ℓ]) := by
    have ht1 : ‖(t : ℚ_[ℓ])‖ ≤ 1 := PadicInt.norm_le_one t
    dsimp only [evalF, F]
    rw [sub_eq_add_neg,
      PowerSeries.IsRestricted.evalAt_add (((hC _).mul hE₁_rest).add ((hC _).mul hE₂_rest))
        (hC _).neg ht1,
      PowerSeries.evalAt_neg,
      PowerSeries.IsRestricted.evalAt_add ((hC _).mul hE₁_rest) ((hC _).mul hE₂_rest) ht1,
      PowerSeries.IsRestricted.evalAt_mul (hC _) hE₁_rest ht1,
      PowerSeries.IsRestricted.evalAt_mul (hC _) hE₂_rest ht1,
      PowerSeries.evalAt_C, PowerSeries.evalAt_C, PowerSeries.evalAt_C]
    simp [sub_eq_add_neg]
  have hevalF_nat (p : ℤ_[ℓ] × ℤ_[ℓ]) (t : ℕ) :
      evalF p (t : ℤ_[ℓ]) =
        (p.1 : ℚ_[ℓ]) * (u₁ : ℚ_[ℓ]) ^ t + (p.2 : ℚ_[ℓ]) * (u₂ : ℚ_[ℓ]) ^ t - (a : ℚ_[ℓ]) := by
    rw [hevalF_eq, PadicInt.coe_natCast,
      expRescale_evalAt_natCast_eq_pow hℓ7 hu₁ t, expRescale_evalAt_natCast_eq_pow hℓ7 hu₂ t]
  have hzeros_le (p : ℤ_[ℓ] × ℤ_[ℓ]) : {t : ℤ_[ℓ] | evalF p t = 0}.encard ≤ (v₀ : ℕ∞) := by
    have hrec : evalF p 2 - ((u₁ : ℚ_[ℓ]) + (u₂ : ℚ_[ℓ])) * evalF p 1 +
        (u₁ : ℚ_[ℓ]) * (u₂ : ℚ_[ℓ]) * evalF p 0 =
        -((a : ℚ_[ℓ]) * (1 - (u₁ : ℚ_[ℓ])) * (1 - (u₂ : ℚ_[ℓ]))) := by
      have h0 := hevalF_nat p 0; have h1 := hevalF_nat p 1; have h2 := hevalF_nat p 2
      simp only [Nat.cast_zero, pow_zero, mul_one, Nat.cast_one, pow_one, Nat.cast_ofNat] at h0 h1 h2
      rw [h0, h1, h2]; ring
    have hbd_eval (n : ℕ) : ‖evalF p (n : ℤ_[ℓ])‖ ≤ (F p).gaussNorm norm 1 :=
      PowerSeries.norm_evalAt_le_gaussNorm
        (TauCeti.PowerSeries.hasGaussNorm_of_isRestricted (hF_rest p))
        (PadicInt.norm_le_one (n : ℤ_[ℓ]))
    have hgauss_ge : (ℓ : ℝ) ^ (-(v₀ : ℤ)) ≤ (F p).gaussNorm norm 1 := by
      have hu_sum : ‖(u₁ : ℚ_[ℓ]) + (u₂ : ℚ_[ℓ])‖ ≤ 1 :=
        (IsUltrametricDist.norm_add_le_max _ _).trans
          (max_le (PadicInt.norm_le_one _) (PadicInt.norm_le_one _))
      have hu_prod : ‖(u₁ : ℚ_[ℓ]) * (u₂ : ℚ_[ℓ])‖ ≤ 1 := by
        rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one _)).trans
          (PadicInt.norm_le_one _)
      rw [← hnorm_prod, ← norm_neg, ← hrec]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · rw [sub_eq_add_neg]
        refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hbd_eval 2) ?_)
        rw [norm_neg, norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) hu_sum).trans (hbd_eval 1)
      · rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) hu_prod).trans (hbd_eval 0)
    have hFp_ne : F p ≠ 0 := fun h0 ↦ by
      rw [h0, PowerSeries.gaussNorm_zero norm 1 norm_zero] at hgauss_ge
      exact absurd hgauss_ge (not_le_of_gt (zpow_pos hℓ_pos _))
    obtain ⟨s, hs⟩ := TauCeti.PowerSeries.exists_isDistinguished zero_lt_one (hF_rest p) hFp_ne
    have hs_le : s ≤ v₀ := hs.le_of_forall_lt fun m hm ↦ by
      rw [one_pow, mul_one]
      calc ‖(F p).coeff m‖ ≤ (ℓ : ℝ) ^ (-(m : ℤ)) := hF_coeff_le p (by omega)
        _ < (ℓ : ℝ) ^ (-(v₀ : ℤ)) := (zpow_lt_zpow_iff_right₀ hℓ_gt1).mpr (by omega)
        _ ≤ (F p).gaussNorm norm 1 := hgauss_ge
    calc {t : ℤ_[ℓ] | evalF p t = 0}.encard
        = (((↑) : ℤ_[ℓ] → ℚ_[ℓ]) '' {t : ℤ_[ℓ] | evalF p t = 0}).encard :=
          (Subtype.coe_injective.encard_image _).symm
      _ ≤ {x : ℚ_[ℓ] | ‖x‖ ≤ 1 ∧ (F p).evalAt x = 0}.encard :=
          Set.encard_le_encard (by rintro _ ⟨t, ht, rfl⟩; exact ⟨PadicInt.norm_le_one t, ht⟩)
      _ ≤ (s : ℕ∞) := hs.encard_setOf_evalAt_eq_zero_le (L := ℚ_[ℓ]) (hF_rest p)
      _ ≤ (v₀ : ℕ∞) := Nat.cast_le.mpr hs_le
  -- Partition `ℤ_[ℓ]` into `ℓ ^ k` pairwise disjoint compact residue balls `B r`.
  let B : Fin (ℓ ^ k) → Set ℤ_[ℓ] := fun r ↦
    {t : ℤ_[ℓ] | ‖t - (r.1 : ℤ_[ℓ])‖ ≤ (ℓ : ℝ) ^ (-(k : ℤ))}
  have hB_compact (r : Fin (ℓ ^ k)) : IsCompact (B r) :=
    (isClosed_le (continuous_norm.comp (continuous_id.sub continuous_const)) continuous_const).isCompact
  have hB_disj : Pairwise (Function.onFun Disjoint B) := fun r₁ r₂ hne ↦ by
    rw [Function.onFun, Set.disjoint_left]; intro t ht₁ ht₂
    have hdiff : ‖((r₁.1 : ℤ_[ℓ]) - (r₂.1 : ℤ_[ℓ]))‖ ≤ (ℓ : ℝ) ^ (-(k : ℤ)) := by
      rw [show (r₁.1 : ℤ_[ℓ]) - (r₂.1 : ℤ_[ℓ]) = (t - (r₂.1 : ℤ_[ℓ])) + -(t - (r₁.1 : ℤ_[ℓ])) by ring]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ht₂ (by rwa [norm_neg]))
    have : NeZero (ℓ ^ k) := ⟨pow_ne_zero k hp.out.ne_zero⟩
    have hz : ((r₁.1 : ℤ_[ℓ]) - (r₂.1 : ℤ_[ℓ])) ∈ Ideal.span {(ℓ : ℤ_[ℓ]) ^ k} :=
      (PadicInt.norm_le_pow_iff_mem_span_pow _ k).mp hdiff
    rw [← PadicInt.ker_toZModPow k, RingHom.mem_ker, map_sub, map_natCast, map_natCast,
      sub_eq_zero] at hz
    have hval := congrArg ZMod.val hz
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt r₁.2, Nat.mod_eq_of_lt r₂.2] at hval
    exact hne (Fin.ext hval)
  -- For each `p`, at most `v₀` balls contain a zero, and on the rest `‖evalF p t‖` has a positive lower bound.
  have hlocal : ∀ p : ℤ_[ℓ] × ℤ_[ℓ],
      ∃ (m : ℕ) (Bad : Finset (Fin (ℓ ^ k))),
        1 ≤ m ∧ Bad.card ≤ v₀ ∧
        ∀ q : ℤ_[ℓ] × ℤ_[ℓ],
          ‖q.1 - p.1‖ < (ℓ : ℝ) ^ (-(m : ℤ)) →
          ‖q.2 - p.2‖ < (ℓ : ℝ) ^ (-(m : ℤ)) →
          ∀ r : Fin (ℓ ^ k), r ∉ Bad → ∀ t ∈ B r, (ℓ : ℝ) ^ (-(m : ℤ)) < ‖evalF q t‖ := by
    intro p
    let Bad : Finset (Fin (ℓ ^ k)) :=
      Finset.univ.filter (fun r : Fin (ℓ ^ k) ↦ ∃ t ∈ B r, evalF p t = 0)
    have hBad_card : Bad.card ≤ v₀ := by
      have hfinZ : {t : ℤ_[ℓ] | evalF p t = 0}.Finite :=
        Set.encard_lt_top_iff.mp ((hzeros_le p).trans_lt (WithTop.coe_lt_top v₀))
      let pick : Fin (ℓ ^ k) → ℤ_[ℓ] := fun r ↦
        if h : ∃ t ∈ B r, evalF p t = 0 then h.choose else 0
      refine (Finset.card_le_card_of_injOn pick (fun r hr ↦ ?_) (fun r₁ hr₁ r₂ hr₂ heq ↦ ?_)).trans
        (Nat.cast_le.mp ((Set.Finite.encard_eq_coe_toFinset_card hfinZ).symm ▸ hzeros_le p))
      · have hex : ∃ t ∈ B r, evalF p t = 0 := (Finset.mem_filter.mp (Finset.mem_coe.mp hr)).2
        rw [Finset.mem_coe, Set.Finite.mem_toFinset]
        simpa [pick, hex] using hex.choose_spec.2
      · by_contra hne
        have hex₁ : ∃ t ∈ B r₁, evalF p t = 0 := (Finset.mem_filter.mp (Finset.mem_coe.mp hr₁)).2
        have hex₂ : ∃ t ∈ B r₂, evalF p t = 0 := (Finset.mem_filter.mp (Finset.mem_coe.mp hr₂)).2
        have h1 : pick r₁ ∈ B r₁ := by simp only [pick, hex₁, ↓reduceDIte]; exact hex₁.choose_spec.1
        have h2 : pick r₂ ∈ B r₂ := by simp only [pick, hex₂, ↓reduceDIte]; exact hex₂.choose_spec.1
        exact Set.disjoint_left.mp (hB_disj hne) h1 (heq ▸ h2)
    let G : Set ℤ_[ℓ] := ⋃ r ∈ (Finset.univ \ Bad), B r
    have hG_compact : IsCompact G :=
      (Finset.univ \ Bad).finite_toSet.isCompact_biUnion fun r _ ↦ hB_compact r
    have hcont_p : Continuous (fun t : ℤ_[ℓ] ↦ ‖evalF p t‖) := by
      simp_rw [hevalF_eq]
      exact continuous_norm.comp (((continuous_const.mul (expRescale_continuous_on_padicInt hL₁)).add
        (continuous_const.mul (expRescale_continuous_on_padicInt hL₂))).sub continuous_const)
    have hex_m : ∃ m : ℕ, 1 ≤ m ∧ ∀ t ∈ G, (ℓ : ℝ) ^ (-(m : ℤ)) < ‖evalF p t‖ := by
      by_cases hGne : G.Nonempty
      · obtain ⟨t₀, ht₀G, ht₀_min⟩ := hG_compact.exists_isMinOn hGne hcont_p.continuousOn
        rcases Set.mem_iUnion₂.mp ht₀G with ⟨r₀, hr₀, htr₀⟩
        have hpos0 : 0 < ‖evalF p t₀‖ := norm_pos_iff.mpr fun h0 ↦
          (Finset.mem_sdiff.mp hr₀).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ r₀, ⟨t₀, htr₀, h0⟩⟩)
        have hlim : Tendsto (fun m : ℕ ↦ ((ℓ : ℝ)⁻¹) ^ m) atTop (𝓝 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hℓ_gt1)
        obtain ⟨M, hM⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds hpos0))
        let m : ℕ := max 1 M
        refine ⟨m, le_max_left 1 M, fun t ht ↦ lt_of_lt_of_le ?_ (ht₀_min ht)⟩
        simpa [zpow_neg, zpow_natCast, inv_pow] using hM m (le_max_right 1 M)
      · rw [Set.not_nonempty_iff_eq_empty] at hGne
        exact ⟨1, le_rfl, fun t ht ↦ by simp [hGne] at ht⟩
    obtain ⟨m, hm1, hm_lb⟩ := hex_m
    refine ⟨m, Bad, hm1, hBad_card, fun q hq1 hq2 r hr t htr ↦ ?_⟩
    have hp_gt := hm_lb t (Set.mem_iUnion₂.mpr ⟨r, Finset.mem_sdiff.mpr ⟨Finset.mem_univ r, hr⟩, htr⟩)
    have hdiff_lt : ‖evalF q t - evalF p t‖ < (ℓ : ℝ) ^ (-(m : ℤ)) := by
      rw [show evalF q t - evalF p t = (((q.1 - p.1 : ℤ_[ℓ]) : ℚ_[ℓ]) * E₁.evalAt (t : ℚ_[ℓ])) +
          (((q.2 - p.2 : ℤ_[ℓ]) : ℚ_[ℓ]) * E₂.evalAt (t : ℚ_[ℓ])) by
        rw [hevalF_eq, hevalF_eq, PadicInt.coe_sub, PadicInt.coe_sub]; ring]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
      · rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _)
          (expRescale_evalAt_norm_le_one hL₁ t)).trans_lt (by simpa [PadicInt.norm_def] using hq1)
      · rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _)
          (expRescale_evalAt_norm_le_one hL₂ t)).trans_lt (by simpa [PadicInt.norm_def] using hq2)
    have hdiff_lt_p : ‖evalF q t - evalF p t‖ < ‖evalF p t‖ := hdiff_lt.trans hp_gt
    have hnorm_eq : ‖evalF q t‖ = ‖evalF p t‖ := by
      rw [show evalF q t = (evalF q t - evalF p t) + evalF p t by ring,
        IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hdiff_lt_p.ne, max_eq_right hdiff_lt_p.le]
    rwa [hnorm_eq]
  -- Extract a finite subcover of the compact space `ℤ_[ℓ] × ℤ_[ℓ]`.
  choose mOf BadOf hm1 hBad_le hspec using hlocal
  let U : ℤ_[ℓ] × ℤ_[ℓ] → Set (ℤ_[ℓ] × ℤ_[ℓ]) := fun p ↦
    {q | ‖q.1 - p.1‖ < (ℓ : ℝ) ^ (-(mOf p : ℤ)) ∧ ‖q.2 - p.2‖ < (ℓ : ℝ) ^ (-(mOf p : ℤ))}
  have hU_open : ∀ p, IsOpen (U p) := fun p ↦
    (isOpen_lt (continuous_norm.comp (continuous_fst.sub continuous_const)) continuous_const).inter
      (isOpen_lt (continuous_norm.comp (continuous_snd.sub continuous_const)) continuous_const)
  have hU_cover : (Set.univ : Set (ℤ_[ℓ] × ℤ_[ℓ])) ⊆ ⋃ p, U p := fun p _ ↦
    Set.mem_iUnion.mpr ⟨p, by simp only [U, Set.mem_ofPred_eq, sub_self, norm_zero]; exact ⟨zpow_pos hℓ_pos _, zpow_pos hℓ_pos _⟩⟩
  obtain ⟨S_cov, hS_cov⟩ := isCompact_univ.elim_finite_subcover U hU_open hU_cover
  let n_k : ℕ := max 1 (S_cov.sup mOf)
  refine ⟨n_k, le_max_left _ _, fun q ↦ ?_⟩
  obtain ⟨p, hpS, hqU⟩ := Set.mem_iUnion₂.mp (hS_cov (Set.mem_univ q))
  have hpow_le : (ℓ : ℝ) ^ (-(n_k : ℤ)) ≤ (ℓ : ℝ) ^ (-(mOf p : ℤ)) :=
    (zpow_le_zpow_iff_right₀ hℓ_gt1).mpr
      (by have := (Finset.le_sup hpS).trans (le_max_right 1 (S_cov.sup mOf)); omega)
  refine (Finset.card_le_card_of_injOn (fun t ↦ ⟨t % (ℓ ^ k), Nat.mod_lt t (pow_pos hp.out.pos k)⟩)
    (fun t ht ↦ ?_) (fun t₁ ht₁ t₂ ht₂ heq ↦ ?_)).trans (hBad_le p)
  · rcases Finset.mem_filter.mp (Finset.mem_coe.mp ht) with ⟨ht_r, ht_le⟩
    by_contra hr_not
    have hgt := hspec p q hqU.1 hqU.2 _ hr_not (t : ℤ_[ℓ])
      (by simp [B, Nat.mod_eq_of_lt (Finset.mem_range.mp ht_r)])
    rw [hevalF_nat] at hgt
    exact absurd (ht_le.trans hpow_le) (not_le_of_gt hgt)
  · have h1 := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_coe.mp ht₁)).1
    have h2 := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_coe.mp ht₂)).1
    simpa [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] using congrArg Fin.val heq

end PadicAnalyticStrassmann

/-! ## Section 4: Spectral Projectors and Galois Group Double-Counting Bound -/

section GaloisProportionBound

private lemma matrix_pow_eq_smul_projectors {R : Type*} [CommRing R]
    (g : Matrix (Fin 2) (Fin 2) R) {lam₁ lam₂ δ_inv : R}
    (hquad : g * g - (lam₁ + lam₂) • g + (lam₁ * lam₂) • (1 : Matrix (Fin 2) (Fin 2) R) = 0)
    (hδ : δ_inv * (lam₁ - lam₂) = 1) (m : ℕ) :
    let P₁ := δ_inv • (g - lam₂ • (1 : Matrix (Fin 2) (Fin 2) R))
    let P₂ := -(δ_inv • (g - lam₁ • (1 : Matrix (Fin 2) (Fin 2) R)))
    g ^ m = (lam₁ ^ m) • P₁ + (lam₂ ^ m) • P₂ := by
  intro P₁ P₂
  have hsum : P₁ + P₂ = 1 := by
    have h1 : P₁ + P₂ = (δ_inv * (lam₁ - lam₂)) • (1 : Matrix (Fin 2) (Fin 2) R) := by
      ext i j; simp [P₁, P₂, sub_eq_add_neg]; ring
    rw [h1, hδ, one_smul]
  have hg_sq : g * g = (lam₁ + lam₂) • g - (lam₁ * lam₂) • (1 : Matrix (Fin 2) (Fin 2) R) := by
    ext i j
    have hij := congrArg (fun X : Matrix (Fin 2) (Fin 2) R ↦ X i j) hquad
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.zero_apply] at hij ⊢
    linear_combination hij
  have hgP₁ : g * P₁ = lam₁ • P₁ := by
    dsimp only [P₁]
    rw [Matrix.mul_smul, mul_sub, Matrix.mul_smul, Matrix.mul_one, hg_sq]
    ext i j; simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]; ring
  have hgP₂ : g * P₂ = lam₂ • P₂ := by
    dsimp only [P₂]
    rw [Matrix.mul_neg, Matrix.mul_smul, mul_sub, Matrix.mul_smul, Matrix.mul_one, hg_sq]
    ext i j; simp only [Matrix.neg_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]; ring
  induction m with
  | zero => simpa using hsum.symm
  | succ m ih =>
    rw [pow_succ', ih, mul_add, Matrix.mul_smul g (lam₁ ^ m) P₁, Matrix.mul_smul g (lam₂ ^ m) P₂,
      hgP₁, hgP₂, smul_smul (lam₁ ^ m) lam₁ P₁, smul_smul (lam₂ ^ m) lam₂ P₂,
      ← pow_succ, ← pow_succ]

private lemma galois_trace_proportion_le
    {G : Type*} [Group G] [Fintype G]
    {ℓ n_k k L v₀ : ℕ} [hp : Fact ℓ.Prime]
    {a : ℤ} {lam₁ lam₂ δ : ℤ_[ℓ]} (hδ_unit : IsUnit δ) (hdiff : lam₁ - lam₂ = δ)
    (ρ : G →* Matrix (Fin 2) (Fin 2) (ZMod (ℓ ^ n_k)))
    {σ_q : G}
    (hquad : ρ σ_q * ρ σ_q - (PadicInt.toZModPow n_k (lam₁ + lam₂)) • ρ σ_q +
      (PadicInt.toZModPow n_k (lam₁ * lam₂)) • (1 : Matrix (Fin 2) (Fin 2) (ZMod (ℓ ^ n_k))) = 0)
    (hbound : ∀ p : ℤ_[ℓ] × ℤ_[ℓ],
      ((Finset.range (ℓ ^ k)).filter (fun t : ℕ ↦
        ‖((p.1 : ℚ_[ℓ]) * ((lam₁ ^ L : ℤ_[ℓ]) : ℚ_[ℓ]) ^ t +
          (p.2 : ℚ_[ℓ]) * ((lam₂ ^ L : ℤ_[ℓ]) : ℚ_[ℓ]) ^ t - (a : ℚ_[ℓ]))‖ ≤
          (ℓ : ℝ) ^ (-(n_k : ℤ)))).card ≤ v₀) :
    ((Finset.univ.filter (fun g : G ↦ (ρ g).trace = (a : ZMod (ℓ ^ n_k)))).card : ℝ) /
        (Fintype.card G : ℝ) ≤ (v₀ : ℝ) / (ℓ : ℝ) ^ k := by
  let M := ℓ ^ n_k
  have : NeZero M := ⟨pow_ne_zero n_k hp.out.ne_zero⟩
  let π : ℤ_[ℓ] →+* ZMod M := PadicInt.toZModPow (p := ℓ) n_k
  have hδ_M : IsUnit (π δ) := hδ_unit.map π
  let δ_inv : ZMod M := ↑hδ_M.unit⁻¹
  have hδ_mul : δ_inv * (π lam₁ - π lam₂) = 1 := by
    rw [← map_sub, hdiff]; exact hδ_M.val_inv_mul
  have hquad' : ρ σ_q * ρ σ_q - (π lam₁ + π lam₂) • ρ σ_q +
      (π lam₁ * π lam₂) • (1 : Matrix (Fin 2) (Fin 2) (ZMod M)) = 0 := by
    simpa only [π, map_add, map_mul] using hquad
  let P₁ : Matrix (Fin 2) (Fin 2) (ZMod M) := δ_inv • (ρ σ_q - (π lam₂) • 1)
  let P₂ : Matrix (Fin 2) (Fin 2) (ZMod M) := -(δ_inv • (ρ σ_q - (π lam₁) • 1))
  let h : G := σ_q ^ L
  have hpow_h (t : ℕ) :
      ρ (h ^ t) = (π (lam₁ ^ L) ^ t) • P₁ + (π (lam₂ ^ L) ^ t) • P₂ := by
    rw [show ρ (h ^ t) = (ρ σ_q) ^ (L * t) by dsimp only [h]; rw [← pow_mul, map_pow],
      matrix_pow_eq_smul_projectors (ρ σ_q) hquad' hδ_mul (L * t), pow_mul, pow_mul, map_pow, map_pow]
  have hfiber (x : G) :
      ((Finset.range (ℓ ^ k)).filter (fun t : ℕ ↦ (ρ (x * h ^ t)).trace = (a : ZMod M))).card ≤ v₀ := by
    let α : ZMod M := (ρ x * P₁).trace
    let β : ZMod M := (ρ x * P₂).trace
    let α_pad : ℤ_[ℓ] := (α.val : ℤ_[ℓ])
    let β_pad : ℤ_[ℓ] := (β.val : ℤ_[ℓ])
    have hα : π α_pad = α := by simp [π, α_pad]
    have hβ : π β_pad = β := by simp [π, β_pad]
    refine (Finset.card_le_card (fun t ht ↦ ?_)).trans (hbound (α_pad, β_pad))
    rcases Finset.mem_filter.mp ht with ⟨ht_range, ht_tr⟩
    refine Finset.mem_filter.mpr ⟨ht_range, ?_⟩
    have htr_eq : (ρ (x * h ^ t)).trace = α * π (lam₁ ^ L) ^ t + β * π (lam₂ ^ L) ^ t := by
      rw [map_mul, hpow_h t, mul_add, Matrix.mul_smul (ρ x) (π (lam₁ ^ L) ^ t) P₁,
        Matrix.mul_smul (ρ x) (π (lam₂ ^ L) ^ t) P₂, Matrix.trace_add,
        Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
      dsimp only [α, β]; ring
    let z : ℤ_[ℓ] := α_pad * (lam₁ ^ L) ^ t + β_pad * (lam₂ ^ L) ^ t - (a : ℤ_[ℓ])
    have hz_mem : z ∈ Ideal.span {(ℓ : ℤ_[ℓ]) ^ n_k} := by
      rw [← PadicInt.ker_toZModPow n_k, RingHom.mem_ker]
      change π z = 0
      dsimp only [z]
      rw [map_sub, map_add, map_mul, map_mul, map_pow π (lam₁ ^ L) t, map_pow π (lam₂ ^ L) t,
        map_intCast, hα, hβ, ← htr_eq, ht_tr, sub_self]
    simpa [z, PadicInt.norm_def] using (PadicInt.norm_le_pow_iff_mem_span_pow z n_k).mpr hz_mem
  let T_M : Finset G := Finset.univ.filter (fun g : G ↦ (ρ g).trace = (a : ZMod M))
  let S_pairs : Finset (G × ℕ) :=
    (Finset.univ ×ˢ Finset.range (ℓ ^ k)).filter (fun xt : G × ℕ ↦ (ρ (xt.1 * h ^ xt.2)).trace = (a : ZMod M))
  have hway1 : S_pairs.card = ℓ ^ k * T_M.card := by
    rw [Finset.card_filter, Finset.sum_product_right]
    have hterm : ∀ t ∈ Finset.range (ℓ ^ k),
        ∑ x : G, (if (ρ (x * h ^ t)).trace = (a : ZMod M) then 1 else 0) = T_M.card := fun t _ ↦ by
      rw [← Finset.card_filter]
      refine Finset.card_bij (fun x _ ↦ x * h ^ t)
        (fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩)
        (fun _ _ _ _ heq ↦ mul_right_cancel heq)
        (fun y hy ↦ ⟨y * (h ^ t)⁻¹, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simpa [mul_assoc] using (Finset.mem_filter.mp hy).2⟩, by simp [mul_assoc]⟩)
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, smul_eq_mul]
  have hway2 : S_pairs.card ≤ Fintype.card G * v₀ := by
    rw [Finset.card_filter, Finset.sum_product]
    calc ∑ x : G, ∑ t ∈ Finset.range (ℓ ^ k),
            (if (ρ (x * h ^ t)).trace = (a : ZMod M) then 1 else 0)
        = ∑ x : G, ((Finset.range (ℓ ^ k)).filter (fun t ↦ (ρ (x * h ^ t)).trace = (a : ZMod M))).card :=
          Finset.sum_congr rfl fun x _ ↦ (Finset.card_filter _ _).symm
      _ ≤ ∑ _x : G, v₀ := Finset.sum_le_sum fun x _ ↦ hfiber x
      _ = Fintype.card G * v₀ := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hG_pos : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hℓk_pos : (0 : ℝ) < (ℓ : ℝ) ^ k := pow_pos (Nat.cast_pos.mpr hp.out.pos) k
  rw [div_le_div_iff₀ hG_pos hℓk_pos]
  exact_mod_cast (show T_M.card * ℓ ^ k ≤ v₀ * Fintype.card G by nlinarith [hway1, hway2])

end GaloisProportionBound

/-! ## Section 5: Chebotarev Natural Density Squeeze and Main Theorem -/

section MainTheorem

private lemma hasPrimeNaturalDensity_of_hasNaturalDensity_rat
    {S : Set ℕ} (hS : NumberField.Set.HasNaturalDensity
      {v : HeightOneSpectrum (𝓞 ℚ) | Ideal.absNorm v.asIdeal ∈ S} 0) :
    HasPrimeNaturalDensity S 0 := by
  let _ := Classical.propDecidable
  let T : Set (HeightOneSpectrum (𝓞 ℚ)) := {v | Ideal.absNorm v.asIdeal ∈ S}
  have hlim : Tendsto (fun N : ℕ ↦
      TauCeti.primeCount ℚ T (N : ℝ) / TauCeti.primeCount ℚ Set.univ (N : ℝ)) atTop (𝓝 0) :=
    (NumberField.Set.hasNaturalDensity_def.mp hS).comp tendsto_natCast_atTop_atTop
  refine hlim.congr fun N ↦ ?_
  have hnum : TauCeti.primeCount ℚ T (N : ℝ) = ((Nat.primesLE N).filter (· ∈ S)).card := by
    rw [TauCeti.primeCount_apply,
      show (∑ v ∈ TauCeti.primesLE ℚ (N : ℝ), T.indicator (1 : HeightOneSpectrum (𝓞 ℚ) → ℝ) v) =
        TauCeti.primeSummatory ℚ (fun v ↦ S.indicator (fun _ ↦ (1 : ℝ)) (Ideal.absNorm v.asIdeal)) (N : ℝ) by
        rw [TauCeti.primeSummatory_apply]; rfl,
      TauCeti.primeSummatory_rat_eq_sum_primesLE, Nat.floor_natCast]
    simp [Set.indicator_apply, Finset.sum_boole]
  have hden : TauCeti.primeCount ℚ Set.univ (N : ℝ) = (Nat.primesLE N).card := by
    rw [TauCeti.primeCount_apply,
      show (∑ v ∈ TauCeti.primesLE ℚ (N : ℝ),
          (Set.univ : Set (HeightOneSpectrum (𝓞 ℚ))).indicator (1 : HeightOneSpectrum (𝓞 ℚ) → ℝ) v) =
        TauCeti.primeSummatory ℚ (fun v ↦ (fun _ : ℕ ↦ (1 : ℝ)) (Ideal.absNorm v.asIdeal)) (N : ℝ) by
        rw [TauCeti.primeSummatory_apply]; simp,
      TauCeti.primeSummatory_rat_eq_sum_primesLE (fun _ : ℕ ↦ (1 : ℝ)) (N : ℝ),
      Nat.floor_natCast, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hnum, hden]

/-- **Serre's Trace Density Zero Theorem for Nonzero Traces (`[22, Thm. 20]`):**
For every elliptic curve `E / ℚ` given by an integral short-Weierstrass model and every nonzero
integer `a ≠ 0`, the set of primes `p` of good reduction with `E.frobeniusTrace p = a` has
natural density `0`. -/
public theorem serre_trace_ne_zero_density_zero
    (E : EllipticModelℤ) (a : ℤ) (ha : a ≠ 0) :
    HasPrimeNaturalDensity {p : ℕ | E.HasGoodReductionAt p ∧ E.frobeniusTrace p = a} 0 := by
  obtain ⟨q, ℓ, r, hq_prime, hq5, hq_good, hD₀_pos, hℓ_prime, hℓ7, hℓq,
    hℓ_ndvd_a, hℓ_ndvd_discr, hℓ_ndvd_D₀, hr_sq, hℓ_ndvd_r⟩ :=
    exists_good_prime_and_splitting_prime E a ha
  have : Fact ℓ.Prime := ⟨hℓ_prime⟩
  set a_q : ℤ := E.frobeniusTrace q
  obtain ⟨δ, lam₁, lam₂, hδ_unit, hlam₁_unit, hlam₂_unit, hsum, hprod, hdiff⟩ :=
    exists_padic_eigenvalues hℓ7 hq_prime hℓq hr_sq hℓ_ndvd_r
  let L : ℕ := ℓ * (ℓ - 1)
  have hL2 : 2 ≤ L := by
    have : 6 ≤ ℓ - 1 := by omega
    dsimp only [L]; nlinarith
  let u₁ : ℤ_[ℓ] := lam₁ ^ L
  let u₂ : ℤ_[ℓ] := lam₂ ^ L
  have hu₁ : ‖(u₁ : ℚ_[ℓ]) - 1‖ ≤ (ℓ : ℝ) ^ (-2 : ℤ) := norm_pow_mul_pred_sub_one_le hlam₁_unit
  have hu₂ : ‖(u₂ : ℚ_[ℓ]) - 1‖ ≤ (ℓ : ℝ) ^ (-2 : ℤ) := norm_pow_mul_pred_sub_one_le hlam₂_unit
  let N_L : ℤ := 1 - lucasSeq a_q (q : ℤ) L + (q : ℤ) ^ L
  have hNL_pos : 0 < N_L := lucas_one_sub_u_pos hq5 hL2 hD₀_pos
  have hprod_NL : (1 - u₁) * (1 - u₂) = (N_L : ℤ_[ℓ]) := by
    have hsumL : (lucasSeq a_q (q : ℤ) L : ℤ_[ℓ]) = u₁ + u₂ :=
      lucasSeq_cast_commRing hsum hprod L
    have hprodL : u₁ * u₂ = (q : ℤ_[ℓ]) ^ L := by dsimp only [u₁, u₂]; rw [← mul_pow, hprod]
    dsimp only [N_L]; push_cast; rw [hsumL, ← hprodL]; ring
  let v₀ : ℕ := padicValNat ℓ (a.natAbs * N_L.natAbs)
  have hnorm_prod : ‖(a : ℚ_[ℓ]) * (1 - (u₁ : ℚ_[ℓ])) * (1 - (u₂ : ℚ_[ℓ]))‖ =
      (ℓ : ℝ) ^ (-(v₀ : ℤ)) := by
    have hcoe : (a : ℚ_[ℓ]) * (1 - (u₁ : ℚ_[ℓ])) * (1 - (u₂ : ℚ_[ℓ])) = ((a * N_L : ℤ) : ℚ_[ℓ]) := by
      have h1 := congrArg ((↑) : ℤ_[ℓ] → ℚ_[ℓ]) hprod_NL
      simp only [PadicInt.coe_mul, PadicInt.coe_sub, PadicInt.coe_one, PadicInt.coe_intCast] at h1
      rw [mul_assoc, h1, Int.cast_mul]
    have hnat_norm : ∀ z : ℤ, ‖(z : ℚ_[ℓ])‖ = ‖(z.natAbs : ℚ_[ℓ])‖ := fun z ↦ by
      rcases Int.natAbs_eq z with h | h
      · conv_lhs => rw [h]
        simp
      · conv_lhs => rw [h]
        simp
    rw [hcoe, hnat_norm (a * N_L), Int.natAbs_mul]
    exact Padic.norm_natCast_eq_zpow
      (mul_ne_zero (Int.natAbs_ne_zero.mpr ha) (Int.natAbs_ne_zero.mpr hNL_pos.ne'))
  let S : Set ℕ := {p : ℕ | E.HasGoodReductionAt p ∧ E.frobeniusTrace p = a}
  let S_ℚ : Set (HeightOneSpectrum (𝓞 ℚ)) := {v | Ideal.absNorm v.asIdeal ∈ S}
  have hstep : ∀ k : ℕ,
      ∃ (T_k : Set (HeightOneSpectrum (𝓞 ℚ))) (δ_k : ℝ),
        NumberField.Set.HasNaturalDensity T_k δ_k ∧
        δ_k ≤ (v₀ : ℝ) / (ℓ : ℝ) ^ k ∧
        (S_ℚ \ T_k).Finite := by
    intro k
    obtain ⟨n_k, hn_k, hbound⟩ := uniform_compactness_fiber_bound hℓ7 hu₁ hu₂ hnorm_prod k
    let M : ℕ := ℓ ^ n_k
    have : NeZero M := ⟨pow_ne_zero n_k hℓ_prime.ne_zero⟩
    let W := E.toWeierstrassCurve ℚ
    have : W.IsElliptic := E.isElliptic_of_charZero
    let L_M := divisionFieldAlg W M
    have : FiniteDimensional ℚ L_M := finiteDimensional_divisionFieldAlg W M
    have : NumberField L_M := ⟨⟩
    have : IsGalois ℚ L_M := isGalois_divisionFieldAlg W M
    let _ : Fintype (L_M ≃ₐ[ℚ] L_M) := Fintype.ofFinite _
    let _ : Fintype (ConjClasses (L_M ≃ₐ[ℚ] L_M)) := Fintype.ofFinite _
    have hM_alg : ((M : ℕ) : AlgebraicClosure ℚ) ≠ 0 := by simp [NeZero.ne M]
    obtain ⟨b_alg⟩ := WeierstrassCurve.nonempty_basis_torsionBy (W ⁄ (AlgebraicClosure ℚ)) M hM_alg
    let ρ : (L_M ≃ₐ[ℚ] L_M) →* Matrix (Fin 2) (Fin 2) (ZMod M) := divisionFieldRep W M b_alg
    -- Obtain an arithmetic Frobenius `σ_q ∈ Gal(L_M / ℚ)` at a prime above `q`.
    obtain ⟨v_q, hv_q⟩ := Rat.HeightOneSpectrum.exists_absNorm_eq hq_prime
    obtain ⟨⟨Q_q_ideal, hQ_q_mem⟩⟩ := v_q.asIdeal.nonempty_primesOver (S := 𝓞 L_M)
    let Q_q : HeightOneSpectrum (𝓞 L_M) :=
      ⟨Q_q_ideal, hQ_q_mem.1, Ideal.ne_bot_of_mem_primesOver v_q.ne_bot hQ_q_mem⟩
    have : Q_q.asIdeal.IsPrime := hQ_q_mem.1
    have : Q_q.asIdeal.LiesOver v_q.asIdeal := hQ_q_mem.2
    obtain ⟨σ_q, hσ_q⟩ := NumberField.exists_isArithFrobAt ℚ Q_q.asIdeal Q_q.ne_bot
    have hq_ndvd_M : ¬ Ideal.absNorm v_q.asIdeal ∣ M := fun hdvd ↦
      hℓq ((Nat.prime_dvd_prime_iff_eq hq_prime hℓ_prime).mp
        (hq_prime.dvd_of_dvd_pow (hv_q ▸ hdvd))).symm
    have hquad_q := (frobenius_charpoly_and_trace E M b_alg Q_q hσ_q (hv_q.symm ▸ hq_good) hq_ndvd_M).1
    have hquad_padic : ρ σ_q * ρ σ_q - (PadicInt.toZModPow n_k (lam₁ + lam₂)) • ρ σ_q +
        (PadicInt.toZModPow n_k (lam₁ * lam₂)) • (1 : Matrix (Fin 2) (Fin 2) (ZMod M)) = 0 := by
      rw [hsum, hprod, map_intCast, map_natCast]
      simpa [hv_q, a_q, ρ, W] using hquad_q
    have hprop := galois_trace_proportion_le hδ_unit hdiff ρ hquad_padic hbound
    -- Sum Chebotarev natural densities over conjugacy classes with trace `a (mod M)`.
    let classTrace : ConjClasses (L_M ≃ₐ[ℚ] L_M) → ZMod M :=
      Quot.lift (fun g : L_M ≃ₐ[ℚ] L_M ↦ (ρ g).trace) fun g₁ g₂ hconj ↦ by
        obtain ⟨c, hc⟩ := isConj_iff.mp hconj
        rw [hc.symm, map_mul, map_mul, Matrix.trace_mul_cycle, ← map_mul, inv_mul_cancel, map_one,
          Matrix.one_mul]
    have hclassTrace_mk (g : L_M ≃ₐ[ℚ] L_M) : classTrace (ConjClasses.mk g) = (ρ g).trace := rfl
    let goodClasses : Finset (ConjClasses (L_M ≃ₐ[ℚ] L_M)) :=
      Finset.univ.filter fun C ↦ classTrace C = (a : ZMod M)
    let T_k : Set (HeightOneSpectrum (𝓞 ℚ)) :=
      ⋃ C ∈ goodClasses, NumberField.Chebotarev.frobeniusPrimeSet ℚ L_M C
    let δ_k : ℝ := ∑ C ∈ goodClasses,
      (Nat.card C.carrier : ℝ) / Nat.card (L_M ≃ₐ[ℚ] L_M)
    have hdens_Tk : NumberField.Set.HasNaturalDensity T_k δ_k :=
      NumberField.Set.hasNaturalDensity_biUnion_finset
        (fun C _ ↦ NumberField.Chebotarev.hasNaturalDensity_frobeniusPrimeSet ℚ L_M C)
        (fun _ _ _ _ hne ↦ NumberField.Chebotarev.disjoint_frobeniusPrimeSet hne)
    have hcard_sum : ∑ C ∈ goodClasses, Nat.card C.carrier =
        (Finset.univ.filter (fun g : L_M ≃ₐ[ℚ] L_M ↦ (ρ g).trace = (a : ZMod M))).card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := ConjClasses.mk (α := L_M ≃ₐ[ℚ] L_M))
        (t := goodClasses) fun g hg ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by rw [hclassTrace_mk]; exact (Finset.mem_filter.mp hg).2⟩]
      refine Finset.sum_congr rfl fun C hC ↦ ?_
      have hC_tr : classTrace C = (a : ZMod M) := (Finset.mem_filter.mp hC).2
      have hfilt_eq : (Finset.univ.filter (fun g : L_M ≃ₐ[ℚ] L_M ↦ (ρ g).trace = (a : ZMod M))).filter
          (fun g ↦ ConjClasses.mk g = C) = Finset.univ.filter (fun g ↦ g ∈ C.carrier) := by
        ext g
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, ConjClasses.mem_carrier_iff_mk_eq]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨by rw [← hclassTrace_mk g, h, hC_tr], h⟩⟩
      rw [hfilt_eq, Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hδ_le : δ_k ≤ (v₀ : ℝ) / (ℓ : ℝ) ^ k := by
      rwa [show δ_k = ((Finset.univ.filter (fun g : L_M ≃ₐ[ℚ] L_M ↦
          (ρ g).trace = (a : ZMod M))).card : ℝ) / (Fintype.card (L_M ≃ₐ[ℚ] L_M) : ℝ) by
        dsimp only [δ_k]
        rw [← Finset.sum_div, ← Nat.cast_sum, hcard_sum, Nat.card_eq_fintype_card]]
    have hdiff_fin : (S_ℚ \ T_k).Finite := by
      let bad : Set (HeightOneSpectrum (𝓞 ℚ)) :=
        (NumberField.Chebotarev.ramifiedPrimes ℚ L_M : Set (HeightOneSpectrum (𝓞 ℚ))) ∪
        {v | Ideal.absNorm v.asIdeal = ℓ}
      have hbad_fin : bad.Finite :=
        (NumberField.Chebotarev.ramifiedPrimes ℚ L_M).finite_toSet.union
          (Set.Finite.preimage Rat.HeightOneSpectrum.absNorm_asIdeal_injective.injOn
            (Set.finite_singleton ℓ))
      refine hbad_fin.subset fun v ⟨hvS, hvT⟩ ↦ ?_
      by_contra hnot_bad
      rw [Set.mem_union, not_or] at hnot_bad
      have hv_unram : v ∉ NumberField.Chebotarev.ramifiedPrimes ℚ L_M := by simpa using hnot_bad.1
      have hv_ne_ℓ : Ideal.absNorm v.asIdeal ≠ ℓ := by simpa using hnot_bad.2
      have hv_good : E.HasGoodReductionAt (Ideal.absNorm v.asIdeal) := hvS.1
      have hv_ndvd_M : ¬ Ideal.absNorm v.asIdeal ∣ M := fun hdvd ↦
        hv_ne_ℓ ((Nat.prime_dvd_prime_iff_eq hv_good.1 hℓ_prime).mp (hv_good.1.dvd_of_dvd_pow hdvd))
      obtain ⟨C, hC_mem, _⟩ := NumberField.Chebotarev.existsUnique_mem_frobeniusPrimeSet hv_unram
      obtain ⟨τ_L, rfl⟩ := ConjClasses.mk_surjective C
      obtain ⟨Q, hQ_frob⟩ := NumberField.Chebotarev.exists_isArithFrobAt_of_mem_frobeniusPrimeSet_mk hC_mem
      let Q_spec : HeightOneSpectrum (𝓞 L_M) :=
        ⟨Q.1, Q.2.1, Ideal.ne_bot_of_mem_primesOver v.ne_bot Q.2⟩
      have : Q_spec.asIdeal.IsPrime := Q.2.1
      have : Q_spec.asIdeal.LiesOver v.asIdeal := Q.2.2
      have hC_good : ConjClasses.mk τ_L ∈ goodClasses := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [hclassTrace_mk, ← hvS.2]
        exact (frobenius_charpoly_and_trace E M b_alg Q_spec hQ_frob hv_good hv_ndvd_M).2⟩
      exact hvT (Set.mem_iUnion₂.mpr ⟨ConjClasses.mk τ_L, hC_good, hC_mem⟩)
    exact ⟨T_k, δ_k, hdens_Tk, hδ_le, hdiff_fin⟩
  -- Squeeze `NumberField.Set.HasNaturalDensity S_ℚ 0` by letting `k → ∞`.
  have hS_ℚ : NumberField.Set.HasNaturalDensity S_ℚ 0 := by
    rw [NumberField.Set.hasNaturalDensity_def, Metric.tendsto_nhds]
    intro ε hε
    have hℓ_gt1 : (1 : ℝ) < ℓ := by exact_mod_cast hℓ_prime.one_lt
    have hlim_k : Tendsto (fun k : ℕ ↦ (v₀ : ℝ) * ((ℓ : ℝ)⁻¹) ^ k) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
        (inv_lt_one_of_one_lt₀ hℓ_gt1)).const_mul (v₀ : ℝ)
    obtain ⟨k, hk⟩ := (hlim_k.eventually (gt_mem_nhds (half_pos hε))).exists
    obtain ⟨T_k, δ_k, hdens_Tk, hδ_le, hdiff_fin⟩ := hstep k
    have hδ_lt : δ_k < ε := by
      have hk' : (v₀ : ℝ) / (ℓ : ℝ) ^ k < ε / 2 := by simpa [div_eq_mul_inv, inv_pow] using hk
      linarith
    have hdens_union : NumberField.Set.HasNaturalDensity (T_k ∪ (S_ℚ \ T_k)) δ_k := by
      simpa using hdens_Tk.union (NumberField.Set.hasNaturalDensity_of_finite hdiff_fin)
        disjoint_sdiff_self_right
    have hev := (tendsto_order.mp (NumberField.Set.hasNaturalDensity_def.mp hdens_union)).2 ε hδ_lt
    filter_upwards [hev] with x hx
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (TauCeti.primeCount_nonneg _ _)
      (TauCeti.primeCount_nonneg _ _))]
    have hsub : S_ℚ ⊆ T_k ∪ (S_ℚ \ T_k) := fun v hv ↦ by by_cases h : v ∈ T_k <;> simp [h, hv]
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right (TauCeti.primeCount_mono_set hsub x)
      (TauCeti.primeCount_nonneg _ _)) hx
  exact hasPrimeNaturalDensity_of_hasNaturalDensity_rat hS_ℚ

end MainTheorem

end Kummer
