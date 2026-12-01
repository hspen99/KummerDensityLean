/-
Copyright (c) 2026 Kummer Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Kummer.Section3.Part1
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.RingTheory.Polynomial.GaussLemma
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.InfinityPlace.Basic
import TauCeti.FieldTheory.FunctionField.Place.Extension.Fibre
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Basic
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order

@[expose] public section

open Filter Function Metric Polynomial Set Topology WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical IntermediateField RatFunc

namespace Kummer

/-! ## Section 3: Compact Wrappers, Hensel Lift, Formal Log Mod `p²`, Lemma 3.3, Unramified Locus, Proposition 3.4 -/

section Lemma33AndProp34

open TauCeti

section EvalWrappers

lemma padicInt_coe_ne_zero_of_toZMod_ne_zero {p : ℕ} [Fact p.Prime] {d : ℤ_[p]}
    (hd : d.toZMod ≠ 0) : (d : ℚ_[p]) ≠ 0 := fun h0 ↦
  hd (by rw [show d = 0 from Subtype.ext (by simpa using h0), map_zero])

lemma twistCurve_isElliptic_of_padicInt {E : EllipticModelℤ} {p : ℕ} [Fact p.Prime]
    (_hgood : E.HasGoodReductionAt p) {d : ℤ_[p]} (hd : d.toZMod ≠ 0) :
    (E.twistCurve (d : ℚ_[p])).IsElliptic :=
  isElliptic_twist_of_isElliptic E (padicInt_coe_ne_zero_of_toZMod_ne_zero hd)

private lemma isElliptic_twist_map_toZMod (E : EllipticModelℤ) {p : ℕ} [Fact p.Prime]
    (hgood : E.HasGoodReductionAt p) {d : ℤ_[p]} (hd : d.toZMod ≠ 0) :
    ((E.twistCurve d).map PadicInt.toZMod).IsElliptic := by
  rw [twistCurve_map_toZMod_eq]; exact E.isElliptic_twist_zmod hgood hd

private lemma crv_deg_pos_zmod {Crv : HyperellipticCurveData} {p : ℕ}
    (hp : Crv.HasGoodReductionAt p) :
    0 < (Crv.g.map (Int.castRingHom (ZMod p))).natDegree := by
  change 0 < (Crv.polyK (ZMod p)).natDegree
  rw [hp.natDegree_polyK_zmod]; exact Crv.deg_pos

lemma twistCurvePoly_fact_irred_zmod {Crv : HyperellipticCurveData}
    {p : ℕ} [Fact p.Prime] (hp : Crv.HasGoodReductionAt p) {d₀ : ZMod p} (hd₀ : d₀ ≠ 0) :
    Fact (Irreducible (twistCurvePoly (ZMod p) (Crv.g.map (Int.castRingHom (ZMod p))) d₀)) :=
  fact_irreducible_twistCurvePoly (ZMod p) hp.2.2.2 (crv_deg_pos_zmod hp) hd₀

lemma twistCurvePoly_fact_irred_rat {Crv : HyperellipticCurveData}
    (K : Type*) [Field K] [CharZero K] {d : K} (hd : d ≠ 0) :
    Fact (Irreducible (twistCurvePoly K (Crv.g.map (Int.castRingHom K)) d)) :=
  fact_irreducible_twistCurvePoly K (curve_sqfree_of_charZero Crv K)
    (by rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective]; exact Crv.deg_pos) hd

section EvalMorphism

variable {E : EllipticModelℤ} {Crv : HyperellipticCurveData}
  (ϕ : OddMorphismData E Crv.g) {p : ℕ}

/-- Clean evaluation of `ϕ` over `ℚ` under `ϕ.HasGoodReductionAt p`. -/
noncomputable def evalPointRat (hp : ϕ.HasGoodReductionAt p)
    {D : ℚ} (hD : D ≠ 0)
    (pt : HyperellipticAffinePoint (Crv.g.map (Int.castRingHom ℚ)) D) :
    (E.twistCurve D).toAffine.Point :=
  haveI : (E.twistCurve D).IsElliptic := isElliptic_twist_of_isElliptic E hD
  have hdeg : 0 < (Crv.g.map (Int.castRingHom ℚ)).natDegree := by
    rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective]; exact Crv.deg_pos
  haveI : Fact (Irreducible (twistCurvePoly ℚ (Crv.g.map (Int.castRingHom ℚ)) D)) :=
    twistCurvePoly_fact_irred_rat ℚ hD
  have hx : ϕ.xDenK ℚ ≠ 0 := by
    rw [OddMorphismData.xDenK, Polynomial.map_ne_zero_iff Int.cast_injective]; exact ϕ.xDen_ne_zero
  have hr : ϕ.rDenK ℚ ≠ 0 := by
    rw [OddMorphismData.rDenK, Polynomial.map_ne_zero_iff Int.cast_injective]; exact ϕ.rDen_ne_zero
  evalPoint ϕ ℚ (by norm_num) (curve_sqfree_of_charZero Crv ℚ) hdeg hD hx hr
    (finrank_ratFunc_div_ne_C_of_max_pos hx hp.coprime_rat hp.max_natDegree_rat_pos) pt

variable [Fact p.Prime] (hp : ϕ.HasGoodReductionAt p)

section EvalZMod

variable {d₀ : ZMod p} (hd₀ : d₀ ≠ 0)

/-- Clean evaluation of `ϕ` over `ZMod p` under `ϕ.HasGoodReductionAt p`, synthesizing
`Fact (Irreducible (twistCurvePoly ...))` automatically via `twistCurvePoly_fact_irred_zmod`. -/
noncomputable def evalPointZMod
    (pt : HyperellipticAffinePoint (Crv.g.map (Int.castRingHom (ZMod p))) d₀) :
    (E.twistCurve d₀).toAffine.Point :=
  haveI : (E.toWeierstrassCurve (ZMod p)).IsElliptic := E.isElliptic_zmod hp.elliptic_good
  haveI : (E.twistCurve d₀).IsElliptic := isElliptic_twist_of_isElliptic E hd₀
  haveI : Fact (Irreducible (twistCurvePoly (ZMod p) (Crv.g.map (Int.castRingHom (ZMod p))) d₀)) :=
    twistCurvePoly_fact_irred_zmod hp.curve_good hd₀
  evalPoint ϕ (ZMod p) hp.curve_good.two_ne_zero hp.curve_good.2.2.2
    (by change 0 < (Crv.polyK (ZMod p)).natDegree
        rw [hp.curve_good.natDegree_polyK_zmod]; exact Crv.deg_pos) hd₀
    hp.xDenK_ne_zero_zmod hp.rDenK_ne_zero_zmod hp.xRat_ne_C_zmod pt

lemma evalPointZMod_eq_evalPoint
    [Fact (Irreducible (twistCurvePoly (ZMod p) (Crv.g.map (Int.castRingHom (ZMod p))) d₀))]
    (pt : HyperellipticAffinePoint (Crv.g.map (Int.castRingHom (ZMod p))) d₀) :
    haveI : (E.toWeierstrassCurve (ZMod p)).IsElliptic := E.isElliptic_zmod hp.elliptic_good
    haveI : (E.twistCurve d₀).IsElliptic := isElliptic_twist_of_isElliptic E hd₀
    evalPointZMod ϕ hp hd₀ pt =
      evalPoint ϕ (ZMod p) hp.curve_good.two_ne_zero hp.curve_good.2.2.2
        (by change 0 < (Crv.polyK (ZMod p)).natDegree
            rw [hp.curve_good.natDegree_polyK_zmod]; exact Crv.deg_pos)
        hd₀ hp.xDenK_ne_zero_zmod hp.rDenK_ne_zero_zmod hp.xRat_ne_C_zmod pt := by
  dsimp only [evalPointZMod]

lemma evalPointZMod_inv
    (pt : HyperellipticAffinePoint (Crv.g.map (Int.castRingHom (ZMod p))) d₀) :
    haveI : (E.toWeierstrassCurve (ZMod p)).IsElliptic := E.isElliptic_zmod hp.elliptic_good
    haveI : (E.twistCurve d₀).IsElliptic := isElliptic_twist_of_isElliptic E hd₀
    evalPointZMod ϕ hp hd₀ pt.inv = -evalPointZMod ϕ hp hd₀ pt := by
  have : (E.toWeierstrassCurve (ZMod p)).IsElliptic := E.isElliptic_zmod hp.elliptic_good
  have : (E.twistCurve d₀).IsElliptic := isElliptic_twist_of_isElliptic E hd₀
  have : Fact (Irreducible (twistCurvePoly (ZMod p) (Crv.g.map (Int.castRingHom (ZMod p))) d₀)) :=
    twistCurvePoly_fact_irred_zmod hp.curve_good hd₀
  exact evalPoint_inv ϕ (ZMod p) hp.curve_good.two_ne_zero hp.curve_good.2.2.2
    (crv_deg_pos_zmod hp.curve_good) hd₀
    hp.xDenK_ne_zero_zmod hp.rDenK_ne_zero_zmod hp.xRat_ne_C_zmod pt

lemma evalPointZMod_twistScale (lam₀ : (ZMod p)ˣ)
    (pt : HyperellipticAffinePoint (Crv.g.map (Int.castRingHom (ZMod p))) (d₀ * (lam₀ : ZMod p) ^ 2)) :
    haveI : (E.toWeierstrassCurve (ZMod p)).IsElliptic := E.isElliptic_zmod hp.elliptic_good
    haveI : (E.twistCurve d₀).IsElliptic := isElliptic_twist_of_isElliptic E hd₀
    haveI : (E.twistCurve (d₀ * (lam₀ : ZMod p) ^ 2)).IsElliptic :=
      isElliptic_twist_of_isElliptic E (mul_ne_zero hd₀ (pow_ne_zero 2 lam₀.ne_zero))
    twistScaleEllipticPoint E d₀ lam₀
        (evalPointZMod ϕ hp (mul_ne_zero hd₀ (pow_ne_zero 2 lam₀.ne_zero)) pt) =
      evalPointZMod ϕ hp hd₀
        (pt.twistScale (Crv.g.map (Int.castRingHom (ZMod p))) d₀ lam₀) := by
  have : (E.toWeierstrassCurve (ZMod p)).IsElliptic := E.isElliptic_zmod hp.elliptic_good
  have : (E.twistCurve d₀).IsElliptic := isElliptic_twist_of_isElliptic E hd₀
  have : (E.twistCurve (d₀ * (lam₀ : ZMod p) ^ 2)).IsElliptic :=
    isElliptic_twist_of_isElliptic E (mul_ne_zero hd₀ (pow_ne_zero 2 lam₀.ne_zero))
  have : Fact (Irreducible (twistCurvePoly (ZMod p) (Crv.g.map (Int.castRingHom (ZMod p))) d₀)) :=
    twistCurvePoly_fact_irred_zmod hp.curve_good hd₀
  have : Fact (Irreducible (twistCurvePoly (ZMod p)
      (Crv.g.map (Int.castRingHom (ZMod p))) (d₀ * (lam₀ : ZMod p) ^ 2))) :=
    twistCurvePoly_fact_irred_zmod hp.curve_good (mul_ne_zero hd₀ (pow_ne_zero 2 lam₀.ne_zero))
  dsimp only [evalPointZMod]
  convert evalPoint_twistScale ϕ (ZMod p) hp.curve_good.two_ne_zero hp.curve_good.2.2.2
    (crv_deg_pos_zmod hp.curve_good) hd₀ lam₀ hp.xDenK_ne_zero_zmod hp.rDenK_ne_zero_zmod
    hp.xRat_ne_C_zmod pt

lemma evalPointZMod_eq_some_of_frac
    {r₁ r₂ : Polynomial ℤ} (hfrac : r₁ * ϕ.rDen = ϕ.rNum * r₂) (hr₂ : r₂.map (Int.castRingHom (ZMod p)) ≠ 0)
    (pt : HyperellipticAffinePoint (Crv.g.map (Int.castRingHom (ZMod p))) d₀)
    (hxpt : (ϕ.xDenK (ZMod p)).eval pt.t ≠ 0)
    (hr₂pt : (r₂.map (Int.castRingHom (ZMod p))).eval pt.t ≠ 0) :
    ∃ hns : (E.twistCurve d₀).toAffine.Nonsingular
        (d₀ * ((ϕ.xNumK (ZMod p)).eval pt.t / (ϕ.xDenK (ZMod p)).eval pt.t))
        (d₀ ^ 2 * ((r₁.map (Int.castRingHom (ZMod p))).eval pt.t / (r₂.map (Int.castRingHom (ZMod p))).eval pt.t) *
          pt.w),
      evalPointZMod ϕ hp hd₀ pt = WeierstrassCurve.Affine.Point.some _ _ hns := by
  have : (E.toWeierstrassCurve (ZMod p)).IsElliptic := E.isElliptic_zmod hp.elliptic_good
  have : (E.twistCurve d₀).IsElliptic := isElliptic_twist_of_isElliptic E hd₀
  have : Fact (Irreducible (twistCurvePoly (ZMod p) (Crv.g.map (Int.castRingHom (ZMod p))) d₀)) :=
    twistCurvePoly_fact_irred_zmod hp.curve_good hd₀
  exact evalPoint_eq_some_of_frac ϕ (ZMod p) hp.curve_good.two_ne_zero hp.curve_good.2.2.2
    (crv_deg_pos_zmod hp.curve_good) hd₀ hp.xDenK_ne_zero_zmod hp.rDenK_ne_zero_zmod
    hp.xRat_ne_C_zmod hfrac hr₂ pt hxpt hr₂pt

lemma evalPointZMod_eq_zero_of_xDen_eq_zero
    (pt : HyperellipticAffinePoint (Crv.g.map (Int.castRingHom (ZMod p))) d₀)
    (hxd : (ϕ.xDenK (ZMod p)).eval pt.t = 0) :
    haveI : (E.toWeierstrassCurve (ZMod p)).IsElliptic := E.isElliptic_zmod hp.elliptic_good
    haveI : (E.twistCurve d₀).IsElliptic := isElliptic_twist_of_isElliptic E hd₀
    evalPointZMod ϕ hp hd₀ pt = 0 := by
  have : (E.toWeierstrassCurve (ZMod p)).IsElliptic := E.isElliptic_zmod hp.elliptic_good
  have : (E.twistCurve d₀).IsElliptic := isElliptic_twist_of_isElliptic E hd₀
  have : Fact (Irreducible (twistCurvePoly (ZMod p) (Crv.g.map (Int.castRingHom (ZMod p))) d₀)) :=
    twistCurvePoly_fact_irred_zmod hp.curve_good hd₀
  exact evalPoint_eq_zero_of_xDen_eq_zero ϕ (ZMod p) hp.curve_good.two_ne_zero
    hp.curve_good.2.2.2 (crv_deg_pos_zmod hp.curve_good) hd₀ hp.xDenK_ne_zero_zmod
    hp.rDenK_ne_zero_zmod hp.xRat_ne_C_zmod hp.coprime_zmod pt hxd

end EvalZMod

private lemma padic_xDenK_ne_zero : ϕ.xDenK ℚ_[p] ≠ 0 := by
  rw [OddMorphismData.xDenK, Polynomial.map_ne_zero_iff Int.cast_injective]; exact ϕ.xDen_ne_zero

private lemma padic_rDenK_ne_zero : ϕ.rDenK ℚ_[p] ≠ 0 := by
  rw [OddMorphismData.rDenK, Polynomial.map_ne_zero_iff Int.cast_injective]; exact ϕ.rDen_ne_zero

private lemma padic_xRat_ne_C (hp : ϕ.HasGoodReductionAt p) :
    ∀ c : ℚ_[p], ϕ.xRat ℚ_[p] ≠ RatFunc.C c := by
  have hcopQp : IsCoprime (ϕ.xNumK ℚ_[p]) (ϕ.xDenK ℚ_[p]) := by
    rw [← ϕ.xNumK_map (algebraMap ℚ ℚ_[p]), ← ϕ.xDenK_map (algebraMap ℚ ℚ_[p])]
    exact hp.coprime_rat.map (Polynomial.mapRingHom (algebraMap ℚ ℚ_[p]))
  have hposQp : 0 < max (ϕ.xNumK ℚ_[p]).natDegree (ϕ.xDenK ℚ_[p]).natDegree := by
    rw [← ϕ.xNumK_map (algebraMap ℚ ℚ_[p]), ← ϕ.xDenK_map (algebraMap ℚ ℚ_[p]),
      Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ ℚ_[p]).injective,
      Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ ℚ_[p]).injective]
    exact hp.max_natDegree_rat_pos
  exact finrank_ratFunc_div_ne_C_of_max_pos (padic_xDenK_ne_zero ϕ) hcopQp hposQp

private lemma crv_deg_pos_padic (Crv : HyperellipticCurveData) :
    0 < (Crv.g.map (Int.castRingHom ℚ_[p])).natDegree := by
  rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective]; exact Crv.deg_pos

/-- Clean evaluation of `ϕ` over `ℚ_[p]` under `ϕ.HasGoodReductionAt p`. -/
noncomputable def evalPointPadic {d : ℚ_[p]} (hd : d ≠ 0)
    (pt : HyperellipticAffinePoint (Crv.g.map (Int.castRingHom ℚ_[p])) d) :
    (E.twistCurve d).toAffine.Point :=
  haveI : (E.twistCurve d).IsElliptic := isElliptic_twist_of_isElliptic E hd
  have hdeg : 0 < (Crv.g.map (Int.castRingHom ℚ_[p])).natDegree := by
    rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective]; exact Crv.deg_pos
  haveI : Fact (Irreducible (twistCurvePoly ℚ_[p] (Crv.g.map (Int.castRingHom ℚ_[p])) d)) :=
    twistCurvePoly_fact_irred_rat ℚ_[p] hd
  have hx : ϕ.xDenK ℚ_[p] ≠ 0 := by
    rw [OddMorphismData.xDenK, Polynomial.map_ne_zero_iff Int.cast_injective]; exact ϕ.xDen_ne_zero
  have hr : ϕ.rDenK ℚ_[p] ≠ 0 := by
    rw [OddMorphismData.rDenK, Polynomial.map_ne_zero_iff Int.cast_injective]; exact ϕ.rDen_ne_zero
  have hcopQp : IsCoprime (ϕ.xNumK ℚ_[p]) (ϕ.xDenK ℚ_[p]) := by
    rw [← ϕ.xNumK_map (algebraMap ℚ ℚ_[p]), ← ϕ.xDenK_map (algebraMap ℚ ℚ_[p])]
    exact hp.coprime_rat.map (Polynomial.mapRingHom (algebraMap ℚ ℚ_[p]))
  have hposQp : 0 < max (ϕ.xNumK ℚ_[p]).natDegree (ϕ.xDenK ℚ_[p]).natDegree := by
    rw [← ϕ.xNumK_map (algebraMap ℚ ℚ_[p]), ← ϕ.xDenK_map (algebraMap ℚ ℚ_[p]),
      Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ ℚ_[p]).injective,
      Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ ℚ_[p]).injective]
    exact hp.max_natDegree_rat_pos
  evalPoint ϕ ℚ_[p] (by norm_num) (curve_sqfree_of_charZero Crv ℚ_[p])
    hdeg hd hx hr (finrank_ratFunc_div_ne_C_of_max_pos hx hcopQp hposQp) pt

lemma evalPointRat_baseChange {D : ℚ} (hD : D ≠ 0)
    (pt : HyperellipticAffinePoint (Crv.g.map (Int.castRingHom ℚ)) D) :
    AddEquiv.cast (M := fun V : WeierstrassCurve.Affine ℚ_[p] ↦ V.Point)
        (by ext <;> simp [EllipticModelℤ.twistCurve])
        (WeierstrassCurve.Affine.Point.mapAlong (algebraMap ℚ ℚ_[p])
          (algebraMap ℚ ℚ_[p]).injective (evalPointRat ϕ hp hD pt)) =
      evalPointPadic ϕ hp (Rat.cast_ne_zero.mpr hD)
        ⟨(pt.t : ℚ_[p]), (pt.w : ℚ_[p]), by
          have hpt := congrArg (algebraMap ℚ ℚ_[p]) pt.eq
          rw [map_mul, map_pow] at hpt
          have hmp : (Crv.g.map (Int.castRingHom ℚ_[p])).eval (pt.t : ℚ_[p]) =
              algebraMap ℚ ℚ_[p] ((Crv.g.map (Int.castRingHom ℚ)).eval pt.t) := by
            rw [Polynomial.eval_map, Polynomial.eval_map, Polynomial.hom_eval₂]; congr 1
          change (algebraMap ℚ ℚ_[p]) D * (algebraMap ℚ ℚ_[p]) pt.w ^ 2 = _
          rw [hmp, hpt]⟩ := by
  have : (E.twistCurve D).IsElliptic := isElliptic_twist_of_isElliptic E hD
  have : (E.twistCurve (D : ℚ_[p])).IsElliptic :=
    isElliptic_twist_of_isElliptic E (Rat.cast_ne_zero.mpr hD)
  have : Fact (Irreducible (twistCurvePoly ℚ (Crv.g.map (Int.castRingHom ℚ)) D)) :=
    twistCurvePoly_fact_irred_rat ℚ hD
  have : Fact (Irreducible (twistCurvePoly ℚ_[p] (Crv.g.map (Int.castRingHom ℚ_[p]))
      (algebraMap ℚ ℚ_[p] D))) :=
    twistCurvePoly_fact_irred_rat ℚ_[p] ((map_ne_zero (algebraMap ℚ ℚ_[p])).mpr hD)
  exact evalPoint_mapAlong ϕ (algebraMap ℚ ℚ_[p]) hp.coprime_rat hp.coprime_rat hD pt

lemma evalPointPadic_twistScale {d₀ : ℚ_[p]} (hd₀ : d₀ ≠ 0) (lam : ℚ_[p]ˣ)
    (pt : HyperellipticAffinePoint (Crv.g.map (Int.castRingHom ℚ_[p])) (d₀ * (lam : ℚ_[p]) ^ 2)) :
    haveI : (E.twistCurve d₀).IsElliptic := isElliptic_twist_of_isElliptic E hd₀
    haveI : (E.twistCurve (d₀ * (lam : ℚ_[p]) ^ 2)).IsElliptic :=
      isElliptic_twist_of_isElliptic E (mul_ne_zero hd₀ (pow_ne_zero 2 lam.ne_zero))
    twistScaleEllipticPoint E d₀ lam
        (evalPointPadic ϕ hp (mul_ne_zero hd₀ (pow_ne_zero 2 lam.ne_zero)) pt) =
      evalPointPadic ϕ hp hd₀
        (pt.twistScale (Crv.g.map (Int.castRingHom ℚ_[p])) d₀ lam) := by
  have : (E.twistCurve d₀).IsElliptic := isElliptic_twist_of_isElliptic E hd₀
  have : (E.twistCurve (d₀ * (lam : ℚ_[p]) ^ 2)).IsElliptic :=
    isElliptic_twist_of_isElliptic E (mul_ne_zero hd₀ (pow_ne_zero 2 lam.ne_zero))
  have : Fact (Irreducible (twistCurvePoly ℚ_[p] (Crv.g.map (Int.castRingHom ℚ_[p])) d₀)) :=
    twistCurvePoly_fact_irred_rat ℚ_[p] hd₀
  have : Fact (Irreducible (twistCurvePoly ℚ_[p]
      (Crv.g.map (Int.castRingHom ℚ_[p])) (d₀ * (lam : ℚ_[p]) ^ 2))) :=
    twistCurvePoly_fact_irred_rat ℚ_[p] (mul_ne_zero hd₀ (pow_ne_zero 2 lam.ne_zero))
  exact evalPoint_twistScale ϕ ℚ_[p] (by norm_num) (curve_sqfree_of_charZero Crv ℚ_[p])
    (crv_deg_pos_padic Crv) hd₀ lam (padic_xDenK_ne_zero ϕ) (padic_rDenK_ne_zero ϕ)
    (padic_xRat_ne_C ϕ hp) pt

lemma padicReductionHom_evalPointPadic {d : ℤ_[p]} (hd₀ : d.toZMod ≠ 0)
    (ptℤ : HyperellipticAffinePoint (Crv.g.map (Int.castRingHom ℤ_[p])) d) :
    haveI : (E.toWeierstrassCurve ℚ_[p]).IsElliptic := E.isElliptic_of_charZero
    haveI : (E.toWeierstrassCurve (ZMod p)).IsElliptic := E.isElliptic_zmod hp.elliptic_good
    haveI : (E.twistCurve (d : ℚ_[p])).IsElliptic :=
      isElliptic_twist_of_isElliptic E (padicInt_coe_ne_zero_of_toZMod_ne_zero hd₀)
    haveI : (E.twistCurve d.toZMod).IsElliptic := isElliptic_twist_of_isElliptic E hd₀
    haveI : ((E.twistCurve d).map PadicInt.toZMod).IsElliptic :=
      (twistCurve_map_toZMod_eq E d).symm ▸ ‹(E.twistCurve d.toZMod).IsElliptic›
    let ptQ : HyperellipticAffinePoint (Crv.g.map (Int.castRingHom ℚ_[p])) (d : ℚ_[p]) :=
      ⟨(ptℤ.t : ℚ_[p]), (ptℤ.w : ℚ_[p]), by
        simpa [padicInt_eval_coe] using congrArg (fun a : ℤ_[p] ↦ (a : ℚ_[p])) ptℤ.eq⟩
    let ptZ : HyperellipticAffinePoint (Crv.g.map (Int.castRingHom (ZMod p))) d.toZMod :=
      ⟨ptℤ.t.toZMod, ptℤ.w.toZMod, by
        simpa [padicInt_eval_toZMod] using congrArg PadicInt.toZMod ptℤ.eq⟩
    AddEquiv.cast (M := fun V : WeierstrassCurve (ZMod p) ↦ V.toAffine.Point)
        (twistCurve_map_toZMod_eq E d)
        (padicReductionHom (E.twistCurve d)
          (AddEquiv.cast (M := fun V : WeierstrassCurve ℚ_[p] ↦ V.toAffine.Point)
            (twistCurve_baseChange_padicInt_eq E d).symm
            (evalPointPadic ϕ hp (padicInt_coe_ne_zero_of_toZMod_ne_zero hd₀) ptQ))) =
      evalPointZMod ϕ hp hd₀ ptZ := by
  have : (E.toWeierstrassCurve (ZMod p)).IsElliptic := E.isElliptic_zmod hp.elliptic_good
  have : (E.twistCurve (d : ℚ_[p])).IsElliptic :=
    isElliptic_twist_of_isElliptic E (padicInt_coe_ne_zero_of_toZMod_ne_zero hd₀)
  have : (E.twistCurve d.toZMod).IsElliptic := isElliptic_twist_of_isElliptic E hd₀
  have : ((E.twistCurve d).map PadicInt.toZMod).IsElliptic :=
    (twistCurve_map_toZMod_eq E d).symm ▸ ‹(E.twistCurve d.toZMod).IsElliptic›
  have : Fact (Irreducible (twistCurvePoly ℚ_[p] (Crv.g.map (Int.castRingHom ℚ_[p]))
      (padicInt_coe_ne_zero_of_toZMod_ne_zero hd₀ |> fun _ ↦ (d : ℚ_[p])))) :=
    twistCurvePoly_fact_irred_rat ℚ_[p] (padicInt_coe_ne_zero_of_toZMod_ne_zero hd₀)
  have : Fact (Irreducible (twistCurvePoly (ZMod p) (Crv.g.map (Int.castRingHom (ZMod p))) d.toZMod)) :=
    twistCurvePoly_fact_irred_zmod hp.curve_good hd₀
  simpa only [evalPointPadic, evalPointZMod] using padicReductionHom_evalPoint ϕ hp d hd₀ ptℤ

lemma evalPointPadic_eq_some_of_frac {d : ℚ_[p]} (hd : d ≠ 0)
    {r₁ r₂ : Polynomial ℤ} (hfrac : r₁ * ϕ.rDen = ϕ.rNum * r₂) (hr₂ : r₂.map (Int.castRingHom ℚ_[p]) ≠ 0)
    (pt : HyperellipticAffinePoint (Crv.g.map (Int.castRingHom ℚ_[p])) d)
    (hxpt : (ϕ.xDenK ℚ_[p]).eval pt.t ≠ 0)
    (hr₂pt : (r₂.map (Int.castRingHom ℚ_[p])).eval pt.t ≠ 0) :
    ∃ hns : (E.twistCurve d).toAffine.Nonsingular
        (d * ((ϕ.xNumK ℚ_[p]).eval pt.t / (ϕ.xDenK ℚ_[p]).eval pt.t))
        (d ^ 2 * ((r₁.map (Int.castRingHom ℚ_[p])).eval pt.t / (r₂.map (Int.castRingHom ℚ_[p])).eval pt.t) *
          pt.w),
      evalPointPadic ϕ hp hd pt = WeierstrassCurve.Affine.Point.some _ _ hns := by
  have : (E.twistCurve d).IsElliptic := isElliptic_twist_of_isElliptic E hd
  have : Fact (Irreducible (twistCurvePoly ℚ_[p] (Crv.g.map (Int.castRingHom ℚ_[p])) d)) :=
    twistCurvePoly_fact_irred_rat ℚ_[p] hd
  exact evalPoint_eq_some_of_frac ϕ ℚ_[p] (by norm_num) (curve_sqfree_of_charZero Crv ℚ_[p])
    (crv_deg_pos_padic Crv) hd (padic_xDenK_ne_zero ϕ) (padic_rDenK_ne_zero ϕ)
    (padic_xRat_ne_C ϕ hp) hfrac hr₂ pt hxpt hr₂pt

end EvalMorphism

end EvalWrappers

section PadicTaylorAndHensel

private lemma padicInt_norm_le_inv_iff_toZMod_eq_zero {p : ℕ} [Fact p.Prime] (z : ℤ_[p]) :
    ‖(z : ℚ_[p])‖ ≤ (p : ℝ)⁻¹ ↔ z.toZMod = 0 := by
  have hpow := mem_maximalIdeal_pow_iff_norm_coe_le p 1 z
  rw [pow_one, Nat.cast_one, zpow_neg_one] at hpow
  rw [← hpow, ← PadicInt.ker_toZMod, RingHom.mem_ker]

private lemma padicInt_isUnit_iff_toZMod_ne_zero {p : ℕ} [Fact p.Prime] {z : ℤ_[p]} :
    IsUnit z ↔ z.toZMod ≠ 0 := by
  rw [ne_eq, padicInt_toZMod_eq_zero_iff, not_not]

private lemma padicInt_unit_mul_inv {p : ℕ} [Fact p.Prime] {a : ℤ_[p]} (ha : IsUnit a) :
    a * ((ha.unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) = 1 := by
  simp

private lemma padicInt_unit_inv_coe {p : ℕ} [Fact p.Prime] {a : ℤ_[p]} (ha : IsUnit a) :
    (((ha.unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) = (a : ℚ_[p])⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  have h1 : (((ha.unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) * (a : ℚ_[p]) = 1 := by
    rw [← PadicInt.coe_mul]
    exact congrArg (fun x : ℤ_[p] ↦ (x : ℚ_[p])) (by simp : ((ha.unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * a = 1)
  exact h1

private lemma pow_add_sub_taylor {R : Type*} [CommRing R] (t h : R) (n : ℕ) :
    h ^ 2 ∣ (t + h) ^ n - (t ^ n + (n : R) * t ^ (n - 1) * h) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rcases n with _ | n
    · simp
    · rcases ih with ⟨q, hq⟩
      refine ⟨((n + 1 : ℕ) : R) * t ^ n + (t + h) * q, ?_⟩
      rw [Nat.add_sub_cancel] at hq
      rw [pow_succ', show (t + h) ^ (n + 1) =
        t ^ (n + 1) + ((n + 1 : ℕ) : R) * t ^ n * h + h ^ 2 * q by linear_combination hq]
      push_cast; ring

private lemma poly_eval_add_sub_taylor {R : Type*} [CommRing R] (f : Polynomial R) (t h : R) :
    h ^ 2 ∣ f.eval (t + h) - (f.eval t + h * f.derivative.eval t) := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add, Polynomial.derivative_add]
    convert dvd_add hp hq using 1; ring
  | monomial n a =>
    simp only [Polynomial.eval_monomial, Polynomial.derivative_monomial]
    rcases n with _ | n
    · simp
    · simp only [Nat.add_sub_cancel]
      convert dvd_mul_of_dvd_right (by simpa [Nat.add_sub_cancel] using pow_add_sub_taylor t h (n + 1)) a
        using 1
      push_cast; ring

private lemma multiplicity_X_sub_C_eq_one_iff {k : Type*} [Field k] (t₀ : k)
    {f : k[X]} (hf : f ≠ 0) (hr : f.eval t₀ = 0) :
    multiplicity (X - C t₀) f = 1 ↔ f.derivative.eval t₀ ≠ 0 := by
  obtain ⟨q, rfl⟩ := Polynomial.dvd_iff_isRoot.mpr hr
  have hq0 : q ≠ 0 := right_ne_zero_of_mul hf
  have hirr : Irreducible (X - C t₀) := Polynomial.irreducible_X_sub_C t₀
  have hfm : FiniteMultiplicity (X - C t₀) ((X - C t₀) * q) :=
    FiniteMultiplicity.of_not_isUnit hirr.not_isUnit hf
  have hfm_q : FiniteMultiplicity (X - C t₀) q :=
    FiniteMultiplicity.of_not_isUnit hirr.not_isUnit hq0
  rw [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
    Polynomial.derivative_C, sub_zero, one_mul]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C, sub_self, zero_mul, add_zero]
  rw [multiplicity_mul hirr.prime hfm, multiplicity_self (FiniteMultiplicity.of_not_isUnit
    hirr.not_isUnit (Polynomial.X_sub_C_ne_zero t₀)), add_comm]
  constructor
  · intro h hq_ev
    have hge1 := hfm_q.pow_dvd_iff_le_multiplicity.mp
      (by simpa [pow_one] using Polynomial.dvd_iff_isRoot.mpr hq_ev : (X - C t₀) ^ 1 ∣ q)
    omega
  · intro hne
    have h0 : multiplicity (X - C t₀) q = 0 :=
      multiplicity_eq_zero_of_not_dvd fun hd ↦ hne (Polynomial.dvd_iff_isRoot.mp hd)
    omega

lemma padicInt_hensel_sq_mul_unique {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    (d₁ : ℤ_[p]) (hd₁ : d₁.toZMod ≠ 0) (w₀ : ZMod p) (hw₀ : w₀ ≠ 0)
    (g_val : ℤ_[p]) (hg : g_val.toZMod = d₁.toZMod * w₀ ^ 2) :
    ∃! w : ℤ_[p], w.toZMod = w₀ ∧ d₁ * w ^ 2 = g_val := by
  let a : ℤ_[p] := (w₀.val : ℤ_[p])
  have ha_zmod : a.toZMod = w₀ := by simp [a]
  let F : Polynomial ℤ_[p] := Polynomial.C d₁ * Polynomial.X ^ 2 - Polynomial.C g_val
  have hderiv : F.derivative = Polynomial.C (2 * d₁) * Polynomial.X := by
    simp only [F, Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_C,
      Polynomial.derivative_X_pow, zero_mul, zero_add, sub_zero, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    rw [← mul_assoc, ← Polynomial.C_mul, mul_comm d₁ 2]
  have hd_unit : IsUnit (F.derivative.eval a) := by
    rw [padicInt_isUnit_iff_toZMod_ne_zero, hderiv]
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, map_mul, map_mul, ha_zmod, map_ofNat]
    exact mul_ne_zero (mul_ne_zero (two_ne_zero_zmod hp2) hd₁) hw₀
  have hderiv_norm : ‖F.derivative.aeval a‖ = 1 := by
    change ‖F.derivative.eval a‖ = 1
    rw [PadicInt.norm_def]; exact (padicInt_isUnit_iff_norm_eq_one _).mp hd_unit
  have hpinv : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)
  have hnorm : ‖F.aeval a‖ < ‖F.derivative.aeval a‖ ^ 2 := by
    rw [hderiv_norm, one_pow]
    change ‖F.eval a‖ < 1
    rw [PadicInt.norm_def]
    exact ((padicInt_norm_le_inv_iff_toZMod_eq_zero _).mpr (by simp [F, ha_zmod, hg])).trans_lt hpinv
  obtain ⟨w, hFw, hw_lt, _, hw_uniq⟩ := hensels_lemma (F := F) (a := a) hnorm
  have hFw' : d₁ * w ^ 2 = g_val := by
    change F.eval w = 0 at hFw; simp [F, sub_eq_zero] at hFw; exact hFw
  have hw_zmod : w.toZMod = w₀ := by
    rw [hderiv_norm] at hw_lt
    have hnu : ¬ IsUnit (w - a) := by
      rw [padicInt_isUnit_iff_norm_eq_one, ← PadicInt.norm_def]; exact hw_lt.ne
    have hsub0 := (padicInt_toZMod_eq_zero_iff _).mpr hnu
    rwa [map_sub, sub_eq_zero, ha_zmod] at hsub0
  refine ⟨w, ⟨hw_zmod, hFw'⟩, fun w' ⟨hw'_zmod, hFw'_eq⟩ ↦ hw_uniq w' (by simp [F, hFw'_eq]) ?_⟩
  rw [hderiv_norm, PadicInt.norm_def]
  exact ((padicInt_norm_le_inv_iff_toZMod_eq_zero _).mpr
    (by rw [map_sub, hw'_zmod, ha_zmod, sub_self])).trans_lt hpinv

end PadicTaylorAndHensel

section FormalLogModSq

private lemma three_pow_ge_two_mul_add : ∀ v : ℕ, 1 ≤ v → 2 * v + 1 ≤ 3 ^ v
  | 0, hv => by omega
  | 1, _ => by norm_num
  | v + 2, _ => by have := three_pow_ge_two_mul_add (v + 1) (by omega); rw [pow_succ']; omega

private lemma summable_geom_half_div {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable fun n : ℕ ↦ r ^ (n / 2) := by
  have hsum_r := summable_geometric_of_lt_one hr0 hr1
  have hpair : ∀ N : ℕ, ∑ i ∈ Finset.range (2 * N), r ^ (i / 2) =
      2 * ∑ k ∈ Finset.range N, r ^ k := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
      rw [show (2 * N + 1) / 2 = N by omega, show (2 * N) / 2 = N by omega]; ring
  refine summable_of_sum_range_le (fun _ ↦ pow_nonneg hr0 _) (c := 2 * ∑' k : ℕ, r ^ k) fun N ↦ ?_
  refine (Finset.sum_le_sum_of_subset_of_nonneg (s := Finset.range N) (t := Finset.range (2 * N))
    (Finset.range_mono (by omega)) (fun _ _ _ ↦ pow_nonneg hr0 _)).trans ?_
  rw [hpair N]
  exact mul_le_mul_of_nonneg_left
    (hsum_r.sum_le_tsum (Finset.range N) (fun _ _ ↦ pow_nonneg hr0 _)) (by positivity)

lemma norm_evalLogSeries_sub_le_sq {p : ℕ} [hp : Fact p.Prime] (hp3 : 3 ≤ p)
    (W : WeierstrassCurve ℤ_[p]) {x : ℚ_[p]} (hx : ‖x‖ ≤ (p : ℝ)⁻¹) :
    ‖evalSeries (evalLogSeries W) x - x‖ ≤ (p : ℝ) ^ (-2 : ℤ) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hp_pos : (0 : ℝ) < p := by positivity
  have hterm_bd : ∀ m : ℕ, 2 ≤ m →
      ‖PowerSeries.coeff m (evalLogSeries W) * x ^ m‖ ≤ (p : ℝ) ^ (-2 : ℤ) ∧
      ‖PowerSeries.coeff m (evalLogSeries W) * x ^ m‖ ≤ ((p : ℝ)⁻¹) ^ (m / 2) := by
    intro m hm2
    have hm0 : m ≠ 0 := by omega
    have hcoeff_eq : PowerSeries.coeff m (evalLogSeries W) =
        ((PowerSeries.coeff (m - 1) (ωZ W) : ℤ_[p]) : ℚ_[p]) / (m : ℚ_[p]) := by
      simp only [evalLogSeries, PowerSeries.coeff_mk, hm0, ↓reduceIte, ωQ, PowerSeries.coeff_map]; rfl
    let v := padicValNat p m
    have hcoeff_le : ‖PowerSeries.coeff m (evalLogSeries W)‖ ≤ (p : ℝ) ^ (v : ℤ) := by
      rw [hcoeff_eq, norm_div, padic_norm_natCast_eq_zpow hm0, zpow_neg, div_inv_eq_mul]
      exact mul_le_of_le_one_left (by positivity) (PadicInt.norm_le_one _)
    have hxp_le : ‖x ^ m‖ ≤ (p : ℝ) ^ (-(m : ℤ)) := by
      rw [norm_pow]; exact (pow_le_pow_left₀ (norm_nonneg _) hx m).trans_eq (by rw [zpow_neg, zpow_natCast, inv_pow])
    have hpv_le : p ^ v ≤ m := Nat.le_of_dvd (by omega)
      (by dsimp [v]; rw [Nat.padicValNat_def]; exact pow_multiplicity_dvd p m)
    have h3v_le : 3 ^ v ≤ m := (Nat.pow_le_pow_left hp3 v).trans hpv_le
    have hmv2 : 2 ≤ m - v := by
      rcases eq_or_ne v 0 with hv0 | hv0
      · simpa [hv0] using hm2
      · have := three_pow_ge_two_mul_add v (Nat.pos_of_ne_zero hv0); omega
    have hmvh : m / 2 ≤ m - v := by
      rcases eq_or_ne v 0 with hv0 | hv0
      · simp [hv0, Nat.div_le_self]
      · have := three_pow_ge_two_mul_add v (Nat.pos_of_ne_zero hv0); omega
    have hbase : ‖PowerSeries.coeff m (evalLogSeries W) * x ^ m‖ ≤ (p : ℝ) ^ (-((m - v : ℕ) : ℤ)) := by
      rw [norm_mul]
      refine (mul_le_mul hcoeff_le hxp_le (norm_nonneg _) (by positivity)).trans_eq ?_
      rw [← zpow_add₀ hp_pos.ne']
      congr 1; zify [show v ≤ m by omega]; ring
    refine ⟨hbase.trans (zpow_le_zpow_right₀ hp1.le (by omega)),
      (hbase.trans (zpow_le_zpow_right₀ hp1.le (by exact_mod_cast Int.neg_le_neg (Int.ofNat_le.mpr hmvh)))).trans_eq
        (by rw [zpow_neg, zpow_natCast, inv_pow])⟩
  have hsum_norm : Summable fun n : ℕ ↦ ‖PowerSeries.coeff n (evalLogSeries W) * x ^ n‖ := by
    rw [← summable_nat_add_iff 2]
    exact ((summable_geom_half_div (by positivity) (inv_lt_one_of_one_lt₀ hp1)).comp_injective
      (add_left_injective 2)).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) (fun n ↦ (hterm_bd (n + 2) (by omega)).2)
  have hsum := hsum_norm.of_norm
  have htsum : evalSeries (evalLogSeries W) x - x =
      ∑' n : ℕ, PowerSeries.coeff (n + 2) (evalLogSeries W) * x ^ (n + 2) := by
    have hsplit := hsum.sum_add_tsum_nat_add 2
    rw [Finset.sum_range_succ, Finset.sum_range_one, coeff_zero_evalLogSeries,
      coeff_one_evalLogSeries, zero_mul, zero_add, pow_one, one_mul] at hsplit
    change (∑' n, PowerSeries.coeff n (evalLogSeries W) * x ^ n) - x = _
    linear_combination -hsplit
  rw [htsum]
  exact norm_tsum_le_of_forall_norm_le ((summable_nat_add_iff 2).mpr hsum)
    (by positivity) (fun n ↦ (hterm_bd (n + 2) (by omega)).1)

section FormalGroupLogModSq

variable {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
  (W : WeierstrassCurve ℤ_[p]) [(W.map PadicInt.toZMod).IsElliptic]
  (Q : kerReductionPadic W) {x y : ℚ_[p]} {h} (hQ : Q.1 = .some x y h)
include hQ

lemma formalGroupAddEquiv_padic_toZMod_sub_norm_le :
    ‖((formalGroupAddEquivPadic hp2 W Q : ℤ_[p]) : ℚ_[p]) * (p : ℚ_[p]) - (-x / y)‖ ≤
      (p : ℝ) ^ (-2 : ℤ) := by
  have hp3 : 3 ≤ p := lt_of_le_of_ne hp.out.two_le hp2.symm
  have hk1 : 1 < (p - 1) * 1 := by omega
  have : (W ⁄ ℚ_[p]).IsElliptic := isElliptic_padic_of_isElliptic_map_toZMod W
  let P' : formalGroupLevel W 1 Nat.one_pos :=
    ⟨Q.1, by rw [formalGroupLevel_one_eq_kerReductionPadic W]; exact Q.2⟩
  have hI : IsAdic (IsLocalRing.maximalIdeal ℤ_[p] ^ 1) := isAdic_maximalIdeal_pow p Nat.one_pos
  have : Fact (IsAdic (IsLocalRing.maximalIdeal ℤ_[p] ^ 1)) := ⟨hI⟩
  let Qfg : WeierstrassCurve.FormalGroupPoint W (IsLocalRing.maximalIdeal ℤ_[p] ^ 1) :=
    (formalPointToLevelEquiv W 1 Nat.one_pos).symm P'
  have hfg_apply : formalPointHomPadic W 1 Nat.one_pos Qfg = Q.1 :=
    congrArg Subtype.val ((formalPointToLevelEquiv W 1 Nat.one_pos).apply_symm_apply P')
  have hrec : (-x / y : ℚ_[p]) = (Qfg.val : ℚ_[p]) := by
    have h2 := W.neg_xCoord_div_yCoord_formalPoint (K := ℚ_[p]) hI Qfg.property
    have hfp : formalPointHomPadic W 1 Nat.one_pos Qfg = _ :=
      W.formalPointHom_apply (IsLocalRing.maximalIdeal ℤ_[p] ^ 1) (exists_aux_param_padic W _) Qfg
    rwa [← hfp, hfg_apply, hQ, WeierstrassCurve.Affine.Point.xCoord_some,
      WeierstrassCurve.Affine.Point.yCoord_some] at h2
  have hmul_eq : ((formalGroupAddEquivPadic hp2 W Q : ℤ_[p]) : ℚ_[p]) * (p : ℚ_[p]) =
      evalSeries (evalLogSeries W) (Qfg.val : ℚ_[p]) := by
    let u := formalLogAddEquiv W hk1 Qfg
    have hscale : (p : ℤ_[p]) * ((scaleMaximalIdealPowEquiv p 1).symm u : ℤ_[p]) = u.1 := by
      have h0 := congrArg Subtype.val ((scaleMaximalIdealPowEquiv p 1).apply_symm_apply u)
      change (p : ℤ_[p]) ^ 1 * ((scaleMaximalIdealPowEquiv p 1).symm u : ℤ_[p]) = u.1 at h0
      rwa [pow_one] at h0
    have hscaleQ := congrArg (fun a : ℤ_[p] ↦ (a : ℚ_[p])) hscale
    push_cast at hscaleQ
    have he_eq : formalGroupAddEquivPadic hp2 W Q = (scaleMaximalIdealPowEquiv p 1).symm u := rfl
    rw [he_eq, mul_comm, hscaleQ]; rfl
  rw [hmul_eq, hrec]
  exact norm_evalLogSeries_sub_le_sq hp3 W (by simpa [zpow_neg_one] using norm_coe_le_of_mem_maximalIdeal_pow Qfg.property)

lemma formalGroupAddEquiv_padic_toZMod_eq_div
    {z₁ : ℤ_[p]} (hz₁ : ‖(p : ℚ_[p]) * (z₁ : ℚ_[p]) - (-x / y)‖ ≤ (p : ℝ) ^ (-2 : ℤ)) :
    (formalGroupAddEquivPadic hp2 W Q).toZMod = z₁.toZMod := by
  let eQ : ℤ_[p] := formalGroupAddEquivPadic hp2 W Q
  have h1 := formalGroupAddEquiv_padic_toZMod_sub_norm_le hp2 W Q hQ
  have hsub : ((eQ - z₁ : ℤ_[p]) : ℚ_[p]) * (p : ℚ_[p]) =
      ((eQ : ℚ_[p]) * (p : ℚ_[p]) - (-x / y)) + -((p : ℚ_[p]) * (z₁ : ℚ_[p]) - (-x / y)) := by
    push_cast; ring
  have hnorm_mul : ‖((eQ - z₁ : ℤ_[p]) : ℚ_[p])‖ * ‖(p : ℚ_[p])‖ ≤ (p : ℝ) ^ (-2 : ℤ) := by
    rw [← norm_mul, hsub]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 (by rwa [norm_neg]))
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  rw [Padic.norm_p] at hnorm_mul
  have hle : ‖((eQ - z₁ : ℤ_[p]) : ℚ_[p])‖ ≤ (p : ℝ)⁻¹ := by
    rw [show (p : ℝ) ^ (-2 : ℤ) = (p : ℝ)⁻¹ * (p : ℝ)⁻¹ by
      rw [show (-2 : ℤ) = (-1 : ℤ) + (-1 : ℤ) by ring, zpow_add₀ hp_pos.ne', zpow_neg_one]] at hnorm_mul
    exact le_of_mul_le_mul_right hnorm_mul (inv_pos.mpr hp_pos)
  have h0 := (padicInt_norm_le_inv_iff_toZMod_eq_zero (eQ - z₁)).mp hle
  rwa [map_sub, sub_eq_zero] at h0

end FormalGroupLogModSq

end FormalLogModSq

/-! ### Lemma 3.3: Finite-field generation lifts to `ℚ` and `ℚ_p` -/

section Lemma33Section

private lemma addEquiv_cast_curve_eq_affine {K : Type*} [Field K]
    {W₁ W₂ : WeierstrassCurve K}
    (e : W₁ = W₂) (ea : W₁.toAffine = W₂.toAffine) (Q : W₁.toAffine.Point) :
    AddEquiv.cast (M := fun V : WeierstrassCurve K ↦ V.toAffine.Point) e Q =
      AddEquiv.cast (M := fun V : WeierstrassCurve.Affine K ↦ V.Point) ea Q := by
  subst e; rfl

private lemma addEquiv_cast_trans {K : Type*} [Field K] {V₁ V₂ V₃ : WeierstrassCurve K}
    (e₁₂ : V₁ = V₂) (e₂₃ : V₂ = V₃) (x : V₁.toAffine.Point) :
    AddEquiv.cast (M := fun V : WeierstrassCurve K ↦ V.toAffine.Point) e₂₃
      (AddEquiv.cast (M := fun V : WeierstrassCurve K ↦ V.toAffine.Point) e₁₂ x) =
    AddEquiv.cast (M := fun V : WeierstrassCurve K ↦ V.toAffine.Point) (e₁₂.trans e₂₃) x := by
  subst e₁₂; subst e₂₃; rfl

private lemma addEquiv_cast_irrel {K : Type*} [Field K] {V₁ V₂ : WeierstrassCurve K}
    (e₁ e₂ : V₁ = V₂) (x : V₁.toAffine.Point) :
    AddEquiv.cast (M := fun V : WeierstrassCurve K ↦ V.toAffine.Point) e₁ x =
      AddEquiv.cast (M := fun V : WeierstrassCurve K ↦ V.toAffine.Point) e₂ x := by
  subst e₁; rfl

private lemma addEquiv_cast_cancel {K : Type*} [Field K] {V₁ V₂ : WeierstrassCurve K}
    (e : V₁ = V₂) (x : V₂.toAffine.Point) :
    AddEquiv.cast (M := fun V : WeierstrassCurve K ↦ V.toAffine.Point) e
      (AddEquiv.cast (M := fun V : WeierstrassCurve K ↦ V.toAffine.Point) e.symm x) = x := by
  subst e; rfl

lemma eval_map_intCast (f : Polynomial ℤ) (R : Type*) [CommRing R] (s : ℤ) :
    (f.map (Int.castRingHom R)).eval (s : R) = ((f.eval s : ℤ) : R) := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n a => simp

private lemma point_baseChange_rat_padic_eq_mapAlong {p : ℕ} [Fact p.Prime]
    (W : WeierstrassCurve ℚ) (P : W.toAffine.Point) :
    WeierstrassCurve.Affine.Point.baseChange (W' := W.toAffine) ℚ ℚ_[p] P =
      WeierstrassCurve.Affine.Point.mapAlong (algebraMap ℚ ℚ_[p])
        (algebraMap ℚ ℚ_[p]).injective P := by
  rcases P with _ | ⟨x, y, h⟩
  · exact (WeierstrassCurve.Affine.Point.map_zero (W' := W.toAffine) (Algebra.ofId ℚ ℚ_[p])).trans
      (WeierstrassCurve.Affine.Point.mapAlong_zero (algebraMap ℚ ℚ_[p])
        (algebraMap ℚ ℚ_[p]).injective).symm
  · exact (WeierstrassCurve.Affine.Point.map_some (W' := W.toAffine) (Algebra.ofId ℚ ℚ_[p]) h).trans
      (WeierstrassCurve.Affine.Point.mapAlong_some (algebraMap ℚ ℚ_[p])
        (algebraMap ℚ ℚ_[p]).injective h).symm

private lemma addEquiv_cast_point_some {K : Type*} [Field K] [DecidableEq K]
    {V₁ V₂ : WeierstrassCurve K}
    (e : V₁ = V₂) {x y : K} (h : V₁.toAffine.Nonsingular x y) :
    ∃ h' : V₂.toAffine.Nonsingular x y,
      AddEquiv.cast (M := fun V : WeierstrassCurve K ↦ V.toAffine.Point) e (.some x y h) =
        .some x y h' := by
  subst e; exact ⟨h, rfl⟩

section EvalCastTwist

variable {E : EllipticModelℤ} {Crv : HyperellipticCurveData}
  (ϕ : OddMorphismData E Crv.g) {p : ℕ} [Fact p.Prime] (hp : ϕ.HasGoodReductionAt p)

private lemma evalPointPadic_cast_twist
    {d₁ d₂ : ℚ_[p]} (hd₁ : d₁ ≠ 0) (hd₂ : d₂ ≠ 0) (ed : d₁ = d₂)
    (pt₁ : HyperellipticAffinePoint (Crv.g.map (Int.castRingHom ℚ_[p])) d₁)
    (pt₂ : HyperellipticAffinePoint (Crv.g.map (Int.castRingHom ℚ_[p])) d₂)
    (ht : pt₁.t = pt₂.t) (hw : pt₁.w = pt₂.w) :
    haveI : (E.twistCurve d₁).IsElliptic := isElliptic_twist_of_isElliptic E hd₁
    haveI : (E.twistCurve d₂).IsElliptic := isElliptic_twist_of_isElliptic E hd₂
    AddEquiv.cast (M := fun V : WeierstrassCurve ℚ_[p] ↦ V.toAffine.Point)
        (congrArg E.twistCurve ed) (evalPointPadic ϕ hp hd₁ pt₁) =
      evalPointPadic ϕ hp hd₂ pt₂ := by
  subst ed; cases pt₁; cases pt₂; simp only at ht hw; subst ht hw; rfl

private lemma evalPointZMod_cast_twist
    {d₁ d₂ : ZMod p} (hd₁ : d₁ ≠ 0) (hd₂ : d₂ ≠ 0) (ed : d₁ = d₂)
    (pt₁ : HyperellipticAffinePoint (Crv.g.map (Int.castRingHom (ZMod p))) d₁)
    (pt₂ : HyperellipticAffinePoint (Crv.g.map (Int.castRingHom (ZMod p))) d₂)
    (ht : pt₁.t = pt₂.t) (hw : pt₁.w = pt₂.w) :
    haveI : (E.toWeierstrassCurve (ZMod p)).IsElliptic := E.isElliptic_zmod hp.elliptic_good
    haveI : (E.twistCurve d₁).IsElliptic := isElliptic_twist_of_isElliptic E hd₁
    haveI : (E.twistCurve d₂).IsElliptic := isElliptic_twist_of_isElliptic E hd₂
    AddEquiv.cast (M := fun V : WeierstrassCurve (ZMod p) ↦ V.toAffine.Point)
        (congrArg E.twistCurve ed) (evalPointZMod ϕ hp hd₁ pt₁) =
      evalPointZMod ϕ hp hd₂ pt₂ := by
  subst ed; cases pt₁; cases pt₂; simp only at ht hw; subst ht hw; rfl

end EvalCastTwist

lemma twistCurve_baseChange_rat_eq_padic (E : EllipticModelℤ) {p : ℕ} [Fact p.Prime]
    (Dq : ℚ) (Dp : ℚ_[p]) (hd : (Dq : ℚ_[p]) = Dp) :
    ((E.twistCurve Dq) ⁄ ℚ_[p]) = E.twistCurve Dp := by
  ext <;> simp [EllipticModelℤ.twistCurve, hd]

lemma twistCurve_rat_baseChange_eq_padicInt (E : EllipticModelℤ) {p : ℕ} [Fact p.Prime]
    {D : ℚ} {d₁ : ℤ_[p]} (hd : (d₁ : ℚ_[p]) = (D : ℚ_[p])) :
    E.twistCurve (D : ℚ_[p]) = ((E.twistCurve d₁) ⁄ ℚ_[p]) :=
  (congrArg E.twistCurve hd.symm).trans (twistCurve_baseChange_padicInt_eq E d₁).symm

section KerDenseCriteria

variable {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
  (W : WeierstrassCurve ℤ_[p]) [(W.map PadicInt.toZMod).IsElliptic]
  (Q : kerReductionPadic W)

lemma dense_range_zsmul_ker_of_norm_eq_inv {x y : ℚ_[p]} {h} (hQ : Q.1 = .some x y h)
    (hnorm : ‖-x / y‖ = (p : ℝ)⁻¹) :
    (formalGroupAddEquivPadic hp2 W Q).toZMod ≠ 0 ∧
      Dense (Set.range (fun n : ℤ ↦ n • Q)) := by
  let eQ : ℤ_[p] := formalGroupAddEquivPadic hp2 W Q
  have h1 := formalGroupAddEquiv_padic_toZMod_sub_norm_le hp2 W Q hQ
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hlt : (p : ℝ) ^ (-2 : ℤ) < (p : ℝ)⁻¹ := by
    rw [show (p : ℝ) ^ (-2 : ℤ) = (p : ℝ)⁻¹ * (p : ℝ)⁻¹ by
      rw [show (-2 : ℤ) = (-1 : ℤ) + (-1 : ℤ) by ring, zpow_add₀ hp_pos.ne', zpow_neg_one]]
    exact mul_lt_of_lt_one_right (inv_pos.mpr hp_pos) (inv_lt_one_of_one_lt₀ hp1)
  have hmul_norm : ‖(eQ : ℚ_[p]) * (p : ℚ_[p])‖ = (p : ℝ)⁻¹ := by
    rw [show (eQ : ℚ_[p]) * (p : ℚ_[p]) = ((eQ : ℚ_[p]) * (p : ℚ_[p]) - (-x / y)) + (-x / y) by ring,
      IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (h1.trans_lt (hnorm ▸ hlt)).ne,
      max_eq_right (h1.trans (hnorm ▸ hlt.le)), hnorm]
  rw [norm_mul, Padic.norm_p] at hmul_norm
  have hinv_ne : (p : ℝ)⁻¹ ≠ 0 := (inv_pos.mpr hp_pos).ne'
  have heQ_unit : IsUnit eQ := (padicInt_isUnit_iff_norm_eq_one eQ).mpr
    (by calc ‖(eQ : ℚ_[p])‖ = (‖(eQ : ℚ_[p])‖ * (p : ℝ)⁻¹) / (p : ℝ)⁻¹ := (mul_div_cancel_right₀ _ hinv_ne).symm
      _ = (p : ℝ)⁻¹ / (p : ℝ)⁻¹ := by rw [hmul_norm]
      _ = 1 := div_self hinv_ne)
  have hxy_ne : (-x / y : ℚ_[p]) ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hnorm; exact (inv_pos.mpr hp_pos).ne hnorm
  exact ⟨padicInt_isUnit_iff_toZMod_ne_zero.mp heQ_unit,
    (dense_range_zsmul_kerReductionPadic_iff hp2 W Q).mpr
      ⟨x, y, h, hQ, (padic_norm_eq_zpow_iff_valuation_eq hxy_ne 1).mp (by simpa [zpow_neg_one] using hnorm)⟩⟩

lemma norm_eq_inv_of_formalGroup_toZMod_ne_zero
    (hne : (formalGroupAddEquivPadic hp2 W Q).toZMod ≠ 0) :
    ∃ x y h, Q.1 = .some x y h ∧ ‖-x / y‖ = (p : ℝ)⁻¹ := by
  have hQ_ne : Q ≠ 0 := fun h0 ↦ hne (by rw [h0, map_zero, map_zero])
  cases hQv : Q.1 with
  | zero => exact absurd (Subtype.ext hQv) hQ_ne
  | some x y h =>
    refine ⟨x, y, h, rfl, ?_⟩
    let eQ : ℤ_[p] := formalGroupAddEquivPadic hp2 W Q
    have heQ_norm : ‖(eQ : ℚ_[p])‖ = 1 :=
      (padicInt_isUnit_iff_norm_eq_one eQ).mp (padicInt_isUnit_iff_toZMod_ne_zero.mpr hne)
    have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
    have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
    have hep_norm : ‖(eQ : ℚ_[p]) * (p : ℚ_[p])‖ = (p : ℝ)⁻¹ := by
      rw [norm_mul, heQ_norm, Padic.norm_p, one_mul]
    have h1 := formalGroupAddEquiv_padic_toZMod_sub_norm_le hp2 W Q hQv
    have hlt : (p : ℝ) ^ (-2 : ℤ) < (p : ℝ)⁻¹ := by
      rw [show (p : ℝ) ^ (-2 : ℤ) = (p : ℝ)⁻¹ * (p : ℝ)⁻¹ by
        rw [show (-2 : ℤ) = (-1 : ℤ) + (-1 : ℤ) by ring, zpow_add₀ hp_pos.ne', zpow_neg_one]]
      exact mul_lt_of_lt_one_right (inv_pos.mpr hp_pos) (inv_lt_one_of_one_lt₀ hp1)
    have hne_norm : ‖(eQ : ℚ_[p]) * (p : ℚ_[p])‖ ≠ ‖-(((eQ : ℚ_[p]) * (p : ℚ_[p])) - (-x / y))‖ := by
      rw [norm_neg, hep_norm]; exact ne_of_gt (h1.trans_lt hlt)
    rw [show (-x / y) = ((eQ : ℚ_[p]) * (p : ℚ_[p])) + -(((eQ : ℚ_[p]) * (p : ℚ_[p])) - (-x / y)) by ring,
      IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hne_norm,
      max_eq_left (by rw [norm_neg, hep_norm]; exact h1.trans hlt.le), hep_norm]

end KerDenseCriteria

/-- Abstract subgroup density criterion: if `P ∈ E_d(ℚ_p)` has `N • P ∈ kerReductionPadic W`
topologically generating `kerReductionPadic W`, and `padicReductionHom W P` together with `H.map red`
generates `E_{d₀}(𝔽_p)`, then `⟨P⟩ ⊔ H` is dense in `E_d(ℚ_p)`. -/
theorem dense_of_nsmul_ker_dense_and_reduction_sup {p : ℕ} [Fact p.Prime]
    (W : WeierstrassCurve ℤ_[p]) [(W.map PadicInt.toZMod).IsElliptic]
    {P : (W ⁄ ℚ_[p]).toAffine.Point} {N : ℕ}
    (hNP_mem : N • P ∈ kerReductionPadic W)
    (hNP_gen : Dense (Set.range (fun n : ℤ ↦ n • (⟨N • P, hNP_mem⟩ : kerReductionPadic W))))
    (H : AddSubgroup (W ⁄ ℚ_[p]).toAffine.Point)
    (hred_gen : AddSubgroup.zmultiples (padicReductionHom W P) ⊔
      H.map (padicReductionHom W) = ⊤) :
    Dense ((AddSubgroup.zmultiples P ⊔ H : AddSubgroup (W ⁄ ℚ_[p]).toAffine.Point) :
      Set (W ⁄ ℚ_[p]).toAffine.Point) := by
  have : (W ⁄ ℚ_[p]).IsElliptic := isElliptic_padic_of_isElliptic_map_toZMod W
  let T : AddSubgroup (W ⁄ ℚ_[p]).toAffine.Point := AddSubgroup.zmultiples P ⊔ H
  let K := T.topologicalClosure
  have hker_le : kerReductionPadic W ≤ K := by
    intro u hu
    have himg : u ∈ closure (Subtype.val ''
        Set.range (fun n : ℤ ↦ n • (⟨N • P, hNP_mem⟩ : kerReductionPadic W))) :=
      image_closure_subset_closure_image continuous_subtype_val ⟨⟨u, hu⟩, hNP_gen ⟨u, hu⟩, rfl⟩
    refine closure_mono ?_ himg
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    exact T.zsmul_mem (AddSubgroup.mem_sup_left (AddSubgroup.mem_zmultiples_iff.mpr ⟨N, rfl⟩)) n
  rw [dense_iff_closure_eq, ← AddSubgroup.topologicalClosure_coe, eq_univ_iff_forall]
  intro X
  have himg_red : AddSubgroup.zmultiples (padicReductionHom W P) ⊔
      H.map (padicReductionHom W) = T.map (padicReductionHom W) := by
    rw [AddSubgroup.map_sup, AddSubgroup.zmultiples_eq_closure, AddSubgroup.zmultiples_eq_closure,
      AddMonoidHom.map_closure, Set.image_singleton]
  have hX_red : padicReductionHom W X ∈ T.map (padicReductionHom W) := by
    rw [← himg_red, hred_gen]; trivial
  obtain ⟨Y, hYT, hXY⟩ := AddSubgroup.mem_map.mp hX_red
  have hdiff_ker : X - Y ∈ kerReductionPadic W := by
    rw [kerReductionPadic, AddMonoidHom.mem_ker, map_sub, hXY, sub_self]
  exact (show X = (X - Y) + Y by abel) ▸ K.add_mem (hker_le hdiff_ker) (T.le_topologicalClosure hYT)

/-- **Lemma 3.3 (point reduction & Hensel compatibility)**:
for any `s : ℤ` lifting `pt₀.t` (`pt₀.w ≠ 0`), setting `D = Crv.g.eval s` yields `D ∈ ℤ_p^×` (`D ≠ 0`),
`D / d₁ ∈ ℚ_p^{× 2}` for any lift `d₁ : ℤ_[p]` of `d₀`, and `∃! w : ℤ_[p]` lifting `pt₀.w` with `d₁ * w² = D`. -/
lemma lemma_3_3_point {E : EllipticModelℤ} {Crv : HyperellipticCurveData}
    {p : ℕ} [Fact p.Prime] (hgood : E.HasGoodReductionAt p)
    {d₀ : ZMod p} (hd₀ : d₀ ≠ 0) (d₁ : ℤ_[p]) (hd₁_zmod : d₁.toZMod = d₀)
    (pt₀ : HyperellipticAffinePoint (Crv.g.map (Int.castRingHom (ZMod p))) d₀)
    (hw₀ : pt₀.w ≠ 0) (s : ℤ) (hs : (s : ZMod p) = pt₀.t) :
    let D : ℤ := Crv.g.eval s
    let Dp : ℤ_[p] := (D : ℤ_[p])
    D ≠ 0 ∧ Dp.toZMod = d₀ * pt₀.w ^ 2 ∧ Dp.toZMod ≠ 0 ∧
    (∃ w : ℤ_[p], w.toZMod = pt₀.w ∧ d₁ * w ^ 2 = Dp) := by
  intro D Dp
  have hDp_zmod : Dp.toZMod = d₀ * pt₀.w ^ 2 := by
    have hev : (Crv.g.map (Int.castRingHom (ZMod p))).eval pt₀.t = d₀ * pt₀.w ^ 2 := pt₀.eq.symm
    rw [← hs, Polynomial.eval_map] at hev
    simpa [Dp, D, Polynomial.eval₂_at_intCast] using hev
  have hDp_neZ : Dp.toZMod ≠ 0 := by rw [hDp_zmod]; exact mul_ne_zero hd₀ (pow_ne_zero 2 hw₀)
  obtain ⟨w, ⟨hw_zmod, hw_eq⟩, _⟩ :=
    padicInt_hensel_sq_mul_unique (prime_ne_two_of_elliptic_good hgood) d₁ (hd₁_zmod.symm ▸ hd₀)
      pt₀.w hw₀ Dp (hDp_zmod.trans (by rw [hd₁_zmod]))
  exact ⟨fun h0 ↦ hDp_neZ (by simp [Dp, h0]), hDp_zmod, hDp_neZ, w, hw_zmod, hw_eq⟩

section TwistCastHelpers

variable {E : EllipticModelℤ} {K : Type*} [Field K] [DecidableEq K]

private lemma addEquiv_cast_twistScale_eq_twistPointAddEquiv
    {d₁ D : K} (hd₁ : d₁ ≠ 0) (hD : D ≠ 0) (lam : Kˣ)
    (hD_eq : D = d₁ * (lam : K) ^ 2)
    [(E.twistCurve d₁).IsElliptic] [(E.twistCurve (d₁ * (lam : K) ^ 2)).IsElliptic]
    (P : (E.twistCurve D).toAffine.Point) :
    twistScaleEllipticPoint E d₁ lam
        (AddEquiv.cast (M := fun V : WeierstrassCurve K ↦ V.toAffine.Point)
          (congrArg E.twistCurve hD_eq) P) =
      twistPointAddEquiv E hD (by rw [hD_eq, Units.val_inv_eq_inv_val]; field_simp [lam.ne_zero])
        (lam⁻¹ : Kˣ).ne_zero P := by
  have hd_u : d₁ = ((lam⁻¹ : Kˣ) : K) ^ 2 * D := by
    rw [hD_eq, Units.val_inv_eq_inv_val]; field_simp [lam.ne_zero]
  cases P with
  | zero =>
    change twistScaleEllipticPoint E d₁ lam
        (AddEquiv.cast (M := fun V : WeierstrassCurve K ↦ V.toAffine.Point)
          (congrArg E.twistCurve hD_eq) (0 : (E.twistCurve D).toAffine.Point)) =
      twistPointAddEquiv E hD hd_u (lam⁻¹ : Kˣ).ne_zero (0 : (E.twistCurve D).toAffine.Point)
    rw [map_zero, map_zero, map_zero]
  | some X Y h =>
    obtain ⟨h', hh'⟩ := addEquiv_cast_point_some (congrArg E.twistCurve hD_eq) h
    obtain ⟨h'', hh''⟩ := twistPointAddEquiv_some E hD hd_u (lam⁻¹ : Kˣ).ne_zero h
    change (twistScaleEllipticPoint E d₁ lam)
        (AddEquiv.cast (M := fun V : WeierstrassCurve K ↦ V.toAffine.Point)
          (congrArg E.twistCurve hD_eq) (.some X Y h)) =
      twistPointAddEquiv E hD hd_u (lam⁻¹ : Kˣ).ne_zero (.some X Y h)
    rw [hh', hh'']
    apply (twistScaleEllipticPoint E d₁ lam).eq_symm_apply.mp
    dsimp only [twistScaleEllipticPoint, AddEquiv.symm_trans_apply, AddEquiv.symm_symm]
    have hcast_eq : ∀ {V₁ V₂ : WeierstrassCurve K} [V₁.IsElliptic] [V₂.IsElliptic]
        (e : V₁ = V₂) {x y : K} (hq : V₂.toAffine.Nonsingular x y),
        (AddEquiv.cast (M := fun V : WeierstrassCurve K ↦ V.toAffine.Point) e).symm (.some x y hq) =
          .some x y (by subst e; exact hq) := by
      intro V₁ V₂ _ _ e x y hq; subst e; rfl
    rw [hcast_eq (twistCurve_variableChange_mul_sq E d₁ lam),
      WeierstrassCurve.Affine.Point.coe_addEquivVariableChange,
      WeierstrassCurve.Affine.Point.equivVariableChange_some]
    congr 1 <;> simp [Units.val_inv_eq_inv_val]

private lemma addEquiv_cast_twistPointAddEquiv
    {d₁ d₂ D : K} (hD : D ≠ 0) (ed : d₁ = d₂) {u₁ u₂ : K}
    (hu₁ : u₁ ≠ 0) (hu₂ : u₂ ≠ 0) (eu : u₁ = u₂)
    (hd_eq1 : d₁ = u₁ ^ 2 * D) (hd_eq2 : d₂ = u₂ ^ 2 * D)
    (P : (E.twistCurve D).toAffine.Point) :
    AddEquiv.cast (M := fun V : WeierstrassCurve K ↦ V.toAffine.Point)
        (congrArg E.twistCurve ed)
        (twistPointAddEquiv E hD hd_eq1 hu₁ P) =
      twistPointAddEquiv E hD hd_eq2 hu₂ P := by
  subst ed; subst eu; rfl

private lemma twistPointAddEquiv_cast_domain
    {d₁ d₂ d : K} (hd₁ : d₁ ≠ 0) (hd₂ : d₂ ≠ 0) (ed : d₁ = d₂)
    {u : K} (hu : u ≠ 0) (hd_eq1 : d = u ^ 2 * d₁) (hd_eq2 : d = u ^ 2 * d₂)
    (P : (E.twistCurve d₁).toAffine.Point) :
    twistPointAddEquiv E hd₂ hd_eq2 hu
        (AddEquiv.cast (M := fun V : WeierstrassCurve K ↦ V.toAffine.Point)
          (congrArg E.twistCurve ed) P) =
      twistPointAddEquiv E hd₁ hd_eq1 hu P := by
  subst ed; rfl

end TwistCastHelpers

section Lemma33Base

variable {E : EllipticModelℤ} {p : ℕ} [Fact p.Prime] (hgood : E.HasGoodReductionAt p)

private lemma padicReductionHom_twistPointAddEquiv_unit
    {d₁ Dp : ℤ_[p]} (hd₁ : d₁.toZMod ≠ 0) (hDp : Dp.toZMod ≠ 0)
    (u : ℤ_[p]ˣ) (h_eq : d₁ = u ^ 2 * Dp)
    (P : ((E.twistCurve Dp) ⁄ ℚ_[p]).toAffine.Point) :
    haveI : (E.toWeierstrassCurve ℚ_[p]).IsElliptic := E.isElliptic_of_charZero
    haveI : (E.twistCurve (d₁ : ℚ_[p])).IsElliptic := twistCurve_isElliptic_of_padicInt hgood hd₁
    haveI : (E.twistCurve (Dp : ℚ_[p])).IsElliptic := twistCurve_isElliptic_of_padicInt hgood hDp
    haveI : ((E.twistCurve d₁).map PadicInt.toZMod).IsElliptic := isElliptic_twist_map_toZMod E hgood hd₁
    haveI : ((E.twistCurve Dp).map PadicInt.toZMod).IsElliptic := isElliptic_twist_map_toZMod E hgood hDp
    haveI : (E.twistCurve d₁.toZMod).IsElliptic := E.isElliptic_twist_zmod hgood hd₁
    haveI : (E.twistCurve Dp.toZMod).IsElliptic := E.isElliptic_twist_zmod hgood hDp
    have hD_p : (Dp : ℚ_[p]) ≠ 0 := padicInt_coe_ne_zero_of_toZMod_ne_zero hDp
    have hu_p : ((u : ℤ_[p]) : ℚ_[p]) ≠ 0 :=
      padicInt_coe_ne_zero_of_toZMod_ne_zero (padicInt_isUnit_iff_toZMod_ne_zero.mp u.isUnit)
    have hd_p : (d₁ : ℚ_[p]) = ((u : ℤ_[p]) : ℚ_[p]) ^ 2 * (Dp : ℚ_[p]) := by
      simpa using congrArg (fun a : ℤ_[p] ↦ (a : ℚ_[p])) h_eq
    let u₀ : (ZMod p)ˣ := Units.map PadicInt.toZMod.toMonoidHom u
    have hd_z : d₁.toZMod = (u₀ : ZMod p) ^ 2 * Dp.toZMod := by
      simpa [u₀] using congrArg PadicInt.toZMod h_eq
    let φ_p : ((E.twistCurve Dp) ⁄ ℚ_[p]).toAffine.Point →+ ((E.twistCurve d₁) ⁄ ℚ_[p]).toAffine.Point :=
      ((AddEquiv.cast (M := fun V : WeierstrassCurve ℚ_[p] ↦ V.toAffine.Point)
          (twistCurve_baseChange_padicInt_eq E d₁).symm).toAddMonoidHom).comp
        ((twistPointAddEquiv E hD_p hd_p hu_p).toAddMonoidHom.comp
          (AddEquiv.cast (M := fun V : WeierstrassCurve ℚ_[p] ↦ V.toAffine.Point)
            (twistCurve_baseChange_padicInt_eq E Dp)).toAddMonoidHom)
    let φ_z : (E.twistCurve Dp.toZMod).toAffine.Point →+ (E.twistCurve d₁.toZMod).toAffine.Point :=
      twistPointAddEquiv E hDp hd_z u₀.ne_zero
    AddEquiv.cast (M := fun V : WeierstrassCurve (ZMod p) ↦ V.toAffine.Point)
        (twistCurve_map_toZMod_eq E d₁)
        (padicReductionHom (E.twistCurve d₁) (φ_p P)) =
      φ_z (AddEquiv.cast (M := fun V : WeierstrassCurve (ZMod p) ↦ V.toAffine.Point)
        (twistCurve_map_toZMod_eq E Dp) (padicReductionHom (E.twistCurve Dp) P)) := by
  intro hD_p hu_p hd_p u₀ hd_z φ_p φ_z
  have : (E.twistCurve (d₁ : ℚ_[p])).IsElliptic := twistCurve_isElliptic_of_padicInt hgood hd₁
  have : (E.twistCurve (Dp : ℚ_[p])).IsElliptic := twistCurve_isElliptic_of_padicInt hgood hDp
  have : (E.twistCurve d₁.toZMod).IsElliptic := E.isElliptic_twist_zmod hgood hd₁
  have : (E.twistCurve Dp.toZMod).IsElliptic := E.isElliptic_twist_zmod hgood hDp
  have : ((E.twistCurve Dp).map PadicInt.toZMod).IsElliptic := isElliptic_twist_map_toZMod E hgood hDp
  have : ((E.twistCurve d₁).map PadicInt.toZMod).IsElliptic := isElliptic_twist_map_toZMod E hgood hd₁
  have : ((E.twistCurve Dp) ⁄ ℚ_[p]).IsElliptic := isElliptic_padic_of_isElliptic_map_toZMod _
  have : ((E.twistCurve d₁) ⁄ ℚ_[p]).IsElliptic := isElliptic_padic_of_isElliptic_map_toZMod _
  have hu_norm : ‖((u : ℤ_[p]) : ℚ_[p])‖ = 1 := (padicInt_isUnit_iff_norm_eq_one _).mp u.isUnit
  by_cases hPker : P ∈ formalGroupLevel (E.twistCurve Dp) 1 Nat.one_pos
  · have hP_zero : padicReductionHom (E.twistCurve Dp) P = 0 := padicReductionFun_of_mem hPker
    have hφP_ker : φ_p P ∈ formalGroupLevel (E.twistCurve d₁) 1 Nat.one_pos := by
      rw [formalGroupLevel_one_eq_kerReductionPadic, mem_kerReductionPadic_iff] at hPker ⊢
      rcases hPker with rfl | hgt
      · exact Or.inl (map_zero φ_p)
      · cases hP_eq : P with
        | zero =>
          rw [hP_eq, show (WeierstrassCurve.Affine.Point.zero :
            ((E.twistCurve Dp) ⁄ ℚ_[p]).toAffine.Point) = 0 from rfl,
            WeierstrassCurve.Affine.Point.xCoord_zero, norm_zero] at hgt
          norm_num at hgt
        | some x y h =>
          rw [hP_eq, WeierstrassCurve.Affine.Point.xCoord_some] at hgt
          right
          obtain ⟨h', hh'⟩ := addEquiv_cast_point_some (twistCurve_baseChange_padicInt_eq E Dp) h
          obtain ⟨h'', hh''⟩ := twistPointAddEquiv_some E hD_p hd_p hu_p h'
          obtain ⟨h''', hh'''⟩ := addEquiv_cast_point_some (twistCurve_baseChange_padicInt_eq E d₁).symm h''
          have hφ_some : φ_p (.some x y h) =
              .some (((u : ℤ_[p]) : ℚ_[p]) ^ 2 * x) (((u : ℤ_[p]) : ℚ_[p]) ^ 3 * y) h''' := by
            dsimp only [φ_p, AddMonoidHom.coe_comp, Function.comp_apply, AddEquiv.coe_toAddMonoidHom]
            rw [hh', hh'', hh''']
          rw [hφ_some, WeierstrassCurve.Affine.Point.xCoord_some, norm_mul, norm_pow, hu_norm, one_pow, one_mul]
          exact hgt
    have hφ_zero : padicReductionHom (E.twistCurve d₁) (φ_p P) = 0 := padicReductionFun_of_mem hφP_ker
    rw [hP_zero, hφ_zero, map_zero, map_zero, map_zero]
  · obtain ⟨x, y, h, rfl⟩ := exists_integral_of_notMem_levelOne (E.twistCurve Dp) hPker
    obtain ⟨h', hh'⟩ := addEquiv_cast_point_some (twistCurve_baseChange_padicInt_eq E Dp) h
    obtain ⟨h'', hh''⟩ := twistPointAddEquiv_some E hD_p hd_p hu_p h'
    let x' : ℤ_[p] := (u : ℤ_[p]) ^ 2 * x
    let y' : ℤ_[p] := (u : ℤ_[p]) ^ 3 * y
    have h''_coe : (E.twistCurve (d₁ : ℚ_[p])).toAffine.Nonsingular (x' : ℚ_[p]) (y' : ℚ_[p]) := h''
    obtain ⟨h''', hh'''⟩ := addEquiv_cast_point_some (twistCurve_baseChange_padicInt_eq E d₁).symm h''_coe
    have hφ_some : φ_p (.some (x : ℚ_[p]) (y : ℚ_[p]) h) = .some (x' : ℚ_[p]) (y' : ℚ_[p]) h''' := by
      dsimp only [φ_p, AddMonoidHom.coe_comp, Function.comp_apply, AddEquiv.coe_toAddMonoidHom]
      rw [hh', hh'']; exact hh'''
    rw [hφ_some]
    change AddEquiv.cast (M := fun V : WeierstrassCurve (ZMod p) ↦ V.toAffine.Point)
        (twistCurve_map_toZMod_eq E d₁)
        (padicReductionFun (E.twistCurve d₁) (.some (x' : ℚ_[p]) (y' : ℚ_[p]) h''')) =
      φ_z (AddEquiv.cast (M := fun V : WeierstrassCurve (ZMod p) ↦ V.toAffine.Point)
        (twistCurve_map_toZMod_eq E Dp)
        (padicReductionFun (E.twistCurve Dp) (.some (x : ℚ_[p]) (y : ℚ_[p]) h)))
    rw [padicReductionFun_some_integral, padicReductionFun_some_integral]
    obtain ⟨ha1, hha1⟩ := addEquiv_cast_point_some (twistCurve_map_toZMod_eq E d₁)
      (nonsingular_map_toZMod_of_integral (E.twistCurve d₁) h''')
    obtain ⟨ha2, hha2⟩ := addEquiv_cast_point_some (twistCurve_map_toZMod_eq E Dp)
      (nonsingular_map_toZMod_of_integral (E.twistCurve Dp) h)
    obtain ⟨_, hh_z'⟩ := twistPointAddEquiv_some E hDp hd_z u₀.ne_zero ha2
    rw [hha1, hha2]
    change _ = twistPointAddEquiv E hDp hd_z u₀.ne_zero (.some x.toZMod y.toZMod ha2)
    rw [hh_z']; congr 1 <;> simp [x', y', u₀]

/-- **Lemma 3.3 (general local-to-dense lift on `E_D(ℚ)` for a `p`-adic unit `D : ℚ`)**:
if `H_rat ≤ E_D(ℚ)` contains `Q_rat` whose `N • Q_p` topologically generates `kerReductionPadic`
and the reductions mod `p` of `H_rat` generate `E_{D mod p}(𝔽_p)`, then `IsPadicDenseTwist E p D`. -/
theorem lemma_3_3 {D : ℚ} (d₁ : ℤ_[p]) (hd₁_zmod : d₁.toZMod ≠ 0) (hd₁_eq : (d₁ : ℚ_[p]) = (D : ℚ_[p]))
    (H_rat : AddSubgroup (E.twistCurve D).toAffine.Point)
    (Q_rat : (E.twistCurve D).toAffine.Point) (hQ_mem : Q_rat ∈ H_rat)
    {N : ℕ}
    (hNQ_gen :
      haveI : (E.twistCurve D).IsElliptic := isElliptic_twist_of_isElliptic E
        (fun h0 ↦ hd₁_zmod (by
          have : (d₁ : ℚ_[p]) = 0 := by rw [hd₁_eq, h0, Rat.cast_zero]
          have : d₁ = 0 := Subtype.ext (by simpa using this)
          rw [this, map_zero]))
      haveI : ((E.twistCurve d₁).map PadicInt.toZMod).IsElliptic := by
        rw [twistCurve_map_toZMod_eq]
        exact E.isElliptic_twist_zmod hgood hd₁_zmod
      let ψ := (twistCurveBaseChangeContinuousAddEquiv E (p := p) D).toAddEquiv.trans
        (AddEquiv.cast (M := fun V : WeierstrassCurve ℚ_[p] ↦ V.toAffine.Point)
          (twistCurve_rat_baseChange_eq_padicInt E hd₁_eq))
      let Q_p := ψ (WeierstrassCurve.Affine.Point.baseChange (W' := E.twistCurve D) ℚ ℚ_[p] Q_rat)
      ∃ hNP_mem : N • Q_p ∈ kerReductionPadic (E.twistCurve d₁),
        Dense (Set.range (fun n : ℤ ↦ n • (⟨N • Q_p, hNP_mem⟩ : kerReductionPadic (E.twistCurve d₁)))))
    (hred_surj :
      haveI : (E.twistCurve D).IsElliptic := isElliptic_twist_of_isElliptic E
        (fun h0 ↦ hd₁_zmod (by
          have : (d₁ : ℚ_[p]) = 0 := by rw [hd₁_eq, h0, Rat.cast_zero]
          have : d₁ = 0 := Subtype.ext (by simpa using this)
          rw [this, map_zero]))
      haveI : ((E.twistCurve d₁).map PadicInt.toZMod).IsElliptic := by
        rw [twistCurve_map_toZMod_eq]
        exact E.isElliptic_twist_zmod hgood hd₁_zmod
      let ψ := (twistCurveBaseChangeContinuousAddEquiv E (p := p) D).toAddEquiv.trans
        (AddEquiv.cast (M := fun V : WeierstrassCurve ℚ_[p] ↦ V.toAffine.Point)
          (twistCurve_rat_baseChange_eq_padicInt E hd₁_eq))
      let φ_red : (E.twistCurve D).toAffine.Point →+
          ((E.twistCurve d₁).map PadicInt.toZMod).toAffine.Point :=
        (padicReductionHom (E.twistCurve d₁)).comp
          (ψ.toAddMonoidHom.comp
            (WeierstrassCurve.Affine.Point.baseChange (W' := E.twistCurve D) ℚ ℚ_[p] :
              (E.twistCurve D).toAffine.Point →+ ((E.twistCurve D) ⁄ ℚ_[p]).toAffine.Point))
      H_rat.map φ_red = ⊤) :
    IsPadicDenseTwist E p D := by
  have hD0 : D ≠ 0 := fun h0 ↦ hd₁_zmod (by
    rw [show d₁ = 0 from Subtype.ext (by simpa using (by rw [hd₁_eq, h0, Rat.cast_zero] : (d₁ : ℚ_[p]) = 0)),
      map_zero])
  have : (E.twistCurve D).IsElliptic := isElliptic_twist_of_isElliptic E hD0
  have : ((E.twistCurve d₁).map PadicInt.toZMod).IsElliptic := isElliptic_twist_map_toZMod E hgood hd₁_zmod
  have hcast_eq : E.twistCurve (D : ℚ_[p]) = ((E.twistCurve d₁) ⁄ ℚ_[p]) :=
    twistCurve_rat_baseChange_eq_padicInt E hd₁_eq
  let ψₜ := (twistCurveBaseChangeContinuousAddEquiv E (p := p) D).trans (pointContinuousAddEquivOfEq hcast_eq)
  have hψ_eq : ψₜ.toAddEquiv =
      (twistCurveBaseChangeContinuousAddEquiv E (p := p) D).toAddEquiv.trans
        (AddEquiv.cast (M := fun V : WeierstrassCurve ℚ_[p] ↦ V.toAffine.Point) hcast_eq) := by
    ext x; exact pointContinuousAddEquivOfEq_apply hcast_eq _
  let bc : (E.twistCurve D).toAffine.Point →+ ((E.twistCurve D) ⁄ ℚ_[p]).toAffine.Point :=
    WeierstrassCurve.Affine.Point.baseChange (W' := E.twistCurve D) ℚ ℚ_[p]
  let Q_p := ψₜ (bc Q_rat)
  let H_p : AddSubgroup ((E.twistCurve d₁) ⁄ ℚ_[p]).toAffine.Point :=
    H_rat.map (ψₜ.toAddEquiv.toAddMonoidHom.comp bc)
  obtain ⟨hNP_mem_old, hNP_dense_old⟩ := hNQ_gen
  have hQp_eq : ((twistCurveBaseChangeContinuousAddEquiv E (p := p) D).toAddEquiv.trans
      (AddEquiv.cast (M := fun V : WeierstrassCurve ℚ_[p] ↦ V.toAffine.Point) hcast_eq))
      (bc Q_rat) = Q_p := by change _ = ψₜ.toAddEquiv (bc Q_rat); rw [hψ_eq]
  have hNP_mem : N • Q_p ∈ kerReductionPadic (E.twistCurve d₁) := hQp_eq ▸ hNP_mem_old
  have hNP_dense : Dense (Set.range (fun n : ℤ ↦
      n • (⟨N • Q_p, hNP_mem⟩ : kerReductionPadic (E.twistCurve d₁)))) := by
    have hfun : (fun n : ℤ ↦ n • (⟨N • Q_p, hNP_mem⟩ : kerReductionPadic (E.twistCurve d₁))) =
        fun n : ℤ ↦ n • (⟨N • _, hNP_mem_old⟩ : kerReductionPadic (E.twistCurve d₁)) :=
      funext fun n ↦ congrArg (n • ·) (Subtype.ext (congrArg (N • ·) hQp_eq.symm))
    rw [hfun]; exact hNP_dense_old
  have hred_top : AddSubgroup.zmultiples (padicReductionHom (E.twistCurve d₁) Q_p) ⊔
      H_p.map (padicReductionHom (E.twistCurve d₁)) = ⊤ := by
    have hle : H_p.map (padicReductionHom (E.twistCurve d₁)) = ⊤ := by
      dsimp only [H_p]; rw [AddSubgroup.map_map, hψ_eq]; exact hred_surj
    rw [hle, sup_top_eq]
  have hdense_sup := dense_of_nsmul_ker_dense_and_reduction_sup (E.twistCurve d₁) hNP_mem hNP_dense H_p hred_top
  have hsub : ((AddSubgroup.zmultiples Q_p ⊔ H_p :
      AddSubgroup ((E.twistCurve d₁) ⁄ ℚ_[p]).toAffine.Point) : Set _) ⊆ ψₜ '' Set.range bc := by
    have hQp_mem : Q_p ∈ H_p := AddSubgroup.mem_map.mpr ⟨Q_rat, hQ_mem, rfl⟩
    rw [sup_of_le_right (AddSubgroup.zmultiples_le.mpr hQp_mem)]
    rintro _ ⟨a, ha, rfl⟩; exact ⟨bc a, ⟨a, rfl⟩, rfl⟩
  change Dense (Set.range bc)
  rw [show Set.range bc = ψₜ.symm '' (ψₜ '' Set.range bc) by ext x; simp]
  exact ψₜ.symm.surjective.denseRange.dense_of_mapsTo ψₜ.symm.continuous (hdense_sup.mono hsub)
    (Set.mapsTo_image _ _)

end Lemma33Base

section Lemma33PointCompat

variable {E : EllipticModelℤ} {Crv : HyperellipticCurveData}
  (ϕ : OddMorphismData E Crv.g) {p : ℕ} [Fact p.Prime] (hp : ϕ.HasGoodReductionAt p)
  {d₀ : ZMod p} (hd₀ : d₀ ≠ 0) (d₁ : ℤ_[p]) (hd₁_zmod : d₁.toZMod = d₀)
  (pt₀ : HyperellipticAffinePoint (Crv.g.map (Int.castRingHom (ZMod p))) d₀)
  (hw₀ : pt₀.w ≠ 0) (s : ℤ) (hs : (s : ZMod p) = pt₀.t)
  (w : ℤ_[p]) (hw_z : w.toZMod = pt₀.w) (hw_eq : d₁ * w ^ 2 = ((Crv.g.eval s : ℤ) : ℤ_[p]))
include hw₀ hs hw_z

/-- **Lemma 3.3 (morphism compatibility across `ℚ → ℚ_p → 𝔽_p`)**:
for any `s : ℤ` lifting `pt₀.t`, `w : ℤ_[p]` with `w.toZMod = pt₀.w` and `d₁ * w^2 = D`,
the `ℚ_p`-base-change of `ϕ(s, 1) ∈ E_D(ℚ)` maps via `twistScaleEllipticPoint` (with `λ = w`)
to `ϕ_{d₁}(s, w)`, and reduces mod `p` to `ϕ_{d₀}(pt₀)` after twisting by `pt₀.w`. -/
lemma lemma_3_3_morphism_compat :
    let Dq : ℚ := ((Crv.g.eval s : ℤ) : ℚ)
    let Dp : ℤ_[p] := ((Crv.g.eval s : ℤ) : ℤ_[p])
    have hDp_neZ : Dp.toZMod ≠ 0 :=
      (lemma_3_3_point hp.elliptic_good hd₀ d₁ hd₁_zmod pt₀ hw₀ s hs).2.2.1
    have hD0 : Dq ≠ 0 := Int.cast_ne_zero.mpr
      (lemma_3_3_point hp.elliptic_good hd₀ d₁ hd₁_zmod pt₀ hw₀ s hs).1
    haveI : (E.toWeierstrassCurve ℚ).IsElliptic := E.isElliptic_of_charZero
    haveI : (E.toWeierstrassCurve ℚ_[p]).IsElliptic := E.isElliptic_of_charZero
    haveI : (E.toWeierstrassCurve (ZMod p)).IsElliptic := E.isElliptic_zmod hp.elliptic_good
    haveI : (E.twistCurve Dq).IsElliptic := isElliptic_twist_of_isElliptic E hD0
    haveI : (E.twistCurve (Dp : ℚ_[p])).IsElliptic :=
      isElliptic_twist_of_isElliptic E (padicInt_coe_ne_zero_of_toZMod_ne_zero hDp_neZ)
    haveI : (E.twistCurve (d₁ : ℚ_[p])).IsElliptic :=
      isElliptic_twist_of_isElliptic E (padicInt_coe_ne_zero_of_toZMod_ne_zero (hd₁_zmod.symm ▸ hd₀))
    haveI : (E.twistCurve d₀).IsElliptic := isElliptic_twist_of_isElliptic E hd₀
    haveI : (E.twistCurve Dp.toZMod).IsElliptic := isElliptic_twist_of_isElliptic E hDp_neZ
    haveI : ((E.twistCurve Dp).map PadicInt.toZMod).IsElliptic :=
      (twistCurve_map_toZMod_eq E Dp).symm ▸ ‹(E.twistCurve Dp.toZMod).IsElliptic›
    let c' : HyperellipticAffinePoint (Crv.g.map (Int.castRingHom ℚ)) Dq :=
      ⟨(s : ℚ), 1, by rw [one_pow, mul_one, eval_map_intCast]⟩
    let ptℤ : HyperellipticAffinePoint (Crv.g.map (Int.castRingHom ℤ_[p])) d₁ :=
      ⟨(s : ℤ_[p]), w, by rw [hw_eq, eval_map_intCast]⟩
    let ptQp : HyperellipticAffinePoint (Crv.g.map (Int.castRingHom ℚ_[p])) (d₁ : ℚ_[p]) :=
      ⟨(ptℤ.t : ℚ_[p]), (ptℤ.w : ℚ_[p]), by
        have := congrArg (fun a : ℤ_[p] ↦ (a : ℚ_[p])) ptℤ.eq
        simpa [padicInt_eval_coe] using this⟩
    let lam : ℚ_[p]ˣ := Units.mk0 (w : ℚ_[p]) (padicInt_coe_ne_zero_of_toZMod_ne_zero (hw_z.symm ▸ hw₀))
    let lam₀ : (ZMod p)ˣ := Units.mk0 pt₀.w hw₀
    have hD_scale : (Dp : ℚ_[p]) = (d₁ : ℚ_[p]) * (lam : ℚ_[p]) ^ 2 := by
      have := congrArg (fun a : ℤ_[p] ↦ (a : ℚ_[p])) hw_eq
      simpa [lam, Dp] using this.symm
    have hD_zmod_scale : Dp.toZMod = d₀ * (lam₀ : ZMod p) ^ 2 := by
      have := congrArg PadicInt.toZMod hw_eq
      rw [map_mul, map_pow, hd₁_zmod, hw_z] at this
      exact this.symm
    haveI : (E.twistCurve (d₀ * (lam₀ : ZMod p) ^ 2)).IsElliptic :=
      hD_zmod_scale ▸ ‹(E.twistCurve Dp.toZMod).IsElliptic›
    let Pₚ : (E.twistCurve (Dp : ℚ_[p])).toAffine.Point :=
      AddEquiv.cast (M := fun V : WeierstrassCurve ℚ_[p] ↦ V.toAffine.Point)
        (twistCurve_baseChange_rat_eq_padic E Dq (Dp : ℚ_[p]) (by simp [Dq, Dp]))
        (WeierstrassCurve.Affine.Point.baseChange (W' := (E.twistCurve Dq).toAffine) ℚ ℚ_[p]
          (evalPointRat ϕ hp hD0 c'))
    twistScaleEllipticPoint E (d₁ : ℚ_[p]) lam
        (AddEquiv.cast (M := fun V : WeierstrassCurve ℚ_[p] ↦ V.toAffine.Point)
          (congrArg E.twistCurve hD_scale) Pₚ) =
      evalPointPadic ϕ hp (padicInt_coe_ne_zero_of_toZMod_ne_zero (hd₁_zmod.symm ▸ hd₀)) ptQp ∧
    twistScaleEllipticPoint E d₀ lam₀
        (AddEquiv.cast (M := fun V : WeierstrassCurve (ZMod p) ↦ V.toAffine.Point)
          (congrArg E.twistCurve hD_zmod_scale)
          (AddEquiv.cast (M := fun V : WeierstrassCurve (ZMod p) ↦ V.toAffine.Point)
            (twistCurve_map_toZMod_eq E Dp)
            (padicReductionHom (E.twistCurve Dp)
              (AddEquiv.cast (M := fun V : WeierstrassCurve ℚ_[p] ↦ V.toAffine.Point)
                (twistCurve_baseChange_padicInt_eq E Dp).symm Pₚ)))) =
      evalPointZMod ϕ hp hd₀ pt₀ := by
  dsimp only
  let Dq : ℚ := ((Crv.g.eval s : ℤ) : ℚ)
  let Dp : ℤ_[p] := ((Crv.g.eval s : ℤ) : ℤ_[p])
  have hpt3 := lemma_3_3_point hp.elliptic_good hd₀ d₁ hd₁_zmod pt₀ hw₀ s hs
  have hDp_neZ : Dp.toZMod ≠ 0 := hpt3.2.2.1
  have hD0 : Dq ≠ 0 := Int.cast_ne_zero.mpr hpt3.1
  have hd₁_ne : (d₁ : ℚ_[p]) ≠ 0 := padicInt_coe_ne_zero_of_toZMod_ne_zero (hd₁_zmod.symm ▸ hd₀)
  have hDp_ne : (Dp : ℚ_[p]) ≠ 0 := padicInt_coe_ne_zero_of_toZMod_ne_zero hDp_neZ
  have : (E.toWeierstrassCurve (ZMod p)).IsElliptic := E.isElliptic_zmod hp.elliptic_good
  have : (E.twistCurve Dq).IsElliptic := isElliptic_twist_of_isElliptic E hD0
  have : (E.twistCurve (Dp : ℚ_[p])).IsElliptic := isElliptic_twist_of_isElliptic E hDp_ne
  have : (E.twistCurve (d₁ : ℚ_[p])).IsElliptic := isElliptic_twist_of_isElliptic E hd₁_ne
  have : (E.twistCurve d₀).IsElliptic := isElliptic_twist_of_isElliptic E hd₀
  have : (E.twistCurve Dp.toZMod).IsElliptic := isElliptic_twist_of_isElliptic E hDp_neZ
  have : ((E.twistCurve Dp).map PadicInt.toZMod).IsElliptic := isElliptic_twist_map_toZMod E hp.elliptic_good hDp_neZ
  let c' : HyperellipticAffinePoint (Crv.g.map (Int.castRingHom ℚ)) Dq :=
    ⟨(s : ℚ), 1, by rw [one_pow, mul_one, eval_map_intCast]⟩
  let ptℤ : HyperellipticAffinePoint (Crv.g.map (Int.castRingHom ℤ_[p])) d₁ :=
    ⟨(s : ℤ_[p]), w, by rw [hw_eq, eval_map_intCast]⟩
  let ptQp : HyperellipticAffinePoint (Crv.g.map (Int.castRingHom ℚ_[p])) (d₁ : ℚ_[p]) :=
    ⟨(ptℤ.t : ℚ_[p]), (ptℤ.w : ℚ_[p]), by simpa [padicInt_eval_coe] using congrArg (fun a : ℤ_[p] ↦ (a : ℚ_[p])) ptℤ.eq⟩
  let lam : ℚ_[p]ˣ := Units.mk0 (w : ℚ_[p]) (padicInt_coe_ne_zero_of_toZMod_ne_zero (hw_z.symm ▸ hw₀))
  let lam₀ : (ZMod p)ˣ := Units.mk0 pt₀.w hw₀
  have hD_scale : (Dp : ℚ_[p]) = (d₁ : ℚ_[p]) * (lam : ℚ_[p]) ^ 2 := by
    simpa [lam, Dp] using (congrArg (fun a : ℤ_[p] ↦ (a : ℚ_[p])) hw_eq).symm
  have hD_zmod_scale : Dp.toZMod = d₀ * (lam₀ : ZMod p) ^ 2 := by
    have := congrArg PadicInt.toZMod hw_eq; rw [map_mul, map_pow, hd₁_zmod, hw_z] at this; exact this.symm
  have : (E.twistCurve (d₀ * (lam₀ : ZMod p) ^ 2)).IsElliptic :=
    hD_zmod_scale ▸ ‹(E.twistCurve Dp.toZMod).IsElliptic›
  have hrat_eq := twistCurve_baseChange_rat_eq_padic E Dq (Dp : ℚ_[p]) (by simp [Dq, Dp])
  let Pₚ : (E.twistCurve (Dp : ℚ_[p])).toAffine.Point :=
    AddEquiv.cast (M := fun V : WeierstrassCurve ℚ_[p] ↦ V.toAffine.Point) hrat_eq
      (WeierstrassCurve.Affine.Point.baseChange (W' := (E.twistCurve Dq).toAffine) ℚ ℚ_[p]
        (evalPointRat ϕ hp hD0 c'))
  have hP_eval : Pₚ = evalPointPadic ϕ hp hDp_ne
      ⟨(s : ℚ_[p]), 1, by rw [one_pow, mul_one, eval_map_intCast]; simp [Dp]⟩ := by
    have hDq_eq : (Dq : ℚ_[p]) = (Dp : ℚ_[p]) := by simp [Dq, Dp]
    have hDq_ne : (Dq : ℚ_[p]) ≠ 0 := Rat.cast_ne_zero.mpr hD0
    have : (E.twistCurve (Dq : ℚ_[p])).IsElliptic := isElliptic_twist_of_isElliptic E hDq_ne
    have : ((E.twistCurve Dq) ⁄ ℚ_[p]).IsElliptic := by
      rw [twistCurve_baseChange_field_eq E ℚ ℚ_[p] Dq]
      exact isElliptic_twist_of_isElliptic E ((map_ne_zero (algebraMap ℚ ℚ_[p])).mpr hD0)
    have hmap_aff : ((E.twistCurve Dq) ⁄ ℚ_[p]).toAffine = (E.twistCurve (Dq : ℚ_[p])).toAffine := by
      ext <;> simp [EllipticModelℤ.twistCurve]
    have hbc_eq : AddEquiv.cast (M := fun V : WeierstrassCurve ℚ_[p] ↦ V.toAffine.Point)
          (E.twistCurve_baseChange ℚ ℚ_[p] Dq)
          (WeierstrassCurve.Affine.Point.baseChange (W' := (E.twistCurve Dq).toAffine) ℚ ℚ_[p]
            (evalPointRat ϕ hp hD0 c')) =
        evalPointPadic ϕ hp hDq_ne
          ⟨(c'.t : ℚ_[p]), (c'.w : ℚ_[p]), by
            have hpt := congrArg (algebraMap ℚ ℚ_[p]) c'.eq
            rw [map_mul, map_pow] at hpt
            have hmp : (Crv.g.map (Int.castRingHom ℚ_[p])).eval (c'.t : ℚ_[p]) =
                algebraMap ℚ ℚ_[p] ((Crv.g.map (Int.castRingHom ℚ)).eval c'.t) := by
              rw [Polynomial.eval_map, Polynomial.eval_map, Polynomial.hom_eval₂]; congr 1
            change (algebraMap ℚ ℚ_[p]) Dq * (algebraMap ℚ ℚ_[p]) c'.w ^ 2 = _
            rw [hmp, hpt]⟩ := by
      rw [addEquiv_cast_curve_eq_affine (E.twistCurve_baseChange ℚ ℚ_[p] Dq) hmap_aff,
        point_baseChange_rat_padic_eq_mapAlong (E.twistCurve Dq) (evalPointRat ϕ hp hD0 c')]
      exact evalPointRat_baseChange ϕ hp hD0 c'
    dsimp only [Pₚ]
    rw [show hrat_eq = (E.twistCurve_baseChange ℚ ℚ_[p] Dq).trans (congrArg E.twistCurve hDq_eq) from rfl,
      (addEquiv_cast_trans (V₂ := E.twistCurve (Dq : ℚ_[p]))
        (E.twistCurve_baseChange ℚ ℚ_[p] Dq) (congrArg E.twistCurve hDq_eq) _).symm,
      hbc_eq]
    exact evalPointPadic_cast_twist ϕ hp hDq_ne hDp_ne hDq_eq _ _ (by simp [c']) (by simp [c'])
  refine ⟨?_, ?_⟩
  · dsimp only [Pₚ] at hP_eval; rw [hP_eval]
    let pt1 : HyperellipticAffinePoint (Crv.g.map (Int.castRingHom ℚ_[p])) ((d₁ : ℚ_[p]) * (lam : ℚ_[p]) ^ 2) :=
      ⟨(s : ℚ_[p]), 1, by rw [← hD_scale, one_pow, mul_one, eval_map_intCast]; simp [Dp]⟩
    rw [evalPointPadic_cast_twist ϕ hp hDp_ne (mul_ne_zero hd₁_ne (pow_ne_zero 2 lam.ne_zero))
      hD_scale _ pt1 rfl rfl, evalPointPadic_twistScale ϕ hp hd₁_ne lam pt1]
    exact congrArg (evalPointPadic ϕ hp hd₁_ne) (by ext <;> [rfl; exact mul_one (w : ℚ_[p])])
  · let pt1ℤ : HyperellipticAffinePoint (Crv.g.map (Int.castRingHom ℤ_[p])) Dp :=
      ⟨(s : ℤ_[p]), 1, by rw [one_pow, mul_one, eval_map_intCast]⟩
    have hP_eq_ptQ : Pₚ = evalPointPadic ϕ hp hDp_ne
        ⟨(pt1ℤ.t : ℚ_[p]), (pt1ℤ.w : ℚ_[p]), by simpa [padicInt_eval_coe] using congrArg (fun a : ℤ_[p] ↦ (a : ℚ_[p])) pt1ℤ.eq⟩ := by
      rw [hP_eval]; exact congrArg (evalPointPadic ϕ hp hDp_ne) (by ext <;> simp [pt1ℤ])
    change twistScaleEllipticPoint E d₀ lam₀
        (AddEquiv.cast (M := fun V : WeierstrassCurve (ZMod p) ↦ V.toAffine.Point)
          (congrArg E.twistCurve hD_zmod_scale)
          (AddEquiv.cast (M := fun V : WeierstrassCurve (ZMod p) ↦ V.toAffine.Point)
            (twistCurve_map_toZMod_eq E Dp)
            (padicReductionHom (E.twistCurve Dp)
              (AddEquiv.cast (M := fun V : WeierstrassCurve ℚ_[p] ↦ V.toAffine.Point)
                (twistCurve_baseChange_padicInt_eq E Dp).symm Pₚ)))) =
      evalPointZMod ϕ hp hd₀ pt₀
    rw [hP_eq_ptQ, padicReductionHom_evalPointPadic ϕ hp hDp_neZ pt1ℤ]
    let pt1Z : HyperellipticAffinePoint (Crv.g.map (Int.castRingHom (ZMod p))) (d₀ * (lam₀ : ZMod p) ^ 2) :=
      ⟨(s : ZMod p), 1, by
        rw [← hD_zmod_scale, one_pow, mul_one]
        simpa [padicInt_eval_toZMod, pt1ℤ] using congrArg PadicInt.toZMod pt1ℤ.eq⟩
    rw [evalPointZMod_cast_twist ϕ hp hDp_neZ (mul_ne_zero hd₀ (pow_ne_zero 2 lam₀.ne_zero))
      hD_zmod_scale _ pt1Z (by simp [pt1ℤ, pt1Z]) (by simp [pt1ℤ, pt1Z]),
      evalPointZMod_twistScale ϕ hp hd₀ lam₀ pt1Z]
    exact congrArg (evalPointZMod ϕ hp hd₀)
      (by ext <;> [exact hs; exact mul_one pt₀.w])

/-- **Lemma 3.3 (curve-point + subgroup version)**:
for `s : ℤ` lifting `pt₀.t` (`pt₀.w ≠ 0`), let `D = Crv.g.eval s`. If `N • ϕ_{d₁}(s, w)` topologically
generates `kerReductionPadic` and `ϕ_{d₀}(pt₀)` together with `H_rat.map red` generates `E_{d₀}(𝔽_p)`,
then `IsPadicDenseTwist E p D`. -/
theorem lemma_3_3_with_subgroup {N : ℕ}
    (hNP_dense :
      haveI : (E.twistCurve (d₁ : ℚ_[p])).IsElliptic :=
        isElliptic_twist_of_isElliptic E (padicInt_coe_ne_zero_of_toZMod_ne_zero (hd₁_zmod.symm ▸ hd₀))
      haveI : ((E.twistCurve d₁).map PadicInt.toZMod).IsElliptic := by
        rw [twistCurve_map_toZMod_eq]
        exact E.isElliptic_twist_zmod hp.elliptic_good (hd₁_zmod.symm ▸ hd₀)
      let ptQp : HyperellipticAffinePoint (Crv.g.map (Int.castRingHom ℚ_[p])) (d₁ : ℚ_[p]) :=
        ⟨(s : ℚ_[p]), (w : ℚ_[p]), by
          have h1 := congrArg (fun a : ℤ_[p] ↦ (a : ℚ_[p])) hw_eq
          rw [eval_map_intCast]
          simpa using h1⟩
      let Q₁ : ((E.twistCurve d₁) ⁄ ℚ_[p]).toAffine.Point :=
        AddEquiv.cast (M := fun V : WeierstrassCurve ℚ_[p] ↦ V.toAffine.Point)
          (twistCurve_baseChange_padicInt_eq E d₁).symm
          (evalPointPadic ϕ hp (padicInt_coe_ne_zero_of_toZMod_ne_zero (hd₁_zmod.symm ▸ hd₀)) ptQp)
      ∃ hNP_mem : N • Q₁ ∈ kerReductionPadic (E.twistCurve d₁),
        Dense (Set.range (fun n : ℤ ↦ n • (⟨N • Q₁, hNP_mem⟩ : kerReductionPadic (E.twistCurve d₁)))))
    (H_rat : AddSubgroup (E.twistCurve ((Crv.g.eval s : ℤ) : ℚ)).toAffine.Point)
    (hred_surj :
      let Dq : ℚ := ((Crv.g.eval s : ℤ) : ℚ)
      let Dp : ℤ_[p] := ((Crv.g.eval s : ℤ) : ℤ_[p])
      have hDp_neZ : Dp.toZMod ≠ 0 :=
        (lemma_3_3_point hp.elliptic_good hd₀ d₁ hd₁_zmod pt₀ hw₀ s hs).2.2.1
      have hD0 : Dq ≠ 0 := Int.cast_ne_zero.mpr
        (lemma_3_3_point hp.elliptic_good hd₀ d₁ hd₁_zmod pt₀ hw₀ s hs).1
      haveI : (E.toWeierstrassCurve (ZMod p)).IsElliptic := E.isElliptic_zmod hp.elliptic_good
      haveI : (E.twistCurve Dq).IsElliptic := isElliptic_twist_of_isElliptic E hD0
      haveI : (E.twistCurve d₀).IsElliptic := isElliptic_twist_of_isElliptic E hd₀
      haveI : (E.twistCurve Dp.toZMod).IsElliptic := isElliptic_twist_of_isElliptic E hDp_neZ
      haveI : ((E.twistCurve Dp).map PadicInt.toZMod).IsElliptic :=
        (twistCurve_map_toZMod_eq E Dp).symm ▸ ‹(E.twistCurve Dp.toZMod).IsElliptic›
      let lam₀ : (ZMod p)ˣ := Units.mk0 pt₀.w hw₀
      have hD_zmod_scale : Dp.toZMod = d₀ * (lam₀ : ZMod p) ^ 2 := by
        have := congrArg PadicInt.toZMod hw_eq
        rw [map_mul, map_pow, hd₁_zmod, hw_z] at this; exact this.symm
      let ψ_Dp := (twistCurveBaseChangeContinuousAddEquiv E (p := p) Dq).toAddEquiv.trans
        (AddEquiv.cast (M := fun V : WeierstrassCurve ℚ_[p] ↦ V.toAffine.Point)
          (twistCurve_rat_baseChange_eq_padicInt E (D := Dq) (d₁ := Dp) (by simp [Dq, Dp])))
      let φ_d0 : (E.twistCurve Dq).toAffine.Point →+ (E.twistCurve d₀).toAffine.Point :=
        (twistScaleEllipticPoint E d₀ lam₀).toAddMonoidHom.comp
          ((AddEquiv.cast (M := fun V : WeierstrassCurve (ZMod p) ↦ V.toAffine.Point)
              (congrArg E.twistCurve hD_zmod_scale)).toAddMonoidHom.comp
            ((AddEquiv.cast (M := fun V : WeierstrassCurve (ZMod p) ↦ V.toAffine.Point)
                (twistCurve_map_toZMod_eq E Dp)).toAddMonoidHom.comp
              ((padicReductionHom (E.twistCurve Dp)).comp
                (ψ_Dp.toAddMonoidHom.comp
                  (WeierstrassCurve.Affine.Point.baseChange (W' := E.twistCurve Dq) ℚ ℚ_[p] :
                    (E.twistCurve Dq).toAffine.Point →+ ((E.twistCurve Dq) ⁄ ℚ_[p]).toAffine.Point)))))
      AddSubgroup.zmultiples (evalPointZMod ϕ hp hd₀ pt₀) ⊔ H_rat.map φ_d0 = ⊤) :
    IsPadicDenseTwist E p ((Crv.g.eval s : ℤ) : ℚ) := by
  let Dq : ℚ := ((Crv.g.eval s : ℤ) : ℚ)
  let Dp : ℤ_[p] := ((Crv.g.eval s : ℤ) : ℤ_[p])
  have hpt3 := lemma_3_3_point hp.elliptic_good hd₀ d₁ hd₁_zmod pt₀ hw₀ s hs
  have hD0 : Dq ≠ 0 := Int.cast_ne_zero.mpr hpt3.1
  have hDp_neZ : Dp.toZMod ≠ 0 := hpt3.2.2.1
  have hd₁_neZ : d₁.toZMod ≠ 0 := hd₁_zmod.symm ▸ hd₀
  have hDp_ne : (Dp : ℚ_[p]) ≠ 0 := padicInt_coe_ne_zero_of_toZMod_ne_zero hDp_neZ
  have hd₁_ne : (d₁ : ℚ_[p]) ≠ 0 := padicInt_coe_ne_zero_of_toZMod_ne_zero hd₁_neZ
  have : (E.toWeierstrassCurve (ZMod p)).IsElliptic := E.isElliptic_zmod hp.elliptic_good
  have : (E.twistCurve Dq).IsElliptic := isElliptic_twist_of_isElliptic E hD0
  have : (E.twistCurve d₀).IsElliptic := isElliptic_twist_of_isElliptic E hd₀
  have : (E.twistCurve (Dp : ℚ_[p])).IsElliptic := isElliptic_twist_of_isElliptic E hDp_ne
  have : (E.twistCurve (d₁ : ℚ_[p])).IsElliptic := isElliptic_twist_of_isElliptic E hd₁_ne
  have : (E.twistCurve Dp.toZMod).IsElliptic := isElliptic_twist_of_isElliptic E hDp_neZ
  have : ((E.twistCurve Dp).map PadicInt.toZMod).IsElliptic := isElliptic_twist_map_toZMod E hp.elliptic_good hDp_neZ
  have : ((E.twistCurve d₁).map PadicInt.toZMod).IsElliptic := isElliptic_twist_map_toZMod E hp.elliptic_good hd₁_neZ
  have : (E.twistCurve (algebraMap ℚ ℚ_[p] Dq)).IsElliptic :=
    isElliptic_twist_of_isElliptic E ((map_ne_zero (algebraMap ℚ ℚ_[p])).mpr hD0)
  have : ((E.twistCurve Dq) ⁄ ℚ_[p]).IsElliptic := by
    rw [twistCurve_baseChange_field_eq E ℚ ℚ_[p] Dq]; exact inferInstance
  have : ((E.twistCurve Dp) ⁄ ℚ_[p]).IsElliptic := isElliptic_padic_of_isElliptic_map_toZMod _
  have : ((E.twistCurve d₁) ⁄ ℚ_[p]).IsElliptic := isElliptic_padic_of_isElliptic_map_toZMod _
  have : (E.twistCurve d₁.toZMod).IsElliptic := E.isElliptic_twist_zmod hp.elliptic_good hd₁_neZ
  have hw_unit : IsUnit w := padicInt_isUnit_iff_toZMod_ne_zero.mpr (hw_z.symm ▸ hw₀)
  let u := hw_unit.unit⁻¹
  have hu_mul_w : (u : ℤ_[p]) * w = 1 := by simp [u]
  have hu_eq : d₁ = (u : ℤ_[p]) ^ 2 * Dp := by
    calc d₁ = d₁ * ((u : ℤ_[p]) * w) ^ 2 := by rw [hu_mul_w, one_pow, mul_one]
      _ = (u : ℤ_[p]) ^ 2 * (d₁ * w ^ 2) := by ring
      _ = (u : ℤ_[p]) ^ 2 * Dp := congrArg ((u : ℤ_[p]) ^ 2 * ·) hw_eq
  have hd_p : (d₁ : ℚ_[p]) = ((u : ℤ_[p]) : ℚ_[p]) ^ 2 * (Dp : ℚ_[p]) := by
    simpa using congrArg (fun a : ℤ_[p] ↦ (a : ℚ_[p])) hu_eq
  have hu_p : ((u : ℤ_[p]) : ℚ_[p]) ≠ 0 :=
    padicInt_coe_ne_zero_of_toZMod_ne_zero (padicInt_isUnit_iff_toZMod_ne_zero.mp u.isUnit)
  let bc : (E.twistCurve Dq).toAffine.Point →+ ((E.twistCurve Dq) ⁄ ℚ_[p]).toAffine.Point :=
    WeierstrassCurve.Affine.Point.baseChange (W' := E.twistCurve Dq) ℚ ℚ_[p]
  let f : ((E.twistCurve Dq) ⁄ ℚ_[p]).toAffine.Point ≃ₜ+ ((E.twistCurve d₁) ⁄ ℚ_[p]).toAffine.Point :=
    (twistCurveBaseChangeContinuousAddEquiv E (p := p) Dq).trans
      ((twistPointContinuousAddEquiv E (p := p) hDp_ne hd_p hu_p).trans
        (pointContinuousAddEquivOfEq (twistCurve_baseChange_padicInt_eq E d₁).symm))
  let c' : HyperellipticAffinePoint (Crv.g.map (Int.castRingHom ℚ)) Dq :=
    ⟨(s : ℚ), 1, by rw [one_pow, mul_one, eval_map_intCast]⟩
  let P_rat : (E.twistCurve Dq).toAffine.Point := evalPointRat ϕ hp hD0 c'
  let lam : ℚ_[p]ˣ := Units.mk0 (w : ℚ_[p]) (padicInt_coe_ne_zero_of_toZMod_ne_zero (hw_z.symm ▸ hw₀))
  let lam₀ : (ZMod p)ˣ := Units.mk0 pt₀.w hw₀
  have hD_scale : (Dp : ℚ_[p]) = (d₁ : ℚ_[p]) * (lam : ℚ_[p]) ^ 2 := by
    simpa [lam, Dp] using (congrArg (fun a : ℤ_[p] ↦ (a : ℚ_[p])) hw_eq).symm
  have hD_zmod_scale : Dp.toZMod = d₀ * (lam₀ : ZMod p) ^ 2 := by
    have := congrArg PadicInt.toZMod hw_eq; rw [map_mul, map_pow, hd₁_zmod, hw_z] at this; exact this.symm
  let ptQp : HyperellipticAffinePoint (Crv.g.map (Int.castRingHom ℚ_[p])) (d₁ : ℚ_[p]) :=
    ⟨(s : ℚ_[p]), (w : ℚ_[p]), by simpa [Dp, eval_map_intCast] using congrArg (fun a : ℤ_[p] ↦ (a : ℚ_[p])) hw_eq⟩
  let Q₁ : ((E.twistCurve d₁) ⁄ ℚ_[p]).toAffine.Point :=
    AddEquiv.cast (M := fun V : WeierstrassCurve ℚ_[p] ↦ V.toAffine.Point)
      (twistCurve_baseChange_padicInt_eq E d₁).symm
      (evalPointPadic ϕ hp hd₁_ne ptQp)
  have hcompat := lemma_3_3_morphism_compat ϕ hp hd₀ d₁ hd₁_zmod pt₀ hw₀ s hs w hw_z hw_eq
  have hf_P : f (bc P_rat) = Q₁ := by
    have hu_val : ((u : ℤ_[p]) : ℚ_[p]) = ((lam⁻¹ : ℚ_[p]ˣ) : ℚ_[p]) := by
      have hmul1 : ((u : ℤ_[p]) : ℚ_[p]) * (w : ℚ_[p]) = 1 := by
        simpa using congrArg (fun a : ℤ_[p] ↦ (a : ℚ_[p])) hu_mul_w
      rw [show ((lam⁻¹ : ℚ_[p]ˣ) : ℚ_[p]) = (w : ℚ_[p])⁻¹ by simp [lam, Units.val_inv_eq_inv_val]]
      exact eq_inv_of_mul_eq_one_left hmul1
    have hrat_eq := twistCurve_baseChange_rat_eq_padic E Dq (Dp : ℚ_[p]) (by simp [Dq, Dp])
    let Pₚ := AddEquiv.cast (M := fun V : WeierstrassCurve ℚ_[p] ↦ V.toAffine.Point) hrat_eq (bc P_rat)
    have : (E.twistCurve ((d₁ : ℚ_[p]) * (lam : ℚ_[p]) ^ 2)).IsElliptic :=
      isElliptic_twist_of_isElliptic E (mul_ne_zero hd₁_ne (pow_ne_zero 2 lam.ne_zero))
    have : (E.twistCurve (Dq : ℚ_[p])).IsElliptic := isElliptic_twist_of_isElliptic E (Rat.cast_ne_zero.mpr hD0)
    have htw := addEquiv_cast_twistScale_eq_twistPointAddEquiv (E := E) hd₁_ne hDp_ne lam hD_scale Pₚ
    have hDq_eq : (Dq : ℚ_[p]) = (Dp : ℚ_[p]) := by simp [Dq, Dp]
    have hbc_cast : AddEquiv.cast (M := fun V : WeierstrassCurve ℚ_[p] ↦ V.toAffine.Point)
          (congrArg E.twistCurve hDq_eq) ((twistCurveBaseChangeContinuousAddEquiv E (p := p) Dq) (bc P_rat)) = Pₚ := by
      rw [show (twistCurveBaseChangeContinuousAddEquiv E (p := p) Dq) (bc P_rat) =
          AddEquiv.cast (M := fun V : WeierstrassCurve ℚ_[p] ↦ V.toAffine.Point)
            (E.twistCurve_baseChange ℚ ℚ_[p] Dq) (bc P_rat) from rfl, addEquiv_cast_trans]
    have hstep1 : twistPointAddEquiv E hDp_ne hd_p hu_p
          ((twistCurveBaseChangeContinuousAddEquiv E (p := p) Dq) (bc P_rat)) =
        twistPointAddEquiv E hDp_ne (by rw [hD_scale, Units.val_inv_eq_inv_val]; field_simp [lam.ne_zero])
          (lam⁻¹ : ℚ_[p]ˣ).ne_zero Pₚ := by
      have hp_inv := addEquiv_cast_twistPointAddEquiv (E := E) hDp_ne rfl hu_p (lam⁻¹ : ℚ_[p]ˣ).ne_zero
        hu_val hd_p (by rw [hD_scale, Units.val_inv_eq_inv_val]; field_simp [lam.ne_zero]) Pₚ
      change _ = twistPointAddEquiv E hDp_ne _ _ Pₚ
      rw [← hp_inv, addEquiv_cast_irrel _ rfl, ← hbc_cast]
      exact (twistPointAddEquiv_cast_domain (E := E) (Rat.cast_ne_zero.mpr hD0) hDp_ne hDq_eq hu_p
        (by simpa [hDq_eq] using hd_p) hd_p _).symm
    change pointContinuousAddEquivOfEq (twistCurve_baseChange_padicInt_eq E d₁).symm
        (twistPointAddEquiv E hDp_ne hd_p hu_p ((twistCurveBaseChangeContinuousAddEquiv E (p := p) Dq) (bc P_rat))) = Q₁
    rw [pointContinuousAddEquivOfEq_apply, hstep1, ← htw]
    exact hcompat.1
  let H_d1 : AddSubgroup ((E.twistCurve d₁) ⁄ ℚ_[p]).toAffine.Point :=
    H_rat.map (f.toAddEquiv.toAddMonoidHom.comp bc)
  let π₁ : (E.twistCurve d₀).toAffine.Point ≃+ ((E.twistCurve d₁).map PadicInt.toZMod).toAffine.Point :=
    (AddEquiv.cast (M := fun V : WeierstrassCurve (ZMod p) ↦ V.toAffine.Point)
      (congrArg E.twistCurve hd₁_zmod.symm)).trans
      (AddEquiv.cast (M := fun V : WeierstrassCurve (ZMod p) ↦ V.toAffine.Point)
        (twistCurve_map_toZMod_eq E d₁).symm)
  have hred_comm : ∀ R : ((E.twistCurve Dq) ⁄ ℚ_[p]).toAffine.Point,
      let R_Dp : ((E.twistCurve Dp) ⁄ ℚ_[p]).toAffine.Point :=
        AddEquiv.cast (M := fun V : WeierstrassCurve ℚ_[p] ↦ V.toAffine.Point)
          (twistCurve_baseChange_padicInt_eq E Dp).symm
          (AddEquiv.cast (M := fun V : WeierstrassCurve ℚ_[p] ↦ V.toAffine.Point)
            (E.twistCurve_baseChange ℚ ℚ_[p] Dq |>.trans
              (twistCurve_rat_baseChange_eq_padicInt E (D := Dq) (d₁ := Dp) (by simp [Dq, Dp])) |>.trans
                (twistCurve_baseChange_padicInt_eq E Dp)) R)
      π₁.symm (padicReductionHom (E.twistCurve d₁) (f R)) =
        (twistScaleEllipticPoint E d₀ lam₀)
          (AddEquiv.cast (M := fun V : WeierstrassCurve (ZMod p) ↦ V.toAffine.Point)
            (congrArg E.twistCurve hD_zmod_scale)
            (AddEquiv.cast (M := fun V : WeierstrassCurve (ZMod p) ↦ V.toAffine.Point)
              (twistCurve_map_toZMod_eq E Dp)
              (padicReductionHom (E.twistCurve Dp) R_Dp))) := by
    intro R R_Dp
    have hred_u := padicReductionHom_twistPointAddEquiv_unit hp.elliptic_good hd₁_neZ hDp_neZ u hu_eq R_Dp
    have hf_eq : f R = AddEquiv.cast (M := fun V : WeierstrassCurve ℚ_[p] ↦ V.toAffine.Point)
        (twistCurve_baseChange_padicInt_eq E d₁).symm
        (twistPointAddEquiv E hDp_ne hd_p hu_p
          (AddEquiv.cast (M := fun V : WeierstrassCurve ℚ_[p] ↦ V.toAffine.Point)
            (twistCurve_baseChange_padicInt_eq E Dp) R_Dp)) := by
      change pointContinuousAddEquivOfEq (twistCurve_baseChange_padicInt_eq E d₁).symm
          (twistPointAddEquiv E hDp_ne hd_p hu_p
            (AddEquiv.cast (M := fun V : WeierstrassCurve ℚ_[p] ↦ V.toAffine.Point)
              (E.twistCurve_baseChange ℚ ℚ_[p] Dq) R)) = _
      rw [pointContinuousAddEquivOfEq_apply]
      congr 1
    rw [hf_eq]
    change AddEquiv.cast (M := fun V : WeierstrassCurve (ZMod p) ↦ V.toAffine.Point)
        (congrArg E.twistCurve hd₁_zmod)
        (AddEquiv.cast (M := fun V : WeierstrassCurve (ZMod p) ↦ V.toAffine.Point)
          (twistCurve_map_toZMod_eq E d₁) _) = _
    refine (congrArg (AddEquiv.cast (M := fun V : WeierstrassCurve (ZMod p) ↦ V.toAffine.Point)
      (congrArg E.twistCurve hd₁_zmod)) hred_u).trans ?_
    have : (E.twistCurve (d₀ * (lam₀ : ZMod p) ^ 2)).IsElliptic :=
      isElliptic_twist_of_isElliptic E (mul_ne_zero hd₀ (pow_ne_zero 2 lam₀.ne_zero))
    have hu₀_val : ((Units.map PadicInt.toZMod.toMonoidHom u : (ZMod p)ˣ) : ZMod p) =
        (lam₀⁻¹ : (ZMod p)ˣ) := by
      have hmulZ := congrArg PadicInt.toZMod hu_mul_w
      rw [map_mul, hw_z, map_one] at hmulZ
      change (u : ℤ_[p]).toZMod = (lam₀⁻¹ : (ZMod p)ˣ).val
      rw [Units.val_inv_eq_inv_val]
      exact eq_inv_of_mul_eq_one_left hmulZ
    rw [addEquiv_cast_twistScale_eq_twistPointAddEquiv (E := E) hd₀ hDp_neZ lam₀ hD_zmod_scale]
    exact addEquiv_cast_twistPointAddEquiv (E := E) hDp_neZ hd₁_zmod _ _ hu₀_val _
      (by rw [hD_zmod_scale, Units.val_inv_eq_inv_val]; field_simp [lam₀.ne_zero]) _
  have hred_d1 : AddSubgroup.zmultiples (padicReductionHom (E.twistCurve d₁) Q₁) ⊔
      H_d1.map (padicReductionHom (E.twistCurve d₁)) = ⊤ := by
    have hmapped : (AddSubgroup.zmultiples (padicReductionHom (E.twistCurve d₁) Q₁) ⊔
        H_d1.map (padicReductionHom (E.twistCurve d₁))).map π₁.symm.toAddMonoidHom = ⊤ := by
      rw [AddSubgroup.map_sup, AddSubgroup.zmultiples_eq_closure, AddMonoidHom.map_closure,
        Set.image_singleton, ← AddSubgroup.zmultiples_eq_closure, AddSubgroup.map_map]
      have hP_img : π₁.symm.toAddMonoidHom (padicReductionHom (E.twistCurve d₁) Q₁) =
          evalPointZMod ϕ hp hd₀ pt₀ := by
        change π₁.symm (padicReductionHom (E.twistCurve d₁) Q₁) = evalPointZMod ϕ hp hd₀ pt₀
        rw [← hf_P]; exact (hred_comm (bc P_rat)).trans hcompat.2
      let ψ_Dp := (twistCurveBaseChangeContinuousAddEquiv E (p := p) Dq).toAddEquiv.trans
        (AddEquiv.cast (M := fun V : WeierstrassCurve ℚ_[p] ↦ V.toAffine.Point)
          (twistCurve_rat_baseChange_eq_padicInt E (D := Dq) (d₁ := Dp) (by simp [Dq, Dp])))
      let φ_d0 : (E.twistCurve Dq).toAffine.Point →+ (E.twistCurve d₀).toAffine.Point :=
        (twistScaleEllipticPoint E d₀ lam₀).toAddMonoidHom.comp
          ((AddEquiv.cast (M := fun V : WeierstrassCurve (ZMod p) ↦ V.toAffine.Point)
              (congrArg E.twistCurve hD_zmod_scale)).toAddMonoidHom.comp
            ((AddEquiv.cast (M := fun V : WeierstrassCurve (ZMod p) ↦ V.toAffine.Point)
                (twistCurve_map_toZMod_eq E Dp)).toAddMonoidHom.comp
              ((padicReductionHom (E.twistCurve Dp)).comp (ψ_Dp.toAddMonoidHom.comp bc))))
      have hH_img : H_d1.map (π₁.symm.toAddMonoidHom.comp (padicReductionHom (E.twistCurve d₁))) =
          H_rat.map φ_d0 := by
        dsimp only [H_d1]; rw [AddSubgroup.map_map]; congr 1; ext R
        change π₁.symm (padicReductionHom (E.twistCurve d₁) (f (bc R))) = φ_d0 R
        rw [hred_comm (bc R)]
        dsimp only [φ_d0, AddMonoidHom.coe_comp, Function.comp_apply, AddEquiv.coe_toAddMonoidHom,
          ψ_Dp, twistCurveBaseChangeContinuousAddEquiv, twistCurveBaseChangeAddEquiv]
        congr 5
      rw [hP_img, hH_img]; convert hred_surj
    refine eq_top_iff.mpr fun x _ ↦ ?_
    have hx : π₁.symm x ∈ (⊤ : AddSubgroup _) := trivial
    rw [← hmapped, AddSubgroup.mem_map] at hx
    rcases hx with ⟨y, hy, hyx⟩
    exact (π₁.symm.injective hyx) ▸ hy
  obtain ⟨hNP_mem, hNP_gen⟩ := hNP_dense
  have hdense_d1 := dense_of_nsmul_ker_dense_and_reduction_sup (E.twistCurve d₁) hNP_mem hNP_gen H_d1 hred_d1
  have hsub : ((AddSubgroup.zmultiples Q₁ ⊔ H_d1 :
      AddSubgroup ((E.twistCurve d₁) ⁄ ℚ_[p]).toAffine.Point) : Set _) ⊆ f '' Set.range bc := by
    rintro x hx
    rcases AddSubgroup.mem_sup.mp hx with ⟨a, ha, b, hb, rfl⟩
    obtain ⟨n, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp ha
    obtain ⟨Q, _, rfl⟩ := AddSubgroup.mem_map.mp hb
    refine ⟨bc (n • P_rat + Q), ⟨n • P_rat + Q, rfl⟩, ?_⟩
    rw [map_add, map_zsmul, map_add, map_zsmul, hf_P]; rfl
  change Dense (Set.range bc)
  rw [show Set.range bc = f.symm '' (f '' Set.range bc) by ext x; simp]
  exact f.symm.surjective.denseRange.dense_of_mapsTo f.symm.continuous (hdense_d1.mono hsub)
    (Set.mapsTo_image _ _)

/-- **Lemma 3.3 (single-point cyclic version)**:
if `evalPointZMod ϕ hp hd₀ pt₀` already generates `(E.twistCurve d₀).toAffine.Point`
and `N • Q₁` topologically generates `kerReductionPadic (E.twistCurve d₁)`, then `IsPadicDenseTwist`. -/
theorem lemma_3_3_single {N : ℕ}
    (hNP_dense :
      haveI : (E.twistCurve (d₁ : ℚ_[p])).IsElliptic :=
        isElliptic_twist_of_isElliptic E (padicInt_coe_ne_zero_of_toZMod_ne_zero (hd₁_zmod.symm ▸ hd₀))
      haveI : ((E.twistCurve d₁).map PadicInt.toZMod).IsElliptic := by
        rw [twistCurve_map_toZMod_eq]
        exact E.isElliptic_twist_zmod hp.elliptic_good (hd₁_zmod.symm ▸ hd₀)
      let ptQp : HyperellipticAffinePoint (Crv.g.map (Int.castRingHom ℚ_[p])) (d₁ : ℚ_[p]) :=
        ⟨(s : ℚ_[p]), (w : ℚ_[p]), by
          have h1 := congrArg (fun a : ℤ_[p] ↦ (a : ℚ_[p])) hw_eq
          rw [eval_map_intCast]
          simpa using h1⟩
      let Q₁ : ((E.twistCurve d₁) ⁄ ℚ_[p]).toAffine.Point :=
        AddEquiv.cast (M := fun V : WeierstrassCurve ℚ_[p] ↦ V.toAffine.Point)
          (twistCurve_baseChange_padicInt_eq E d₁).symm
          (evalPointPadic ϕ hp (padicInt_coe_ne_zero_of_toZMod_ne_zero (hd₁_zmod.symm ▸ hd₀)) ptQp)
      ∃ hNP_mem : N • Q₁ ∈ kerReductionPadic (E.twistCurve d₁),
        Dense (Set.range (fun n : ℤ ↦ n • (⟨N • Q₁, hNP_mem⟩ : kerReductionPadic (E.twistCurve d₁)))))
    (hcyc :
      haveI : (E.toWeierstrassCurve (ZMod p)).IsElliptic := E.isElliptic_zmod hp.elliptic_good
      haveI : (E.twistCurve d₀).IsElliptic := isElliptic_twist_of_isElliptic E hd₀
      AddSubgroup.zmultiples (evalPointZMod ϕ hp hd₀ pt₀) = ⊤) :
    IsPadicDenseTwist E p ((Crv.g.eval s : ℤ) : ℚ) := by
  have hD0 : ((Crv.g.eval s : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr
    (lemma_3_3_point hp.elliptic_good hd₀ d₁ hd₁_zmod pt₀ hw₀ s hs).1
  have : (E.twistCurve ((Crv.g.eval s : ℤ) : ℚ)).IsElliptic := isElliptic_twist_of_isElliptic E hD0
  refine lemma_3_3_with_subgroup ϕ hp hd₀ d₁ hd₁_zmod pt₀ hw₀ s hs w hw_z hw_eq hNP_dense ⊥ ?_
  simpa [AddSubgroup.map_bot, sup_bot_eq] using hcyc

end Lemma33PointCompat

end Lemma33Section

/-! ### Unramified Locus of `ϕ : C_{d₀} → E_{d₀}` over `𝔽_p` -/

section UnramifiedAtSection

private lemma ramificationIdx_eq_one_iff_ord_eq_one_of_unif {K W F : Type*} [Field K] [Field W] [Field F]
    [Algebra K W] [Algebra K F] [Algebra W F] [IsScalarTower K W F] [FiniteDimensional W F]
    (P : Place K F) (u : W) (hu1 : (P.restrict K W).ord u = 1) :
    Place.ramificationIdx W P = 1 ↔ P.ord (algebraMap W F u) = 1 := by
  rw [Place.ord_algebraMap_restrict K W P u, hu1, mul_one, ← Nat.cast_one (R := ℤ), Nat.cast_inj]

section UnramifiedPlaceOrd

variable {Crv : HyperellipticCurveData} {p : ℕ} [Fact p.Prime] (hp_c : Crv.HasGoodReductionAt p)
  {d₀ : ZMod p} (hd₀ : d₀ ≠ 0)
  [Fact (Irreducible (twistCurvePoly (ZMod p) (Crv.g.map (Int.castRingHom (ZMod p))) d₀))]
  (pt : HyperellipticAffinePoint (Crv.g.map (Int.castRingHom (ZMod p))) d₀)
  (hw₀ : pt.w ≠ 0)
include hw₀

private lemma placeOfAffinePoint_ord_algebraMap_poly {f : Polynomial (ZMod p)} :
    have hdeg : 0 < (Crv.g.map (Int.castRingHom (ZMod p))).natDegree := crv_deg_pos_zmod hp_c
    let P := (placeOfAffinePoint hp_c.two_ne_zero Crv hp_c.2.2.2 hdeg hd₀ pt).1
    P.ord (algebraMap (RatFunc (ZMod p)) _ (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) f)) =
      (multiplicity (X - C pt.t) f : ℤ) := by
  intro hdeg P
  have : FiniteDimensional (RatFunc (ZMod p))
      (HyperellipticField (ZMod p) (Crv.g.map (Int.castRingHom (ZMod p))) d₀) :=
    HyperellipticField.finiteDimensional_ratFunc
  have : Algebra.IsIntegral (RatFunc (ZMod p))
      (HyperellipticField (ZMod p) (Crv.g.map (Int.castRingHom (ZMod p))) d₀) :=
    Algebra.IsIntegral.of_finite (RatFunc (ZMod p)) _
  rw [Place.ord_algebraMap_restrict (ZMod p) (RatFunc (ZMod p)) P,
    ramificationIdx_placeOfAffinePoint_of_w_ne_zero hp_c.two_ne_zero Crv
      hp_c.2.2.2 hdeg hd₀ pt hw₀,
    placeOfAffinePoint_restrict hp_c.two_ne_zero Crv hp_c.2.2.2 hdeg hd₀ pt,
    Place.ord_adicOfIrreducible_algebraMap]
  simp

private lemma placeOfAffinePoint_ord_genW_eq_zero :
    have hdeg : 0 < (Crv.g.map (Int.castRingHom (ZMod p))).natDegree := crv_deg_pos_zmod hp_c
    let P := (placeOfAffinePoint hp_c.two_ne_zero Crv hp_c.2.2.2 hdeg hd₀ pt).1
    P.ord (HyperellipticField.genW (ZMod p) (Crv.g.map (Int.castRingHom (ZMod p))) d₀) = 0 := by
  intro hdeg P
  let gZ := Crv.g.map (Int.castRingHom (ZMod p))
  have : FiniteDimensional (RatFunc (ZMod p)) (HyperellipticField (ZMod p) gZ d₀) :=
    HyperellipticField.finiteDimensional_ratFunc
  have : Algebra.IsIntegral (RatFunc (ZMod p)) (HyperellipticField (ZMod p) gZ d₀) :=
    Algebra.IsIntegral.of_finite (RatFunc (ZMod p)) _
  have h2w : (2 : ℤ) * P.ord (HyperellipticField.genW (ZMod p) gZ d₀) =
      P.ord (HyperellipticField.genW (ZMod p) gZ d₀ ^ 2) := by rw [P.ord_pow]; ring
  rw [HyperellipticField.genW_sq_eq_C_mul, Place.ord_algebraMap_restrict (ZMod p) (RatFunc (ZMod p)) P,
    ramificationIdx_placeOfAffinePoint_of_w_ne_zero hp_c.two_ne_zero Crv hp_c.2.2.2 hdeg hd₀ pt hw₀,
    placeOfAffinePoint_restrict hp_c.two_ne_zero Crv hp_c.2.2.2 hdeg hd₀ pt,
    Place.ord_adicOfIrreducible_algebraMap] at h2w
  have hndvd : ¬ (X - C pt.t ∣ C d₀ * gZ) := fun hdvd ↦ by
    have hev := Polynomial.dvd_iff_isRoot.mp hdvd
    rw [Polynomial.IsRoot.def, Polynomial.eval_mul, Polynomial.eval_C, ← pt.eq] at hev
    exact mul_ne_zero hd₀ (mul_ne_zero hd₀ (pow_ne_zero 2 hw₀)) hev
  rw [multiplicity_eq_zero_of_not_dvd hndvd] at h2w
  simp only [Nat.cast_zero, mul_zero] at h2w
  dsimp only [gZ] at h2w; omega

private lemma ord_poly_div_eq_one_iff
    {N D : Polynomial (ZMod p)} (hN : N ≠ 0) (hNr : N.eval pt.t = 0)
    (hD : D ≠ 0) (hDr : D.eval pt.t ≠ 0) :
    (placeOfAffinePoint hp_c.two_ne_zero Crv hp_c.2.2.2 (crv_deg_pos_zmod hp_c) hd₀ pt).1.ord
      (algebraMap (RatFunc (ZMod p)) (HyperellipticField (ZMod p) (Crv.g.map (Int.castRingHom (ZMod p))) d₀)
        (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) N) /
       algebraMap (RatFunc (ZMod p)) (HyperellipticField (ZMod p) (Crv.g.map (Int.castRingHom (ZMod p))) d₀)
        (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) D)) = 1 ↔ N.derivative.eval pt.t ≠ 0 := by
  let P := (placeOfAffinePoint hp_c.two_ne_zero Crv hp_c.2.2.2 (crv_deg_pos_zmod hp_c) hd₀ pt).1
  let F := HyperellipticField (ZMod p) (Crv.g.map (Int.castRingHom (ZMod p))) d₀
  let g := algebraMap (RatFunc (ZMod p)) F
  have hN_F : g (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) N) ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap (RatFunc (ZMod p)) F).injective).mpr
      ((map_ne_zero_iff _ (IsFractionRing.injective (ZMod p)[X] (RatFunc (ZMod p)))).mpr hN)
  have hD_F : g (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) D) ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap (RatFunc (ZMod p)) F).injective).mpr
      ((map_ne_zero_iff _ (IsFractionRing.injective (ZMod p)[X] (RatFunc (ZMod p)))).mpr hD)
  have hord_D : P.ord (g (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) D)) = 0 := by
    rw [placeOfAffinePoint_ord_algebraMap_poly hp_c hd₀ pt hw₀,
      multiplicity_eq_zero_of_not_dvd fun hdvd ↦ hDr (Polynomial.dvd_iff_isRoot.mp hdvd)]; rfl
  rw [P.ord_div hN_F hD_F, hord_D, sub_zero,
    placeOfAffinePoint_ord_algebraMap_poly hp_c hd₀ pt hw₀, Nat.cast_eq_one,
    multiplicity_X_sub_C_eq_one_iff pt.t hN hNr]

end UnramifiedPlaceOrd

private lemma place_ofPrime_pointPlace_ord_uniformizer {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    (W : WeierstrassCurve.Affine K) [W.IsElliptic] (ha1 : W.a₁ = 0) (ha2 : W.a₂ = 0) (ha3 : W.a₃ = 0)
    {x₀ y₀ : K} (hns : W.Nonsingular x₀ y₀)
    (hx_ne : W.genericX - algebraMap K W.FunctionField x₀ ≠ 0)
    (hy_ne : W.genericY - algebraMap K W.FunctionField y₀ ≠ 0) :
    let PW := Place.ofPrime K W.FunctionField (CoordinateRing.pointPlace hns.left)
    (y₀ ≠ 0 → PW.ord (W.genericX - algebraMap K W.FunctionField x₀) = 1) ∧
    (y₀ = 0 → PW.ord W.genericY = 1) := by
  intro PW
  let 𝔭 := CoordinateRing.pointPlace hns.left
  let xC : W.CoordinateRing := CoordinateRing.XClass W x₀
  let yC : W.CoordinateRing := CoordinateRing.YClass W (C y₀)
  have hx_alg : algebraMap W.CoordinateRing W.FunctionField xC =
      W.genericX - algebraMap K W.FunctionField x₀ := WeierstrassCurve.Affine.algebraMap_XClass W x₀
  have hy_alg : algebraMap W.CoordinateRing W.FunctionField yC =
      W.genericY - algebraMap K W.FunctionField y₀ := by simp [yC]
  have hge1 : ∀ {z : W.FunctionField} {zC : W.CoordinateRing}, z ≠ 0 →
      algebraMap W.CoordinateRing W.FunctionField zC = z → zC ∈ CoordinateRing.XYIdeal W x₀ (C y₀) →
      1 ≤ PW.ord z := fun {z zC} hz hz_alg hz_mem ↦ by
    have hlt : PW.valuation z < 1 := by
      rw [← hz_alg]
      refine (Place.valuation_ofPrime_algebraMap_lt_one_iff K W.FunctionField 𝔭).mpr ?_
      rwa [CoordinateRing.pointPlace_asIdeal, CoordinateRing.XYIdeal]
    rw [PW.valuation_eq_exp_neg_ord hz, ← WithZero.exp_zero, WithZero.exp_lt_exp] at hlt; omega
  have hx_ge1 := hge1 hx_ne hx_alg (Ideal.subset_span (by simp [xC]))
  have hy_ge1 := hge1 hy_ne hy_alg (Ideal.subset_span (by simp [yC]))
  obtain ⟨a, ha_mem, ha_val⟩ := 𝔭.exists_mem_intValuation_eq_exp_neg_one
    (s := {xC, yC}) (by rw [CoordinateRing.pointPlace_asIdeal, CoordinateRing.XYIdeal])
  have hone : PW.ord (W.genericX - algebraMap K W.FunctionField x₀) = 1 ∨
      PW.ord (W.genericY - algebraMap K W.FunctionField y₀) = 1 := by
    have hval_a : PW.valuation (algebraMap W.CoordinateRing W.FunctionField a) = WithZero.exp (-1) := by
      rw [Place.valuation_ofPrime_algebraMap]; exact ha_val
    have ha0 : algebraMap W.CoordinateRing W.FunctionField a ≠ 0 := by
      rw [← PW.valuation.ne_zero_iff, hval_a]; exact WithZero.exp_ne_zero
    have hord1 : PW.ord (algebraMap W.CoordinateRing W.FunctionField a) = 1 :=
      (PW.ord_eq_iff_valuation_eq_exp_neg ha0).mpr (by simpa using hval_a)
    rcases (by simpa using ha_mem : a = xC ∨ a = yC) with rfl | rfl
    · left; rwa [← hx_alg]
    · right; rwa [← hy_alg]
  have heq_W : W.genericY ^ 2 = W.genericX ^ 3 + algebraMap K W.FunctionField W.a₄ * W.genericX +
      algebraMap K W.FunctionField W.a₆ := by
    have heq := ((W.baseChange W.FunctionField).equation_iff _ _).mp
      (WeierstrassCurve.Affine.equation_genericX_genericY W)
    simp only [WeierstrassCurve.Affine.baseChange_a₁, WeierstrassCurve.Affine.baseChange_a₂,
      WeierstrassCurve.Affine.baseChange_a₃, WeierstrassCurve.Affine.baseChange_a₄,
      WeierstrassCurve.Affine.baseChange_a₆, ha1, ha2, ha3, map_zero, zero_mul, add_zero] at heq
    linear_combination heq
  have heq_pt : y₀ ^ 2 = x₀ ^ 3 + W.a₄ * x₀ + W.a₆ := by
    have heq := (W.equation_iff _ _).mp hns.left
    simp only [ha1, ha2, ha3, zero_mul, add_zero] at heq
    linear_combination heq
  let Q : W.FunctionField := W.genericX ^ 2 + algebraMap K W.FunctionField x₀ * W.genericX +
    algebraMap K W.FunctionField (x₀ ^ 2 + W.a₄)
  have hfactor : (W.genericY - algebraMap K W.FunctionField y₀) *
        (W.genericY + algebraMap K W.FunctionField y₀) =
      (W.genericX - algebraMap K W.FunctionField x₀) * Q := by
    have h1 := congrArg (algebraMap K W.FunctionField) heq_pt
    simp only [map_add, map_mul, map_pow] at h1
    dsimp only [Q]; simp only [map_add, map_pow]; linear_combination heq_W - h1
  have hgx_mem : W.genericX ∈ PW.integers := by
    rw [← sub_zero W.genericX, ← map_zero (algebraMap K W.FunctionField),
      ← WeierstrassCurve.Affine.algebraMap_XClass W 0]
    exact Place.algebraMap_mem_integers_ofPrime K W.FunctionField 𝔭 _
  constructor
  · intro hy0
    have h2y_ne : (2 * y₀ : K) ≠ 0 := mul_ne_zero h2 hy0
    have hadd_sum : W.genericY + algebraMap K W.FunctionField y₀ =
        (W.genericY - algebraMap K W.FunctionField y₀) + algebraMap K W.FunctionField (2 * y₀) := by
      simp only [map_mul, map_ofNat]; ring
    have hord_c0 : PW.ord (algebraMap K W.FunctionField (2 * y₀)) = 0 := PW.ord_algebraMap (2 * y₀)
    have hc_ne : algebraMap K W.FunctionField (2 * y₀) ≠ 0 :=
      (map_ne_zero_iff _ (algebraMap K W.FunctionField).injective).mpr h2y_ne
    have hord_add0 : PW.ord (W.genericY + algebraMap K W.FunctionField y₀) = 0 := by
      rw [hadd_sum, PW.ord_add_eq_min_of_ord_ne hy_ne hc_ne (by rw [hord_c0]; omega), hord_c0]; omega
    have hadd_ne : W.genericY + algebraMap K W.FunctionField y₀ ≠ 0 := fun h0 ↦ by
      have hord_neg : PW.ord (W.genericY - algebraMap K W.FunctionField y₀) = 0 := by
        rw [show W.genericY - algebraMap K W.FunctionField y₀ = -algebraMap K W.FunctionField (2 * y₀) by
          linear_combination h0 - hadd_sum, PW.ord_neg, hord_c0]
      omega
    have hQ_nonneg : 0 ≤ PW.ord Q := PW.mem_integers_iff_ord_nonneg.mp
      (add_mem (add_mem (pow_mem hgx_mem 2) (mul_mem (PW.algebraMap_mem_integers x₀) hgx_mem))
        (PW.algebraMap_mem_integers _))
    have hQ_ne : Q ≠ 0 := fun hQ0 ↦ by rw [hQ0, mul_zero] at hfactor; exact mul_ne_zero hy_ne hadd_ne hfactor
    have hord_eq := congrArg PW.ord hfactor
    rw [PW.ord_mul hy_ne hadd_ne, PW.ord_mul hx_ne hQ_ne, hord_add0, add_zero] at hord_eq
    rcases hone with h | h <;> omega
  · intro hy0
    have hy_eq : W.genericY - algebraMap K W.FunctionField y₀ = W.genericY := by simp [hy0]
    rw [hy_eq] at hy_ne hone hy_ge1 hfactor
    have hsq_factor : W.genericY ^ 2 = (W.genericX - algebraMap K W.FunctionField x₀) * Q := by
      simpa [hy0, sq] using hfactor
    have hQ_split : Q = (W.genericX - algebraMap K W.FunctionField x₀) ^ 2 +
        algebraMap K W.FunctionField (3 * x₀) * (W.genericX - algebraMap K W.FunctionField x₀) +
        algebraMap K W.FunctionField (3 * x₀ ^ 2 + W.a₄) := by
      dsimp only [Q]; simp only [map_add, map_mul, map_pow, map_ofNat]; ring
    have hns_x : 3 * x₀ ^ 2 + W.a₄ ≠ 0 := by
      have hns0 : W.Nonsingular x₀ 0 := by simpa [hy0] using hns
      have hY0 : W.polynomialY.evalEval x₀ 0 = 0 := by rw [WeierstrassCurve.Affine.evalEval_polynomialY, ha1, ha3]; simp
      have hX_ne := hns0.right.resolve_right (not_not.mpr hY0)
      rw [WeierstrassCurve.Affine.evalEval_polynomialX, ha1, ha2] at hX_ne
      intro h0; apply hX_ne; linear_combination -h0
    have hQ_ne : Q ≠ 0 := fun hQ0 ↦ by rw [hQ0, mul_zero] at hsq_factor; exact pow_ne_zero 2 hy_ne hsq_factor
    have hord_const0 : PW.ord (algebraMap K W.FunctionField (3 * x₀ ^ 2 + W.a₄)) = 0 := PW.ord_algebraMap _
    have hconst_ne : algebraMap K W.FunctionField (3 * x₀ ^ 2 + W.a₄) ≠ 0 :=
      (map_ne_zero_iff _ (algebraMap K W.FunctionField).injective).mpr hns_x
    have hord_Q0 : PW.ord Q = 0 := by
      let u := W.genericX - algebraMap K W.FunctionField x₀
      have hfac : u ^ 2 + algebraMap K W.FunctionField (3 * x₀) * u =
          u * (u + algebraMap K W.FunctionField (3 * x₀)) := by ring
      by_cases hu3 : u + algebraMap K W.FunctionField (3 * x₀) = 0
      · rw [hQ_split, hfac, hu3, mul_zero, zero_add, hord_const0]
      · have hu3_int : 0 ≤ PW.ord (u + algebraMap K W.FunctionField (3 * x₀)) :=
          PW.mem_integers_iff_ord_nonneg.mp (add_mem (by dsimp only [u]; rw [← hx_alg]; exact Place.algebraMap_mem_integers_ofPrime K W.FunctionField 𝔭 _)
            (PW.algebraMap_mem_integers _))
        have hge1' : 1 ≤ PW.ord (u ^ 2 + algebraMap K W.FunctionField (3 * x₀) * u) := by
          rw [hfac, PW.ord_mul hx_ne hu3]; omega
        have hne0 : u ^ 2 + algebraMap K W.FunctionField (3 * x₀) * u ≠ 0 := fun h0 ↦ by
          rw [h0, PW.ord_zero] at hge1'; omega
        rw [hQ_split, PW.ord_add_eq_min_of_ord_ne hne0 hconst_ne (by rw [hord_const0]; omega), hord_const0]
        omega
    have hord_eq := congrArg PW.ord hsq_factor
    rw [PW.ord_pow, PW.ord_mul hx_ne hQ_ne, hord_Q0, add_zero] at hord_eq
    rcases hone with h | h <;> omega

private lemma isPrimitive_map_zmod_ne_zero {p : ℕ} [Fact p.Prime]
    {f : Polynomial ℤ} (hf : f.IsPrimitive) {c : ℤ} (hc : (c : ZMod p) ≠ 0) :
    (Polynomial.C c * f).map (Int.castRingHom (ZMod p)) ≠ 0 := by
  intro h0
  have hf_zp : f.map (Int.castRingHom (ZMod p)) = 0 := by
    have h1 : Polynomial.C (c : ZMod p) * f.map (Int.castRingHom (ZMod p)) = 0 := by
      simpa [Polynomial.map_mul, Polynomial.map_C] using h0
    exact (mul_eq_zero.mp h1).resolve_left (Polynomial.C_ne_zero.mpr hc)
  have hdvd : Polynomial.C (p : ℤ) ∣ f := by
    rw [Polynomial.C_dvd_iff_dvd_coeff]; intro i
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simpa using congrArg (fun q : Polynomial (ZMod p) ↦ q.coeff i) hf_zp
  exact (Fact.out : p.Prime).ne_one (Nat.isUnit_iff.mp (Int.ofNat_isUnit.mp
    (Polynomial.isPrimitive_iff_isUnit_of_C_dvd.mp hf (p : ℤ) hdvd)))

private lemma hyperelliptic_genW_ne_zero_zmod (Crv : HyperellipticCurveData) {p : ℕ} [Fact p.Prime]
    (hp : Crv.HasGoodReductionAt p) {d₀ : ZMod p} (hd₀ : d₀ ≠ 0)
    [Fact (Irreducible (twistCurvePoly (ZMod p) (Crv.g.map (Int.castRingHom (ZMod p))) d₀))] :
    HyperellipticField.genW (ZMod p) (Crv.g.map (Int.castRingHom (ZMod p))) d₀ ≠ 0 := by
  intro hg0
  have := congrArg (· ^ 2) hg0
  rw [zero_pow two_ne_zero, HyperellipticField.genW_sq_eq_C_mul] at this
  have hcg : Polynomial.C d₀ * Crv.g.map (Int.castRingHom (ZMod p)) = 0 :=
    (IsFractionRing.injective (ZMod p)[X] (RatFunc (ZMod p)))
      ((algebraMap (RatFunc (ZMod p))
        (HyperellipticField (ZMod p) (Crv.g.map (Int.castRingHom (ZMod p))) d₀)).injective (by simpa using this))
  exact (mul_ne_zero (Polynomial.C_ne_zero.mpr hd₀) hp.2.2.2.ne_zero) hcg

section UnramifiedAtMain

variable {E : EllipticModelℤ} {Crv : HyperellipticCurveData}
  (ϕ : OddMorphismData E Crv.g) {p : ℕ} [Fact p.Prime]

private lemma rRat_eq_normFrac_zmod (hp : ϕ.HasGoodReductionAt p) :
    let R := rNormFrac ϕ
    R.den.map (Int.castRingHom (ZMod p)) ≠ 0 →
    ϕ.rRat (ZMod p) =
      algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (R.num.map (Int.castRingHom (ZMod p))) /
        algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (R.den.map (Int.castRingHom (ZMod p))) := by
  intro R hR_den_ne
  rw [OddMorphismData.rRat]
  have hfrac_Z := congrArg (Polynomial.map (Int.castRingHom (ZMod p))) R.heq
  have hrden_alg : algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (ϕ.rDenK (ZMod p)) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (ZMod p)[X] (RatFunc (ZMod p)))).mpr hp.rDenK_ne_zero_zmod
  have hRden_alg : algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (R.den.map (Int.castRingHom (ZMod p))) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (ZMod p)[X] (RatFunc (ZMod p)))).mpr hR_den_ne
  rw [div_eq_div_iff hrden_alg hRden_alg]
  have h := congrArg (algebraMap (ZMod p)[X] (RatFunc (ZMod p))) hfrac_Z
  rw [OddMorphismData.rNumK, OddMorphismData.rDenK]
  simp only [R, NormalizedFrac.num, NormalizedFrac.den, Polynomial.map_mul, map_mul] at h ⊢; rw [← h]

variable (hp : ϕ.HasGoodReductionAt p) {d₀ : ZMod p} (hd₀ : d₀ ≠ 0)

private lemma pullback_genericX_sub_ne_zero (hp : ϕ.HasGoodReductionAt p) (hd₀ : d₀ ≠ 0)
    [Fact (Irreducible (twistCurvePoly (ZMod p) (Crv.g.map (Int.castRingHom (ZMod p))) d₀))]
    (x₀ : ZMod p) :
    haveI : (E.toWeierstrassCurve (ZMod p)).IsElliptic := E.isElliptic_zmod hp.elliptic_good
    haveI : (E.twistCurve d₀).toAffine.IsElliptic := isElliptic_twist_of_isElliptic E hd₀
    (E.twistCurve d₀).toAffine.genericX - algebraMap (ZMod p) (E.twistCurve d₀).toAffine.FunctionField x₀ ≠ 0 := by
  have : (E.toWeierstrassCurve (ZMod p)).IsElliptic := E.isElliptic_zmod hp.elliptic_good
  have : (E.twistCurve d₀).toAffine.IsElliptic := isElliptic_twist_of_isElliptic E hd₀
  let F := HyperellipticField (ZMod p) (Crv.g.map (Int.castRingHom (ZMod p))) d₀
  let φ := ϕ.pullbackAlgHom (ZMod p) d₀ hp.xDenK_ne_zero_zmod hp.rDenK_ne_zero_zmod
    (ϕ.twistXRat_ne_C_of_xRat_ne_C hd₀ hp.xRat_ne_C_zmod)
  let : Algebra (E.twistCurve d₀).toAffine.FunctionField F := φ.toRingHom.toAlgebra
  have : IsScalarTower (ZMod p) (E.twistCurve d₀).toAffine.FunctionField F :=
    IsScalarTower.of_algebraMap_eq fun x ↦ (φ.commutes x).symm
  intro h0
  have hφ0 := congrArg φ h0
  rw [map_sub, ϕ.pullbackAlgHom_genericX, φ.commutes, map_zero, sub_eq_zero,
    IsScalarTower.algebraMap_apply (ZMod p) (RatFunc (ZMod p)) F] at hφ0
  exact ϕ.twistXRat_ne_C_of_xRat_ne_C hd₀ hp.xRat_ne_C_zmod x₀
    ((algebraMap (RatFunc (ZMod p)) F).injective hφ0)

variable (pt : HyperellipticAffinePoint (Crv.g.map (Int.castRingHom (ZMod p))) d₀)

/-- `ϕ : C_{d₀} → E_{d₀}` is unramified at `pt ∈ C_{d₀}(𝔽_p)` (`pt.w ≠ 0`). -/
def OddMorphismData.IsUnramifiedAt : Prop :=
  let F := HyperellipticField (ZMod p) (Crv.g.map (Int.castRingHom (ZMod p))) d₀
  let W := (E.twistCurve d₀).toAffine
  haveI : (E.toWeierstrassCurve (ZMod p)).IsElliptic := E.isElliptic_zmod hp.elliptic_good
  haveI : W.IsElliptic := isElliptic_twist_of_isElliptic E hd₀
  have hdeg : 0 < (Crv.g.map (Int.castRingHom (ZMod p))).natDegree := by
    change 0 < (Crv.polyK (ZMod p)).natDegree
    rw [hp.curve_good.natDegree_polyK_zmod]; exact Crv.deg_pos
  haveI : Fact (Irreducible (twistCurvePoly (ZMod p) (Crv.g.map (Int.castRingHom (ZMod p))) d₀)) :=
    twistCurvePoly_fact_irred_zmod hp.curve_good hd₀
  let φ := ϕ.pullbackAlgHom (ZMod p) d₀ hp.xDenK_ne_zero_zmod hp.rDenK_ne_zero_zmod
    (ϕ.twistXRat_ne_C_of_xRat_ne_C hd₀ hp.xRat_ne_C_zmod)
  letI : Algebra W.FunctionField F := φ.toRingHom.toAlgebra
  haveI : IsScalarTower (ZMod p) W.FunctionField F :=
    IsScalarTower.of_algebraMap_eq fun x ↦ (φ.commutes x).symm
  haveI : FiniteDimensional W.FunctionField F :=
    finiteDimensional_of_algHom_functionField W HyperellipticField.isFunctionField φ
  Place.ramificationIdx W.FunctionField
    (placeOfAffinePoint hp.curve_good.two_ne_zero Crv hp.curve_good.2.2.2 hdeg hd₀ pt).1 = 1

section UnramifiedAtCases

variable (hw₀ : pt.w ≠ 0)
include hw₀

/-- Unramifiedness of `ϕ : C_{d₀} → E_{d₀}` at `pt = (t₀, w₀)` with `w₀ ≠ 0` in **Case 1**:
`xDen(t₀) ≠ 0` and `(rNormFrac ϕ).num(t₀) ≠ 0` (`y₀ ≠ 0`). -/
theorem isUnramifiedAt_iff_case1
    (hxd : (ϕ.xDenK (ZMod p)).eval pt.t ≠ 0)
    (hrn : ((rNormFrac ϕ).num.map (Int.castRingHom (ZMod p))).eval pt.t ≠ 0) :
    ϕ.IsUnramifiedAt hp hd₀ pt ↔
      (ϕ.xNumK (ZMod p)).derivative.eval pt.t * (ϕ.xDenK (ZMod p)).eval pt.t -
        (ϕ.xNumK (ZMod p)).eval pt.t * (ϕ.xDenK (ZMod p)).derivative.eval pt.t ≠ 0 := by
  let F := HyperellipticField (ZMod p) (Crv.g.map (Int.castRingHom (ZMod p))) d₀
  let W := (E.twistCurve d₀).toAffine
  have : (E.toWeierstrassCurve (ZMod p)).IsElliptic := E.isElliptic_zmod hp.elliptic_good
  have : W.IsElliptic := isElliptic_twist_of_isElliptic E hd₀
  have : Fact (Irreducible (twistCurvePoly (ZMod p) (Crv.g.map (Int.castRingHom (ZMod p))) d₀)) :=
    twistCurvePoly_fact_irred_zmod hp.curve_good hd₀
  let φ := ϕ.pullbackAlgHom (ZMod p) d₀ hp.xDenK_ne_zero_zmod hp.rDenK_ne_zero_zmod
    (ϕ.twistXRat_ne_C_of_xRat_ne_C hd₀ hp.xRat_ne_C_zmod)
  let : Algebra W.FunctionField F := φ.toRingHom.toAlgebra
  have : IsScalarTower (ZMod p) W.FunctionField F :=
    IsScalarTower.of_algebraMap_eq fun x ↦ (φ.commutes x).symm
  have : FiniteDimensional W.FunctionField F :=
    finiteDimensional_of_algHom_functionField W HyperellipticField.isFunctionField φ
  let P := placeOfAffinePoint hp.curve_good.two_ne_zero Crv hp.curve_good.2.2.2
    (crv_deg_pos_zmod hp.curve_good) hd₀ pt
  let R := rNormFrac ϕ
  have hR_den_ev : (R.den.map (Int.castRingHom (ZMod p))).eval pt.t ≠ 0 :=
    (rNormFrac_den_eval_eq_zero_iff ϕ hp (ZMod p) pt.t).not.mpr hxd
  have hR_den_ne : R.den.map (Int.castRingHom (ZMod p)) ≠ 0 := fun h0 ↦ hR_den_ev (by simp [h0])
  obtain ⟨hns, heval⟩ := evalPointZMod_eq_some_of_frac ϕ hp hd₀ R.heq hR_den_ne pt hxd hR_den_ev
  let x₀ := d₀ * ((ϕ.xNumK (ZMod p)).eval pt.t / (ϕ.xDenK (ZMod p)).eval pt.t)
  let y₀ := d₀ ^ 2 * ((R.num.map (Int.castRingHom (ZMod p))).eval pt.t /
      (R.den.map (Int.castRingHom (ZMod p))).eval pt.t) * pt.w
  have hy₀_ne : y₀ ≠ 0 := mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hd₀) (div_ne_zero hrn hR_den_ev)) hw₀
  have hPW_eq : P.1.restrict (ZMod p) W.FunctionField =
      Place.ofPrime (ZMod p) W.FunctionField (CoordinateRing.pointPlace hns.left) := by
    rw [evalPlace_restrict_eq ϕ (ZMod p) d₀ hp.xDenK_ne_zero_zmod hp.rDenK_ne_zero_zmod
      (ϕ.twistXRat_ne_C_of_xRat_ne_C hd₀ hp.xRat_ne_C_zmod) P,
      show evalPlace ϕ (ZMod p) d₀ hp.xDenK_ne_zero_zmod hp.rDenK_ne_zero_zmod
        (ϕ.twistXRat_ne_C_of_xRat_ne_C hd₀ hp.xRat_ne_C_zmod) P = .some x₀ y₀ hns from heval]
    exact coe_pointEquivDegreeOnePlace_some W hns
  have hx_ne := pullback_genericX_sub_ne_zero ϕ hp hd₀ x₀
  have hy_ne : W.genericY - algebraMap (ZMod p) W.FunctionField y₀ ≠ 0 := by
    intro h0
    have hφ0 := congrArg φ h0
    rw [map_sub, ϕ.pullbackAlgHom_genericY, φ.commutes, map_zero, sub_eq_zero] at hφ0
    have hr0 : algebraMap (ZMod p) (RatFunc (ZMod p)) d₀ * ϕ.rRat (ZMod p) = 0 := by
      by_contra hne
      exact (hyperelliptic_genW_not_mem_range_ratFunc (K := ZMod p)
          (gK := Crv.g.map (Int.castRingHom (ZMod p))) (d := d₀))
        ⟨(algebraMap (ZMod p) (RatFunc (ZMod p)) d₀ * ϕ.rRat (ZMod p))⁻¹ *
            algebraMap (ZMod p) (RatFunc (ZMod p)) y₀, by
          rw [map_mul, map_inv₀, ← IsScalarTower.algebraMap_apply (ZMod p) (RatFunc (ZMod p)) F, ← hφ0]
          have hneF : algebraMap (RatFunc (ZMod p)) F
              (algebraMap (ZMod p) (RatFunc (ZMod p)) d₀ * ϕ.rRat (ZMod p)) ≠ 0 :=
            (map_ne_zero_iff _ (algebraMap (RatFunc (ZMod p)) F).injective).mpr hne
          dsimp only [F] at hneF ⊢; field_simp [hneF]⟩
    rw [hr0, map_zero, zero_mul, IsScalarTower.algebraMap_apply (ZMod p) (RatFunc (ZMod p)) F] at hφ0
    exact hy₀_ne ((map_eq_zero_iff _ (algebraMap (ZMod p) F).injective).mp hφ0.symm)
  have hunif : (P.1.restrict (ZMod p) W.FunctionField).ord
      (W.genericX - algebraMap (ZMod p) W.FunctionField x₀) = 1 := by
    rw [hPW_eq]; exact (place_ofPrime_pointPlace_ord_uniformizer hp.curve_good.two_ne_zero W rfl rfl rfl hns hx_ne hy_ne).1 hy₀_ne
  change Place.ramificationIdx W.FunctionField P.1 = 1 ↔ _
  rw [ramificationIdx_eq_one_iff_ord_eq_one_of_unif P.1 _ hunif]
  let H : Polynomial (ZMod p) :=
    C ((ϕ.xDenK (ZMod p)).eval pt.t) * ϕ.xNumK (ZMod p) - C ((ϕ.xNumK (ZMod p)).eval pt.t) * ϕ.xDenK (ZMod p)
  have hH_ne : H ≠ 0 := fun h0 ↦ hp.xRat_ne_C_zmod ((ϕ.xNumK (ZMod p)).eval pt.t / (ϕ.xDenK (ZMod p)).eval pt.t) (by
    have hxden_alg : algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (ϕ.xDenK (ZMod p)) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective (ZMod p)[X] (RatFunc (ZMod p)))).mpr hp.xDenK_ne_zero_zmod
    have hcden_alg : algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (C ((ϕ.xDenK (ZMod p)).eval pt.t)) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective (ZMod p)[X] (RatFunc (ZMod p)))).mpr (Polynomial.C_ne_zero.mpr hxd)
    rw [OddMorphismData.xRat, ← RatFunc.algebraMap_eq_C,
      show algebraMap (ZMod p) (RatFunc (ZMod p)) ((ϕ.xNumK (ZMod p)).eval pt.t / (ϕ.xDenK (ZMod p)).eval pt.t) =
        algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (C ((ϕ.xNumK (ZMod p)).eval pt.t)) /
          algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (C ((ϕ.xDenK (ZMod p)).eval pt.t)) by
        rw [RatFunc.algebraMap_C, RatFunc.algebraMap_C, map_div₀, RatFunc.algebraMap_eq_C],
      div_eq_div_iff hxden_alg hcden_alg]
    have h0' := congrArg (algebraMap (ZMod p)[X] (RatFunc (ZMod p))) h0
    simp only [H, map_sub, map_mul, map_zero] at h0'; linear_combination h0')
  have hφ_eq : algebraMap W.FunctionField F (W.genericX - algebraMap (ZMod p) W.FunctionField x₀) =
      algebraMap (ZMod p) F (d₀ / (ϕ.xDenK (ZMod p)).eval pt.t) *
        (algebraMap (RatFunc (ZMod p)) F (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) H) /
          algebraMap (RatFunc (ZMod p)) F (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (ϕ.xDenK (ZMod p)))) := by
    let f : ZMod p →+* F := algebraMap (ZMod p) F
    let g : RatFunc (ZMod p) →+* F := algebraMap (RatFunc (ZMod p)) F
    have hgf : ∀ a : ZMod p, g (algebraMap (ZMod p) (RatFunc (ZMod p)) a) = f a := fun a ↦
      (IsScalarTower.algebraMap_apply (ZMod p) (RatFunc (ZMod p)) F a).symm
    change φ (W.genericX - algebraMap (ZMod p) W.FunctionField x₀) = _
    rw [map_sub, ϕ.pullbackAlgHom_genericX, φ.commutes, OddMorphismData.twistXRat, OddMorphismData.xRat]
    change g (algebraMap (ZMod p) (RatFunc (ZMod p)) d₀ *
        (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (ϕ.xNumK (ZMod p)) /
          algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (ϕ.xDenK (ZMod p)))) - f x₀ = _
    have hxden_F : g (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (ϕ.xDenK (ZMod p))) ≠ 0 :=
      (map_ne_zero_iff g (algebraMap (RatFunc (ZMod p)) F).injective).mpr
        ((map_ne_zero_iff _ (IsFractionRing.injective (ZMod p)[X] (RatFunc (ZMod p)))).mpr hp.xDenK_ne_zero_zmod)
    have hxd_F : f ((ϕ.xDenK (ZMod p)).eval pt.t) ≠ 0 :=
      (map_ne_zero_iff f (algebraMap (ZMod p) F).injective).mpr hxd
    simp only [H, map_sub, map_mul, map_div₀, RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C, x₀]
    dsimp only [f, g] at hxden_F hxd_F ⊢
    simp only [← IsScalarTower.algebraMap_apply (ZMod p) (RatFunc (ZMod p)) F]
    field_simp [hxden_F, hxd_F]
  have hc_F : algebraMap (ZMod p) F (d₀ / (ϕ.xDenK (ZMod p)).eval pt.t) ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap (ZMod p) F).injective).mpr (div_ne_zero hd₀ hxd)
  have hdiv_F : algebraMap (RatFunc (ZMod p)) F (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) H) /
      algebraMap (RatFunc (ZMod p)) F (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (ϕ.xDenK (ZMod p))) ≠ 0 :=
    div_ne_zero
      ((map_ne_zero_iff _ (algebraMap (RatFunc (ZMod p)) F).injective).mpr
        ((map_ne_zero_iff _ (IsFractionRing.injective (ZMod p)[X] (RatFunc (ZMod p)))).mpr hH_ne))
      ((map_ne_zero_iff _ (algebraMap (RatFunc (ZMod p)) F).injective).mpr
        ((map_ne_zero_iff _ (IsFractionRing.injective (ZMod p)[X] (RatFunc (ZMod p)))).mpr hp.xDenK_ne_zero_zmod))
  rw [hφ_eq, P.1.ord_mul hc_F hdiv_F, P.1.ord_algebraMap, zero_add,
    ord_poly_div_eq_one_iff hp.curve_good hd₀ pt hw₀ hH_ne (by simp [H]; ring) hp.xDenK_ne_zero_zmod hxd]
  have hderiv_H : H.derivative.eval pt.t =
      (ϕ.xNumK (ZMod p)).derivative.eval pt.t * (ϕ.xDenK (ZMod p)).eval pt.t -
        (ϕ.xNumK (ZMod p)).eval pt.t * (ϕ.xDenK (ZMod p)).derivative.eval pt.t := by
    simp [H, Polynomial.derivative_sub, Polynomial.derivative_mul]; ring
  rw [hderiv_H]

/-- Unramifiedness of `ϕ : C_{d₀} → E_{d₀}` at `pt = (t₀, w₀)` with `w₀ ≠ 0` in **Case 2**:
`xDen(t₀) ≠ 0` and `(rNormFrac ϕ).num(t₀) = 0` (`y₀ = 0`). -/
theorem isUnramifiedAt_iff_case2
    (hxd : (ϕ.xDenK (ZMod p)).eval pt.t ≠ 0)
    (hrn : ((rNormFrac ϕ).num.map (Int.castRingHom (ZMod p))).eval pt.t = 0) :
    ϕ.IsUnramifiedAt hp hd₀ pt ↔
      ((rNormFrac ϕ).num.map (Int.castRingHom (ZMod p))).derivative.eval pt.t ≠ 0 := by
  let F := HyperellipticField (ZMod p) (Crv.g.map (Int.castRingHom (ZMod p))) d₀
  let W := (E.twistCurve d₀).toAffine
  have : (E.toWeierstrassCurve (ZMod p)).IsElliptic := E.isElliptic_zmod hp.elliptic_good
  have : W.IsElliptic := isElliptic_twist_of_isElliptic E hd₀
  have : Fact (Irreducible (twistCurvePoly (ZMod p) (Crv.g.map (Int.castRingHom (ZMod p))) d₀)) :=
    twistCurvePoly_fact_irred_zmod hp.curve_good hd₀
  let φ := ϕ.pullbackAlgHom (ZMod p) d₀ hp.xDenK_ne_zero_zmod hp.rDenK_ne_zero_zmod
    (ϕ.twistXRat_ne_C_of_xRat_ne_C hd₀ hp.xRat_ne_C_zmod)
  let : Algebra W.FunctionField F := φ.toRingHom.toAlgebra
  have : IsScalarTower (ZMod p) W.FunctionField F :=
    IsScalarTower.of_algebraMap_eq fun x ↦ (φ.commutes x).symm
  have : FiniteDimensional W.FunctionField F :=
    finiteDimensional_of_algHom_functionField W HyperellipticField.isFunctionField φ
  let P := placeOfAffinePoint hp.curve_good.two_ne_zero Crv hp.curve_good.2.2.2
    (crv_deg_pos_zmod hp.curve_good) hd₀ pt
  let R := rNormFrac ϕ
  have hR_den_ev : (R.den.map (Int.castRingHom (ZMod p))).eval pt.t ≠ 0 :=
    (rNormFrac_den_eval_eq_zero_iff ϕ hp (ZMod p) pt.t).not.mpr hxd
  have hR_den_ne : R.den.map (Int.castRingHom (ZMod p)) ≠ 0 := fun h0 ↦ hR_den_ev (by simp [h0])
  obtain ⟨hns, heval⟩ := evalPointZMod_eq_some_of_frac ϕ hp hd₀ R.heq hR_den_ne pt hxd hR_den_ev
  let x₀ := d₀ * ((ϕ.xNumK (ZMod p)).eval pt.t / (ϕ.xDenK (ZMod p)).eval pt.t)
  have hy₀_eq : d₀ ^ 2 * ((R.num.map (Int.castRingHom (ZMod p))).eval pt.t /
      (R.den.map (Int.castRingHom (ZMod p))).eval pt.t) * pt.w = 0 := by
    rw [hrn, zero_div, mul_zero, zero_mul]
  have hns0 : W.Nonsingular x₀ 0 := hy₀_eq ▸ hns
  have hPW_eq : P.1.restrict (ZMod p) W.FunctionField =
      Place.ofPrime (ZMod p) W.FunctionField (CoordinateRing.pointPlace hns0.left) := by
    rw [evalPlace_restrict_eq ϕ (ZMod p) d₀ hp.xDenK_ne_zero_zmod hp.rDenK_ne_zero_zmod
      (ϕ.twistXRat_ne_C_of_xRat_ne_C hd₀ hp.xRat_ne_C_zmod) P]
    have hev' : evalPlace ϕ (ZMod p) d₀ hp.xDenK_ne_zero_zmod hp.rDenK_ne_zero_zmod
        (ϕ.twistXRat_ne_C_of_xRat_ne_C hd₀ hp.xRat_ne_C_zmod) P = .some x₀ 0 hns0 := by
      change evalPointZMod ϕ hp hd₀ pt = _
      rw [heval, WeierstrassCurve.Affine.Point.some.injEq]
      exact ⟨rfl, by simpa [NormalizedFrac.num, NormalizedFrac.den] using hy₀_eq⟩
    rw [hev']; exact coe_pointEquivDegreeOnePlace_some W hns0
  have hx_ne := pullback_genericX_sub_ne_zero ϕ hp hd₀ x₀
  have hgenW_ne := hyperelliptic_genW_ne_zero_zmod Crv hp.curve_good hd₀
  have hy_ne : W.genericY - algebraMap (ZMod p) W.FunctionField 0 ≠ 0 := by
    intro h0
    rw [map_zero, sub_zero] at h0
    have hφ0 := congrArg φ h0
    rw [ϕ.pullbackAlgHom_genericY, map_zero] at hφ0
    have hr0 : algebraMap (ZMod p) (RatFunc (ZMod p)) d₀ * ϕ.rRat (ZMod p) = 0 :=
      (algebraMap (RatFunc (ZMod p)) F).injective
        (by simpa using (mul_eq_zero.mp hφ0).resolve_right hgenW_ne)
    have hrr0 : ϕ.rRat (ZMod p) = 0 :=
      (mul_eq_zero.mp hr0).resolve_left ((map_ne_zero_iff _ (algebraMap (ZMod p) (RatFunc (ZMod p))).injective).mpr hd₀)
    have hmor := ϕ.rat_eq_of_ne_zero (ZMod p) hp.xDenK_ne_zero_zmod hp.rDenK_ne_zero_zmod
    rw [hrr0, zero_pow two_ne_zero, mul_zero] at hmor
    let Q : Polynomial (ZMod p) := X ^ 3 + C (E.a : ZMod p) * X + C (E.b : ZMod p)
    exact (RatFunc.transcendental_of_ne_C _ (by simpa using hp.xRat_ne_C_zmod))
      ⟨Q, fun hq0 ↦ by
          have := congrArg (fun q : Polynomial (ZMod p) ↦ q.coeff 3) hq0
          simp only [Q, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul,
            Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_zero] at this
          norm_num at this,
        by simp only [Q, Polynomial.aeval_def, Polynomial.eval₂_add, Polynomial.eval₂_mul,
          Polynomial.eval₂_X_pow, Polynomial.eval₂_C, Polynomial.eval₂_X, RatFunc.algebraMap_eq_C]; exact hmor⟩
  have hunif : (P.1.restrict (ZMod p) W.FunctionField).ord W.genericY = 1 := by
    rw [hPW_eq]; exact (place_ofPrime_pointPlace_ord_uniformizer hp.curve_good.two_ne_zero W rfl rfl rfl hns0 hx_ne hy_ne).2 rfl
  change Place.ramificationIdx W.FunctionField P.1 = 1 ↔ _
  rw [ramificationIdx_eq_one_iff_ord_eq_one_of_unif P.1 _ hunif]
  have hRnum_ne : R.num.map (Int.castRingHom (ZMod p)) ≠ 0 :=
    isPrimitive_map_zmod_ne_zero R.ha₀_prim
      (fun hm ↦ rNormFrac_not_dvd_m ϕ hp ((ZMod.intCast_zmod_eq_zero_iff_dvd R.m p).mp hm))
  have hφ_eq : algebraMap W.FunctionField F W.genericY =
      algebraMap (ZMod p) F d₀ *
        (algebraMap (RatFunc (ZMod p)) F (algebraMap (ZMod p)[X] (RatFunc (ZMod p))
          (R.num.map (Int.castRingHom (ZMod p)))) /
        algebraMap (RatFunc (ZMod p)) F (algebraMap (ZMod p)[X] (RatFunc (ZMod p))
          (R.den.map (Int.castRingHom (ZMod p))))) *
        HyperellipticField.genW (ZMod p) (Crv.g.map (Int.castRingHom (ZMod p))) d₀ := by
    change φ W.genericY = _
    rw [ϕ.pullbackAlgHom_genericY, rRat_eq_normFrac_zmod ϕ hp hR_den_ne, map_mul, map_div₀,
      IsScalarTower.algebraMap_apply (ZMod p) (RatFunc (ZMod p)) F]
  have hd_F : algebraMap (ZMod p) F d₀ ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap (ZMod p) F).injective).mpr hd₀
  have hdiv_F : algebraMap (RatFunc (ZMod p)) F (algebraMap (ZMod p)[X] (RatFunc (ZMod p))
      (R.num.map (Int.castRingHom (ZMod p)))) /
      algebraMap (RatFunc (ZMod p)) F (algebraMap (ZMod p)[X] (RatFunc (ZMod p))
        (R.den.map (Int.castRingHom (ZMod p)))) ≠ 0 :=
    div_ne_zero
      ((map_ne_zero_iff _ (algebraMap (RatFunc (ZMod p)) F).injective).mpr
        ((map_ne_zero_iff _ (IsFractionRing.injective (ZMod p)[X] (RatFunc (ZMod p)))).mpr hRnum_ne))
      ((map_ne_zero_iff _ (algebraMap (RatFunc (ZMod p)) F).injective).mpr
        ((map_ne_zero_iff _ (IsFractionRing.injective (ZMod p)[X] (RatFunc (ZMod p)))).mpr hR_den_ne))
  rw [hφ_eq, P.1.ord_mul (mul_ne_zero hd_F hdiv_F) hgenW_ne, P.1.ord_mul hd_F hdiv_F,
    P.1.ord_algebraMap, zero_add, placeOfAffinePoint_ord_genW_eq_zero hp.curve_good hd₀ pt hw₀, add_zero,
    ord_poly_div_eq_one_iff hp.curve_good hd₀ pt hw₀ hRnum_ne hrn hR_den_ne hR_den_ev]

/-- Unramifiedness of `ϕ : C_{d₀} → E_{d₀}` at `pt = (t₀, w₀)` with `w₀ ≠ 0` in **Case 3**:
`xDen(t₀) = 0` (`ϕ(pt) = O`). -/
theorem isUnramifiedAt_iff_case3
    (hxd : (ϕ.xDenK (ZMod p)).eval pt.t = 0) :
    ϕ.IsUnramifiedAt hp hd₀ pt ↔
      ((zNormFrac ϕ).num.map (Int.castRingHom (ZMod p))).derivative.eval pt.t ≠ 0 := by
  let F := HyperellipticField (ZMod p) (Crv.g.map (Int.castRingHom (ZMod p))) d₀
  let W := (E.twistCurve d₀).toAffine
  have : (E.toWeierstrassCurve (ZMod p)).IsElliptic := E.isElliptic_zmod hp.elliptic_good
  have : W.IsElliptic := isElliptic_twist_of_isElliptic E hd₀
  have : Fact (Irreducible (twistCurvePoly (ZMod p) (Crv.g.map (Int.castRingHom (ZMod p))) d₀)) :=
    twistCurvePoly_fact_irred_zmod hp.curve_good hd₀
  let φ := ϕ.pullbackAlgHom (ZMod p) d₀ hp.xDenK_ne_zero_zmod hp.rDenK_ne_zero_zmod
    (ϕ.twistXRat_ne_C_of_xRat_ne_C hd₀ hp.xRat_ne_C_zmod)
  let : Algebra W.FunctionField F := φ.toRingHom.toAlgebra
  have : IsScalarTower (ZMod p) W.FunctionField F :=
    IsScalarTower.of_algebraMap_eq fun x ↦ (φ.commutes x).symm
  have : FiniteDimensional W.FunctionField F :=
    finiteDimensional_of_algHom_functionField W HyperellipticField.isFunctionField φ
  let P := placeOfAffinePoint hp.curve_good.two_ne_zero Crv hp.curve_good.2.2.2
    (crv_deg_pos_zmod hp.curve_good) hd₀ pt
  let Z := zNormFrac ϕ
  let R := rNormFrac ϕ
  obtain ⟨hZn_ev, hZd_ev⟩ := zNormFrac_eval_of_xDen_eq_zero ϕ hp (ZMod p) hxd
  have hPW_inf : P.1.restrict (ZMod p) W.FunctionField = Place.infinity W := by
    rw [evalPlace_restrict_eq ϕ (ZMod p) d₀ hp.xDenK_ne_zero_zmod hp.rDenK_ne_zero_zmod
      (ϕ.twistXRat_ne_C_of_xRat_ne_C hd₀ hp.xRat_ne_C_zmod) P,
      show evalPlace ϕ (ZMod p) d₀ hp.xDenK_ne_zero_zmod hp.rDenK_ne_zero_zmod
        (ϕ.twistXRat_ne_C_of_xRat_ne_C hd₀ hp.xRat_ne_C_zmod) P = 0 from
        evalPointZMod_eq_zero_of_xDen_eq_zero ϕ hp hd₀ pt hxd]
    exact coe_pointEquivDegreeOnePlace_zero W
  let u : W.FunctionField := -W.genericX / W.genericY
  have hunif : (P.1.restrict (ZMod p) W.FunctionField).ord u = 1 := by
    rw [hPW_inf]
    have hu_ne : u ≠ 0 := fun hu0 ↦ by
      have hval := W.infinityPlace_neg_genericX_div_genericY
      change W.infinityPlace u = _ at hval
      rw [hu0, map_zero] at hval; exact WithZero.exp_ne_zero hval.symm
    exact ((Place.infinity W).ord_eq_iff_valuation_eq_exp_neg hu_ne).mpr
      (by rw [Place.valuation_infinity]; exact W.infinityPlace_neg_genericX_div_genericY)
  change Place.ramificationIdx W.FunctionField P.1 = 1 ↔ _
  rw [ramificationIdx_eq_one_iff_ord_eq_one_of_unif P.1 u hunif]
  have hZn_ne : Z.num.map (Int.castRingHom (ZMod p)) ≠ 0 :=
    isPrimitive_map_zmod_ne_zero Z.ha₀_prim
      (fun hm ↦ zNormFrac_not_dvd_m ϕ hp ((ZMod.intCast_zmod_eq_zero_iff_dvd Z.m p).mp hm))
  have hZd_ne : Z.den.map (Int.castRingHom (ZMod p)) ≠ 0 := fun h0 ↦ by
    dsimp only [Z, NormalizedFrac.den] at h0 hZd_ev
    exact hZd_ev (by rw [h0, Polynomial.eval_zero])
  have hz_rat : -ϕ.xRat (ZMod p) / ϕ.rRat (ZMod p) =
      algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (Z.num.map (Int.castRingHom (ZMod p))) /
        algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (Z.den.map (Int.castRingHom (ZMod p))) := by
    have hRden_ne : R.den.map (Int.castRingHom (ZMod p)) ≠ 0 :=
      isPrimitive_map_zmod_ne_zero R.hb₀_prim
        (fun hn ↦ rNormFrac_not_dvd_n ϕ hp ((ZMod.intCast_zmod_eq_zero_iff_dvd (R.n : ℤ) p).mp (by simpa using hn)))
    have hRnum_ne : R.num.map (Int.castRingHom (ZMod p)) ≠ 0 :=
      isPrimitive_map_zmod_ne_zero R.ha₀_prim
        (fun hm ↦ rNormFrac_not_dvd_m ϕ hp ((ZMod.intCast_zmod_eq_zero_iff_dvd R.m p).mp hm))
    rw [OddMorphismData.xRat, rRat_eq_normFrac_zmod ϕ hp hRden_ne]
    have hZheq_Z := congrArg (algebraMap (ZMod p)[X] (RatFunc (ZMod p))) (Z.map_field_eq (ZMod p))
    simp only [Polynomial.map_mul, Polynomial.map_neg, map_mul, map_neg] at hZheq_Z
    rw [OddMorphismData.xNumK, OddMorphismData.xDenK]
    have hxden_alg : algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (ϕ.xDen.map (Int.castRingHom (ZMod p))) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective (ZMod p)[X] (RatFunc (ZMod p)))).mpr hp.xDenK_ne_zero_zmod
    have hRn_alg : algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (R.num.map (Int.castRingHom (ZMod p))) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective (ZMod p)[X] (RatFunc (ZMod p)))).mpr hRnum_ne
    have hRd_alg : algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (R.den.map (Int.castRingHom (ZMod p))) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective (ZMod p)[X] (RatFunc (ZMod p)))).mpr hRden_ne
    have hZd_alg : algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (Z.den.map (Int.castRingHom (ZMod p))) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective (ZMod p)[X] (RatFunc (ZMod p)))).mpr hZd_ne
    dsimp only [Z, R] at hxden_alg hRn_alg hRd_alg hZd_alg hZheq_Z ⊢
    field_simp [hxden_alg, hRn_alg, hRd_alg, hZd_alg]
    linear_combination -hZheq_Z
  have hgenW_ne := hyperelliptic_genW_ne_zero_zmod Crv hp.curve_good hd₀
  have hφ_eq : algebraMap W.FunctionField F u =
      (algebraMap (RatFunc (ZMod p)) F (algebraMap (ZMod p)[X] (RatFunc (ZMod p))
          (Z.num.map (Int.castRingHom (ZMod p)))) /
        algebraMap (RatFunc (ZMod p)) F (algebraMap (ZMod p)[X] (RatFunc (ZMod p))
          (Z.den.map (Int.castRingHom (ZMod p))))) /
        HyperellipticField.genW (ZMod p) (Crv.g.map (Int.castRingHom (ZMod p))) d₀ := by
    let g := algebraMap (RatFunc (ZMod p)) F
    have hd_F : g (algebraMap (ZMod p) (RatFunc (ZMod p)) d₀) ≠ 0 :=
      (map_ne_zero_iff g (algebraMap (RatFunc (ZMod p)) F).injective).mpr
        ((map_ne_zero_iff _ (algebraMap (ZMod p) (RatFunc (ZMod p))).injective).mpr hd₀)
    change φ (-W.genericX / W.genericY) = _
    rw [map_div₀, map_neg, ϕ.pullbackAlgHom_genericX, ϕ.pullbackAlgHom_genericY,
      OddMorphismData.twistXRat, map_mul, map_mul]
    rw [show -(g (algebraMap (ZMod p) (RatFunc (ZMod p)) d₀) * g (ϕ.xRat (ZMod p))) /
        (g (algebraMap (ZMod p) (RatFunc (ZMod p)) d₀) * g (ϕ.rRat (ZMod p)) *
          HyperellipticField.genW (ZMod p) (Crv.g.map (Int.castRingHom (ZMod p))) d₀) =
        (-g (ϕ.xRat (ZMod p)) / g (ϕ.rRat (ZMod p))) /
          HyperellipticField.genW (ZMod p) (Crv.g.map (Int.castRingHom (ZMod p))) d₀ by
      rw [← div_div, neg_mul_eq_mul_neg, mul_div_mul_left _ _ hd_F],
      ← map_neg, ← map_div₀, hz_rat, map_div₀]
  have hdiv_F : algebraMap (RatFunc (ZMod p)) F (algebraMap (ZMod p)[X] (RatFunc (ZMod p))
      (Z.num.map (Int.castRingHom (ZMod p)))) /
      algebraMap (RatFunc (ZMod p)) F (algebraMap (ZMod p)[X] (RatFunc (ZMod p))
        (Z.den.map (Int.castRingHom (ZMod p)))) ≠ 0 :=
    div_ne_zero
      ((map_ne_zero_iff _ (algebraMap (RatFunc (ZMod p)) F).injective).mpr
        ((map_ne_zero_iff _ (IsFractionRing.injective (ZMod p)[X] (RatFunc (ZMod p)))).mpr hZn_ne))
      ((map_ne_zero_iff _ (algebraMap (RatFunc (ZMod p)) F).injective).mpr
        ((map_ne_zero_iff _ (IsFractionRing.injective (ZMod p)[X] (RatFunc (ZMod p)))).mpr hZd_ne))
  rw [hφ_eq, P.1.ord_div hdiv_F hgenW_ne, placeOfAffinePoint_ord_genW_eq_zero hp.curve_good hd₀ pt hw₀,
    sub_zero, ord_poly_div_eq_one_iff hp.curve_good hd₀ pt hw₀ hZn_ne hZn_ev hZd_ne hZd_ev]

end UnramifiedAtCases

end UnramifiedAtMain

end UnramifiedAtSection

/-! ### Proposition 3.4: Analytic-Free Hensel/Chord Lift Generating `E¹(ℚ_p)` Mod `p²` -/

section Prop34Section

private lemma padic_norm_inv_eq_of_isUnit_num {p : ℕ} [Fact p.Prime]
    {a : ℤ_[p]} (ha : IsUnit a) {y : ℚ_[p]} (hy : y = (p : ℚ_[p]) * (a : ℚ_[p])) :
    ‖y‖ = (p : ℝ)⁻¹ := by
  rw [hy, norm_mul, Padic.norm_p, (padicInt_isUnit_iff_norm_eq_one a).mp ha, mul_one]

private lemma norm_add_of_norm_lt {p : ℕ} [Fact p.Prime] {a b : ℚ_[p]} (h : ‖b‖ < ‖a‖) :
    ‖a + b‖ = ‖a‖ :=
  (IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h.ne').trans (max_eq_left h.le)

section Prop34ChordAndTangent

variable {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
  (W : WeierstrassCurve ℤ_[p]) [(W.map PadicInt.toZMod).IsElliptic]
  (ha1 : W.a₁ = 0) (ha2 : W.a₂ = 0) (ha3 : W.a₃ = 0)
include ha1 ha2 ha3

/-- Difference chord approximation for two points reducing to `(x₁ mod p, y₁ mod p)` with `y₁ ≢ 0 (mod p)`:
`P₂ - P₁ ∈ kerReductionPadic W` and `formalGroupAddEquivPadic (P₂ - P₁) ≡ dx / (2 y₁) [ZMOD p]`
when `x₂ - x₁ = p * dx + O(p²)`. -/
lemma ker_sub_chord_approx
    {x₁ℤ y₁ℤ x₂ℤ y₂ℤ : ℤ_[p]}
    {h₁ : (W ⁄ ℚ_[p]).toAffine.Nonsingular (x₁ℤ : ℚ_[p]) (y₁ℤ : ℚ_[p])}
    {h₂ : (W ⁄ ℚ_[p]).toAffine.Nonsingular (x₂ℤ : ℚ_[p]) (y₂ℤ : ℚ_[p])}
    (hy₁ : y₁ℤ.toZMod ≠ 0)
    (hx_close : ‖((x₂ℤ - x₁ℤ : ℤ_[p]) : ℚ_[p])‖ ≤ (p : ℝ)⁻¹)
    (hy_close : ‖((y₂ℤ - y₁ℤ : ℤ_[p]) : ℚ_[p])‖ ≤ (p : ℝ)⁻¹)
    (dxℤ : ℤ_[p])
    (hdx : ‖((x₂ℤ - x₁ℤ : ℤ_[p]) : ℚ_[p]) - (p : ℚ_[p]) * (dxℤ : ℚ_[p])‖ ≤ (p : ℝ) ^ (-2 : ℤ)) :
    haveI : (W ⁄ ℚ_[p]).IsElliptic := isElliptic_padic_of_isElliptic_map_toZMod W
    let P₁ : (W ⁄ ℚ_[p]).toAffine.Point := .some (x₁ℤ : ℚ_[p]) (y₁ℤ : ℚ_[p]) h₁
    let P₂ : (W ⁄ ℚ_[p]).toAffine.Point := .some (x₂ℤ : ℚ_[p]) (y₂ℤ : ℚ_[p]) h₂
    ∃ hmem : P₂ - P₁ ∈ kerReductionPadic W,
      (formalGroupAddEquivPadic hp2 W ⟨P₂ - P₁, hmem⟩).toZMod =
        dxℤ.toZMod / (2 * y₁ℤ.toZMod) := by
  have : (W ⁄ ℚ_[p]).IsElliptic := isElliptic_padic_of_isElliptic_map_toZMod W
  let P₁ : (W ⁄ ℚ_[p]).toAffine.Point := .some (x₁ℤ : ℚ_[p]) (y₁ℤ : ℚ_[p]) h₁
  let P₂ : (W ⁄ ℚ_[p]).toAffine.Point := .some (x₂ℤ : ℚ_[p]) (y₂ℤ : ℚ_[p]) h₂
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hp_inv2 : (p : ℝ) ^ (-2 : ℤ) = (p : ℝ)⁻¹ * (p : ℝ)⁻¹ := by
    rw [show (-2 : ℤ) = (-1 : ℤ) + (-1 : ℤ) by ring, zpow_add₀ hp_pos.ne', zpow_neg_one]
  have h2y_zp : (2 * y₁ℤ.toZMod : ZMod p) ≠ 0 := mul_ne_zero (two_ne_zero_zmod hp2) hy₁
  have hy_zmod_eq : y₂ℤ.toZMod = y₁ℤ.toZMod := by
    simpa [sub_eq_zero] using (padicInt_norm_le_inv_iff_toZMod_eq_zero (y₂ℤ - y₁ℤ)).mp hy_close
  have hsum_unit : IsUnit (y₁ℤ + y₂ℤ) := by
    rw [padicInt_isUnit_iff_toZMod_ne_zero, map_add, hy_zmod_eq, ← two_mul]; exact h2y_zp
  have h2y_unit : IsUnit (2 * y₁ℤ) := by
    rw [padicInt_isUnit_iff_toZMod_ne_zero, map_mul, map_ofNat]; exact h2y_zp
  by_cases hxeq : (x₂ℤ : ℚ_[p]) = (x₁ℤ : ℚ_[p])
  · have hxe : x₂ℤ = x₁ℤ := Subtype.ext hxeq
    have hy_sq : (y₂ℤ : ℚ_[p]) ^ 2 = (y₁ℤ : ℚ_[p]) ^ 2 := by
      have he1 := ((W ⁄ ℚ_[p]).toAffine.equation_iff _ _).mp h₁.left
      have he2 := ((W ⁄ ℚ_[p]).toAffine.equation_iff _ _).mp h₂.left
      simp only [WeierstrassCurve.Affine.baseChange_a₁, WeierstrassCurve.Affine.baseChange_a₂,
        WeierstrassCurve.Affine.baseChange_a₃, ha1, ha2, ha3, map_zero, zero_mul, add_zero] at he1 he2
      rw [hxeq] at he2; linear_combination he2 - he1
    have hy_eq : y₂ℤ = y₁ℤ := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy_sq with hpos | hneg
      · exact Subtype.ext hpos
      · exfalso
        have hsum0 : y₁ℤ + y₂ℤ = 0 := Subtype.ext (by simpa using (by linear_combination hneg : (y₁ℤ : ℚ_[p]) + (y₂ℤ : ℚ_[p]) = 0))
        have := congrArg PadicInt.toZMod hsum0
        rw [map_add, hy_zmod_eq, ← two_mul, map_zero] at this; exact h2y_zp this
    have hdiff0 : P₂ - P₁ = 0 := by simp only [P₂, P₁, hxe, hy_eq, sub_self]
    refine ⟨by rw [hdiff0]; exact zero_mem _, ?_⟩
    rw [show (⟨P₂ - P₁, by rw [hdiff0]; exact zero_mem _⟩ : kerReductionPadic W) = 0 from Subtype.ext hdiff0,
      map_zero, map_zero]
    rw [show ((x₂ℤ - x₁ℤ : ℤ_[p]) : ℚ_[p]) = 0 by simp [hxe], zero_sub, norm_neg, norm_mul,
      Padic.norm_p, hp_inv2] at hdx
    rw [(padicInt_norm_le_inv_iff_toZMod_eq_zero dxℤ).mp (le_of_mul_le_mul_left hdx (inv_pos.mpr hp_pos)),
      zero_div]
  · have hy_neg : (W ⁄ ℚ_[p]).toAffine.negY (x₁ℤ : ℚ_[p]) (y₁ℤ : ℚ_[p]) = -(y₁ℤ : ℚ_[p]) := by
      simp [WeierstrassCurve.Affine.negY, WeierstrassCurve.Affine.baseChange, ha1, ha3]
    let L := (W ⁄ ℚ_[p]).toAffine.slope (x₂ℤ : ℚ_[p]) (x₁ℤ : ℚ_[p]) (y₂ℤ : ℚ_[p])
      ((W ⁄ ℚ_[p]).toAffine.negY (x₁ℤ : ℚ_[p]) (y₁ℤ : ℚ_[p]))
    let x₃ := (W ⁄ ℚ_[p]).toAffine.addX (x₂ℤ : ℚ_[p]) (x₁ℤ : ℚ_[p]) L
    let y₃ := (W ⁄ ℚ_[p]).toAffine.addY (x₂ℤ : ℚ_[p]) (x₁ℤ : ℚ_[p]) (y₂ℤ : ℚ_[p]) L
    have hadd_eq : P₂ - P₁ = .some x₃ y₃ ((W ⁄ ℚ_[p]).toAffine.nonsingular_add h₂
        (((W ⁄ ℚ_[p]).toAffine.nonsingular_neg _ _).mpr h₁) (fun hxy ↦ hxeq hxy.left)) := by
      rw [sub_eq_add_neg, show P₂ = .some (x₂ℤ : ℚ_[p]) (y₂ℤ : ℚ_[p]) h₂ from rfl,
        WeierstrassCurve.Affine.Point.neg_some h₁]
      exact WeierstrassCurve.Affine.Point.add_of_X_ne hxeq
    have hL_eq : L = ((y₂ℤ : ℚ_[p]) + (y₁ℤ : ℚ_[p])) / ((x₂ℤ : ℚ_[p]) - (x₁ℤ : ℚ_[p])) := by
      dsimp only [L]; rw [WeierstrassCurve.Affine.slope_of_X_ne hxeq, hy_neg, sub_neg_eq_add]
    have hx₃_eq : x₃ = L ^ 2 - (x₂ℤ : ℚ_[p]) - (x₁ℤ : ℚ_[p]) := by
      dsimp only [x₃]; simp [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.baseChange, ha1, ha2]
    have hy₃_eq : y₃ = -L * (x₃ - (x₂ℤ : ℚ_[p])) - (y₂ℤ : ℚ_[p]) := by
      dsimp only [y₃]; simp [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY,
        WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.baseChange, ha1, ha2, ha3]
      rw [hx₃_eq]; ring
    have hsum_norm : ‖(y₂ℤ : ℚ_[p]) + (y₁ℤ : ℚ_[p])‖ = 1 := by
      rw [show (y₂ℤ : ℚ_[p]) + (y₁ℤ : ℚ_[p]) = ((y₁ℤ + y₂ℤ : ℤ_[p]) : ℚ_[p]) by push_cast; ring]
      exact (padicInt_isUnit_iff_norm_eq_one _).mp hsum_unit
    have hdx_norm_le : ‖(x₂ℤ : ℚ_[p]) - (x₁ℤ : ℚ_[p])‖ ≤ (p : ℝ)⁻¹ := by simpa using hx_close
    have hL_ge : (p : ℝ) ≤ ‖L‖ := by
      rw [hL_eq, norm_div, hsum_norm]
      exact (le_div_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hxeq))).mpr
        ((mul_le_mul_of_nonneg_left hdx_norm_le hp_pos.le).trans_eq (mul_inv_cancel₀ hp_pos.ne'))
    have hL_gt1 : 1 < ‖L‖ := hp1.trans_le hL_ge
    have hx₂_le1 : ‖(x₂ℤ : ℚ_[p])‖ ≤ 1 := x₂ℤ.2
    have hx₁_le1 : ‖(x₁ℤ : ℚ_[p])‖ ≤ 1 := x₁ℤ.2
    have hy₂_le1 : ‖(y₂ℤ : ℚ_[p])‖ ≤ 1 := y₂ℤ.2
    have hx₃_norm : ‖x₃‖ = ‖L‖ ^ 2 := by
      have hsum_x : ‖-((x₂ℤ : ℚ_[p]) + (x₁ℤ : ℚ_[p]))‖ ≤ 1 := by
        rw [norm_neg]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx₂_le1 hx₁_le1)
      rw [show x₃ = L ^ 2 + -((x₂ℤ : ℚ_[p]) + (x₁ℤ : ℚ_[p])) by rw [hx₃_eq]; ring,
        norm_add_of_norm_lt (hsum_x.trans_lt (by rw [norm_pow]; nlinarith)), norm_pow]
    have hmem : P₂ - P₁ ∈ kerReductionPadic W := by
      rw [mem_kerReductionPadic_iff]; right; rw [hadd_eq, WeierstrassCurve.Affine.Point.xCoord_some, hx₃_norm]; nlinarith
    refine ⟨hmem, ?_⟩
    have hL_ne : L ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hL_gt1; linarith
    have hy₃_norm : ‖y₃‖ = ‖L‖ ^ 3 := by
      have hx_sub_norm : ‖x₃ - (x₂ℤ : ℚ_[p])‖ = ‖L‖ ^ 2 := by
        rw [sub_eq_add_neg, norm_add_of_norm_lt (by rw [norm_neg, hx₃_norm]; exact hx₂_le1.trans_lt (by nlinarith)), hx₃_norm]
      have hLx_eq : ‖-L * (x₃ - (x₂ℤ : ℚ_[p]))‖ = ‖L‖ ^ 3 := by rw [norm_mul, norm_neg, hx_sub_norm]; ring
      rw [hy₃_eq, sub_eq_add_neg, norm_add_of_norm_lt (by rw [norm_neg, hLx_eq]; exact hy₂_le1.trans_lt (by nlinarith)), hLx_eq]
    have hy₃_ne : y₃ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hy₃_norm; exact (pow_pos (hp_pos.trans_le hL_ge) 3).ne hy₃_norm
    have hb1 : ‖-x₃ / y₃ - L⁻¹‖ ≤ (p : ℝ) ^ (-2 : ℤ) := by
      rw [show -x₃ / y₃ - L⁻¹ = ((y₂ℤ : ℚ_[p]) - L * (x₂ℤ : ℚ_[p])) / (L * y₃) by
        field_simp [hy₃_ne, hL_ne]; rw [hy₃_eq]; ring, norm_div, norm_mul, hy₃_norm]
      have hnum : ‖(y₂ℤ : ℚ_[p]) - L * (x₂ℤ : ℚ_[p])‖ ≤ ‖L‖ := by
        rw [sub_eq_add_neg]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hy₂_le1.trans hL_gt1.le)
          (by rw [norm_neg, norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) hx₂_le1))
      refine (div_le_div_of_nonneg_right hnum (by positivity)).trans ?_
      rw [show ‖L‖ / (‖L‖ * ‖L‖ ^ 3) = ‖L‖ ^ (-3 : ℤ) by
        rw [zpow_neg, show (3 : ℤ) = (3 : ℕ) from rfl, zpow_natCast]; field_simp [show ‖L‖ ≠ 0 by linarith]]
      exact (by rw [zpow_neg, zpow_neg]; exact inv_anti₀ (pow_pos hp_pos 3) (pow_le_pow_left₀ hp_pos.le hL_ge 3) :
        ‖L‖ ^ (-3 : ℤ) ≤ (p : ℝ) ^ (-3 : ℤ)).trans (zpow_le_zpow_right₀ hp1.le (by decide : (-3 : ℤ) ≤ -2))
    have h2y_norm : ‖(2 : ℚ_[p]) * (y₁ℤ : ℚ_[p])‖ = 1 := by
      rw [show (2 : ℚ_[p]) * (y₁ℤ : ℚ_[p]) = ((2 * y₁ℤ : ℤ_[p]) : ℚ_[p]) by push_cast; rfl]
      exact (padicInt_isUnit_iff_norm_eq_one _).mp h2y_unit
    have h2y_ne : (2 : ℚ_[p]) * (y₁ℤ : ℚ_[p]) ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at h2y_norm; norm_num at h2y_norm
    have hb2 : ‖L⁻¹ - ((x₂ℤ : ℚ_[p]) - (x₁ℤ : ℚ_[p])) / (2 * (y₁ℤ : ℚ_[p]))‖ ≤ (p : ℝ) ^ (-2 : ℤ) := by
      have hsum_ne : (y₂ℤ : ℚ_[p]) + (y₁ℤ : ℚ_[p]) ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hsum_norm; norm_num at hsum_norm
      rw [show L⁻¹ - ((x₂ℤ : ℚ_[p]) - (x₁ℤ : ℚ_[p])) / (2 * (y₁ℤ : ℚ_[p])) =
        ((x₂ℤ : ℚ_[p]) - (x₁ℤ : ℚ_[p])) * ((y₁ℤ : ℚ_[p]) - (y₂ℤ : ℚ_[p])) /
          (((y₂ℤ : ℚ_[p]) + (y₁ℤ : ℚ_[p])) * (2 * (y₁ℤ : ℚ_[p]))) by
        rw [hL_eq, inv_div, div_sub_div _ _ hsum_ne h2y_ne,
          div_eq_div_iff (mul_ne_zero hsum_ne h2y_ne) (mul_ne_zero hsum_ne h2y_ne)]; ring,
        norm_div, norm_mul, norm_mul, hsum_norm, h2y_norm, one_mul, div_one]
      have hy_sub : ‖(y₁ℤ : ℚ_[p]) - (y₂ℤ : ℚ_[p])‖ ≤ (p : ℝ)⁻¹ := by rw [← norm_neg, neg_sub]; simpa using hy_close
      exact (mul_le_mul hdx_norm_le hy_sub (norm_nonneg _) (by positivity)).trans_eq hp_inv2.symm
    let z₁ : ℤ_[p] := dxℤ * ((h2y_unit.unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p])
    have hz₁_eq : (z₁ : ℚ_[p]) = (dxℤ : ℚ_[p]) / (2 * (y₁ℤ : ℚ_[p])) := by
      dsimp only [z₁]; rw [PadicInt.coe_mul, padicInt_unit_inv_coe h2y_unit, div_eq_mul_inv]; push_cast; rfl
    have hb3 : ‖((x₂ℤ : ℚ_[p]) - (x₁ℤ : ℚ_[p])) / (2 * (y₁ℤ : ℚ_[p])) -
        (p : ℚ_[p]) * (z₁ : ℚ_[p])‖ ≤ (p : ℝ) ^ (-2 : ℤ) := by
      rw [hz₁_eq, ← mul_div_assoc, ← sub_div, norm_div, h2y_norm, div_one]; simpa using hdx
    have hcomb : ‖(p : ℚ_[p]) * (z₁ : ℚ_[p]) - (-x₃ / y₃)‖ ≤ (p : ℝ) ^ (-2 : ℤ) := by
      rw [← norm_neg, neg_sub, show (-x₃ / y₃) - (p : ℚ_[p]) * (z₁ : ℚ_[p]) =
        ((-x₃ / y₃ - L⁻¹) + (L⁻¹ - ((x₂ℤ : ℚ_[p]) - (x₁ℤ : ℚ_[p])) / (2 * (y₁ℤ : ℚ_[p])))) +
          (((x₂ℤ : ℚ_[p]) - (x₁ℤ : ℚ_[p])) / (2 * (y₁ℤ : ℚ_[p])) - (p : ℚ_[p]) * (z₁ : ℚ_[p])) by ring]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans
        (max_le ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le hb1 hb2)) hb3)
    rw [formalGroupAddEquiv_padic_toZMod_eq_div hp2 W ⟨P₂ - P₁, hmem⟩ hadd_eq hcomb]
    dsimp only [z₁]
    rw [map_mul, eq_div_iff h2y_zp]
    have hunit_zp := congrArg PadicInt.toZMod (padicInt_unit_mul_inv h2y_unit)
    rw [map_mul, map_mul, map_ofNat, map_one] at hunit_zp
    calc dxℤ.toZMod * ((h2y_unit.unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p]).toZMod * (2 * y₁ℤ.toZMod)
        = dxℤ.toZMod * ((2 * y₁ℤ.toZMod) * ((h2y_unit.unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p]).toZMod) := by ring
      _ = dxℤ.toZMod := by rw [hunit_zp, mul_one]

/-- Tangent `2 • P` approximation when `v_p(y) = 1` and `3 x² + a₄ ≢ 0 (mod p)`:
`2 • P ∈ kerReductionPadic W` and `formalGroupAddEquivPadic (2 • P) ≡ (2 y₁) / (3 x² + a₄) ≠ 0 [ZMOD p]`. -/
lemma ker_two_smul_approx_of_y_lt_one
    {xℤ yℤ y₁ℤ : ℤ_[p]}
    (h : (W ⁄ ℚ_[p]).toAffine.Nonsingular (xℤ : ℚ_[p]) (yℤ : ℚ_[p]))
    (hy_eq : yℤ = (p : ℤ_[p]) * y₁ℤ) (hy₁_u : IsUnit y₁ℤ)
    (hdx_u : IsUnit (3 * xℤ ^ 2 + W.a₄)) :
    haveI : (W ⁄ ℚ_[p]).IsElliptic := isElliptic_padic_of_isElliptic_map_toZMod W
    let P : (W ⁄ ℚ_[p]).toAffine.Point := .some (xℤ : ℚ_[p]) (yℤ : ℚ_[p]) h
    ∃ hmem : (2 : ℕ) • P ∈ kerReductionPadic W,
      (formalGroupAddEquivPadic hp2 W ⟨(2 : ℕ) • P, hmem⟩).toZMod ≠ 0 := by
  have : (W ⁄ ℚ_[p]).IsElliptic := isElliptic_padic_of_isElliptic_map_toZMod W
  let P : (W ⁄ ℚ_[p]).toAffine.Point := .some (xℤ : ℚ_[p]) (yℤ : ℚ_[p]) h
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have h2_u : IsUnit (2 : ℤ_[p]) := padicInt_isUnit_two hp2
  have hy_norm : ‖(yℤ : ℚ_[p])‖ = (p : ℝ)⁻¹ :=
    padic_norm_inv_eq_of_isUnit_num hy₁_u (by rw [hy_eq]; push_cast; rfl)
  have hy_ne : (yℤ : ℚ_[p]) ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hy_norm; exact (inv_pos.mpr hp_pos).ne hy_norm
  have hy_neg_ne : (yℤ : ℚ_[p]) ≠ (W ⁄ ℚ_[p]).toAffine.negY (xℤ : ℚ_[p]) (yℤ : ℚ_[p]) := by
    simp [WeierstrassCurve.Affine.negY, ha1, ha3]
    intro heq; exact hy_ne ((mul_eq_zero.mp (by linear_combination heq : (2 : ℚ_[p]) * (yℤ : ℚ_[p]) = 0)).resolve_left (by norm_num))
  let L := (W ⁄ ℚ_[p]).toAffine.slope (xℤ : ℚ_[p]) (xℤ : ℚ_[p]) (yℤ : ℚ_[p]) (yℤ : ℚ_[p])
  let x₂ := (W ⁄ ℚ_[p]).toAffine.addX (xℤ : ℚ_[p]) (xℤ : ℚ_[p]) L
  let y₂ := (W ⁄ ℚ_[p]).toAffine.addY (xℤ : ℚ_[p]) (xℤ : ℚ_[p]) (yℤ : ℚ_[p]) L
  have h2P_eq : (2 : ℕ) • P = .some x₂ y₂ (WeierstrassCurve.Affine.nonsingular_add h h (fun hxy ↦ hy_neg_ne hxy.right)) := by
    rw [two_nsmul]; exact WeierstrassCurve.Affine.Point.add_self_of_Y_ne hy_neg_ne
  have hL_eq : L = (3 * (xℤ : ℚ_[p]) ^ 2 + (W.a₄ : ℚ_[p])) / (2 * (yℤ : ℚ_[p])) := by
    dsimp only [L]; rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hy_neg_ne]
    simp [WeierstrassCurve.Affine.negY, WeierstrassCurve.Affine.baseChange, ha1, ha2, ha3]; ring
  have hdx_norm : ‖3 * (xℤ : ℚ_[p]) ^ 2 + (W.a₄ : ℚ_[p])‖ = 1 := by
    rw [show 3 * (xℤ : ℚ_[p]) ^ 2 + (W.a₄ : ℚ_[p]) = ((3 * xℤ ^ 2 + W.a₄ : ℤ_[p]) : ℚ_[p]) by push_cast; rfl]
    exact (padicInt_isUnit_iff_norm_eq_one _).mp hdx_u
  have h2n : ‖(2 : ℚ_[p])‖ = 1 := by
    rw [show (2 : ℚ_[p]) = ((2 : ℤ_[p]) : ℚ_[p]) by norm_cast]
    exact (padicInt_isUnit_iff_norm_eq_one _).mp h2_u
  have hL_norm : ‖L‖ = (p : ℝ) := by rw [hL_eq, norm_div, hdx_norm, norm_mul, h2n, hy_norm, one_mul, one_div, inv_inv]
  have hL_ne : L ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hL_norm; exact hp_pos.ne hL_norm
  have hx₂_eq : x₂ = L ^ 2 - 2 * (xℤ : ℚ_[p]) := by
    dsimp only [x₂]; simp [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.baseChange, ha1, ha2]; ring
  have hy₂_eq : y₂ = -L * (x₂ - (xℤ : ℚ_[p])) - (yℤ : ℚ_[p]) := by
    dsimp only [y₂]; simp [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY,
      WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.baseChange, ha1, ha2, ha3]; rw [hx₂_eq]; ring
  have hx_le : ‖(xℤ : ℚ_[p])‖ ≤ 1 := xℤ.2
  have hy_le : ‖(yℤ : ℚ_[p])‖ ≤ 1 := yℤ.2
  have hx₂_norm : ‖x₂‖ = (p : ℝ) ^ 2 := by
    rw [show x₂ = L ^ 2 + (-2 : ℚ_[p]) * (xℤ : ℚ_[p]) by rw [hx₂_eq]; ring,
      norm_add_of_norm_lt (by rw [norm_mul, norm_neg, h2n, one_mul, norm_pow, hL_norm]; exact hx_le.trans_lt (by nlinarith)),
      norm_pow, hL_norm]
  have hy₂_norm : ‖y₂‖ = (p : ℝ) ^ 3 := by
    have hx₂_sub_norm : ‖x₂ - (xℤ : ℚ_[p])‖ = (p : ℝ) ^ 2 := by
      rw [sub_eq_add_neg, norm_add_of_norm_lt (by rw [norm_neg, hx₂_norm]; exact hx_le.trans_lt (by nlinarith)), hx₂_norm]
    have hLx_norm : ‖-L * (x₂ - (xℤ : ℚ_[p]))‖ = (p : ℝ) ^ 3 := by rw [norm_mul, norm_neg, hL_norm, hx₂_sub_norm]; ring
    rw [hy₂_eq, sub_eq_add_neg, norm_add_of_norm_lt (by rw [norm_neg, hLx_norm]; exact hy_le.trans_lt (by nlinarith)), hLx_norm]
  have hy₂_ne : y₂ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hy₂_norm; exact (pow_pos hp_pos 3).ne hy₂_norm
  have hmem : (2 : ℕ) • P ∈ kerReductionPadic W := by
    rw [mem_kerReductionPadic_iff]; right; rw [h2P_eq, WeierstrassCurve.Affine.Point.xCoord_some, hx₂_norm]; nlinarith
  refine ⟨hmem, ?_⟩
  let z₁ : ℤ_[p] := (2 * y₁ℤ) * ((hdx_u.unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p])
  have hz₁_u : IsUnit z₁ := (h2_u.mul hy₁_u).mul hdx_u.unit⁻¹.isUnit
  have hL_inv_eq : (p : ℚ_[p]) * (z₁ : ℚ_[p]) = L⁻¹ := by
    have hdx_qp : 3 * (xℤ : ℚ_[p]) ^ 2 + (W.a₄ : ℚ_[p]) ≠ 0 := by
      have h0 := padicInt_coe_ne_zero_of_toZMod_ne_zero (padicInt_isUnit_iff_toZMod_ne_zero.mp hdx_u)
      push_cast at h0; exact h0
    rw [hL_eq, inv_div, show (yℤ : ℚ_[p]) = (p : ℚ_[p]) * (y₁ℤ : ℚ_[p]) by rw [hy_eq]; push_cast; rfl]
    dsimp only [z₁]
    rw [PadicInt.coe_mul, padicInt_unit_inv_coe hdx_u]
    push_cast
    field_simp [hdx_qp]
    rw [show ((2 : ℤ_[p]) : ℚ_[p]) = 2 by norm_cast, show ((3 : ℤ_[p]) : ℚ_[p]) = 3 by norm_cast]
    ring
  have hnorm_le : ‖(p : ℚ_[p]) * (z₁ : ℚ_[p]) - (-x₂ / y₂)‖ ≤ (p : ℝ) ^ (-2 : ℤ) := by
    rw [show (p : ℚ_[p]) * (z₁ : ℚ_[p]) - (-x₂ / y₂) = -((yℤ : ℚ_[p]) - L * (xℤ : ℚ_[p])) / (L * y₂) by
      rw [hL_inv_eq]; field_simp [hy₂_ne, hL_ne]; rw [hy₂_eq]; ring,
      norm_div, norm_neg, norm_mul, hL_norm, hy₂_norm]
    have hnum : ‖(yℤ : ℚ_[p]) - L * (xℤ : ℚ_[p])‖ ≤ (p : ℝ) := by
      rw [sub_eq_add_neg]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hy_le.trans hp1.le)
        (by rw [norm_neg, norm_mul, hL_norm]; exact mul_le_of_le_one_right hp_pos.le hx_le))
    refine ((div_le_div_of_nonneg_right hnum (by positivity)).trans_eq ?_).trans
      (zpow_le_zpow_right₀ hp1.le (by decide : (-3 : ℤ) ≤ -2))
    rw [zpow_neg, show (p : ℝ) * (p : ℝ) ^ 3 = (p : ℝ) * (p : ℝ) ^ (3 : ℕ) by rfl]; field_simp [hp_pos.ne']
  rw [formalGroupAddEquiv_padic_toZMod_eq_div hp2 W ⟨(2 : ℕ) • P, hmem⟩ h2P_eq hnorm_le]
  exact padicInt_isUnit_iff_toZMod_ne_zero.mp hz₁_u

end Prop34ChordAndTangent

private lemma padicInt_p_dvd_of_toZMod_eq_zero {p : ℕ} [Fact p.Prime] {z : ℤ_[p]}
    (hz : z.toZMod = 0) : (p : ℤ_[p]) ∣ z := by
  rwa [← RingHom.mem_ker, PadicInt.ker_toZMod, _root_.PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton] at hz

private lemma padicInt_isUnit_toZMod_inv {p : ℕ} [Fact p.Prime] {a : ℤ_[p]} (ha : IsUnit a) :
    ((ha.unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p]).toZMod = (a.toZMod)⁻¹ := by
  have hZ := congrArg PadicInt.toZMod (padicInt_unit_mul_inv ha)
  rw [map_mul, map_one] at hZ
  exact eq_inv_of_mul_eq_one_right hZ

lemma padic_pt_eq {p : ℕ} [Fact p.Prime] {g : Polynomial ℤ} {d₁ s' w' : ℤ_[p]}
    (hw'_eq : d₁ * w' ^ 2 = (g.map (Int.castRingHom ℤ_[p])).eval s') :
    (d₁ : ℚ_[p]) * (w' : ℚ_[p]) ^ 2 = (g.map (Int.castRingHom ℚ_[p])).eval (s' : ℚ_[p]) := by
  have h1 := congrArg (fun a : ℤ_[p] ↦ (a : ℚ_[p])) hw'_eq
  rwa [PadicInt.coe_mul, PadicInt.coe_pow, padicInt_eval_coe] at h1

lemma padic_pt_eq_int {p : ℕ} [Fact p.Prime] {g : Polynomial ℤ} {d' w' : ℤ_[p]} {s : ℤ}
    (hw'_eq : d' * w' ^ 2 = ((g.eval s : ℤ) : ℤ_[p])) :
    (d' : ℚ_[p]) * (w' : ℚ_[p]) ^ 2 = (g.map (Int.castRingHom ℚ_[p])).eval (s : ℚ_[p]) := by
  rw [eval_map_intCast]; simpa using congrArg (fun a : ℤ_[p] ↦ (a : ℚ_[p])) hw'_eq

private lemma padicInt_hensel_pt_unique {Crv : HyperellipticCurveData} {p : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) {d₀ : ZMod p} (hd₀ : d₀ ≠ 0) (d₁ : ℤ_[p]) (hd₁_zmod : d₁.toZMod = d₀)
    (pt₀ : HyperellipticAffinePoint (Crv.g.map (Int.castRingHom (ZMod p))) d₀)
    (hw₀ : pt₀.w ≠ 0) {s' : ℤ_[p]} (hs' : s'.toZMod = pt₀.t) :
    ∃! w' : ℤ_[p], w'.toZMod = pt₀.w ∧
      d₁ * w' ^ 2 = (Crv.g.map (Int.castRingHom ℤ_[p])).eval s' := by
  have hg : ((Crv.g.map (Int.castRingHom ℤ_[p])).eval s').toZMod = d₁.toZMod * pt₀.w ^ 2 := by
    rw [padicInt_eval_toZMod, hs', hd₁_zmod]; exact pt₀.eq.symm
  exact padicInt_hensel_sq_mul_unique hp2 d₁ (hd₁_zmod.symm ▸ hd₀) pt₀.w hw₀ _ hg

private lemma padicInt_eval_isUnit_of_zmod {p : ℕ} [Fact p.Prime] (q : Polynomial ℤ)
    {s' : ℤ_[p]} {t₀ : ZMod p} (hs' : s'.toZMod = t₀)
    (hq : (q.map (Int.castRingHom (ZMod p))).eval t₀ ≠ 0) :
    IsUnit ((q.map (Int.castRingHom ℤ_[p])).eval s') := by
  rwa [padicInt_isUnit_iff_toZMod_ne_zero, padicInt_eval_toZMod, hs']

private lemma padicInt_eval_coe_ne_zero_of_isUnit {p : ℕ} [Fact p.Prime] (q : Polynomial ℤ)
    {s' : ℤ_[p]} (hu : IsUnit ((q.map (Int.castRingHom ℤ_[p])).eval s')) :
    (q.map (Int.castRingHom ℚ_[p])).eval (s' : ℚ_[p]) ≠ 0 := by
  rw [← padicInt_eval_coe]
  exact padicInt_coe_ne_zero_of_toZMod_ne_zero (padicInt_isUnit_iff_toZMod_ne_zero.mp hu)

private lemma padic_s_close_decomp {p : ℕ} [Fact p.Prime] {t u₀ : ℤ} {t₀ : ZMod p}
    (ht : (t : ZMod p) = t₀) {s' : ℤ_[p]}
    (hs'_close : ‖(s' : ℚ_[p]) - ((t + (p : ℤ) * u₀ : ℤ) : ℚ_[p])‖ ≤ (p : ℝ) ^ (-2 : ℤ)) :
    s'.toZMod = t₀ ∧
      ∃ u : ℤ_[p], s' = (t : ℤ_[p]) + (p : ℤ_[p]) * u ∧ u.toZMod = (u₀ : ZMod p) := by
  obtain ⟨δ, hδ⟩ := (padicInt_dvd_iff_norm_le 2 (s' - ((t + (p : ℤ) * u₀ : ℤ) : ℤ_[p]))).mpr
    (by simpa using hs'_close)
  have hs'_eq : s' = (t : ℤ_[p]) + (p : ℤ_[p]) * ((u₀ : ℤ_[p]) + (p : ℤ_[p]) * δ) := by
    have h1 : ((t + (p : ℤ) * u₀ : ℤ) : ℤ_[p]) = (t : ℤ_[p]) + (p : ℤ_[p]) * (u₀ : ℤ_[p]) := by push_cast; ring
    linear_combination hδ + h1
  refine ⟨?_, (u₀ : ℤ_[p]) + (p : ℤ_[p]) * δ, hs'_eq, by simp⟩
  simpa [ht] using congrArg PadicInt.toZMod hs'_eq

private lemma padicInt_poly_eval_taylor_p2 {p : ℕ} [Fact p.Prime] (q : Polynomial ℤ_[p]) (t₁ u s' : ℤ_[p])
    (hs' : s' = t₁ + (p : ℤ_[p]) * u) :
    ∃ e : ℤ_[p], q.eval s' = q.eval t₁ + (p : ℤ_[p]) * u * q.derivative.eval t₁ + (p : ℤ_[p]) ^ 2 * e := by
  obtain ⟨e, he⟩ := dvd_trans (⟨u ^ 2, by ring⟩ : (p : ℤ_[p]) ^ 2 ∣ ((p : ℤ_[p]) * u) ^ 2)
    (poly_eval_add_sub_taylor q t₁ ((p : ℤ_[p]) * u))
  exact ⟨e, by rw [hs']; linear_combination he⟩

private lemma padicInt_poly_deriv_toZMod {p : ℕ} [Fact p.Prime] (q : Polynomial ℤ)
    {t₁ : ℤ_[p]} {t₀ : ZMod p} (ht₁ : t₁.toZMod = t₀) :
    ((q.map (Int.castRingHom ℤ_[p])).derivative.eval t₁).toZMod =
      (q.map (Int.castRingHom (ZMod p))).derivative.eval t₀ := by
  have hm : (q.map (Int.castRingHom ℤ_[p])).derivative.map PadicInt.toZMod =
      (q.map (Int.castRingHom (ZMod p))).derivative := by
    rw [← Polynomial.derivative_map, Polynomial.map_map]; congr 2; ext n; simp
  rw [← ht₁, ← Polynomial.eval_map_apply PadicInt.toZMod, hm]

private lemma zmod_eq_of_sq_dvd_sub {p : ℕ} {s s₀ : ℤ} {t₀ : ZMod p}
    (hs₀ : (s₀ : ZMod p) = t₀) (hs_dvd : (p : ℤ) ^ 2 ∣ s - s₀) :
    (s : ZMod p) = t₀ := by
  have hmod : ((s - s₀ : ℤ) : ZMod p) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr (dvd_trans ⟨(p : ℤ), by ring⟩ hs_dvd)
  rwa [Int.cast_sub, sub_eq_zero, hs₀] at hmod

private lemma padic_close_of_sq_dvd_sub {p : ℕ} [Fact p.Prime] {s s₀ : ℤ}
    (hs_dvd : (p : ℤ) ^ 2 ∣ s - s₀) :
    ‖((s : ℤ_[p]) : ℚ_[p]) - (s₀ : ℚ_[p])‖ ≤ (p : ℝ) ^ (-2 : ℤ) := by
  have hdvd_p : (p : ℤ_[p]) ^ 2 ∣ (s : ℤ_[p]) - (s₀ : ℤ_[p]) := by
    simpa [Int.cast_sub] using map_dvd (Int.castRingHom ℤ_[p]) hs_dvd
  simpa using (padicInt_dvd_iff_norm_le 2 ((s : ℤ_[p]) - (s₀ : ℤ_[p]))).mp hdvd_p

section Prop34Morphism

variable {E : EllipticModelℤ} {Crv : HyperellipticCurveData}

section Prop34Single

variable (ϕ : OddMorphismData E Crv.g) {p : ℕ} [hp_prime : Fact p.Prime]
  (hp : ϕ.HasGoodReductionAt p) {d₀ : ZMod p} (hd₀ : d₀ ≠ 0)
include hp hd₀

/-- In **Case 3** (`xDen(t₀) = 0`), nonvanishing of `zNormFrac.num(s')` at `s' ≡ t₀ (mod p)` in `ℤ_[p]`
forces both `ϕ.xDen(s') ≠ 0` and `(rNormFrac ϕ).den(s') ≠ 0` in `ℚ_[p]`. -/
private lemma eval_zNormFrac_nonvanishing_of_s_close
    (pt₀ : HyperellipticAffinePoint (Crv.g.map (Int.castRingHom (ZMod p))) d₀)
    (hw₀ : pt₀.w ≠ 0) (hxd : (ϕ.xDenK (ZMod p)).eval pt₀.t = 0)
    (s' : ℤ_[p]) (hs'_z : s'.toZMod = pt₀.t)
    (hzn_ne : ((zNormFrac ϕ).num.map (Int.castRingHom ℚ_[p])).eval (s' : ℚ_[p]) ≠ 0) :
    (ϕ.xDenK ℚ_[p]).eval (s' : ℚ_[p]) ≠ 0 ∧
      ((rNormFrac ϕ).den.map (Int.castRingHom ℚ_[p])).eval (s' : ℚ_[p]) ≠ 0 := by
  let R := rNormFrac ϕ
  let Z := zNormFrac ϕ
  let sQ : ℚ_[p] := (s' : ℚ_[p])
  let L : Polynomial ℚ_[p] := X - C sQ
  have hL_irr : Irreducible L := Polynomial.irreducible_X_sub_C sQ
  have hfm_L : ∀ q : Polynomial ℚ_[p], q ≠ 0 → FiniteMultiplicity L q :=
    fun q hq ↦ .of_not_isUnit hL_irr.not_isUnit hq
  have hxden_ne : ϕ.xDenK ℚ_[p] ≠ 0 := padic_xDenK_ne_zero ϕ
  have hrden_ne : R.den.map (Int.castRingHom ℚ_[p]) ≠ 0 :=
    (Polynomial.map_ne_zero_iff Int.cast_injective).mpr R.den_ne_zero
  have hrnum_ne : R.num.map (Int.castRingHom ℚ_[p]) ≠ 0 :=
    (Polynomial.map_ne_zero_iff Int.cast_injective).mpr (R.num_ne_zero (rNormFrac_m_ne_zero ϕ))
  have hxnum_ne : ϕ.xNumK ℚ_[p] ≠ 0 := by
    rw [OddMorphismData.xNumK, Polynomial.map_ne_zero_iff Int.cast_injective]; exact xNum_ne_zero ϕ
  have hznum_ne : Z.num.map (Int.castRingHom ℚ_[p]) ≠ 0 :=
    (Polynomial.map_ne_zero_iff Int.cast_injective).mpr (Z.num_ne_zero (zNormFrac_m_ne_zero ϕ))
  have hzden_ne : Z.den.map (Int.castRingHom ℚ_[p]) ≠ 0 :=
    (Polynomial.map_ne_zero_iff Int.cast_injective).mpr Z.den_ne_zero
  have hg_ne : Crv.g.map (Int.castRingHom ℚ_[p]) ≠ 0 :=
    (Polynomial.map_ne_zero_iff Int.cast_injective).mpr Crv.g_ne_zero
  have hlift_ne : ∀ q : Polynomial ℤ,
      (q.map (Int.castRingHom (ZMod p))).eval pt₀.t ≠ 0 →
      (q.map (Int.castRingHom ℚ_[p])).eval sQ ≠ 0 := fun q hq h0 ↦ by
    have hs_eq : (q.map (Int.castRingHom ℤ_[p])).eval s' = 0 :=
      Subtype.ext (by rw [padicInt_eval_coe]; exact h0)
    exact hq (by simpa [padicInt_eval_toZMod, hs'_z] using congrArg PadicInt.toZMod hs_eq)
  have hxn_zm : (ϕ.xNumK (ZMod p)).eval pt₀.t ≠ 0 := by
    rcases hp.coprime_zmod with ⟨u, v, huv⟩
    have hev := congrArg (Polynomial.eval pt₀.t) huv
    simp only [Polynomial.eval_add, Polynomial.eval_mul, hxd, mul_zero, add_zero, Polynomial.eval_one] at hev
    intro hx0; rw [hx0, mul_zero] at hev; exact one_ne_zero hev.symm
  have hzden_ev : (Z.den.map (Int.castRingHom ℚ_[p])).eval sQ ≠ 0 :=
    hlift_ne Z.den (zNormFrac_eval_of_xDen_eq_zero ϕ hp (ZMod p) hxd).2
  have hxnum_ev : (ϕ.xNumK ℚ_[p]).eval sQ ≠ 0 := hlift_ne ϕ.xNum hxn_zm
  have hg_ev : (Crv.g.map (Int.castRingHom ℚ_[p])).eval sQ ≠ 0 :=
    hlift_ne Crv.g (by rw [← pt₀.eq]; exact mul_ne_zero hd₀ (pow_ne_zero 2 hw₀))
  let Ppoly : Polynomial ℤ := ϕ.xNum ^ 3 + Polynomial.C E.a * ϕ.xNum * ϕ.xDen ^ 2 + Polynomial.C E.b * ϕ.xDen ^ 3
  have hP_ev : (Ppoly.map (Int.castRingHom ℚ_[p])).eval sQ ≠ 0 := by
    refine hlift_ne Ppoly ?_
    simp only [Ppoly, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C]
    rw [← OddMorphismData.xNumK, ← OddMorphismData.xDenK, hxd, zero_pow two_ne_zero,
      zero_pow three_ne_zero, mul_zero, mul_zero, add_zero, add_zero]
    exact pow_ne_zero 3 hxn_zm
  have hP_ne : Ppoly.map (Int.castRingHom ℚ_[p]) ≠ 0 := fun h0 ↦ hP_ev (by rw [h0, Polynomial.eval_zero])
  have hxden_not_ev : (ϕ.xDenK ℚ_[p]).eval sQ ≠ 0 := by
    intro hxd_sQ
    have hL_dvd_x : L ∣ ϕ.xDenK ℚ_[p] := Polynomial.dvd_iff_isRoot.mpr hxd_sQ
    have hx_dvd_b0 : ϕ.xDenK ℚ_[p] ∣ R.b₀.map (Int.castRingHom ℚ_[p]) := by
      obtain ⟨Q, hQ⟩ := rNormFrac_xDen_dvd_b0_rat Crv ϕ hp.coprime_rat
      refine ⟨Q.map (algebraMap ℚ ℚ_[p]), ?_⟩
      have hQ' := congrArg (Polynomial.map (algebraMap ℚ ℚ_[p])) hQ
      simp only [Polynomial.map_mul, OddMorphismData.xDenK, Polynomial.map_map] at hQ' ⊢
      convert hQ' using 2 <;> (ext n; simp)
    have hcop_ab : IsCoprime (R.a₀.map (Int.castRingHom ℚ_[p])) (R.b₀.map (Int.castRingHom ℚ_[p])) := by
      convert R.hcop_ab.map (Polynomial.mapRingHom (algebraMap ℚ ℚ_[p])) using 1 <;>
        (rw [Polynomial.coe_mapRingHom, Polynomial.map_map]; congr 1)
    have hrnum_ev : (R.num.map (Int.castRingHom ℚ_[p])).eval sQ ≠ 0 := by
      intro hr0
      have hL_dvd_num : L ∣ R.num.map (Int.castRingHom ℚ_[p]) := Polynomial.dvd_iff_isRoot.mpr hr0
      have hL_dvd_a0 : L ∣ R.a₀.map (Int.castRingHom ℚ_[p]) := by
        rw [show R.num.map (Int.castRingHom ℚ_[p]) =
          Polynomial.C (R.m : ℚ_[p]) * R.a₀.map (Int.castRingHom ℚ_[p]) by
          simp [NormalizedFrac.num, Polynomial.map_mul]] at hL_dvd_num
        exact (hL_irr.prime.dvd_or_dvd hL_dvd_num).resolve_left fun h ↦ hL_irr.not_isUnit
          (isUnit_of_dvd_unit h (Polynomial.isUnit_C.mpr (Int.cast_ne_zero.mpr (rNormFrac_m_ne_zero ϕ)).isUnit))
      rcases hcop_ab with ⟨u, v, huv⟩
      exact hL_irr.not_isUnit (isUnit_of_dvd_one
        (huv ▸ dvd_add (hL_dvd_a0.mul_left u) ((hL_dvd_x.trans hx_dvd_b0).mul_left v)))
    have hpoly_eq : Ppoly.map (Int.castRingHom ℚ_[p]) * (R.den.map (Int.castRingHom ℚ_[p])) ^ 2 =
        Crv.g.map (Int.castRingHom ℚ_[p]) * (R.num.map (Int.castRingHom ℚ_[p])) ^ 2 *
          ϕ.xDenK ℚ_[p] ^ 3 := by
      simpa [Ppoly, R, OddMorphismData.xNumK, OddMorphismData.xDenK,
        Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C] using
        congrArg (Polynomial.map (Int.castRingHom ℚ_[p])) (rNormFrac_poly_eq_int ϕ)
    have hz_eq : Z.num.map (Int.castRingHom ℚ_[p]) *
          (ϕ.xDenK ℚ_[p] * R.num.map (Int.castRingHom ℚ_[p])) =
        (-ϕ.xNumK ℚ_[p] * R.den.map (Int.castRingHom ℚ_[p])) *
          Z.den.map (Int.castRingHom ℚ_[p]) := by
      simpa [Z, R, NormalizedFrac.num, NormalizedFrac.den, OddMorphismData.xNumK,
        OddMorphismData.xDenK, Polynomial.map_mul, Polynomial.map_neg] using
        congrArg (Polynomial.map (Int.castRingHom ℚ_[p])) Z.heq
    have hm_zero : ∀ {q : Polynomial ℚ_[p]}, q.eval sQ ≠ 0 → multiplicity L q = 0 :=
      fun hq_ev ↦ multiplicity_eq_zero_of_not_dvd fun hd ↦ hq_ev (Polynomial.dvd_iff_isRoot.mp hd)
    have hmult1 := congrArg (multiplicity L) hpoly_eq
    have hfmP := hfm_L _ hP_ne; have hfmRd := hfm_L _ hrden_ne
    have hfmG := hfm_L _ hg_ne; have hfmRn := hfm_L _ hrnum_ne; have hfmXd := hfm_L _ hxden_ne
    rw [multiplicity_mul hL_irr.prime (hL_irr.prime.finiteMultiplicity_mul hfmP (hfmRd.pow hL_irr.prime)),
      multiplicity_pow hL_irr.prime, hm_zero hP_ev, zero_add,
      multiplicity_mul hL_irr.prime
        (hL_irr.prime.finiteMultiplicity_mul (hL_irr.prime.finiteMultiplicity_mul hfmG (hfmRn.pow hL_irr.prime))
          (hfmXd.pow hL_irr.prime)),
      multiplicity_mul hL_irr.prime (hL_irr.prime.finiteMultiplicity_mul hfmG (hfmRn.pow hL_irr.prime)),
      multiplicity_pow hL_irr.prime, multiplicity_pow hL_irr.prime,
      hm_zero hg_ev, hm_zero hrnum_ev, zero_add, mul_zero, zero_add] at hmult1
    have hmult2 := congrArg (multiplicity L) hz_eq
    have hfmZn := hfm_L _ hznum_ne; have hfmXn := hfm_L _ (neg_ne_zero.mpr hxnum_ne); have hfmZd := hfm_L _ hzden_ne
    rw [multiplicity_mul hL_irr.prime (hL_irr.prime.finiteMultiplicity_mul hfmZn (hL_irr.prime.finiteMultiplicity_mul hfmXd hfmRn)),
      multiplicity_mul hL_irr.prime (hL_irr.prime.finiteMultiplicity_mul hfmXd hfmRn),
      multiplicity_mul hL_irr.prime (hL_irr.prime.finiteMultiplicity_mul (hL_irr.prime.finiteMultiplicity_mul hfmXn hfmRd) hfmZd),
      multiplicity_mul hL_irr.prime (hL_irr.prime.finiteMultiplicity_mul hfmXn hfmRd),
      hm_zero hzn_ne, hm_zero hrnum_ev, hm_zero (by simpa using hxnum_ev : (-ϕ.xNumK ℚ_[p]).eval sQ ≠ 0),
      hm_zero hzden_ev] at hmult2
    simp only [add_zero] at hmult2
    have hm_x_ge1 : 1 ≤ multiplicity L (ϕ.xDenK ℚ_[p]) := hfmXd.pow_dvd_iff_le_multiplicity.mp (by simpa using hL_dvd_x)
    omega
  refine ⟨hxden_not_ev, fun hrd_0 ↦ ?_⟩
  obtain ⟨Q, hQ⟩ := rNormFrac_b0_dvd_xDen_sq Crv ϕ hp.coprime_rat
  have hb0_ev : (R.b₀.map (Int.castRingHom ℚ_[p])).eval sQ = 0 := by
    rw [show R.den.map (Int.castRingHom ℚ_[p]) =
      Polynomial.C (R.n : ℚ_[p]) * R.b₀.map (Int.castRingHom ℚ_[p]) by simp [NormalizedFrac.den, Polynomial.map_mul],
      Polynomial.eval_mul, Polynomial.eval_C] at hrd_0
    exact (mul_eq_zero.mp hrd_0).resolve_left (Nat.cast_ne_zero.mpr R.hn_pos.ne')
  have hQ_qp : ϕ.xDenK ℚ_[p] ^ 2 = R.b₀.map (Int.castRingHom ℚ_[p]) * Q.map (Int.castRingHom ℚ_[p]) := by
    simpa [Polynomial.map_mul, Polynomial.map_pow, OddMorphismData.xDenK] using
      congrArg (Polynomial.map (Int.castRingHom ℚ_[p])) hQ
  have hxsq := congrArg (Polynomial.eval sQ) hQ_qp
  rw [Polynomial.eval_pow, Polynomial.eval_mul, hb0_ev, zero_mul] at hxsq
  exact hxden_not_ev (eq_zero_of_pow_eq_zero hxsq)

private lemma nsmul_evalPointPadic_mem_ker (d₁ : ℤ_[p]) (hd₁_zmod : d₁.toZMod = d₀)
    (pt₀ : HyperellipticAffinePoint (Crv.g.map (Int.castRingHom (ZMod p))) d₀)
    {s' w' : ℤ_[p]} (hs' : s'.toZMod = pt₀.t) (hw' : w'.toZMod = pt₀.w)
    (hw'_eq : d₁ * w' ^ 2 = (Crv.g.map (Int.castRingHom ℤ_[p])).eval s') :
    haveI : (E.toWeierstrassCurve ℚ_[p]).IsElliptic := E.isElliptic_of_charZero
    haveI : (E.toWeierstrassCurve (ZMod p)).IsElliptic := E.isElliptic_zmod hp.elliptic_good
    haveI : (E.twistCurve (d₁ : ℚ_[p])).IsElliptic :=
      isElliptic_twist_of_isElliptic E (padicInt_coe_ne_zero_of_toZMod_ne_zero (hd₁_zmod.symm ▸ hd₀))
    haveI : (E.twistCurve d₀).IsElliptic := isElliptic_twist_of_isElliptic E hd₀
    haveI : ((E.twistCurve d₁).map PadicInt.toZMod).IsElliptic := by
      rw [twistCurve_map_toZMod_eq]
      exact E.isElliptic_twist_zmod hp.elliptic_good (hd₁_zmod.symm ▸ hd₀)
    let ptQp : HyperellipticAffinePoint (Crv.g.map (Int.castRingHom ℚ_[p])) (d₁ : ℚ_[p]) :=
      ⟨(s' : ℚ_[p]), (w' : ℚ_[p]), padic_pt_eq hw'_eq⟩
    let Q₁ : ((E.twistCurve d₁) ⁄ ℚ_[p]).toAffine.Point :=
      AddEquiv.cast (M := fun V : WeierstrassCurve ℚ_[p] ↦ V.toAffine.Point)
        (twistCurve_baseChange_padicInt_eq E d₁).symm
        (evalPointPadic ϕ hp (padicInt_coe_ne_zero_of_toZMod_ne_zero (hd₁_zmod.symm ▸ hd₀)) ptQp)
    Nat.card (E.twistCurve d₀).toAffine.Point • Q₁ ∈ kerReductionPadic (E.twistCurve d₁) := by
  have : (E.toWeierstrassCurve (ZMod p)).IsElliptic := E.isElliptic_zmod hp.elliptic_good
  have : (E.twistCurve (d₁ : ℚ_[p])).IsElliptic :=
    isElliptic_twist_of_isElliptic E (padicInt_coe_ne_zero_of_toZMod_ne_zero (hd₁_zmod.symm ▸ hd₀))
  have : (E.twistCurve d₀).IsElliptic := isElliptic_twist_of_isElliptic E hd₀
  have : (E.twistCurve d₁.toZMod).IsElliptic := isElliptic_twist_of_isElliptic E (hd₁_zmod.symm ▸ hd₀)
  have : ((E.twistCurve d₁).map PadicInt.toZMod).IsElliptic := isElliptic_twist_map_toZMod E hp.elliptic_good (hd₁_zmod.symm ▸ hd₀)
  have : Finite (E.twistCurve d₀).toAffine.Point := finite_point_of_finite (E.twistCurve d₀)
  let : Fintype (E.twistCurve d₀).toAffine.Point := Fintype.ofFinite _
  let ptℤ : HyperellipticAffinePoint (Crv.g.map (Int.castRingHom ℤ_[p])) d₁ := ⟨s', w', hw'_eq⟩
  have hred := padicReductionHom_evalPointPadic ϕ hp (hd₁_zmod.symm ▸ hd₀) ptℤ
  have hcast_pt := evalPointZMod_cast_twist ϕ hp (hd₁_zmod.symm ▸ hd₀) hd₀ hd₁_zmod
    ⟨s'.toZMod, w'.toZMod, by simpa [padicInt_eval_toZMod] using congrArg PadicInt.toZMod ptℤ.eq⟩
    pt₀ hs' hw'
  let N := Nat.card (E.twistCurve d₀).toAffine.Point
  have hcard0 : N • evalPointZMod ϕ hp hd₀ pt₀ = 0 := by
    rw [show N = Fintype.card (E.twistCurve d₀).toAffine.Point from Nat.card_eq_fintype_card]; exact card_nsmul_eq_zero
  change padicReductionHom (E.twistCurve d₁) (N • _) = 0
  rw [map_nsmul]
  let c₁ := AddEquiv.cast (M := fun V : WeierstrassCurve (ZMod p) ↦ V.toAffine.Point) (twistCurve_map_toZMod_eq E d₁)
  let c₂ := AddEquiv.cast (M := fun V : WeierstrassCurve (ZMod p) ↦ V.toAffine.Point) (congrArg E.twistCurve hd₁_zmod)
  apply c₁.injective; apply c₂.injective
  rw [map_zero, map_zero, map_nsmul, map_nsmul]
  dsimp only [c₁, c₂]; dsimp only [ptℤ] at hred
  rw [hred, hcast_pt, hcard0]

private abbrev Prop34BaseClaim (d₁ : ℤ_[p]) (hd₁_zmod : d₁.toZMod = d₀)
    (pt₀ : HyperellipticAffinePoint (Crv.g.map (Int.castRingHom (ZMod p))) d₀) : Prop :=
  ∃ s₀ : ℤ, (s₀ : ZMod p) = pt₀.t ∧
    ∀ s' : ℤ_[p], ‖(s' : ℚ_[p]) - (s₀ : ℚ_[p])‖ ≤ (p : ℝ) ^ (-2 : ℤ) →
      ∃ (w' : ℤ_[p]) (_hw'_z : w'.toZMod = pt₀.w)
        (hw'_eq : d₁ * w' ^ 2 = (Crv.g.map (Int.castRingHom ℤ_[p])).eval s'),
        let : (E.toWeierstrassCurve ℚ_[p]).IsElliptic := E.isElliptic_of_charZero
        let : (E.toWeierstrassCurve (ZMod p)).IsElliptic := E.isElliptic_zmod hp.elliptic_good
        let : (E.twistCurve (d₁ : ℚ_[p])).IsElliptic :=
          isElliptic_twist_of_isElliptic E (padicInt_coe_ne_zero_of_toZMod_ne_zero (hd₁_zmod.symm ▸ hd₀))
        let : (E.twistCurve d₁.toZMod).IsElliptic :=
          isElliptic_twist_of_isElliptic E (hd₁_zmod.symm ▸ hd₀)
        let : ((E.twistCurve d₁).map PadicInt.toZMod).IsElliptic := by
          rw [twistCurve_map_toZMod_eq]
          exact E.isElliptic_twist_zmod hp.elliptic_good (hd₁_zmod.symm ▸ hd₀)
        let ptQp : HyperellipticAffinePoint (Crv.g.map (Int.castRingHom ℚ_[p])) (d₁ : ℚ_[p]) :=
          ⟨(s' : ℚ_[p]), (w' : ℚ_[p]), padic_pt_eq hw'_eq⟩
        let Q₁ : ((E.twistCurve d₁) ⁄ ℚ_[p]).toAffine.Point :=
          AddEquiv.cast (M := fun V : WeierstrassCurve ℚ_[p] ↦ V.toAffine.Point)
            (twistCurve_baseChange_padicInt_eq E d₁).symm
            (evalPointPadic ϕ hp (padicInt_coe_ne_zero_of_toZMod_ne_zero (hd₁_zmod.symm ▸ hd₀)) ptQp)
        ∃ hmem : Nat.card (E.twistCurve d₀).toAffine.Point • Q₁ ∈
            kerReductionPadic (E.twistCurve d₁),
          (formalGroupAddEquivPadic (prime_ne_two_of_elliptic_good hp.elliptic_good)
            (E.twistCurve d₁) ⟨_, hmem⟩).toZMod ≠ 0

private lemma evalPointPadic_cast_some_of_xDen_ne (d₁ : ℤ_[p]) (hd₁_zmod : d₁.toZMod = d₀)
    (pt₀ : HyperellipticAffinePoint (Crv.g.map (Int.castRingHom (ZMod p))) d₀)
    (hxd : (ϕ.xDenK (ZMod p)).eval pt₀.t ≠ 0)
    (s' w' : ℤ_[p]) (hs' : s'.toZMod = pt₀.t)
    (hw'_eq : d₁ * w' ^ 2 = (Crv.g.map (Int.castRingHom ℤ_[p])).eval s') :
    let R := rNormFrac ϕ
    have hd₁_qp : (d₁ : ℚ_[p]) ≠ 0 := padicInt_coe_ne_zero_of_toZMod_ne_zero (hd₁_zmod.symm ▸ hd₀)
    have : (E.twistCurve (d₁ : ℚ_[p])).IsElliptic := isElliptic_twist_of_isElliptic E hd₁_qp
    ∃ (hxD_u : IsUnit ((ϕ.xDenK ℤ_[p]).eval s'))
      (hrD_u : IsUnit ((R.den.map (Int.castRingHom ℤ_[p])).eval s'))
      (h_bc : ((E.twistCurve d₁) ⁄ ℚ_[p]).toAffine.Nonsingular
        (((d₁ * (ϕ.xNumK ℤ_[p]).eval s' * ((hxD_u.unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) : ℤ_[p]) : ℚ_[p]))
        (((d₁ ^ 2 * (R.num.map (Int.castRingHom ℤ_[p])).eval s' *
            ((hrD_u.unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * w' : ℤ_[p]) : ℚ_[p]))),
      AddEquiv.cast (M := fun V : WeierstrassCurve ℚ_[p] ↦ V.toAffine.Point)
        (twistCurve_baseChange_padicInt_eq E d₁).symm
        (evalPointPadic ϕ hp hd₁_qp ⟨(s' : ℚ_[p]), (w' : ℚ_[p]), padic_pt_eq hw'_eq⟩) =
        .some
          (((d₁ * (ϕ.xNumK ℤ_[p]).eval s' * ((hxD_u.unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) : ℤ_[p]) : ℚ_[p]))
          (((d₁ ^ 2 * (R.num.map (Int.castRingHom ℤ_[p])).eval s' *
            ((hrD_u.unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * w' : ℤ_[p]) : ℚ_[p]))
          h_bc := by
  let R := rNormFrac ϕ
  have hd₁_qp : (d₁ : ℚ_[p]) ≠ 0 := padicInt_coe_ne_zero_of_toZMod_ne_zero (hd₁_zmod.symm ▸ hd₀)
  have : (E.twistCurve (d₁ : ℚ_[p])).IsElliptic := isElliptic_twist_of_isElliptic E hd₁_qp
  have hrden_zmod : (R.den.map (Int.castRingHom (ZMod p))).eval pt₀.t ≠ 0 :=
    (rNormFrac_den_eval_eq_zero_iff ϕ hp (ZMod p) pt₀.t).not.mpr hxd
  have hxD_u : IsUnit ((ϕ.xDenK ℤ_[p]).eval s') := padicInt_eval_isUnit_of_zmod ϕ.xDen hs' hxd
  have hrD_u : IsUnit ((R.den.map (Int.castRingHom ℤ_[p])).eval s') := padicInt_eval_isUnit_of_zmod R.den hs' hrden_zmod
  have hxD_qp : (ϕ.xDenK ℚ_[p]).eval (s' : ℚ_[p]) ≠ 0 := padicInt_eval_coe_ne_zero_of_isUnit ϕ.xDen hxD_u
  have hrD_qp : (R.den.map (Int.castRingHom ℚ_[p])).eval (s' : ℚ_[p]) ≠ 0 := padicInt_eval_coe_ne_zero_of_isUnit R.den hrD_u
  have hrD_poly : R.den.map (Int.castRingHom ℚ_[p]) ≠ 0 := fun h0 ↦ hrD_qp (by rw [h0, Polynomial.eval_zero])
  let ptQp : HyperellipticAffinePoint (Crv.g.map (Int.castRingHom ℚ_[p])) (d₁ : ℚ_[p]) :=
    ⟨(s' : ℚ_[p]), (w' : ℚ_[p]), padic_pt_eq hw'_eq⟩
  obtain ⟨hns, hpt⟩ := evalPointPadic_eq_some_of_frac ϕ hp hd₁_qp R.heq' hrD_poly ptQp hxD_qp hrD_qp
  let xℤ := d₁ * (ϕ.xNumK ℤ_[p]).eval s' * ((hxD_u.unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p])
  let yℤ := d₁ ^ 2 * (R.num.map (Int.castRingHom ℤ_[p])).eval s' * ((hrD_u.unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * w'
  have hx_eq : (d₁ : ℚ_[p]) * ((ϕ.xNumK ℚ_[p]).eval (s' : ℚ_[p]) / (ϕ.xDenK ℚ_[p]).eval (s' : ℚ_[p])) =
      (xℤ : ℚ_[p]) := by
    dsimp only [xℤ, OddMorphismData.xNumK, OddMorphismData.xDenK] at hxD_u ⊢
    rw [PadicInt.coe_mul, PadicInt.coe_mul, padicInt_unit_inv_coe hxD_u, div_eq_mul_inv]
    simp only [padicInt_eval_coe]; ring
  have hy_eq : (d₁ : ℚ_[p]) ^ 2 * ((R.num.map (Int.castRingHom ℚ_[p])).eval (s' : ℚ_[p]) /
      (R.den.map (Int.castRingHom ℚ_[p])).eval (s' : ℚ_[p])) * (w' : ℚ_[p]) = (yℤ : ℚ_[p]) := by
    simp only [yℤ, PadicInt.coe_mul, PadicInt.coe_pow, padicInt_eval_coe,
      padicInt_unit_inv_coe hrD_u, div_eq_mul_inv]; ring
  have hns_int : (E.twistCurve (d₁ : ℚ_[p])).toAffine.Nonsingular (xℤ : ℚ_[p]) (yℤ : ℚ_[p]) := hx_eq ▸ hy_eq ▸ hns
  obtain ⟨h_bc, hcast⟩ := addEquiv_cast_point_some (twistCurve_baseChange_padicInt_eq E d₁).symm hns_int
  refine ⟨hxD_u, hrD_u, h_bc, ?_⟩
  rw [hpt, show WeierstrassCurve.Affine.Point.some
        ((d₁ : ℚ_[p]) * ((ϕ.xNumK ℚ_[p]).eval ptQp.t / (ϕ.xDenK ℚ_[p]).eval ptQp.t))
        ((d₁ : ℚ_[p]) ^ 2 * ((R.num.map (Int.castRingHom ℚ_[p])).eval ptQp.t /
          (R.den.map (Int.castRingHom ℚ_[p])).eval ptQp.t) * ptQp.w) hns =
      .some (xℤ : ℚ_[p]) (yℤ : ℚ_[p]) hns_int by simp [ptQp, hx_eq, hy_eq]]
  exact hcast

section Prop34Canon

variable (d₁ : ℤ_[p]) (hd₁_zmod : d₁.toZMod = d₀)
  (pt₀ : HyperellipticAffinePoint (Crv.g.map (Int.castRingHom (ZMod p))) d₀)
  (hw₀ : pt₀.w ≠ 0)
include hw₀

private lemma prop_3_4_case1
    (hxd : (ϕ.xDenK (ZMod p)).eval pt₀.t ≠ 0)
    (hrn : ((rNormFrac ϕ).num.map (Int.castRingHom (ZMod p))).eval pt₀.t ≠ 0)
    (hunr : ϕ.IsUnramifiedAt hp hd₀ pt₀)
    (hp_ndvd : ¬ p ∣ Nat.card (E.twistCurve d₀).toAffine.Point) :
    Prop34BaseClaim ϕ hp hd₀ d₁ hd₁_zmod pt₀ := by
  have hp2 := prime_ne_two_of_elliptic_good hp.elliptic_good
  have hd₁_neZ : d₁.toZMod ≠ 0 := hd₁_zmod.symm ▸ hd₀
  have : (E.toWeierstrassCurve (ZMod p)).IsElliptic := E.isElliptic_zmod hp.elliptic_good
  have : (E.twistCurve d₀).IsElliptic := isElliptic_twist_of_isElliptic E hd₀
  have : (E.twistCurve (d₁ : ℚ_[p])).IsElliptic := isElliptic_twist_of_isElliptic E (padicInt_coe_ne_zero_of_toZMod_ne_zero hd₁_neZ)
  have : (E.twistCurve d₁.toZMod).IsElliptic := isElliptic_twist_of_isElliptic E hd₁_neZ
  have : ((E.twistCurve d₁).map PadicInt.toZMod).IsElliptic := isElliptic_twist_map_toZMod E hp.elliptic_good hd₁_neZ
  have : ((E.twistCurve d₁) ⁄ ℚ_[p]).IsElliptic := isElliptic_padic_of_isElliptic_map_toZMod _
  have hderiv_ne := (isUnramifiedAt_iff_case1 ϕ hp hd₀ pt₀ hw₀ hxd hrn).mp hunr
  let R := rNormFrac ϕ
  have hrden_zmod : (R.den.map (Int.castRingHom (ZMod p))).eval pt₀.t ≠ 0 :=
    (rNormFrac_den_eval_eq_zero_iff ϕ hp (ZMod p) pt₀.t).not.mpr hxd
  let N := Nat.card (E.twistCurve d₀).toAffine.Point
  have hN_zp : (N : ZMod p) ≠ 0 := fun h0 ↦ hp_ndvd ((ZMod.natCast_eq_zero_iff N p).mp h0)
  let t : ℤ := (pt₀.t.val : ℤ)
  have ht_zmod : (t : ZMod p) = pt₀.t := by simp [t]
  let t₁ : ℤ_[p] := (t : ℤ_[p])
  have ht₁_zmod : t₁.toZMod = pt₀.t := by simp [t₁, ht_zmod]
  obtain ⟨w₁, ⟨hw₁_z, hw₁_eq⟩, _⟩ := padicInt_hensel_pt_unique hp2 hd₀ d₁ hd₁_zmod pt₀ hw₀ ht₁_zmod
  obtain ⟨hxD1_u, hrD1_u, h_bc1, hQ_t1⟩ :=
    evalPointPadic_cast_some_of_xDen_ne ϕ hp hd₀ d₁ hd₁_zmod pt₀ hxd t₁ w₁ ht₁_zmod hw₁_eq
  let x₁ℤ := d₁ * (ϕ.xNumK ℤ_[p]).eval t₁ * ((hxD1_u.unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p])
  let y₁ℤ := d₁ ^ 2 * (R.num.map (Int.castRingHom ℤ_[p])).eval t₁ * ((hrD1_u.unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * w₁
  let Q_t1 : ((E.twistCurve d₁) ⁄ ℚ_[p]).toAffine.Point := .some (x₁ℤ : ℚ_[p]) (y₁ℤ : ℚ_[p]) h_bc1
  have hNt1_mem : N • Q_t1 ∈ kerReductionPadic (E.twistCurve d₁) := by
    dsimp only [Q_t1]; rw [← hQ_t1]; exact nsmul_evalPointPadic_mem_ker ϕ hp hd₀ d₁ hd₁_zmod pt₀ ht₁_zmod hw₁_z hw₁_eq
  let a₀ := (formalGroupAddEquivPadic hp2 (E.twistCurve d₁) ⟨N • Q_t1, hNt1_mem⟩).toZMod
  let u₀ : ℤ := if a₀ = 0 then 1 else 0
  let s₀ : ℤ := t + (p : ℤ) * u₀
  have hs₀_zmod : (s₀ : ZMod p) = pt₀.t := by simp [s₀, ht_zmod]
  refine ⟨s₀, hs₀_zmod, fun s' hs'_close ↦ ?_⟩
  obtain ⟨hs'_zmod, u, hs'_eq, hu_zmod⟩ := padic_s_close_decomp ht_zmod hs'_close
  obtain ⟨w', ⟨hw'_z, hw'_eq⟩, _⟩ := padicInt_hensel_pt_unique hp2 hd₀ d₁ hd₁_zmod pt₀ hw₀ hs'_zmod
  obtain ⟨hxDs_u, hrDs_u, h_bc_s, hQ_s⟩ :=
    evalPointPadic_cast_some_of_xDen_ne ϕ hp hd₀ d₁ hd₁_zmod pt₀ hxd s' w' hs'_zmod hw'_eq
  let x₂ℤ := d₁ * (ϕ.xNumK ℤ_[p]).eval s' * ((hxDs_u.unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p])
  let y₂ℤ := d₁ ^ 2 * (R.num.map (Int.castRingHom ℤ_[p])).eval s' * ((hrDs_u.unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * w'
  let ptQp : HyperellipticAffinePoint (Crv.g.map (Int.castRingHom ℚ_[p])) (d₁ : ℚ_[p]) :=
    ⟨(s' : ℚ_[p]), (w' : ℚ_[p]), padic_pt_eq hw'_eq⟩
  let Q₁ := AddEquiv.cast (M := fun V : WeierstrassCurve ℚ_[p] ↦ V.toAffine.Point)
    (twistCurve_baseChange_padicInt_eq E d₁).symm (evalPointPadic ϕ hp (padicInt_coe_ne_zero_of_toZMod_ne_zero hd₁_neZ) ptQp)
  have hQ₁_eq : Q₁ = .some (x₂ℤ : ℚ_[p]) (y₂ℤ : ℚ_[p]) h_bc_s := hQ_s
  have hNs'_mem : N • Q₁ ∈ kerReductionPadic (E.twistCurve d₁) :=
    nsmul_evalPointPadic_mem_ker ϕ hp hd₀ d₁ hd₁_zmod pt₀ hs'_zmod hw'_z hw'_eq
  have hy₁_zmod : y₁ℤ.toZMod ≠ 0 := by
    simp only [y₁ℤ, map_mul, map_pow, hd₁_zmod, hw₁_z, padicInt_isUnit_toZMod_inv hrD1_u,
      padicInt_eval_toZMod, ht₁_zmod]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hd₀) hrn) (inv_ne_zero hrden_zmod)) hw₀
  have hx_close : ‖((x₂ℤ - x₁ℤ : ℤ_[p]) : ℚ_[p])‖ ≤ (p : ℝ)⁻¹ :=
    (padicInt_norm_le_inv_iff_toZMod_eq_zero _).mpr (by
      simp only [x₂ℤ, x₁ℤ, map_sub, map_mul, padicInt_isUnit_toZMod_inv hxDs_u,
        padicInt_isUnit_toZMod_inv hxD1_u]
      simp only [OddMorphismData.xNumK, OddMorphismData.xDenK, padicInt_eval_toZMod, hs'_zmod,
        ht₁_zmod, sub_self])
  have hy_close : ‖((y₂ℤ - y₁ℤ : ℤ_[p]) : ℚ_[p])‖ ≤ (p : ℝ)⁻¹ :=
    (padicInt_norm_le_inv_iff_toZMod_eq_zero _).mpr (by
      simp only [y₂ℤ, y₁ℤ, map_sub, map_mul, map_pow, hw'_z, hw₁_z, padicInt_isUnit_toZMod_inv hrDs_u,
        padicInt_isUnit_toZMod_inv hrD1_u, padicInt_eval_toZMod, hs'_zmod, ht₁_zmod, sub_self])
  let xN_p := ϕ.xNumK ℤ_[p]; let xD_p := ϕ.xDenK ℤ_[p]
  let dx₀ℤ := d₁ * (xN_p.derivative.eval t₁ * xD_p.eval t₁ -
    xN_p.eval t₁ * xD_p.derivative.eval t₁) * ((hxD1_u.unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) ^ 2
  let dxℤ := u * dx₀ℤ
  have hdx_dvd : (p : ℤ_[p]) ^ 2 ∣ (x₂ℤ - x₁ℤ) - (p : ℤ_[p]) * dxℤ := by
    obtain ⟨eN, heN⟩ := padicInt_poly_eval_taylor_p2 xN_p t₁ u s' hs'_eq
    obtain ⟨eD, heD⟩ := padicInt_poly_eval_taylor_p2 xD_p t₁ u s' hs'_eq
    have hinv_s := padicInt_unit_mul_inv hxDs_u
    have hinv_t1 := padicInt_unit_mul_inv hxD1_u
    have hx2' : xD_p.eval s' * x₂ℤ = d₁ * xN_p.eval s' := by
      dsimp only [x₂ℤ, xN_p, xD_p]; linear_combination (d₁ * xN_p.eval s') * hinv_s
    have hx1' : xD_p.eval t₁ * x₁ℤ = d₁ * xN_p.eval t₁ := by
      dsimp only [x₁ℤ, xN_p, xD_p]; linear_combination (d₁ * xN_p.eval t₁) * hinv_t1
    have hdx' : xD_p.eval t₁ ^ 2 * dxℤ =
        u * d₁ * (xN_p.derivative.eval t₁ * xD_p.eval t₁ - xN_p.eval t₁ * xD_p.derivative.eval t₁) := by
      have hsq : xD_p.eval t₁ ^ 2 * ((hxD1_u.unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) ^ 2 = 1 := by
        calc _ = (xD_p.eval t₁ * ((hxD1_u.unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p])) ^ 2 := by ring
          _ = 1 := by rw [hinv_t1, one_pow]
      dsimp only [dxℤ, dx₀ℤ]; linear_combination (u * d₁ * (xN_p.derivative.eval t₁ * xD_p.eval t₁ -
        xN_p.eval t₁ * xD_p.derivative.eval t₁)) * hsq
    have hcleared : (xD_p.eval s' * xD_p.eval t₁ ^ 2) * ((x₂ℤ - x₁ℤ) - (p : ℤ_[p]) * dxℤ) =
        (p : ℤ_[p]) ^ 2 * (d₁ * xD_p.eval t₁ * (eN * xD_p.eval t₁ - xN_p.eval t₁ * eD) -
          d₁ * u * (xN_p.derivative.eval t₁ * xD_p.eval t₁ - xN_p.eval t₁ * xD_p.derivative.eval t₁) *
            (u * xD_p.derivative.eval t₁ + (p : ℤ_[p]) * eD)) := by
      linear_combination xD_p.eval t₁ ^ 2 * hx2' - (xD_p.eval s' * xD_p.eval t₁) * hx1' -
        (p : ℤ_[p]) * xD_p.eval s' * hdx' + d₁ * xD_p.eval t₁ ^ 2 * heN -
        (d₁ * xD_p.eval t₁ * xN_p.eval t₁ +
          d₁ * (p : ℤ_[p]) * u * (xN_p.derivative.eval t₁ * xD_p.eval t₁ -
            xN_p.eval t₁ * xD_p.derivative.eval t₁)) * heD
    have hrew : (x₂ℤ - x₁ℤ) - (p : ℤ_[p]) * dxℤ =
        (((hxDs_u.unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * ((hxD1_u.unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) ^ 2) *
          ((xD_p.eval s' * xD_p.eval t₁ ^ 2) * ((x₂ℤ - x₁ℤ) - (p : ℤ_[p]) * dxℤ)) := by
      have h1 : (((hxDs_u.unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * ((hxD1_u.unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) ^ 2) *
          (xD_p.eval s' * xD_p.eval t₁ ^ 2) = 1 := by
        calc _ = (xD_p.eval s' * ((hxDs_u.unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p])) *
            (xD_p.eval t₁ * ((hxD1_u.unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p])) ^ 2 := by ring
          _ = 1 := by rw [hinv_s, hinv_t1, one_pow, mul_one]
      linear_combination -((x₂ℤ - x₁ℤ) - (p : ℤ_[p]) * dxℤ) * h1
    rw [hrew, hcleared]; exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  have hdx : ‖((x₂ℤ - x₁ℤ : ℤ_[p]) : ℚ_[p]) - (p : ℚ_[p]) * (dxℤ : ℚ_[p])‖ ≤ (p : ℝ) ^ (-2 : ℤ) := by
    simpa using (padicInt_dvd_iff_norm_le 2 ((x₂ℤ - x₁ℤ) - (p : ℤ_[p]) * dxℤ)).mp hdx_dvd
  obtain ⟨hdiff_mem, hdiff_eq⟩ := ker_sub_chord_approx hp2 (E.twistCurve d₁) rfl rfl rfl
    hy₁_zmod hx_close hy_close dxℤ hdx
  have hdiff_pt : Q₁ - Q_t1 ∈ kerReductionPadic (E.twistCurve d₁) := by rw [hQ₁_eq]; exact hdiff_mem
  have hN_eq : (⟨N • Q₁, hNs'_mem⟩ : kerReductionPadic (E.twistCurve d₁)) =
      ⟨N • Q_t1, hNt1_mem⟩ + N • ⟨Q₁ - Q_t1, hdiff_pt⟩ :=
    Subtype.ext (by change N • Q₁ = N • Q_t1 + N • (Q₁ - Q_t1); rw [← nsmul_add, add_sub_cancel])
  refine ⟨w', hw'_z, hw'_eq, hNs'_mem, ?_⟩
  rw [hN_eq, map_add, map_nsmul, map_add, map_nsmul, nsmul_eq_mul,
    show (⟨Q₁ - Q_t1, hdiff_pt⟩ : kerReductionPadic (E.twistCurve d₁)) =
      ⟨.some (x₂ℤ : ℚ_[p]) (y₂ℤ : ℚ_[p]) h_bc_s - Q_t1, hdiff_mem⟩ from Subtype.ext (by dsimp only; rw [hQ₁_eq]),
    hdiff_eq]
  have hdx0_ne : dx₀ℤ.toZMod ≠ 0 := by
    have hxD1_inv_z : ((hxD1_u.unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p]).toZMod ≠ 0 := by
      rw [padicInt_isUnit_toZMod_inv hxD1_u]
      exact inv_ne_zero (by dsimp [OddMorphismData.xDenK]; rwa [padicInt_eval_toZMod, ht₁_zmod])
    simp only [dx₀ℤ, map_mul, map_sub, map_pow, hd₁_zmod]
    refine mul_ne_zero (mul_ne_zero hd₀ ?_) (pow_ne_zero 2 hxD1_inv_z)
    simpa only [xN_p, xD_p, OddMorphismData.xNumK, OddMorphismData.xDenK,
      padicInt_poly_deriv_toZMod _ ht₁_zmod, padicInt_eval_toZMod, ht₁_zmod] using hderiv_ne
  have hdx_zmod : (dxℤ : ℤ_[p]).toZMod = (u₀ : ZMod p) * dx₀ℤ.toZMod := by simp [dxℤ, hu_zmod]
  change a₀ + (N : ZMod p) * (dxℤ.toZMod / (2 * y₁ℤ.toZMod)) ≠ 0
  rw [hdx_zmod]
  by_cases ha0 : a₀ = 0
  · simp only [u₀, ha0, ↓reduceIte, Int.cast_one, one_mul, zero_add]
    exact mul_ne_zero hN_zp (div_ne_zero hdx0_ne (mul_ne_zero (two_ne_zero_zmod hp2) hy₁_zmod))
  · simp only [u₀, ha0, ↓reduceIte, Int.cast_zero, zero_mul, zero_div, mul_zero, add_zero]
    exact ha0

private lemma prop_3_4_case2
    (hxd : (ϕ.xDenK (ZMod p)).eval pt₀.t ≠ 0)
    (hrn : ((rNormFrac ϕ).num.map (Int.castRingHom (ZMod p))).eval pt₀.t = 0)
    (hunr : ϕ.IsUnramifiedAt hp hd₀ pt₀)
    (hp_ndvd : ¬ p ∣ Nat.card (E.twistCurve d₀).toAffine.Point) :
    Prop34BaseClaim ϕ hp hd₀ d₁ hd₁_zmod pt₀ := by
  have hp2 := prime_ne_two_of_elliptic_good hp.elliptic_good
  have hd₁_neZ : d₁.toZMod ≠ 0 := hd₁_zmod.symm ▸ hd₀
  have : (E.toWeierstrassCurve (ZMod p)).IsElliptic := E.isElliptic_zmod hp.elliptic_good
  have : (E.twistCurve d₀).IsElliptic := isElliptic_twist_of_isElliptic E hd₀
  have : (E.twistCurve (d₁ : ℚ_[p])).IsElliptic := isElliptic_twist_of_isElliptic E (padicInt_coe_ne_zero_of_toZMod_ne_zero hd₁_neZ)
  have : (E.twistCurve d₁.toZMod).IsElliptic := isElliptic_twist_of_isElliptic E hd₁_neZ
  have : ((E.twistCurve d₁).map PadicInt.toZMod).IsElliptic := isElliptic_twist_map_toZMod E hp.elliptic_good hd₁_neZ
  have : ((E.twistCurve d₁) ⁄ ℚ_[p]).IsElliptic := isElliptic_padic_of_isElliptic_map_toZMod _
  let R := rNormFrac ϕ
  have hrderiv_ne := (isUnramifiedAt_iff_case2 ϕ hp hd₀ pt₀ hw₀ hxd hrn).mp hunr
  have hrden_zmod : (R.den.map (Int.castRingHom (ZMod p))).eval pt₀.t ≠ 0 :=
    (rNormFrac_den_eval_eq_zero_iff ϕ hp (ZMod p) pt₀.t).not.mpr hxd
  obtain ⟨hnsZ, _⟩ := evalPointZMod_eq_some_of_frac ϕ hp hd₀ R.heq
    (fun h0 ↦ hrden_zmod (by dsimp only [R, NormalizedFrac.den]; rw [h0, Polynomial.eval_zero])) pt₀ hxd hrden_zmod
  let x₀ : ZMod p := d₀ * ((ϕ.xNumK (ZMod p)).eval pt₀.t / (ϕ.xDenK (ZMod p)).eval pt₀.t)
  have hy₀_eq : d₀ ^ 2 * (((C R.m * R.a₀).map (Int.castRingHom (ZMod p))).eval pt₀.t /
      ((C (R.n : ℤ) * R.b₀).map (Int.castRingHom (ZMod p))).eval pt₀.t) * pt₀.w = 0 := by
    have : ((C R.m * R.a₀).map (Int.castRingHom (ZMod p))).eval pt₀.t = 0 := by simpa [NormalizedFrac.num] using hrn
    rw [this, zero_div, mul_zero, zero_mul]
  have hns0 : (E.twistCurve d₀).toAffine.Nonsingular x₀ 0 := hy₀_eq ▸ hnsZ
  have hdx0_zp : 3 * x₀ ^ 2 + (E.twistCurve d₀).a₄ ≠ 0 := by
    rcases ((WeierstrassCurve.Affine.nonsingular_iff' (W := (E.twistCurve d₀).toAffine) x₀ 0).mp hns0).2 with hx | hy
    · simp only [EllipticModelℤ.twistCurve] at hx ⊢
      intro h0; apply hx; linear_combination -h0
    · simp [EllipticModelℤ.twistCurve] at hy
  let N := Nat.card (E.twistCurve d₀).toAffine.Point
  have h2_dvd_N : 2 ∣ N := by
    have : Finite (E.twistCurve d₀).toAffine.Point := finite_point_of_finite (E.twistCurve d₀)
    let P₀ : (E.twistCurve d₀).toAffine.Point := .some x₀ 0 hns0
    have hneg : -P₀ = P₀ := by
      change -(WeierstrassCurve.Affine.Point.some x₀ 0 hns0) = .some x₀ 0 hns0
      rw [WeierstrassCurve.Affine.Point.neg_some, WeierstrassCurve.Affine.Point.some.injEq]
      exact ⟨rfl, by simp [WeierstrassCurve.Affine.negY, EllipticModelℤ.twistCurve]⟩
    have h2P₀ : (2 : ℕ) • P₀ = 0 := by
      have hsum : P₀ + P₀ = -P₀ + P₀ := congrArg (· + P₀) hneg.symm
      rw [two_nsmul, hsum, neg_add_cancel]
    have hord2 : addOrderOf P₀ = 2 := ((Nat.dvd_prime Nat.prime_two).mp (addOrderOf_dvd_iff_nsmul_eq_zero.mpr h2P₀)).resolve_left
      (AddMonoid.addOrderOf_eq_one_iff.not.mpr (WeierstrassCurve.Affine.Point.some_ne_zero hns0))
    exact hord2 ▸ addOrderOf_dvd_natCard P₀
  rcases h2_dvd_N with ⟨M, hN_eq⟩
  have hM_zp : (M : ZMod p) ≠ 0 := fun h0 ↦ hp_ndvd (by
    change p ∣ N; rw [hN_eq]; exact dvd_mul_of_dvd_right ((ZMod.natCast_eq_zero_iff M p).mp h0) 2)
  let t : ℤ := (pt₀.t.val : ℤ)
  have ht_zmod : (t : ZMod p) = pt₀.t := by simp [t]
  let t₁ : ℤ_[p] := (t : ℤ_[p])
  have ht₁_zmod : t₁.toZMod = pt₀.t := by simp [t₁, ht_zmod]
  let rN_p := R.num.map (Int.castRingHom ℤ_[p])
  obtain ⟨r₀, hr₀⟩ := padicInt_p_dvd_of_toZMod_eq_zero (p := p) (by rw [padicInt_eval_toZMod, ht₁_zmod]; exact hrn)
  let u₀ : ℤ := if r₀.toZMod = 0 then 1 else 0
  let s₀ : ℤ := t + (p : ℤ) * u₀
  refine ⟨s₀, by simp [s₀, ht_zmod], fun s' hs'_close ↦ ?_⟩
  obtain ⟨hs'_zmod, u, hs'_eq, hu_z⟩ := padic_s_close_decomp ht_zmod hs'_close
  obtain ⟨w', ⟨hw'_z, hw'_eq⟩, _⟩ := padicInt_hensel_pt_unique hp2 hd₀ d₁ hd₁_zmod pt₀ hw₀ hs'_zmod
  obtain ⟨eR, heR⟩ := padicInt_poly_eval_taylor_p2 rN_p t₁ u s' hs'_eq
  let rn₁ : ℤ_[p] := r₀ + u * rN_p.derivative.eval t₁ + (p : ℤ_[p]) * eR
  have hrN_fact : rN_p.eval s' = (p : ℤ_[p]) * rn₁ := by rw [heR, hr₀]; dsimp [rn₁]; ring
  have hrn₁_u : IsUnit rn₁ := by
    rw [padicInt_isUnit_iff_toZMod_ne_zero]
    have hrn₁_z : rn₁.toZMod = r₀.toZMod + (u₀ : ZMod p) *
        (R.num.map (Int.castRingHom (ZMod p))).derivative.eval pt₀.t := by
      dsimp only [rn₁, rN_p]
      rw [map_add, map_add, map_mul, map_mul, hu_z, padicInt_poly_deriv_toZMod _ ht₁_zmod,
        map_natCast, ZMod.natCast_self, zero_mul, add_zero]
    rw [hrn₁_z]
    by_cases hr0 : r₀.toZMod = 0
    · simpa [u₀, hr0] using hrderiv_ne
    · simp [u₀, hr0]
  obtain ⟨hxDs_u, hrDs_u, h_bc, hQ_s⟩ :=
    evalPointPadic_cast_some_of_xDen_ne ϕ hp hd₀ d₁ hd₁_zmod pt₀ hxd s' w' hs'_zmod hw'_eq
  let xℤ := d₁ * (ϕ.xNumK ℤ_[p]).eval s' * ((hxDs_u.unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p])
  let y₁ℤ := d₁ ^ 2 * rn₁ * ((hrDs_u.unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * w'
  let yℤ := (p : ℤ_[p]) * y₁ℤ
  have hy_fact : yℤ = d₁ ^ 2 * rN_p.eval s' * ((hrDs_u.unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * w' := by
    dsimp [yℤ, y₁ℤ]; rw [hrN_fact]; ring
  have hy_eq : (yℤ : ℚ_[p]) = ((d₁ ^ 2 * (R.num.map (Int.castRingHom ℤ_[p])).eval s' *
      ((hrDs_u.unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * w' : ℤ_[p]) : ℚ_[p]) := congrArg (fun a : ℤ_[p] ↦ (a : ℚ_[p])) hy_fact
  have h_bc' : ((E.twistCurve d₁) ⁄ ℚ_[p]).toAffine.Nonsingular (xℤ : ℚ_[p]) (yℤ : ℚ_[p]) := hy_eq ▸ h_bc
  have hy₁_u : IsUnit y₁ℤ :=
    ((((padicInt_isUnit_iff_toZMod_ne_zero.mpr hd₁_neZ).pow 2).mul hrn₁_u).mul hrDs_u.unit⁻¹.isUnit).mul
      (padicInt_isUnit_iff_toZMod_ne_zero.mpr (hw'_z.symm ▸ hw₀))
  have hdx_u : IsUnit (3 * xℤ ^ 2 + (E.twistCurve d₁).a₄) := by
    rw [padicInt_isUnit_iff_toZMod_ne_zero]
    have hx_zmod : xℤ.toZMod = x₀ := by
      dsimp only [xℤ, x₀, OddMorphismData.xNumK, OddMorphismData.xDenK] at hxDs_u ⊢
      simp [hd₁_zmod, padicInt_isUnit_toZMod_inv hxDs_u, padicInt_eval_toZMod, hs'_zmod,
        div_eq_mul_inv, mul_assoc]
    simpa [EllipticModelℤ.twistCurve, map_add, map_mul, map_pow, map_ofNat, hd₁_zmod, hx_zmod] using hdx0_zp
  obtain ⟨h2mem, h2_ne⟩ := ker_two_smul_approx_of_y_lt_one hp2 (E.twistCurve d₁) rfl rfl rfl h_bc' rfl hy₁_u hdx_u
  have hN_mem := nsmul_evalPointPadic_mem_ker ϕ hp hd₀ d₁ hd₁_zmod pt₀ hs'_zmod hw'_z hw'_eq
  let ptQp : HyperellipticAffinePoint (Crv.g.map (Int.castRingHom ℚ_[p])) (d₁ : ℚ_[p]) :=
    ⟨(s' : ℚ_[p]), (w' : ℚ_[p]), padic_pt_eq hw'_eq⟩
  let Q₁ := AddEquiv.cast (M := fun V : WeierstrassCurve ℚ_[p] ↦ V.toAffine.Point)
    (twistCurve_baseChange_padicInt_eq E d₁).symm (evalPointPadic ϕ hp (padicInt_coe_ne_zero_of_toZMod_ne_zero hd₁_neZ) ptQp)
  have hQ₁_eq : Q₁ = .some (xℤ : ℚ_[p]) (yℤ : ℚ_[p]) h_bc' := by
    dsimp [Q₁]; rw [hQ_s, WeierstrassCurve.Affine.Point.some.injEq]; exact ⟨rfl, hy_eq.symm⟩
  have hN_ker_eq : (⟨N • Q₁, hN_mem⟩ : kerReductionPadic (E.twistCurve d₁)) =
      M • ⟨(2 : ℕ) • .some (xℤ : ℚ_[p]) (yℤ : ℚ_[p]) h_bc', h2mem⟩ :=
    Subtype.ext (by change N • Q₁ = M • ((2 : ℕ) • .some (xℤ : ℚ_[p]) (yℤ : ℚ_[p]) h_bc'); rw [← hQ₁_eq, hN_eq, mul_comm 2 M, mul_nsmul'])
  refine ⟨w', hw'_z, hw'_eq, hN_mem, ?_⟩
  rw [hN_ker_eq, map_nsmul, map_nsmul, nsmul_eq_mul]
  exact mul_ne_zero hM_zp h2_ne

private lemma prop_3_4_case3
    (hxd : (ϕ.xDenK (ZMod p)).eval pt₀.t = 0)
    (hunr : ϕ.IsUnramifiedAt hp hd₀ pt₀)
    (hp_ndvd : ¬ p ∣ Nat.card (E.twistCurve d₀).toAffine.Point) :
    Prop34BaseClaim ϕ hp hd₀ d₁ hd₁_zmod pt₀ := by
  have hp2 := prime_ne_two_of_elliptic_good hp.elliptic_good
  have hd₁_neZ : d₁.toZMod ≠ 0 := hd₁_zmod.symm ▸ hd₀
  have hd₁_qp : (d₁ : ℚ_[p]) ≠ 0 := padicInt_coe_ne_zero_of_toZMod_ne_zero hd₁_neZ
  have : (E.toWeierstrassCurve (ZMod p)).IsElliptic := E.isElliptic_zmod hp.elliptic_good
  have : (E.twistCurve d₀).IsElliptic := isElliptic_twist_of_isElliptic E hd₀
  have : (E.twistCurve (d₁ : ℚ_[p])).IsElliptic := isElliptic_twist_of_isElliptic E hd₁_qp
  have : (E.twistCurve d₁.toZMod).IsElliptic := isElliptic_twist_of_isElliptic E hd₁_neZ
  have : ((E.twistCurve d₁).map PadicInt.toZMod).IsElliptic := isElliptic_twist_map_toZMod E hp.elliptic_good hd₁_neZ
  have : ((E.twistCurve d₁) ⁄ ℚ_[p]).IsElliptic := isElliptic_padic_of_isElliptic_map_toZMod _
  let R := rNormFrac ϕ; let Z := zNormFrac ϕ
  have hzderiv_ne := (isUnramifiedAt_iff_case3 ϕ hp hd₀ pt₀ hw₀ hxd).mp hunr
  obtain ⟨hzn_ev0, hzd_ev_ne⟩ := zNormFrac_eval_of_xDen_eq_zero ϕ hp (ZMod p) hxd
  let N := Nat.card (E.twistCurve d₀).toAffine.Point
  have hN_zp : (N : ZMod p) ≠ 0 := fun h0 ↦ hp_ndvd ((ZMod.natCast_eq_zero_iff N p).mp h0)
  let t : ℤ := (pt₀.t.val : ℤ)
  have ht_zmod : (t : ZMod p) = pt₀.t := by simp [t]
  let t₁ : ℤ_[p] := (t : ℤ_[p])
  have ht₁_zmod : t₁.toZMod = pt₀.t := by simp [t₁, ht_zmod]
  let zN_p := Z.num.map (Int.castRingHom ℤ_[p])
  obtain ⟨z₀, hz₀⟩ := padicInt_p_dvd_of_toZMod_eq_zero (p := p) (by rw [padicInt_eval_toZMod, ht₁_zmod]; exact hzn_ev0)
  let u₀ : ℤ := if z₀.toZMod = 0 then 1 else 0
  let s₀ : ℤ := t + (p : ℤ) * u₀
  refine ⟨s₀, by simp [s₀, ht_zmod], fun s' hs'_close ↦ ?_⟩
  obtain ⟨hs'_zmod, u, hs'_eq, hu_z⟩ := padic_s_close_decomp ht_zmod hs'_close
  obtain ⟨w', ⟨hw'_z, hw'_eq⟩, _⟩ := padicInt_hensel_pt_unique hp2 hd₀ d₁ hd₁_zmod pt₀ hw₀ hs'_zmod
  obtain ⟨eZ, heZ⟩ := padicInt_poly_eval_taylor_p2 zN_p t₁ u s' hs'_eq
  let zn₁ : ℤ_[p] := z₀ + u * zN_p.derivative.eval t₁ + (p : ℤ_[p]) * eZ
  have hzN_fact : zN_p.eval s' = (p : ℤ_[p]) * zn₁ := by rw [heZ, hz₀]; dsimp [zn₁]; ring
  have hzn₁_u : IsUnit zn₁ := by
    rw [padicInt_isUnit_iff_toZMod_ne_zero]
    have hzn₁_z : zn₁.toZMod = z₀.toZMod + (u₀ : ZMod p) *
        (Z.num.map (Int.castRingHom (ZMod p))).derivative.eval pt₀.t := by
      dsimp only [zn₁, zN_p]
      rw [map_add, map_add, map_mul, map_mul, hu_z, padicInt_poly_deriv_toZMod _ ht₁_zmod,
        map_natCast, ZMod.natCast_self, zero_mul, add_zero]
    rw [hzn₁_z]
    by_cases hz0 : z₀.toZMod = 0
    · simpa [u₀, hz0] using hzderiv_ne
    · simp [u₀, hz0]
  have hzN_norm : ‖((zN_p.eval s' : ℤ_[p]) : ℚ_[p])‖ = (p : ℝ)⁻¹ :=
    padic_norm_inv_eq_of_isUnit_num hzn₁_u (by simpa using congrArg (fun a : ℤ_[p] ↦ (a : ℚ_[p])) hzN_fact)
  have hzN_qp : (Z.num.map (Int.castRingHom ℚ_[p])).eval (s' : ℚ_[p]) ≠ 0 := by
    rw [← padicInt_eval_coe]; intro h0; rw [h0, norm_zero] at hzN_norm
    exact (inv_pos.mpr (by exact_mod_cast hp_prime.out.pos : (0 : ℝ) < p)).ne' hzN_norm.symm
  obtain ⟨hxD_qp, hrD_qp⟩ := eval_zNormFrac_nonvanishing_of_s_close ϕ hp hd₀ pt₀ hw₀ hxd s' hs'_zmod hzN_qp
  let ptQp : HyperellipticAffinePoint (Crv.g.map (Int.castRingHom ℚ_[p])) (d₁ : ℚ_[p]) :=
    ⟨(s' : ℚ_[p]), (w' : ℚ_[p]), padic_pt_eq hw'_eq⟩
  obtain ⟨hns, hpt⟩ := evalPointPadic_eq_some_of_frac ϕ hp hd₁_qp R.heq'
    (fun h0 ↦ hrD_qp (by rw [h0, Polynomial.eval_zero])) ptQp hxD_qp hrD_qp
  obtain ⟨h_bc, hcast⟩ := addEquiv_cast_point_some (twistCurve_baseChange_padicInt_eq E d₁).symm hns
  let Q₁ := AddEquiv.cast (M := fun V : WeierstrassCurve ℚ_[p] ↦ V.toAffine.Point)
    (twistCurve_baseChange_padicInt_eq E d₁).symm (evalPointPadic ϕ hp hd₁_qp ptQp)
  let x_val := (d₁ : ℚ_[p]) * ((ϕ.xNumK ℚ_[p]).eval (s' : ℚ_[p]) / (ϕ.xDenK ℚ_[p]).eval (s' : ℚ_[p]))
  let y_val := (d₁ : ℚ_[p]) ^ 2 * ((R.num.map (Int.castRingHom ℚ_[p])).eval (s' : ℚ_[p]) /
    (R.den.map (Int.castRingHom ℚ_[p])).eval (s' : ℚ_[p])) * (w' : ℚ_[p])
  have hQ₁_eq : Q₁ = .some x_val y_val h_bc := by dsimp [Q₁]; rw [hpt]; exact hcast
  have hxN_u : IsUnit ((ϕ.xNumK ℤ_[p]).eval s') := by
    refine padicInt_eval_isUnit_of_zmod ϕ.xNum hs'_zmod fun h0 ↦ ?_
    rcases hp.coprime_zmod with ⟨a, b, hab⟩
    have hev := congrArg (Polynomial.eval pt₀.t) hab
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one] at hev
    rw [show (ϕ.xNumK (ZMod p)).eval pt₀.t = 0 from h0, hxd, mul_zero, mul_zero, add_zero] at hev
    exact zero_ne_one hev
  have hzD_u : IsUnit ((Z.den.map (Int.castRingHom ℤ_[p])).eval s') := padicInt_eval_isUnit_of_zmod Z.den hs'_zmod hzd_ev_ne
  have hxN_qp := padicInt_eval_coe_ne_zero_of_isUnit ϕ.xNum hxN_u
  have hzD_qp := padicInt_eval_coe_ne_zero_of_isUnit Z.den hzD_u
  have hz_eq : (Z.num.map (Int.castRingHom ℚ_[p])).eval (s' : ℚ_[p]) *
        ((ϕ.xDenK ℚ_[p]).eval (s' : ℚ_[p]) * (R.num.map (Int.castRingHom ℚ_[p])).eval (s' : ℚ_[p])) =
      (-(ϕ.xNumK ℚ_[p]).eval (s' : ℚ_[p]) * (R.den.map (Int.castRingHom ℚ_[p])).eval (s' : ℚ_[p])) *
        (Z.den.map (Int.castRingHom ℚ_[p])).eval (s' : ℚ_[p]) := by
    simpa only [Polynomial.map_mul, Polynomial.map_neg, Polynomial.eval_mul, Polynomial.eval_neg,
      OddMorphismData.xNumK, OddMorphismData.xDenK] using
      congrArg (fun q : Polynomial ℤ ↦ (q.map (Int.castRingHom ℚ_[p])).eval (s' : ℚ_[p])) Z.heq'
  have hrN_qp : (R.num.map (Int.castRingHom ℚ_[p])).eval (s' : ℚ_[p]) ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero, mul_zero] at hz_eq
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hxN_qp) hrD_qp) hzD_qp hz_eq.symm
  have hw'_qp : (w' : ℚ_[p]) ≠ 0 := padicInt_coe_ne_zero_of_toZMod_ne_zero (hw'_z.symm ▸ hw₀)
  have hnorm_xy : ‖-x_val / y_val‖ = (p : ℝ)⁻¹ := by
    have hratio : -x_val / y_val = ((d₁ * w' : ℤ_[p]) : ℚ_[p])⁻¹ *
        (((zN_p.eval s' : ℤ_[p]) : ℚ_[p]) / (((Z.den.map (Int.castRingHom ℤ_[p])).eval s' : ℤ_[p]) : ℚ_[p])) := by
      have hxy_calc : -x_val / y_val = ((d₁ * w' : ℤ_[p]) : ℚ_[p])⁻¹ *
          ((-(ϕ.xNumK ℚ_[p]).eval (s' : ℚ_[p]) * (R.den.map (Int.castRingHom ℚ_[p])).eval (s' : ℚ_[p])) /
            ((ϕ.xDenK ℚ_[p]).eval (s' : ℚ_[p]) * (R.num.map (Int.castRingHom ℚ_[p])).eval (s' : ℚ_[p]))) := by
        dsimp [x_val, y_val]; field_simp [hd₁_qp, hw'_qp, hxD_qp, hrN_qp, hrD_qp]
      rw [hxy_calc]; congr 1; simp only [zN_p, padicInt_eval_coe]
      rw [div_eq_div_iff (mul_ne_zero hxD_qp hrN_qp) hzD_qp]; linear_combination -hz_eq
    have hdw_n := (padicInt_isUnit_iff_norm_eq_one _).mp ((padicInt_isUnit_iff_toZMod_ne_zero.mpr hd₁_neZ).mul
      (padicInt_isUnit_iff_toZMod_ne_zero.mpr (hw'_z.symm ▸ hw₀)))
    have hzD_n := (padicInt_isUnit_iff_norm_eq_one _).mp hzD_u
    rw [hratio, norm_mul, norm_inv, norm_div, hdw_n, hzD_n, inv_one, div_one, one_mul, hzN_norm]
  have hQ₁_mem : Q₁ ∈ kerReductionPadic (E.twistCurve d₁) := by
    let ptℤ : HyperellipticAffinePoint (Crv.g.map (Int.castRingHom ℤ_[p])) d₁ := ⟨s', w', hw'_eq⟩
    have hred := padicReductionHom_evalPointPadic ϕ hp hd₁_neZ ptℤ
    have hcast_pt := evalPointZMod_cast_twist ϕ hp hd₁_neZ hd₀ hd₁_zmod
      ⟨s'.toZMod, w'.toZMod, by simpa [padicInt_eval_toZMod] using congrArg PadicInt.toZMod ptℤ.eq⟩
      pt₀ hs'_zmod hw'_z
    let c₁ := AddEquiv.cast (M := fun V : WeierstrassCurve (ZMod p) ↦ V.toAffine.Point) (twistCurve_map_toZMod_eq E d₁)
    let c₂ := AddEquiv.cast (M := fun V : WeierstrassCurve (ZMod p) ↦ V.toAffine.Point) (congrArg E.twistCurve hd₁_zmod)
    change padicReductionHom (E.twistCurve d₁) Q₁ = 0
    apply c₁.injective; apply c₂.injective
    rw [map_zero, map_zero]; dsimp only [c₁, c₂, Q₁]
    rw [hred, hcast_pt, evalPointZMod_eq_zero_of_xDen_eq_zero ϕ hp hd₀ pt₀ hxd]
  have hfg_ne := (dense_range_zsmul_ker_of_norm_eq_inv hp2 (E.twistCurve d₁) ⟨Q₁, hQ₁_mem⟩ hQ₁_eq hnorm_xy).1
  have hN_mem : N • Q₁ ∈ kerReductionPadic (E.twistCurve d₁) := (kerReductionPadic (E.twistCurve d₁)).nsmul_mem hQ₁_mem N
  refine ⟨w', hw'_z, hw'_eq, hN_mem, ?_⟩
  rw [show (⟨N • Q₁, hN_mem⟩ : kerReductionPadic (E.twistCurve d₁)) = N • ⟨Q₁, hQ₁_mem⟩ from rfl,
    map_nsmul, map_nsmul, nsmul_eq_mul]
  exact mul_ne_zero hN_zp hfg_ne

private lemma prop_3_4_canon_core
    (hunr : ϕ.IsUnramifiedAt hp hd₀ pt₀)
    (hp_ndvd : ¬ p ∣ Nat.card (E.twistCurve d₀).toAffine.Point) :
    Prop34BaseClaim ϕ hp hd₀ d₁ hd₁_zmod pt₀ := by
  by_cases hxd : (ϕ.xDenK (ZMod p)).eval pt₀.t = 0
  · exact prop_3_4_case3 ϕ hp hd₀ d₁ hd₁_zmod pt₀ hw₀ hxd hunr hp_ndvd
  · by_cases hrn : ((rNormFrac ϕ).num.map (Int.castRingHom (ZMod p))).eval pt₀.t = 0
    · exact prop_3_4_case2 ϕ hp hd₀ d₁ hd₁_zmod pt₀ hw₀ hxd hrn hunr hp_ndvd
    · exact prop_3_4_case1 ϕ hp hd₀ d₁ hd₁_zmod pt₀ hw₀ hxd hrn hunr hp_ndvd

theorem prop_3_4_canon
    (hunr : ϕ.IsUnramifiedAt hp hd₀ pt₀)
    (hp_ndvd : ¬ p ∣ Nat.card (E.twistCurve d₀).toAffine.Point) :
    ∃ s₀ : ℤ, (s₀ : ZMod p) = pt₀.t ∧
      ∀ s' : ℤ_[p], ‖(s' : ℚ_[p]) - (s₀ : ℚ_[p])‖ ≤ (p : ℝ) ^ (-2 : ℤ) →
        ∃ (w' : ℤ_[p]) (_hw'_z : w'.toZMod = pt₀.w)
          (hw'_eq : d₁ * w' ^ 2 = (Crv.g.map (Int.castRingHom ℤ_[p])).eval s'),
          let : (E.toWeierstrassCurve ℚ_[p]).IsElliptic := E.isElliptic_of_charZero
          let : (E.toWeierstrassCurve (ZMod p)).IsElliptic := E.isElliptic_zmod hp.elliptic_good
          let : (E.twistCurve (d₁ : ℚ_[p])).IsElliptic :=
            isElliptic_twist_of_isElliptic E (padicInt_coe_ne_zero_of_toZMod_ne_zero (hd₁_zmod.symm ▸ hd₀))
          let : (E.twistCurve d₁.toZMod).IsElliptic :=
            isElliptic_twist_of_isElliptic E (hd₁_zmod.symm ▸ hd₀)
          let : ((E.twistCurve d₁).map PadicInt.toZMod).IsElliptic := by
            rw [twistCurve_map_toZMod_eq]
            exact E.isElliptic_twist_zmod hp.elliptic_good (hd₁_zmod.symm ▸ hd₀)
          let ptQp : HyperellipticAffinePoint (Crv.g.map (Int.castRingHom ℚ_[p])) (d₁ : ℚ_[p]) :=
            ⟨(s' : ℚ_[p]), (w' : ℚ_[p]), padic_pt_eq hw'_eq⟩
          let Q₁ : ((E.twistCurve d₁) ⁄ ℚ_[p]).toAffine.Point :=
            AddEquiv.cast (M := fun V : WeierstrassCurve ℚ_[p] ↦ V.toAffine.Point)
              (twistCurve_baseChange_padicInt_eq E d₁).symm
              (evalPointPadic ϕ hp (padicInt_coe_ne_zero_of_toZMod_ne_zero (hd₁_zmod.symm ▸ hd₀)) ptQp)
          ∃ hmem : Nat.card (E.twistCurve d₀).toAffine.Point • Q₁ ∈
              kerReductionPadic (E.twistCurve d₁),
            (formalGroupAddEquivPadic (prime_ne_two_of_elliptic_good hp.elliptic_good)
              (E.twistCurve d₁) ⟨_, hmem⟩).toZMod ≠ 0 ∧
            Dense (Set.range fun n : ℤ ↦ n • (⟨_, hmem⟩ : kerReductionPadic (E.twistCurve d₁))) ∧
            ∃ x y h, Nat.card (E.twistCurve d₀).toAffine.Point • Q₁ = .some x y h ∧
              ‖-x / y‖ = (p : ℝ)⁻¹ := by
  have hp2 := prime_ne_two_of_elliptic_good hp.elliptic_good
  obtain ⟨s₀, hs₀, hs⟩ := prop_3_4_canon_core ϕ hp hd₀ d₁ hd₁_zmod pt₀ hw₀ hunr hp_ndvd
  refine ⟨s₀, hs₀, fun s' hs'_close ↦ ?_⟩
  rcases hs s' hs'_close with ⟨w', hw'_z, hw'_eq, hmem, hne⟩
  have : (E.toWeierstrassCurve (ZMod p)).IsElliptic := E.isElliptic_zmod hp.elliptic_good
  have : (E.twistCurve (d₁ : ℚ_[p])).IsElliptic :=
    isElliptic_twist_of_isElliptic E (padicInt_coe_ne_zero_of_toZMod_ne_zero (hd₁_zmod.symm ▸ hd₀))
  have : (E.twistCurve d₁.toZMod).IsElliptic := isElliptic_twist_of_isElliptic E (hd₁_zmod.symm ▸ hd₀)
  have : ((E.twistCurve d₁).map PadicInt.toZMod).IsElliptic := isElliptic_twist_map_toZMod E hp.elliptic_good (hd₁_zmod.symm ▸ hd₀)
  obtain ⟨x, y, h, hQ_some, hnorm⟩ := norm_eq_inv_of_formalGroup_toZMod_ne_zero hp2 (E.twistCurve d₁) ⟨_, hmem⟩ hne
  exact ⟨w', hw'_z, hw'_eq, hmem, hne,
    (dense_range_zsmul_ker_of_norm_eq_inv hp2 (E.twistCurve d₁) ⟨_, hmem⟩ hQ_some hnorm).2,
    x, y, h, hQ_some, hnorm⟩

end Prop34Canon

private lemma prop_3_4_transfer_lift
    (d_ref d₁ : ℤ_[p]) (hd_ref : d_ref.toZMod = d₀) (hd₁_zmod : d₁.toZMod = d₀)
    (pt₀ : HyperellipticAffinePoint (Crv.g.map (Int.castRingHom (ZMod p))) d₀)
    (hw₀ : pt₀.w ≠ 0) {s' w_ref : ℤ_[p]} (hs' : s'.toZMod = pt₀.t)
    (hw_ref_z : w_ref.toZMod = pt₀.w)
    (hw_ref_eq : d_ref * w_ref ^ 2 = (Crv.g.map (Int.castRingHom ℤ_[p])).eval s')
    (N : ℕ)
    (h_ref :
      let : (E.toWeierstrassCurve ℚ_[p]).IsElliptic := E.isElliptic_of_charZero
      let : (E.toWeierstrassCurve (ZMod p)).IsElliptic := E.isElliptic_zmod hp.elliptic_good
      let : (E.twistCurve (d_ref : ℚ_[p])).IsElliptic :=
        isElliptic_twist_of_isElliptic E (padicInt_coe_ne_zero_of_toZMod_ne_zero (hd_ref.symm ▸ hd₀))
      let : (E.twistCurve d_ref.toZMod).IsElliptic :=
        isElliptic_twist_of_isElliptic E (hd_ref.symm ▸ hd₀)
      let : ((E.twistCurve d_ref).map PadicInt.toZMod).IsElliptic := by
        rw [twistCurve_map_toZMod_eq]
        exact E.isElliptic_twist_zmod hp.elliptic_good (hd_ref.symm ▸ hd₀)
      let ptQp : HyperellipticAffinePoint (Crv.g.map (Int.castRingHom ℚ_[p])) (d_ref : ℚ_[p]) :=
        ⟨(s' : ℚ_[p]), (w_ref : ℚ_[p]), padic_pt_eq hw_ref_eq⟩
      let Q_ref : ((E.twistCurve d_ref) ⁄ ℚ_[p]).toAffine.Point :=
        AddEquiv.cast (M := fun V : WeierstrassCurve ℚ_[p] ↦ V.toAffine.Point)
          (twistCurve_baseChange_padicInt_eq E d_ref).symm
          (evalPointPadic ϕ hp (padicInt_coe_ne_zero_of_toZMod_ne_zero (hd_ref.symm ▸ hd₀)) ptQp)
      ∃ _h_ref_mem : N • Q_ref ∈ kerReductionPadic (E.twistCurve d_ref),
        ∃ x y h, N • Q_ref = .some x y h ∧ ‖-x / y‖ = (p : ℝ)⁻¹) :
    ∃ (w' : ℤ_[p]) (_hw'_z : w'.toZMod = pt₀.w)
      (hw'_eq : d₁ * w' ^ 2 = (Crv.g.map (Int.castRingHom ℤ_[p])).eval s'),
      let : (E.toWeierstrassCurve ℚ_[p]).IsElliptic := E.isElliptic_of_charZero
      let : (E.toWeierstrassCurve (ZMod p)).IsElliptic := E.isElliptic_zmod hp.elliptic_good
      let : (E.twistCurve (d₁ : ℚ_[p])).IsElliptic :=
        isElliptic_twist_of_isElliptic E (padicInt_coe_ne_zero_of_toZMod_ne_zero (hd₁_zmod.symm ▸ hd₀))
      let : (E.twistCurve d₁.toZMod).IsElliptic :=
        isElliptic_twist_of_isElliptic E (hd₁_zmod.symm ▸ hd₀)
      let : ((E.twistCurve d₁).map PadicInt.toZMod).IsElliptic := by
        rw [twistCurve_map_toZMod_eq]
        exact E.isElliptic_twist_zmod hp.elliptic_good (hd₁_zmod.symm ▸ hd₀)
      let ptQp : HyperellipticAffinePoint (Crv.g.map (Int.castRingHom ℚ_[p])) (d₁ : ℚ_[p]) :=
        ⟨(s' : ℚ_[p]), (w' : ℚ_[p]), padic_pt_eq hw'_eq⟩
      let Q₁ : ((E.twistCurve d₁) ⁄ ℚ_[p]).toAffine.Point :=
        AddEquiv.cast (M := fun V : WeierstrassCurve ℚ_[p] ↦ V.toAffine.Point)
          (twistCurve_baseChange_padicInt_eq E d₁).symm
          (evalPointPadic ϕ hp (padicInt_coe_ne_zero_of_toZMod_ne_zero (hd₁_zmod.symm ▸ hd₀)) ptQp)
      ∃ hmem : N • Q₁ ∈ kerReductionPadic (E.twistCurve d₁),
        (formalGroupAddEquivPadic (prime_ne_two_of_elliptic_good hp.elliptic_good)
          (E.twistCurve d₁) ⟨_, hmem⟩).toZMod ≠ 0 ∧
        Dense (Set.range fun n : ℤ ↦ n • (⟨_, hmem⟩ : kerReductionPadic (E.twistCurve d₁))) ∧
        ∃ x y h, N • Q₁ = .some x y h ∧ ‖-x / y‖ = (p : ℝ)⁻¹ := by
  have hp2 := prime_ne_two_of_elliptic_good hp.elliptic_good
  have hd_ref_neZ : d_ref.toZMod ≠ 0 := hd_ref.symm ▸ hd₀
  have hd₁_neZ : d₁.toZMod ≠ 0 := hd₁_zmod.symm ▸ hd₀
  have hd_ref_qp : (d_ref : ℚ_[p]) ≠ 0 := padicInt_coe_ne_zero_of_toZMod_ne_zero hd_ref_neZ
  have hd₁_qp : (d₁ : ℚ_[p]) ≠ 0 := padicInt_coe_ne_zero_of_toZMod_ne_zero hd₁_neZ
  have : (E.toWeierstrassCurve (ZMod p)).IsElliptic := E.isElliptic_zmod hp.elliptic_good
  have : (E.twistCurve (d_ref : ℚ_[p])).IsElliptic := isElliptic_twist_of_isElliptic E hd_ref_qp
  have : (E.twistCurve (d₁ : ℚ_[p])).IsElliptic := isElliptic_twist_of_isElliptic E hd₁_qp
  have : (E.twistCurve d_ref.toZMod).IsElliptic := isElliptic_twist_of_isElliptic E hd_ref_neZ
  have : (E.twistCurve d₁.toZMod).IsElliptic := isElliptic_twist_of_isElliptic E hd₁_neZ
  have : ((E.twistCurve d_ref).map PadicInt.toZMod).IsElliptic := isElliptic_twist_map_toZMod E hp.elliptic_good hd_ref_neZ
  have : ((E.twistCurve d₁).map PadicInt.toZMod).IsElliptic := isElliptic_twist_map_toZMod E hp.elliptic_good hd₁_neZ
  have : ((E.twistCurve d_ref) ⁄ ℚ_[p]).IsElliptic := isElliptic_padic_of_isElliptic_map_toZMod _
  have : ((E.twistCurve d₁) ⁄ ℚ_[p]).IsElliptic := isElliptic_padic_of_isElliptic_map_toZMod _
  obtain ⟨w', ⟨hw'_z, hw'_eq⟩, _⟩ := padicInt_hensel_pt_unique hp2 hd₀ d₁ hd₁_zmod pt₀ hw₀ hs'
  have hw_ref_u : IsUnit w_ref := padicInt_isUnit_iff_toZMod_ne_zero.mpr (hw_ref_z.symm ▸ hw₀)
  have hw'_u : IsUnit w' := padicInt_isUnit_iff_toZMod_ne_zero.mpr (hw'_z.symm ▸ hw₀)
  let uℤ : ℤ_[p]ˣ := hw'_u.unit⁻¹ * hw_ref_u.unit
  have hu_mul : (uℤ : ℤ_[p]) * w' = w_ref := by
    calc (uℤ : ℤ_[p]) * w' = ((hw_ref_u.unit : ℤ_[p]ˣ) : ℤ_[p]) * (((hw'_u.unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * w') := by
          dsimp [uℤ]; ring
      _ = w_ref := by rw [mul_comm _ w', padicInt_unit_mul_inv hw'_u, mul_one]; rfl
  have hd₁_eq_u : d₁ = (uℤ : ℤ_[p]) ^ 2 * d_ref := by
    have h1 : (d₁ - (uℤ : ℤ_[p]) ^ 2 * d_ref) * w' ^ 2 = 0 := by
      have : d₁ * w' ^ 2 = d_ref * ((uℤ : ℤ_[p]) * w') ^ 2 := by rw [hu_mul, hw'_eq, hw_ref_eq]
      linear_combination this
    exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right (pow_ne_zero 2 hw'_u.ne_zero))
  have hd₁_qp_eq : (d₁ : ℚ_[p]) = ((uℤ : ℤ_[p]) : ℚ_[p]) ^ 2 * (d_ref : ℚ_[p]) := by
    simpa using congrArg (fun a : ℤ_[p] ↦ (a : ℚ_[p])) hd₁_eq_u
  have hu_qp_ne : ((uℤ : ℤ_[p]) : ℚ_[p]) ≠ 0 :=
    padicInt_coe_ne_zero_of_toZMod_ne_zero (padicInt_isUnit_iff_toZMod_ne_zero.mp uℤ.isUnit)
  let lam : ℚ_[p]ˣ := Units.mk0 (((uℤ⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p])
    (padicInt_coe_ne_zero_of_toZMod_ne_zero (padicInt_isUnit_iff_toZMod_ne_zero.mp uℤ⁻¹.isUnit))
  have hinv_u : (((uℤ⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) * ((uℤ : ℤ_[p]) : ℚ_[p]) = 1 := by
    have h1 : ((uℤ⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * (uℤ : ℤ_[p]) = 1 := by simp
    rw [← PadicInt.coe_mul, h1, PadicInt.coe_one]
  have hd_ref_scale : (d_ref : ℚ_[p]) = (d₁ : ℚ_[p]) * (lam : ℚ_[p]) ^ 2 := by
    rw [hd₁_qp_eq]; dsimp [lam]; linear_combination -d_ref * (hinv_u * ((((uℤ⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) * ((uℤ : ℤ_[p]) : ℚ_[p]) + 1))
  have hlam_inv : (lam⁻¹ : ℚ_[p]ˣ) = Units.mk0 ((uℤ : ℤ_[p]) : ℚ_[p]) hu_qp_ne := by
    ext; rw [Units.val_mk0, Units.val_inv_eq_inv_val]; exact (eq_inv_of_mul_eq_one_right hinv_u).symm
  let ptQp_ref : HyperellipticAffinePoint (Crv.g.map (Int.castRingHom ℚ_[p])) (d_ref : ℚ_[p]) :=
    ⟨(s' : ℚ_[p]), (w_ref : ℚ_[p]), padic_pt_eq hw_ref_eq⟩
  let ptQp_1 : HyperellipticAffinePoint (Crv.g.map (Int.castRingHom ℚ_[p])) (d₁ : ℚ_[p]) :=
    ⟨(s' : ℚ_[p]), (w' : ℚ_[p]), padic_pt_eq hw'_eq⟩
  let Q_ref : ((E.twistCurve d_ref) ⁄ ℚ_[p]).toAffine.Point :=
    AddEquiv.cast (M := fun V : WeierstrassCurve ℚ_[p] ↦ V.toAffine.Point)
      (twistCurve_baseChange_padicInt_eq E d_ref).symm (evalPointPadic ϕ hp hd_ref_qp ptQp_ref)
  let Q₁ : ((E.twistCurve d₁) ⁄ ℚ_[p]).toAffine.Point :=
    AddEquiv.cast (M := fun V : WeierstrassCurve ℚ_[p] ↦ V.toAffine.Point)
      (twistCurve_baseChange_padicInt_eq E d₁).symm (evalPointPadic ϕ hp hd₁_qp ptQp_1)
  have htw_pt : twistPointAddEquiv E hd_ref_qp hd₁_qp_eq hu_qp_ne
      (evalPointPadic ϕ hp hd_ref_qp ptQp_ref) = evalPointPadic ϕ hp hd₁_qp ptQp_1 := by
    have : (E.twistCurve ((d₁ : ℚ_[p]) * (lam : ℚ_[p]) ^ 2)).IsElliptic :=
      hd_ref_scale ▸ ‹(E.twistCurve (d_ref : ℚ_[p])).IsElliptic›
    let ptQp_scale : HyperellipticAffinePoint (Crv.g.map (Int.castRingHom ℚ_[p]))
        ((d₁ : ℚ_[p]) * (lam : ℚ_[p]) ^ 2) := ⟨ptQp_ref.t, ptQp_ref.w, by rw [← hd_ref_scale]; exact ptQp_ref.eq⟩
    have h_inv_cast := addEquiv_cast_twistPointAddEquiv (E := E) hd_ref_qp rfl hu_qp_ne (lam⁻¹ : ℚ_[p]ˣ).ne_zero
      (by rw [hlam_inv]; rfl) hd₁_qp_eq (by rw [hd_ref_scale, Units.val_inv_eq_inv_val]; field_simp [lam.ne_zero])
      (evalPointPadic ϕ hp hd_ref_qp ptQp_ref)
    have h_codom : ptQp_scale.twistScale (Crv.g.map (Int.castRingHom ℚ_[p])) (d₁ : ℚ_[p]) lam = ptQp_1 := by
      have htw_w : (lam : ℚ_[p]) * (w_ref : ℚ_[p]) = (w' : ℚ_[p]) := by
        change (((uℤ⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) * (w_ref : ℚ_[p]) = (w' : ℚ_[p])
        rw [← hu_mul]; push_cast; rw [← mul_assoc, hinv_u, one_mul]
      ext <;> simp [HyperellipticAffinePoint.twistScale, ptQp_scale, ptQp_ref, ptQp_1, htw_w]
    have h_inv_cast' : twistPointAddEquiv E hd_ref_qp hd₁_qp_eq hu_qp_ne (evalPointPadic ϕ hp hd_ref_qp ptQp_ref) =
        twistPointAddEquiv E hd_ref_qp (by rw [hd_ref_scale, Units.val_inv_eq_inv_val]; field_simp [lam.ne_zero])
          (lam⁻¹ : ℚ_[p]ˣ).ne_zero (evalPointPadic ϕ hp hd_ref_qp ptQp_ref) := by
      change AddEquiv.cast (M := fun V : WeierstrassCurve ℚ_[p] ↦ V.toAffine.Point)
          (congrArg E.twistCurve (rfl : (d₁ : ℚ_[p]) = (d₁ : ℚ_[p]))) _ = _ at h_inv_cast
      exact h_inv_cast
    rw [h_inv_cast', ← addEquiv_cast_twistScale_eq_twistPointAddEquiv (E := E) hd₁_qp hd_ref_qp lam hd_ref_scale,
      evalPointPadic_cast_twist ϕ hp hd_ref_qp (mul_ne_zero hd₁_qp (pow_ne_zero 2 lam.ne_zero))
        hd_ref_scale ptQp_ref ptQp_scale rfl rfl,
      evalPointPadic_twistScale ϕ hp hd₁_qp lam ptQp_scale, h_codom]
  obtain ⟨h_ref_mem, x_ref, y_ref, h_ref_ns, hQ_ref_some, hnorm_ref⟩ := h_ref
  have hQ_ref_un : N • (evalPointPadic ϕ hp hd_ref_qp ptQp_ref) =
      AddEquiv.cast (M := fun V : WeierstrassCurve ℚ_[p] ↦ V.toAffine.Point)
        (twistCurve_baseChange_padicInt_eq E d_ref) (N • Q_ref) := by
    rw [map_nsmul]; exact (addEquiv_cast_cancel (twistCurve_baseChange_padicInt_eq E d_ref) _).symm
  obtain ⟨h_ref_ns', h_ref_cast⟩ := addEquiv_cast_point_some (twistCurve_baseChange_padicInt_eq E d_ref) h_ref_ns
  obtain ⟨h_tw_ns, h_tw_some⟩ := twistPointAddEquiv_some E hd_ref_qp hd₁_qp_eq hu_qp_ne h_ref_ns'
  have hN_q1_un : N • (evalPointPadic ϕ hp hd₁_qp ptQp_1) =
      .some (((uℤ : ℤ_[p]) : ℚ_[p]) ^ 2 * x_ref) (((uℤ : ℤ_[p]) : ℚ_[p]) ^ 3 * y_ref) h_tw_ns := by
    rw [← htw_pt, ← map_nsmul, hQ_ref_un, hQ_ref_some, h_ref_cast, h_tw_some]
  obtain ⟨h_bc1, h_bc1_cast⟩ := addEquiv_cast_point_some (twistCurve_baseChange_padicInt_eq E d₁).symm h_tw_ns
  have hN_q1 : N • Q₁ = .some (((uℤ : ℤ_[p]) : ℚ_[p]) ^ 2 * x_ref) (((uℤ : ℤ_[p]) : ℚ_[p]) ^ 3 * y_ref) h_bc1 := by
    dsimp [Q₁]; rw [← map_nsmul, hN_q1_un]; exact h_bc1_cast
  have hu_n : ‖((uℤ : ℤ_[p]) : ℚ_[p])‖ = 1 := (padicInt_isUnit_iff_norm_eq_one (uℤ : ℤ_[p])).mp uℤ.isUnit
  have hnorm_1 : ‖-(((uℤ : ℤ_[p]) : ℚ_[p]) ^ 2 * x_ref) / (((uℤ : ℤ_[p]) : ℚ_[p]) ^ 3 * y_ref)‖ = (p : ℝ)⁻¹ := by
    rw [show -(((uℤ : ℤ_[p]) : ℚ_[p]) ^ 2 * x_ref) / (((uℤ : ℤ_[p]) : ℚ_[p]) ^ 3 * y_ref) =
      (((uℤ : ℤ_[p]) : ℚ_[p])⁻¹) * (-x_ref / y_ref) by field_simp [hu_qp_ne],
      norm_mul, norm_inv, hu_n, inv_one, one_mul, hnorm_ref]
  have hN_mem : N • Q₁ ∈ kerReductionPadic (E.twistCurve d₁) := by
    rw [mem_kerReductionPadic_iff]; right
    have hx_gt : 1 < ‖x_ref‖ := by
      rcases (mem_kerReductionPadic_iff (E.twistCurve d_ref) (N • Q_ref)).mp h_ref_mem with h0 | hgt
      · rw [hQ_ref_some] at h0; exact absurd h0 (WeierstrassCurve.Affine.Point.some_ne_zero _)
      · rw [hQ_ref_some, WeierstrassCurve.Affine.Point.xCoord_some] at hgt; exact hgt
    simpa [hN_q1, hu_n] using hx_gt
  have hm := dense_range_zsmul_ker_of_norm_eq_inv hp2 (E.twistCurve d₁) ⟨N • Q₁, hN_mem⟩ hN_q1 hnorm_1
  exact ⟨w', hw'_z, hw'_eq, hN_mem, hm.1, hm.2, _, _, h_bc1, hN_q1, hnorm_1⟩

section Prop34Main

variable (pt₀ : HyperellipticAffinePoint (Crv.g.map (Int.castRingHom (ZMod p))) d₀)
  (hw₀ : pt₀.w ≠ 0) (hunr : ϕ.IsUnramifiedAt hp hd₀ pt₀)
  (hp_ndvd : ¬ p ∣ Nat.card (E.twistCurve d₀).toAffine.Point)
include hw₀ hunr hp_ndvd

/-- **Proposition 3.4**: Suppose `d₀ ∈ 𝔽_p^×` has `p ∤ #E_{d₀}(𝔽_p)` and `pt₀ = (t₀, w₀) ∈ C_{d₀}(𝔽_p)`
with `w₀ ≠ 0` is a point at which `ϕ` is unramified. Then there exists `s₀ ∈ ℤ` with
`(s₀ : ZMod p) = pt₀.t` such that for every `s ∈ ℤ` with `p² ∣ s - s₀` and every lift
`d' ∈ ℤ_p^×` of `d₀`, putting `D = g(s)`:
1. `D ≠ 0` in `ℚ` and `D` is a unit in `ℤ_p`;
2. `D / d' ∈ ℚ_p^{×2}`;
3. The image of `[#E_{d₀}(𝔽_p)] ϕ(s, w')` has `v_p(z) = 1` and topologically generates
   `kerReductionPadic (E.twistCurve d')`. -/
theorem prop_3_4 :
    ∃ s₀ : ℤ, (s₀ : ZMod p) = pt₀.t ∧
      ∀ (s : ℤ), (p : ℤ) ^ 2 ∣ s - s₀ →
      ∀ (d' : ℤ_[p]) (hd'_zmod : d'.toZMod = d₀),
        let Dq : ℚ := ((Crv.g.eval s : ℤ) : ℚ)
        let Dp : ℤ_[p] := ((Crv.g.eval s : ℤ) : ℤ_[p])
        Dq ≠ 0 ∧ Dp.toZMod ≠ 0 ∧
        IsSquare ((Dq : ℚ_[p]) / (d' : ℚ_[p])) ∧
        ∃ (w' : ℤ_[p]) (_hw'_z : w'.toZMod = pt₀.w) (hw'_eq : d' * w' ^ 2 = Dp),
          let : (E.toWeierstrassCurve ℚ_[p]).IsElliptic := E.isElliptic_of_charZero
          let : (E.toWeierstrassCurve (ZMod p)).IsElliptic := E.isElliptic_zmod hp.elliptic_good
          let : (E.twistCurve (d' : ℚ_[p])).IsElliptic :=
            isElliptic_twist_of_isElliptic E (padicInt_coe_ne_zero_of_toZMod_ne_zero (hd'_zmod.symm ▸ hd₀))
          let : (E.twistCurve d'.toZMod).IsElliptic :=
            isElliptic_twist_of_isElliptic E (hd'_zmod.symm ▸ hd₀)
          let : ((E.twistCurve d').map PadicInt.toZMod).IsElliptic := by
            rw [twistCurve_map_toZMod_eq]
            exact E.isElliptic_twist_zmod hp.elliptic_good (hd'_zmod.symm ▸ hd₀)
          let ptQp : HyperellipticAffinePoint (Crv.g.map (Int.castRingHom ℚ_[p])) (d' : ℚ_[p]) :=
            ⟨(s : ℚ_[p]), (w' : ℚ_[p]), padic_pt_eq_int hw'_eq⟩
          let Q₁ : ((E.twistCurve d') ⁄ ℚ_[p]).toAffine.Point :=
            AddEquiv.cast (M := fun V : WeierstrassCurve ℚ_[p] ↦ V.toAffine.Point)
              (twistCurve_baseChange_padicInt_eq E d').symm
              (evalPointPadic ϕ hp (padicInt_coe_ne_zero_of_toZMod_ne_zero (hd'_zmod.symm ▸ hd₀)) ptQp)
          ∃ hmem : Nat.card (E.twistCurve d₀).toAffine.Point • Q₁ ∈
              kerReductionPadic (E.twistCurve d'),
            (formalGroupAddEquivPadic (prime_ne_two_of_elliptic_good hp.elliptic_good)
              (E.twistCurve d') ⟨_, hmem⟩).toZMod ≠ 0 ∧
            Dense (Set.range fun n : ℤ ↦ n • (⟨_, hmem⟩ : kerReductionPadic (E.twistCurve d'))) ∧
            ∃ x y h, Nat.card (E.twistCurve d₀).toAffine.Point • Q₁ = .some x y h ∧
              ‖-x / y‖ = (p : ℝ)⁻¹ := by
  let d_ref : ℤ_[p] := ((d₀.val : ℤ) : ℤ_[p])
  have hd_ref : d_ref.toZMod = d₀ := by simp [d_ref]
  obtain ⟨s₀, hs₀_zmod, hs₀⟩ := prop_3_4_canon ϕ hp hd₀ d_ref hd_ref pt₀ hw₀ hunr hp_ndvd
  refine ⟨s₀, hs₀_zmod, fun s hs_dvd d' hd'_zmod ↦ ?_⟩
  have hs_zmod := zmod_eq_of_sq_dvd_sub hs₀_zmod hs_dvd
  obtain ⟨w_ref, hw_ref_z, hw_ref_eq, h_ref_mem, _, _, x_ref, y_ref, h_ref_ns, hQ_ref_some, hnorm_ref⟩ :=
    hs₀ (s : ℤ_[p]) (padic_close_of_sq_dvd_sub hs_dvd)
  obtain ⟨w', hw'_z, hw'_eq, hmem, hfg_ne, hdense, x, y, h_bc, hQ_some, hnorm⟩ :=
    prop_3_4_transfer_lift ϕ hp hd₀ d_ref d' hd_ref hd'_zmod pt₀ hw₀ (by simpa using hs_zmod)
      hw_ref_z hw_ref_eq (Nat.card (E.twistCurve d₀).toAffine.Point)
      ⟨h_ref_mem, x_ref, y_ref, h_ref_ns, hQ_ref_some, hnorm_ref⟩
  have hpt3 := lemma_3_3_point hp.elliptic_good hd₀ d' hd'_zmod pt₀ hw₀ s hs_zmod
  have hw'_eq' : d' * w' ^ 2 = ((Crv.g.eval s : ℤ) : ℤ_[p]) := by simpa [eval_map_intCast] using hw'_eq
  have hsq : IsSquare ((((Crv.g.eval s : ℤ) : ℚ) : ℚ_[p]) / (d' : ℚ_[p])) := ⟨(w' : ℚ_[p]), by
    have h1 := congrArg (fun a : ℤ_[p] ↦ (a : ℚ_[p])) hw'_eq'
    rw [PadicInt.coe_mul, PadicInt.coe_pow] at h1
    rw [div_eq_iff (padicInt_coe_ne_zero_of_toZMod_ne_zero (hd'_zmod.symm ▸ hd₀)), ← sq]
    simpa [Rat.cast_intCast, mul_comm] using h1.symm⟩
  exact ⟨Int.cast_ne_zero.mpr hpt3.1, hpt3.2.2.1, hsq, w', hw'_z, hw'_eq',
    hmem, hfg_ne, hdense, x, y, h_bc, hQ_some, hnorm⟩

/-- Combine Proposition 3.4 with `lemma_3_3_with_subgroup` when an auxiliary rational subgroup
completes the finite-field generation of `E_{d₀}(𝔽_p)`. -/
theorem prop_3_4_with_subgroup
    (H_rat : ∀ (s : ℤ) (hs : (s : ZMod p) = pt₀.t),
      have hD0 : ((Crv.g.eval s : ℤ) : ℚ) ≠ 0 :=
        Int.cast_ne_zero.mpr (lemma_3_3_point hp.elliptic_good hd₀ ((d₀.val : ℤ) : ℤ_[p])
          (by simp) pt₀ hw₀ s hs).1
      haveI : (E.toWeierstrassCurve ℚ).IsElliptic := E.isElliptic_of_charZero
      haveI : (E.twistCurve ((Crv.g.eval s : ℤ) : ℚ)).IsElliptic := isElliptic_twist_of_isElliptic E hD0
      AddSubgroup (E.twistCurve ((Crv.g.eval s : ℤ) : ℚ)).toAffine.Point)
    (hred_surj : ∀ (s : ℤ) (hs : (s : ZMod p) = pt₀.t),
      let Dq : ℚ := ((Crv.g.eval s : ℤ) : ℚ)
      let Dp : ℤ_[p] := ((Crv.g.eval s : ℤ) : ℤ_[p])
      have hpt3 := lemma_3_3_point hp.elliptic_good hd₀ ((d₀.val : ℤ) : ℤ_[p]) (by simp) pt₀ hw₀ s hs
      have hDp_neZ : Dp.toZMod ≠ 0 := hpt3.2.2.1
      have hD0 : Dq ≠ 0 := Int.cast_ne_zero.mpr hpt3.1
      haveI : (E.toWeierstrassCurve ℚ).IsElliptic := E.isElliptic_of_charZero
      haveI : (E.toWeierstrassCurve ℚ_[p]).IsElliptic := E.isElliptic_of_charZero
      haveI : (E.toWeierstrassCurve (ZMod p)).IsElliptic := E.isElliptic_zmod hp.elliptic_good
      haveI : (E.twistCurve Dq).IsElliptic := isElliptic_twist_of_isElliptic E hD0
      haveI : (E.twistCurve d₀).IsElliptic := isElliptic_twist_of_isElliptic E hd₀
      haveI : (E.twistCurve Dp.toZMod).IsElliptic := isElliptic_twist_of_isElliptic E hDp_neZ
      haveI : ((E.twistCurve Dp).map PadicInt.toZMod).IsElliptic :=
        (twistCurve_map_toZMod_eq E Dp).symm ▸ ‹(E.twistCurve Dp.toZMod).IsElliptic›
      let lam₀ : (ZMod p)ˣ := Units.mk0 pt₀.w hw₀
      have hD_zmod_scale : Dp.toZMod = d₀ * (lam₀ : ZMod p) ^ 2 := hpt3.2.1
      let ψ_Dp := (twistCurveBaseChangeContinuousAddEquiv E (p := p) Dq).toAddEquiv.trans
        (AddEquiv.cast (M := fun V : WeierstrassCurve ℚ_[p] ↦ V.toAffine.Point)
          (twistCurve_rat_baseChange_eq_padicInt E (D := Dq) (d₁ := Dp) (by simp [Dq, Dp])))
      let φ_d0 : (E.twistCurve Dq).toAffine.Point →+ (E.twistCurve d₀).toAffine.Point :=
        (twistScaleEllipticPoint E d₀ lam₀).toAddMonoidHom.comp
          ((AddEquiv.cast (M := fun V : WeierstrassCurve (ZMod p) ↦ V.toAffine.Point)
              (congrArg E.twistCurve hD_zmod_scale)).toAddMonoidHom.comp
            ((AddEquiv.cast (M := fun V : WeierstrassCurve (ZMod p) ↦ V.toAffine.Point)
                (twistCurve_map_toZMod_eq E Dp)).toAddMonoidHom.comp
              ((padicReductionHom (E.twistCurve Dp)).comp
                (ψ_Dp.toAddMonoidHom.comp
                  (WeierstrassCurve.Affine.Point.baseChange (W' := E.twistCurve Dq) ℚ ℚ_[p] :
                    (E.twistCurve Dq).toAffine.Point →+ ((E.twistCurve Dq) ⁄ ℚ_[p]).toAffine.Point)))))
      AddSubgroup.zmultiples (evalPointZMod ϕ hp hd₀ pt₀) ⊔ (H_rat s hs).map φ_d0 = ⊤) :
    ∃ s₀ : ℤ, (s₀ : ZMod p) = pt₀.t ∧
      ∀ (s : ℤ), (p : ℤ) ^ 2 ∣ s - s₀ → IsPadicDenseTwist E p ((Crv.g.eval s : ℤ) : ℚ) := by
  let d' : ℤ_[p] := ((d₀.val : ℤ) : ℤ_[p])
  have hd' : d'.toZMod = d₀ := by simp [d']
  obtain ⟨s₀, hs₀, hs⟩ := prop_3_4 ϕ hp hd₀ pt₀ hw₀ hunr hp_ndvd
  refine ⟨s₀, hs₀, fun s hs_dvd ↦ ?_⟩
  have hs_zmod := zmod_eq_of_sq_dvd_sub hs₀ hs_dvd
  obtain ⟨_, _, _, w', hw'_z, hw'_eq, hmem, _, hdense, _⟩ := hs s hs_dvd d' hd'
  have : (E.twistCurve (d' : ℚ_[p])).IsElliptic :=
    isElliptic_twist_of_isElliptic E (padicInt_coe_ne_zero_of_toZMod_ne_zero (hd'.symm ▸ hd₀))
  have : (E.toWeierstrassCurve (ZMod p)).IsElliptic := E.isElliptic_zmod hp.elliptic_good
  have : ((E.twistCurve d').map PadicInt.toZMod).IsElliptic := isElliptic_twist_map_toZMod E hp.elliptic_good (hd'.symm ▸ hd₀)
  refine lemma_3_3_with_subgroup ϕ hp hd₀ d' hd' pt₀ hw₀ s hs_zmod w' hw'_z hw'_eq
    ⟨hmem, hdense⟩ (H_rat s hs_zmod) ?_
  convert hred_surj s hs_zmod

end Prop34Main

end Prop34Single

/-- **Proposition 3.4 (`7 ≤ p`, `#E_{d₀}(𝔽_p) ≠ p` version)**: uses Hasse's bound via
`not_dvd_card_of_ne_prime`. -/
theorem prop_3_4_of_ne_prime
    (ϕ : OddMorphismData E Crv.g) {p : ℕ} [hp : Fact p.Prime] (hp7 : 7 ≤ p)
    (hp : ϕ.HasGoodReductionAt p) {d₀ : ZMod p} (hd₀ : d₀ ≠ 0)
    (pt₀ : HyperellipticAffinePoint (Crv.g.map (Int.castRingHom (ZMod p))) d₀)
    (hw₀ : pt₀.w ≠ 0)
    (hunr : ϕ.IsUnramifiedAt hp hd₀ pt₀)
    (hne : haveI : (E.toWeierstrassCurve (ZMod p)).IsElliptic := E.isElliptic_zmod hp.elliptic_good
      haveI : (E.twistCurve d₀).IsElliptic := isElliptic_twist_of_isElliptic E hd₀
      Nat.card (E.twistCurve d₀).toAffine.Point ≠ p) :
    ∃ s₀ : ℤ, (s₀ : ZMod p) = pt₀.t ∧
      ∀ (s : ℤ), (p : ℤ) ^ 2 ∣ s - s₀ →
      ∀ (d' : ℤ_[p]) (hd'_zmod : d'.toZMod = d₀),
        let Dq : ℚ := ((Crv.g.eval s : ℤ) : ℚ)
        let Dp : ℤ_[p] := ((Crv.g.eval s : ℤ) : ℤ_[p])
        Dq ≠ 0 ∧ Dp.toZMod ≠ 0 ∧
        IsSquare ((Dq : ℚ_[p]) / (d' : ℚ_[p])) ∧
        ∃ (w' : ℤ_[p]) (_hw'_z : w'.toZMod = pt₀.w) (hw'_eq : d' * w' ^ 2 = Dp),
          let : (E.toWeierstrassCurve ℚ_[p]).IsElliptic := E.isElliptic_of_charZero
          let : (E.toWeierstrassCurve (ZMod p)).IsElliptic := E.isElliptic_zmod hp.elliptic_good
          let : (E.twistCurve (d' : ℚ_[p])).IsElliptic :=
            isElliptic_twist_of_isElliptic E (padicInt_coe_ne_zero_of_toZMod_ne_zero (hd'_zmod.symm ▸ hd₀))
          let : (E.twistCurve d'.toZMod).IsElliptic :=
            isElliptic_twist_of_isElliptic E (hd'_zmod.symm ▸ hd₀)
          let : ((E.twistCurve d').map PadicInt.toZMod).IsElliptic := by
            rw [twistCurve_map_toZMod_eq]
            exact E.isElliptic_twist_zmod hp.elliptic_good (hd'_zmod.symm ▸ hd₀)
          let ptQp : HyperellipticAffinePoint (Crv.g.map (Int.castRingHom ℚ_[p])) (d' : ℚ_[p]) :=
            ⟨(s : ℚ_[p]), (w' : ℚ_[p]), padic_pt_eq_int hw'_eq⟩
          let Q₁ : ((E.twistCurve d') ⁄ ℚ_[p]).toAffine.Point :=
            AddEquiv.cast (M := fun V : WeierstrassCurve ℚ_[p] ↦ V.toAffine.Point)
              (twistCurve_baseChange_padicInt_eq E d').symm
              (evalPointPadic ϕ hp (padicInt_coe_ne_zero_of_toZMod_ne_zero (hd'_zmod.symm ▸ hd₀)) ptQp)
          ∃ hmem : Nat.card (E.twistCurve d₀).toAffine.Point • Q₁ ∈
              kerReductionPadic (E.twistCurve d'),
            (formalGroupAddEquivPadic (prime_ne_two_of_elliptic_good hp.elliptic_good)
              (E.twistCurve d') ⟨_, hmem⟩).toZMod ≠ 0 ∧
            Dense (Set.range fun n : ℤ ↦ n • (⟨_, hmem⟩ : kerReductionPadic (E.twistCurve d'))) ∧
            ∃ x y h, Nat.card (E.twistCurve d₀).toAffine.Point • Q₁ = .some x y h ∧
              ‖-x / y‖ = (p : ℝ)⁻¹ := by
  have : (E.toWeierstrassCurve (ZMod p)).IsElliptic := E.isElliptic_zmod hp.elliptic_good
  have : (E.twistCurve d₀).IsElliptic := isElliptic_twist_of_isElliptic E hd₀
  exact prop_3_4 ϕ hp hd₀ pt₀ hw₀ hunr (not_dvd_card_of_ne_prime hp7 (E.twistCurve d₀) hne)

/-- **Proposition 3.4 + Lemma 3.3 (two-morphism generation)**: if `ϕ₁` is unramified at
`pt₀ = (t₀, w₀)` (`w₀ ≠ 0`), `p ∤ #E_{d₀}(𝔽_p)`, and `{ϕ₁(pt₀), ϕ₂(pt₀)}` generates `E_{d₀}(𝔽_p)`,
then there exists `s₀ ≡ t₀ (mod p)` such that for every `s ≡ s₀ (mod p²)`, `D = g(s)` satisfies
`D ≠ 0`, `IsSquare (D / d')` for any `d' ∈ ℤ_p^×` lifting `d₀`, and `IsPadicDenseTwist E p D`. -/
theorem prop_3_4_two_morphisms
    (ϕ₁ ϕ₂ : OddMorphismData E Crv.g) {p : ℕ} [Fact p.Prime]
    (hp₁ : ϕ₁.HasGoodReductionAt p) (hp₂ : ϕ₂.HasGoodReductionAt p)
    {d₀ : ZMod p} (hd₀ : d₀ ≠ 0)
    (pt₀ : HyperellipticAffinePoint (Crv.g.map (Int.castRingHom (ZMod p))) d₀)
    (hw₀ : pt₀.w ≠ 0)
    (hunr : ϕ₁.IsUnramifiedAt hp₁ hd₀ pt₀)
    (hp_ndvd : ¬ p ∣ Nat.card (E.twistCurve d₀).toAffine.Point)
    (hgen :
      haveI : (E.toWeierstrassCurve (ZMod p)).IsElliptic := E.isElliptic_zmod hp₁.elliptic_good
      haveI : (E.twistCurve d₀).IsElliptic := isElliptic_twist_of_isElliptic E hd₀
      AddSubgroup.zmultiples (evalPointZMod ϕ₁ hp₁ hd₀ pt₀) ⊔
        AddSubgroup.zmultiples (evalPointZMod ϕ₂ hp₂ hd₀ pt₀) = ⊤) :
    ∃ s₀ : ℤ, (s₀ : ZMod p) = pt₀.t ∧
      ∀ (s : ℤ), (p : ℤ) ^ 2 ∣ s - s₀ →
        ((Crv.g.eval s : ℤ) : ℚ) ≠ 0 ∧
        (∀ d' : ℤ_[p], d'.toZMod = d₀ →
          IsSquare ((((Crv.g.eval s : ℤ) : ℚ) : ℚ_[p]) / (d' : ℚ_[p]))) ∧
        IsPadicDenseTwist E p ((Crv.g.eval s : ℤ) : ℚ) := by
  let d_ref : ℤ_[p] := ((d₀.val : ℤ) : ℤ_[p])
  have hd_ref : d_ref.toZMod = d₀ := by simp [d_ref]
  obtain ⟨s₀, hs₀, hs⟩ := prop_3_4 ϕ₁ hp₁ hd₀ pt₀ hw₀ hunr hp_ndvd
  refine ⟨s₀, hs₀, fun s hs_dvd ↦ ?_⟩
  have hs_zmod := zmod_eq_of_sq_dvd_sub hs₀ hs_dvd
  obtain ⟨hD0, _, _, w_ref, hw_ref_z, hw_ref_eq, hmem, _, hdense, _⟩ := hs s hs_dvd d_ref hd_ref
  have : (E.toWeierstrassCurve (ZMod p)).IsElliptic := E.isElliptic_zmod hp₁.elliptic_good
  have : (E.twistCurve ((Crv.g.eval s : ℤ) : ℚ)).IsElliptic := isElliptic_twist_of_isElliptic E hD0
  have : (E.twistCurve (d_ref : ℚ_[p])).IsElliptic :=
    isElliptic_twist_of_isElliptic E (padicInt_coe_ne_zero_of_toZMod_ne_zero (hd_ref.symm ▸ hd₀))
  have : (E.twistCurve d₀).IsElliptic := isElliptic_twist_of_isElliptic E hd₀
  have : ((E.twistCurve d_ref).map PadicInt.toZMod).IsElliptic := isElliptic_twist_map_toZMod E hp₁.elliptic_good (hd_ref.symm ▸ hd₀)
  let c' : HyperellipticAffinePoint (Crv.g.map (Int.castRingHom ℚ)) ((Crv.g.eval s : ℤ) : ℚ) :=
    ⟨(s : ℚ), 1, by rw [one_pow, mul_one, eval_map_intCast]⟩
  refine ⟨hD0, fun d' hd' ↦ (hs s hs_dvd d' hd').2.2.1, ?_⟩
  refine lemma_3_3_with_subgroup ϕ₁ hp₁ hd₀ d_ref hd_ref pt₀ hw₀ s hs_zmod w_ref hw_ref_z
    hw_ref_eq ⟨hmem, hdense⟩ (AddSubgroup.zmultiples (evalPointRat ϕ₂ hp₂ hD0 c')) ?_
  have hcompat2 := lemma_3_3_morphism_compat ϕ₂ hp₂ hd₀ d_ref hd_ref pt₀ hw₀ s hs_zmod w_ref hw_ref_z hw_ref_eq
  refine eq_top_iff.mpr fun z _ ↦ ?_
  have hz : z ∈ AddSubgroup.zmultiples (evalPointZMod ϕ₁ hp₁ hd₀ pt₀) ⊔
      AddSubgroup.zmultiples (evalPointZMod ϕ₂ hp₂ hd₀ pt₀) := (by convert hgen : _ = ⊤) ▸ trivial
  rcases AddSubgroup.mem_sup.mp hz with ⟨a, ha, b, hb, rfl⟩
  refine AddSubgroup.add_mem _ (AddSubgroup.mem_sup_left (by convert ha)) (AddSubgroup.mem_sup_right ?_)
  rcases AddSubgroup.mem_zmultiples_iff.mp hb with ⟨k, rfl⟩
  refine ⟨k • evalPointRat ϕ₂ hp₂ hD0 c', AddSubgroup.mem_zmultiples_iff.mpr ⟨k, rfl⟩, ?_⟩
  rw [map_zsmul]
  have hpt_eq :
      (let Dq : ℚ := ((Crv.g.eval s : ℤ) : ℚ)
      let Dp : ℤ_[p] := ((Crv.g.eval s : ℤ) : ℤ_[p])
      have hDp_neZ : Dp.toZMod ≠ 0 :=
        (lemma_3_3_point hp₁.elliptic_good hd₀ d_ref hd_ref pt₀ hw₀ s hs_zmod).2.2.1
      have hD0' : Dq ≠ 0 := hD0
      haveI : (E.toWeierstrassCurve (ZMod p)).IsElliptic := E.isElliptic_zmod hp₁.elliptic_good
      haveI : (E.twistCurve Dq).IsElliptic := isElliptic_twist_of_isElliptic E hD0'
      haveI : (E.twistCurve d₀).IsElliptic := isElliptic_twist_of_isElliptic E hd₀
      haveI : (E.twistCurve Dp.toZMod).IsElliptic := isElliptic_twist_of_isElliptic E hDp_neZ
      haveI : ((E.twistCurve Dp).map PadicInt.toZMod).IsElliptic :=
        (twistCurve_map_toZMod_eq E Dp).symm ▸ ‹(E.twistCurve Dp.toZMod).IsElliptic›
      let lam₀ : (ZMod p)ˣ := Units.mk0 pt₀.w hw₀
      have hD_zmod_scale : Dp.toZMod = d₀ * (lam₀ : ZMod p) ^ 2 := by
        have := congrArg PadicInt.toZMod hw_ref_eq
        rw [map_mul, map_pow, hd_ref, hw_ref_z] at this; exact this.symm
      let ψ_Dp := (twistCurveBaseChangeContinuousAddEquiv E (p := p) Dq).toAddEquiv.trans
        (AddEquiv.cast (M := fun V : WeierstrassCurve ℚ_[p] ↦ V.toAffine.Point)
          (twistCurve_rat_baseChange_eq_padicInt E (D := Dq) (d₁ := Dp) (by simp [Dq, Dp])))
      (twistScaleEllipticPoint E d₀ lam₀)
        (AddEquiv.cast (M := fun V : WeierstrassCurve (ZMod p) ↦ V.toAffine.Point)
          (congrArg E.twistCurve hD_zmod_scale)
          (AddEquiv.cast (M := fun V : WeierstrassCurve (ZMod p) ↦ V.toAffine.Point)
            (twistCurve_map_toZMod_eq E Dp)
            (padicReductionHom (E.twistCurve Dp)
              (ψ_Dp ((WeierstrassCurve.Affine.Point.baseChange (W' := E.twistCurve Dq) ℚ ℚ_[p] :
                (E.twistCurve Dq).toAffine.Point →+ ((E.twistCurve Dq) ⁄ ℚ_[p]).toAffine.Point)
                (evalPointRat ϕ₂ hp₂ hD0 c'))))))) =
        evalPointZMod ϕ₂ hp₂ hd₀ pt₀ := by
    refine (?_ : _ = _).trans hcompat2.2
    dsimp only [twistCurveBaseChangeContinuousAddEquiv, twistCurveBaseChangeAddEquiv, AddEquiv.trans_apply]
    have : (E.twistCurve (((Crv.g.eval s : ℤ) : ℚ) : ℚ_[p])).IsElliptic :=
      isElliptic_twist_of_isElliptic E (Rat.cast_ne_zero.mpr hD0)
    have : (E.twistCurve ((algebraMap ℚ ℚ_[p]) ((Crv.g.eval s : ℤ) : ℚ))).IsElliptic :=
      isElliptic_twist_of_isElliptic E ((map_ne_zero (algebraMap ℚ ℚ_[p])).mpr hD0)
    have hDp_ell_qp : (E.twistCurve (((Crv.g.eval s : ℤ) : ℤ_[p]) : ℚ_[p])).IsElliptic :=
      isElliptic_twist_of_isElliptic E (padicInt_coe_ne_zero_of_toZMod_ne_zero
        (lemma_3_3_point hp₁.elliptic_good hd₀ d_ref hd_ref pt₀ hw₀ s hs_zmod).2.2.1)
    have : ((E.twistCurve ((Crv.g.eval s : ℤ) : ℤ_[p])) ⁄ ℚ_[p]).IsElliptic :=
      (twistCurve_baseChange_padicInt_eq E ((Crv.g.eval s : ℤ) : ℤ_[p])).symm ▸ hDp_ell_qp
    have harg : AddEquiv.cast (M := fun V : WeierstrassCurve ℚ_[p] ↦ V.toAffine.Point)
          (twistCurve_rat_baseChange_eq_padicInt E (D := ((Crv.g.eval s : ℤ) : ℚ))
            (d₁ := ((Crv.g.eval s : ℤ) : ℤ_[p])) (by simp))
          (AddEquiv.cast (M := fun V : WeierstrassCurve ℚ_[p] ↦ V.toAffine.Point)
            (E.twistCurve_baseChange ℚ ℚ_[p] ((Crv.g.eval s : ℤ) : ℚ))
            ((WeierstrassCurve.Affine.Point.baseChange (W' := E.twistCurve ((Crv.g.eval s : ℤ) : ℚ)) ℚ ℚ_[p] :
              (E.twistCurve ((Crv.g.eval s : ℤ) : ℚ)).toAffine.Point →+
                ((E.twistCurve ((Crv.g.eval s : ℤ) : ℚ)) ⁄ ℚ_[p]).toAffine.Point)
              (evalPointRat ϕ₂ hp₂ hD0 c'))) =
        AddEquiv.cast (M := fun V : WeierstrassCurve ℚ_[p] ↦ V.toAffine.Point)
          (twistCurve_baseChange_padicInt_eq E ((Crv.g.eval s : ℤ) : ℤ_[p])).symm
          (AddEquiv.cast (M := fun V : WeierstrassCurve ℚ_[p] ↦ V.toAffine.Point)
            (twistCurve_baseChange_rat_eq_padic E ((Crv.g.eval s : ℤ) : ℚ)
              (((Crv.g.eval s : ℤ) : ℤ_[p]) : ℚ_[p]) (by simp))
            ((WeierstrassCurve.Affine.Point.baseChange (W' := E.twistCurve ((Crv.g.eval s : ℤ) : ℚ)) ℚ ℚ_[p] :
              (E.twistCurve ((Crv.g.eval s : ℤ) : ℚ)).toAffine.Point →+
                ((E.twistCurve ((Crv.g.eval s : ℤ) : ℚ)) ⁄ ℚ_[p]).toAffine.Point)
              (evalPointRat ϕ₂ hp₂ hD0 c'))) := by
      rw [addEquiv_cast_trans, addEquiv_cast_trans]
    convert congrArg (fun q ↦ (twistScaleEllipticPoint E d₀ (Units.mk0 pt₀.w hw₀))
      ((AddEquiv.cast (M := fun V : WeierstrassCurve (ZMod p) ↦ V.toAffine.Point) _)
        ((AddEquiv.cast (M := fun V : WeierstrassCurve (ZMod p) ↦ V.toAffine.Point) _)
          ((padicReductionHom (E.twistCurve ((Crv.g.eval s : ℤ) : ℤ_[p]))) q)))) harg
  convert congrArg (fun x ↦ k • x) hpt_eq
  simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
  congr 4

/-- **Proposition 3.4 + Lemma 3.3 (`7 ≤ p`, `#E_{d₀}(𝔽_p) ≠ p` version)**. -/
theorem prop_3_4_two_morphisms_of_ne_prime
    (ϕ₁ ϕ₂ : OddMorphismData E Crv.g) {p : ℕ} [Fact p.Prime] (hp7 : 7 ≤ p)
    (hp₁ : ϕ₁.HasGoodReductionAt p) (hp₂ : ϕ₂.HasGoodReductionAt p)
    {d₀ : ZMod p} (hd₀ : d₀ ≠ 0)
    (pt₀ : HyperellipticAffinePoint (Crv.g.map (Int.castRingHom (ZMod p))) d₀)
    (hw₀ : pt₀.w ≠ 0)
    (hunr : ϕ₁.IsUnramifiedAt hp₁ hd₀ pt₀)
    (hne : haveI : (E.toWeierstrassCurve (ZMod p)).IsElliptic := E.isElliptic_zmod hp₁.elliptic_good
      haveI : (E.twistCurve d₀).IsElliptic := isElliptic_twist_of_isElliptic E hd₀
      Nat.card (E.twistCurve d₀).toAffine.Point ≠ p)
    (hgen :
      haveI : (E.toWeierstrassCurve (ZMod p)).IsElliptic := E.isElliptic_zmod hp₁.elliptic_good
      haveI : (E.twistCurve d₀).IsElliptic := isElliptic_twist_of_isElliptic E hd₀
      AddSubgroup.zmultiples (evalPointZMod ϕ₁ hp₁ hd₀ pt₀) ⊔
        AddSubgroup.zmultiples (evalPointZMod ϕ₂ hp₂ hd₀ pt₀) = ⊤) :
    ∃ s₀ : ℤ, (s₀ : ZMod p) = pt₀.t ∧
      ∀ (s : ℤ), (p : ℤ) ^ 2 ∣ s - s₀ →
        ((Crv.g.eval s : ℤ) : ℚ) ≠ 0 ∧
        (∀ d' : ℤ_[p], d'.toZMod = d₀ →
          IsSquare ((((Crv.g.eval s : ℤ) : ℚ) : ℚ_[p]) / (d' : ℚ_[p]))) ∧
        IsPadicDenseTwist E p ((Crv.g.eval s : ℤ) : ℚ) := by
  have : (E.toWeierstrassCurve (ZMod p)).IsElliptic := E.isElliptic_zmod hp₁.elliptic_good
  have : (E.twistCurve d₀).IsElliptic := isElliptic_twist_of_isElliptic E hd₀
  exact prop_3_4_two_morphisms ϕ₁ ϕ₂ hp₁ hp₂ hd₀ pt₀ hw₀ hunr
    (not_dvd_card_of_ne_prime hp7 (E.twistCurve d₀) hne) hgen

/-- **Proposition 3.4 (single-point cyclic version)**: if `ϕ` is unramified at `pt₀` and
`evalPointZMod ϕ pt₀` already generates `E_{d₀}(𝔽_p)` with `p ∤ #E_{d₀}(𝔽_p)`, then
`IsPadicDenseTwist E p (g(s))` for all `s ≡ s₀ (mod p²)`. -/
theorem prop_3_4_single
    (ϕ : OddMorphismData E Crv.g) {p : ℕ} [Fact p.Prime] (hp : ϕ.HasGoodReductionAt p)
    {d₀ : ZMod p} (hd₀ : d₀ ≠ 0)
    (pt₀ : HyperellipticAffinePoint (Crv.g.map (Int.castRingHom (ZMod p))) d₀)
    (hw₀ : pt₀.w ≠ 0)
    (hunr : ϕ.IsUnramifiedAt hp hd₀ pt₀)
    (hp_ndvd : ¬ p ∣ Nat.card (E.twistCurve d₀).toAffine.Point)
    (hcyc :
      haveI : (E.toWeierstrassCurve (ZMod p)).IsElliptic := E.isElliptic_zmod hp.elliptic_good
      haveI : (E.twistCurve d₀).IsElliptic := isElliptic_twist_of_isElliptic E hd₀
      AddSubgroup.zmultiples (evalPointZMod ϕ hp hd₀ pt₀) = ⊤) :
    ∃ s₀ : ℤ, (s₀ : ZMod p) = pt₀.t ∧
      ∀ (s : ℤ), (p : ℤ) ^ 2 ∣ s - s₀ → IsPadicDenseTwist E p ((Crv.g.eval s : ℤ) : ℚ) := by
  obtain ⟨s₀, hs₀, hs⟩ := prop_3_4_two_morphisms ϕ ϕ hp hp hd₀ pt₀ hw₀ hunr hp_ndvd
    (by simpa [sup_idem] using hcyc)
  exact ⟨s₀, hs₀, fun s h ↦ (hs s h).2.2⟩

end Prop34Morphism

end Prop34Section

end Lemma33AndProp34

end Kummer
