/-
Copyright (c) 2026 Kummer Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Kummer.Section7.SimultaneousPrimes.ChebotarevPrimes
public import Kummer.Section7.MestreForm
public import Kummer.Section2.KummerSurface
public import Kummer.Section6

import Mathlib.Data.ZMod.QuotientRing
import Mathlib.NumberTheory.Padics.Hensel
import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.PairEval
import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Point.Range

/-!
# Simultaneous Good-Reduction Primes and Proof of Theorem 1.3 (§7.2–7.3)

This file formalises Section 7.2–7.3 of Konstantinou–Navone–Spencer, culminating in **Corollary 7.11**
and **Theorem 1.3**: for every non-CM elliptic curve `E / ℚ` with `E(ℚ)[2] = {O}`, unconditionally,
there exists an infinite set `S` of primes such that for every finite subset `S' ⊆ S`,
`Kum(E × E)(ℚ)` is dense in `∏_{p ∈ S'} Kum(E × E)(ℚ_p)`.

Sections 1–3 (`lemma_7_8`, `lemma_7_10`, `piPrimeProd`, and divisibility lemmas) live in
`Kummer.Section7.SimultaneousPrimes.ChebotarevPrimes`.
-/

@[expose] public section

open Filter Function IsDedekindDomain NumberField Polynomial Set Topology WeierstrassCurve
open scoped Classical IntermediateField NumberField Pointwise

namespace Kummer

/-! ## Section 4: Simultaneous Mestre Lifting & Corollary 7.11 -/

section PointCongrAndEqHelpers

section PointCongrField

variable {K : Type*} [Field K] {W₁ W₂ : WeierstrassCurve K} (h : W₁ = W₂)

private lemma pointCongr_zero : pointCongr h 0 = 0 := by
  cases h; rfl

private lemma pointCongr_eq_pointAddEquivOfEq (P : W₁.toAffine.Point) :
    pointCongr h P = pointAddEquivOfEq h P := by
  cases P with
  | zero => rw [← WeierstrassCurve.Affine.Point.zero_def, pointCongr_zero, pointAddEquivOfEq_zero]
  | some x y hns => rw [pointAddEquivOfEq_some]; cases h; rfl

private lemma pointAddEquivOfEq_zero_iff (P : W₁.toAffine.Point) :
    pointAddEquivOfEq h P = 0 ↔ P = 0 :=
  (pointAddEquivOfEq h).map_eq_zero_iff

section WithDecidable

variable [DecidableEq K]

private lemma pointCongr_add (P Q : W₁.toAffine.Point) :
    pointCongr h (P + Q) = pointCongr h P + pointCongr h Q := by
  cases h; rfl

private lemma pointCongr_zsmul (n : ℤ) (P : W₁.toAffine.Point) :
    pointCongr h (n • P) = n • pointCongr h P := by
  cases h; rfl

end WithDecidable

section WithDecidableExplicit

variable [dec : DecidableEq K]

private lemma pointAddEquivOfEq_add_deq (P Q : W₁.toAffine.Point) :
    pointAddEquivOfEq h (P + Q) = pointAddEquivOfEq h P + pointAddEquivOfEq h Q := by
  obtain rfl : dec = fun a b ↦ Classical.propDecidable (a = b) := Subsingleton.elim _ _
  exact map_add (pointAddEquivOfEq h) P Q

private lemma pointAddEquivOfEq_sub_deq (P Q : W₁.toAffine.Point) :
    pointAddEquivOfEq h (P - Q) = pointAddEquivOfEq h P - pointAddEquivOfEq h Q := by
  obtain rfl : dec = fun a b ↦ Classical.propDecidable (a = b) := Subsingleton.elim _ _
  exact map_sub (pointAddEquivOfEq h) P Q

private lemma pointAddEquivOfEq_zsmul_deq (n : ℤ) (P : W₁.toAffine.Point) :
    pointAddEquivOfEq h (n • P) = n • pointAddEquivOfEq h P := by
  obtain rfl : dec = fun a b ↦ Classical.propDecidable (a = b) := Subsingleton.elim _ _
  exact map_zsmul (pointAddEquivOfEq h) n P

end WithDecidableExplicit

end PointCongrField

section PointBaseChange

variable {F K : Type*} [Field F] [Field K] [Algebra F K]
  [decF : DecidableEq F] [decK : DecidableEq K] {W : WeierstrassCurve.Affine F}

private lemma pointBaseChange_add (P Q : (W.baseChange F).Point) :
    WeierstrassCurve.Affine.Point.baseChange (W' := W) F K (P + Q) =
      WeierstrassCurve.Affine.Point.baseChange (W' := W) F K P +
        WeierstrassCurve.Affine.Point.baseChange (W' := W) F K Q := by
  obtain rfl : decF = fun a b ↦ Classical.propDecidable (a = b) := Subsingleton.elim _ _
  obtain rfl : decK = fun a b ↦ Classical.propDecidable (a = b) := Subsingleton.elim _ _
  exact map_add (WeierstrassCurve.Affine.Point.baseChange (W' := W) F K) P Q

private lemma pointBaseChange_zsmul (n : ℤ) (P : (W.baseChange F).Point) :
    WeierstrassCurve.Affine.Point.baseChange (W' := W) F K (n • P) =
      n • WeierstrassCurve.Affine.Point.baseChange (W' := W) F K P := by
  obtain rfl : decF = fun a b ↦ Classical.propDecidable (a = b) := Subsingleton.elim _ _
  obtain rfl : decK = fun a b ↦ Classical.propDecidable (a = b) := Subsingleton.elim _ _
  exact map_zsmul (WeierstrassCurve.Affine.Point.baseChange (W' := W) F K) n P

end PointBaseChange

private lemma pointAddEquivOfEq_trans_cast {F : Type*} [Field F]
    {W₁ W₂ W₃ : WeierstrassCurve F} (h₁₂ : W₁ = W₂) (h₂₃ : W₂ = W₃) (x : W₁.toAffine.Point) :
    pointAddEquivOfEq (h₁₂.trans h₂₃) x =
      pointAddEquivOfEq h₂₃ (AddEquiv.cast (M := fun V : WeierstrassCurve F ↦ V.toAffine.Point) h₁₂ x) := by
  subst h₁₂; subst h₂₃
  cases x with
  | zero => rw [← WeierstrassCurve.Affine.Point.zero_def, pointAddEquivOfEq_zero, map_zero, pointAddEquivOfEq_zero]
  | some a b h =>
    have hcast : AddEquiv.cast (M := fun V : WeierstrassCurve F ↦ V.toAffine.Point) rfl (.some a b h) =
        .some a b h := rfl
    rw [hcast, pointAddEquivOfEq_some]

private noncomputable def ratPtToPadic {p : ℕ} [Fact p.Prime] {g : Polynomial ℤ} {D : ℚ}
    (pt : HyperellipticAffinePoint (g.map (Int.castRingHom ℚ)) D) :
    HyperellipticAffinePoint (g.map (Int.castRingHom ℚ_[p])) (D : ℚ_[p]) :=
  ⟨(pt.t : ℚ_[p]), (pt.w : ℚ_[p]), by
    have hpt := congrArg (algebraMap ℚ ℚ_[p]) pt.eq
    rw [map_mul, map_pow] at hpt
    have hmp : (g.map (Int.castRingHom ℚ_[p])).eval (pt.t : ℚ_[p]) =
        algebraMap ℚ ℚ_[p] ((g.map (Int.castRingHom ℚ)).eval pt.t) := by
      rw [Polynomial.eval_map, Polynomial.eval_map, Polynomial.hom_eval₂]; congr 1
    change (algebraMap ℚ ℚ_[p]) D * (algebraMap ℚ ℚ_[p]) pt.w ^ 2 = _
    rw [hmp, hpt]⟩

end PointCongrAndEqHelpers

section PadicTwistEvalHelpers

variable (E : EllipticModelℤ) {p : ℕ} [Fact p.Prime]

section TwistIsoPadic

variable {D d u : ℚ_[p]} (hD : D ≠ 0) (hu : u ≠ 0) (hd : d = u ^ 2 * D)
include hD

private lemma twistIso_eq_twistPointAddEquiv (P : (E.twistCurve D).toAffine.Point) :
    twistIso E D d u hu hd P = twistPointAddEquiv E hD hd hu P := by
  cases P with
  | zero =>
    rw [← WeierstrassCurve.Affine.Point.zero_def, twistIso_zero, twistPointAddEquiv_zero]
  | some x y h =>
    obtain ⟨_, hEq₁⟩ := twistIso_some E D d u hu hd x y h
    obtain ⟨_, hEq₂⟩ := twistPointAddEquiv_some E hD hd hu h
    rw [hEq₁, hEq₂]

private lemma twistIso_add (P Q : (E.twistCurve D).toAffine.Point) :
    twistIso E D d u hu hd (P + Q) = twistIso E D d u hu hd P + twistIso E D d u hu hd Q := by
  simp only [twistIso_eq_twistPointAddEquiv E hD hu hd]
  exact map_add (twistPointAddEquiv E hD hd hu) P Q

private lemma twistIso_zsmul (n : ℤ) (P : (E.twistCurve D).toAffine.Point) :
    twistIso E D d u hu hd (n • P) = n • twistIso E D d u hu hd P := by
  simp only [twistIso_eq_twistPointAddEquiv E hD hu hd]
  exact map_zsmul (twistPointAddEquiv E hD hd hu) n P

end TwistIsoPadic

private lemma twistScaleEllipticPoint_eq_twistIso
    {d₀ : ℚ_[p]} (lam : ℚ_[p]ˣ) (P : (E.twistCurve (d₀ * (lam : ℚ_[p]) ^ 2)).toAffine.Point) :
    twistScaleEllipticPoint E d₀ lam P =
      twistIso E (d₀ * (lam : ℚ_[p]) ^ 2) d₀ (lam⁻¹ : ℚ_[p]ˣ) (Units.ne_zero _)
        (by rw [Units.val_inv_eq_inv_val]; field_simp [lam.ne_zero]) P := by
  have hu : ((lam⁻¹ : ℚ_[p]ˣ) : ℚ_[p]) ≠ 0 := Units.ne_zero _
  have hd_eq : d₀ = ((lam⁻¹ : ℚ_[p]ˣ) : ℚ_[p]) ^ 2 * (d₀ * (lam : ℚ_[p]) ^ 2) := by
    rw [Units.val_inv_eq_inv_val]; field_simp [lam.ne_zero]
  obtain ⟨Q, rfl⟩ := (twistScaleEllipticPoint E d₀ lam).symm.surjective P
  rw [(twistScaleEllipticPoint E d₀ lam).apply_symm_apply]
  dsimp only [twistScaleEllipticPoint, AddEquiv.symm_trans_apply, AddEquiv.symm_symm]
  cases Q with
  | zero =>
    rw [← WeierstrassCurve.Affine.Point.zero_def, map_zero, map_zero, twistIso_zero]
  | some x₀ y₀ h₀ =>
    have hcast : ∀ {V₁ V₂ : WeierstrassCurve ℚ_[p]} (e : V₁ = V₂) {x_pt y_pt : ℚ_[p]}
        (hQ : V₂.toAffine.Nonsingular x_pt y_pt),
        (AddEquiv.cast (M := fun V : WeierstrassCurve ℚ_[p] ↦ V.toAffine.Point) e).symm
            (.some x_pt y_pt hQ) =
          .some x_pt y_pt (by subst e; exact hQ) := by
      intro V₁ V₂ e x_pt y_pt hQ; subst e; rfl
    rw [hcast, WeierstrassCurve.Affine.Point.coe_addEquivVariableChange,
      WeierstrassCurve.Affine.Point.equivVariableChange_some]
    obtain ⟨_, hEq⟩ := twistIso_some E (d₀ * (lam : ℚ_[p]) ^ 2) d₀ _ hu hd_eq _ _ _
    rw [hEq]
    simp only [WeierstrassCurve.Affine.Point.some.injEq, Units.val_inv_eq_inv_val, zero_mul,
      mul_zero, add_zero]
    exact ⟨by field_simp [lam.ne_zero], by field_simp [lam.ne_zero]⟩

private lemma twistIso_congr_D
    {a b d u : ℚ_[p]} (hab : a = b) (hu : u ≠ 0) (ha : d = u ^ 2 * a) (hb : d = u ^ 2 * b)
    (P : (E.twistCurve a).toAffine.Point) :
    twistIso E b d u hu hb (pointCongr (congrArg E.twistCurve hab) P) = twistIso E a d u hu ha P := by
  subst hab; rfl

private noncomputable def mapRatToTwist {D : ℚ} {d u : ℚ_[p]} (hu : u ≠ 0)
    (hdu : d = u ^ 2 * (D : ℚ_[p])) (R : (E.twistCurve D).toAffine.Point) :
    (E.twistCurve d).toAffine.Point :=
  twistIso E (D : ℚ_[p]) d u hu hdu
    (pointCongr (E.twistCurve_baseChange ℚ ℚ_[p] D)
      (WeierstrassCurve.Affine.Point.baseChange (W' := E.twistCurve D) ℚ ℚ_[p]
        (pointCongr (E.twistCurve_baseChange ℚ ℚ D).symm R)))

private lemma mapRatToTwist_linear {D : ℚ} (hD : D ≠ 0) {d u : ℚ_[p]} (hu : u ≠ 0)
    (hdu : d = u ^ 2 * (D : ℚ_[p])) (c₁ c₂ : ℤ) (R₁ R₂ : (E.twistCurve D).toAffine.Point) :
    mapRatToTwist E hu hdu (c₁ • R₁ + c₂ • R₂) =
      c₁ • mapRatToTwist E hu hdu R₁ + c₂ • mapRatToTwist E hu hdu R₂ := by
  have hDp : (D : ℚ_[p]) ≠ 0 := Rat.cast_ne_zero.mpr hD
  dsimp only [mapRatToTwist]
  rw [pointCongr_add, pointCongr_zsmul, pointCongr_zsmul,
    pointBaseChange_add, pointBaseChange_zsmul, pointBaseChange_zsmul,
    pointCongr_add, pointCongr_zsmul, pointCongr_zsmul,
    twistIso_add E hDp hu hdu, twistIso_zsmul E hDp hu hdu, twistIso_zsmul E hDp hu hdu]

private lemma mapRatToTwist_congr_u {D : ℚ} {d u₁ u₂ : ℚ_[p]} (hu₁ : u₁ ≠ 0) (hu₂ : u₂ ≠ 0)
    (hdu₁ : d = u₁ ^ 2 * (D : ℚ_[p])) (hdu₂ : d = u₂ ^ 2 * (D : ℚ_[p]))
    (hu_eq : u₁ = u₂) (R : (E.twistCurve D).toAffine.Point) :
    mapRatToTwist E hu₁ hdu₁ R = mapRatToTwist E hu₂ hdu₂ R := by
  subst hu_eq; rfl

section OddMorphismPadic

variable {Crv : HyperellipticCurveData} (ϕ : OddMorphismData E Crv.g) (hp : ϕ.HasGoodReductionAt p)

private lemma pointCongr_baseChange_eq_evalPointPadic {D : ℚ} (hD : D ≠ 0)
    (pt : HyperellipticAffinePoint (Crv.g.map (Int.castRingHom ℚ)) D) :
    pointCongr (E.twistCurve_baseChange ℚ ℚ_[p] D)
      (WeierstrassCurve.Affine.Point.baseChange (W' := E.twistCurve D) ℚ ℚ_[p]
        (pointCongr (E.twistCurve_baseChange ℚ ℚ D).symm (evalPointRat ϕ hp hD pt))) =
      evalPointPadic ϕ hp (Rat.cast_ne_zero.mpr hD) (ratPtToPadic pt) := by
  have h1 : pointCongr (E.twistCurve_baseChange ℚ ℚ_[p] D)
      (WeierstrassCurve.Affine.Point.baseChange (W' := E.twistCurve D) ℚ ℚ_[p]
        (pointCongr (E.twistCurve_baseChange ℚ ℚ D).symm (evalPointRat ϕ hp hD pt))) =
      AddEquiv.cast (M := fun V : WeierstrassCurve.Affine ℚ_[p] ↦ V.Point)
        (by ext <;> simp [EllipticModelℤ.twistCurve])
        (WeierstrassCurve.Affine.Point.mapAlong (algebraMap ℚ ℚ_[p])
          (algebraMap ℚ ℚ_[p]).injective (evalPointRat ϕ hp hD pt)) := by
    cases evalPointRat ϕ hp hD pt <;> simp [pointCongr] <;> rfl
  rw [h1]
  exact evalPointRat_baseChange ϕ hp hD pt

private lemma pointAddEquivOfEq_cast_evalPointPadic
    {d₁ : ℤ_[p]} {d : ℚ_[p]} (hcoe : (d₁ : ℚ_[p]) = d) (hd₁ : (d₁ : ℚ_[p]) ≠ 0) (hd : d ≠ 0)
    (hW : ((E.twistCurve d₁).baseChange ℚ_[p]) = E.twistCurve d)
    (pt₁ : HyperellipticAffinePoint (Crv.g.map (Int.castRingHom ℚ_[p])) (d₁ : ℚ_[p]))
    (pt₂ : HyperellipticAffinePoint (Crv.g.map (Int.castRingHom ℚ_[p])) d)
    (ht : pt₁.t = pt₂.t) (hw : pt₁.w = pt₂.w) :
    pointAddEquivOfEq hW (AddEquiv.cast (M := fun V : WeierstrassCurve ℚ_[p] ↦ V.toAffine.Point)
      (twistCurve_baseChange_padicInt_eq E d₁).symm (evalPointPadic ϕ hp hd₁ pt₁)) =
    evalPointPadic ϕ hp hd pt₂ := by
  have hcast_some : ∀ {V₁ V₂ : WeierstrassCurve ℚ_[p]} (e : V₁ = V₂) {x_pt y_pt : ℚ_[p]}
      (hQ : V₁.toAffine.Nonsingular x_pt y_pt),
      AddEquiv.cast (M := fun V : WeierstrassCurve ℚ_[p] ↦ V.toAffine.Point) e (.some x_pt y_pt hQ) =
        .some x_pt y_pt (by subst e; exact hQ) := by
    intro V₁ V₂ e x_pt y_pt hQ; subst e; rfl
  have hpt : ∀ (d' : ℚ_[p]) (hd' : d' ≠ 0) (hca : (d₁ : ℚ_[p]) = d')
      (hW' : ((E.twistCurve d₁).baseChange ℚ_[p]) = E.twistCurve d')
      (pt' : HyperellipticAffinePoint (Crv.g.map (Int.castRingHom ℚ_[p])) d'),
      pt₁.t = pt'.t → pt₁.w = pt'.w →
      pointAddEquivOfEq hW' (AddEquiv.cast (M := fun V : WeierstrassCurve ℚ_[p] ↦ V.toAffine.Point)
        (twistCurve_baseChange_padicInt_eq E d₁).symm (evalPointPadic ϕ hp hd₁ pt₁)) =
      evalPointPadic ϕ hp hd' pt' := by
    intro d' hd' hca
    subst hca
    intro hW' pt' ht' hw'
    have hpe : pt₁ = pt' := HyperellipticAffinePoint.ext ht' hw'
    subst hpe
    cases hP : evalPointPadic ϕ hp hd₁ pt₁ with
    | zero => rw [← WeierstrassCurve.Affine.Point.zero_def, map_zero, pointAddEquivOfEq_zero]
    | some x y h => rw [hcast_some, pointAddEquivOfEq_some]
  exact hpt d hd hcoe hW pt₂ ht hw

private lemma pointCongr_evalPointPadic
    {a b : ℚ_[p]} (hab : a = b) (ha : a ≠ 0) (hb : b ≠ 0)
    (pt₁ : HyperellipticAffinePoint (Crv.g.map (Int.castRingHom ℚ_[p])) a)
    (pt₂ : HyperellipticAffinePoint (Crv.g.map (Int.castRingHom ℚ_[p])) b)
    (ht : pt₁.t = pt₂.t) (hw : pt₁.w = pt₂.w) :
    pointCongr (congrArg E.twistCurve hab) (evalPointPadic ϕ hp ha pt₁) = evalPointPadic ϕ hp hb pt₂ := by
  subst hab
  have hpe : pt₁ = pt₂ := HyperellipticAffinePoint.ext ht hw
  subst hpe; rfl

private lemma pointAddEquivOfEq_evalPointZMod
    {d₀ d₀' : ZMod p} (hd : d₀ = d₀') (hd₀ : d₀ ≠ 0) (hd₀' : d₀' ≠ 0)
    (c : HyperellipticAffinePoint (Crv.g.map (Int.castRingHom (ZMod p))) d₀) :
    pointAddEquivOfEq (congrArg E.twistCurve hd) (evalPointZMod ϕ hp hd₀ c) =
      evalPointZMod ϕ hp hd₀' ⟨c.t, c.w, by simpa [hd] using c.eq⟩ := by
  subst hd
  cases hP : evalPointZMod ϕ hp hd₀ c with
  | zero => rw [← WeierstrassCurve.Affine.Point.zero_def, pointAddEquivOfEq_zero]
  | some a b h => rw [pointAddEquivOfEq_some]

end OddMorphismPadic

end PadicTwistEvalHelpers

section RamifiedDensityHelpers

private lemma padic_norm_eq_one_of_toZMod_ne_zero {p : ℕ} [Fact p.Prime] {z : ℤ_[p]}
    (hz : z.toZMod ≠ 0) : ‖(z : ℚ_[p])‖ = 1 :=
  (padicInt_isUnit_iff_norm_eq_one z).mp
    (not_not.mp ((padicInt_toZMod_eq_zero_iff z).not.mp hz))

private lemma point_mem_formalGroupLevel_one_of_norm_gt_one {p : ℕ} [Fact p.Prime]
    (W : WeierstrassCurve ℤ_[p]) [(W.baseChange ℚ_[p]).IsElliptic]
    (ha₁ : W.a₁ = 0) (ha₂ : W.a₂ = 0) (ha₃ : W.a₃ = 0)
    {x y : ℚ_[p]} (h : (W.baseChange ℚ_[p]).toAffine.Nonsingular x y) (hx1 : 1 < ‖x‖) :
    .some x y h ∈ formalGroupLevel W 1 Nat.one_pos := by
  rw [mem_formalGroupLevel_iff]
  refine Or.inr ⟨x, y, h, rfl, hx1, ?_⟩
  have hx_ne : x ≠ 0 := fun h0 ↦ by simp [h0] at hx1; linarith
  have ha123 : (W.baseChange ℚ_[p]).a₁ = 0 ∧ (W.baseChange ℚ_[p]).a₂ = 0 ∧
      (W.baseChange ℚ_[p]).a₃ = 0 := by simp [WeierstrassCurve.baseChange, ha₁, ha₂, ha₃]
  have heq : y ^ 2 = x ^ 3 + ((W.baseChange ℚ_[p]).a₄ * x + (W.baseChange ℚ_[p]).a₆) := by
    have he := (WeierstrassCurve.Affine.equation_iff x y).mp h.1
    rw [ha123.1, ha123.2.1, ha123.2.2] at he
    linear_combination he
  have hx_sq : 1 < ‖x‖ ^ 2 := one_lt_pow₀ hx1 two_ne_zero
  have hx3_gt : ‖(W.baseChange ℚ_[p]).a₄ * x + (W.baseChange ℚ_[p]).a₆‖ < ‖x ^ 3‖ := by
    have h1 : ‖(W.baseChange ℚ_[p]).a₄ * x‖ ≤ ‖x‖ := by rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) W.a₄.2
    rw [norm_pow]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (h1.trans_lt (by nlinarith))
      ((W.a₆.2 : ‖(W.a₆ : ℚ_[p])‖ ≤ 1).trans_lt (one_lt_pow₀ hx1 (by decide))))
  have hy2 : ‖y‖ ^ 2 = ‖x‖ ^ 3 := by
    rw [← norm_pow, heq, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hx3_gt.ne', max_eq_left hx3_gt.le, norm_pow]
  have hy_gt_x : ‖x‖ < ‖y‖ := by
    have : ‖x‖ ^ 2 < ‖x‖ ^ 3 := by nlinarith
    nlinarith [norm_nonneg x, norm_nonneg y]
  have hy_ne : y ≠ 0 := fun h0 ↦ by simp [h0] at hy_gt_x; linarith [norm_nonneg x]
  exact (padic_norm_le_zpow_iff_le_valuation (div_ne_zero (neg_ne_zero.mpr hx_ne) hy_ne) 1).mp
    ((padic_norm_lt_one_iff_le_inv _).mp (by rw [norm_div, norm_neg]; exact (div_lt_one (by linarith [norm_nonneg x])).mpr hy_gt_x))

private lemma not_mem_smulPrimeSubgroup_of_norm_xCoord_eq_one
    (E : EllipticModelℤ) {p : ℕ} [hp : Fact p.Prime] (hp5 : 5 ≤ p)
    (hgood : E.HasGoodReductionAt p) (d : ℚ_[p]) (hd : d ≠ 0) (hdv : d.valuation = 1)
    {Q : (E.twistCurve d).toAffine.Point}
    (hp2 : p ≠ 2 := by omega)
    (hQ_mem : Q ∈ ramifiedGoodSubgroup E hp2 d)
    (hQ_norm : ‖Q.xCoord‖ = 1) :
    Q ∉ smulPrimeSubgroup p (ramifiedGoodSubgroup E hp2 d) := by
  classical
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by
    exact_mod_cast hp.out.one_lt
  have hd_norm : ‖d‖ = (p : ℝ) ^ (-1 : ℤ) :=
    padic_norm_eq_inv_of_valuation_eq_one hd hdv
  have hd_lt1 : ‖d‖ < 1 :=
    padic_norm_lt_one_of_valuation_eq_one hd hdv
  let d_int : ℤ_[p] := ⟨d, hd_lt1.le⟩
  let W_d : WeierstrassCurve ℤ_[p] := E.twistCurve d_int
  have hW_eq : W_d.baseChange ℚ_[p] = E.twistCurve d :=
    E.twistCurve_baseChange ℤ_[p] ℚ_[p] d_int
  have : (E.toWeierstrassCurve ℚ_[p]).IsElliptic := E.isElliptic_of_charZero
  have : (E.twistCurve d).IsElliptic := isElliptic_twist_of_isElliptic E hd
  have : (W_d.baseChange ℚ_[p]).IsElliptic := hW_eq ▸ inferInstance
  let G := ramifiedGoodSubgroup E hp2 d
  let U_amb : AddSubgroup (E.twistCurve d).toAffine.Point :=
    AddSubgroup.map (pointAddEquivOfEq hW_eq).toAddMonoidHom
      (formalGroupLevel W_d 1 Nat.one_pos)
  have hU_le : U_amb ≤ G :=
    formalGroupLevel_one_le_ramifiedGoodSubgroup E hp2 hd hdv W_d hW_eq
  let U : AddSubgroup G := U_amb.comap G.subtype
  have hU_gt1 : ∀ {P : G} {x y h}, P.1 = .some x y h → P ∈ U → 1 < ‖x‖ := by
    rintro P x y h hP ⟨P', hP', hEq⟩
    rcases (mem_formalGroupLevel_iff W_d 1 Nat.one_pos P').mp hP' with
      rfl | ⟨x', y', h', rfl, hx', _⟩
    · rw [AddEquiv.coe_toAddMonoidHom, pointAddEquivOfEq_zero] at hEq
      exact absurd (hEq.trans hP).symm (WeierstrassCurve.Affine.Point.some_ne_zero h)
    · have hxcoord := congrArg WeierstrassCurve.Affine.Point.xCoord hEq
      rw [AddEquiv.coe_toAddMonoidHom, pointAddEquivOfEq_xCoord] at hxcoord
      change (WeierstrassCurve.Affine.Point.some x' y' h').xCoord = P.1.xCoord at hxcoord
      rw [hP, WeierstrassCurve.Affine.Point.xCoord_some,
        WeierstrassCurve.Affine.Point.xCoord_some] at hxcoord
      exact hxcoord ▸ hx'
  have hQ_not_U : (⟨Q, hQ_mem⟩ : G) ∉ U := by
    intro hU
    cases hQ_eq : Q with
    | zero =>
      simp [hQ_eq, ← WeierstrassCurve.Affine.Point.zero_def] at hQ_norm
    | some x y h =>
      have hx_norm : ‖x‖ = 1 := by
        simpa [hQ_eq] using hQ_norm
      have hx_gt1 : 1 < ‖x‖ := hU_gt1 (P := ⟨Q, hQ_mem⟩) hQ_eq hU
      linarith
  let e₀ : G ≃ₜ+ ℤ_[p] :=
    ramifiedGoodSubgroupEquivPadicInt E hp2 d hd hdv (Or.inl ⟨hp5, hgood⟩)
  let V : AddSubgroup ℤ_[p] := U.map e₀.toAddMonoidHom
  have hV_open : IsOpen (V : Set ℤ_[p]) := by
    have himg : e₀.toHomeomorph '' (U : Set G) = (V : Set ℤ_[p]) := by
      ext z
      simp [V, AddSubgroup.coe_map]
    have hU_open : IsOpen (U : Set G) :=
      continuous_subtype_val.isOpen_preimage _
        (isOpen_formalGroupLevel_mapped E W_d hW_eq 1 Nat.one_pos)
    exact himg ▸ e₀.toHomeomorph.isOpenMap _ hU_open
  have hV_ne : V ≠ ⊥ := by
    intro hbot
    let e_fg := formalGroupLevelContinuousAddEquivPadicInt W_d 1 (by omega : 1 < (p - 1) * 1)
    have hm :
        e₀ ⟨pointAddEquivOfEq hW_eq (e_fg.symm 1).1, hU_le ⟨_, (e_fg.symm 1).2, rfl⟩⟩ ∈
          (⊥ : AddSubgroup ℤ_[p]) :=
      hbot ▸ ⟨_, ⟨_, (e_fg.symm 1).2, rfl⟩, rfl⟩
    have h0 : pointAddEquivOfEq hW_eq (e_fg.symm 1).1 = 0 := congrArg Subtype.val
      (e₀.injective ((AddSubgroup.mem_bot.mp hm).trans (map_zero e₀).symm))
    have h0_sub : e_fg.symm 1 = 0 := by
      apply Subtype.ext
      exact (pointAddEquivOfEq hW_eq).injective
        (h0.trans (map_zero (pointAddEquivOfEq hW_eq)).symm)
    have h0_fg := congrArg e_fg h0_sub
    exact one_ne_zero ((e_fg.apply_symm_apply 1).symm.trans (h0_fg.trans (map_zero e_fg)))
  obtain ⟨k, hk_eq⟩ :=
    padicInt_closed_addSubgroup_eq_pow V (V.isClosed_of_isOpen hV_open) hV_ne
  have hk_ne0 : k ≠ 0 := by
    intro hk0
    have h1V : e₀ ⟨Q, hQ_mem⟩ ∈ V := by
      change e₀ ⟨Q, hQ_mem⟩ ∈ (V : Set ℤ_[p])
      rw [hk_eq, hk0, pow_zero]
      exact one_dvd _
    obtain ⟨g, hgU, hg_eq⟩ := AddSubgroup.mem_map.mp h1V
    exact hQ_not_U ((e₀.injective hg_eq) ▸ hgU)
  have hy_norm_of_hx :
      ∀ {x y : ℚ_[p]},
        (E.twistCurve d).toAffine.Nonsingular x y → ‖x‖ = 1 → ‖y‖ = 1 := by
    intro x y hns hx1
    have heq : y ^ 2 = x ^ 3 + ((E.a : ℚ_[p]) * d ^ 2 * x + (E.b : ℚ_[p]) * d ^ 3) := by
      have he := (WeierstrassCurve.Affine.equation_iff x y).mp hns.1
      simp only [EllipticModelℤ.twistCurve, zero_mul, add_zero] at he
      linear_combination he
    have hpinv : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp_gt1
    have hterm1 : ‖(E.a : ℚ_[p]) * d ^ 2 * x‖ < 1 := by
      rw [norm_mul, norm_mul, norm_pow, hx1, mul_one, hd_norm, zpow_neg_one]
      have hle : ‖(E.a : ℚ_[p])‖ * ((p : ℝ)⁻¹) ^ 2 ≤ ((p : ℝ)⁻¹) ^ 2 :=
        mul_le_of_le_one_left (sq_nonneg _) (padic_norm_intCast_le_one E.a)
      exact hle.trans_lt (pow_lt_one₀ (by positivity) hpinv (by decide))
    have hterm2 : ‖(E.b : ℚ_[p]) * d ^ 3‖ < 1 := by
      rw [norm_mul, norm_pow, hd_norm, zpow_neg_one]
      have hle : ‖(E.b : ℚ_[p])‖ * ((p : ℝ)⁻¹) ^ 3 ≤ ((p : ℝ)⁻¹) ^ 3 :=
        mul_le_of_le_one_left (pow_nonneg (by positivity) 3) (padic_norm_intCast_le_one E.b)
      exact hle.trans_lt (pow_lt_one₀ (by positivity) hpinv (by decide))
    have hpert_lt : ‖(E.a : ℚ_[p]) * d ^ 2 * x + (E.b : ℚ_[p]) * d ^ 3‖ < 1 :=
      (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hterm1 hterm2)
    have hx3_norm : ‖x ^ 3‖ = 1 := by
      rw [norm_pow, hx1, one_pow]
    have hne_norm :
        ‖x ^ 3‖ ≠ ‖(E.a : ℚ_[p]) * d ^ 2 * x + (E.b : ℚ_[p]) * d ^ 3‖ :=
      (hpert_lt.trans_eq hx3_norm.symm).ne.symm
    have hy2 : ‖y‖ ^ 2 = 1 := by
      rw [← norm_pow, heq, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hne_norm]
      rw [hx3_norm, max_eq_left hpert_lt.le]
    nlinarith [norm_nonneg y]
  let t_mod : G → ZMod p := fun P ↦
    match P.1 with
    | 0 => 0
    | .some x y h =>
      if hx1 : ‖x‖ = 1 then
        have hxy_le : ‖x / y‖ ≤ 1 := by
          rw [norm_div, hx1, hy_norm_of_hx h hx1, div_one]
        PadicInt.toZMod (⟨x / y, hxy_le⟩ : ℤ_[p])
      else 0
  have ht_mod_inj : ∀ P₁ P₂ : G, t_mod P₁ = t_mod P₂ → P₁ - P₂ ∈ U := by
    intro P₁ P₂ ht_eq
    have h_or : ∀ P : G, P ∈ U ∨ ∃ x y h, P.1 = .some x y h ∧ ‖x‖ = 1 := by
      intro P
      have hmem := (mem_ramifiedGoodSubgroup_iff hp2 hd hdv P.1).mp P.2
      rcases hP_cases : P.1 with _ | ⟨x, y, h⟩
      · apply Or.inl
        change P.1 ∈ U_amb
        rw [hP_cases]
        exact U_amb.zero_mem
      · rw [hP_cases, WeierstrassCurve.Affine.Point.xCoord_some] at hmem
        rcases hmem with h0 | ⟨hx_ne, hx_val⟩
        · exact absurd h0 (WeierstrassCurve.Affine.Point.some_ne_zero h)
        · have hx_ge1 : 1 ≤ ‖x‖ := by
            rw [Padic.norm_eq_zpow_neg_valuation hx_ne, ← zpow_zero (p : ℝ)]
            exact zpow_le_zpow_right₀ hp_gt1.le (by omega)
          rcases eq_or_lt_of_le hx_ge1 with hx1 | hxgt
          · exact Or.inr ⟨x, y, h, rfl, hx1.symm⟩
          · apply Or.inl
            change (P : (E.twistCurve d).toAffine.Point) ∈ U_amb
            rw [hP_cases]
            have hns_Wd : (W_d.baseChange ℚ_[p]).toAffine.Nonsingular x y := by
              simpa [hW_eq] using h
            exact ⟨.some x y hns_Wd,
              point_mem_formalGroupLevel_one_of_norm_gt_one W_d rfl rfl rfl hns_Wd hxgt,
              pointAddEquivOfEq_some hW_eq _ _ _⟩
    have ht_zero_iff : ∀ P : G, t_mod P = 0 ↔ P ∈ U := by
      intro P
      rcases h_or P with hU | ⟨x, y, h, hP, hx1⟩
      · refine ⟨fun _ ↦ hU, fun _ ↦ ?_⟩
        rcases hP_cases : P.1 with _ | ⟨x, y, h⟩
        · simp [t_mod, hP_cases]
        · have hx_ne1 : ‖x‖ ≠ 1 := by
            intro hx1
            linarith [hU_gt1 hP_cases hU]
          simp [t_mod, hP_cases, hx_ne1]
      · have hxy1 : ‖x / y‖ = 1 := by
          rw [norm_div, hx1, hy_norm_of_hx h hx1, div_one]
        have ht_nz : t_mod P ≠ 0 := by
          let z : ℤ_[p] := ⟨x / y, hxy1.le⟩
          have htm_eq : t_mod P = z.toZMod := by
            simp [t_mod, hP, dite_eq_left hx1, z]
          rw [htm_eq, ne_eq, padicInt_toZMod_eq_zero_iff z]
          exact not_not.mpr ((padicInt_isUnit_iff_norm_eq_one z).mpr hxy1)
        refine ⟨fun h0 ↦ absurd h0 ht_nz, fun hU ↦ ?_⟩
        exfalso
        linarith [hU_gt1 hP hU]
    rcases h_or P₁ with hU₁ | ⟨x₁, y₁, h₁, hP₁, hx₁⟩
    · exact U.sub_mem hU₁ ((ht_zero_iff P₂).mp (((ht_zero_iff P₁).mpr hU₁) ▸ ht_eq.symm))
    · rcases h_or P₂ with hU₂ | ⟨x₂, y₂, h₂, hP₂, hx₂⟩
      · exact U.sub_mem ((ht_zero_iff P₁).mp (((ht_zero_iff P₂).mpr hU₂) ▸ ht_eq)) hU₂
      · have hy₁ : ‖y₁‖ = 1 := hy_norm_of_hx h₁ hx₁
        have hy₂ : ‖y₂‖ = 1 := hy_norm_of_hx h₂ hx₂
        have hxy_zmod :
            ∀ {x y : ℚ_[p]} (h : (E.twistCurve d).toAffine.Nonsingular x y)
              (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hxy_le : ‖x / y‖ ≤ 1),
              let X : ℤ_[p] := ⟨x, hx.le⟩
              let Y : ℤ_[p] := ⟨y, hy.le⟩
              let T : ℤ_[p] := ⟨x / y, hxy_le⟩
              X.toZMod = T.toZMod⁻¹ ^ 2 ∧ Y.toZMod = T.toZMod⁻¹ ^ 3 ∧ Y.toZMod ≠ 0 := by
          intro x y h hx hy hxy_le X Y T
          have hz_nz : ∀ {z : ℤ_[p]}, ‖(z : ℚ_[p])‖ = 1 → z.toZMod ≠ 0 := by
            intro z hz h0
            exact ((padicInt_toZMod_eq_zero_iff z).mp h0)
              ((padicInt_isUnit_iff_norm_eq_one z).mpr hz)
          have hX_ne : X.toZMod ≠ 0 := hz_nz hx
          have hY_ne : Y.toZMod ≠ 0 := hz_nz hy
          have hT_norm : ‖(T : ℚ_[p])‖ = 1 := by
            change ‖x / y‖ = 1
            rw [norm_div, hx, hy, div_one]
          have hT_ne : T.toZMod ≠ 0 := hz_nz hT_norm
          have hd_not_unit : ¬ IsUnit d_int := by
            rw [padicInt_isUnit_iff_norm_eq_one]
            exact hd_lt1.ne
          have hd_ker : d_int.toZMod = 0 :=
            (padicInt_toZMod_eq_zero_iff d_int).mpr hd_not_unit
          have hrel : Y.toZMod ^ 2 = X.toZMod ^ 3 := by
            have hc : Y ^ 2 =
                X ^ 3 + (E.a : ℤ_[p]) * d_int ^ 2 * X + (E.b : ℤ_[p]) * d_int ^ 3 := by
              ext
              have he := (WeierstrassCurve.Affine.equation_iff x y).mp h.1
              simp only [EllipticModelℤ.twistCurve, zero_mul, add_zero] at he
              change y ^ 2 = x ^ 3 + (E.a : ℚ_[p]) * d ^ 2 * x + (E.b : ℚ_[p]) * d ^ 3
              linear_combination he
            simpa [hd_ker] using congrArg PadicInt.toZMod hc
          have hxy : T.toZMod * Y.toZMod = X.toZMod := by
            have hy_ne : y ≠ 0 := by
              intro h0
              simp [h0] at hy
            have hm : T * Y = X := by
              ext
              change (x / y) * y = x
              exact div_mul_cancel₀ _ hy_ne
            simpa using congrArg PadicInt.toZMod hm
          have hX_pow : X.toZMod = T.toZMod⁻¹ ^ 2 := by
            have hy3 : T.toZMod ^ 2 * X.toZMod ^ 3 = X.toZMod ^ 2 := by
              rw [← hrel, ← mul_pow, hxy]
            have h1 : T.toZMod ^ 2 * X.toZMod = 1 := by
              apply mul_left_cancel₀ (pow_ne_zero 2 hX_ne)
              linear_combination hy3
            rw [inv_pow]
            exact eq_inv_of_mul_eq_one_right h1
          have hY_pow : Y.toZMod = T.toZMod⁻¹ ^ 3 := by
            apply mul_left_cancel₀ hT_ne
            have hpow3 :
                T.toZMod * T.toZMod⁻¹ ^ 3 = (T.toZMod * T.toZMod⁻¹) * T.toZMod⁻¹ ^ 2 := by
              ring
            rw [hxy, hX_pow, hpow3, mul_inv_cancel₀ hT_ne, one_mul]
          exact ⟨hX_pow, hY_pow, hY_ne⟩
        have hxy₁_le : ‖x₁ / y₁‖ ≤ 1 := by
          rw [norm_div, hx₁, hy₁, div_one]
        have hxy₂_le : ‖x₂ / y₂‖ ≤ 1 := by
          rw [norm_div, hx₂, hy₂, div_one]
        let X₁ : ℤ_[p] := ⟨x₁, hx₁.le⟩
        let Y₁ : ℤ_[p] := ⟨y₁, hy₁.le⟩
        let X₂ : ℤ_[p] := ⟨x₂, hx₂.le⟩
        let Y₂ : ℤ_[p] := ⟨y₂, hy₂.le⟩
        let T₁ : ℤ_[p] := ⟨x₁ / y₁, hxy₁_le⟩
        let T₂ : ℤ_[p] := ⟨x₂ / y₂, hxy₂_le⟩
        obtain ⟨hX₁, hY₁, hY₁_ne⟩ := hxy_zmod h₁ hx₁ hy₁ hxy₁_le
        obtain ⟨hX₂, hY₂, _⟩ := hxy_zmod h₂ hx₂ hy₂ hxy₂_le
        have hT_eq : T₁.toZMod = T₂.toZMod := by
          dsimp only [t_mod] at ht_eq
          rw [hP₁, hP₂] at ht_eq
          simpa [hx₁, hx₂, T₁, T₂] using ht_eq
        have hx_diff_lt : ‖x₁ - x₂‖ < 1 := by
          have h0 : (X₁ - X₂).toZMod = 0 := by
            rw [map_sub, hX₁, hT_eq, hX₂, sub_self]
          rw [padicInt_toZMod_eq_zero_iff, padicInt_isUnit_iff_norm_eq_one] at h0
          have hne_one : ‖((X₁ - X₂ : ℤ_[p]) : ℚ_[p])‖ ≠ 1 := h0
          have hle_one : ‖((X₁ - X₂ : ℤ_[p]) : ℚ_[p])‖ ≤ 1 := by
            rw [← PadicInt.norm_def]
            exact PadicInt.norm_le_one _
          exact lt_of_le_of_ne hle_one hne_one
        have hy_sum_norm : ‖y₁ + y₂‖ = 1 := by
          have hne : (Y₁ + Y₂).toZMod ≠ 0 := by
            rw [map_add, hY₁, hY₂, ← hT_eq, ← two_mul]
            exact mul_ne_zero (two_ne_zero_zmod hp2) (hY₁.symm ▸ hY₁_ne)
          rw [ne_eq, padicInt_toZMod_eq_zero_iff, padicInt_isUnit_iff_norm_eq_one] at hne
          exact not_not.mp hne
        change (P₁.1 - P₂.1) ∈ U_amb
        rw [hP₁, hP₂, sub_eq_add_neg, WeierstrassCurve.Affine.Point.neg_some]
        have hnegY2 : (E.twistCurve d).toAffine.negY x₂ y₂ = -y₂ := by
          simp [WeierstrassCurve.Affine.negY, EllipticModelℤ.twistCurve]
        rcases eq_or_ne x₁ x₂ with rfl | hx_eq
        · have hy_sq : y₁ ^ 2 = y₂ ^ 2 := by
            have he1 := (WeierstrassCurve.Affine.equation_iff x₁ y₁).mp h₁.1
            have he2 := (WeierstrassCurve.Affine.equation_iff x₁ y₂).mp h₂.1
            simp only [EllipticModelℤ.twistCurve, zero_mul, add_zero] at he1 he2
            linear_combination he1 - he2
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy_sq with rfl | hy_neg
          · have hneg_eq :
                WeierstrassCurve.Affine.Point.some x₁
                  ((E.twistCurve d).toAffine.negY x₁ y₁)
                  ((WeierstrassCurve.Affine.nonsingular_neg x₁ y₁).mpr h₂) =
                -WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ :=
              (WeierstrassCurve.Affine.Point.neg_some h₁).symm
            rw [hneg_eq, add_neg_cancel]
            exact U_amb.zero_mem
          · exfalso
            have hz : y₁ + y₂ = 0 := by
              rw [hy_neg, neg_add_cancel]
            rw [hz, norm_zero] at hy_sum_norm
            exact zero_ne_one hy_sum_norm
        · have hneg_y2 :
              (E.twistCurve d).toAffine.Nonsingular x₂
                ((E.twistCurve d).toAffine.negY x₂ y₂) :=
            (WeierstrassCurve.Affine.nonsingular_neg x₂ y₂).mpr h₂
          have hne_pair :
              ¬(x₁ = x₂ ∧
                y₁ = (E.twistCurve d).toAffine.negY x₂
                  ((E.twistCurve d).toAffine.negY x₂ y₂)) :=
            fun h ↦ hx_eq h.1
          rw [WeierstrassCurve.Affine.Point.add_some hne_pair]
          set L :=
            (E.twistCurve d).toAffine.slope
              x₁ x₂ y₁ ((E.twistCurve d).toAffine.negY x₂ y₂)
          set x₃ := (E.twistCurve d).toAffine.addX x₁ x₂ L
          set y₃ := (E.twistCurve d).toAffine.addY x₁ x₂ y₁ L
          have hL_eq : L = (y₁ + y₂) / (x₁ - x₂) := by
            dsimp only [L]
            rw [WeierstrassCurve.Affine.slope_of_X_ne hx_eq, hnegY2, sub_neg_eq_add]
          have hL_gt1 : 1 < ‖L‖ := by
            rw [hL_eq, norm_div, hy_sum_norm, one_div]
            exact (one_lt_inv₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hx_eq))).mpr hx_diff_lt
          have hx₃_eq : x₃ = L ^ 2 - (x₁ + x₂) := by
            dsimp [x₃, WeierstrassCurve.Affine.addX]
            simp only [EllipticModelℤ.twistCurve, zero_mul, sub_zero]
            ring
          have hlt : ‖-(x₁ + x₂)‖ < ‖L ^ 2‖ := by
            rw [norm_neg, norm_pow]
            have hadd_le : ‖x₁ + x₂‖ ≤ 1 :=
              (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx₁.le hx₂.le)
            exact hadd_le.trans_lt (one_lt_pow₀ hL_gt1 two_ne_zero)
          have hx₃_gt1 : 1 < ‖x₃‖ := by
            rw [hx₃_eq, sub_eq_add_neg,
              IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne']
            rw [max_eq_left hlt.le, norm_pow]
            exact one_lt_pow₀ hL_gt1 two_ne_zero
          have hns_sum : (E.twistCurve d).toAffine.Nonsingular x₃ y₃ :=
            WeierstrassCurve.Affine.nonsingular_add h₁ hneg_y2 hne_pair
          have hns_Wd : (W_d.baseChange ℚ_[p]).toAffine.Nonsingular x₃ y₃ := by
            simpa [hW_eq] using hns_sum
          exact ⟨.some x₃ y₃ hns_Wd,
            point_mem_formalGroupLevel_one_of_norm_gt_one W_d rfl rfl rfl hns_Wd hx₃_gt1,
            pointAddEquivOfEq_some hW_eq _ _ _⟩
  have hk_eq_one : k = 1 := by
    by_contra hk_ne1
    have hcard_lt : Fintype.card (ZMod p) < Fintype.card (Fin (p + 1)) := by
      rw [ZMod.card, Fintype.card_fin]
      omega
    obtain ⟨i, j, hij, hfeq⟩ :=
      Fintype.exists_ne_map_eq_of_card_lt
        (fun i : Fin (p + 1) ↦ t_mod (e₀.symm (i.1 : ℤ_[p]))) hcard_lt
    obtain ⟨a, b, hab, hbp, hsub_U⟩ :
        ∃ a b : ℕ, a < b ∧ b ≤ p ∧
          e₀.symm (b : ℤ_[p]) - e₀.symm (a : ℤ_[p]) ∈ U := by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
      · exact ⟨i.1, j.1, hlt, by omega, ht_mod_inj _ _ hfeq.symm⟩
      · exact ⟨j.1, i.1, hgt, by omega, ht_mod_inj _ _ hfeq⟩
    have hba_eq :
        e₀ (e₀.symm (b : ℤ_[p]) - e₀.symm (a : ℤ_[p])) = ((b - a : ℕ) : ℤ_[p]) := by
      rw [map_sub, e₀.apply_symm_apply, e₀.apply_symm_apply, Nat.cast_sub hab.le]
    have hba_V : ((b - a : ℕ) : ℤ_[p]) ∈ (V : Set ℤ_[p]) :=
      ⟨_, hsub_U, hba_eq⟩
    rw [hk_eq] at hba_V
    have hnorm := (padicInt_dvd_iff_norm_le k ((b - a : ℕ) : ℤ_[p])).mp hba_V
    rw [PadicInt.coe_natCast] at hnorm
    set m : ℕ := b - a
    have hm_pos : 1 ≤ m := by omega
    rcases lt_or_eq_of_le (show m ≤ p by omega) with hm_lt | hm_eq
    · have hp_ndvd_m : ¬ p ∣ m := by
        intro hm
        have := Nat.le_of_dvd hm_pos hm
        omega
      rw [padic_norm_ofNat_eq_one_of_not_dvd hp_ndvd_m,
        ← zpow_zero (p : ℝ), zpow_le_zpow_iff_right₀ hp_gt1] at hnorm
      omega
    · rw [hm_eq, padic_norm_natCast_eq_inv,
        ← zpow_neg_one, zpow_le_zpow_iff_right₀ hp_gt1] at hnorm
      omega
  intro hQ_smul
  obtain ⟨g, hg_mem, hg_eq⟩ := AddSubgroup.mem_map.mp hQ_smul
  have he_smul : (⟨Q, hQ_mem⟩ : G) = p • (⟨g, hg_mem⟩ : G) := Subtype.ext hg_eq.symm
  have he_V : e₀ ⟨Q, hQ_mem⟩ ∈ V := by
    change e₀ ⟨Q, hQ_mem⟩ ∈ (V : Set ℤ_[p])
    rw [hk_eq, hk_eq_one, pow_one]
    refine ⟨e₀ ⟨g, hg_mem⟩, ?_⟩
    rw [he_smul, map_nsmul, nsmul_eq_mul]
  obtain ⟨u, huU, hueq⟩ := AddSubgroup.mem_map.mp he_V
  exact hQ_not_U ((e₀.injective hueq) ▸ huU)

private lemma int_pow_add_taylor (a h : ℤ) (n : ℕ) :
    h ^ 2 ∣ (a + h) ^ n - (a ^ n + h * (n : ℤ) * a ^ (n - 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rcases n with _ | n
    · simp
    · rcases ih with ⟨q, hq⟩
      refine ⟨((n + 1 : ℕ) : ℤ) * a ^ n + (a + h) * q, ?_⟩
      rw [Nat.add_sub_cancel] at hq
      have hpow : (a + h) ^ (n + 1) = a ^ (n + 1) + h * ((n + 1 : ℕ) : ℤ) * a ^ n + h ^ 2 * q := by
        linear_combination hq
      rw [pow_succ', hpow]
      push_cast
      ring

private lemma int_poly_eval_add_taylor (f : Polynomial ℤ) (a h : ℤ) :
    h ^ 2 ∣ f.eval (a + h) - (f.eval a + h * f.derivative.eval a) := by
  induction f using Polynomial.induction_on' with
  | add f₁ f₂ ih₁ ih₂ =>
    simp only [Polynomial.eval_add, Polynomial.derivative_add]
    have heq : f₁.eval (a + h) + f₂.eval (a + h) -
        (f₁.eval a + f₂.eval a + h * (f₁.derivative.eval a + f₂.derivative.eval a)) =
        (f₁.eval (a + h) - (f₁.eval a + h * f₁.derivative.eval a)) +
        (f₂.eval (a + h) - (f₂.eval a + h * f₂.derivative.eval a)) := by ring
    rw [heq]
    exact dvd_add ih₁ ih₂
  | monomial n c =>
    simp only [Polynomial.eval_monomial, Polynomial.derivative_monomial]
    have hm : h ^ 2 ∣ c * ((a + h) ^ n - (a ^ n + h * (n : ℤ) * a ^ (n - 1))) :=
      dvd_mul_of_dvd_right (int_pow_add_taylor a h n) c
    simpa [mul_add, mul_sub, mul_left_comm, mul_assoc] using hm

private lemma mestre_ramified_s0 (E : EllipticModelℤ) (hncm : E.IsNonCM)
    {p : ℕ} [hp : Fact p.Prime] (hp5 : 5 ≤ p) (hp_mod4 : p % 4 = 1)
    (hnd : ¬ ((p : ℤ) ∣ mestreBadConst E)) (d : ℚ_[p]) (hd : d ≠ 0) (hdv : d.valuation = 1) :
    ∃ s₀ : ℤ, ∀ s : ℤ, (p : ℤ) ^ 2 ∣ s - s₀ →
      let D : ℚ := ((mestreG E).eval s : ℤ)
      ∃ (hD : D ≠ 0) (u₀ : ℚ_[p]) (hu₀ : u₀ ≠ 0), d = u₀ ^ 2 * (D : ℚ_[p]) ∧
        ∀ (u : ℚ_[p]) (hu : u ≠ 0) (hdu : d = u ^ 2 * (D : ℚ_[p])),
          let H := mestreHypothesesH0ToH2OfNonCM E hncm
          let h_ab := nonCM_imp_ab_ne_zero E hncm
          have hp₁ : H.ϕ₁.HasGoodReductionAt p :=
            mestreMorphism₁_hasGoodReductionAt E h_ab.1 h_ab.2 hp.out hnd
          let ptRat : HyperellipticAffinePoint (H.C.g.map (Int.castRingHom ℚ)) D :=
            ⟨(s : ℚ), 1, by
              have hcg : H.C.g = mestreG E := rfl
              rw [hcg, Polynomial.eval_map]; simp [D]⟩
          let Q₁ : (E.twistCurve d).toAffine.Point :=
            mapRatToTwist E hu hdu (evalPointRat H.ϕ₁ hp₁ hD ptRat)
          ∀ (hp2 : p ≠ 2) (_hgood : E.HasGoodReductionAt p),
            Q₁ ∈ ramifiedGoodSubgroup E hp2 d ∧
            Q₁ ∉ smulPrimeSubgroup p (ramifiedGoodSubgroup E hp2 d) := by
  classical
  have hp2 : p ≠ 2 := by omega
  have h_ab := nonCM_imp_ab_ne_zero E hncm
  have hp_qp_ne : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  let d_u_qp : ℚ_[p] := d * (p : ℚ_[p])⁻¹
  have hd_u_ne : d_u_qp ≠ 0 := mul_ne_zero hd (inv_ne_zero hp_qp_ne)
  have hd_u_val : d_u_qp.valuation = 0 := by
    dsimp only [d_u_qp]
    rw [Padic.valuation_mul hd (inv_ne_zero hp_qp_ne), Padic.valuation_inv, Padic.valuation_p, hdv]; ring
  let d_u : ℤ_[p] := padicUnitLift d_u_qp hd_u_ne hd_u_val
  have hd_u_zmod : d_u.toZMod ≠ 0 := padicUnitMod_ne_zero d_u_qp hd_u_ne hd_u_val
  rcases ZMod.exists_sq_eq_neg_one_iff.mpr (show p % 4 ≠ 3 by omega) with ⟨r, hr_sq⟩
  have hr : r ^ 2 + 1 = 0 := by linear_combination -hr_sq
  have hr_ne : r ≠ 0 := fun h0 ↦ by simp [h0] at hr
  have hHr : (mestreH.map (Int.castRingHom (ZMod p))).eval r = 0 := by dsimp [mestreH]; simpa using hr
  let r₀ : ℤ := (r.val : ℤ)
  have hr₀_zmod : (r₀ : ZMod p) = r := by simp [r₀]
  obtain ⟨g₁, hg₁⟩ : (p : ℤ) ∣ (mestreG E).eval r₀ :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
      (by rw [← eval_map_intCast, hr₀_zmod]; exact mestreG_map_eval_eq_zero_of_mestreH_eval_eq_zero E hHr)
  have hg'_nz : (((mestreG E).derivative.eval r₀ : ℤ) : ZMod p) ≠ 0 := by
    rw [← eval_map_intCast, hr₀_zmod]; exact mestreG_derivative_toZMod_ne_zero_of_h_eq_zero hnd hr
  let k₀ : ZMod p := (d_u.toZMod - (g₁ : ZMod p)) * (((mestreG E).derivative.eval r₀ : ℤ) : ZMod p)⁻¹
  let s₀ : ℤ := r₀ + (p : ℤ) * (k₀.val : ℤ)
  refine ⟨s₀, fun s hs ↦ ?_⟩
  have hs_r : (s : ZMod p) = r :=
    (sub_eq_zero.mp (by
      simpa [Int.cast_sub] using (ZMod.intCast_zmod_eq_zero_iff_dvd (s - s₀) p).mpr
        (dvd_trans ⟨(p : ℤ), by ring⟩ hs))).trans (by simp [s₀, hr₀_zmod])
  obtain ⟨q_t, hq_t⟩ : (p : ℤ) ^ 2 ∣
      (mestreG E).eval s - ((p : ℤ) * g₁ + (p : ℤ) * (k₀.val : ℤ) * (mestreG E).derivative.eval r₀) := by
    have hsum := dvd_add (dvd_trans hs (Polynomial.sub_dvd_eval_sub s s₀ (mestreG E)))
      (dvd_trans ⟨(k₀.val : ℤ) ^ 2, by ring⟩ (int_poly_eval_add_taylor (mestreG E) r₀ ((p : ℤ) * (k₀.val : ℤ))))
    rwa [sub_add_sub_cancel, hg₁] at hsum
  let g_u : ℤ := g₁ + (k₀.val : ℤ) * (mestreG E).derivative.eval r₀ + (p : ℤ) * q_t
  have hg_eval_eq : (mestreG E).eval s = (p : ℤ) * g_u := by dsimp [g_u]; linear_combination hq_t
  have hg_u_zmod : (g_u : ZMod p) = d_u.toZMod := by
    dsimp only [g_u]; push_cast
    rw [ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val]
    dsimp only [k₀]; rw [mul_assoc, inv_mul_cancel₀ hg'_nz, mul_one]; ring
  have hgu_zmod_ne : (g_u : ℤ_[p]).toZMod ≠ 0 := by simpa [hg_u_zmod] using hd_u_zmod
  have hg_u_ne0 : g_u ≠ 0 := fun h0 ↦ hd_u_zmod (by simpa [h0] using hg_u_zmod.symm)
  have hD : (((mestreG E).eval s : ℤ) : ℚ) ≠ 0 := by
    rw [hg_eval_eq]; exact Int.cast_ne_zero.mpr (mul_ne_zero (Int.natCast_ne_zero.mpr hp.out.ne_zero) hg_u_ne0)
  have hD_val : (((((mestreG E).eval s : ℤ) : ℚ) : ℚ_[p])).valuation = 1 := by
    have hcast : (((((mestreG E).eval s : ℤ) : ℚ) : ℚ_[p])) = (p : ℚ_[p]) * (g_u : ℚ_[p]) := by
      rw [Rat.cast_intCast, hg_eval_eq]; push_cast; rfl
    have hgu_val : (g_u : ℚ_[p]).valuation = 0 :=
      (padic_norm_eq_zpow_iff_valuation_eq (Int.cast_ne_zero.mpr hg_u_ne0) 0).mp
        (by simpa using padic_norm_eq_one_of_toZMod_ne_zero hgu_zmod_ne)
    rw [hcast, Padic.valuation_mul hp_qp_ne (Int.cast_ne_zero.mpr hg_u_ne0), Padic.valuation_p, hgu_val, add_zero]
  obtain ⟨w, hw_ex, _⟩ := padicInt_hensel_sq_mul_unique hp2 (g_u : ℤ_[p]) hgu_zmod_ne 1 one_ne_zero
    d_u (by simpa using hg_u_zmod.symm)
  have hw_sq : d = (w : ℚ_[p]) ^ 2 * ((((mestreG E).eval s : ℤ) : ℚ) : ℚ_[p]) := by
    have h1 := congrArg (fun a : ℤ_[p] ↦ (a : ℚ_[p])) hw_ex.2
    change (g_u : ℚ_[p]) * (w : ℚ_[p]) ^ 2 = d * (p : ℚ_[p])⁻¹ at h1
    rw [Rat.cast_intCast, hg_eval_eq]; push_cast
    rw [show (w : ℚ_[p]) ^ 2 * ((p : ℚ_[p]) * (g_u : ℚ_[p])) = (p : ℚ_[p]) * ((g_u : ℚ_[p]) * (w : ℚ_[p]) ^ 2) by ring, h1]
    field_simp [hp_qp_ne]
  have hw_ne : (w : ℚ_[p]) ≠ 0 :=
    padicInt_coe_ne_zero_of_toZMod_ne_zero (by rw [hw_ex.1]; exact one_ne_zero)
  have hD_qp_ne : ((((mestreG E).eval s : ℤ) : ℚ) : ℚ_[p]) ≠ 0 := Rat.cast_ne_zero.mpr hD
  refine ⟨hD, (w : ℚ_[p]), hw_ne, hw_sq, ?_⟩
  intro u hu hdu H _ hp₁ ptRat Q₁ hp2' hgood
  have hu_norm : ‖u‖ = 1 := by
    have hm := congrArg norm hdu
    rw [norm_mul, norm_pow, padic_norm_eq_inv_of_valuation_eq_one hd hdv,
      padic_norm_eq_inv_of_valuation_eq_one hD_qp_ne hD_val] at hm
    have hu2 : ‖u‖ ^ 2 = 1 := mul_right_cancel₀ (by positivity : ((p : ℝ) ^ (-1 : ℤ)) ≠ 0) (by simpa using hm.symm)
    nlinarith [norm_nonneg u]
  have hQ₁_norm : ‖Q₁.xCoord‖ = 1 := by
    have ⟨_, _, ha_nd, hb_nd⟩ := elliptic_hasGoodReductionAt_of_not_dvd_mestreBadConst hp.out hnd
    have hb_norm : ‖(E.b : ℚ_[p])‖ = 1 := padic_norm_intCast_eq_one_of_not_dvd hb_nd
    have hb_zmod : (E.b : ZMod p) ≠ 0 := fun h ↦ hb_nd ((ZMod.intCast_zmod_eq_zero_iff_dvd E.b p).mp h)
    have hs_norm : ‖(s : ℚ_[p])‖ = 1 := by
      simpa using padic_norm_eq_one_of_toZMod_ne_zero (z := (s : ℤ_[p])) (by simpa [hs_r] using hr_ne)
    have hQs_norm : ‖((mestreQ E).map (Int.castRingHom ℚ_[p])).eval (s : ℚ_[p])‖ = 1 := by
      rw [eval_map_intCast]
      simpa using padic_norm_eq_one_of_toZMod_ne_zero (z := (((mestreQ E).eval s : ℤ) : ℤ_[p])) (by
        simpa using (show (((mestreQ E).eval s : ℤ) : ZMod p) ≠ 0 by
          rw [← eval_map_intCast, hs_r, mestreQ_map_eval_of_mestreH_eval_eq_zero E hHr]
          exact pow_ne_zero 2 hb_zmod))
    have hNs_norm : ‖(mestreN.map (Int.castRingHom ℚ_[p])).eval (s : ℚ_[p])‖ = 1 := by
      rw [eval_map_intCast]
      simpa using padic_norm_eq_one_of_toZMod_ne_zero (z := ((mestreN.eval s : ℤ) : ℤ_[p])) (by
        simpa using (show ((mestreN.eval s : ℤ) : ZMod p) ≠ 0 by
          rw [← eval_map_intCast, hs_r, mestreN_map_eval_of_mestreH_eval_eq_zero hHr]; exact one_ne_zero))
    have ha_qp_ne : (E.a : ℚ_[p]) ≠ 0 := Int.cast_ne_zero.mpr h_ab.1
    have hs_qp_ne : (s : ℚ_[p]) ≠ 0 := fun h0 ↦ by simp [h0] at hs_norm
    have hg_eval_qp : ((((mestreG E).eval s : ℤ) : ℚ) : ℚ_[p]) = -(E.a : ℚ_[p]) * (E.b : ℚ_[p]) *
        ((mestreH.map (Int.castRingHom ℚ_[p])).eval (s : ℚ_[p])) *
        (((mestreQ E).map (Int.castRingHom ℚ_[p])).eval (s : ℚ_[p])) := by
      rw [Rat.cast_intCast, ← eval_map_intCast]
      simpa [Polynomial.map_mul, Polynomial.map_C, eq_intCast] using
        congrArg (fun q : Polynomial ℤ ↦ (q.map (Int.castRingHom ℚ_[p])).eval (s : ℚ_[p])) (mestreG_eq E)
    have hHs_qp_ne : (mestreH.map (Int.castRingHom ℚ_[p])).eval (s : ℚ_[p]) ≠ 0 := fun h0 ↦
      hD_qp_ne (by rw [hg_eval_qp, h0, mul_zero, zero_mul])
    let ptQp : HyperellipticAffinePoint (H.C.g.map (Int.castRingHom ℚ_[p]))
        ((((mestreG E).eval s : ℤ) : ℚ) : ℚ_[p]) :=
      ⟨(s : ℚ_[p]), 1, by have hcg : H.C.g = mestreG E := rfl; rw [hcg, Rat.cast_intCast, eval_map_intCast]; simp⟩
    have hCa_qp : ((Polynomial.C E.a).map (Int.castRingHom ℚ_[p])).eval (s : ℚ_[p]) = (E.a : ℚ_[p]) := by simp
    have hCa2_qp : ((Polynomial.C (E.a ^ 2)).map (Int.castRingHom ℚ_[p])).eval (s : ℚ_[p]) = (E.a : ℚ_[p]) ^ 2 := by simp
    have hCb_qp : ((Polynomial.C E.b).map (Int.castRingHom ℚ_[p])).eval (s : ℚ_[p]) = (E.b : ℚ_[p]) := by simp
    have hxDen_ne : (H.ϕ₁.xDenK ℚ_[p]).eval ptQp.t ≠ 0 := by
      change ((mestreXDen₁ E).map (Int.castRingHom ℚ_[p])).eval (s : ℚ_[p]) ≠ 0
      simp only [mestreXDen₁, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
        Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, hCa_qp]
      exact mul_ne_zero (mul_ne_zero ha_qp_ne (pow_ne_zero 2 hs_qp_ne)) hHs_qp_ne
    have hrDen_ne : (H.ϕ₁.rDen.map (Int.castRingHom ℚ_[p])).eval ptQp.t ≠ 0 := by
      change ((mestreRDen₁ E).map (Int.castRingHom ℚ_[p])).eval (s : ℚ_[p]) ≠ 0
      simp only [mestreRDen₁, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
        Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, hCa2_qp]
      exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 ha_qp_ne) (pow_ne_zero 3 hs_qp_ne)) (pow_ne_zero 2 hHs_qp_ne)
    obtain ⟨hns_mid, hmid_eq⟩ := evalPointPadic_eq_some_of_frac H.ϕ₁ hp₁ hD_qp_ne rfl
      (fun h0 ↦ hrDen_ne (by simp [h0])) ptQp hxDen_ne hrDen_ne
    have hpt_base := pointCongr_baseChange_eq_evalPointPadic E H.ϕ₁ hp₁ hD ptRat
    have hptQp_eq : evalPointPadic H.ϕ₁ hp₁ hD_qp_ne (ratPtToPadic ptRat) =
        evalPointPadic H.ϕ₁ hp₁ hD_qp_ne ptQp := by congr 1
    obtain ⟨hns_q1, hq1_eq⟩ := twistIso_some E _ d u hu hdu _ _ hns_mid
    have hQ₁_some : Q₁ = .some _ _ hns_q1 :=
      (congrArg (twistIso E _ d u hu hdu) ((hpt_base.trans hptQp_eq).trans hmid_eq)).trans hq1_eq
    rw [hQ₁_some, WeierstrassCurve.Affine.Point.xCoord_some]
    have hx_simp : ((((mestreG E).eval s : ℤ) : ℚ) : ℚ_[p]) *
        ((H.ϕ₁.xNumK ℚ_[p]).eval ptQp.t / (H.ϕ₁.xDenK ℚ_[p]).eval ptQp.t) =
        ((E.b : ℚ_[p]) ^ 2 * ((mestreQ E).map (Int.castRingHom ℚ_[p])).eval (s : ℚ_[p]) *
          (mestreN.map (Int.castRingHom ℚ_[p])).eval (s : ℚ_[p])) / (s : ℚ_[p]) ^ 2 := by
      change _ * (((mestreXNum₁ E).map (Int.castRingHom ℚ_[p])).eval (s : ℚ_[p]) /
          ((mestreXDen₁ E).map (Int.castRingHom ℚ_[p])).eval (s : ℚ_[p])) = _
      simp only [mestreXNum₁, mestreXDen₁, Polynomial.map_mul, Polynomial.map_neg, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_pow,
        Polynomial.eval_X, hCa_qp, hCb_qp]
      rw [hg_eval_qp]; field_simp [ha_qp_ne, hs_qp_ne, hHs_qp_ne]
    rw [norm_mul, norm_pow, hu_norm, one_pow, one_mul, hx_simp, norm_div, norm_mul, norm_mul,
      norm_pow, norm_pow, hb_norm, hQs_norm, hNs_norm, hs_norm]
    norm_num
  have hQ₁_mem : Q₁ ∈ ramifiedGoodSubgroup E hp2' d :=
    (mem_ramifiedGoodSubgroup_iff_norm hp2' hd hdv _).mpr (Or.inr hQ₁_norm.ge)
  exact ⟨hQ₁_mem, not_mem_smulPrimeSubgroup_of_norm_xCoord_eq_one E hp5 hgood d hd hdv hp2' hQ₁_mem hQ₁_norm⟩

end RamifiedDensityHelpers

section UnramifiedSubgroupHelpers

section NonLambdaBase

variable (G : Type*) (Λ : Finset ℕ)

private noncomputable def nonLambdaPartNat : ℕ :=
  ∏ ℓ ∈ (Nat.card G).primeFactors \ Λ, ℓ ^ ((Nat.card G).factorization ℓ)

private lemma nonLambdaPartNat_pos : 0 < nonLambdaPartNat G Λ :=
  Finset.prod_pos fun _ hℓ ↦
    pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hℓ).1).pos _

private lemma coprime_lambdaPartNat_nonLambdaPartNat :
    Nat.Coprime (lambdaPartNat G Λ) (nonLambdaPartNat G Λ) := by
  refine Nat.Coprime.prod_left fun ℓ₁ hℓ₁ ↦ Nat.Coprime.prod_right fun ℓ₂ hℓ₂ ↦ ?_
  have hp₁ := Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hℓ₁).1
  have hp₂ := Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hℓ₂).1
  have hne : ℓ₁ ≠ ℓ₂ := by rintro rfl; exact (Finset.mem_sdiff.mp hℓ₂).2 (Finset.mem_inter.mp hℓ₁).2
  exact ((hp₁.coprime_iff_not_dvd.mpr fun hd ↦ hne ((hp₂.dvd_iff_eq hp₁.ne_one).mp hd).symm).pow_left _).pow_right _

private lemma lambdaPartNat_mul_nonLambdaPartNat [AddCommGroup G] [Finite G] :
    lambdaPartNat G Λ * nonLambdaPartNat G Λ = Nat.card G := by
  have hpart := Finset.prod_inter_mul_prod_sdiff (Nat.card G).primeFactors Λ
    (fun ℓ ↦ ℓ ^ ((Nat.card G).factorization ℓ))
  have hfac : ∏ ℓ ∈ (Nat.card G).primeFactors, ℓ ^ ((Nat.card G).factorization ℓ) = Nat.card G := by
    simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self Nat.card_pos.ne'
  exact hpart.trans hfac

end NonLambdaBase

section FiniteGroupLambda

variable {G : Type*} [AddCommGroup G] [Finite G] (Λ : Finset ℕ)

private lemma ellMulSubgroup_le_of_prime_sdiff_eq_top (H : AddSubgroup G)
    (hsurj : ∀ ℓ ∈ (Nat.card G).primeFactors \ Λ, H.map (ellMulQuotMk G ℓ) = ⊤) :
    ellMulSubgroup G (lambdaPartNat G Λ) ≤ H := by
  classical
  let mΛ := lambdaPartNat G Λ
  let m' := nonLambdaPartNat G Λ
  have hcard_ne : Nat.card G ≠ 0 := Nat.card_pos.ne'
  have hm_prod : mΛ * m' = Nat.card G := lambdaPartNat_mul_nonLambdaPartNat G Λ
  have hcop : Nat.Coprime mΛ m' := coprime_lambdaPartNat_nonLambdaPartNat G Λ
  have hidx_dvd_G : H.index ∣ Nat.card G := ⟨Nat.card H, by rw [mul_comm, H.card_mul_index]⟩
  have hidx_cop : Nat.Coprime H.index m' := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    let ℓ := (Nat.gcd H.index m').minFac
    have hℓ_p : ℓ.Prime := Nat.minFac_prime hne
    have hℓ_dvd : ℓ ∣ Nat.gcd H.index m' := Nat.minFac_dvd _
    have hℓ_H : ℓ ∣ H.index := hℓ_dvd.trans (Nat.gcd_dvd_left _ _)
    have hℓ_m' : ℓ ∣ m' := hℓ_dvd.trans (Nat.gcd_dvd_right _ _)
    have hℓ_G : ℓ ∣ Nat.card G := hℓ_H.trans hidx_dvd_G
    have hℓ_not_Λ : ℓ ∉ Λ := fun hmem ↦ by
      have h1 : ℓ ∣ mΛ := dvd_trans (dvd_pow_self ℓ (by
          have := (Nat.Prime.dvd_iff_one_le_factorization hℓ_p hcard_ne).mp hℓ_G; omega))
        (Finset.dvd_prod_of_mem _ (Finset.mem_inter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hℓ_p, hℓ_G, hcard_ne⟩, hmem⟩))
      exact hℓ_p.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd h1 hℓ_m')
    have hmap : H.map (ellMulQuotMk G ℓ) = ⊤ :=
      hsurj ℓ (Finset.mem_sdiff.mpr ⟨Nat.mem_primeFactors.mpr ⟨hℓ_p, hℓ_G, hcard_ne⟩, hℓ_not_Λ⟩)
    have hQ_card : ℓ ∣ Nat.card (G ⧸ H) := by rwa [← H.index_eq_card]
    have hmul_inj : Function.Injective (fun q : G ⧸ H ↦ ℓ • q) :=
      Finite.injective_iff_surjective.mpr fun q ↦ by
        obtain ⟨g, hg⟩ := QuotientAddGroup.mk'_surjective H q
        obtain ⟨h, hh, hheq⟩ := AddSubgroup.mem_map.mp (hmap ▸ trivial : ellMulQuotMk G ℓ g ∈ H.map (ellMulQuotMk G ℓ))
        obtain ⟨y, hy⟩ := (ellMulQuotMk_eq_zero_iff (g - h)).mp (by rw [map_sub, hheq, sub_self])
        refine ⟨QuotientAddGroup.mk' H y, ?_⟩
        have hh0 : QuotientAddGroup.mk' H h = 0 := (QuotientAddGroup.eq_zero_iff h).mpr hh
        rw [← map_nsmul, hy, map_sub, hh0, sub_zero, hg]
    have : Fact ℓ.Prime := ⟨hℓ_p⟩
    have : Fintype (G ⧸ H) := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card] at hQ_card
    obtain ⟨y, hy_ord⟩ := exists_prime_addOrderOf_dvd_card ℓ hQ_card
    exact (fun h0 : y = 0 ↦ by simp [h0] at hy_ord; exact hℓ_p.ne_one hy_ord.symm)
      (hmul_inj ((by rw [← hy_ord, addOrderOf_nsmul_eq_zero] : ℓ • y = 0).trans (nsmul_zero ℓ).symm))
  have hidx_dvd_mΛ : H.index ∣ mΛ := hidx_cop.dvd_of_dvd_mul_right (hm_prod ▸ hidx_dvd_G)
  rintro x ⟨g, rfl⟩
  have hq0 : QuotientAddGroup.mk' H (mΛ • g) = 0 := by
    rw [map_nsmul]
    rcases hidx_dvd_mΛ with ⟨t, ht⟩
    rw [ht, mul_comm, mul_nsmul, H.index_eq_card, addOrderOf_dvd_iff_nsmul_eq_zero.mp (addOrderOf_dvd_natCard _)]
  exact (QuotientAddGroup.eq_zero_iff _).mp hq0

private lemma unramified_mod_lift_coeffs {T₀ U₀ P₁ P₂ : G}
    (hΛ₁ : prLambda G Λ P₁ = prLambda G Λ T₀)
    (hΛ₂ : prLambda G Λ P₂ = prLambda G Λ U₀)
    (hsurj : ∀ ℓ ∈ (Nat.card G).primeFactors \ Λ,
      (AddSubgroup.zmultiples P₁ ⊔ AddSubgroup.zmultiples P₂).map (ellMulQuotMk G ℓ) = ⊤) :
    ∃ (c₁ d₁ c₂ d₂ : ℤ),
      T₀ = c₁ • P₁ + d₁ • P₂ ∧ U₀ = c₂ • P₁ + d₂ • P₂ ∧
      ((lambdaPartNat G Λ : ℤ) ∣ c₁ - 1) ∧ ((lambdaPartNat G Λ : ℤ) ∣ d₁) ∧
      ((lambdaPartNat G Λ : ℤ) ∣ c₂) ∧ ((lambdaPartNat G Λ : ℤ) ∣ d₂ - 1) := by
  let mΛ := lambdaPartNat G Λ
  let m' := nonLambdaPartNat G Λ
  have hm_prod : mΛ * m' = Nat.card G := lambdaPartNat_mul_nonLambdaPartNat G Λ
  have hcop : Nat.Coprime mΛ m' := coprime_lambdaPartNat_nonLambdaPartNat G Λ
  have hbez : Int.gcdA (m' : ℤ) (mΛ : ℤ) * (m' : ℤ) + Int.gcdB (m' : ℤ) (mΛ : ℤ) * (mΛ : ℤ) = 1 := by
    have h := Int.gcd_eq_gcd_ab (m' : ℤ) (mΛ : ℤ)
    rw [show Int.gcd (m' : ℤ) (mΛ : ℤ) = 1 by simpa [Int.gcd_natCast_natCast] using hcop.symm.gcd_eq_one] at h
    linear_combination -h
  let v : ℤ := Int.gcdB (m' : ℤ) (mΛ : ℤ)
  have hle : ellMulSubgroup G mΛ ≤ AddSubgroup.zmultiples P₁ ⊔ AddSubgroup.zmultiples P₂ :=
    ellMulSubgroup_le_of_prime_sdiff_eq_top Λ _ hsurj
  have solve_one : ∀ (X Q : G), prLambda G Λ Q = prLambda G Λ X →
      ∃ a b : ℤ, X - Q = ((mΛ : ℤ) * a) • P₁ + ((mΛ : ℤ) * b) • P₂ := fun X Q hXQ ↦ by
    have hdiff_ker : X - Q ∈ (prLambda G Λ).ker := by rw [AddMonoidHom.mem_ker, map_sub, hXQ, sub_self]
    rw [ker_prLambda] at hdiff_ker
    rcases AddSubgroup.mem_sup.mp (hle hdiff_ker) with ⟨x₁, hx₁, x₂, hx₂, hsum⟩
    rcases AddSubgroup.mem_zmultiples_iff.mp hx₁ with ⟨a, rfl⟩
    rcases AddSubgroup.mem_zmultiples_iff.mp hx₂ with ⟨b, rfl⟩
    rcases hdiff_ker with ⟨y, hy⟩
    have hm'_zero : (m' : ℤ) • (X - Q) = 0 := by
      rw [natCast_zsmul, ← hy]; change m' • (mΛ • y) = 0
      rw [← mul_nsmul, hm_prod]; exact addOrderOf_dvd_iff_nsmul_eq_zero.mp (addOrderOf_dvd_natCard y)
    refine ⟨v * a, v * b, ?_⟩
    calc X - Q = (Int.gcdA (m' : ℤ) (mΛ : ℤ) * (m' : ℤ) + v * (mΛ : ℤ)) • (X - Q) := by rw [hbez, one_zsmul]
      _ = Int.gcdA (m' : ℤ) (mΛ : ℤ) • ((m' : ℤ) • (X - Q)) + (v * (mΛ : ℤ)) • (X - Q) := by rw [add_zsmul, mul_zsmul]
      _ = ((mΛ : ℤ) * (v * a)) • P₁ + ((mΛ : ℤ) * (v * b)) • P₂ := by
          rw [hm'_zero, smul_zero, zero_add, ← hsum, smul_add, ← mul_zsmul, ← mul_zsmul]
          congr 2 <;> ring
  obtain ⟨a₁, b₁, hT⟩ := solve_one T₀ P₁ hΛ₁
  obtain ⟨a₂, b₂, hU⟩ := solve_one U₀ P₂ hΛ₂
  refine ⟨1 + (mΛ : ℤ) * a₁, (mΛ : ℤ) * b₁, (mΛ : ℤ) * a₂, 1 + (mΛ : ℤ) * b₂,
    ?_, ?_, ⟨a₁, by ring⟩, ⟨b₁, by ring⟩, ⟨a₂, by ring⟩, ⟨b₂, by ring⟩⟩
  · rw [← add_sub_cancel P₁ T₀, hT, add_zsmul, one_zsmul]; abel
  · rw [← add_sub_cancel P₂ U₀, hU, add_zsmul, one_zsmul]; abel

end FiniteGroupLambda

private lemma dense_zsmul_ball_stabilizer {p : ℕ} [hp : Fact p.Prime] {A : Type*}
    [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A]
    (e : A ≃ₜ+ ℤ_[p]) {q : A} (hq : Dense (Set.range fun n : ℤ ↦ n • q))
    {target : A} {V : Set A} (hV_open : IsOpen V) (ht : target ∈ V) :
    ∃ (z : ℤ) (M : ℕ), ∀ c : ℤ, ((p ^ M : ℕ) : ℤ) ∣ c - z → c • q ∈ V := by
  have hne : (V ∩ Set.range fun n : ℤ ↦ n • q).Nonempty := hq.inter_open_nonempty V hV_open ⟨target, ht⟩
  rcases hne with ⟨_, hzV, z, rfl⟩
  let W : Set ℤ_[p] := {x : ℤ_[p] | z • q + e.symm x ∈ V}
  have hW_open : IsOpen W := hV_open.preimage (continuous_const.add e.symm.continuous)
  have h0W : (0 : ℤ_[p]) ∈ W := by simpa [W] using hzV
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.isOpen_iff.mp hW_open 0 h0W
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one hδ_pos (inv_lt_one_of_one_lt₀ hp_gt1)
  refine ⟨z, M, fun c hc ↦ ?_⟩
  rcases hc with ⟨k, hk⟩
  have hc_eq : c = z + ((p ^ M : ℕ) : ℤ) * k := by linear_combination hk
  rw [hc_eq, add_zsmul, mul_zsmul, natCast_zsmul]
  have hball : (p ^ M) • e (k • q) ∈ W := by
    apply hδ_ball
    change dist ((p ^ M) • e (k • q)) 0 < δ
    rw [dist_zero_right, nsmul_eq_mul, PadicInt.norm_def, PadicInt.coe_mul, PadicInt.coe_natCast,
      Nat.cast_pow, norm_mul, norm_pow, Padic.norm_p]
    exact (mul_le_of_le_one_right (by positivity) (e (k • q)).2).trans_lt hM
  have h1 : e.symm ((p ^ M) • e (k • q)) = (p ^ M) • (k • q) := by
    rw [← map_nsmul, e.symm_apply_apply]
  change z • q + e.symm ((p ^ M) • e (k • q)) ∈ V at hball
  rwa [h1] at hball

private def mestreUnramifiedTail (E : EllipticModelℤ) (hncm : E.IsNonCM) (Λ : Finset ℕ)
    {p : ℕ} [hp : Fact p.Prime] (hnd : ¬ ((p : ℤ) ∣ mestreBadConst E))
    (d : ℚ_[p]) (hd : d ≠ 0) (hdv : d.valuation = 0)
    (T U : (E.twistCurve d).toAffine.Point) (s : ℤ)
    (hD : (((mestreG E).eval s : ℤ) : ℚ) ≠ 0)
    (u : ℚ_[p]) (hu : u ≠ 0) (hdu : d = u ^ 2 * ((((mestreG E).eval s : ℤ) : ℚ) : ℚ_[p])) : Prop :=
  let d₀ : ZMod p := padicUnitMod d hd hdv
  let G_p := (E.twistCurve d₀).toAffine.Point
  haveI : Finite G_p := finite_point_of_finite _
  let D : ℚ := ((mestreG E).eval s : ℤ)
  ∃ cd : ℤ × ℤ × ℤ × ℤ,
    ((lambdaPartNat G_p Λ : ℤ) ∣ cd.1 - 1) ∧ ((lambdaPartNat G_p Λ : ℤ) ∣ cd.2.1) ∧
    ((lambdaPartNat G_p Λ : ℤ) ∣ cd.2.2.1) ∧ ((lambdaPartNat G_p Λ : ℤ) ∣ cd.2.2.2 - 1) ∧
    ∀ (d₁ d₂ : ℤ), ((Nat.card G_p : ℤ) ∣ d₁ - cd.2.1) → ((Nat.card G_p : ℤ) ∣ d₂ - cd.2.2.2) →
      ∀ {V W : Set (E.twistCurve d).toAffine.Point}, V ∈ 𝓝 T → W ∈ 𝓝 U →
      ∃ (c₁' c₂' : ℤ) (M₁ M₂ : ℕ),
        ((Nat.card G_p : ℤ) ∣ c₁' - cd.1) ∧ ((Nat.card G_p : ℤ) ∣ c₂' - cd.2.2.1) ∧
        ∀ (c₁ c₂ : ℤ),
          (((Nat.card G_p * p ^ M₁ : ℕ) : ℤ) ∣ c₁ - c₁') →
          (((Nat.card G_p * p ^ M₂ : ℕ) : ℤ) ∣ c₂ - c₂') →
          let H := mestreHypothesesH0ToH2OfNonCM E hncm
          let h_ab := nonCM_imp_ab_ne_zero E hncm
          have hp₁ : H.ϕ₁.HasGoodReductionAt p :=
            mestreMorphism₁_hasGoodReductionAt E h_ab.1 h_ab.2 hp.out hnd
          have hp₂ : H.ϕ₂.HasGoodReductionAt p :=
            mestreMorphism₂_hasGoodReductionAt E h_ab.1 h_ab.2 hp.out hnd
          let ptRat : HyperellipticAffinePoint (H.C.g.map (Int.castRingHom ℚ)) (((mestreG E).eval s : ℤ) : ℚ) :=
            ⟨(s : ℚ), 1, by
              have hcg : H.C.g = mestreG E := rfl
              rw [hcg, Polynomial.eval_map]; simp⟩
          let R₁ : (E.twistCurve (((mestreG E).eval s : ℤ) : ℚ)).toAffine.Point := evalPointRat H.ϕ₁ hp₁ hD ptRat
          let R₂ : (E.twistCurve (((mestreG E).eval s : ℤ) : ℚ)).toAffine.Point := evalPointRat H.ϕ₂ hp₂ hD ptRat
          mapRatToTwist E hu hdu (c₁ • R₁ + d₁ • R₂) ∈ V ∧
          mapRatToTwist E hu hdu (c₂ • R₁ + d₂ • R₂) ∈ W

private lemma mestre_unramified_local (E : EllipticModelℤ) (hncm : E.IsNonCM)
    (Λ : Finset ℕ) (κ P₀_mestre : ℕ)
    (h611 : ∀ {p : ℕ} [Fact p.Prime], P₀_mestre ≤ p →
      ∀ {d₀ : ZMod p} (hd₀ : d₀ ≠ 0)
        (R : lambdaPartQuot (E.twistCurve d₀).toAffine.Point Λ ×
          lambdaPartQuot (E.twistCurve d₀).toAffine.Point Λ),
        ¬ p ∣ Nat.card (E.twistCurve d₀).toAffine.Point →
        Nat.card (lambdaPartQuot (E.twistCurve d₀).toAffine.Point Λ) ≤ κ →
        let H := mestreHypothesesH0ToH2OfNonCM E hncm
        ∃ (hp₁ : H.ϕ₁.HasGoodReductionAt p) (hp₂ : H.ϕ₂.HasGoodReductionAt p),
          let G := (E.twistCurve d₀).toAffine.Point
          let n := ∏ ℓ ∈ (Nat.card G).primeFactors \ Λ, ℓ
          ∃ c ∈ cnRSet H.ϕ₁ H.ϕ₂ hp₁ hp₂ hd₀ Λ R n, c.w ≠ 0 ∧ H.ϕ₁.IsUnramifiedAt hp₁ hd₀ c)
    {p : ℕ} [hp : Fact p.Prime] (hp5 : 5 ≤ p) (hp_m : P₀_mestre ≤ p)
    (hnd : ¬ ((p : ℤ) ∣ mestreBadConst E))
    (d : ℚ_[p]) (hd : d ≠ 0) (hdv : d.valuation = 0)
    (hG_props : ∀ d₀ : (ZMod p)ˣ,
      ¬ p ∣ Nat.card (E.twistCurve (d₀ : ZMod p)).toAffine.Point ∧
      Nat.card (lambdaPartQuot (E.twistCurve (d₀ : ZMod p)).toAffine.Point Λ) ≤ κ)
    (T U : (E.twistCurve d).toAffine.Point) :
    ∃ s₀ : ℤ, ∀ s : ℤ, (p : ℤ) ^ 2 ∣ s - s₀ →
      let D : ℚ := ((mestreG E).eval s : ℤ)
      ∃ (hD : D ≠ 0) (u : ℚ_[p]) (hu : u ≠ 0) (hdu : d = u ^ 2 * (D : ℚ_[p])),
        mestreUnramifiedTail E hncm Λ hnd d hd hdv T U s hD u hu hdu := by
  classical
  have hp2 : p ≠ 2 := by omega
  have h_ab := nonCM_imp_ab_ne_zero E hncm
  let H := mestreHypothesesH0ToH2OfNonCM E hncm
  let d₁ : ℤ_[p] := padicUnitLift d hd hdv
  let d₀ : ZMod p := padicUnitMod d hd hdv
  have hd₁_coe : (d₁ : ℚ_[p]) = d := rfl
  have hd₁_zmod : d₁.toZMod = d₀ := rfl
  have hd₀_ne : d₀ ≠ 0 := padicUnitMod_ne_zero d hd hdv
  obtain ⟨hp_ndvd, hκ_bd⟩ := hG_props (Units.mk0 d₀ hd₀_ne)
  let G_p := (E.twistCurve d₀).toAffine.Point
  have : Finite G_p := finite_point_of_finite _
  let W₁ := E.twistCurve d₁
  have hW_eq : W₁.baseChange ℚ_[p] = E.twistCurve d :=
    (E.twistCurve_baseChange ℤ_[p] ℚ_[p] d₁).trans (congrArg E.twistCurve hd₁_coe)
  have h_red_eq : W₁.map PadicInt.toZMod = E.twistCurve d₀ :=
    (twistCurve_map_toZMod_eq E d₁).trans (congrArg E.twistCurve hd₁_zmod)
  have hgoodE : E.HasGoodReductionAt p :=
    (elliptic_hasGoodReductionAt_of_not_dvd_mestreBadConst hp.out hnd).2.1
  have : (E.toWeierstrassCurve ℚ_[p]).IsElliptic := E.isElliptic_of_charZero
  have : (E.toWeierstrassCurve (ZMod p)).IsElliptic := E.isElliptic_zmod hgoodE
  have : (E.twistCurve d).IsElliptic := isElliptic_twist_of_isElliptic E hd
  have : (W₁.baseChange ℚ_[p]).IsElliptic := hW_eq ▸ inferInstance
  have : (E.twistCurve d₀).IsElliptic := isElliptic_twist_of_isElliptic E hd₀_ne
  have : (W₁.map PadicInt.toZMod).IsElliptic := h_red_eq ▸ inferInstance
  let T₀ : G_p := pointAddEquivOfEq h_red_eq (padicReductionHom W₁ ((pointAddEquivOfEq hW_eq).symm T))
  let U₀ : G_p := pointAddEquivOfEq h_red_eq (padicReductionHom W₁ ((pointAddEquivOfEq hW_eq).symm U))
  obtain ⟨hp₁, hp₂, c, hc_mem, hc_w, hunr⟩ :=
    h611 hp_m hd₀_ne (prLambda G_p Λ T₀, prLambda G_p Λ U₀) hp_ndvd hκ_bd
  obtain ⟨hsf, hR_eq⟩ := (mem_cnRSet_iff H.ϕ₁ H.ϕ₂ hp₁ hp₂ hd₀_ne Λ _ _).mp hc_mem
  obtain ⟨s₀, hs₀, hs_canon⟩ := prop_3_4_canon H.ϕ₁ hp₁ hd₀_ne d₁ hd₁_zmod c hc_w hunr hp_ndvd
  refine ⟨s₀, fun s hs ↦ ?_⟩
  have hs'_norm : ‖((s : ℤ_[p]) : ℚ_[p]) - (s₀ : ℚ_[p])‖ ≤ (p : ℝ) ^ (-2 : ℤ) := by
    rcases hs with ⟨q, hq⟩
    have hdvd : ((p : ℤ_[p]) ^ 2) ∣ ((s : ℤ_[p]) - (s₀ : ℤ_[p])) := ⟨(q : ℤ_[p]), by exact_mod_cast hq⟩
    simpa [PadicInt.coe_sub] using (padicInt_dvd_iff_norm_le 2 _).mp hdvd
  obtain ⟨w', hw'_z, hw'_eq, hmem, _, hdense, _⟩ := hs_canon (s : ℤ_[p]) hs'_norm
  have hw'_ne : (w' : ℚ_[p]) ≠ 0 :=
    padicInt_coe_ne_zero_of_toZMod_ne_zero (hw'_z.symm ▸ hc_w)
  let D : ℚ := ((mestreG E).eval s : ℤ)
  have hD_eq_qp : (D : ℚ_[p]) = d * (w' : ℚ_[p]) ^ 2 := by
    have hm := congrArg (fun a : ℤ_[p] ↦ (a : ℚ_[p])) hw'_eq
    have hg : (((H.C.g.map (Int.castRingHom ℤ_[p])).eval (s : ℤ_[p]) : ℤ_[p]) : ℚ_[p]) = (D : ℚ_[p]) := by
      have hcg : H.C.g = mestreG E := rfl; rw [hcg, eval_map_intCast, PadicInt.coe_intCast]; rfl
    rw [PadicInt.coe_mul, PadicInt.coe_pow, hd₁_coe, hg] at hm; exact hm.symm
  have hD_qp_ne : (D : ℚ_[p]) ≠ 0 := hD_eq_qp ▸ mul_ne_zero hd (pow_ne_zero 2 hw'_ne)
  have hD : D ≠ 0 := fun h0 ↦ hD_qp_ne (by simp [h0])
  let lam : ℚ_[p]ˣ := Units.mk0 (w' : ℚ_[p]) hw'_ne
  let u : ℚ_[p] := ((lam⁻¹ : ℚ_[p]ˣ) : ℚ_[p])
  have hu : u ≠ 0 := Units.ne_zero _
  have hdu : d = u ^ 2 * (D : ℚ_[p]) := by
    rw [hD_eq_qp]; simp [u, lam, Units.val_inv_eq_inv_val]; field_simp [hw'_ne]
  let ptQp : HyperellipticAffinePoint (H.C.g.map (Int.castRingHom ℚ_[p])) (d₁ : ℚ_[p]) :=
    ⟨(s : ℚ_[p]), (w' : ℚ_[p]), by simpa [padicInt_eval_coe] using congrArg (fun a : ℤ_[p] ↦ (a : ℚ_[p])) hw'_eq⟩
  have hd₁_qp_ne : (d₁ : ℚ_[p]) ≠ 0 := by rwa [hd₁_coe]
  let Q₁ : (W₁.baseChange ℚ_[p]).toAffine.Point :=
    AddEquiv.cast (M := fun V : WeierstrassCurve ℚ_[p] ↦ V.toAffine.Point)
      (twistCurve_baseChange_padicInt_eq E d₁).symm (evalPointPadic H.ϕ₁ hp₁ hd₁_qp_ne ptQp)
  let Q₂ : (W₁.baseChange ℚ_[p]).toAffine.Point :=
    AddEquiv.cast (M := fun V : WeierstrassCurve ℚ_[p] ↦ V.toAffine.Point)
      (twistCurve_baseChange_padicInt_eq E d₁).symm (evalPointPadic H.ϕ₂ hp₂ hd₁_qp_ne ptQp)
  let ptℤ : HyperellipticAffinePoint (H.C.g.map (Int.castRingHom ℤ_[p])) d₁ := ⟨(s : ℤ_[p]), w', hw'_eq⟩
  have hsz_mod : (s : ZMod p) = c.t := by
    rw [← hs₀]
    exact sub_eq_zero.mp (by
      simpa [Int.cast_sub] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr (dvd_trans ⟨(p : ℤ), by ring⟩ hs))
  have hred_eq_aux : ∀ {ϕ : OddMorphismData E H.C.g} (hpϕ : ϕ.HasGoodReductionAt p),
      pointAddEquivOfEq h_red_eq (padicReductionHom W₁
        (AddEquiv.cast (M := fun V : WeierstrassCurve ℚ_[p] ↦ V.toAffine.Point)
          (twistCurve_baseChange_padicInt_eq E d₁).symm (evalPointPadic ϕ hpϕ hd₁_qp_ne ptQp))) =
      evalPointZMod ϕ hpϕ hd₀_ne c := fun {ϕ} hpϕ ↦ by
    have hred1 := padicReductionHom_evalPointPadic ϕ hpϕ (hd₁_zmod.symm ▸ hd₀_ne) ptℤ
    have hptc : (⟨(s : ℤ_[p]).toZMod, w'.toZMod, by
        have heq_z := congrArg PadicInt.toZMod ptℤ.eq
        rw [map_mul, map_pow, padicInt_eval_toZMod] at heq_z; exact heq_z⟩ :
        HyperellipticAffinePoint (H.C.g.map (Int.castRingHom (ZMod p))) d₁.toZMod) =
        ⟨c.t, c.w, by simpa [hd₁_zmod] using c.eq⟩ := by
      ext <;> [simpa [ptℤ] using hsz_mod; exact hw'_z]
    rw [hptc] at hred1
    exact ((pointAddEquivOfEq_trans_cast (twistCurve_map_toZMod_eq E d₁)
        (congrArg E.twistCurve hd₁_zmod) _).trans
      (congrArg (pointAddEquivOfEq (congrArg E.twistCurve hd₁_zmod)) hred1)).trans
      (pointAddEquivOfEq_evalPointZMod E ϕ hpϕ hd₁_zmod (hd₁_zmod.symm ▸ hd₀_ne) hd₀_ne c)
  have hQ₁_red : pointAddEquivOfEq h_red_eq (padicReductionHom W₁ Q₁) =
      evalPointZMod H.ϕ₁ hp₁ hd₀_ne c := hred_eq_aux hp₁
  have hQ₂_red : pointAddEquivOfEq h_red_eq (padicReductionHom W₁ Q₂) =
      evalPointZMod H.ϕ₂ hp₂ hd₀_ne c := hred_eq_aux hp₂
  have hR_pair := Prod.ext_iff.mp hR_eq
  have hΛ₁ : prLambda G_p Λ (pointAddEquivOfEq h_red_eq (padicReductionHom W₁ Q₁)) =
      prLambda G_p Λ T₀ := hQ₁_red.symm ▸ hR_pair.1
  have hΛ₂ : prLambda G_p Λ (pointAddEquivOfEq h_red_eq (padicReductionHom W₁ Q₂)) =
      prLambda G_p Λ U₀ := hQ₂_red.symm ▸ hR_pair.2
  have hsurj_Q : ∀ ℓ ∈ (Nat.card G_p).primeFactors \ Λ,
      (AddSubgroup.zmultiples (pointAddEquivOfEq h_red_eq (padicReductionHom W₁ Q₁)) ⊔
        AddSubgroup.zmultiples (pointAddEquivOfEq h_red_eq (padicReductionHom W₁ Q₂))).map
        (ellMulQuotMk G_p ℓ) = ⊤ := fun ℓ hℓ ↦ by
    rw [hQ₁_red, hQ₂_red]
    have hprod_ne : (∏ r ∈ (Nat.card G_p).primeFactors \ Λ, r) ≠ 0 :=
      (Finset.prod_pos fun r hr ↦ (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hr).1).pos).ne'
    have hℓ_dvd : ℓ ∈ (∏ r ∈ (Nat.card G_p).primeFactors \ Λ, r).primeFactors :=
      Nat.mem_primeFactors.mpr
        ⟨Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hℓ).1, Finset.dvd_prod_of_mem id hℓ, hprod_ne⟩
    have hsp := (Finset.mem_filter.mp hsf).2 ℓ hℓ_dvd
    have htA := (Finset.mem_filter.mp hsf).1
    rw [mem_spanPrimeSet_iff_of_mem H.ϕ₁ H.ϕ₂ hp₁ hp₂ hd₀_ne ℓ htA] at hsp
    have hsign := (remark_3_6_sign_indep H.ϕ₁ H.ϕ₂ hp₁ hp₂ hd₀_ne c
      (chosenPoint (H.C.g.map (Int.castRingHom (ZMod p))) d₀ htA) rfl).2.2 ℓ
    dsimp only [H] at hsign hsp
    rw [hsign] at hsp
    have hmap_zm : ∀ P : (E.twistCurve d₀).toAffine.Point,
        AddSubgroup.map (ellMulQuotMk (E.twistCurve d₀).toAffine.Point ℓ) (AddSubgroup.zmultiples P) =
          AddSubgroup.zmultiples (ellMulQuotMk (E.twistCurve d₀).toAffine.Point ℓ P) := fun P ↦ by
      ext y; simp only [AddSubgroup.mem_map, AddSubgroup.mem_zmultiples_iff]
      constructor
      · rintro ⟨x, ⟨k, rfl⟩, rfl⟩; exact ⟨k, (map_zsmul _ k P).symm⟩
      · rintro ⟨k, rfl⟩; exact ⟨k • P, ⟨k, rfl⟩, map_zsmul _ k P⟩
    dsimp only [G_p, H] at hsp ⊢
    exact (AddSubgroup.map_sup _ _ (ellMulQuotMk _ ℓ)).trans
      ((congrArg₂ (· ⊔ ·)
        (hmap_zm (evalPointZMod H.ϕ₁ hp₁ hd₀_ne c))
        (hmap_zm (evalPointZMod H.ϕ₂ hp₂ hd₀_ne c))).trans hsp)
  obtain ⟨c₁₀, d₁₀, c₂₀, d₂₀, hT₀_eq, hU₀_eq, hc₁_dvd, hd₁_dvd, hc₂_dvd, hd₂_dvd⟩ :=
    unramified_mod_lift_coeffs Λ hΛ₁ hΛ₂ hsurj_Q
  refine ⟨hD, u, hu, hdu, (c₁₀, d₁₀, c₂₀, d₂₀), hc₁_dvd, hd₁_dvd, hc₂_dvd, hd₂_dvd, ?_⟩
  intro d₁_c d₂_c hd₁_cdvd hd₂_cdvd V W hV hW
  dsimp only [mestreUnramifiedTail]
  have hp₁' : H.ϕ₁.HasGoodReductionAt p := mestreMorphism₁_hasGoodReductionAt E h_ab.1 h_ab.2 hp.out hnd
  have hp₂' : H.ϕ₂.HasGoodReductionAt p := mestreMorphism₂_hasGoodReductionAt E h_ab.1 h_ab.2 hp.out hnd
  let ptRat : HyperellipticAffinePoint (H.C.g.map (Int.castRingHom ℚ)) D :=
    ⟨(s : ℚ), 1, by have hcg : H.C.g = mestreG E := rfl; rw [hcg, Polynomial.eval_map]; simp [D]⟩
  let R₁ : (E.twistCurve D).toAffine.Point := evalPointRat H.ϕ₁ hp₁' hD ptRat
  let R₂ : (E.twistCurve D).toAffine.Point := evalPointRat H.ϕ₂ hp₂' hD ptRat
  have hmap_pt : ∀ {ϕ : OddMorphismData E H.C.g} (hpϕ hpϕ' : ϕ.HasGoodReductionAt p),
      pointAddEquivOfEq hW_eq (AddEquiv.cast (M := fun V : WeierstrassCurve ℚ_[p] ↦ V.toAffine.Point)
        (twistCurve_baseChange_padicInt_eq E d₁).symm (evalPointPadic ϕ hpϕ hd₁_qp_ne ptQp)) =
      mapRatToTwist E hu hdu (evalPointRat ϕ hpϕ' hD ptRat) := fun {ϕ} hpϕ hpϕ' ↦ by
    obtain rfl : hpϕ = hpϕ' := Subsingleton.elim _ _
    let pt_sc : HyperellipticAffinePoint (H.C.g.map (Int.castRingHom ℚ_[p])) (d * (lam : ℚ_[p]) ^ 2) :=
      ⟨(s : ℚ_[p]), 1, hD_eq_qp ▸ (by
        have hcg : H.C.g = mestreG E := rfl; dsimp only [D]; rw [hcg, Rat.cast_intCast, eval_map_intCast]; simp)⟩
    have htw_sc := evalPointPadic_twistScale ϕ hpϕ hd lam pt_sc
    have hpt_sc_eq : pt_sc.twistScale (H.C.g.map (Int.castRingHom ℚ_[p])) d lam = ptQp := by
      ext <;> [dsimp [HyperellipticAffinePoint.twistScale, pt_sc, ptQp]; exact mul_one _]
    have hcast_d := pointAddEquivOfEq_cast_evalPointPadic E ϕ hpϕ hd₁_coe hd₁_qp_ne hd hW_eq ptQp ptQp rfl rfl
    have h1 := pointCongr_evalPointPadic E ϕ hpϕ hD_eq_qp hD_qp_ne (hD_eq_qp ▸ hD_qp_ne)
      (ratPtToPadic ptRat) pt_sc (by simp [ratPtToPadic, ptRat, pt_sc]) (by simp [ratPtToPadic, ptRat, pt_sc])
    have h3 := twistIso_congr_D E hD_eq_qp hu hdu
      (by dsimp only [u, lam]; rw [Units.val_inv_eq_inv_val, Units.val_mk0]; field_simp [hw'_ne])
      (evalPointPadic ϕ hpϕ hD_qp_ne (ratPtToPadic ptRat))
    have htw_iso : twistScaleEllipticPoint E d lam (evalPointPadic ϕ hpϕ (hD_eq_qp ▸ hD_qp_ne) pt_sc) =
        twistIso E (d * (w' : ℚ_[p]) ^ 2) d u hu
          (by dsimp only [u, lam]; rw [Units.val_inv_eq_inv_val, Units.val_mk0]; field_simp [hw'_ne])
          (evalPointPadic ϕ hpϕ (hD_eq_qp ▸ hD_qp_ne) pt_sc) :=
      twistScaleEllipticPoint_eq_twistIso E lam _
    dsimp only [mapRatToTwist]
    exact (hcast_d.trans (by rw [← hpt_sc_eq, ← htw_sc, htw_iso])).trans
      ((congrArg _ h1.symm).trans (h3.trans (congrArg _ (pointCongr_baseChange_eq_evalPointPadic E ϕ hpϕ hD ptRat).symm)))
  have hQ₁_map : pointAddEquivOfEq hW_eq Q₁ = mapRatToTwist E hu hdu R₁ := hmap_pt hp₁ hp₁'
  have hQ₂_map : pointAddEquivOfEq hW_eq Q₂ = mapRatToTwist E hu hdu R₂ := hmap_pt hp₂ hp₂'
  have hmapP_lin : ∀ c_v d_v : ℤ,
      (pointAddEquivOfEq hW_eq).symm (mapRatToTwist E hu hdu (c_v • R₁ + d_v • R₂)) = c_v • Q₁ + d_v • Q₂ :=
    fun c_v d_v ↦ by
      rw [mapRatToTwist_linear E hD hu hdu c_v d_v R₁ R₂, map_add, map_zsmul, map_zsmul,
        ← hQ₁_map, ← hQ₂_map, (pointAddEquivOfEq hW_eq).symm_apply_apply, (pointAddEquivOfEq hW_eq).symm_apply_apply]
  have hcard_mul_eq0 : ∀ X : G_p, (Nat.card G_p : ℤ) • X = 0 := fun X ↦ by
    rw [natCast_zsmul]; exact addOrderOf_dvd_iff_nsmul_eq_zero.mp (addOrderOf_dvd_natCard X)
  have h_stab : ∀ (T_pt : (E.twistCurve d).toAffine.Point) (T_red : G_p) (c_tgt d_tgt : ℤ)
      (h_red_tgt : pointAddEquivOfEq h_red_eq (padicReductionHom W₁ ((pointAddEquivOfEq hW_eq).symm T_pt)) = T_red)
      (hT_eq : T_red = c_tgt • (pointAddEquivOfEq h_red_eq (padicReductionHom W₁ Q₁)) +
        d_tgt • (pointAddEquivOfEq h_red_eq (padicReductionHom W₁ Q₂)))
      (d_c : ℤ) (hd_cdvd : (Nat.card G_p : ℤ) ∣ d_c - d_tgt)
      (V_tw : Set (E.twistCurve d).toAffine.Point) (hV_tw : V_tw ∈ 𝓝 T_pt),
      ∃ (c' : ℤ) (M : ℕ), ((Nat.card G_p : ℤ) ∣ c' - c_tgt) ∧
        ∀ c : ℤ, (((Nat.card G_p * p ^ M : ℕ) : ℤ) ∣ c - c') → mapRatToTwist E hu hdu (c • R₁ + d_c • R₂) ∈ V_tw :=
    fun T_pt T_red c_tgt d_tgt h_red_tgt hT_eq d_c hd_cdvd V_tw hV_tw ↦ by
      obtain ⟨V₀, hV₀_sub, hV₀_open, hTV₀⟩ := mem_nhds_iff.mp hV_tw
      let eH : (W₁.baseChange ℚ_[p]).toAffine.Point ≃ₜ (E.twistCurve d).toAffine.Point := pointCongrHomeomorph hW_eq
      let V_W : Set (W₁.baseChange ℚ_[p]).toAffine.Point := eH ⁻¹' V₀
      have hTV_W : (pointAddEquivOfEq hW_eq).symm T_pt ∈ V_W := by
        change pointCongr hW_eq ((pointAddEquivOfEq hW_eq).symm T_pt) ∈ V₀
        rwa [pointCongr_eq_pointAddEquivOfEq, (pointAddEquivOfEq hW_eq).apply_symm_apply]
      let baseW := c_tgt • Q₁ + d_c • Q₂
      have hd_smul_eq : d_c • pointAddEquivOfEq h_red_eq (padicReductionHom W₁ Q₂) =
          d_tgt • pointAddEquivOfEq h_red_eq (padicReductionHom W₁ Q₂) := by
        rcases hd_cdvd with ⟨q, hq⟩
        rw [show d_c = d_tgt + (Nat.card G_p : ℤ) * q by linear_combination hq, add_zsmul, mul_zsmul, hcard_mul_eq0, add_zero]
      have hΔ_mem : (pointAddEquivOfEq hW_eq).symm T_pt - baseW ∈ kerReductionPadic W₁ := by
        rw [mem_kerReductionPadic_iff, ← padicReductionHom_eq_zero_iff W₁, ← pointAddEquivOfEq_zero_iff h_red_eq,
          map_sub, pointAddEquivOfEq_sub_deq, h_red_tgt, hT_eq]
        dsimp only [baseW]; rw [map_add, map_zsmul, map_zsmul, pointAddEquivOfEq_add_deq,
          pointAddEquivOfEq_zsmul_deq, pointAddEquivOfEq_zsmul_deq, hd_smul_eq, sub_self]
      let V_K : Set (kerReductionPadic W₁) :=
        {k : kerReductionPadic W₁ | baseW + (k : (W₁.baseChange ℚ_[p]).toAffine.Point) ∈ V_W}
      have hΔ_VK : (⟨(pointAddEquivOfEq hW_eq).symm T_pt - baseW, hΔ_mem⟩ : kerReductionPadic W₁) ∈ V_K := by
        change baseW + ((pointAddEquivOfEq hW_eq).symm T_pt - baseW) ∈ V_W; simpa using hTV_W
      obtain ⟨z, M, hM_prop⟩ := dense_zsmul_ball_stabilizer (formalGroupAddEquivPadic hp2 W₁) hdense
        ((hV₀_open.preimage eH.continuous).preimage (continuous_const.add continuous_subtype_val)) hΔ_VK
      refine ⟨c_tgt + (Nat.card G_p : ℤ) * z, M, ⟨z, by ring⟩, fun c ⟨q, hq⟩ ↦ hV₀_sub ?_⟩
      have hc_eq : c = c_tgt + (Nat.card G_p : ℤ) * (z + ((p ^ M : ℕ) : ℤ) * q) := by
        push_cast at hq ⊢; linear_combination hq
      have hk_mem := hM_prop (z + ((p ^ M : ℕ) : ℤ) * q) ⟨q, by ring⟩
      have heq_pt : c • Q₁ + d_c • Q₂ =
          baseW + ((z + ((p ^ M : ℕ) : ℤ) * q) • (⟨Nat.card G_p • Q₁, hmem⟩ : kerReductionPadic W₁) : _) := by
        change c • Q₁ + d_c • Q₂ = (c_tgt • Q₁ + d_c • Q₂) + ((z + ((p ^ M : ℕ) : ℤ) * q) • (Nat.card G_p • Q₁))
        rw [hc_eq, add_zsmul, mul_zsmul,
          show (z + ((p ^ M : ℕ) : ℤ) * q) • (Nat.card G_p • Q₁) =
            (Nat.card G_p : ℤ) • ((z + ((p ^ M : ℕ) : ℤ) * q) • Q₁) by
            rw [← natCast_zsmul Q₁ (Nat.card G_p), ← mul_zsmul, mul_comm, mul_zsmul]]; abel
      have hev : eH ((pointAddEquivOfEq hW_eq).symm (mapRatToTwist E hu hdu (c • R₁ + d_c • R₂))) =
          mapRatToTwist E hu hdu (c • R₁ + d_c • R₂) := by
        change pointCongr hW_eq ((pointAddEquivOfEq hW_eq).symm _) = _
        rw [pointCongr_eq_pointAddEquivOfEq, (pointAddEquivOfEq hW_eq).apply_symm_apply]
      rw [← hev, hmapP_lin, heq_pt]
      exact hk_mem
  obtain ⟨c₁', M₁, hc₁'_dvd, hc₁_ok⟩ := h_stab T T₀ c₁₀ d₁₀ rfl hT₀_eq d₁_c hd₁_cdvd V hV
  obtain ⟨c₂', M₂, hc₂'_dvd, hc₂_ok⟩ := h_stab U U₀ c₂₀ d₂₀ rfl hU₀_eq d₂_c hd₂_cdvd W hW
  exact ⟨c₁', c₂', M₁, M₂, hc₁'_dvd, hc₂'_dvd, fun c₁ c₂ hc₁ hc₂ ↦ ⟨hc₁_ok c₁ hc₁, hc₂_ok c₂ hc₂⟩⟩

end UnramifiedSubgroupHelpers

section Cor711AndTheorem13

private lemma coprime_of_no_common_prime {a b : ℕ}
    (h : ∀ r : ℕ, r.Prime → r ∣ a → r ∣ b → False) : Nat.Coprime a b := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  have hpr := Nat.minFac_prime hne
  exact h _ hpr ((Nat.minFac_dvd _).trans (Nat.gcd_dvd_left a b))
    ((Nat.minFac_dvd _).trans (Nat.gcd_dvd_right a b))

private lemma exists_nat_mem_of_prime_dvd_finset_prod {ι : Type*} {s : Finset ι}
    {f : ι → ℕ} {r : ℕ} (hr : r.Prime) (hdvd : r ∣ ∏ i ∈ s, f i) :
    ∃ i ∈ s, r ∣ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hdvd; exact absurd hdvd hr.ne_one
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha] at hdvd
    rcases hr.dvd_mul.mp hdvd with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a s, h1⟩
    · obtain ⟨i, hi, hri⟩ := ih h2; exact ⟨i, Finset.mem_insert_of_mem hi, hri⟩

/-- Positivity and pairwise coprimality of CRT moduli on `insert 1 F` for `F ⊆ S_fin`. -/
private lemma cor_7_11_modC_props (E : EllipticModelℤ) {Λ : Finset ℕ} {S : Set ℕ}
    {S_fin : Finset ℕ} (hS_sub : (S_fin : Set ℕ) ⊆ S) (h1_not_S : (1 : ℕ) ∉ S_fin)
    {L_Λ : ℕ} (hL_pos : 0 < L_Λ)
    (hdvd_L_mem_Λ : ∀ {r : ℕ}, r.Prime → r ∣ L_Λ → r ∈ Λ)
    (hS_disj : ∀ p ∈ S, ∀ q ∈ S, p ≠ q →
      ∀ r : ℕ, r.Prime → r ∉ Λ → r ∣ piPrimeProd E p → ¬ r ∣ piPrimeProd E q)
    (F : Finset ℕ) (hF_sub : F ⊆ S_fin) (modF : F → ℕ)
    (hpos : ∀ q : F, 0 < modF q)
    (hspec :
      ∀ q : F, ∀ r : ℕ, r.Prime → r ∣ modF q → r ∉ Λ ∧ r ∣ piPrimeProd E q.1) :
    let modC : ℕ → ℕ := fun q ↦
      if q = 1 then L_Λ else if hq : q ∈ F then modF ⟨q, hq⟩ else 1
    (∀ q ∈ insert 1 F, 0 < modC q) ∧
      (∀ p ∈ insert 1 F, ∀ q ∈ insert 1 F, p ≠ q → Nat.Coprime (modC p) (modC q)) := by
  intro modC
  refine ⟨fun q hq ↦ ?_, fun p hp q hq hpq ↦ ?_⟩
  · rcases Finset.mem_insert.mp hq with rfl | hqF
    · simpa [modC] using hL_pos
    · have hq1 : q ≠ 1 := fun h ↦ h1_not_S (hF_sub (h ▸ hqF))
      simpa [modC, hq1, hqF] using hpos ⟨q, hqF⟩
  · apply coprime_of_no_common_prime
    intro r hr_p hr_dp hr_dq
    rcases Finset.mem_insert.mp hp with rfl | hpF
    · rcases Finset.mem_insert.mp hq with rfl | hqF
      · exact absurd rfl hpq
      · have hq1 : q ≠ 1 := fun h ↦ h1_not_S (hF_sub (h ▸ hqF))
        dsimp only [modC] at hr_dp hr_dq
        rw [ite_eq_left rfl] at hr_dp
        rw [ite_eq_right hq1, dite_eq_left hqF] at hr_dq
        exact (hspec ⟨q, hqF⟩ r hr_p hr_dq).1 (hdvd_L_mem_Λ hr_p hr_dp)
    · rcases Finset.mem_insert.mp hq with rfl | hqF
      · have hp1 : p ≠ 1 := fun h ↦ h1_not_S (hF_sub (h ▸ hpF))
        dsimp only [modC] at hr_dp hr_dq
        rw [ite_eq_right hp1, dite_eq_left hpF] at hr_dp
        rw [ite_eq_left rfl] at hr_dq
        exact (hspec ⟨p, hpF⟩ r hr_p hr_dp).1 (hdvd_L_mem_Λ hr_p hr_dq)
      · have hp1 : p ≠ 1 := fun h ↦ h1_not_S (hF_sub (h ▸ hpF))
        have hq1 : q ≠ 1 := fun h ↦ h1_not_S (hF_sub (h ▸ hqF))
        dsimp only [modC] at hr_dp hr_dq
        rw [ite_eq_right hp1, dite_eq_left hpF] at hr_dp
        rw [ite_eq_right hq1, dite_eq_left hqF] at hr_dq
        have hsp_p := hspec ⟨p, hpF⟩ r hr_p hr_dp
        have hsp_q := hspec ⟨q, hqF⟩ r hr_p hr_dq
        exact hS_disj p (hS_sub (hF_sub hpF)) q (hS_sub (hF_sub hqF))
          hpq r hr_p hsp_p.1 hsp_p.2 hsp_q.2

/-- Local CRT data and neighborhood containment at an unramified prime `p`. -/
private lemma cor_7_11_unram_local (E : EllipticModelℤ) (hncm : E.IsNonCM) (Λ : Finset ℕ)
    {p : ℕ} [hp : Fact p.Prime] (hp_Λ : p ∉ Λ) (hnd : ¬ ((p : ℤ) ∣ mestreBadConst E))
    {d : ℚ_[p]} (hd : d ≠ 0) (hv0 : d.valuation = 0)
    {T U : (E.twistCurve d).toAffine.Point}
    {V W : Set (E.twistCurve d).toAffine.Point} (hV : V ∈ 𝓝 T) (hW : W ∈ 𝓝 U)
    {s : ℤ} (hD : (((mestreG E).eval s : ℤ) : ℚ) ≠ 0)
    {u u' : ℚ_[p]} (hu : u ≠ 0) (hu' : u' ≠ 0)
    (hdu : d = u ^ 2 * ((((mestreG E).eval s : ℤ) : ℚ) : ℚ_[p]))
    (hdu' : d = u' ^ 2 * ((((mestreG E).eval s : ℤ) : ℚ) : ℚ_[p]))
    (hu_def : u' = u)
    (htail : mestreUnramifiedTail E hncm Λ hnd d hd hv0 T U s hD u' hu' hdu')
    {L_Λ nl_p : ℕ} (hnl_pos : 0 < nl_p)
    (hlam_dvd_L :
      lambdaPartNat (E.twistCurve (padicUnitMod d hd hv0)).toAffine.Point Λ ∣ L_Λ)
    (hcop_lam_nl :
      Nat.Coprime (lambdaPartNat (E.twistCurve (padicUnitMod d hd hv0)).toAffine.Point Λ) nl_p)
    (hcop_lam_pow : ∀ M : ℕ,
      Nat.Coprime (lambdaPartNat (E.twistCurve (padicUnitMod d hd hv0)).toAffine.Point Λ) (p ^ M))
    (hnl_mul_lam :
      lambdaPartNat (E.twistCurve (padicUnitMod d hd hv0)).toAffine.Point Λ * nl_p =
        Nat.card (E.twistCurve (padicUnitMod d hd hv0)).toAffine.Point)
    (hdvd_nl_props : ∀ r : ℕ, r.Prime → r ∣ nl_p → r ∉ Λ ∧ r ∣ piPrimeProd E p)
    {d₁ d₂ : ℤ}
    (hd₁_nl : (nl_p : ℤ) ∣ d₁ - htail.choose.2.1)
    (hd₂_nl : (nl_p : ℤ) ∣ d₂ - htail.choose.2.2.2)
    (hd₁_L : (L_Λ : ℤ) ∣ d₁) (hd₂_L : (L_Λ : ℤ) ∣ d₂ - 1) :
    let H := mestreHypothesesH0ToH2OfNonCM E hncm
    let h_ab := nonCM_imp_ab_ne_zero E hncm
    let hp₁ : H.ϕ₁.HasGoodReductionAt p :=
      mestreMorphism₁_hasGoodReductionAt E h_ab.1 h_ab.2 hp.out hnd
    let hp₂ : H.ϕ₂.HasGoodReductionAt p :=
      mestreMorphism₂_hasGoodReductionAt E h_ab.1 h_ab.2 hp.out hnd
    let D : ℚ := ((mestreG E).eval s : ℤ)
    let ptRat : HyperellipticAffinePoint (H.C.g.map (Int.castRingHom ℚ)) D :=
      ⟨(s : ℚ), 1, by
        have hcg : H.C.g = mestreG E := rfl
        rw [hcg, Polynomial.eval_map]
        simp [D]⟩
    let R₁ : (E.twistCurve D).toAffine.Point := evalPointRat H.ϕ₁ hp₁ hD ptRat
    let R₂ : (E.twistCurve D).toAffine.Point := evalPointRat H.ϕ₂ hp₂ hD ptRat
    ∃ d_c : ℕ × ℕ × ℤ × ℤ,
      0 < d_c.1 ∧ 0 < d_c.2.1 ∧
      (∀ r : ℕ, r.Prime → r ∣ d_c.1 → r ∉ Λ ∧ r ∣ piPrimeProd E p) ∧
      (∀ r : ℕ, r.Prime → r ∣ d_c.2.1 → r ∉ Λ ∧ r ∣ piPrimeProd E p) ∧
      (∀ c₁ c₂ : ℤ,
        ((d_c.1 : ℤ) ∣ c₁ - d_c.2.2.1) → ((d_c.2.1 : ℤ) ∣ c₂ - d_c.2.2.2) →
        ((L_Λ : ℤ) ∣ c₁ - 1) → ((L_Λ : ℤ) ∣ c₂) →
        mapRatToTwist E hu hdu (c₁ • R₁ + d₁ • R₂) ∈ V ∧
          mapRatToTwist E hu hdu (c₂ • R₁ + d₂ • R₂) ∈ W) := by
  let G_p := (E.twistCurve (padicUnitMod d hd hv0)).toAffine.Point
  have : Finite G_p := finite_point_of_finite _
  let cd := htail.choose
  obtain ⟨hc1_lam, hd1_lam, hc2_lam, hd2_lam, hcont⟩ := htail.choose_spec
  have hcard_dvd_of : ∀ {x tgt : ℤ}, (lambdaPartNat G_p Λ : ℤ) ∣ x - tgt →
      (nl_p : ℤ) ∣ x - tgt → (Nat.card G_p : ℤ) ∣ x - tgt := by
    intro x tgt h1 h2
    rw [← hnl_mul_lam, Nat.cast_mul]
    have hcop_int : IsCoprime (lambdaPartNat G_p Λ : ℤ) (nl_p : ℤ) := by
      rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast, Int.natAbs_natCast]
      exact hcop_lam_nl
    exact hcop_int.mul_dvd h1 h2
  have hcard_pow_dvd_of : ∀ {M : ℕ} {x tgt : ℤ}, (lambdaPartNat G_p Λ : ℤ) ∣ x - tgt →
      ((nl_p * p ^ M : ℕ) : ℤ) ∣ x - tgt →
      ((Nat.card G_p * p ^ M : ℕ) : ℤ) ∣ x - tgt := by
    intro M x tgt h1 h2
    rw [← hnl_mul_lam, mul_assoc, Nat.cast_mul]
    have hcop_int : IsCoprime (lambdaPartNat G_p Λ : ℤ) ((nl_p * p ^ M : ℕ) : ℤ) := by
      rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast, Int.natAbs_natCast]
      exact hcop_lam_nl.mul_right (hcop_lam_pow M)
    exact hcop_int.mul_dvd h1 h2
  have hd₁_lam_d : (lambdaPartNat G_p Λ : ℤ) ∣ d₁ - cd.2.1 :=
    dvd_sub ((Int.natCast_dvd_natCast.mpr hlam_dvd_L).trans hd₁_L) hd1_lam
  have hd₂_lam_d : (lambdaPartNat G_p Λ : ℤ) ∣ d₂ - cd.2.2.2 := by
    have hsub := dvd_sub ((Int.natCast_dvd_natCast.mpr hlam_dvd_L).trans hd₂_L) hd2_lam
    rwa [sub_sub_sub_cancel_right] at hsub
  obtain ⟨c₁', c₂', M₁, M₂, hc₁', hc₂', hmem_VW⟩ :=
    hcont d₁ d₂ (hcard_dvd_of hd₁_lam_d hd₁_nl) (hcard_dvd_of hd₂_lam_d hd₂_nl) hV hW
  have hr_mod : ∀ M r : ℕ, r.Prime → r ∣ nl_p * p ^ M →
      r ∉ Λ ∧ r ∣ piPrimeProd E p := by
    intro M r hr_p hr_dvd
    rcases hr_p.dvd_mul.mp hr_dvd with hr_nl | hr_pow
    · exact hdvd_nl_props r hr_p hr_nl
    · have hr_eq : r = p := (Nat.prime_dvd_prime_iff_eq hr_p hp.out).mp
        (hr_p.dvd_of_dvd_pow hr_pow)
      rw [hr_eq]
      exact ⟨hp_Λ, dvd_mul_of_dvd_left (dvd_mul_right p _) _⟩
  refine ⟨(nl_p * p ^ M₁, nl_p * p ^ M₂, c₁', c₂'),
    mul_pos hnl_pos (pow_pos hp.out.pos _),
    mul_pos hnl_pos (pow_pos hp.out.pos _),
    hr_mod M₁, hr_mod M₂, ?_⟩
  intro c₁ c₂ hc₁_nl hc₂_nl hc₁_L hc₂_L
  have hc₁_lam : (lambdaPartNat G_p Λ : ℤ) ∣ c₁ - c₁' := by
    have h2 : (lambdaPartNat G_p Λ : ℤ) ∣ c₁' - cd.1 :=
      (Int.natCast_dvd_natCast.mpr (lambdaPartNat_dvd_card _ Λ)).trans hc₁'
    have h4 : (lambdaPartNat G_p Λ : ℤ) ∣ c₁' - 1 := by
      have hsum := dvd_add h2 hc1_lam
      rwa [sub_add_sub_cancel] at hsum
    have h5 := dvd_sub ((Int.natCast_dvd_natCast.mpr hlam_dvd_L).trans hc₁_L) h4
    rwa [sub_sub_sub_cancel_right] at h5
  have hc₂_lam : (lambdaPartNat G_p Λ : ℤ) ∣ c₂ - c₂' := by
    have h2 : (lambdaPartNat G_p Λ : ℤ) ∣ c₂' - cd.2.2.1 :=
      (Int.natCast_dvd_natCast.mpr (lambdaPartNat_dvd_card _ Λ)).trans hc₂'
    have h4 : (lambdaPartNat G_p Λ : ℤ) ∣ c₂' := by
      have hsum := dvd_add h2 hc2_lam
      rwa [sub_add_cancel] at hsum
    exact dvd_sub ((Int.natCast_dvd_natCast.mpr hlam_dvd_L).trans hc₂_L) h4
  have htr : ∀ R, mapRatToTwist E hu' hdu' R = mapRatToTwist E hu hdu R :=
    fun R ↦ mapRatToTwist_congr_u E hu' hu hdu' hdu hu_def R
  have hp_pair :=
    hmem_VW c₁ c₂ (hcard_pow_dvd_of hc₁_lam hc₁_nl) (hcard_pow_dvd_of hc₂_lam hc₂_nl)
  dsimp only at hp_pair
  rwa [htr, htr] at hp_pair

/-- Local CRT data and neighborhood containment at a ramified prime `p`. -/
private lemma cor_7_11_ram_local (E : EllipticModelℤ) (Λ : Finset ℕ)
    {p : ℕ} [hp : Fact p.Prime] (hp5 : 5 ≤ p) (hp2 : p ≠ 2) (hp_Λ : p ∉ Λ)
    (hp_good : E.HasGoodReductionAt p)
    {d : ℚ_[p]} (hd : d ≠ 0) (hv1 : d.valuation = 1)
    (hram_top : ramifiedGoodSubgroup E hp2 d = ⊤)
    {T U : (E.twistCurve d).toAffine.Point}
    {V W : Set (E.twistCurve d).toAffine.Point} (hV : V ∈ 𝓝 T) (hW : W ∈ 𝓝 U)
    {D : ℚ} (hD : D ≠ 0) {u : ℚ_[p]} (hu : u ≠ 0) (hdu : d = u ^ 2 * (D : ℚ_[p]))
    {R₁ R₂ : (E.twistCurve D).toAffine.Point}
    (hQ₁_mem : mapRatToTwist E hu hdu R₁ ∈ ramifiedGoodSubgroup E hp2 d)
    (hQ₁_not : mapRatToTwist E hu hdu R₁ ∉ smulPrimeSubgroup p (ramifiedGoodSubgroup E hp2 d))
    (d₁ d₂ : ℤ) {L_Λ : ℕ} :
    ∃ d_c : ℕ × ℕ × ℤ × ℤ,
      0 < d_c.1 ∧ 0 < d_c.2.1 ∧
      (∀ r : ℕ, r.Prime → r ∣ d_c.1 → r ∉ Λ ∧ r ∣ piPrimeProd E p) ∧
      (∀ r : ℕ, r.Prime → r ∣ d_c.2.1 → r ∉ Λ ∧ r ∣ piPrimeProd E p) ∧
      (∀ c₁ c₂ : ℤ,
        ((d_c.1 : ℤ) ∣ c₁ - d_c.2.2.1) → ((d_c.2.1 : ℤ) ∣ c₂ - d_c.2.2.2) →
        ((L_Λ : ℤ) ∣ c₁ - 1) → ((L_Λ : ℤ) ∣ c₂) →
        mapRatToTwist E hu hdu (c₁ • R₁ + d₁ • R₂) ∈ V ∧
          mapRatToTwist E hu hdu (c₂ • R₁ + d₂ • R₂) ∈ W) := by
  let mapP : (E.twistCurve D).toAffine.Point → (E.twistCurve d).toAffine.Point :=
    mapRatToTwist E hu hdu
  let G_ram := ramifiedGoodSubgroup E hp2 d
  let e₀ : G_ram ≃ₜ+ ℤ_[p] :=
    ramifiedGoodSubgroupEquivPadicInt E hp2 d hd hv1 (Or.inl ⟨hp5, hp_good⟩)
  have hq_dense : Dense (Set.range fun n : ℤ ↦ n • (⟨mapP R₁, hQ₁_mem⟩ : G_ram)) :=
    dense_zmultiples_in_U_of_notMem_smulPrime G_ram e₀ hQ₁_not
  obtain ⟨V₀, hV₀_sub, hV₀_open, hTV₀⟩ := mem_nhds_iff.mp hV
  obtain ⟨W₀, hW₀_sub, hW₀_open, hUW₀⟩ := mem_nhds_iff.mp hW
  have hT_mem_G : T - d₁ • mapP R₂ ∈ G_ram := by
    show T - d₁ • mapP R₂ ∈ ramifiedGoodSubgroup E hp2 d
    rw [hram_top]
    trivial
  have hU_mem_G : U - d₂ • mapP R₂ ∈ G_ram := by
    show U - d₂ • mapP R₂ ∈ ramifiedGoodSubgroup E hp2 d
    rw [hram_top]
    trivial
  have hT_add :
      (⟨T - d₁ • mapP R₂, hT_mem_G⟩ : G_ram).1 + d₁ • mapP R₂ ∈ V₀ := by
    simpa using hTV₀
  have hU_add :
      (⟨U - d₂ • mapP R₂, hU_mem_G⟩ : G_ram).1 + d₂ • mapP R₂ ∈ W₀ := by
    simpa using hUW₀
  obtain ⟨z₁_p, M₁, hz₁_ok⟩ := dense_zsmul_ball_stabilizer e₀ hq_dense
    (hV₀_open.preimage (continuous_subtype_val.add continuous_const)) hT_add
  obtain ⟨z₂_p, M₂, hz₂_ok⟩ := dense_zsmul_ball_stabilizer e₀ hq_dense
    (hW₀_open.preimage (continuous_subtype_val.add continuous_const)) hU_add
  have hr_pow : ∀ M r : ℕ, r.Prime → r ∣ p ^ M → r ∉ Λ ∧ r ∣ piPrimeProd E p := by
    intro M r hr_p hr_dvd
    have hr_eq : r = p := (Nat.prime_dvd_prime_iff_eq hr_p hp.out).mp
      (hr_p.dvd_of_dvd_pow hr_dvd)
    rw [hr_eq]
    exact ⟨hp_Λ, dvd_mul_of_dvd_left (dvd_mul_right p _) _⟩
  refine ⟨(p ^ M₁, p ^ M₂, z₁_p, z₂_p),
    pow_pos hp.out.pos _, pow_pos hp.out.pos _, hr_pow M₁, hr_pow M₂, ?_⟩
  intro c₁ c₂ hc₁ hc₂ _ _
  have hmem₁ : mapP (c₁ • R₁ + d₁ • R₂) ∈ V := by
    rw [show mapP (c₁ • R₁ + d₁ • R₂) = c₁ • mapP R₁ + d₁ • mapP R₂ from
      mapRatToTwist_linear E hD hu hdu c₁ d₁ R₁ R₂]
    exact hV₀_sub (hz₁_ok c₁ hc₁)
  have hmem₂ : mapP (c₂ • R₁ + d₂ • R₂) ∈ W := by
    rw [show mapP (c₂ • R₁ + d₂ • R₂) = c₂ • mapP R₁ + d₂ • mapP R₂ from
      mapRatToTwist_linear E hD hu hdu c₂ d₂ R₁ R₂]
    exact hW₀_sub (hz₂_ok c₂ hc₂)
  exact ⟨hmem₁, hmem₂⟩

/-- Global CRT lift of `(c₁, c₂)` from local data `hlocal_c` into `V ×ˢ W`. -/
private lemma cor_7_11_crt_combine (E : EllipticModelℤ) {Λ : Finset ℕ} {S : Set ℕ}
    {S_fin : Finset ℕ} (hS_sub : (S_fin : Set ℕ) ⊆ S) (h1_not_S : (1 : ℕ) ∉ S_fin)
    {L_Λ : ℕ} (hL_pos : 0 < L_Λ)
    (hdvd_L_mem_Λ : ∀ {r : ℕ}, r.Prime → r ∣ L_Λ → r ∈ Λ)
    (hS_disj : ∀ p ∈ S, ∀ q ∈ S, p ≠ q →
      ∀ r : ℕ, r.Prime → r ∉ Λ → r ∣ piPrimeProd E p → ¬ r ∣ piPrimeProd E q)
    [∀ p : S_fin, Fact p.1.Prime]
    (d : ∀ p : S_fin, ℚ_[p.1])
    {D : ℚ} {u : ∀ p : S_fin, ℚ_[p.1]}
    (hu_ne : ∀ p, u p ≠ 0) (hu_eq : ∀ p, d p = u p ^ 2 * (D : ℚ_[p.1]))
    {R₁ R₂ : (E.twistCurve D).toAffine.Point} {d₁ d₂ : ℤ}
    {V W : ∀ p : S_fin, Set (E.twistCurve (d p)).toAffine.Point}
    (hlocal_c : ∀ p : S_fin,
      ∃ d_c : ℕ × ℕ × ℤ × ℤ,
        0 < d_c.1 ∧ 0 < d_c.2.1 ∧
        (∀ r : ℕ, r.Prime → r ∣ d_c.1 → r ∉ Λ ∧ r ∣ piPrimeProd E p.1) ∧
        (∀ r : ℕ, r.Prime → r ∣ d_c.2.1 → r ∉ Λ ∧ r ∣ piPrimeProd E p.1) ∧
        (∀ c₁ c₂ : ℤ,
          ((d_c.1 : ℤ) ∣ c₁ - d_c.2.2.1) → ((d_c.2.1 : ℤ) ∣ c₂ - d_c.2.2.2) →
          ((L_Λ : ℤ) ∣ c₁ - 1) → ((L_Λ : ℤ) ∣ c₂) →
          mapRatToTwist E (hu_ne p) (hu_eq p) (c₁ • R₁ + d₁ • R₂) ∈ V p ∧
            mapRatToTwist E (hu_ne p) (hu_eq p) (c₂ • R₁ + d₂ • R₂) ∈ W p)) :
    ∃ PQ : ((E.twistCurve D) ⁄ ℚ).toAffine.Point × ((E.twistCurve D) ⁄ ℚ).toAffine.Point,
      (fun p : S_fin ↦
        have hu_ne_p : u p ≠ 0 := hu_ne p
        twistIso E (D : ℚ_[p.1]) (d p) (u p) hu_ne_p (hu_eq p)
          (pointCongr (E.twistCurve_baseChange ℚ ℚ_[p.1] D)
            (WeierstrassCurve.Affine.Point.baseChange
              (W' := E.twistCurve D) ℚ ℚ_[p.1] PQ.1))) ∈
        Set.pi Set.univ V ∧
      (fun p : S_fin ↦
        have hu_ne_p : u p ≠ 0 := hu_ne p
        twistIso E (D : ℚ_[p.1]) (d p) (u p) hu_ne_p (hu_eq p)
          (pointCongr (E.twistCurve_baseChange ℚ ℚ_[p.1] D)
            (WeierstrassCurve.Affine.Point.baseChange
              (W' := E.twistCurve D) ℚ ℚ_[p.1] PQ.2))) ∈
        Set.pi Set.univ W := by
  let modC₁ : ℕ → ℕ := fun q ↦
    if q = 1 then L_Λ else if hq : q ∈ S_fin then (hlocal_c ⟨q, hq⟩).choose.1 else 1
  let modC₂ : ℕ → ℕ := fun q ↦
    if q = 1 then L_Λ else if hq : q ∈ S_fin then (hlocal_c ⟨q, hq⟩).choose.2.1 else 1
  let a_c1 : ℕ → ℤ := fun q ↦
    if q = 1 then 1 else if hq : q ∈ S_fin then (hlocal_c ⟨q, hq⟩).choose.2.2.1 else 0
  let a_c2 : ℕ → ℤ := fun q ↦
    if q = 1 then 0 else if hq : q ∈ S_fin then (hlocal_c ⟨q, hq⟩).choose.2.2.2 else 0
  obtain ⟨hmodC₁_pos, hmodC₁_cop⟩ := cor_7_11_modC_props E hS_sub h1_not_S hL_pos
    hdvd_L_mem_Λ hS_disj S_fin (Subset.refl _)
    (fun q ↦ (hlocal_c q).choose.1)
    (fun q ↦ (hlocal_c q).choose_spec.1)
    (fun q ↦ (hlocal_c q).choose_spec.2.2.1)
  obtain ⟨hmodC₂_pos, hmodC₂_cop⟩ := cor_7_11_modC_props E hS_sub h1_not_S hL_pos
    hdvd_L_mem_Λ hS_disj S_fin (Subset.refl _)
    (fun q ↦ (hlocal_c q).choose.2.1)
    (fun q ↦ (hlocal_c q).choose_spec.2.1)
    (fun q ↦ (hlocal_c q).choose_spec.2.2.2.1)
  obtain ⟨c₁, hc₁_mod, _⟩ :=
    exists_int_modEq_finset (insert 1 S_fin) modC₁ hmodC₁_pos hmodC₁_cop a_c1
  obtain ⟨c₂, hc₂_mod, _⟩ :=
    exists_int_modEq_finset (insert 1 S_fin) modC₂ hmodC₂_pos hmodC₂_cop a_c2
  have hc₁_L : (L_Λ : ℤ) ∣ c₁ - 1 := by
    have hm := hc₁_mod 1 (Finset.mem_insert_self 1 S_fin)
    dsimp only [modC₁, a_c1] at hm
    rwa [ite_eq_left rfl, ite_eq_left rfl] at hm
  have hc₂_L : (L_Λ : ℤ) ∣ c₂ := by
    have hm := hc₂_mod 1 (Finset.mem_insert_self 1 S_fin)
    dsimp only [modC₂, a_c2] at hm
    rwa [ite_eq_left rfl, ite_eq_left rfl, sub_zero] at hm
  let R₁_rat : ((E.twistCurve D) ⁄ ℚ).toAffine.Point :=
    pointCongr (E.twistCurve_baseChange ℚ ℚ D).symm R₁
  let R₂_rat : ((E.twistCurve D) ⁄ ℚ).toAffine.Point :=
    pointCongr (E.twistCurve_baseChange ℚ ℚ D).symm R₂
  let PQ : ((E.twistCurve D) ⁄ ℚ).toAffine.Point × ((E.twistCurve D) ⁄ ℚ).toAffine.Point :=
    (c₁ • R₁_rat + d₁ • R₂_rat, c₂ • R₁_rat + d₂ • R₂_rat)
  have hPQ_mem : ∀ p : S_fin,
      mapRatToTwist E (hu_ne p) (hu_eq p) (c₁ • R₁ + d₁ • R₂) ∈ V p ∧
        mapRatToTwist E (hu_ne p) (hu_eq p) (c₂ • R₁ + d₂ • R₂) ∈ W p := by
    intro p
    have hp1 : p.1 ≠ 1 := fun h ↦ h1_not_S (h ▸ p.2)
    have hm₁ := hc₁_mod p.1 (Finset.mem_insert_of_mem p.2)
    have hm₂ := hc₂_mod p.1 (Finset.mem_insert_of_mem p.2)
    dsimp only [modC₁, a_c1] at hm₁
    dsimp only [modC₂, a_c2] at hm₂
    rw [ite_eq_right hp1, dite_eq_left p.2, ite_eq_right hp1, dite_eq_left p.2] at hm₁ hm₂
    exact (hlocal_c p).choose_spec.2.2.2.2 c₁ c₂ hm₁ hm₂ hc₁_L hc₂_L
  refine ⟨PQ, fun p _ ↦ ?_, fun p _ ↦ ?_⟩
  · have h1 := (hPQ_mem p).1
    have hPQ1 :
        pointCongr (E.twistCurve_baseChange ℚ ℚ D).symm (c₁ • R₁ + d₁ • R₂) =
          PQ.1 := by
      dsimp only [PQ, R₁_rat, R₂_rat]
      rw [pointCongr_add, pointCongr_zsmul, pointCongr_zsmul]
    dsimp only [mapRatToTwist] at h1
    rwa [hPQ1] at h1
  · have h2 := (hPQ_mem p).2
    have hPQ2 :
        pointCongr (E.twistCurve_baseChange ℚ ℚ D).symm (c₂ • R₁ + d₂ • R₂) =
          PQ.2 := by
      dsimp only [PQ, R₁_rat, R₂_rat]
      rw [pointCongr_add, pointCongr_zsmul, pointCongr_zsmul]
    dsimp only [mapRatToTwist] at h2
    rwa [hPQ2] at h2

/-- **Corollary 7.11** (unconditional):
For non-CM `E / ℚ` with `E(ℚ)[2] = {O}`, there exists an infinite set `S` of primes such that
for any finite `S_fin ⊆ S`, any normalized twist parameters `d : (p : S_fin) → ℚ_p^×` with
`v_p(d_p) ∈ {0, 1}`, and any target `(T, U) ∈ ∏_{p ∈ S_fin} E_{d_p}(ℚ_p)²`, there exist
`D ∈ ℚ^×` and `u_p ∈ ℚ_p^×` with `d_p = u_p² D` such that `(T, U)` lies in the closure of the
diagonal-base-change image of `E_D(ℚ) × E_D(ℚ)`. -/
theorem cor_7_11 (E : EllipticModelℤ)
    (hncm : E.IsNonCM)
    (h2tor : ∀ T : (E.toWeierstrassCurve ℚ).toAffine.Point, (2 : ℕ) • T = 0 → T = 0) :
    ∃ S : Set ℕ, S.Infinite ∧ (∀ p ∈ S, Nat.Prime p ∧ E.HasGoodReductionAt p) ∧
      ∀ (S_fin : Finset ℕ), (S_fin : Set ℕ) ⊆ S →
        ∀ (hS : ∀ p ∈ S_fin, Fact p.Prime),
        haveI : ∀ p : S_fin, Fact p.1.Prime := fun p ↦ hS p.1 p.2
        ∀ (d : ∀ p : S_fin, ℚ_[p.1]) (_hd : ∀ p, d p ≠ 0)
          (_hval : ∀ p, (d p).valuation = 0 ∨ (d p).valuation = 1)
          (T U : ∀ p : S_fin, (E.twistCurve (d p)).toAffine.Point),
        ∃ (D : ℚ) (_hD : D ≠ 0) (u : ∀ p : S_fin, ℚ_[p.1])
          (hu : ∀ p, d p = u p ^ 2 * (D : ℚ_[p.1])),
          (T, U) ∈ closure (Set.range fun PQ : ((E.twistCurve D) ⁄ ℚ).toAffine.Point ×
              ((E.twistCurve D) ⁄ ℚ).toAffine.Point ↦
            (fun p : S_fin ↦
              have hu_ne : u p ≠ 0 := fun h0 ↦ _hd p (by rw [hu p, h0]; simp)
              twistIso E (D : ℚ_[p.1]) (d p) (u p) hu_ne (hu p)
                (pointCongr (E.twistCurve_baseChange ℚ ℚ_[p.1] D)
                  (WeierstrassCurve.Affine.Point.baseChange (W' := E.twistCurve D) ℚ ℚ_[p.1] PQ.1)),
             fun p : S_fin ↦
              have hu_ne : u p ≠ 0 := fun h0 ↦ _hd p (by rw [hu p, h0]; simp)
              twistIso E (D : ℚ_[p.1]) (d p) (u p) hu_ne (hu p)
                (pointCongr (E.twistCurve_baseChange ℚ ℚ_[p.1] D)
                  (WeierstrassCurve.Affine.Point.baseChange (W' := E.twistCurve D) ℚ ℚ_[p.1] PQ.2)))) := by
  obtain ⟨Λ, κ, P₀, S, hΛ_prime, _, _, _, h611_full, hS_inf, hS_prop, hS_disj⟩ :=
    lemma_7_10 E hncm h2tor
  obtain ⟨P₀_mestre, _, hPm_le, h611⟩ := h611_full
  refine ⟨S, hS_inf, fun p hp ↦ ⟨(hS_prop p hp).1, (hS_prop p hp).2.2.2.2.2.1⟩, ?_⟩
  intro S_fin hS_sub hS_inst d hd hval T U
  have : ∀ p : S_fin, Fact p.1.Prime := fun p ↦ hS_inst p.1 p.2
  by_cases hS_empty : S_fin = ∅
  · subst hS_empty
    refine ⟨1, one_ne_zero, fun p ↦ False.elim (Finset.notMem_empty p.1 p.2),
      fun p ↦ False.elim (Finset.notMem_empty p.1 p.2), ?_⟩
    apply subset_closure
    refine ⟨(0, 0), Prod.ext ?_ ?_⟩
    · ext p
      exact False.elim (Finset.notMem_empty p.1 p.2)
    · ext p
      exact False.elim (Finset.notMem_empty p.1 p.2)
  have hS_ne : S_fin.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS_empty
  let H := mestreHypothesesH0ToH2OfNonCM E hncm
  have h_ab := nonCM_imp_ab_ne_zero E hncm
  have exUnram := fun (p : S_fin) (hv0 : (d p).valuation = 0) ↦
    mestre_unramified_local E hncm Λ κ P₀_mestre h611
      (hS_prop p.1 (hS_sub p.2)).2.2.1
      (hPm_le.trans (hS_prop p.1 (hS_sub p.2)).2.1)
      (hS_prop p.1 (hS_sub p.2)).2.2.2.2.2.2.1
      (d p) (hd p) hv0
      ((hS_prop p.1 (hS_sub p.2)).2.2.2.2.2.2.2.2.2.1 (hS_inst p.1 p.2))
      (T p) (U p)
  have exRam := fun (p : S_fin) (hv1 : (d p).valuation = 1) ↦
    mestre_ramified_s0 E hncm
      (hS_prop p.1 (hS_sub p.2)).2.2.1
      (hS_prop p.1 (hS_sub p.2)).2.2.2.2.2.2.2.1
      (hS_prop p.1 (hS_sub p.2)).2.2.2.2.2.2.1
      (d p) (hd p) hv1
  let s₀_fn : ℕ → ℤ := fun q ↦
    if hq : q ∈ S_fin then
      if hv0 : (d ⟨q, hq⟩).valuation = 0 then (exUnram ⟨q, hq⟩ hv0).choose
      else (exRam ⟨q, hq⟩ ((hval ⟨q, hq⟩).resolve_left hv0)).choose
    else 0
  obtain ⟨s, hs_mod, _⟩ :=
    exists_int_congr_prime_sq_finset S_fin (fun q hq ↦ (hS_inst q hq).out) s₀_fn
  let D : ℚ := ((mestreG E).eval s : ℤ)
  have hs_p : ∀ p : S_fin, (p.1 : ℤ) ^ 2 ∣ s - s₀_fn p.1 := fun p ↦ hs_mod p.1 p.2
  have hs_unram_spec : ∀ p : S_fin, (hv0 : (d p).valuation = 0) → _ := fun p hv0 ↦
    (exUnram p hv0).choose_spec s (by simpa [s₀_fn, p.2, hv0] using hs_p p)
  have hs_ne0 : ∀ p : S_fin, (d p).valuation = 1 → (d p).valuation ≠ 0 := by
    intro p hv1
    omega
  have hs_ram_spec := fun (p : S_fin) (hv1 : (d p).valuation = 1) ↦
    (exRam p hv1).choose_spec s (by simpa [s₀_fn, p.2, hs_ne0 p hv1] using hs_p p)
  obtain ⟨q₀, hq₀⟩ := hS_ne
  have hD : D ≠ 0 := by
    by_cases hv0 : (d ⟨q₀, hq₀⟩).valuation = 0
    · exact (hs_unram_spec ⟨q₀, hq₀⟩ hv0).1
    · exact (hs_ram_spec ⟨q₀, hq₀⟩ ((hval ⟨q₀, hq₀⟩).resolve_left hv0)).1
  have hu_unram_ex : ∀ (p : S_fin) (hv0 : (d p).valuation = 0),
      ∃ u' : ℚ_[p.1], u' ≠ 0 ∧ d p = u' ^ 2 * (D : ℚ_[p.1]) ∧
        ∀ (hu' : u' ≠ 0) (hdu' : d p = u' ^ 2 * (D : ℚ_[p.1])),
          mestreUnramifiedTail E hncm Λ (hS_prop p.1 (hS_sub p.2)).2.2.2.2.2.2.1
            (d p) (hd p) hv0 (T p) (U p) s hD u' hu' hdu' := by
    intro p hv0
    obtain ⟨_, u', hu', hdu', htail⟩ := hs_unram_spec p hv0
    exact ⟨u', hu', hdu', fun _ _ ↦ htail⟩
  have hu_ram_ex : ∀ (p : S_fin) (hv1 : (d p).valuation = 1),
      ∃ u' : ℚ_[p.1], u' ≠ 0 ∧ d p = u' ^ 2 * (D : ℚ_[p.1]) := by
    intro p hv1
    obtain ⟨_, u', hu', hdu', _⟩ := hs_ram_spec p hv1
    exact ⟨u', hu', hdu'⟩
  let u : ∀ p : S_fin, ℚ_[p.1] := fun p ↦
    if hv0 : (d p).valuation = 0 then (hu_unram_ex p hv0).choose
    else (hu_ram_ex p ((hval p).resolve_left hv0)).choose
  have hu_ne : ∀ p : S_fin, u p ≠ 0 := by
    intro p
    by_cases hv0 : (d p).valuation = 0
    · obtain ⟨hu', _⟩ := (hu_unram_ex p hv0).choose_spec
      simpa [u, hv0] using hu'
    · simpa [u, hv0] using (hu_ram_ex p ((hval p).resolve_left hv0)).choose_spec.1
  have hu_eq : ∀ p : S_fin, d p = u p ^ 2 * (D : ℚ_[p.1]) := by
    intro p
    by_cases hv0 : (d p).valuation = 0
    · obtain ⟨_, hdu', _⟩ := (hu_unram_ex p hv0).choose_spec
      simpa [u, hv0] using hdu'
    · simpa [u, hv0] using (hu_ram_ex p ((hval p).resolve_left hv0)).choose_spec.2
  refine ⟨D, hD, u, hu_eq, ?_⟩
  have hpt_eq : D * (1 : ℚ) ^ 2 = (H.C.g.map (Int.castRingHom ℚ)).eval (s : ℚ) := by
    have hcg : H.C.g = mestreG E := rfl
    rw [hcg, Polynomial.eval_map]
    simp [D]
  let ptRat : HyperellipticAffinePoint (H.C.g.map (Int.castRingHom ℚ)) D :=
    ⟨(s : ℚ), 1, hpt_eq⟩
  have hp₁_all : ∀ p : S_fin, H.ϕ₁.HasGoodReductionAt p.1 := fun p ↦
    mestreMorphism₁_hasGoodReductionAt E h_ab.1 h_ab.2 (hS_inst p.1 p.2).out
      (hS_prop p.1 (hS_sub p.2)).2.2.2.2.2.2.1
  have hp₂_all : ∀ p : S_fin, H.ϕ₂.HasGoodReductionAt p.1 := fun p ↦
    mestreMorphism₂_hasGoodReductionAt E h_ab.1 h_ab.2 (hS_inst p.1 p.2).out
      (hS_prop p.1 (hS_sub p.2)).2.2.2.2.2.2.1
  let R₁ : (E.twistCurve D).toAffine.Point :=
    evalPointRat H.ϕ₁ (hp₁_all ⟨q₀, hq₀⟩) hD ptRat
  let R₂ : (E.twistCurve D).toAffine.Point :=
    evalPointRat H.ϕ₂ (hp₂_all ⟨q₀, hq₀⟩) hD ptRat
  let mapP :
      ∀ p : S_fin, (E.twistCurve D).toAffine.Point → (E.twistCurve (d p)).toAffine.Point :=
    fun p R ↦ mapRatToTwist E (hu_ne p) (hu_eq p) R
  let S_unram : Finset ℕ :=
    S_fin.filter fun q ↦ ∃ h : q ∈ S_fin, (d ⟨q, h⟩).valuation = 0
  have h1_not_S : (1 : ℕ) ∉ S_fin := by
    intro h1
    have hp5 := (hS_prop 1 (hS_sub h1)).2.2.1
    omega
  let G_of (q : ℕ) (hq : q ∈ S_unram) : Type :=
    have hqf := (Finset.mem_filter.mp hq).1
    let hv0 := (Finset.mem_filter.mp hq).2.choose_spec
    (E.twistCurve (padicUnitMod (d ⟨q, hqf⟩) (hd ⟨q, hqf⟩) hv0)).toAffine.Point
  let cardGp : ℕ → ℕ := fun q ↦ if hq : q ∈ S_unram then Nat.card (G_of q hq) else 1
  let lambdaPartGp : ℕ → ℕ :=
    fun q ↦ if hq : q ∈ S_unram then lambdaPartNat (G_of q hq) Λ else 1
  let nonLambdaGp : ℕ → ℕ :=
    fun q ↦ if hq : q ∈ S_unram then nonLambdaPartNat (G_of q hq) Λ else 1
  let L_Λ : ℕ := ∏ ℓ ∈ Λ, ℓ ^ (S_unram.sup fun q ↦ (cardGp q).factorization ℓ)
  have hL_pos : 0 < L_Λ := Finset.prod_pos fun ℓ hℓ ↦ pow_pos (hΛ_prime ℓ hℓ).pos _
  have hnl_pos : ∀ q : ℕ, 0 < nonLambdaGp q := by
    intro q
    by_cases hq : q ∈ S_unram
    · simpa [nonLambdaGp, hq] using nonLambdaPartNat_pos (G_of q hq) Λ
    · simp [nonLambdaGp, hq]
  have hcardGp_split : ∀ p : S_fin, (hv0 : (d p).valuation = 0) →
      lambdaPartGp p.1 * nonLambdaGp p.1 = cardGp p.1 := by
    intro p hv0
    have hpU : p.1 ∈ S_unram := Finset.mem_filter.mpr ⟨p.2, p.2, hv0⟩
    have : Finite (G_of p.1 hpU) := finite_point_of_finite _
    simpa [lambdaPartGp, nonLambdaGp, cardGp, hpU] using
      lambdaPartNat_mul_nonLambdaPartNat (G_of p.1 hpU) Λ
  have hcardGp_eq : ∀ p : S_fin, (hv0 : (d p).valuation = 0) →
      cardGp p.1 = Nat.card (E.twistCurve (padicUnitMod (d p) (hd p) hv0)).toAffine.Point := by
    intro p hv0
    dsimp only [cardGp]
    rw [dite_eq_left (Finset.mem_filter.mpr ⟨p.2, p.2, hv0⟩)]
  have hlamGp_eq : ∀ p : S_fin, (hv0 : (d p).valuation = 0) →
      lambdaPartGp p.1 =
        lambdaPartNat (E.twistCurve (padicUnitMod (d p) (hd p) hv0)).toAffine.Point Λ := by
    intro p hv0
    dsimp only [lambdaPartGp]
    rw [dite_eq_left (Finset.mem_filter.mpr ⟨p.2, p.2, hv0⟩)]
  have hlam_dvd_L : ∀ q ∈ S_unram, lambdaPartGp q ∣ L_Λ := by
    intro q hq
    have hlam_eq : lambdaPartGp q =
        ∏ ℓ ∈ (cardGp q).primeFactors ∩ Λ, ℓ ^ (cardGp q).factorization ℓ := by
      dsimp only [lambdaPartGp, cardGp, lambdaPartNat]
      rw [dite_eq_left hq, dite_eq_left hq]
    rw [hlam_eq]
    exact (Finset.prod_dvd_prod_of_dvd _ _ fun ℓ _ ↦
      pow_dvd_pow ℓ (Finset.le_sup (f := fun r ↦ (cardGp r).factorization ℓ) hq)).trans
      (Finset.prod_dvd_prod_of_subset _ _ _ Finset.inter_subset_right)
  have hdvd_L_mem_Λ : ∀ {r : ℕ}, r.Prime → r ∣ L_Λ → r ∈ Λ := by
    intro r hr_p hr_L
    obtain ⟨ℓ, hℓ, hr_pow⟩ := exists_nat_mem_of_prime_dvd_finset_prod hr_p hr_L
    have hr_eq : r = ℓ :=
      (Nat.prime_dvd_prime_iff_eq hr_p (hΛ_prime ℓ hℓ)).mp (hr_p.dvd_of_dvd_pow hr_pow)
    exact hr_eq ▸ hℓ
  have hdvd_lam_mem_Λ : ∀ {q r : ℕ}, r.Prime → r ∣ lambdaPartGp q → r ∈ Λ := by
    intro q r hr_p hr_lam
    by_cases hq : q ∈ S_unram
    · exact hdvd_L_mem_Λ hr_p (hr_lam.trans (hlam_dvd_L q hq))
    · have : lambdaPartGp q = 1 := dite_eq_right hq
      rw [this] at hr_lam
      exact absurd hr_lam hr_p.not_dvd_one
  have hdvd_nl_props : ∀ {q r : ℕ}, q ∈ S_unram → r.Prime → r ∣ nonLambdaGp q →
      r ∉ Λ ∧ r ∣ piPrimeProd E q := by
    intro q r hq hr_p hr_nl
    dsimp only [nonLambdaGp, nonLambdaPartNat] at hr_nl
    rw [dite_eq_left hq] at hr_nl
    obtain ⟨ℓ, hℓ, hr_pow⟩ := exists_nat_mem_of_prime_dvd_finset_prod hr_p hr_nl
    have hℓ_sdiff := Finset.mem_sdiff.mp hℓ
    have hr_ℓ : r = ℓ :=
      (Nat.prime_dvd_prime_iff_eq hr_p (Nat.prime_of_mem_primeFactors hℓ_sdiff.1)).mp
        (hr_p.dvd_of_dvd_pow hr_pow)
    have hqf : q ∈ S_fin := (Finset.mem_filter.mp hq).1
    have hv0 : (d ⟨q, hqf⟩).valuation = 0 := (Finset.mem_filter.mp hq).2.choose_spec
    have hp_props := hS_prop q (hS_sub hqf)
    have : Fact q.Prime := hS_inst q hqf
    have hcard_dvd : Nat.card (G_of q hq) ∣ piPrimeProd E q :=
      twistCurve_card_dvd_piPrimeProd E hp_props.2.2.2.1 hp_props.2.2.2.2.2.1
        (padicUnitMod_ne_zero (d ⟨q, hqf⟩) (hd ⟨q, hqf⟩) hv0)
    exact ⟨hr_ℓ ▸ hℓ_sdiff.2,
      (hr_ℓ ▸ Nat.dvd_of_mem_primeFactors hℓ_sdiff.1).trans hcard_dvd⟩
  have hcop_lam_nl : ∀ q : ℕ, Nat.Coprime (lambdaPartGp q) (nonLambdaGp q) := by
    intro q
    by_cases hq : q ∈ S_unram
    · simpa [lambdaPartGp, nonLambdaGp, hq] using
        coprime_lambdaPartNat_nonLambdaPartNat (G_of q hq) Λ
    · simp [lambdaPartGp, nonLambdaGp, hq]
  have hcop_lam_pow : ∀ p ∈ S_unram, ∀ M : ℕ, Nat.Coprime (lambdaPartGp p) (p ^ M) := by
    intro p hp M
    apply coprime_of_no_common_prime
    intro r hr_p hr_lam hr_pow
    have hp_props := hS_prop p (hS_sub (Finset.mem_filter.mp hp).1)
    have hr_p_eq : r = p :=
      (Nat.prime_dvd_prime_iff_eq hr_p hp_props.1).mp (hr_p.dvd_of_dvd_pow hr_pow)
    exact hp_props.2.2.2.2.1 (hr_p_eq ▸ hdvd_lam_mem_Λ hr_p hr_lam)
  let modD : ℕ → ℕ := fun q ↦
    if q = 1 then L_Λ else if _ : q ∈ S_unram then nonLambdaGp q else 1
  obtain ⟨hmodD_pos, hmodD_cop⟩ := cor_7_11_modC_props E hS_sub h1_not_S hL_pos
    hdvd_L_mem_Λ hS_disj S_unram (Finset.filter_subset _ _)
    (fun q ↦ nonLambdaGp q.1) (fun q ↦ hnl_pos q.1) (fun q r ↦ hdvd_nl_props q.2)
  let d₁₀_fn : ℕ → ℤ := fun q ↦
    if hq : q ∈ S_fin then
      if hv0 : (d ⟨q, hq⟩).valuation = 0 then
        ((hu_unram_ex ⟨q, hq⟩ hv0).choose_spec.2.2 (hu_unram_ex ⟨q, hq⟩ hv0).choose_spec.1
          (hu_unram_ex ⟨q, hq⟩ hv0).choose_spec.2.1).choose.2.1
      else 0
    else 0
  let d₂₀_fn : ℕ → ℤ := fun q ↦
    if hq : q ∈ S_fin then
      if hv0 : (d ⟨q, hq⟩).valuation = 0 then
        ((hu_unram_ex ⟨q, hq⟩ hv0).choose_spec.2.2 (hu_unram_ex ⟨q, hq⟩ hv0).choose_spec.1
          (hu_unram_ex ⟨q, hq⟩ hv0).choose_spec.2.1).choose.2.2.2
      else 0
    else 0
  let a_d1 : ℕ → ℤ := fun q ↦ if q = 1 then 0 else d₁₀_fn q
  let a_d2 : ℕ → ℤ := fun q ↦ if q = 1 then 1 else d₂₀_fn q
  obtain ⟨d₁, hd₁_mod, _⟩ :=
    exists_int_modEq_finset (insert 1 S_unram) modD hmodD_pos hmodD_cop a_d1
  obtain ⟨d₂, hd₂_mod, _⟩ :=
    exists_int_modEq_finset (insert 1 S_unram) modD hmodD_pos hmodD_cop a_d2
  have hd₁_L : (L_Λ : ℤ) ∣ d₁ := by
    have hm := hd₁_mod 1 (Finset.mem_insert_self 1 S_unram)
    dsimp only [modD, a_d1] at hm
    rwa [ite_eq_left rfl, ite_eq_left rfl, sub_zero] at hm
  have hd₂_L : (L_Λ : ℤ) ∣ d₂ - 1 := by
    have hm := hd₂_mod 1 (Finset.mem_insert_self 1 S_unram)
    dsimp only [modD, a_d2] at hm
    rwa [ite_eq_left rfl, ite_eq_left rfl] at hm
  rw [mem_closure_iff_nhds]
  intro O hO
  rw [mem_nhds_prod_iff] at hO
  obtain ⟨O_T, hOT, O_U, hOU, hOTU_sub⟩ := hO
  rw [nhds_pi, Filter.mem_pi] at hOT hOU
  obtain ⟨I_T, _, V_raw, hVT_nhd, hVT_sub⟩ := hOT
  obtain ⟨I_U, _, W_raw, hWU_nhd, hWU_sub⟩ := hOU
  let V : ∀ p : S_fin, Set (E.twistCurve (d p)).toAffine.Point :=
    fun p ↦ if p ∈ I_T then V_raw p else Set.univ
  let W : ∀ p : S_fin, Set (E.twistCurve (d p)).toAffine.Point :=
    fun p ↦ if p ∈ I_U then W_raw p else Set.univ
  have hV_nhd : ∀ p : S_fin, V p ∈ 𝓝 (T p) := by
    intro p
    by_cases hpI : p ∈ I_T
    · simpa [V, hpI] using hVT_nhd p
    · simp [V, hpI]
  have hW_nhd : ∀ p : S_fin, W p ∈ 𝓝 (U p) := by
    intro p
    by_cases hpI : p ∈ I_U
    · simpa [W, hpI] using hWU_nhd p
    · simp [W, hpI]
  have hV_sub : Set.pi Set.univ V ⊆ O_T := fun x hx ↦
    hVT_sub fun p hpI ↦ by simpa [V, hpI] using hx p (Set.mem_univ p)
  have hW_sub : Set.pi Set.univ W ⊆ O_U := fun x hx ↦
    hWU_sub fun p hpI ↦ by simpa [W, hpI] using hx p (Set.mem_univ p)
  have hlocal_c : ∀ p : S_fin,
      ∃ d_c : ℕ × ℕ × ℤ × ℤ,
        0 < d_c.1 ∧ 0 < d_c.2.1 ∧
        (∀ r : ℕ, r.Prime → r ∣ d_c.1 → r ∉ Λ ∧ r ∣ piPrimeProd E p.1) ∧
        (∀ r : ℕ, r.Prime → r ∣ d_c.2.1 → r ∉ Λ ∧ r ∣ piPrimeProd E p.1) ∧
        (∀ c₁ c₂ : ℤ,
          ((d_c.1 : ℤ) ∣ c₁ - d_c.2.2.1) → ((d_c.2.1 : ℤ) ∣ c₂ - d_c.2.2.2) →
          ((L_Λ : ℤ) ∣ c₁ - 1) → ((L_Λ : ℤ) ∣ c₂) →
          mapP p (c₁ • R₁ + d₁ • R₂) ∈ V p ∧
            mapP p (c₂ • R₁ + d₂ • R₂) ∈ W p) := by
    intro p
    obtain ⟨hp_prime, _, hp5, hp2, hp_Λ, hp_good, hnd, _, _, _, hram_top_all⟩ :=
      hS_prop p.1 (hS_sub p.2)
    by_cases hv0 : (d p).valuation = 0
    · have hpU : p.1 ∈ S_unram := Finset.mem_filter.mpr ⟨p.2, p.2, hv0⟩
      have hp_ne1 : p.1 ≠ 1 := fun h ↦ h1_not_S (h ▸ p.2)
      have hu_def : (hu_unram_ex p hv0).choose = u p := by
        dsimp only [u]
        rw [dite_eq_left hv0]
      obtain ⟨hu', hdu', htail_all⟩ := (hu_unram_ex p hv0).choose_spec
      have hlam_dvd_L' :
          lambdaPartNat
            (E.twistCurve (padicUnitMod (d p) (hd p) hv0)).toAffine.Point Λ ∣ L_Λ := by
        rw [← hlamGp_eq p hv0]
        exact hlam_dvd_L p.1 hpU
      have hcop_lam_nl' :
          Nat.Coprime
            (lambdaPartNat (E.twistCurve (padicUnitMod (d p) (hd p) hv0)).toAffine.Point Λ)
            (nonLambdaGp p.1) := by
        rw [← hlamGp_eq p hv0]
        exact hcop_lam_nl p.1
      have hcop_lam_pow' : ∀ M : ℕ,
          Nat.Coprime
            (lambdaPartNat (E.twistCurve (padicUnitMod (d p) (hd p) hv0)).toAffine.Point Λ)
            (p.1 ^ M) := by
        intro M
        rw [← hlamGp_eq p hv0]
        exact hcop_lam_pow p.1 hpU M
      have hnl_mul_lam' :
          lambdaPartNat (E.twistCurve (padicUnitMod (d p) (hd p) hv0)).toAffine.Point Λ *
              nonLambdaGp p.1 =
            Nat.card (E.twistCurve (padicUnitMod (d p) (hd p) hv0)).toAffine.Point := by
        rw [← hlamGp_eq p hv0, ← hcardGp_eq p hv0]
        exact hcardGp_split p hv0
      have hd₁_nl : (nonLambdaGp p.1 : ℤ) ∣ d₁ - (htail_all hu' hdu').choose.2.1 := by
        have hm := hd₁_mod p.1 (Finset.mem_insert_of_mem hpU)
        dsimp only [modD, a_d1, d₁₀_fn] at hm
        rwa [ite_eq_right hp_ne1, ite_eq_right hp_ne1,
          dite_eq_left hpU, dite_eq_left p.2, dite_eq_left hv0] at hm
      have hd₂_nl : (nonLambdaGp p.1 : ℤ) ∣ d₂ - (htail_all hu' hdu').choose.2.2.2 := by
        have hm := hd₂_mod p.1 (Finset.mem_insert_of_mem hpU)
        dsimp only [modD, a_d2, d₂₀_fn] at hm
        rwa [ite_eq_right hp_ne1, ite_eq_right hp_ne1,
          dite_eq_left hpU, dite_eq_left p.2, dite_eq_left hv0] at hm
      exact cor_7_11_unram_local E hncm Λ hp_Λ hnd
        (hd p) hv0 (hV_nhd p) (hW_nhd p) hD
        (hu_ne p) hu' (hu_eq p) hdu' hu_def
        (htail_all hu' hdu') (hnl_pos p.1)
        hlam_dvd_L' hcop_lam_nl' hcop_lam_pow' hnl_mul_lam'
        (fun r hr_p hr_nl ↦ hdvd_nl_props hpU hr_p hr_nl)
        hd₁_nl hd₂_nl hd₁_L hd₂_L
    · have hv1 : (d p).valuation = 1 := (hval p).resolve_left hv0
      have hram_top : ramifiedGoodSubgroup E hp2 (d p) = ⊤ :=
        hram_top_all (hS_inst p.1 p.2) hp2 (d p) (hd p) hv1
      obtain ⟨_, _, _, _, hram_sub⟩ := hs_ram_spec p hv1
      obtain ⟨hQ₁_mem, hQ₁_not⟩ := hram_sub (u p) (hu_ne p) (hu_eq p) hp2 hp_good
      exact cor_7_11_ram_local E Λ hp5 hp2 hp_Λ
        hp_good (hd p) hv1 hram_top (hV_nhd p) (hW_nhd p)
        hD (hu_ne p) (hu_eq p) hQ₁_mem hQ₁_not d₁ d₂
  obtain ⟨PQ, hPQ₁, hPQ₂⟩ := cor_7_11_crt_combine E hS_sub h1_not_S hL_pos
    hdvd_L_mem_Λ hS_disj d hu_ne hu_eq hlocal_c
  exact ⟨_, hOTU_sub ⟨hV_sub hPQ₁, hW_sub hPQ₂⟩, PQ, rfl⟩

theorem theorem_1_3 (E : EllipticModelℤ)
    (hncm : E.IsNonCM)
    (h2tor : ∀ T : (E.toWeierstrassCurve ℚ).toAffine.Point, (2 : ℕ) • T = 0 → T = 0) :
    ∃ S : Set ℕ, S.Infinite ∧ (∀ p ∈ S, Nat.Prime p ∧ E.HasGoodReductionAt p) ∧
      ∀ (S_fin : Finset ℕ), (S_fin : Set ℕ) ⊆ S →
        ∀ (hS : ∀ p ∈ S_fin, Fact p.Prime), DenseInKummerProd E S_fin hS := by
  obtain ⟨S, hS_inf, hS_good, h711⟩ := cor_7_11 E hncm h2tor
  exact ⟨S, hS_inf, hS_good, fun S_fin hsub hS ↦ prop_2_1 E S_fin hS (h711 S_fin hsub hS)⟩

end Cor711AndTheorem13

end Kummer
