/-
Copyright (c) 2026 Kummer Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Kummer.Section8.RubinSilverberg
public import Kummer.Section4
public import Kummer.Section3.Part3
public import Kummer.Preliminaries.AnalyticEstimates
public import Kummer.Preliminaries.TwoDescentAndCM
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Divisor.Class
import TauCeti.FieldTheory.FunctionField.ConstantField
import TauCeti.FieldTheory.FunctionField.Place.ConstantField
import TauCeti.FieldTheory.FunctionField.Place.Extension.Fibre
import TauCeti.FieldTheory.FunctionField.Place.Map
import TauCeti.FieldTheory.IntermediateField.LinearDisjoint

/-!
# Section 8.2 (Part 1): Place reduction, 3-fold unramified covers, and Lemma 8.9

Formalizes:
1. Degree-1 place reduction `placeReductionHom : (W.baseChange F).Point →+ W.Point` on
   `W = (cmCurve.twistCurve d).toAffine` and compatibility with `evalPlace` and
   `rsMorphism_degree_linearComb`.
2. Three-fold unramified abelian cover bound `rs_threefold_cover_bound` for odd prime quotients
   `G ⧸ U ≃+ ZMod ℓ` using `lemma_4_2`, `lemma_A_7_sharp`, and the involution `rsTau`.
3. **Lemma 8.9** (`lemma_8_9` and `lemma_8_9_eval`) with **zero external typeclasses**.
-/

@[expose] public section

open Polynomial WeierstrassCurve WeierstrassCurve.Affine TauCeti
open scoped Classical IntermediateField RatFunc WithZero

namespace Kummer

/-! ## Section 1: Degree-1 place reduction on `cmCurve.twistCurve d` -/

section PlaceReduction

private lemma zm0_pow_lt_pow_of_one_lt {a : ℤᵐ⁰} (ha : 1 < a) {m n : ℕ} (hmn : m < n) :
    a ^ m < a ^ n :=
  pow_lt_pow_right₀ ha hmn

private lemma zm0_one_lt_sq {a : ℤᵐ⁰} (h : 1 < a) : (1 : ℤᵐ⁰) < a ^ 2 := by
  simpa using zm0_pow_lt_pow_of_one_lt h (by decide : 0 < 2)

section TwistCurveAlgebra

variable {F : Type*} [Field F] (d : F)

private lemma cmCurve_twist_addX_eq (x₁ x₂ lam : F) :
    ((cmCurve.twistCurve d).toAffine).addX x₁ x₂ lam = lam ^ 2 - x₁ - x₂ := by
  simp [WeierstrassCurve.Affine.addX, cmCurve, EllipticModelℤ.twistCurve]

private lemma cmCurve_twist_addY_eq (x₁ x₂ y₁ lam : F) :
    ((cmCurve.twistCurve d).toAffine).addY x₁ x₂ y₁ lam =
      -y₁ - lam * (((cmCurve.twistCurve d).toAffine).addX x₁ x₂ lam - x₁) := by
  simp [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
    WeierstrassCurve.Affine.negY, WeierstrassCurve.Affine.addX,
    cmCurve, EllipticModelℤ.twistCurve]
  ring

private lemma cmCurve_twist_slope_self_eq {x₁ x₂ y₁ y₂ : F}
    (hx : x₁ = x₂) (hy : y₁ ≠ ((cmCurve.twistCurve d).toAffine).negY x₂ y₂) :
    ((cmCurve.twistCurve d).toAffine).slope x₁ x₂ y₁ y₂ =
      (3 * x₁ ^ 2 - d ^ 2) / (2 * y₁) := by
  rw [WeierstrassCurve.Affine.slope_of_Y_ne hx hy]
  simp [cmCurve, EllipticModelℤ.twistCurve]
  ring

end TwistCurveAlgebra

section DegOneRes

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
  (P : TauCeti.Place K F) (hdeg : P.degree = 1)

private noncomputable def degOneResHom : P.integers →+* K :=
  (P.residueFieldEquivOfDegreeEqOne hdeg).symm.toRingHom.comp (IsLocalRing.residue P.integers)

private lemma degOneResHom_algebraMap (c : K) :
    degOneResHom P hdeg ⟨algebraMap K F c, P.algebraMap_mem_integers c⟩ = c := by
  change (P.residueFieldEquivOfDegreeEqOne hdeg).symm
    (IsLocalRing.residue P.integers (algebraMap K P.integers c)) = c
  rw [← P.algebraMap_residueField c, ← P.residueFieldEquivOfDegreeEqOne_apply hdeg c,
    (P.residueFieldEquivOfDegreeEqOne hdeg).symm_apply_apply]

private lemma degOneResHom_eq_zero_iff (x : P.integers) :
    degOneResHom P hdeg x = 0 ↔ P.valuation (x : F) < 1 := by
  change (P.residueFieldEquivOfDegreeEqOne hdeg).symm (IsLocalRing.residue P.integers x) = 0 ↔ _
  rw [map_eq_zero_iff _ (P.residueFieldEquivOfDegreeEqOne hdeg).symm.injective,
    P.residue_eq_zero_iff_valuation_lt_one]

private lemma degOneResHom_exists_inv_of_ne_zero {a : P.integers}
    (ha : degOneResHom P hdeg a ≠ 0) :
    ∃ b : P.integers, (b : F) = (a : F)⁻¹ ∧
      degOneResHom P hdeg b = (degOneResHom P hdeg a)⁻¹ := by
  have hv1 : P.valuation (a : F) = 1 :=
    (P.mem_integers_iff.mp a.2).eq_or_lt.resolve_right fun hlt ↦
      ha ((degOneResHom_eq_zero_iff P hdeg a).mpr hlt)
  have ha0 : (a : F) ≠ 0 := by intro h0; simp [h0] at hv1
  let b : P.integers := ⟨(a : F)⁻¹, by rw [P.mem_integers_iff, map_inv₀, hv1, inv_one]⟩
  have hab : a * b = 1 := Subtype.ext (mul_inv_cancel₀ ha0)
  refine ⟨b, rfl, mul_left_cancel₀ ha ?_⟩
  rw [← map_mul, hab, map_one, mul_inv_cancel₀ ha]

end DegOneRes

section PlaceReductionPlace

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
  (P : TauCeti.Place K F) {d : K} (hd : d ≠ 0)
include hd

private lemma cmCurve_twist_valuation_y_of_gt_one {x y : F}
    (heq : ((cmCurve.twistCurve d).toAffine.baseChange F).Equation x y)
    (hx : 1 < P.valuation x) :
    P.valuation y ^ 2 = P.valuation x ^ 3 ∧ P.valuation x < P.valuation y ∧
      P.valuation y < P.valuation x ^ 2 := by
  rw [cmCurve_twist_baseChange, cmCurve_twist_equation_iff] at heq
  have hvd : P.valuation (algebraMap K F d) = 1 := P.isTrivialOn.eq_one d hd
  have hlt : P.valuation (-(algebraMap K F d ^ 2 * x)) < P.valuation (x ^ 3) := by
    rw [P.valuation.map_neg, P.valuation.map_mul, P.valuation.map_pow, hvd, one_pow, one_mul,
      P.valuation.map_pow]
    simpa using zm0_pow_lt_pow_of_one_lt hx (by decide : 1 < 3)
  have hv_sq : P.valuation y ^ 2 = P.valuation x ^ 3 := by
    rw [← P.valuation.map_pow, heq, sub_eq_add_neg, add_comm,
      valuation_add_eq_of_lt P.valuation hlt, P.valuation.map_pow]
  refine ⟨hv_sq, ?_, ?_⟩ <;> by_contra hle <;> push Not at hle
  · have hsq : P.valuation y ^ 2 ≤ P.valuation x ^ 2 := by simpa only [sq] using mul_le_mul' hle hle
    exact (hv_sq ▸ hsq).not_gt (zm0_pow_lt_pow_of_one_lt hx (by decide : 2 < 3))
  · have hsq : P.valuation x ^ 4 ≤ P.valuation y ^ 2 := by
      rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add, sq (P.valuation y)]
      exact mul_le_mul' hle hle
    exact (hv_sq ▸ hsq).not_gt (zm0_pow_lt_pow_of_one_lt hx (by decide : 3 < 4))

private lemma cmCurve_twist_valuation_y_le_one {x y : F}
    (heq : ((cmCurve.twistCurve d).toAffine.baseChange F).Equation x y)
    (hx : P.valuation x ≤ 1) :
    P.valuation y ≤ 1 := by
  rw [cmCurve_twist_baseChange, cmCurve_twist_equation_iff] at heq
  have hvd : P.valuation (algebraMap K F d) = 1 := P.isTrivialOn.eq_one d hd
  have hysq : P.valuation y ^ 2 ≤ 1 := by
    rw [← P.valuation.map_pow, heq]
    refine (P.valuation.map_sub _ _).trans (max_le (by rw [P.valuation.map_pow]; exact pow_le_one' hx 3)
      (by rw [P.valuation.map_mul, P.valuation.map_pow, hvd, one_pow, one_mul]; exact hx))
  by_contra hgt
  push Not at hgt
  exact hysq.not_gt (zm0_one_lt_sq hgt)

end PlaceReductionPlace

private def placeInfSet {K F : Type*} [Field K] [Field F] [Algebra K F]
    (P : TauCeti.Place K F) (d : K) :
    Set ((cmCurve.twistCurve d).toAffine.baseChange F).Point :=
  { Q | Q = 0 ∨ ∃ x y h, Q = .some x y h ∧ 1 < P.valuation x }

section PlaceReductionInf

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
  (h2 : (2 : K) ≠ 0) (P : TauCeti.Place K F) {d : K} (hd : d ≠ 0)
include h2 hd

private lemma cmCurve_twist_add_inf_mem
    {A B : ((cmCurve.twistCurve d).toAffine.baseChange F).Point}
    (hA : A ∈ placeInfSet P d) (hB : B ∈ placeInfSet P d) :
    A + B ∈ placeInfSet P d := by
  have h2F : (2 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap K F) 2]; exact (map_ne_zero (algebraMap K F)).mpr h2
  have hv2 : P.valuation (2 : F) = 1 := by
    rw [← map_ofNat (algebraMap K F) 2]; exact P.isTrivialOn.eq_one 2 h2
  have hvd : P.valuation (algebraMap K F d) = 1 := P.isTrivialOn.eq_one d hd
  rcases hA with rfl | ⟨x₁, y₁, h₁, rfl, hx₁⟩
  · simpa using hB
  rcases hB with rfl | ⟨x₂, y₂, h₂, rfl, hx₂⟩
  · exact Or.inr ⟨x₁, y₁, h₁, rfl, hx₁⟩
  let W := (cmCurve.twistCurve d).toAffine
  by_cases hxy : x₁ = x₂ ∧ y₁ = (W.baseChange F).negY x₂ y₂
  · rw [WeierstrassCurve.Affine.Point.add_of_Y_eq hxy.1 hxy.2]; exact Or.inl rfl
  rw [WeierstrassCurve.Affine.Point.add_some hxy]
  set x₃ := (W.baseChange F).addX x₁ x₂ ((W.baseChange F).slope x₁ x₂ y₁ y₂)
  set y₃ := (W.baseChange F).addY x₁ x₂ y₁ ((W.baseChange F).slope x₁ x₂ y₁ y₂)
  set h₃ := WeierstrassCurve.Affine.nonsingular_add h₁ h₂ hxy
  right
  refine ⟨x₃, y₃, h₃, rfl, ?_⟩
  by_contra hx₃_le
  push Not at hx₃_le
  have hy₁_eq : y₁ ^ 2 = x₁ ^ 3 - algebraMap K F d ^ 2 * x₁ :=
    (cmCurve_twist_equation_iff _ _ _).mp (by simpa [cmCurve_twist_baseChange] using h₁.left)
  have hy₂_eq : y₂ ^ 2 = x₂ ^ 3 - algebraMap K F d ^ 2 * x₂ :=
    (cmCurve_twist_equation_iff _ _ _).mp (by simpa [cmCurve_twist_baseChange] using h₂.left)
  have hy₃_le : P.valuation y₃ ≤ 1 := cmCurve_twist_valuation_y_le_one P hd h₃.left hx₃_le
  have hy₁_info := cmCurve_twist_valuation_y_of_gt_one P hd h₁.left hx₁
  have hy₂_info := cmCurve_twist_valuation_y_of_gt_one P hd h₂.left hx₂
  by_cases hxeq : x₁ = x₂
  · have hy_ne : y₁ ≠ (W.baseChange F).negY x₂ y₂ := fun hy ↦ hxy ⟨hxeq, hy⟩
    have hy_eq : y₁ = y₂ := WeierstrassCurve.Affine.Y_eq_of_Y_ne h₁.left h₂.left hxeq hy_ne
    have hy₁_ne : y₁ ≠ 0 := by
      intro h0; rw [h0, P.valuation.map_zero] at hy₁_info
      exact (zero_lt_one.trans hx₁ |>.trans hy₁_info.2.1).not_ge zero_le
    have h2y₁_ne : 2 * y₁ ≠ 0 := mul_ne_zero h2F hy₁_ne
    have h4y : 4 * y₁ ^ 2 ≠ 0 := by
      rw [show 4 * y₁ ^ 2 = (2 * y₁) ^ 2 by ring]; exact pow_ne_zero 2 h2y₁_ne
    have hslope_eq : (W.baseChange F).slope x₁ x₂ y₁ y₂ =
        (3 * x₁ ^ 2 - algebraMap K F d ^ 2) / (2 * y₁) := by
      dsimp only [W]; rw [cmCurve_twist_baseChange] at hy_ne ⊢
      exact cmCurve_twist_slope_self_eq _ hxeq hy_ne
    have h4x_eq : x₃ * (4 * y₁ ^ 2) =
        x₁ ^ 4 + 2 * algebraMap K F d ^ 2 * x₁ ^ 2 + algebraMap K F d ^ 4 := by
      have hx₃_eq : x₃ = (3 * x₁ ^ 2 - algebraMap K F d ^ 2) ^ 2 / (4 * y₁ ^ 2) - 2 * x₁ := by
        dsimp only [x₃, W]
        rw [cmCurve_twist_baseChange_addX, hslope_eq, ← hxeq, div_pow, show (2 * y₁) ^ 2 = 4 * y₁ ^ 2 by ring]
        ring
      rw [hx₃_eq, sub_mul, div_mul_cancel₀ _ h4y]
      linear_combination -8 * x₁ * hy₁_eq
    have hlt_num : P.valuation (2 * algebraMap K F d ^ 2 * x₁ ^ 2 + algebraMap K F d ^ 4) <
        P.valuation (x₁ ^ 4) := by
      refine (P.valuation.map_add _ _).trans_lt (max_lt ?_ ?_)
      · rw [P.valuation.map_mul, P.valuation.map_mul, hv2, one_mul, P.valuation.map_pow,
          hvd, one_pow, one_mul, P.valuation.map_pow, P.valuation.map_pow]
        exact zm0_pow_lt_pow_of_one_lt hx₁ (by decide : 2 < 4)
      · rw [P.valuation.map_pow, hvd, one_pow, P.valuation.map_pow]
        exact pow_lt_pow_left₀ hx₁ zero_le (by decide)
    have hnum_val : P.valuation (x₁ ^ 4 + 2 * algebraMap K F d ^ 2 * x₁ ^ 2 + algebraMap K F d ^ 4) =
        P.valuation x₁ ^ 4 := by
      rw [add_assoc, add_comm, valuation_add_eq_of_lt P.valuation hlt_num, P.valuation.map_pow]
    have hden_val : P.valuation (4 * y₁ ^ 2) = P.valuation x₁ ^ 3 := by
      rw [show (4 : F) = 2 * 2 by norm_num, P.valuation.map_mul, P.valuation.map_mul, hv2,
        one_mul, one_mul, P.valuation.map_pow, hy₁_info.1]
    have hprod_val : P.valuation (x₃ * (4 * y₁ ^ 2)) ≤ P.valuation x₁ ^ 3 := by
      rw [P.valuation.map_mul, hden_val]; exact mul_le_of_le_one_left' hx₃_le
    have h4val := congrArg P.valuation h4x_eq
    rw [hnum_val] at h4val
    exact (h4val ▸ hprod_val).not_gt (zm0_pow_lt_pow_of_one_lt hx₁ (by decide : 3 < 4))
  · set lam := (W.baseChange F).slope x₁ x₂ y₁ y₂
    have hlam_eq : lam = (y₁ - y₂) / (x₁ - x₂) := by
      dsimp only [lam]; rw [WeierstrassCurve.Affine.slope_of_X_ne hxeq]
    have hx₃_eq : x₃ = lam ^ 2 - x₁ - x₂ := by
      dsimp only [x₃, W, lam]; rw [cmCurve_twist_baseChange_addX]
    have hy₃_eq : y₃ = -y₁ - lam * (x₃ - x₁) := by
      dsimp only [y₃, x₃, W, lam]; rw [cmCurve_twist_baseChange, cmCurve_twist_addY_eq]
    have hx₃_ne : ∀ {x : F}, 1 < P.valuation x → x₃ - x ≠ 0 := fun hx h0 ↦
      ((sub_eq_zero.mp h0) ▸ hx₃_le).not_gt hx
    have h12 : y₁ - y₂ = lam * (x₁ - x₂) := by
      rw [hlam_eq, div_mul_cancel₀ _ (sub_ne_zero.mpr hxeq)]
    have hy₂_add : y₃ = -y₂ - lam * (x₃ - x₂) := by linear_combination hy₃_eq - h12
    have hv_lam : ∀ {x y : F}, 1 < P.valuation x → P.valuation y ^ 2 = P.valuation x ^ 3 →
        P.valuation x < P.valuation y → y₃ = -y - lam * (x₃ - x) →
        P.valuation lam ^ 2 = P.valuation x := fun {x y} hx hsq hxy_lt hy_rel ↦ by
      have hlam_rel : lam = (-y₃ - y) / (x₃ - x) := by
        rw [eq_div_iff (hx₃_ne hx)]; linear_combination hy_rel
      have hv_num : P.valuation (-y₃ - y) = P.valuation y := by
        have hlt : P.valuation (-y₃) < P.valuation (-y) := by
          rw [P.valuation.map_neg, P.valuation.map_neg]; exact hy₃_le.trans_lt (hx.trans hxy_lt)
        rw [sub_eq_add_neg, valuation_add_eq_of_lt P.valuation hlt, P.valuation.map_neg]
      have hv_den : P.valuation (x₃ - x) = P.valuation x := by
        have hlt : P.valuation x₃ < P.valuation (-x) := by
          rw [P.valuation.map_neg]; exact hx₃_le.trans_lt hx
        rw [sub_eq_add_neg, valuation_add_eq_of_lt P.valuation hlt, P.valuation.map_neg]
      rw [hlam_rel, map_div₀, hv_num, hv_den, div_pow, hsq, pow_succ,
        mul_div_cancel_left₀ _ (pow_ne_zero 2 (zero_lt_one.trans hx).ne')]
    have hv_lam1 : P.valuation lam ^ 2 = P.valuation x₁ :=
      hv_lam hx₁ hy₁_info.1 hy₁_info.2.1 hy₃_eq
    have hv_lam2 : P.valuation lam ^ 2 = P.valuation x₂ :=
      hv_lam hx₂ hy₂_info.1 hy₂_info.2.1 hy₂_add
    have hv_lam_gt1 : 1 < P.valuation lam := by
      by_contra hle; push Not at hle
      exact (pow_le_one' hle 2).not_gt (hv_lam1 ▸ hx₁)
    set nu := -y₃ - lam * x₃
    have hvieta : x₁ * x₂ = -x₃ * (x₁ + x₂) - algebraMap K F d ^ 2 - 2 * lam * nu := by
      have hdiff : (x₁ - x₂) * (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 - lam ^ 2 * (x₁ + x₂) -
          (algebraMap K F d ^ 2 + 2 * lam * nu)) = 0 := by
        have hnu1 : lam * x₁ + nu = y₁ := by dsimp only [nu]; linear_combination -hy₃_eq
        have hnu2 : lam * x₂ + nu = y₂ := by dsimp only [nu]; linear_combination -hy₂_add
        rw [← hnu1] at hy₁_eq; rw [← hnu2] at hy₂_eq
        linear_combination hy₂_eq - hy₁_eq
      have hfac := (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hxeq)
      rw [hx₃_eq]; linear_combination -hfac
    have hv_nu : P.valuation nu ≤ P.valuation lam := by
      refine (P.valuation.map_sub _ _).trans (max_le ?_ ?_)
      · rw [P.valuation.map_neg]; exact hy₃_le.trans hv_lam_gt1.le
      · rw [P.valuation.map_mul]; exact mul_le_of_le_one_right' hx₃_le
    have hv_lhs : P.valuation (x₁ * x₂) = P.valuation lam ^ 4 := by
      rw [P.valuation.map_mul, ← hv_lam1, ← hv_lam2, ← sq, ← pow_mul]
    have hv_rhs : P.valuation (-x₃ * (x₁ + x₂) - algebraMap K F d ^ 2 - 2 * lam * nu) ≤
        P.valuation lam ^ 2 := by
      refine (P.valuation.map_sub _ _).trans (max_le ((P.valuation.map_sub _ _).trans (max_le ?_ ?_)) ?_)
      · rw [P.valuation.map_mul, P.valuation.map_neg]
        simpa only [one_mul] using mul_le_mul' hx₃_le
          ((P.valuation.map_add _ _).trans (max_le hv_lam1.ge hv_lam2.ge))
      · rw [P.valuation.map_pow, hvd, one_pow]; exact (zm0_one_lt_sq hv_lam_gt1).le
      · rw [P.valuation.map_mul, P.valuation.map_mul, hv2, one_mul, sq]
        exact mul_le_mul' le_rfl hv_nu
    have hlt_24 : P.valuation lam ^ 2 < P.valuation lam ^ 4 :=
      zm0_pow_lt_pow_of_one_lt hv_lam_gt1 (by decide : 2 < 4)
    exact (calc P.valuation lam ^ 4 = P.valuation (x₁ * x₂) := hv_lhs.symm
      _ = P.valuation (-x₃ * (x₁ + x₂) - algebraMap K F d ^ 2 - 2 * lam * nu) := congrArg P.valuation hvieta
      _ ≤ P.valuation lam ^ 2 := hv_rhs).not_gt hlt_24

private def placeInfSubgroup :
    AddSubgroup ((cmCurve.twistCurve d).toAffine.baseChange F).Point where
  carrier := placeInfSet P d
  zero_mem' := Or.inl rfl
  add_mem' := cmCurve_twist_add_inf_mem h2 P hd
  neg_mem' := by
    rintro _ (rfl | ⟨x, y, h, rfl, hx⟩)
    · rw [neg_zero]; exact Or.inl rfl
    · rw [WeierstrassCurve.Affine.Point.neg_some]; exact Or.inr ⟨x, _, _, rfl, hx⟩

private lemma exists_integral_of_notMem_placeInf
    {Q : ((cmCurve.twistCurve d).toAffine.baseChange F).Point}
    (hQ : Q ∉ placeInfSubgroup h2 P hd) :
    ∃ (x y : P.integers)
      (h : ((cmCurve.twistCurve d).toAffine.baseChange F).Nonsingular (x : F) (y : F)),
      Q = .some (x : F) (y : F) h := by
  have hQ0 : Q ≠ 0 := fun h0 ↦ hQ (h0 ▸ zero_mem _)
  obtain ⟨x, y, h, rfl⟩ := WeierstrassCurve.Affine.Point.exists_eq_some_of_ne_zero hQ0
  have hx : P.valuation x ≤ 1 := by
    by_contra hgt; push Not at hgt; exact hQ (Or.inr ⟨x, y, h, rfl, hgt⟩)
  exact ⟨⟨x, P.mem_integers_iff.mpr hx⟩,
    ⟨y, P.mem_integers_iff.mpr (cmCurve_twist_valuation_y_le_one P hd h.left hx)⟩, h, rfl⟩

end PlaceReductionInf

section PlaceReductionFun

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
  (h2 : (2 : K) ≠ 0) (P : TauCeti.Place K F) (hdeg : P.degree = 1) {d : K} (hd : d ≠ 0)
include h2 hd

private lemma res_cmCurve_nonsingular {x y : P.integers}
    (heq : ((cmCurve.twistCurve d).toAffine.baseChange F).Equation (x : F) (y : F)) :
    (cmCurve.twistCurve d).toAffine.Nonsingular
      (degOneResHom P hdeg x) (degOneResHom P hdeg y) := by
  rw [cmCurve_twist_nonsingular_iff h2 hd]
  rw [cmCurve_twist_baseChange, cmCurve_twist_equation_iff] at heq
  have hm : degOneResHom P hdeg y ^ 2 =
      degOneResHom P hdeg x ^ 3 - d ^ 2 * degOneResHom P hdeg x := by
    have h := congrArg (degOneResHom P hdeg)
      (Subtype.ext (by simpa using heq) :
        y ^ 2 = x ^ 3 - ⟨algebraMap K F d, P.algebraMap_mem_integers d⟩ ^ 2 * x)
    simpa only [map_sub, map_pow, map_mul, degOneResHom_algebraMap] using h
  exact hm

private noncomputable def placeReductionFun :
    ((cmCurve.twistCurve d).toAffine.baseChange F).Point → (cmCurve.twistCurve d).toAffine.Point :=
  have _ : (cmCurve.twistCurve d).IsElliptic := cmCurve_twist_isElliptic h2 hd
  fun Q ↦
    if hQ : Q ∈ placeInfSubgroup h2 P hd then 0
    else
      .some (degOneResHom P hdeg (exists_integral_of_notMem_placeInf h2 P hd hQ).choose)
        (degOneResHom P hdeg (exists_integral_of_notMem_placeInf h2 P hd hQ).choose_spec.choose)
        (res_cmCurve_nonsingular h2 P hdeg hd
          (exists_integral_of_notMem_placeInf h2 P hd hQ).choose_spec.choose_spec.choose.left)

private lemma placeReductionFun_of_mem
    {Q : ((cmCurve.twistCurve d).toAffine.baseChange F).Point}
    (hQ : Q ∈ placeInfSubgroup h2 P hd) :
    placeReductionFun h2 P hdeg hd Q = 0 := by
  simp [placeReductionFun, hQ]

private lemma placeReductionFun_some_integral (x y : P.integers)
    (h : ((cmCurve.twistCurve d).toAffine.baseChange F).Nonsingular (x : F) (y : F)) :
    placeReductionFun h2 P hdeg hd (.some (x : F) (y : F) h) =
      .some (degOneResHom P hdeg x) (degOneResHom P hdeg y)
        (res_cmCurve_nonsingular h2 P hdeg hd h.left) := by
  have hnot : (.some (x : F) (y : F) h :
      ((cmCurve.twistCurve d).toAffine.baseChange F).Point) ∉ placeInfSubgroup h2 P hd := by
    rintro (h0 | ⟨x', y', h', heq, hx'⟩)
    · cases h0
    · obtain ⟨rfl, _⟩ := WeierstrassCurve.Affine.Point.some.inj heq
      exact (P.mem_integers_iff.mp x.2).not_gt hx'
  dsimp only [placeReductionFun]
  rw [dite_eq_right_of_eq_false (eq_false hnot)]
  obtain ⟨hx_coe, hy_coe⟩ := WeierstrassCurve.Affine.Point.some.inj
    (exists_integral_of_notMem_placeInf h2 P hd hnot).choose_spec.choose_spec.choose_spec
  congr 1
  · exact congrArg (degOneResHom P hdeg) (Subtype.ext hx_coe.symm)
  · exact congrArg (degOneResHom P hdeg) (Subtype.ext hy_coe.symm)

end PlaceReductionFun

section PlaceReductionHom

variable {K F : Type*} [Field K] [DecidableEq K] [Field F] [Algebra K F]
  (h2 : (2 : K) ≠ 0) (P : TauCeti.Place K F) (hdeg : P.degree = 1) {d : K} (hd : d ≠ 0)

omit [DecidableEq K] in
private lemma placeReductionFun_add_inf_left
    {A B : ((cmCurve.twistCurve d).toAffine.baseChange F).Point}
    (hA : A ∈ placeInfSubgroup h2 P hd) (hB : B ∉ placeInfSubgroup h2 P hd) :
    placeReductionFun h2 P hdeg hd (A + B) = placeReductionFun h2 P hdeg hd B := by
  have _ : (cmCurve.twistCurve d).IsElliptic := cmCurve_twist_isElliptic h2 hd
  have hv2 : P.valuation (2 : F) = 1 := by
    rw [← map_ofNat (algebraMap K F) 2]; exact P.isTrivialOn.eq_one 2 h2
  have hvd : P.valuation (algebraMap K F d) = 1 := P.isTrivialOn.eq_one d hd
  let Einf := placeInfSubgroup h2 P hd
  rcases hA with rfl | ⟨x₁, y₁, h₁, rfl, hx₁⟩
  · simp
  obtain ⟨x₂, y₂, h₂, rfl⟩ := exists_integral_of_notMem_placeInf h2 P hd hB
  have hAB_not : (.some x₁ y₁ h₁ + .some (x₂ : F) (y₂ : F) h₂ :
      ((cmCurve.twistCurve d).toAffine.baseChange F).Point) ∉ Einf := fun hmem ↦ by
    have hsub := Einf.add_mem (Einf.neg_mem (Or.inr ⟨x₁, y₁, h₁, rfl, hx₁⟩)) hmem
    rw [neg_add_cancel_left] at hsub; exact hB hsub
  have hx₂_le : P.valuation (x₂ : F) ≤ 1 := P.mem_integers_iff.mp x₂.2
  have hy₂_le : P.valuation (y₂ : F) ≤ 1 := P.mem_integers_iff.mp y₂.2
  have hne : x₁ ≠ (x₂ : F) := fun h0 ↦ (h0 ▸ hx₂_le).not_gt hx₁
  have hxy : ¬ (x₁ = (x₂ : F) ∧
      y₁ = ((cmCurve.twistCurve d).toAffine.baseChange F).negY (x₂ : F) (y₂ : F)) :=
    fun h ↦ hne h.1
  rw [WeierstrassCurve.Affine.Point.add_some hxy] at hAB_not ⊢
  set W := (cmCurve.twistCurve d).toAffine
  set lam := (W.baseChange F).slope x₁ (x₂ : F) y₁ (y₂ : F)
  set x₃ := (W.baseChange F).addX x₁ (x₂ : F) lam
  set y₃ := (W.baseChange F).addY x₁ (x₂ : F) y₁ lam
  set h₃ := WeierstrassCurve.Affine.nonsingular_add h₁ h₂ hxy
  have hx₃_le : P.valuation x₃ ≤ 1 := by
    by_contra hgt; push Not at hgt; exact hAB_not (Or.inr ⟨x₃, y₃, h₃, rfl, hgt⟩)
  have hy₃_le : P.valuation y₃ ≤ 1 := cmCurve_twist_valuation_y_le_one P hd h₃.left hx₃_le
  let x₃O : P.integers := ⟨x₃, P.mem_integers_iff.mpr hx₃_le⟩
  let y₃O : P.integers := ⟨y₃, P.mem_integers_iff.mpr hy₃_le⟩
  rw [placeReductionFun_some_integral h2 P hdeg hd x₃O y₃O h₃,
    placeReductionFun_some_integral h2 P hdeg hd x₂ y₂ h₂]
  have hy₁_info := cmCurve_twist_valuation_y_of_gt_one P hd h₁.left hx₁
  have hx₁_pos : 0 < P.valuation x₁ := zero_lt_one.trans hx₁
  have hD_val : P.valuation (x₁ - (x₂ : F)) = P.valuation x₁ := by
    rw [sub_eq_add_neg, add_comm, valuation_add_eq_of_lt P.valuation
      (by rw [P.valuation.map_neg]; exact hx₂_le.trans_lt hx₁)]
  have hlam_eq : lam = (y₁ - (y₂ : F)) / (x₁ - (x₂ : F)) := by
    dsimp only [lam]; rw [WeierstrassCurve.Affine.slope_of_X_ne hne]
  set D := x₁ - (x₂ : F)
  set S := (y₂ : F) ^ 2 + 3 * x₁ * (x₂ : F) ^ 2 - 2 * (x₂ : F) ^ 3 - algebraMap K F d ^ 2 * x₁
  set N₂ := -2 * (y₂ : F) * y₁ + S
  have hy₁_eq : y₁ ^ 2 = x₁ ^ 3 - algebraMap K F d ^ 2 * x₁ :=
    (cmCurve_twist_equation_iff _ _ _).mp (by simpa [W, cmCurve_twist_baseChange] using h₁.left)
  have hN₂_eq : D ^ 2 * (x₃ - (x₂ : F)) = N₂ := by
    have hD2 : D ^ 2 * lam ^ 2 = (y₁ - (y₂ : F)) ^ 2 := by
      dsimp only [D]; rw [hlam_eq, div_pow, mul_div_cancel₀ _ (pow_ne_zero 2 (sub_ne_zero.mpr hne))]
    have hx₃_d : x₃ = lam ^ 2 - x₁ - (x₂ : F) := by
      dsimp only [x₃, W, lam]; rw [cmCurve_twist_baseChange_addX]
    calc D ^ 2 * (x₃ - (x₂ : F)) = D ^ 2 * lam ^ 2 - D ^ 2 * (x₁ + 2 * (x₂ : F)) := by rw [hx₃_d]; ring
      _ = (y₁ - (y₂ : F)) ^ 2 - D ^ 2 * (x₁ + 2 * (x₂ : F)) := by rw [hD2]
      _ = N₂ + (y₁ ^ 2 - (x₁ ^ 3 - algebraMap K F d ^ 2 * x₁)) := by dsimp only [N₂, S, D]; ring
      _ = N₂ := by rw [hy₁_eq, sub_self, add_zero]
  have h3_le : P.valuation (3 : F) ≤ 1 := by
    rw [← map_ofNat (algebraMap K F) 3, ← P.mem_integers_iff]; exact P.algebraMap_mem_integers _
  have hS_le : P.valuation S ≤ P.valuation x₁ := by
    refine (P.valuation.map_sub _ _).trans (max_le ((P.valuation.map_sub _ _).trans (max_le
      ((P.valuation.map_add _ _).trans (max_le ?_ ?_)) ?_)) ?_)
    · rw [P.valuation.map_pow]; exact (pow_le_one' hy₂_le 2).trans hx₁.le
    · rw [P.valuation.map_mul, P.valuation.map_mul, P.valuation.map_pow]
      exact (mul_le_mul' (mul_le_mul' h3_le le_rfl) (pow_le_one' hx₂_le 2)).trans_eq (by rw [one_mul, mul_one])
    · rw [P.valuation.map_mul, hv2, one_mul, P.valuation.map_pow]; exact (pow_le_one' hx₂_le 3).trans hx₁.le
    · rw [P.valuation.map_mul, P.valuation.map_pow, hvd, one_pow, one_mul]
  have hN₂_lt : P.valuation N₂ < P.valuation x₁ ^ 2 := by
    refine (P.valuation.map_add _ _).trans_lt (max_lt ?_
      (hS_le.trans_lt (by simpa using zm0_pow_lt_pow_of_one_lt hx₁ (by decide : 1 < 2))))
    rw [P.valuation.map_mul, P.valuation.map_mul, P.valuation.map_neg, hv2, one_mul]
    exact (mul_le_of_le_one_left' hy₂_le).trans_lt hy₁_info.2.2
  have hx₃_sub_lt : P.valuation (x₃ - (x₂ : F)) < 1 := by
    have hmul : P.valuation (D ^ 2 * (x₃ - (x₂ : F))) < P.valuation x₁ ^ 2 := hN₂_eq ▸ hN₂_lt
    rw [P.valuation.map_mul, P.valuation.map_pow, hD_val] at hmul
    by_contra hge; push Not at hge
    exact hmul.not_ge (le_mul_of_one_le_right' hge)
  have hD3_eq : D ^ 3 * (y₃ - (y₂ : F)) = -(y₁ - (y₂ : F)) * N₂ - 2 * (y₂ : F) * D ^ 3 := by
    have h12 : y₁ - (y₂ : F) = lam * D := by
      dsimp only [D]; rw [hlam_eq, div_mul_cancel₀ _ (sub_ne_zero.mpr hne)]
    have hy₃_d : y₃ = -(y₂ : F) - lam * (x₃ - (x₂ : F)) := by
      have hy₃' : y₃ = -y₁ - lam * (x₃ - x₁) := by
        dsimp only [y₃, x₃, W, lam]; rw [cmCurve_twist_baseChange, cmCurve_twist_addY_eq]
      linear_combination hy₃' - h12
    calc D ^ 3 * (y₃ - (y₂ : F)) = -(lam * D) * (D ^ 2 * (x₃ - (x₂ : F))) - 2 * (y₂ : F) * D ^ 3 := by
          rw [hy₃_d]; ring
      _ = -(y₁ - (y₂ : F)) * N₂ - 2 * (y₂ : F) * D ^ 3 := by rw [← h12, hN₂_eq]
  have hy₃_poly : -(y₁ - (y₂ : F)) * N₂ - 2 * (y₂ : F) * D ^ 3 =
      -2 * (y₂ : F) * algebraMap K F d ^ 2 * x₁ - y₁ * S - 2 * (y₂ : F) ^ 2 * y₁ +
      (y₂ : F) * S - 2 * (y₂ : F) * (-3 * x₁ ^ 2 * (x₂ : F) + 3 * x₁ * (x₂ : F) ^ 2 - (x₂ : F) ^ 3) := by
    have hid_3 : -(y₁ - (y₂ : F)) * N₂ - 2 * (y₂ : F) * D ^ 3 =
        2 * (y₂ : F) * (y₁ ^ 2 - x₁ ^ 3) - y₁ * S - 2 * (y₂ : F) ^ 2 * y₁ +
        (y₂ : F) * S - 2 * (y₂ : F) * (-3 * x₁ ^ 2 * (x₂ : F) + 3 * x₁ * (x₂ : F) ^ 2 - (x₂ : F) ^ 3) := by
      dsimp only [N₂, D]; ring
    rw [hid_3, hy₁_eq]; ring
  have hx₁2_lt : P.valuation x₁ ^ 2 < P.valuation x₁ ^ 3 := zm0_pow_lt_pow_of_one_lt hx₁ (by decide : 2 < 3)
  have hx₁_lt3 : P.valuation x₁ < P.valuation x₁ ^ 3 := by
    simpa using zm0_pow_lt_pow_of_one_lt hx₁ (by decide : 1 < 3)
  have hy₁_lt3 : P.valuation y₁ < P.valuation x₁ ^ 3 := hy₁_info.2.2.trans hx₁2_lt
  have hD3_lt : P.valuation (D ^ 3 * (y₃ - (y₂ : F))) < P.valuation x₁ ^ 3 := by
    rw [hD3_eq, hy₃_poly]
    refine (P.valuation.map_sub _ _).trans_lt (max_lt ((P.valuation.map_add _ _).trans_lt
      (max_lt ((P.valuation.map_sub _ _).trans_lt (max_lt ((P.valuation.map_sub _ _).trans_lt
        (max_lt ?_ ?_)) ?_)) ?_)) ?_)
    · rw [P.valuation.map_mul, P.valuation.map_mul, P.valuation.map_mul, P.valuation.map_neg,
        hv2, one_mul, P.valuation.map_pow, hvd, one_pow, mul_one]
      exact (mul_le_of_le_one_left' hy₂_le).trans_lt hx₁_lt3
    · rw [P.valuation.map_mul]
      calc P.valuation y₁ * P.valuation S ≤ P.valuation y₁ * P.valuation x₁ := mul_le_mul' le_rfl hS_le
        _ = P.valuation x₁ * P.valuation y₁ := mul_comm _ _
        _ < P.valuation x₁ * P.valuation x₁ ^ 2 := mul_lt_mul_of_pos_left hy₁_info.2.2 hx₁_pos
        _ = P.valuation x₁ ^ 3 := by rw [← pow_succ']
    · rw [P.valuation.map_mul, P.valuation.map_mul, hv2, one_mul, P.valuation.map_pow]
      exact (mul_le_of_le_one_left' (pow_le_one' hy₂_le 2)).trans_lt hy₁_lt3
    · rw [P.valuation.map_mul]; exact (mul_le_of_le_one_left' hy₂_le).trans_lt (hS_le.trans_lt hx₁_lt3)
    · rw [P.valuation.map_mul, P.valuation.map_mul, hv2, one_mul]
      refine (mul_le_of_le_one_left' hy₂_le).trans_lt
        ((P.valuation.map_sub _ _).trans_lt (max_lt ((P.valuation.map_add _ _).trans_lt (max_lt ?_ ?_)) ?_))
      · rw [P.valuation.map_mul, P.valuation.map_mul, P.valuation.map_neg, P.valuation.map_pow]
        exact (mul_le_mul' (mul_le_mul' h3_le le_rfl) hx₂_le).trans_lt (by simpa using hx₁2_lt)
      · rw [P.valuation.map_mul, P.valuation.map_mul, P.valuation.map_pow]
        exact (mul_le_mul' (mul_le_mul' h3_le le_rfl) (pow_le_one' hx₂_le 2)).trans_lt (by simpa using hx₁_lt3)
      · rw [P.valuation.map_pow]; exact (pow_le_one' hx₂_le 3).trans_lt (hx₁.trans hx₁_lt3)
  have hy₃_sub_lt : P.valuation (y₃ - (y₂ : F)) < 1 := by
    rw [P.valuation.map_mul, P.valuation.map_pow, hD_val] at hD3_lt
    by_contra hge; push Not at hge
    exact hD3_lt.not_ge (le_mul_of_one_le_right' hge)
  congr 1
  · rw [← sub_eq_zero, ← map_sub, degOneResHom_eq_zero_iff]; exact hx₃_sub_lt
  · rw [← sub_eq_zero, ← map_sub, degOneResHom_eq_zero_iff]; exact hy₃_sub_lt

private lemma placeReductionFun_add
    (A B : ((cmCurve.twistCurve d).toAffine.baseChange F).Point) :
    placeReductionFun h2 P hdeg hd (A + B) =
      placeReductionFun h2 P hdeg hd A + placeReductionFun h2 P hdeg hd B := by
  have _ : (cmCurve.twistCurve d).IsElliptic := cmCurve_twist_isElliptic h2 hd
  let Einf := placeInfSubgroup h2 P hd
  by_cases hA : A ∈ Einf <;> by_cases hB : B ∈ Einf
  · rw [placeReductionFun_of_mem h2 P hdeg hd (Einf.add_mem hA hB),
      placeReductionFun_of_mem h2 P hdeg hd hA, placeReductionFun_of_mem h2 P hdeg hd hB, add_zero]
  · rw [placeReductionFun_of_mem h2 P hdeg hd hA, zero_add]
    exact placeReductionFun_add_inf_left h2 P hdeg hd hA hB
  · rw [add_comm A B, placeReductionFun_of_mem h2 P hdeg hd hB, add_zero]
    exact placeReductionFun_add_inf_left h2 P hdeg hd hB hA
  · obtain ⟨x₁, y₁, h₁, rfl⟩ := exists_integral_of_notMem_placeInf h2 P hd hA
    obtain ⟨x₂, y₂, h₂, rfl⟩ := exists_integral_of_notMem_placeInf h2 P hd hB
    rw [placeReductionFun_some_integral h2 P hdeg hd x₁ y₁ h₁,
      placeReductionFun_some_integral h2 P hdeg hd x₂ y₂ h₂]
    set W := (cmCurve.twistCurve d).toAffine
    set x₁' := degOneResHom P hdeg x₁
    set y₁' := degOneResHom P hdeg y₁
    set x₂' := degOneResHom P hdeg x₂
    set y₂' := degOneResHom P hdeg y₂
    by_cases hxy : (x₁ : F) = (x₂ : F) ∧
        (y₁ : F) = (W.baseChange F).negY (x₂ : F) (y₂ : F)
    · rw [WeierstrassCurve.Affine.Point.add_of_Y_eq hxy.1 hxy.2,
        placeReductionFun_of_mem h2 P hdeg hd (zero_mem _)]
      have hx' : x₁' = x₂' := by dsimp [x₁', x₂']; rw [Subtype.ext hxy.1]
      have hy' : y₁' = W.negY x₂' y₂' := by
        rw [cmCurve_twist_baseChange_negY] at hxy
        have hm := congrArg (degOneResHom P hdeg) (Subtype.ext hxy.2 : y₁ = -y₂)
        rw [map_neg] at hm
        rw [show W = (cmCurve.twistCurve d).toAffine from rfl, cmCurve_twist_negY]
        exact hm
      exact (WeierstrassCurve.Affine.Point.add_of_Y_eq hx' hy').symm
    rw [WeierstrassCurve.Affine.Point.add_some hxy]
    set lam := (W.baseChange F).slope (x₁ : F) (x₂ : F) (y₁ : F) (y₂ : F)
    set x₃ := (W.baseChange F).addX (x₁ : F) (x₂ : F) lam
    set y₃ := (W.baseChange F).addY (x₁ : F) (x₂ : F) (y₁ : F) lam
    set h₃ := WeierstrassCurve.Affine.nonsingular_add h₁ h₂ hxy
    have h2F : (2 : F) ≠ 0 := by
      rw [← map_ofNat (algebraMap K F) 2]; exact (map_ne_zero (algebraMap K F)).mpr h2
    have hy₁_eq : (y₁ : F) ^ 2 = (x₁ : F) ^ 3 - algebraMap K F d ^ 2 * (x₁ : F) :=
      (cmCurve_twist_equation_iff _ _ _).mp (by simpa [W, cmCurve_twist_baseChange] using h₁.left)
    have hy₂_eq : (y₂ : F) ^ 2 = (x₂ : F) ^ 3 - algebraMap K F d ^ 2 * (x₂ : F) :=
      (cmCurve_twist_equation_iff _ _ _).mp (by simpa [W, cmCurve_twist_baseChange] using h₂.left)
    have hchord : lam * ((y₁ : F) + (y₂ : F)) =
        (x₁ : F) ^ 2 + (x₁ : F) * (x₂ : F) + (x₂ : F) ^ 2 - algebraMap K F d ^ 2 := by
      by_cases hx_eq : (x₁ : F) = (x₂ : F)
      · have hy_ne : (y₁ : F) ≠ (W.baseChange F).negY (x₂ : F) (y₂ : F) := fun hy ↦ hxy ⟨hx_eq, hy⟩
        have hy_eq : (y₁ : F) = (y₂ : F) := WeierstrassCurve.Affine.Y_eq_of_Y_ne h₁.left h₂.left hx_eq hy_ne
        have hy_ne' : (y₁ : F) ≠ -(y₂ : F) := by rwa [cmCurve_twist_baseChange_negY] at hy_ne
        have h2y_ne : 2 * (y₁ : F) ≠ 0 := fun h0 ↦ hy_ne' (by rw [← hy_eq]; linear_combination h0)
        have hlam_d : lam = (3 * (x₁ : F) ^ 2 - algebraMap K F d ^ 2) / (2 * (y₁ : F)) := by
          dsimp only [lam, W]; rw [cmCurve_twist_baseChange] at hy_ne ⊢
          exact cmCurve_twist_slope_self_eq _ hx_eq hy_ne
        rw [hlam_d, ← hy_eq, ← hx_eq]; field_simp [right_ne_zero_of_mul h2y_ne, h2F]; ring
      · have hlam_d : lam = ((y₁ : F) - (y₂ : F)) / ((x₁ : F) - (x₂ : F)) := by
          dsimp only [lam]; rw [WeierstrassCurve.Affine.slope_of_X_ne hx_eq]
        rw [hlam_d, div_mul_eq_mul_div, div_eq_iff (sub_ne_zero.mpr hx_eq)]
        linear_combination hy₁_eq - hy₂_eq
    by_cases hred_inv : x₁' = x₂' ∧ y₁' = W.negY x₂' y₂'
    · rw [WeierstrassCurve.Affine.Point.add_of_Y_eq hred_inv.1 hred_inv.2]
      apply placeReductionFun_of_mem
      right
      refine ⟨x₃, y₃, h₃, rfl, ?_⟩
      have hx₃_eq : x₃ = lam ^ 2 - (x₁ : F) - (x₂ : F) := by
        dsimp only [x₃, W, lam]; rw [cmCurve_twist_baseChange_addX]
      have hlam_gt1 : 1 < P.valuation lam := by
        have hy₁_neg : y₁' = -y₂' := by
          rw [← cmCurve_twist_negY d x₂' y₂']; exact hred_inv.2
        have hysum_lt : P.valuation ((y₁ : F) + (y₂ : F)) < 1 := by
          change P.valuation ((y₁ + y₂ : P.integers) : F) < 1
          rw [← degOneResHom_eq_zero_iff P hdeg (y₁ + y₂), map_add]
          change y₁' + y₂' = 0; rw [hy₁_neg, neg_add_cancel]
        by_cases hy₁0 : y₁' = 0
        · have hns₁ := res_cmCurve_nonsingular h2 P hdeg hd h₁.left
          have hpoly_ne : 3 * x₁' ^ 2 - d ^ 2 ≠ 0 := by
            rcases hns₁.right with hx' | hy'
            · simp [cmCurve, EllipticModelℤ.twistCurve, WeierstrassCurve.Affine.polynomialX,
                Polynomial.evalEval] at hx'
              intro h0; apply hx'; linear_combination -h0
            · simp [cmCurve, EllipticModelℤ.twistCurve, WeierstrassCurve.Affine.polynomialY] at hy'
              exact absurd hy₁0 hy'.2
          let num : P.integers := x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 -
            ⟨algebraMap K F d, P.algebraMap_mem_integers d⟩ ^ 2
          have hnum_res : degOneResHom P hdeg num = 3 * x₁' ^ 2 - d ^ 2 := by
            simp only [num, map_sub, map_add, map_pow, map_mul, degOneResHom_algebraMap]
            change x₁' ^ 2 + x₁' * x₂' + x₂' ^ 2 - d ^ 2 = _; rw [← hred_inv.1]; ring
          have hnum_val : P.valuation (num : F) = 1 :=
            (P.mem_integers_iff.mp num.2).eq_or_lt.resolve_right fun hlt ↦
              hpoly_ne (hnum_res ▸ (degOneResHom_eq_zero_iff P hdeg num).mpr hlt)
          have hy_sum_ne0 : (y₁ : F) + (y₂ : F) ≠ 0 := fun h0 ↦ by
            have hnum0 : (num : F) = 0 := by
              have h_c : lam * ((y₁ : F) + (y₂ : F)) = (num : F) := by simpa [num] using hchord
              rw [h0, mul_zero] at h_c; exact h_c.symm
            rw [hnum0, P.valuation.map_zero] at hnum_val; exact zero_ne_one hnum_val
          have hv_c := congrArg P.valuation hchord
          rw [P.valuation.map_mul, show P.valuation ((x₁ : F) ^ 2 + (x₁ : F) * (x₂ : F) +
            (x₂ : F) ^ 2 - algebraMap K F d ^ 2) = 1 from by simpa [num] using hnum_val] at hv_c
          by_contra hle; push Not at hle
          exact ((mul_le_of_le_one_left' hle).trans_lt hysum_lt).ne hv_c
        · have hx_ne : (x₁ : F) ≠ (x₂ : F) := fun hx_eq ↦ by
            have hy_ne : (y₁ : F) ≠ (W.baseChange F).negY (x₂ : F) (y₂ : F) := fun hy ↦ hxy ⟨hx_eq, hy⟩
            have hy_eq : (y₁ : F) = (y₂ : F) := WeierstrassCurve.Affine.Y_eq_of_Y_ne h₁.left h₂.left hx_eq hy_ne
            have h12' : y₁' = y₂' := by dsimp [y₁', y₂']; rw [Subtype.ext hy_eq]
            exact hy₁0 ((mul_eq_zero.mp (by linear_combination h12' + hy₁_neg : (2 : K) * y₁' = 0)).resolve_left h2)
          have hlam_d : lam = ((y₁ : F) - (y₂ : F)) / ((x₁ : F) - (x₂ : F)) := by
            dsimp only [lam]; rw [WeierstrassCurve.Affine.slope_of_X_ne hx_ne]
          have hdx_lt : P.valuation ((x₁ : F) - (x₂ : F)) < 1 := by
            change P.valuation ((x₁ - x₂ : P.integers) : F) < 1
            rw [← degOneResHom_eq_zero_iff P hdeg (x₁ - x₂), map_sub]; exact sub_eq_zero.mpr hred_inv.1
          have hdy_val : P.valuation ((y₁ : F) - (y₂ : F)) = 1 :=
            (P.mem_integers_iff.mp (y₁ - y₂).2).eq_or_lt.resolve_right fun hlt ↦
              mul_ne_zero h2 hy₁0 <| by
                rw [← show degOneResHom P hdeg (y₁ - y₂) = 2 * y₁' by
                  rw [map_sub]; change y₁' - y₂' = 2 * y₁'; rw [hy₁_neg]; ring,
                  degOneResHom_eq_zero_iff]; exact hlt
          rw [hlam_d, map_div₀, hdy_val,
            lt_div_iff₀ (P.valuation.pos_iff.mpr (sub_ne_zero.mpr hx_ne)), one_mul]
          exact hdx_lt
      have hlam2 : 1 < P.valuation (lam ^ 2) := by
        rw [P.valuation.map_pow]; exact zm0_one_lt_sq hlam_gt1
      have hsub_lt : P.valuation (-((x₁ : F) + (x₂ : F))) < P.valuation (lam ^ 2) := by
        rw [P.valuation.map_neg]
        exact ((P.valuation.map_add _ _).trans (max_le (P.mem_integers_iff.mp x₁.2)
          (P.mem_integers_iff.mp x₂.2))).trans_lt hlam2
      rw [hx₃_eq, sub_sub, sub_eq_add_neg, add_comm, valuation_add_eq_of_lt P.valuation hsub_lt]
      exact hlam2
    · have hlam_int : ∃ lamO : P.integers, (lamO : F) = lam ∧
          degOneResHom P hdeg lamO = W.slope x₁' x₂' y₁' y₂' := by
        by_cases hx' : x₁' = x₂'
        · have hy'_ne : y₁' ≠ W.negY x₂' y₂' := fun hy ↦ hred_inv ⟨hx', hy⟩
          have hy'_sum_ne : y₁' + y₂' ≠ 0 := fun h0 ↦
            hy'_ne (by rw [show W = (cmCurve.twistCurve d).toAffine from rfl, cmCurve_twist_negY]; linear_combination h0)
          have hy'_eq : y₁' = y₂' := by
            have he₁ := (res_cmCurve_nonsingular h2 P hdeg hd h₁.left).left
            have he₂ := (res_cmCurve_nonsingular h2 P hdeg hd h₂.left).left
            rw [cmCurve_twist_equation_iff] at he₁ he₂
            have hxsq : x₁' ^ 3 - d ^ 2 * x₁' = x₂' ^ 3 - d ^ 2 * x₂' := by rw [hx']
            exact sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination he₁ - he₂ + hxsq)).resolve_right hy'_sum_ne)
          have hden_ne : (y₁ : F) + (y₂ : F) ≠ 0 := fun h0 ↦ hy'_sum_ne <| by
            have h1 : degOneResHom P hdeg (y₁ + y₂) = 0 := by
              rw [degOneResHom_eq_zero_iff]; change P.valuation ((y₁ : F) + (y₂ : F)) < 1
              rw [h0, P.valuation.map_zero]; exact zero_lt_one
            rwa [map_add] at h1
          obtain ⟨uinv, huinv_coe, huinv_res⟩ := degOneResHom_exists_inv_of_ne_zero P hdeg
            (by rw [map_add]; exact hy'_sum_ne : degOneResHom P hdeg (y₁ + y₂) ≠ 0)
          let num : P.integers := x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 -
            ⟨algebraMap K F d, P.algebraMap_mem_integers d⟩ ^ 2
          refine ⟨num * uinv, ?_, ?_⟩
          · change (num : F) * (uinv : F) = lam
            rw [huinv_coe]
            apply mul_right_cancel₀ hden_ne
            change (num : F) * ((y₁ : F) + (y₂ : F))⁻¹ * ((y₁ : F) + (y₂ : F)) =
              lam * ((y₁ : F) + (y₂ : F))
            rw [mul_assoc, inv_mul_cancel₀ hden_ne, mul_one, mul_comm lam]
            simpa [num, mul_comm] using hchord.symm
          · rw [map_mul, huinv_res, map_add]
            have hnum_r : degOneResHom P hdeg num = 3 * x₁' ^ 2 - d ^ 2 := by
              simp only [num, map_sub, map_add, map_pow, map_mul, degOneResHom_algebraMap]
              change x₁' ^ 2 + x₁' * x₂' + x₂' ^ 2 - d ^ 2 = _; rw [← hx']; ring
            rw [hnum_r, WeierstrassCurve.Affine.slope_of_Y_ne hx' hy'_ne]
            change (3 * x₁' ^ 2 - d ^ 2) * (y₁' + y₂')⁻¹ = _
            rw [← hy'_eq, show W = (cmCurve.twistCurve d).toAffine from rfl, cmCurve_twist_negY]
            simp [cmCurve, EllipticModelℤ.twistCurve]; ring
        · have hdx_ne' : x₁' - x₂' ≠ 0 := sub_ne_zero.mpr hx'
          have hdx_ne : (x₁ : F) - (x₂ : F) ≠ 0 := fun h0 ↦ hdx_ne' <| by
            simpa [map_sub, map_zero] using congrArg (degOneResHom P hdeg) (Subtype.ext h0 : x₁ - x₂ = 0)
          obtain ⟨uinv, huinv_coe, huinv_res⟩ := degOneResHom_exists_inv_of_ne_zero P hdeg
            (by rw [map_sub]; exact hdx_ne' : degOneResHom P hdeg (x₁ - x₂) ≠ 0)
          refine ⟨(y₁ - y₂) * uinv, ?_, ?_⟩
          · change ((y₁ : F) - (y₂ : F)) * (uinv : F) = lam
            rw [huinv_coe, ← div_eq_mul_inv]
            change ((y₁ : F) - (y₂ : F)) / ((x₁ : F) - (x₂ : F)) = lam
            dsimp only [lam]; rw [WeierstrassCurve.Affine.slope_of_X_ne (sub_ne_zero.mp hdx_ne)]
          · rw [map_mul, huinv_res, map_sub, map_sub, ← div_eq_mul_inv,
              WeierstrassCurve.Affine.slope_of_X_ne hx']
      obtain ⟨lamO, hlam_coe, hlam_res⟩ := hlam_int
      let x₃O : P.integers := lamO ^ 2 - x₁ - x₂
      let y₃O : P.integers := -y₁ - lamO * (x₃O - x₁)
      have hx₃_coe : (x₃O : F) = x₃ := by
        change (lamO : F) ^ 2 - (x₁ : F) - (x₂ : F) = x₃
        rw [hlam_coe]; dsimp only [x₃, W]; rw [cmCurve_twist_baseChange_addX]
      have hy₃_coe : (y₃O : F) = y₃ := by
        change -(y₁ : F) - (lamO : F) * ((lamO : F) ^ 2 - (x₁ : F) - (x₂ : F) - (x₁ : F)) = y₃
        rw [hlam_coe]; dsimp only [y₃, x₃, W]; rw [cmCurve_twist_baseChange, cmCurve_twist_addY_eq, cmCurve_twist_addX_eq]
      have hpt_eq : WeierstrassCurve.Affine.Point.some x₃ y₃ h₃ =
          .some (x₃O : F) (y₃O : F) (by rw [hx₃_coe, hy₃_coe]; exact h₃) := by
        congr 1 <;> [exact hx₃_coe.symm; exact hy₃_coe.symm]
      rw [hpt_eq, placeReductionFun_some_integral h2 P hdeg hd x₃O y₃O,
        WeierstrassCurve.Affine.Point.add_some hred_inv]
      congr 1
      · change degOneResHom P hdeg (lamO ^ 2 - x₁ - x₂) = W.addX x₁' x₂' (W.slope x₁' x₂' y₁' y₂')
        rw [cmCurve_twist_addX_eq, ← hlam_res]; simp only [map_sub, map_pow]; rfl
      · change degOneResHom P hdeg (-y₁ - lamO * ((lamO ^ 2 - x₁ - x₂) - x₁)) =
          W.addY x₁' x₂' y₁' (W.slope x₁' x₂' y₁' y₂')
        rw [cmCurve_twist_addY_eq, cmCurve_twist_addX_eq, ← hlam_res]
        simp only [map_sub, map_neg, map_mul, map_pow]; rfl

/-- Specialization homomorphism `(W.baseChange F).Point →+ W.Point` at a degree-1 place `P` of `F`
for `W = (cmCurve.twistCurve d).toAffine`. -/
private noncomputable def placeReductionHom :
    ((cmCurve.twistCurve d).toAffine.baseChange F).Point →+ (cmCurve.twistCurve d).toAffine.Point where
  toFun := placeReductionFun h2 P hdeg hd
  map_zero' := placeReductionFun_of_mem h2 P hdeg hd (zero_mem _)
  map_add' := placeReductionFun_add h2 P hdeg hd

private lemma placeReductionHom_eq_pointEquivDegreeOnePlace_symm
    (hF : TauCeti.IsFunctionField K F)
    {x y : F} (h : ((cmCurve.twistCurve d).toAffine.baseChange F).Nonsingular x y)
    (hx : Transcendental K x) :
    let _ : (cmCurve.twistCurve d).IsElliptic := cmCurve_twist_isElliptic h2 hd
    let W := (cmCurve.twistCurve d).toAffine
    let φ := WeierstrassCurve.Affine.functionFieldLift h.left hx
    let _ : Algebra W.FunctionField F := φ.toRingHom.toAlgebra
    have _ : IsScalarTower K W.FunctionField F :=
      IsScalarTower.of_algebraMap_eq fun c ↦ (φ.commutes c).symm
    have _ : FiniteDimensional W.FunctionField F :=
      finiteDimensional_of_algHom_functionField W hF φ
    let PW := P.restrict K W.FunctionField
    have hPW : PW.degree = 1 := by
      have hle := TauCeti.Place.degree_restrict_le K W.FunctionField P
      have hpos := PW.one_le_degree_of_isFunctionField W.isFunctionField
      dsimp only [PW] at hle hpos ⊢; omega
    placeReductionHom h2 P hdeg hd (.some x y h) =
      (W.pointEquivDegreeOnePlace).symm ⟨PW, hPW⟩ := by
  intro hell W φ _ _ _ PW hPW
  have _ : W.IsElliptic := hell
  dsimp only [placeReductionHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  have hequiv : (P.valuation.comap (φ : W.FunctionField →+* F)).IsEquiv PW.valuation :=
    (TauCeti.Place.restrict_eq_iff_isEquiv_comap K W.FunctionField P PW).mp rfl
  have hgenX : φ W.genericX = x := WeierstrassCurve.Affine.functionFieldLift_genericX h.left hx
  have hgenY : φ W.genericY = y := WeierstrassCurve.Affine.functionFieldLift_genericY h.left hx
  by_cases hgt : 1 < P.valuation x
  · rw [placeReductionFun_of_mem h2 P hdeg hd (Or.inr ⟨x, y, h, rfl, hgt⟩)]
    symm; apply (W.pointEquivDegreeOnePlace).injective; rw [Equiv.apply_symm_apply]; apply Subtype.ext
    change PW = (W.pointEquivDegreeOnePlace .zero).1
    rw [coe_pointEquivDegreeOnePlace_zero]
    have hPW_gt : 1 < PW.valuation W.genericX := by
      rw [← hequiv.one_lt_iff_one_lt, Valuation.comap_apply]
      change 1 < P.valuation (φ W.genericX); rwa [hgenX]
    have hX_alg : 1 < PW.valuation (algebraMap K[X] W.FunctionField Polynomial.X) := by
      simpa [WeierstrassCurve.Affine.genericX_def, CoordinateRing.mk_C_eq_algebraMap,
        IsScalarTower.algebraMap_apply K[X] W.CoordinateRing W.FunctionField] using hPW_gt
    exact TauCeti.Place.eq_of_isEquiv (by
      rw [TauCeti.Place.valuation_infinity]; exact W.isEquiv_infinityPlace_of_one_lt (v := PW.valuation) hX_alg)
  · push Not at hgt
    let xO : P.integers := ⟨x, P.mem_integers_iff.mpr hgt⟩
    let yO : P.integers := ⟨y, P.mem_integers_iff.mpr (cmCurve_twist_valuation_y_le_one P hd h.left hgt)⟩
    rw [placeReductionFun_some_integral h2 P hdeg hd xO yO h]
    symm; apply (W.pointEquivDegreeOnePlace).injective; rw [Equiv.apply_symm_apply]; apply Subtype.ext
    change PW = (W.pointEquivDegreeOnePlace _).1
    rw [coe_pointEquivDegreeOnePlace_some]
    set x₀ := degOneResHom P hdeg xO
    set y₀ := degOneResHom P hdeg yO
    have hPW_val : ∀ (z : P.integers) (g : W.FunctionField), φ g = (z : F) →
        PW.valuation (g - algebraMap K W.FunctionField (degOneResHom P hdeg z)) < 1 := fun z g hg ↦ by
      rw [← hequiv.lt_one_iff_lt_one, Valuation.comap_apply]
      change P.valuation (φ (g - algebraMap K W.FunctionField (degOneResHom P hdeg z))) < 1
      rw [map_sub, hg, φ.commutes]
      change P.valuation ((z - ⟨algebraMap K F (degOneResHom P hdeg z), P.algebraMap_mem_integers _⟩ : P.integers) : F) < 1
      rw [← degOneResHom_eq_zero_iff P hdeg]; simp [map_sub, degOneResHom_algebraMap]
    have hPW_valX := hPW_val xO W.genericX hgenX
    have hPW_valY := hPW_val yO W.genericY hgenY
    have hPW_le_X : PW.valuation (algebraMap K[X] W.FunctionField Polynomial.X) ≤ 1 := by
      have hgx : algebraMap K[X] W.FunctionField Polynomial.X = W.genericX := by
        simp [WeierstrassCurve.Affine.genericX_def,
          IsScalarTower.algebraMap_apply K[X] W.CoordinateRing W.FunctionField]
      rw [hgx, show W.genericX = (W.genericX - algebraMap K W.FunctionField x₀) +
        algebraMap K W.FunctionField x₀ by ring]
      exact (PW.valuation.map_add _ _).trans (max_le hPW_valX.le
        (PW.mem_integers_iff.mp (PW.algebraMap_mem_integers x₀)))
    obtain ⟨𝔮, h𝔮⟩ := (TauCeti.Place.exists_eq_ofPrime_iff_valuation_X_le_one PW).mpr hPW_le_X
    rw [← WeierstrassCurve.Affine.algebraMap_XClass, ← h𝔮] at hPW_valX
    rw [← WeierstrassCurve.Affine.algebraMap_YClass, ← h𝔮] at hPW_valY
    have hns := res_cmCurve_nonsingular h2 P hdeg hd (x := xO) (y := yO) h.left
    have h𝔮_eq : 𝔮 = CoordinateRing.pointPlace hns.left :=
      CoordinateRing.eq_pointPlace_of_mem_asIdeal hns.left
        ((TauCeti.Place.valuation_ofPrime_algebraMap_lt_one_iff K W.FunctionField 𝔮).mp hPW_valX)
        ((TauCeti.Place.valuation_ofPrime_algebraMap_lt_one_iff K W.FunctionField 𝔮).mp hPW_valY)
    rw [← h𝔮_eq, h𝔮]

end PlaceReductionHom

private noncomputable def rsEvalPlace
    {p : ℕ} [hp_fact : Fact p.Prime] (hp5 : 5 ≤ p) (d : ZMod p) (hd : d ≠ 0)
    [Fact (Irreducible (twistCurvePoly (ZMod p)
      (rubinSilverbergCurve.g.map (Int.castRingHom (ZMod p))) d))]
    [(cmCurve.twistCurve d).IsElliptic] (i : Fin 3)
    (P : { Q : TauCeti.Place (ZMod p) (HyperellipticField (ZMod p)
      (rubinSilverbergCurve.g.map (Int.castRingHom (ZMod p))) d) // Q.degree = 1 }) :
    (cmCurve.twistCurve d).toAffine.Point :=
  let hgood := rsMorphism_hasGoodReductionAt i hp_fact.out (Nat.lt_of_lt_of_le (by decide) hp5)
  evalPlace (rsMorphism i) (ZMod p) d hgood.xDenK_ne_zero_zmod hgood.rDenK_ne_zero_zmod
    ((rsMorphism i).twistXRat_ne_C_of_xRat_ne_C hd hgood.xRat_ne_C_zmod) P

section PlaceReductionRS

variable {p : ℕ} [hp_fact : Fact p.Prime] (hp5 : 5 ≤ p) {d : ZMod p} (hd : d ≠ 0)

private lemma placeReductionHom_rsGenericPoint_eq_evalPlace :
    let h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod (by omega)
    let h3 : (3 : ZMod p) ≠ 0 := zmod_three_ne_zero (by omega)
    let _ : (cmCurve.twistCurve d).IsElliptic := cmCurve_twist_isElliptic h2 hd
    let _ : Fact (Irreducible (twistCurvePoly (ZMod p)
      (rubinSilverbergCurve.g.map (Int.castRingHom (ZMod p))) d)) :=
      ⟨irreducible_twistCurvePoly_rubinSilverberg h2 h3 hd⟩
    ∀ (P : { Q : TauCeti.Place (ZMod p) (HyperellipticField (ZMod p)
      (rubinSilverbergCurve.g.map (Int.castRingHom (ZMod p))) d) // Q.degree = 1 }) (i : Fin 3),
    placeReductionHom h2 P.1 P.2 hd (rsGenericPoint (ZMod p) h2 h3 d hd i) =
      rsEvalPlace hp5 d hd i P := by
  intro h2 h3 hell hfact P i
  let W := (cmCurve.twistCurve d).toAffine
  let F := HyperellipticField (ZMod p) (rubinSilverbergCurve.g.map (Int.castRingHom (ZMod p))) d
  let φ := rsPullback (ZMod p) h2 h3 d hd i
  have hx : Transcendental (ZMod p) (φ W.genericX) :=
    Transcendental.algHom φ φ.toRingHom.injective (WeierstrassCurve.Affine.transcendental_genericX W)
  have hns : (W.baseChange F).Nonsingular (φ W.genericX) (φ W.genericY) :=
    cmCurve_twist_nonsingular_of_transcendental h2 hd (rsPullback_equation h2 h3 d hd i) hx
  have hgen_lift : WeierstrassCurve.Affine.functionFieldLift hns.left hx = φ :=
    (WeierstrassCurve.Affine.eq_functionFieldLift hns.left hx φ rfl rfl).symm
  rw [show rsGenericPoint (ZMod p) h2 h3 d hd i = .some (φ W.genericX) (φ W.genericY) hns from rfl,
    placeReductionHom_eq_pointEquivDegreeOnePlace_symm h2 P.1 P.2 hd
      HyperellipticField.isFunctionField hns hx]
  apply (W.pointEquivDegreeOnePlace).injective
  rw [Equiv.apply_symm_apply]
  apply Subtype.ext
  have hp_good := rsMorphism_hasGoodReductionAt i hp_fact.out (by omega)
  have hev := evalPlace_restrict_eq (rsMorphism i) (ZMod p) d hp_good.xDenK_ne_zero_zmod
    hp_good.rDenK_ne_zero_zmod ((rsMorphism i).twistXRat_ne_C_of_xRat_ne_C hd hp_good.xRat_ne_C_zmod) P
  have h2' : (W.pointEquivDegreeOnePlace (rsEvalPlace hp5 d hd i P)).1.valuation.IsEquiv
      (P.1.valuation.comap (φ : W.FunctionField →+* F)) := by
    let _ : Algebra W.FunctionField F := φ.toRingHom.toAlgebra
    have _ : IsScalarTower (ZMod p) W.FunctionField F :=
      IsScalarTower.of_algebraMap_eq fun c ↦ (φ.commutes c).symm
    have _ : FiniteDimensional W.FunctionField F :=
      finiteDimensional_of_algHom_functionField W HyperellipticField.isFunctionField φ
    exact ((TauCeti.Place.restrict_eq_iff_isEquiv_comap (ZMod p) W.FunctionField P.1
      (W.pointEquivDegreeOnePlace (rsEvalPlace hp5 d hd i P)).1).mp hev).symm
  let _ : Algebra W.FunctionField F :=
    (WeierstrassCurve.Affine.functionFieldLift hns.left hx).toRingHom.toAlgebra
  have _ : IsScalarTower (ZMod p) W.FunctionField F :=
    IsScalarTower.of_algebraMap_eq fun c ↦
      ((WeierstrassCurve.Affine.functionFieldLift hns.left hx).commutes c).symm
  have _ : FiniteDimensional W.FunctionField F :=
    finiteDimensional_of_algHom_functionField W HyperellipticField.isFunctionField
      (WeierstrassCurve.Affine.functionFieldLift hns.left hx)
  have h1_eq : (P.1.restrict (ZMod p) W.FunctionField).valuation.IsEquiv
      (P.1.valuation.comap (WeierstrassCurve.Affine.functionFieldLift hns.left hx :
        W.FunctionField →+* F)) :=
    ((TauCeti.Place.restrict_eq_iff_isEquiv_comap (ZMod p) W.FunctionField P.1
      (P.1.restrict (ZMod p) W.FunctionField)).mp rfl).symm
  have hcom : (P.1.valuation.comap (WeierstrassCurve.Affine.functionFieldLift hns.left hx :
      W.FunctionField →+* F)).IsEquiv (P.1.valuation.comap (φ : W.FunctionField →+* F)) := by
    rw [hgen_lift]
  exact TauCeti.Place.eq_of_isEquiv ((h1_eq.trans hcom).trans h2'.symm)

private lemma card_fibre_linearComb_le (c : Fin 3 → ℤ) (hc : c ≠ 0) :
    let h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod (by omega)
    let h3 : (3 : ZMod p) ≠ 0 := zmod_three_ne_zero (by omega)
    let _ : (cmCurve.twistCurve d).IsElliptic := cmCurve_twist_isElliptic h2 hd
    let _ : Fact (Irreducible (twistCurvePoly (ZMod p)
      (rubinSilverbergCurve.g.map (Int.castRingHom (ZMod p))) d)) :=
      ⟨irreducible_twistCurvePoly_rubinSilverberg h2 h3 hd⟩
    let F := HyperellipticField (ZMod p) (rubinSilverbergCurve.g.map (Int.castRingHom (ZMod p))) d
    ∀ R : (cmCurve.twistCurve d).toAffine.Point,
      { P : { Q : TauCeti.Place (ZMod p) F // Q.degree = 1 } |
        c 0 • rsEvalPlace hp5 d hd 0 P + c 1 • rsEvalPlace hp5 d hd 1 P +
          c 2 • rsEvalPlace hp5 d hd 2 P = R }.ncard ≤
        4 * ((c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2).natAbs) := by
  intro h2 h3 hell hfact F R
  let W := (cmCurve.twistCurve d).toAffine
  let Q_c : (W.baseChange F).Point :=
    c 0 • rsGenericPoint (ZMod p) h2 h3 d hd 0 +
    c 1 • rsGenericPoint (ZMod p) h2 h3 d hd 1 +
    c 2 • rsGenericPoint (ZMod p) h2 h3 d hd 2
  have hdeg_z : (morphismDeg (k := ZMod p) (W := W) Q_c : ℤ) =
      4 * (c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2) :=
    rsMorphism_degree_linearComb (ZMod p) h2 h3 d hd (c 0) (c 1) (c 2)
  have hc_pos : 0 < c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2 := by
    by_contra hle; push Not at hle
    exact hc (funext fun i ↦ by
      have : c i = 0 := by
        fin_cases i <;> dsimp <;> nlinarith [sq_nonneg (c 0), sq_nonneg (c 1), sq_nonneg (c 2)]
      exact this)
  have hdeg_pos : 0 < morphismDeg (k := ZMod p) (W := W) Q_c := by omega
  have hQ_ne : Q_c ≠ 0 := fun h0 ↦ by rw [h0, morphismDeg_zero] at hdeg_pos; exact hdeg_pos.false
  obtain ⟨x_c, y_c, h_c, hQ_eq⟩ := WeierstrassCurve.Affine.Point.exists_eq_some_of_ne_zero hQ_ne
  have hx_tr : Transcendental (ZMod p) x_c := by
    intro hnt
    have h0 : morphismDeg (k := ZMod p) (W := W) (.some x_c y_c h_c) = 0 :=
      dite_eq_right (not_not.mpr hnt)
    rw [← hQ_eq] at h0; omega
  let φ_c := WeierstrassCurve.Affine.functionFieldLift h_c.left hx_tr
  let _ : Algebra W.FunctionField F := φ_c.toRingHom.toAlgebra
  have _ : IsScalarTower (ZMod p) W.FunctionField F :=
    IsScalarTower.of_algebraMap_eq fun z ↦ (φ_c.commutes z).symm
  have _ : FiniteDimensional W.FunctionField F :=
    finiteDimensional_of_algHom_functionField W HyperellipticField.isFunctionField φ_c
  let PW := (W.pointEquivDegreeOnePlace R).1
  have hfib_fin : { Q : TauCeti.Place (ZMod p) F | Q.restrict (ZMod p) W.FunctionField = PW }.Finite :=
    TauCeti.Place.finite_setOf_restrict_eq (ZMod p) W.FunctionField PW
  have hsub : Subtype.val '' { P : { Q : TauCeti.Place (ZMod p) F // Q.degree = 1 } |
      c 0 • rsEvalPlace hp5 d hd 0 P + c 1 • rsEvalPlace hp5 d hd 1 P +
        c 2 • rsEvalPlace hp5 d hd 2 P = R } ⊆
      { Q : TauCeti.Place (ZMod p) F | Q.restrict (ZMod p) W.FunctionField = PW } := by
    rintro _ ⟨P, hPR, rfl⟩
    let f := placeReductionHom h2 P.1 P.2 hd
    have hred1 : f Q_c = c 0 • rsEvalPlace hp5 d hd 0 P + c 1 • rsEvalPlace hp5 d hd 1 P +
        c 2 • rsEvalPlace hp5 d hd 2 P := by
      dsimp only [Q_c]
      rw [f.map_add, f.map_add, f.map_zsmul, f.map_zsmul, f.map_zsmul,
        placeReductionHom_rsGenericPoint_eq_evalPlace hp5 hd P 0,
        placeReductionHom_rsGenericPoint_eq_evalPlace hp5 hd P 1,
        placeReductionHom_rsGenericPoint_eq_evalPlace hp5 hd P 2]
    have hred2 : f Q_c = (W.pointEquivDegreeOnePlace).symm ⟨P.1.restrict (ZMod p) W.FunctionField, by
        have hle := TauCeti.Place.degree_restrict_le (ZMod p) W.FunctionField P.1
        have hpos := (P.1.restrict (ZMod p) W.FunctionField).one_le_degree_of_isFunctionField
          W.isFunctionField
        have hP2 := P.2; omega⟩ := by
      rw [hQ_eq]
      exact placeReductionHom_eq_pointEquivDegreeOnePlace_symm h2 P.1 P.2 hd
        HyperellipticField.isFunctionField h_c hx_tr
    simpa [Equiv.apply_symm_apply] using congrArg (fun pt ↦ (W.pointEquivDegreeOnePlace pt).1)
      (hred2.symm.trans (hred1.trans hPR))
  have hle_fib : { P : { Q : TauCeti.Place (ZMod p) F // Q.degree = 1 } |
      c 0 • rsEvalPlace hp5 d hd 0 P + c 1 • rsEvalPlace hp5 d hd 1 P +
        c 2 • rsEvalPlace hp5 d hd 2 P = R }.ncard ≤
      { Q : TauCeti.Place (ZMod p) F | Q.restrict (ZMod p) W.FunctionField = PW }.ncard := by
    rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
    exact Set.ncard_le_ncard hsub hfib_fin
  have hfib_le := TauCeti.Place.ncard_setOf_restrict_eq_le_finrank (k' := ZMod p) (F' := F)
    (ZMod p) W.FunctionField PW
  have hfin_eq : Module.finrank W.FunctionField F = morphismDeg (k := ZMod p) (W := W) Q_c := by
    rw [hQ_eq, morphismDeg_some_of_transcendental h_c hx_tr]
    exact Algebra.finrank_eq_of_equiv_equiv (AlgEquiv.ofInjectiveField φ_c).toRingEquiv
      (RingEquiv.refl F) (RingHom.ext fun _ ↦ rfl)
  have hnat_eq : morphismDeg (k := ZMod p) (W := W) Q_c =
      4 * ((c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2).natAbs) := by
    zify; rw [hdeg_z, abs_of_nonneg hc_pos.le]
  exact hle_fib.trans (hfib_le.trans (hfin_eq ▸ hnat_eq).le)

end PlaceReductionRS

end PlaceReduction

/-! ## Section 2: Three-fold unramified abelian cover bound for odd prime quotients -/

section ThreeFoldCover

private lemma minpoly_natDegree_eq_of_isIntegrallyClosedIn
    {k M : Type*} [Field k] [Field M] [Algebra k M] (hic : IsIntegrallyClosedIn k M)
    {p : k[X]} (hp : Irreducible p) (hmon : p.Monic)
    {Ω : Type*} [Field Ω] [Algebra k Ω] [Algebra M Ω] [IsScalarTower k M Ω]
    {α : Ω} (hα : Polynomial.aeval α p = 0) :
    (minpoly M α).natDegree = p.natDegree := by
  let q := minpoly M α
  have hqdvd : q ∣ p.map (algebraMap k M) := minpoly.dvd M α (by simpa [Polynomial.aeval_map_algebraMap])
  have hα_int : IsIntegral M α := (IsAlgebraic.isIntegral ⟨p, hp.ne_zero, hα⟩).tower_top
  have hq_mon : q.Monic := minpoly.monic hα_int
  have hp_alg : ∀ z : M, IsAlgebraic k z → ∃ c : k, algebraMap k M c = z := by
    rw [← TauCeti.isIntegrallyClosedIn_iff_forall_isAlgebraic]; exact hic
  have hq_alg : ∀ i : ℕ, IsAlgebraic k (q.coeff i) := by
    let L := AlgebraicClosure Ω
    obtain ⟨m, hm⟩ := Polynomial.splits_iff_exists_multiset.mp (IsAlgClosed.splits (q.map (algebraMap M L)))
    rw [(hq_mon.map (algebraMap M L)).leadingCoeff, Polynomial.C_1, one_mul] at hm
    have hroots_int : ∀ β ∈ m, _root_.IsIntegral k β := fun β hβ ↦ by
      have hroot : (q.map (algebraMap M L)).IsRoot β := by
        rw [hm, Polynomial.IsRoot.def, Polynomial.eval_multiset_prod, Multiset.prod_eq_zero_iff]
        exact Multiset.mem_map.mpr ⟨X - C β, Multiset.mem_map.mpr ⟨β, hβ, rfl⟩, by simp⟩
      have hpd : (q.map (algebraMap M L)) ∣ (p.map (algebraMap k L)) := by
        have h1 := map_dvd (algebraMap M L) hqdvd
        rwa [Polynomial.map_map, ← IsScalarTower.algebraMap_eq k M L] at h1
      exact ⟨p, hmon, by simpa [Polynomial.aeval_def] using
        Polynomial.dvd_iff_isRoot.mp (dvd_trans (Polynomial.dvd_iff_isRoot.mpr hroot) hpd)⟩
    have hprod_int : ∃ f : (integralClosure k L)[X],
        f.map (integralClosure k L).val = (m.map fun β ↦ (X - C β : L[X])).prod := by
      clear hm
      induction m using Multiset.induction_on with
      | empty => exact ⟨1, by simp⟩
      | @cons β s ih =>
        obtain ⟨f, hf⟩ := ih fun γ hγ ↦ hroots_int γ (Multiset.mem_cons_of_mem hγ)
        exact ⟨(X - C ⟨β, hroots_int β (Multiset.mem_cons_self _ _)⟩) * f, by simp [hf]⟩
    obtain ⟨f, hf⟩ := hprod_int
    intro i
    have hi : algebraMap M L (q.coeff i) = ((f.coeff i : integralClosure k L) : L) := by
      rw [← Polynomial.coeff_map, hm, ← hf, Polynomial.coeff_map]; rfl
    exact (isAlgebraic_algebraMap_iff (algebraMap M L).injective).mp ((hi ▸ (f.coeff i).2).isAlgebraic)
  obtain ⟨q₀, hq₀⟩ : ∃ q₀ : k[X], q₀.map (algebraMap k M) = q := by
    choose c hc using fun i ↦ hp_alg (q.coeff i) (hq_alg i)
    refine ⟨∑ i ∈ Finset.range (q.natDegree + 1), Polynomial.monomial i (c i), ?_⟩
    simp_rw [Polynomial.map_sum, Polynomial.map_monomial, hc]
    exact q.as_sum_range.symm
  have hq₀_mon : q₀.Monic := by
    rw [Polynomial.Monic, ← (algebraMap k M).injective.eq_iff, map_one,
      ← Polynomial.leadingCoeff_map_of_injective (algebraMap k M).injective, hq₀]
    exact hq_mon.leadingCoeff
  have hq₀_dvd : q₀ ∣ p := by
    rw [← Polynomial.modByMonic_eq_zero_iff_dvd hq₀_mon]
    apply Polynomial.map_injective _ (algebraMap k M).injective
    rw [Polynomial.map_modByMonic _ hq₀_mon, hq₀, Polynomial.map_zero,
      Polynomial.modByMonic_eq_zero_iff_dvd hq_mon]
    exact hqdvd
  rcases hp.dvd_iff.mp hq₀_dvd with hunit | hassoc
  · exfalso
    exact (minpoly.natDegree_pos hα_int).ne' <| by
      change q.natDegree = 0
      rw [← hq₀, Polynomial.natDegree_map_eq_of_injective (algebraMap k M).injective,
        Polynomial.natDegree_eq_zero_of_isUnit hunit]
  · obtain ⟨u, hu⟩ := hassoc
    obtain ⟨r, hru, hr⟩ := Polynomial.isUnit_iff.mp u.isUnit
    change q.natDegree = p.natDegree
    rw [← hq₀, Polynomial.natDegree_map_eq_of_injective (algebraMap k M).injective,
      ← hu, ← hr, mul_comm, Polynomial.natDegree_C_mul hru.ne_zero]

private lemma residue_algebraic_eq_zero_of_mem_maximalIdeal
    {p : ℕ} [Fact p.Prime] {Z : Type*} [Field Z] [Algebra (ZMod p) Z]
    {Q : TauCeti.Place (ZMod p) Z} {β : Z} (hβ_alg : IsAlgebraic (ZMod p) β)
    (hβ_lt : Q.valuation β < 1) : β = 0 := by
  by_contra hβ0
  exact hβ_lt.ne (Q.valuation_eq_one_of_isAlgebraic hβ_alg hβ0)

private lemma rs_lemma_4_2
    {p : ℕ} [hp_fact : Fact p.Prime] (hp5 : 5 ≤ p) {d : ZMod p} (hd : d ≠ 0)
    (U : AddSubgroup (cmCurve.twistCurve d).toAffine.Point)
    (hcop : Nat.Coprime (Nat.card ((cmCurve.twistCurve d).toAffine.Point ⧸ U)) (p * 4))
    (i j : Fin 3) (hij : i ≠ j) :
    let h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod (by omega)
    let h3 : (3 : ZMod p) ≠ 0 := zmod_three_ne_zero (by omega)
    let _ : (cmCurve.twistCurve d).IsElliptic := cmCurve_twist_isElliptic h2 hd
    let W := (cmCurve.twistCurve d).toAffine
    let gK := rubinSilverbergCurve.g.map (Int.castRingHom (ZMod p))
    let _ : Fact (Irreducible (twistCurvePoly (ZMod p) gK d)) :=
      ⟨irreducible_twistCurvePoly_rubinSilverberg h2 h3 hd⟩
    let F := HyperellipticField (ZMod p) gK d
    ∃ (X : Type) (_ : Field X) (_ : Algebra (ZMod p) X) (_ : Algebra F X)
      (_ : IsScalarTower (ZMod p) F X) (hcov : IsUnramifiedAbelianCover (ZMod p) F X)
      (e : Gal(X/F) ≃* Multiplicative ((W.Point ⧸ U) × (W.Point ⧸ U))),
      ∀ P : { Q : TauCeti.Place (ZMod p) F // Q.degree = 1 },
        e (hcov.placeFrob P.1) = Multiplicative.ofAdd
          (QuotientAddGroup.mk (rsEvalPlace hp5 d hd i P),
           QuotientAddGroup.mk (rsEvalPlace hp5 d hd j P)) := by
  intro h2 h3 hell W gK hfact F
  let hyp := rsHypothesesH0ToH2 hij
  have _ : Fact (Irreducible (twistCurvePoly (ZMod p)
      (hyp.C.g.map (Int.castRingHom (ZMod p))) d)) :=
    ⟨by change Irreducible (twistCurvePoly (ZMod p) gK d); exact hfact.out⟩
  obtain ⟨X, hX_f, hX_k, hX_F, hX_t, hcov, e, he⟩ := lemma_4_2 hyp hp5 hd U (0, 0) hcop
  refine ⟨X, hX_f, hX_k, hX_F, hX_t, hcov, e, fun P ↦ ?_⟩
  have h := he P
  dsimp only [hyp, rsHypothesesH0ToH2] at h
  change e (hcov.placeFrob P.1) = Multiplicative.ofAdd
    (QuotientAddGroup.mk (rsEvalPlace hp5 d hd i P - 0),
     QuotientAddGroup.mk (rsEvalPlace hp5 d hd j P - 0)) at h
  rw [sub_zero, sub_zero] at h
  exact h

section IntermediateFieldAux

variable {F Ω : Type*} [Field F] [Field Ω] [Algebra F Ω]

private lemma intermediateField_sup_eq_of_finrank
    {K Z : IntermediateField F Ω} (hKZ : K ≤ Z) [FiniteDimensional F ↥Z]
    {ℓ d : ℕ} (hℓ : ℓ.Prime) (hd : 1 < d)
    (hrankK : Module.finrank F ↥K = ℓ ^ 2 * d)
    (hrankZ : Module.finrank F ↥Z = ℓ ^ 3) :
    d = ℓ ∧ K = Z := by
  let _ : Algebra ↥K ↥Z := (IntermediateField.inclusion hKZ).toAlgebra
  have _ : IsScalarTower F ↥K ↥Z := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : Module.Finite F ↥K := Module.Finite.of_injective
    (IntermediateField.inclusion hKZ).toLinearMap
    (fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : ↥Z → Ω) h))
  have _ : Module.Free F ↥K := Module.Free.of_divisionRing F ↥K
  have _ : Module.Finite ↥K ↥Z := Module.Finite.of_restrictScalars_finite F ↥K ↥Z
  have _ : Module.Free ↥K ↥Z := Module.Free.of_divisionRing ↥K ↥Z
  have hm := Module.finrank_mul_finrank F ↥K ↥Z
  rw [hrankK, hrankZ] at hm
  have hdvd : d ∣ ℓ := (mul_dvd_mul_iff_left (pow_ne_zero 2 hℓ.ne_zero)).mp
    ⟨Module.finrank ↥K ↥Z, by rw [show ℓ ^ 2 * ℓ = ℓ ^ 3 by ring, ← hm]⟩
  have hdeq : d = ℓ := (Nat.dvd_prime hℓ).mp hdvd |>.resolve_left (by omega)
  refine ⟨hdeq, le_antisymm hKZ ?_⟩
  have hfin1 : Module.finrank ↥K ↥Z = 1 :=
    mul_left_cancel₀ (pow_ne_zero 3 hℓ.ne_zero) (by rw [hdeq] at hm; linear_combination hm)
  have hspan : Submodule.span ↥K {(1 : ↥Z)} = ⊤ :=
    Submodule.eq_top_of_finrank_eq
      (by rw [finrank_span_singleton (one_ne_zero : (1 : ↥Z) ≠ 0), hfin1])
  intro z hz
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
    (hspan ▸ Submodule.mem_top : (⟨z, hz⟩ : ↥Z) ∈ Submodule.span ↥K {(1 : ↥Z)})
  have hc' : (c : Ω) = z := by
    have h := congrArg Subtype.val hc; rw [Algebra.smul_def, mul_one] at h; exact h
  exact hc' ▸ c.2

private lemma intermediateField_le_of_inf_ne_bot_prime
    {A B : IntermediateField F Ω} [FiniteDimensional F ↥A] [FiniteDimensional F ↥B]
    (hinf : A ⊓ B ≠ ⊥) {ℓ : ℕ} (hℓ : ℓ.Prime) (hrankB : Module.finrank F ↥B = ℓ) :
    B ≤ A := by
  let I := A ⊓ B
  have _ : Module.Finite F ↥I := Module.Finite.of_injective
    (IntermediateField.inclusion inf_le_left).toLinearMap
    (fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : ↥A → Ω) h))
  have _ : Module.Free F ↥I := Module.Free.of_divisionRing F ↥I
  have hI_gt : 1 < Module.finrank F ↥I := by
    have hp := Module.finrank_pos (R := F) (M := ↥I)
    by_contra hle; have heq1 : Module.finrank F ↥I = 1 := by omega
    exact hinf (IntermediateField.finrank_eq_one_iff.mp heq1)
  let _ : Algebra ↥I ↥B := (IntermediateField.inclusion inf_le_right).toAlgebra
  have _ : IsScalarTower F ↥I ↥B := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : Module.Finite ↥I ↥B := Module.Finite.of_restrictScalars_finite F ↥I ↥B
  have _ : Module.Free ↥I ↥B := Module.Free.of_divisionRing ↥I ↥B
  have hm := Module.finrank_mul_finrank F ↥I ↥B
  rw [hrankB] at hm
  have hI_eq : Module.finrank F ↥I = ℓ :=
    (Nat.dvd_prime hℓ).mp ⟨Module.finrank ↥I ↥B, hm.symm⟩ |>.resolve_left (by omega)
  have hfin1 : Module.finrank ↥I ↥B = 1 :=
    mul_left_cancel₀ hℓ.ne_zero (by rw [hI_eq] at hm; exact hm.trans (mul_one _).symm)
  have hspan : Submodule.span ↥I {(1 : ↥B)} = ⊤ :=
    Submodule.eq_top_of_finrank_eq
      (by rw [finrank_span_singleton (one_ne_zero : (1 : ↥B) ≠ 0), hfin1])
  intro b hb
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
    (hspan ▸ Submodule.mem_top : (⟨b, hb⟩ : ↥B) ∈ Submodule.span ↥I {(1 : ↥B)})
  have hc' : (c : Ω) = b := by
    have h := congrArg Subtype.val hc; rw [Algebra.smul_def, mul_one] at h; exact h
  exact hc' ▸ (inf_le_left (a := A) (b := B) c.2)

end IntermediateFieldAux

private lemma intermediateField_zmod_scalarTower
    {Fq F Ω : Type*} [Field Fq] [Field F] [Field Ω] [Algebra Fq F] [Algebra F Ω] [Algebra Fq Ω]
    [IsScalarTower Fq F Ω] {A B : IntermediateField F Ω}
    [Algebra ↥B ↥A] [IsScalarTower F ↥B ↥A] [IsScalarTower Fq F ↥B] [IsScalarTower Fq F ↥A] :
    IsScalarTower Fq ↥B ↥A :=
  ⟨fun c b a ↦ by
    have h1 : (c • (1 : F)) • b = c • b := by rw [smul_assoc, one_smul]
    have h2 : (c • (1 : F)) • (b • a) = c • (b • a) := by rw [smul_assoc, one_smul]
    rw [← h1, ← h2, smul_assoc]⟩

section Case2bLocalFrob

variable {p : ℕ} [Fact p.Prime] {F Z : Type*} [Field F] [Field Z]
  [Algebra (ZMod p) F] [Algebra F Z] [Algebra (ZMod p) Z] [IsScalarTower (ZMod p) F Z]
  [FiniteDimensional F Z] [IsGalois F Z]
  (hF_ff : TauCeti.IsFunctionField (ZMod p) F)
  (hZ_ff : TauCeti.IsFunctionField (ZMod p) Z)
  (hZ_diff : TauCeti.Divisor.different (ZMod p) Z hF_ff = 0)

private lemma rs_case2b_frob_alpha
    {α : Z} (hα_alg : IsAlgebraic (ZMod p) α)
    (hα_nmem : ∀ c : ZMod p, algebraMap (ZMod p) Z c ≠ α)
    (Q : TauCeti.Place (ZMod p) Z) (hQ1 : (Q.restrict (ZMod p) F).degree = 1) :
    localFrob hF_ff hZ_ff hZ_diff Q α = α ^ p := by
  let σ := localFrob hF_ff hZ_ff hZ_diff Q
  have hmem_Q : α ∈ Q.integers := by
    rw [Q.mem_integers_iff]
    by_contra hgt; push Not at hgt
    have h0 := residue_algebraic_eq_zero_of_mem_maximalIdeal hα_alg.inv
      (by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hgt)
    rw [inv_eq_zero] at h0
    exact hα_nmem 0 (by rw [map_zero]; exact h0.symm)
  have hres := residue_localFrob hF_ff hZ_ff hZ_diff Q ⟨α, hmem_Q⟩
  rw [natCard_residueField hF_ff, hQ1, pow_one, Nat.card_zmod] at hres
  have hσ_mem := localFrob_mem_decompositionSubgroup hF_ff hZ_ff hZ_diff Q
  have hσ_elem_mem : σ α ∈ Q.integers :=
    ((ValuationSubring.mem_decompositionSubgroup_iff Q.integers σ).mp hσ_mem _).mpr hmem_Q
  have hdiff_mem : σ α - α ^ p ∈ Q.integers :=
    Q.integers.sub_mem hσ_elem_mem (Q.integers.pow_mem hmem_Q p)
  have hres_diff : IsLocalRing.residue Q.integers (⟨σ α - α ^ p, hdiff_mem⟩ : Q.integers) = 0 := by
    rw [show (⟨σ α - α ^ p, hdiff_mem⟩ : Q.integers) =
      (⟨σ α, hσ_elem_mem⟩ : Q.integers) - ⟨α, hmem_Q⟩ ^ p from Subtype.ext rfl,
      map_sub, map_pow, hres, sub_self]
  rw [Q.residue_eq_zero_iff_valuation_lt_one] at hres_diff
  have halg_diff : IsAlgebraic (ZMod p) (σ α - α ^ p) :=
    (show IsAlgebraic (ZMod p) (σ α) from
      by simpa using hα_alg.algHom (σ.toAlgHom.restrictScalars (ZMod p))).sub (hα_alg.pow p)
  exact sub_eq_zero.mp (residue_algebraic_eq_zero_of_mem_maximalIdeal halg_diff hres_diff)

private lemma rs_case2b_res_restrict
    {L : Type*} [Field L]
    [Algebra (ZMod p) L] [Algebra F L] [Algebra L Z]
    [IsScalarTower (ZMod p) F L] [IsScalarTower F L Z] [IsScalarTower (ZMod p) L Z]
    [Normal F L]
    (hcovL : IsUnramifiedAbelianCover (ZMod p) F L)
    (Q : TauCeti.Place (ZMod p) Z) (P : { q : TauCeti.Place (ZMod p) F // q.degree = 1 })
    (hQP : Q.restrict (ZMod p) F = P.1) :
    AlgEquiv.restrictNormalHom L (localFrob hF_ff hZ_ff hZ_diff Q) = hcovL.placeFrob P.1 := by
  have _ : FiniteDimensional F L := hcovL.finiteDimensional
  have _ : Module.Finite L Z := Module.Finite.of_restrictScalars_finite F L Z
  have _ : Algebra.IsIntegral L Z := Algebra.IsIntegral.of_finite L Z
  let Q_L := Q.restrict (ZMod p) L
  have hQ_L_res : Q_L.restrict (ZMod p) F = P.1 := by
    rw [← hQP]; exact TauCeti.Place.restrict_restrict (F₀ := F) (F₁ := L) Q
  let σ_Z := localFrob hF_ff hZ_ff hZ_diff Q
  let g : Gal(L/F) := AlgEquiv.restrictNormalHom L σ_Z
  have hσZ_mem := localFrob_mem_decompositionSubgroup hF_ff hZ_ff hZ_diff Q
  have hequiv := (TauCeti.Place.restrict_eq_iff_isEquiv_comap (ZMod p) L Q Q_L).mp rfl
  have hx_iff : ∀ x : L, Q_L.valuation x ≤ 1 ↔ Q.valuation (algebraMap L Z x) ≤ 1 := fun x ↦ by
    simpa [Valuation.comap_apply] using (hequiv x 1).symm
  have hg_mem : g ∈ Q_L.integers.decompositionSubgroup F := by
    rw [ValuationSubring.mem_decompositionSubgroup_iff]
    intro x
    rw [Q_L.mem_integers_iff, Q_L.mem_integers_iff, hx_iff, hx_iff]
    change Q.valuation (algebraMap L Z ((σ_Z.restrictNormal L) x)) ≤ 1 ↔
      Q.valuation (algebraMap L Z x) ≤ 1
    rw [AlgEquiv.restrictNormal_commutes σ_Z L x, ← Q.mem_integers_iff, ← Q.mem_integers_iff]
    exact (ValuationSubring.mem_decompositionSubgroup_iff Q.integers σ_Z).mp hσZ_mem (algebraMap L Z x)
  let ι : Q_L.integers →+* Q.integers := {
    toFun := fun x ↦ ⟨algebraMap L Z x.1, by
      rw [Q.mem_integers_iff]; exact (hx_iff x.1).mp (Q_L.mem_integers_iff.mp x.2)⟩
    map_one' := Subtype.ext (map_one _)
    map_mul' := fun _ _ ↦ Subtype.ext (map_mul _ _ _)
    map_zero' := Subtype.ext (map_zero _)
    map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _) }
  have _ : IsLocalHom ι := ⟨fun a ha ↦ by
    rw [TauCeti.Place.isUnit_iff_valuation_eq_one] at ha ⊢
    exact le_antisymm ((hx_iff a.1).mpr ha.le) (by
      have h := (hequiv 1 a.1).mp (by simp only [Valuation.comap_apply, map_one]; exact ha.ge)
      simp only [map_one] at h; exact h)⟩
  let φ_res : Q_L.ResidueField →+* Q.ResidueField := IsLocalRing.ResidueField.map ι
  refine placeFrob_eq_of_residue_eq hcovL hQ_L_res hg_mem fun a ↦ φ_res.injective ?_
  have hleft : φ_res (IsLocalRing.residue Q_L.integers
        ((⟨g, hg_mem⟩ : Q_L.integers.decompositionSubgroup F) • a)) =
      IsLocalRing.residue Q.integers
        ((⟨σ_Z, hσZ_mem⟩ : Q.integers.decompositionSubgroup F) • ι a) := by
    rw [IsLocalRing.ResidueField.map_residue]
    congr 1; ext; exact AlgEquiv.restrictNormal_commutes σ_Z L a.1
  have hright : φ_res ((IsLocalRing.residue Q_L.integers a) ^
        Nat.card (Q_L.restrict (ZMod p) F).ResidueField) =
      (IsLocalRing.residue Q.integers (ι a)) ^ Nat.card (Q.restrict (ZMod p) F).ResidueField := by
    rw [map_pow, IsLocalRing.ResidueField.map_residue, TauCeti.Place.restrict_restrict (F₀ := F) (F₁ := L) Q]
  change φ_res (IsLocalRing.residue Q_L.integers
    ((⟨g, hg_mem⟩ : Q_L.integers.decompositionSubgroup F) • a)) = _
  rw [hleft, hright]
  exact residue_localFrob hF_ff hZ_ff hZ_diff Q (ι a)

end Case2bLocalFrob

section Case2bCompositum

variable {F Ω : Type*} [Field F] [Field Ω] [Algebra F Ω]

private lemma rs_case2b_resA_bijective
    {A B : IntermediateField F Ω}
    [FiniteDimensional F ↥A] [IsGalois F ↥A]
    [FiniteDimensional F ↥(A ⊔ B)] [IsGalois F ↥(A ⊔ B)]
    [Algebra ↥A ↥(A ⊔ B)] [IsScalarTower F ↥A ↥(A ⊔ B)]
    (hA_coe : ∀ a : ↥A, ((algebraMap ↥A ↥(A ⊔ B) a : ↥(A ⊔ B)) : Ω) = a.1)
    {ℓ : ℕ} (hℓ_ne : ℓ ≠ 0)
    (hcardA : Module.finrank F ↥A = ℓ ^ 2)
    (hcardZ : Module.finrank F ↥(A ⊔ B) = ℓ ^ 3)
    (α : ↥(A ⊔ B))
    (hrank_M : Module.finrank F ↥(IntermediateField.adjoin F {(α : Ω)}) = ℓ)
    (hAM_eq_Z : A ⊔ IntermediateField.adjoin F {(α : Ω)} = A ⊔ B) :
    let Z := A ⊔ B
    let H_M : Subgroup Gal(↥Z/F) :=
      IntermediateField.fixingSubgroup (IntermediateField.adjoin F {(α : ↥Z)} : IntermediateField F ↥Z)
    let resA : Gal(↥Z/F) →* Gal(↥A/F) := AlgEquiv.restrictNormalHom ↥A
    (∀ σ₁ ∈ H_M, ∀ σ₂ ∈ H_M, resA σ₁ = resA σ₂ → σ₁ = σ₂) ∧
    (∀ g : Gal(↥A/F), ∃ σ ∈ H_M, resA σ = g) := by
  intro Z H_M resA
  let M : IntermediateField F Ω := IntermediateField.adjoin F {(α : Ω)}
  have hresA_HM_inj : ∀ σ₁ ∈ H_M, ∀ σ₂ ∈ H_M, resA σ₁ = resA σ₂ → σ₁ = σ₂ := by
    intro σ₁ h1 σ₂ h2 heq
    apply AlgEquiv.ext; intro z
    have hinv : σ₂⁻¹ * σ₁ ∈ H_M := H_M.mul_mem (H_M.inv_mem h2) h1
    have hz_eq : (σ₂⁻¹ * σ₁) z = z := by
      have hA_fix : ∀ a : ↥A, (σ₂⁻¹ * σ₁) (algebraMap ↥A ↥Z a) = algebraMap ↥A ↥Z a := fun a ↦ by
        have hc := AlgEquiv.restrictNormal_commutes (σ₂⁻¹ * σ₁) ↥A a
        rw [show (σ₂⁻¹ * σ₁).restrictNormal ↥A = 1 from by
          change resA (σ₂⁻¹ * σ₁) = 1; rw [map_mul, map_inv, heq, inv_mul_cancel]] at hc
        simpa using hc.symm
      have hα_fix : (σ₂⁻¹ * σ₁) α = α :=
        (IntermediateField.mem_fixingSubgroup_iff _ _).mp hinv α
          (IntermediateField.subset_adjoin F _ (Set.mem_singleton _))
      let Sfix : IntermediateField F Ω := {
        carrier := { w : Ω | ∃ z' : ↥Z, (z' : Ω) = w ∧ (σ₂⁻¹ * σ₁) z' = z' }
        mul_mem' := by rintro _ _ ⟨a, rfl, ha⟩ ⟨b, rfl, hb⟩; exact ⟨a * b, rfl, by rw [map_mul, ha, hb]⟩
        add_mem' := by rintro _ _ ⟨a, rfl, ha⟩ ⟨b, rfl, hb⟩; exact ⟨a + b, rfl, by rw [map_add, ha, hb]⟩
        inv_mem' := by rintro _ ⟨a, rfl, ha⟩; exact ⟨a⁻¹, rfl, by rw [map_inv₀, ha]⟩
        algebraMap_mem' := fun f ↦ ⟨algebraMap F ↥Z f, rfl, (σ₂⁻¹ * σ₁).commutes f⟩ }
      have hAM_Sfix : A ⊔ M ≤ Sfix := sup_le
        (fun a ha ↦ ⟨algebraMap ↥A ↥Z ⟨a, ha⟩, hA_coe ⟨a, ha⟩, hA_fix ⟨a, ha⟩⟩)
        (IntermediateField.adjoin_le_iff.mpr fun w hw ↦ by
          obtain rfl := Set.mem_singleton_iff.mp hw; exact ⟨α, rfl, hα_fix⟩)
      obtain ⟨z', hz'eq, hz'fix⟩ := (hAM_eq_Z ▸ hAM_Sfix) z.2
      exact (Subtype.ext hz'eq : z' = z) ▸ hz'fix
    simpa using congrArg σ₂ hz_eq
  refine ⟨hresA_HM_inj, ?_⟩
  let M_Z : IntermediateField F ↥Z := IntermediateField.adjoin F {(α : ↥Z)}
  have hcard_HM : Nat.card H_M = Module.finrank ↥M_Z ↥Z :=
    IsGalois.card_fixingSubgroup_eq_finrank M_Z
  have hrank_MZ : Module.finrank F ↥M_Z = ℓ := by
    have hαZ_int : IsIntegral F α := Algebra.IsIntegral.isIntegral α
    have hαΩ_int : IsIntegral F (α : Ω) := hαZ_int.map (IsScalarTower.toAlgHom F ↥Z Ω)
    have hmin_eq : minpoly F α = minpoly F (α : Ω) :=
      (minpoly.algHom_eq (IsScalarTower.toAlgHom F ↥Z Ω) (algebraMap ↥Z Ω).injective α).symm
    rw [IntermediateField.adjoin.finrank hαZ_int, hmin_eq,
      ← IntermediateField.adjoin.finrank hαΩ_int, hrank_M]
  have hcard_HM_eq : Nat.card H_M = ℓ ^ 2 := by
    rw [hcard_HM]
    have _ : Module.Finite ↥M_Z ↥Z := Module.Finite.of_restrictScalars_finite F ↥M_Z ↥Z
    have _ : Module.Free ↥M_Z ↥Z := Module.Free.of_divisionRing ↥M_Z ↥Z
    have hm := Module.finrank_mul_finrank F ↥M_Z ↥Z
    rw [hrank_MZ, hcardZ] at hm
    exact mul_left_cancel₀ hℓ_ne (hm.trans (by ring))
  have _ : Finite H_M := inferInstance
  have _ : Finite Gal(↥A/F) := inferInstance
  let res_HM : H_M →* Gal(↥A/F) := resA.comp H_M.subtype
  have hinj : Function.Injective res_HM := fun ⟨a, ha⟩ ⟨b, hb⟩ h ↦
    Subtype.ext (hresA_HM_inj a ha b hb h)
  have hcard_eq : Nat.card H_M = Nat.card Gal(↥A/F) := by
    rw [hcard_HM_eq, IsGalois.card_aut_eq_finrank, hcardA]
  let _ := Fintype.ofFinite H_M
  let _ := Fintype.ofFinite Gal(↥A/F)
  have hbij := (Fintype.bijective_iff_injective_and_card res_HM).mpr ⟨hinj, by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]; exact hcard_eq⟩
  intro g
  obtain ⟨⟨σ, hσ⟩, hg⟩ := hbij.2 g
  exact ⟨σ, hσ, hg⟩

private lemma rs_case2b_commZ
    {A B : IntermediateField F Ω}
    (eZ_prod : Gal(↥(A ⊔ B)/F) ≃* Gal(↥A/F) × Gal(↥B/F))
    (hcommA : ∀ x y : Gal(↥A/F), x * y = y * x)
    (hcommB : ∀ x y : Gal(↥B/F), x * y = y * x)
    (x y : Gal(↥(A ⊔ B)/F)) : x * y = y * x := by
  apply eZ_prod.injective
  rw [map_mul, map_mul, Prod.ext_iff]
  exact ⟨hcommA _ _, hcommB _ _⟩

private lemma rs_case2b_exists_gal_hom
    {p : ℕ} [Fact p.Prime]
    [Algebra (ZMod p) F] [Algebra (ZMod p) Ω] [IsScalarTower (ZMod p) F Ω]
    {ℓ : ℕ} (hℓ_ne : ℓ ≠ 0)
    (A B : IntermediateField F Ω)
    (hcovA : IsUnramifiedAbelianCover (ZMod p) F ↥A)
    (hcovB : IsUnramifiedAbelianCover (ZMod p) F ↥B)
    [FiniteDimensional F ↥(A ⊔ B)] [IsGalois F ↥(A ⊔ B)]
    (hcardA : Module.finrank F ↥A = ℓ ^ 2)
    (hcardZ : Module.finrank F ↥(A ⊔ B) = ℓ ^ 3)
    (eZ_prod : Gal(↥(A ⊔ B)/F) ≃* Gal(↥A/F) × Gal(↥B/F))
    (hF_ff : TauCeti.IsFunctionField (ZMod p) F)
    (hZ_ff : TauCeti.IsFunctionField (ZMod p) ↥(A ⊔ B))
    (hZ_diff : TauCeti.Divisor.different (ZMod p) ↥(A ⊔ B) hF_ff = 0)
    (hzero_places : cardDegOnePlaces (ZMod p) F ≠ 0)
    (α : ↥(A ⊔ B))
    (hrank_M : Module.finrank F ↥(IntermediateField.adjoin F {(α : Ω)}) = ℓ)
    (hAM_eq_Z : A ⊔ IntermediateField.adjoin F {(α : Ω)} = A ⊔ B)
    (hσQ_alpha : ∀ (Q : TauCeti.Place (ZMod p) ↥(A ⊔ B)),
      (Q.restrict (ZMod p) F).degree = 1 → localFrob hF_ff hZ_ff hZ_diff Q α = α ^ p) :
    ∃ (φ : Gal(↥A/F) →* Gal(↥B/F)) (c₀ : Gal(↥B/F)),
      ∀ P : { Q : TauCeti.Place (ZMod p) F // Q.degree = 1 },
        hcovB.placeFrob P.1 = φ (hcovA.placeFrob P.1) * c₀ := by
  let Z := A ⊔ B
  have _ := hcovA.finiteDimensional; have _ := hcovA.isGalois
  have _ := hcovB.finiteDimensional; have _ := hcovB.isGalois
  have _ : Finite { Q : TauCeti.Place (ZMod p) F // Q.degree = 1 } :=
    (finite_setOf_degree_eq_one (ZMod p) F hF_ff).to_subtype
  obtain ⟨⟨P₀, hP₀⟩, _⟩ := (Nat.card_pos_iff (α := { Q : TauCeti.Place (ZMod p) F // Q.degree = 1 })).mp
    (by rw [← cardDegOnePlaces_def]; exact Nat.pos_of_ne_zero hzero_places)
  obtain ⟨Q₀, hQ₀⟩ := TauCeti.Place.restrict_surjective_of_finiteDimensional hF_ff hZ_ff P₀
  let σ₀ := localFrob hF_ff hZ_ff hZ_diff Q₀
  have hσ₀_α : σ₀ α = α ^ p := hσQ_alpha Q₀ (by rw [← hP₀]; exact congrArg TauCeti.Place.degree hQ₀)
  let _ : Algebra ↥A ↥Z := (IntermediateField.inclusion le_sup_left).toAlgebra
  let _ : Algebra ↥B ↥Z := (IntermediateField.inclusion le_sup_right).toAlgebra
  have _ : IsScalarTower F ↥A ↥Z := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower F ↥B ↥Z := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower (ZMod p) ↥A ↥Z := intermediateField_zmod_scalarTower
  have _ : IsScalarTower (ZMod p) ↥B ↥Z := intermediateField_zmod_scalarTower
  let H_M : Subgroup Gal(↥Z/F) :=
    IntermediateField.fixingSubgroup (IntermediateField.adjoin F {(α : ↥Z)} : IntermediateField F ↥Z)
  let resA : Gal(↥Z/F) →* Gal(↥A/F) := AlgEquiv.restrictNormalHom ↥A
  let resB : Gal(↥Z/F) →* Gal(↥B/F) := AlgEquiv.restrictNormalHom ↥B
  have hcommZ : ∀ x y : Gal(↥Z/F), x * y = y * x :=
    rs_case2b_commZ eZ_prod hcovA.comm hcovB.comm
  obtain ⟨hresA_HM_inj, hresA_HM_surj⟩ :=
    rs_case2b_resA_bijective (fun _ ↦ rfl) hℓ_ne hcardA hcardZ α hrank_M hAM_eq_Z
  let res_HM_equiv : H_M ≃* Gal(↥A/F) :=
    MulEquiv.ofBijective (resA.comp H_M.subtype) ⟨
      fun ⟨a, ha⟩ ⟨b, hb⟩ h ↦ Subtype.ext (hresA_HM_inj a ha b hb h),
      fun g ↦ let ⟨σ, hσ, hg⟩ := hresA_HM_surj g; ⟨⟨σ, hσ⟩, hg⟩⟩
  let φ : Gal(↥A/F) →* Gal(↥B/F) := (resB.comp H_M.subtype).comp res_HM_equiv.symm.toMonoidHom
  let c₀ : Gal(↥B/F) := resB σ₀ * (φ (resA σ₀))⁻¹
  refine ⟨φ, c₀, fun P ↦ ?_⟩
  obtain ⟨Q, hQ⟩ := TauCeti.Place.restrict_surjective_of_finiteDimensional hF_ff hZ_ff P.1
  let σ := localFrob hF_ff hZ_ff hZ_diff Q
  have hσ_α : σ α = α ^ p := hσQ_alpha Q (by rw [← P.2]; exact congrArg TauCeti.Place.degree hQ)
  have hdiff_mem : σ * σ₀⁻¹ ∈ H_M :=
    (IntermediateField.mem_fixingSubgroup_iff _ _).mpr fun m hm ↦ by
    change (σ * σ₀⁻¹) m = m
    induction hm using IntermediateField.adjoin_induction with
    | mem _ hw =>
      rw [Set.mem_singleton_iff.mp hw, hcommZ σ σ₀⁻¹, AlgEquiv.mul_apply, hσ_α, ← hσ₀_α]
      exact σ₀.symm_apply_apply α
    | algebraMap f => exact (σ * σ₀⁻¹).commutes f
    | add _ _ _ _ h1 h2 => rw [map_add, h1, h2]
    | mul _ _ _ _ h1 h2 => rw [map_mul, h1, h2]
    | inv _ _ h1 => rw [map_inv₀, h1]
  have hresA_P : resA σ = hcovA.placeFrob P.1 :=
    rs_case2b_res_restrict hF_ff hZ_ff hZ_diff hcovA Q P hQ
  have hresB_P : resB σ = hcovB.placeFrob P.1 :=
    rs_case2b_res_restrict hF_ff hZ_ff hZ_diff hcovB Q P hQ
  have hφ_eq : φ (resA (σ * σ₀⁻¹)) = resB (σ * σ₀⁻¹) := by
    change ((resB.comp H_M.subtype) (res_HM_equiv.symm (res_HM_equiv ⟨σ * σ₀⁻¹, hdiff_mem⟩))) = _
    rw [res_HM_equiv.symm_apply_apply]; rfl
  rw [← hresB_P, ← hresA_P]
  have hsplit : resB σ = resB (σ * σ₀⁻¹) * resB σ₀ := by
    rw [map_mul, map_inv, mul_assoc, inv_mul_cancel, mul_one]
  rw [hsplit, ← hφ_eq, map_mul, map_mul, map_inv, map_inv, mul_assoc,
    show (φ (resA σ₀))⁻¹ * resB σ₀ = c₀ from hcovB.comm _ _]

end Case2bCompositum

section ThreeFoldParams

variable {p : ℕ} [hp_fact : Fact p.Prime] (hp7 : 7 < p)

private lemma evalPlace_smul_eq_smul_of_comp
    (d : (ZMod p)ˣ)
    [Fact (Irreducible (twistCurvePoly (ZMod p)
      (rubinSilverbergCurve.g.map (Int.castRingHom (ZMod p))) (d : ZMod p)))]
    [(cmCurve.twistCurve (d : ZMod p)).IsElliptic]
    (let_h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod (by omega))
    (let_h3 : (3 : ZMod p) ≠ 0 := zmod_three_ne_zero (by omega))
    (i : Fin 3)
    (α β : HyperellipticField (ZMod p)
      (rubinSilverbergCurve.g.map (Int.castRingHom (ZMod p))) (d : ZMod p) ≃ₐ[ZMod p]
      HyperellipticField (ZMod p)
      (rubinSilverbergCurve.g.map (Int.castRingHom (ZMod p))) (d : ZMod p))
    (hcomp : α.symm.toAlgHom.comp (rsPullback (ZMod p) let_h2 let_h3 (d : ZMod p) d.ne_zero i) =
      β.symm.toAlgHom.comp (rsPullback (ZMod p) let_h2 let_h3 (d : ZMod p) d.ne_zero i))
    (P : { Q : TauCeti.Place (ZMod p) (HyperellipticField (ZMod p)
      (rubinSilverbergCurve.g.map (Int.castRingHom (ZMod p))) (d : ZMod p)) // Q.degree = 1 }) :
    rsEvalPlace (by omega) (d : ZMod p) d.ne_zero i
      ⟨α • P.1, by rw [TauCeti.Place.degree_smul]; exact P.2⟩ =
    rsEvalPlace (by omega) (d : ZMod p) d.ne_zero i
      ⟨β • P.1, by rw [TauCeti.Place.degree_smul]; exact P.2⟩ := by
  let W := (cmCurve.twistCurve (d : ZMod p)).toAffine
  let F := HyperellipticField (ZMod p) (rubinSilverbergCurve.g.map (Int.castRingHom (ZMod p))) (d : ZMod p)
  let φi := rsPullback (ZMod p) let_h2 let_h3 (d : ZMod p) d.ne_zero i
  let _ : Algebra W.FunctionField F := φi.toRingHom.toAlgebra
  have _ : IsScalarTower (ZMod p) W.FunctionField F :=
    IsScalarTower.of_algebraMap_eq fun x ↦ (φi.commutes x).symm
  have _ : FiniteDimensional W.FunctionField F :=
    finiteDimensional_of_algHom_functionField W HyperellipticField.isFunctionField φi
  apply (W.pointEquivDegreeOnePlace).injective
  apply Subtype.ext
  dsimp only [rsEvalPlace]
  rw [← evalPlace_restrict_eq, ← evalPlace_restrict_eq]
  dsimp only
  apply TauCeti.Place.eq_of_isEquiv
  intro a b
  have ha := (TauCeti.Place.restrict_eq_iff_isEquiv_comap (ZMod p) W.FunctionField (α • P.1) _).mp rfl a b
  have hb := (TauCeti.Place.restrict_eq_iff_isEquiv_comap (ZMod p) W.FunctionField (β • P.1) _).mp rfl a b
  refine ha.symm.trans (Iff.trans ?_ hb)
  simp only [Valuation.comap_apply]
  change (α • P.1).valuation (φi a) ≤ (α • P.1).valuation (φi b) ↔
    (β • P.1).valuation (φi a) ≤ (β • P.1).valuation (φi b)
  rw [TauCeti.Place.valuation_smul, TauCeti.Place.valuation_smul,
    TauCeti.Place.valuation_smul, TauCeti.Place.valuation_smul]
  have ha' := AlgHom.congr_fun hcomp a
  have hb' := AlgHom.congr_fun hcomp b
  simp only [AlgHom.comp_apply] at ha' hb'
  change P.1.valuation (α.symm.toAlgHom (φi a)) ≤ P.1.valuation (α.symm.toAlgHom (φi b)) ↔
    P.1.valuation (β.symm.toAlgHom (φi a)) ≤ P.1.valuation (β.symm.toAlgHom (φi b))
  dsimp only [φi]
  rw [ha', hb']

private lemma rs_threefold_htau_contra
    (d : (ZMod p)ˣ) {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓ_odd : 2 < ℓ)
    (U : AddSubgroup (cmCurve.twistCurve (d : ZMod p)).toAffine.Point)
    (hcardU : Nat.card ((cmCurve.twistCurve (d : ZMod p)).toAffine.Point ⧸ U) = ℓ)
    {A B : Type*} [Field A] [Algebra (ZMod p) A] [Field B] [Algebra (ZMod p) B]
    (let_h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod (by omega))
    (let_h3 : (3 : ZMod p) ≠ 0 := zmod_three_ne_zero (by omega))
    [let_hell : (cmCurve.twistCurve (d : ZMod p)).IsElliptic]
    [Fact (Irreducible (twistCurvePoly (ZMod p)
      (rubinSilverbergCurve.g.map (Int.castRingHom (ZMod p))) (d : ZMod p)))]
    [Algebra (HyperellipticField (ZMod p)
      (rubinSilverbergCurve.g.map (Int.castRingHom (ZMod p))) (d : ZMod p)) A]
    [IsScalarTower (ZMod p) (HyperellipticField (ZMod p)
      (rubinSilverbergCurve.g.map (Int.castRingHom (ZMod p))) (d : ZMod p)) A]
    [Algebra (HyperellipticField (ZMod p)
      (rubinSilverbergCurve.g.map (Int.castRingHom (ZMod p))) (d : ZMod p)) B]
    [IsScalarTower (ZMod p) (HyperellipticField (ZMod p)
      (rubinSilverbergCurve.g.map (Int.castRingHom (ZMod p))) (d : ZMod p)) B]
    (hcovA : IsUnramifiedAbelianCover (ZMod p) (HyperellipticField (ZMod p)
      (rubinSilverbergCurve.g.map (Int.castRingHom (ZMod p))) (d : ZMod p)) A)
    (hcovB : IsUnramifiedAbelianCover (ZMod p) (HyperellipticField (ZMod p)
      (rubinSilverbergCurve.g.map (Int.castRingHom (ZMod p))) (d : ZMod p)) B)
    (eA : Gal(A/HyperellipticField (ZMod p)
      (rubinSilverbergCurve.g.map (Int.castRingHom (ZMod p))) (d : ZMod p)) ≃*
      Multiplicative (((cmCurve.twistCurve (d : ZMod p)).toAffine.Point ⧸ U) ×
        ((cmCurve.twistCurve (d : ZMod p)).toAffine.Point ⧸ U)))
    (eB : Gal(B/HyperellipticField (ZMod p)
      (rubinSilverbergCurve.g.map (Int.castRingHom (ZMod p))) (d : ZMod p)) ≃*
      Multiplicative ((cmCurve.twistCurve (d : ZMod p)).toAffine.Point ⧸ U))
    (heA : ∀ P : { Q : TauCeti.Place (ZMod p) (HyperellipticField (ZMod p)
        (rubinSilverbergCurve.g.map (Int.castRingHom (ZMod p))) (d : ZMod p)) // Q.degree = 1 },
      eA (hcovA.placeFrob P.1) = Multiplicative.ofAdd
        (QuotientAddGroup.mk (rsEvalPlace (by omega) (d : ZMod p) d.ne_zero 0 P),
         QuotientAddGroup.mk (rsEvalPlace (by omega) (d : ZMod p) d.ne_zero 1 P)))
    (heB : ∀ P : { Q : TauCeti.Place (ZMod p) (HyperellipticField (ZMod p)
        (rubinSilverbergCurve.g.map (Int.castRingHom (ZMod p))) (d : ZMod p)) // Q.degree = 1 },
      eB (hcovB.placeFrob P.1) = Multiplicative.ofAdd
        (QuotientAddGroup.mk (rsEvalPlace (by omega) (d : ZMod p) d.ne_zero 2 P)))
    (hcardB : Module.finrank (HyperellipticField (ZMod p)
      (rubinSilverbergCurve.g.map (Int.castRingHom (ZMod p))) (d : ZMod p)) B = ℓ)
    (hgenusF : TauCeti.genus (ZMod p) (HyperellipticField (ZMod p)
      (rubinSilverbergCurve.g.map (Int.castRingHom (ZMod p))) (d : ZMod p)) = 5)
    (hrel_ex : ∃ (φ : Gal(A/HyperellipticField (ZMod p)
        (rubinSilverbergCurve.g.map (Int.castRingHom (ZMod p))) (d : ZMod p)) →*
        Gal(B/HyperellipticField (ZMod p)
        (rubinSilverbergCurve.g.map (Int.castRingHom (ZMod p))) (d : ZMod p)))
      (c₀ : Gal(B/HyperellipticField (ZMod p)
        (rubinSilverbergCurve.g.map (Int.castRingHom (ZMod p))) (d : ZMod p))),
      ∀ P : { Q : TauCeti.Place (ZMod p) (HyperellipticField (ZMod p)
        (rubinSilverbergCurve.g.map (Int.castRingHom (ZMod p))) (d : ZMod p)) // Q.degree = 1 },
        hcovB.placeFrob P.1 = φ (hcovA.placeFrob P.1) * c₀) :
    let F := HyperellipticField (ZMod p)
      (rubinSilverbergCurve.g.map (Int.castRingHom (ZMod p))) (d : ZMod p)
    (Nat.card { P : { Q : TauCeti.Place (ZMod p) F // Q.degree = 1 } //
        ∀ i : Fin 3, rsEvalPlace (by omega) (d : ZMod p) d.ne_zero i P ∈ U } : ℝ) ≤
      ((p : ℝ) + 1) / (ℓ : ℝ) ^ 3 + (8 + 2 * (ℓ : ℝ) ^ (-(3 : ℤ))) * Real.sqrt p := by
  intro F
  let gK := rubinSilverbergCurve.g.map (Int.castRingHom (ZMod p))
  let W := (cmCurve.twistCurve (d : ZMod p)).toAffine
  have _ := hcovA.finiteDimensional; have _ := hcovA.isGalois
  have _ := hcovB.finiteDimensional; have _ := hcovB.isGalois
  have hF_ff : TauCeti.IsFunctionField (ZMod p) F := HyperellipticField.isFunctionField
  obtain ⟨φ, c₀, hrel⟩ := hrel_ex
  let τ : F ≃ₐ[ZMod p] F := rsTau (ZMod p) gK (d : ZMod p) (tauRatFunc_rsG (ZMod p))
  let σ_hyp := (HyperellipticField.hyperellipticInv (ZMod p) gK (d : ZMod p)).restrictScalars (ZMod p)
  have hτinv : τ.symm = τ :=
    AlgEquiv.ext fun z ↦ (AlgEquiv.symm_apply_eq τ).mpr (rsTau_involutive _ z).symm
  have hσinv : σ_hyp.symm = σ_hyp :=
    AlgEquiv.ext fun z ↦ by
      change (HyperellipticField.hyperellipticInv (ZMod p) gK (d : ZMod p)).symm z =
        HyperellipticField.hyperellipticInv (ZMod p) gK (d : ZMod p) z
      rw [HyperellipticField.hyperellipticInv_symm]
  have hcomp := rsTau_comp_rsPullback (ZMod p) let_h2 let_h3 (d : ZMod p) d.ne_zero
  have hτ_hyp2 : τ.toAlgHom.comp (rsPullback (ZMod p) let_h2 let_h3 (d : ZMod p) d.ne_zero 2) =
      σ_hyp.toAlgHom.comp (rsPullback (ZMod p) let_h2 let_h3 (d : ZMod p) d.ne_zero 2) :=
    hcomp.2.2.trans (rsPullback_comp_hyperellipticInv (ZMod p) let_h2 let_h3 (d : ZMod p) d.ne_zero 2).symm
  have hτ_eval : ∀ P : { Q : TauCeti.Place (ZMod p) F // Q.degree = 1 },
      let Pτ : { Q : TauCeti.Place (ZMod p) F // Q.degree = 1 } :=
        ⟨τ • P.1, by rw [TauCeti.Place.degree_smul]; exact P.2⟩
      rsEvalPlace (by omega) (d : ZMod p) d.ne_zero 0 Pτ =
        rsEvalPlace (by omega) (d : ZMod p) d.ne_zero 0 P ∧
      rsEvalPlace (by omega) (d : ZMod p) d.ne_zero 1 Pτ =
        rsEvalPlace (by omega) (d : ZMod p) d.ne_zero 1 P ∧
      rsEvalPlace (by omega) (d : ZMod p) d.ne_zero 2 Pτ =
        -rsEvalPlace (by omega) (d : ZMod p) d.ne_zero 2 P := by
    intro P Pτ
    refine ⟨?_, ?_, ?_⟩
    · simpa only [one_smul] using evalPlace_smul_eq_smul_of_comp hp7 d let_h2 let_h3 0 τ 1 (by
        rw [hτinv, show (1 : F ≃ₐ[ZMod p] F).symm = 1 from rfl,
          show ((1 : F ≃ₐ[ZMod p] F) : F →ₐ[ZMod p] F) = AlgHom.id (ZMod p) F from rfl,
          AlgHom.id_comp]
        exact hcomp.1) P
    · simpa only [one_smul] using evalPlace_smul_eq_smul_of_comp hp7 d let_h2 let_h3 1 τ 1 (by
        rw [hτinv, show (1 : F ≃ₐ[ZMod p] F).symm = 1 from rfl,
          show ((1 : F ≃ₐ[ZMod p] F) : F →ₐ[ZMod p] F) = AlgHom.id (ZMod p) F from rfl,
          AlgHom.id_comp]
        exact hcomp.2.1) P
    · rw [evalPlace_smul_eq_smul_of_comp hp7 d let_h2 let_h3 2 τ σ_hyp (by
        rw [hτinv, hσinv]; exact hτ_hyp2) P]
      dsimp only [rsEvalPlace]
      exact evalPlace_inv (rsMorphism 2) (ZMod p) (d : ZMod p) _ _ _ P
  have hall_U : ∀ P : { Q : TauCeti.Place (ZMod p) F // Q.degree = 1 },
      rsEvalPlace (by omega) (d : ZMod p) d.ne_zero 2 P ∈ U := fun P ↦ by
    let Pτ : { Q : TauCeti.Place (ZMod p) F // Q.degree = 1 } :=
      ⟨τ • P.1, by rw [TauCeti.Place.degree_smul]; exact P.2⟩
    have hP := congrArg eB (hrel P)
    have hPτ := congrArg eB (hrel Pτ)
    rw [map_mul, heB P] at hP
    rw [map_mul, heB Pτ] at hPτ
    have hA_eq : hcovA.placeFrob Pτ.1 = hcovA.placeFrob P.1 := eA.injective <| by
      have h01 := hτ_eval P
      rw [heA P, heA Pτ, h01.1, h01.2.1]
    rw [hA_eq, ← hP] at hPτ
    have hadd0 : (2 : ℕ) • (QuotientAddGroup.mk
        (rsEvalPlace (by omega) (d : ZMod p) d.ne_zero 2 P) : W.Point ⧸ U) = 0 := by
      rw [two_nsmul, add_eq_zero_iff_eq_neg, ← QuotientAddGroup.mk_neg, ← (hτ_eval P).2.2]
      exact (congrArg Multiplicative.toAdd hPτ).symm
    have hcop2 : Nat.Coprime 2 ℓ := Nat.coprime_comm.mp
      (hℓ.coprime_iff_not_dvd.mpr fun h2d ↦ by have := Nat.le_of_dvd (by decide) h2d; omega)
    have hord_0 : addOrderOf (QuotientAddGroup.mk
        (rsEvalPlace (by omega) (d : ZMod p) d.ne_zero 2 P) : W.Point ⧸ U) = 1 :=
      Nat.dvd_one.mp <| hcop2 ▸ Nat.dvd_gcd (addOrderOf_dvd_of_nsmul_eq_zero hadd0)
        (hcardU ▸ addOrderOf_dvd_natCard _)
    rwa [← QuotientAddGroup.eq_zero_iff, ← AddMonoid.addOrderOf_eq_one_iff]
  have hweilB := lemma_A_7_sharp hcovB (⊥ : Subgroup Gal(B/F))
  have hcount_eq : Nat.card { P : TauCeti.Place (ZMod p) F //
      P.degree = 1 ∧ hcovB.placeFrob P ∈ (⊥ : Subgroup Gal(B/F)) } = cardDegOnePlaces (ZMod p) F := by
    have heq_set : ∀ P : TauCeti.Place (ZMod p) F,
        (P.degree = 1 ∧ hcovB.placeFrob P ∈ (⊥ : Subgroup Gal(B/F))) ↔ P.degree = 1 := fun P ↦
      ⟨fun h ↦ h.1, fun hP1 ↦ ⟨hP1, Subgroup.mem_bot.mpr <| eB.injective <| by
        rw [heB ⟨P, hP1⟩, map_one]
        exact congrArg Multiplicative.ofAdd ((QuotientAddGroup.eq_zero_iff _).mpr (hall_U ⟨P, hP1⟩))⟩⟩
    rw [Nat.card_congr (Equiv.subtypeEquivRight heq_set), cardDegOnePlaces_def]
  rw [hcount_eq, hcovB.card_gal_eq_finrank, hcardB, Nat.card_unique, hgenusF, Nat.card_zmod] at hweilB
  have hℓpos : (0 : ℝ) < ℓ := by exact_mod_cast hℓ.pos
  have h1_sub_pos : (0 : ℝ) < 1 - (1 : ℝ) / (ℓ : ℝ) := by
    have h3ℓ : (3 : ℝ) ≤ ℓ := by exact_mod_cast hℓ_odd
    have : (1 : ℝ) / (ℓ : ℝ) < 1 := (div_lt_one hℓpos).mpr (by linarith)
    linarith
  have hdeg_le_8 : (cardDegOnePlaces (ZMod p) F : ℝ) ≤ 8 * Real.sqrt p := by
    have h := (abs_sub_le_iff.mp hweilB).1
    have hcard_eq : cardDegOnePlaces (ZMod p) (HyperellipticField (ZMod p)
        (Polynomial.map (Int.castRingHom (ZMod p)) rubinSilverbergCurve.g) (d : ZMod p)) =
        cardDegOnePlaces (ZMod p) F := rfl
    rw [hcard_eq, Nat.cast_one, Nat.cast_ofNat, show (2 : ℝ) * (5 : ℝ) - 2 = 8 by norm_num] at h
    exact le_of_mul_le_mul_left (by linarith) h1_sub_pos
  have hsub_deg : Nat.card { P : { Q : TauCeti.Place (ZMod p) F // Q.degree = 1 } //
      ∀ i : Fin 3, rsEvalPlace (by omega) (d : ZMod p) d.ne_zero i P ∈ U } ≤
      cardDegOnePlaces (ZMod p) F := by
    have _ : Finite { Q : TauCeti.Place (ZMod p) F // Q.degree = 1 } :=
      (finite_setOf_degree_eq_one (ZMod p) F hF_ff).to_subtype
    rw [cardDegOnePlaces_def]
    exact Nat.card_le_card_of_injective (fun P ↦ P.1) Subtype.val_injective
  have hcard_le_8 : (Nat.card { P : { Q : TauCeti.Place (ZMod p) F // Q.degree = 1 } //
      ∀ i : Fin 3, rsEvalPlace (by omega) (d : ZMod p) d.ne_zero i P ∈ U } : ℝ) ≤
      8 * Real.sqrt p :=
    (Nat.cast_le (α := ℝ).mpr hsub_deg).trans hdeg_le_8
  have : (0 : ℝ) ≤ ((p : ℝ) + 1) / (ℓ : ℝ) ^ 3 := by positivity
  have : (0 : ℝ) ≤ 2 * (ℓ : ℝ) ^ (-(3 : ℤ)) * Real.sqrt p := by positivity
  linarith

private lemma five_le_of_seven_lt {p : ℕ} (hp7 : 7 < p) : 5 ≤ p := by omega

/-- Case 1 of `rs_threefold_AB_bound`: `A ⊔ B` is geometrically irreducible of degree `ℓ³` over `F`. -/
private lemma rs_threefold_case1
    (d : (ZMod p)ˣ) {ℓ : ℕ}
    (U : AddSubgroup (cmCurve.twistCurve (d : ZMod p)).toAffine.Point)
    [hell : (cmCurve.twistCurve (d : ZMod p)).IsElliptic]
    [Fact (Irreducible (twistCurvePoly (ZMod p)
      (rubinSilverbergCurve.g.map (Int.castRingHom (ZMod p))) (d : ZMod p)))]
    (A B : IntermediateField (HyperellipticField (ZMod p)
      (rubinSilverbergCurve.g.map (Int.castRingHom (ZMod p))) (d : ZMod p))
      (AlgebraicClosure (HyperellipticField (ZMod p)
        (rubinSilverbergCurve.g.map (Int.castRingHom (ZMod p))) (d : ZMod p))))
    (hcovA : IsUnramifiedAbelianCover (ZMod p) (HyperellipticField (ZMod p)
      (rubinSilverbergCurve.g.map (Int.castRingHom (ZMod p))) (d : ZMod p)) ↥A)
    (hcovB : IsUnramifiedAbelianCover (ZMod p) (HyperellipticField (ZMod p)
      (rubinSilverbergCurve.g.map (Int.castRingHom (ZMod p))) (d : ZMod p)) ↥B)
    (eA : Gal(↥A/HyperellipticField (ZMod p)
      (rubinSilverbergCurve.g.map (Int.castRingHom (ZMod p))) (d : ZMod p)) ≃*
      Multiplicative (((cmCurve.twistCurve (d : ZMod p)).toAffine.Point ⧸ U) ×
        ((cmCurve.twistCurve (d : ZMod p)).toAffine.Point ⧸ U)))
    (eB : Gal(↥B/HyperellipticField (ZMod p)
      (rubinSilverbergCurve.g.map (Int.castRingHom (ZMod p))) (d : ZMod p)) ≃*
      Multiplicative ((cmCurve.twistCurve (d : ZMod p)).toAffine.Point ⧸ U))
    (heA : ∀ P : { Q : TauCeti.Place (ZMod p) (HyperellipticField (ZMod p)
        (rubinSilverbergCurve.g.map (Int.castRingHom (ZMod p))) (d : ZMod p)) // Q.degree = 1 },
      eA (hcovA.placeFrob P.1) = Multiplicative.ofAdd
        (QuotientAddGroup.mk (rsEvalPlace (five_le_of_seven_lt hp7) (d : ZMod p) d.ne_zero 0 P),
         QuotientAddGroup.mk (rsEvalPlace (five_le_of_seven_lt hp7) (d : ZMod p) d.ne_zero 1 P)))
    (heB : ∀ P : { Q : TauCeti.Place (ZMod p) (HyperellipticField (ZMod p)
        (rubinSilverbergCurve.g.map (Int.castRingHom (ZMod p))) (d : ZMod p)) // Q.degree = 1 },
      eB (hcovB.placeFrob P.1) = Multiplicative.ofAdd
        (QuotientAddGroup.mk (rsEvalPlace (five_le_of_seven_lt hp7) (d : ZMod p) d.ne_zero 2 P)))
    (hld_AB : A.LinearDisjoint B)
    (hcardZ : Module.finrank (HyperellipticField (ZMod p)
      (rubinSilverbergCurve.g.map (Int.castRingHom (ZMod p))) (d : ZMod p)) ↥(A ⊔ B) = ℓ ^ 3)
    (hZ_ic : IsIntegrallyClosedIn (ZMod p) ↥(A ⊔ B))
    (hgenusF : TauCeti.genus (ZMod p) (HyperellipticField (ZMod p)
      (rubinSilverbergCurve.g.map (Int.castRingHom (ZMod p))) (d : ZMod p)) = 5)
    (hdeg1_le : (cardDegOnePlaces (ZMod p) (HyperellipticField (ZMod p)
      (rubinSilverbergCurve.g.map (Int.castRingHom (ZMod p))) (d : ZMod p)) : ℝ) ≤
      (p : ℝ) + 1 + 10 * Real.sqrt p) :
    let F := HyperellipticField (ZMod p)
      (rubinSilverbergCurve.g.map (Int.castRingHom (ZMod p))) (d : ZMod p)
    (Nat.card { P : { Q : TauCeti.Place (ZMod p) F // Q.degree = 1 } //
        ∀ i : Fin 3, rsEvalPlace (five_le_of_seven_lt hp7) (d : ZMod p) d.ne_zero i P ∈ U } : ℝ) ≤
      ((p : ℝ) + 1) / (ℓ : ℝ) ^ 3 + (8 + 2 * (ℓ : ℝ) ^ (-(3 : ℤ))) * Real.sqrt p := by
  intro F
  let W := (cmCurve.twistCurve (d : ZMod p)).toAffine
  have hF_ff : TauCeti.IsFunctionField (ZMod p) F := HyperellipticField.isFunctionField
  let Z := A ⊔ B
  have _ : FiniteDimensional F ↥A := hcovA.finiteDimensional
  have _ : IsGalois F ↥A := hcovA.isGalois
  have _ : FiniteDimensional F ↥B := hcovB.finiteDimensional
  have _ : IsGalois F ↥B := hcovB.isGalois
  have _ : FiniteDimensional F ↥Z := compositum_finiteDimensional A B
  have _ : IsGalois F ↥Z := compositum_isGalois A B
  let eZ_prod : Gal(↥Z/F) ≃* Gal(↥A/F) × Gal(↥B/F) := compositumGaloisEquivProd A B hld_AB
  have hcovZ : IsUnramifiedAbelianCover (ZMod p) F ↥Z :=
    compositum_isUnramifiedAbelianCover hcovA hcovB hZ_ic
  have hsub_frob : Nat.card { P : { Q : TauCeti.Place (ZMod p) F // Q.degree = 1 } //
      ∀ i : Fin 3, rsEvalPlace (five_le_of_seven_lt hp7) (d : ZMod p) d.ne_zero i P ∈ U } ≤
      Nat.card { P : TauCeti.Place (ZMod p) F //
        P.degree = 1 ∧ hcovZ.placeFrob P ∈ (⊥ : Subgroup Gal(↥Z/F)) } := by
    let f : { P : { Q : TauCeti.Place (ZMod p) F // Q.degree = 1 } //
        ∀ i : Fin 3, rsEvalPlace (five_le_of_seven_lt hp7) (d : ZMod p) d.ne_zero i P ∈ U } →
        { P : TauCeti.Place (ZMod p) F //
          P.degree = 1 ∧ hcovZ.placeFrob P ∈ (⊥ : Subgroup Gal(↥Z/F)) } := fun P ↦
      ⟨P.1.1, P.1.2, Subgroup.mem_bot.mpr <| eZ_prod.injective <| by
        rw [map_one]
        have hA62 : (eZ_prod (hcovZ.placeFrob P.1.1) : Gal(↥A/F) × Gal(↥B/F)) =
            (hcovA.placeFrob P.1.1, hcovB.placeFrob P.1.1) :=
          lemma_A_6_ii hcovA hcovB hZ_ic P.1.1
        apply Prod.ext
        · apply eA.injective
          rw [congrArg Prod.fst hA62, heA P.1, Prod.fst_one, map_one,
            (QuotientAddGroup.eq_zero_iff _).mpr (P.2 0),
            (QuotientAddGroup.eq_zero_iff _).mpr (P.2 1)]
          rfl
        · apply eB.injective
          rw [congrArg Prod.snd hA62, heB P.1, Prod.snd_one, map_one,
            (QuotientAddGroup.eq_zero_iff _).mpr (P.2 2)]
          rfl⟩
    have hf_inj : Function.Injective f := fun _ _ h ↦
      Subtype.ext (Subtype.ext (congrArg
        (Subtype.val : { P : TauCeti.Place (ZMod p) F //
          P.degree = 1 ∧ hcovZ.placeFrob P ∈ (⊥ : Subgroup Gal(↥Z/F)) } →
          TauCeti.Place (ZMod p) F) h))
    have _ : Finite { P : TauCeti.Place (ZMod p) F //
        P.degree = 1 ∧ hcovZ.placeFrob P ∈ (⊥ : Subgroup Gal(↥Z/F)) } :=
      ((finite_setOf_degree_eq_one (ZMod p) F hF_ff).subset
        (t := { P | P.degree = 1 ∧ hcovZ.placeFrob P ∈ (⊥ : Subgroup Gal(↥Z/F)) })
        (fun _ h ↦ h.1)).to_subtype
    exact Nat.card_le_card_of_injective f hf_inj
  have hweilZ := lemma_A_7_sharp hcovZ (⊥ : Subgroup Gal(↥Z/F))
  have hgalZ_card : Nat.card Gal(↥Z/F) = ℓ ^ 3 := hcovZ.card_gal_eq_finrank.trans hcardZ
  have hbot1 : Nat.card (⊥ : Subgroup Gal(↥Z/F)) = 1 := Nat.card_unique
  rw [hgalZ_card, hbot1, hgenusF, Nat.card_zmod] at hweilZ
  have hupper1 : (Nat.card { P : TauCeti.Place (ZMod p) F //
        P.degree = 1 ∧ hcovZ.placeFrob P ∈ (⊥ : Subgroup Gal(↥Z/F)) } : ℝ) ≤
      (1 : ℝ) / (ℓ : ℝ) ^ 3 * (cardDegOnePlaces (ZMod p) F : ℝ) +
        (1 - (1 : ℝ) / (ℓ : ℝ) ^ 3) * 8 * Real.sqrt p := by
    have h := (abs_sub_le_iff.mp hweilZ).1
    rw [Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat, show (2 : ℝ) * (5 : ℝ) - 2 = 8 by norm_num] at h
    linarith
  have hcast_sub : (Nat.card { P : { Q : TauCeti.Place (ZMod p) F // Q.degree = 1 } //
      ∀ i : Fin 3, rsEvalPlace (five_le_of_seven_lt hp7) (d : ZMod p) d.ne_zero i P ∈ U } : ℝ) ≤
      (Nat.card { P : TauCeti.Place (ZMod p) F //
        P.degree = 1 ∧ hcovZ.placeFrob P ∈ (⊥ : Subgroup Gal(↥Z/F)) } : ℝ) :=
    Nat.cast_le.mpr hsub_frob
  have hmul_eq : (1 : ℝ) / (ℓ : ℝ) ^ 3 * (cardDegOnePlaces (ZMod p) F : ℝ) ≤
      (1 : ℝ) / (ℓ : ℝ) ^ 3 * ((p : ℝ) + 1 + 10 * Real.sqrt p) :=
    mul_le_mul_of_nonneg_left hdeg1_le (by positivity)
  have hzpow : (ℓ : ℝ) ^ (-(3 : ℤ)) = 1 / (ℓ : ℝ) ^ 3 := by
    rw [zpow_neg, show (ℓ : ℝ) ^ (3 : ℤ) = (ℓ : ℝ) ^ 3 from by norm_cast, one_div]
  calc (Nat.card { P : { Q : TauCeti.Place (ZMod p) F // Q.degree = 1 } //
          ∀ i : Fin 3, rsEvalPlace (five_le_of_seven_lt hp7) (d : ZMod p) d.ne_zero i P ∈ U } : ℝ)
      ≤ _ := hcast_sub
    _ ≤ (1 : ℝ) / (ℓ : ℝ) ^ 3 * (cardDegOnePlaces (ZMod p) F : ℝ) +
          (1 - (1 : ℝ) / (ℓ : ℝ) ^ 3) * 8 * Real.sqrt p := hupper1
    _ ≤ (1 : ℝ) / (ℓ : ℝ) ^ 3 * ((p : ℝ) + 1 + 10 * Real.sqrt p) +
          (1 - (1 : ℝ) / (ℓ : ℝ) ^ 3) * 8 * Real.sqrt p := by linarith
    _ = ((p : ℝ) + 1) / (ℓ : ℝ) ^ 3 + (8 + 2 * (ℓ : ℝ) ^ (-(3 : ℤ))) * Real.sqrt p := by
        rw [hzpow]; ring

private lemma rs_threefold_case2b
    (d : (ZMod p)ˣ) {ℓ : ℕ}
    (U : AddSubgroup (cmCurve.twistCurve (d : ZMod p)).toAffine.Point)
    [hell : (cmCurve.twistCurve (d : ZMod p)).IsElliptic]
    [Fact (Irreducible (twistCurvePoly (ZMod p)
      (rubinSilverbergCurve.g.map (Int.castRingHom (ZMod p))) (d : ZMod p)))]
    (A B : IntermediateField (HyperellipticField (ZMod p)
      (rubinSilverbergCurve.g.map (Int.castRingHom (ZMod p))) (d : ZMod p))
      (AlgebraicClosure (HyperellipticField (ZMod p)
        (rubinSilverbergCurve.g.map (Int.castRingHom (ZMod p))) (d : ZMod p))))
    (hcovA : IsUnramifiedAbelianCover (ZMod p) (HyperellipticField (ZMod p)
      (rubinSilverbergCurve.g.map (Int.castRingHom (ZMod p))) (d : ZMod p)) ↥A)
    (hcovB : IsUnramifiedAbelianCover (ZMod p) (HyperellipticField (ZMod p)
      (rubinSilverbergCurve.g.map (Int.castRingHom (ZMod p))) (d : ZMod p)) ↥B)
    (eA : Gal(↥A/HyperellipticField (ZMod p)
      (rubinSilverbergCurve.g.map (Int.castRingHom (ZMod p))) (d : ZMod p)) ≃*
      Multiplicative (((cmCurve.twistCurve (d : ZMod p)).toAffine.Point ⧸ U) ×
        ((cmCurve.twistCurve (d : ZMod p)).toAffine.Point ⧸ U)))
    (eB : Gal(↥B/HyperellipticField (ZMod p)
      (rubinSilverbergCurve.g.map (Int.castRingHom (ZMod p))) (d : ZMod p)) ≃*
      Multiplicative ((cmCurve.twistCurve (d : ZMod p)).toAffine.Point ⧸ U))
    (heA : ∀ P : { Q : TauCeti.Place (ZMod p) (HyperellipticField (ZMod p)
        (rubinSilverbergCurve.g.map (Int.castRingHom (ZMod p))) (d : ZMod p)) // Q.degree = 1 },
      eA (hcovA.placeFrob P.1) = Multiplicative.ofAdd
        (QuotientAddGroup.mk (rsEvalPlace (five_le_of_seven_lt hp7) (d : ZMod p) d.ne_zero 0 P),
         QuotientAddGroup.mk (rsEvalPlace (five_le_of_seven_lt hp7) (d : ZMod p) d.ne_zero 1 P)))
    (heB : ∀ P : { Q : TauCeti.Place (ZMod p) (HyperellipticField (ZMod p)
        (rubinSilverbergCurve.g.map (Int.castRingHom (ZMod p))) (d : ZMod p)) // Q.degree = 1 },
      eB (hcovB.placeFrob P.1) = Multiplicative.ofAdd
        (QuotientAddGroup.mk (rsEvalPlace (five_le_of_seven_lt hp7) (d : ZMod p) d.ne_zero 2 P)))
    (hℓ : ℓ.Prime) (hℓ_odd : 2 < ℓ)
    (hcardU : Nat.card ((cmCurve.twistCurve (d : ZMod p)).toAffine.Point ⧸ U) = ℓ)
    (h2 : (2 : ZMod p) ≠ 0) (h3 : (3 : ZMod p) ≠ 0)
    (hcardA : Module.finrank (HyperellipticField (ZMod p)
      (rubinSilverbergCurve.g.map (Int.castRingHom (ZMod p))) (d : ZMod p)) ↥A = ℓ ^ 2)
    (hcardB : Module.finrank (HyperellipticField (ZMod p)
      (rubinSilverbergCurve.g.map (Int.castRingHom (ZMod p))) (d : ZMod p)) ↥B = ℓ)
    (hexF : IsIntegrallyClosedIn (ZMod p) (HyperellipticField (ZMod p)
      (rubinSilverbergCurve.g.map (Int.castRingHom (ZMod p))) (d : ZMod p)))
    (hcardZ : Module.finrank (HyperellipticField (ZMod p)
      (rubinSilverbergCurve.g.map (Int.castRingHom (ZMod p))) (d : ZMod p)) ↥(A ⊔ B) = ℓ ^ 3)
    (eZ_prod : Gal(↥(A ⊔ B)/HyperellipticField (ZMod p)
      (rubinSilverbergCurve.g.map (Int.castRingHom (ZMod p))) (d : ZMod p)) ≃*
      Gal(↥A/HyperellipticField (ZMod p)
        (rubinSilverbergCurve.g.map (Int.castRingHom (ZMod p))) (d : ZMod p)) ×
      Gal(↥B/HyperellipticField (ZMod p)
        (rubinSilverbergCurve.g.map (Int.castRingHom (ZMod p))) (d : ZMod p)))
    (hZ_ic : ¬ IsIntegrallyClosedIn (ZMod p) ↥(A ⊔ B))
    (hgenusF : TauCeti.genus (ZMod p) (HyperellipticField (ZMod p)
      (rubinSilverbergCurve.g.map (Int.castRingHom (ZMod p))) (d : ZMod p)) = 5) :
    let F := HyperellipticField (ZMod p)
      (rubinSilverbergCurve.g.map (Int.castRingHom (ZMod p))) (d : ZMod p)
    (Nat.card { P : { Q : TauCeti.Place (ZMod p) F // Q.degree = 1 } //
        ∀ i : Fin 3, rsEvalPlace (five_le_of_seven_lt hp7) (d : ZMod p) d.ne_zero i P ∈ U } : ℝ) ≤
      ((p : ℝ) + 1) / (ℓ : ℝ) ^ 3 + (8 + 2 * (ℓ : ℝ) ^ (-(3 : ℤ))) * Real.sqrt p := by
  intro F
  let Ω := AlgebraicClosure F
  let Z := A ⊔ B
  have hF_ff : TauCeti.IsFunctionField (ZMod p) F := HyperellipticField.isFunctionField
  have _ := hcovA.finiteDimensional; have _ := hcovA.isGalois
  have _ := hcovB.finiteDimensional; have _ := hcovB.isGalois
  have _ : FiniteDimensional F ↥Z := compositum_finiteDimensional A B
  have _ : IsGalois F ↥Z := compositum_isGalois A B
  rw [TauCeti.isIntegrallyClosedIn_iff_forall_isAlgebraic] at hZ_ic
  push Not at hZ_ic
  obtain ⟨α, hα_alg, hα_nmem⟩ := hZ_ic
  let q_poly := minpoly (ZMod p) (α : Ω)
  have hα_algΩ : IsAlgebraic (ZMod p) (α : Ω) :=
    hα_alg.algHom (IsScalarTower.toAlgHom (ZMod p) ↥Z Ω)
  have hq_irred := minpoly.irreducible hα_algΩ.isIntegral
  have hq_mon := minpoly.monic hα_algΩ.isIntegral
  have hq_deg_gt1 : 1 < q_poly.natDegree := by
    by_contra hle
    have hpos : 0 < q_poly.natDegree := minpoly.natDegree_pos hα_algΩ.isIntegral
    have hd1 : q_poly.natDegree = 1 := by omega
    have hc1 : q_poly.coeff 1 = 1 := by
      have := hq_mon.leadingCoeff; rwa [Polynomial.leadingCoeff, hd1] at this
    have haev := minpoly.aeval (ZMod p) (α : Ω)
    have hqX : q_poly = Polynomial.X + Polynomial.C (q_poly.coeff 0) := by
      ext i; rcases i with _ | _ | i <;> simp [hc1, Polynomial.coeff_eq_zero_of_natDegree_lt, hd1]
    change Polynomial.aeval (α : Ω) q_poly = 0 at haev
    rw [hqX, map_add, Polynomial.aeval_X, Polynomial.aeval_C, add_eq_zero_iff_eq_neg] at haev
    apply hα_nmem (-q_poly.coeff 0)
    apply Subtype.ext
    exact (IsScalarTower.algebraMap_apply (ZMod p) ↥Z Ω (-q_poly.coeff 0)).trans
      (by rw [map_neg]; exact haev.symm)
  let M : IntermediateField F Ω := IntermediateField.adjoin F {(α : Ω)}
  have hM_le_Z : M ≤ Z := IntermediateField.adjoin_le_iff.mpr fun x hx ↦ by
    obtain rfl := Set.mem_singleton_iff.mp hx; exact α.2
  have hrank_M : Module.finrank F ↥M = q_poly.natDegree := by
    rw [IntermediateField.adjoin.finrank hα_algΩ.isIntegral.tower_top,
      minpoly_natDegree_eq_of_isIntegrallyClosedIn hexF hq_irred hq_mon (minpoly.aeval (ZMod p) (α : Ω))]
  have hmin_A : (minpoly ↥A (α : Ω)).natDegree = q_poly.natDegree :=
    minpoly_natDegree_eq_of_isIntegrallyClosedIn hcovA.isIntegrallyClosed_cover hq_irred hq_mon
      (minpoly.aeval (ZMod p) (α : Ω))
  let _ : Algebra ↥A ↥(A ⊔ M) := (IntermediateField.inclusion (le_sup_left : A ≤ A ⊔ M)).toAlgebra
  have _ : IsScalarTower F ↥A ↥(A ⊔ M) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let S_AM : IntermediateField ↥A Ω := IntermediateField.adjoin ↥A {(α : Ω)}
  have hAM_eq : A ⊔ M = S_AM.restrictScalars F :=
    (IntermediateField.restrictScalars_adjoin_eq_sup F A ({(α : Ω)} : Set Ω)).symm
  let eS_AM : ↥S_AM ≃ₗ[↥A] ↥(A ⊔ M) :=
    { toFun := fun x ↦ ⟨x.1, by rw [hAM_eq]; exact (x.2 : (x : Ω) ∈ S_AM.restrictScalars F)⟩
      invFun := fun x ↦ ⟨x.1, show (x : Ω) ∈ S_AM.restrictScalars F by rw [← hAM_eq]; exact x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have _ : Module.Finite ↥A ↥S_AM :=
    IntermediateField.adjoin.finiteDimensional hα_algΩ.isIntegral.tower_top
  have _ : Module.Finite ↥A ↥(A ⊔ M) := Module.Finite.equiv eS_AM
  have _ : Module.Free ↥A ↥(A ⊔ M) := Module.Free.of_divisionRing ↥A ↥(A ⊔ M)
  have hrank_AM : Module.finrank F ↥(A ⊔ M) = ℓ ^ 2 * q_poly.natDegree := by
    have hS : Module.finrank ↥A ↥S_AM = q_poly.natDegree := by
      rw [IntermediateField.adjoin.finrank hα_algΩ.isIntegral.tower_top, hmin_A]
    rw [← Module.finrank_mul_finrank F ↥A ↥(A ⊔ M), hcardA, ← eS_AM.finrank_eq, hS]
  obtain ⟨hq_eq_ℓ, hAM_eq_Z⟩ :=
    intermediateField_sup_eq_of_finrank (sup_le le_sup_left hM_le_Z) hℓ hq_deg_gt1 hrank_AM hcardZ
  have hZ_diff : TauCeti.Divisor.different (ZMod p) ↥Z hF_ff = 0 :=
    compositum_different_eq_zero hcovA hcovB
  have hZ_ff : TauCeti.IsFunctionField (ZMod p) ↥Z := hF_ff.finite_extension
  by_cases hzero_places : cardDegOnePlaces (ZMod p) F = 0
  · have hle0 : Nat.card { P : { Q : TauCeti.Place (ZMod p) F // Q.degree = 1 } //
        ∀ i : Fin 3, rsEvalPlace (five_le_of_seven_lt hp7) (d : ZMod p) d.ne_zero i P ∈ U } ≤
        cardDegOnePlaces (ZMod p) F := by
      have _ : Finite { Q : TauCeti.Place (ZMod p) F // Q.degree = 1 } :=
        (finite_setOf_degree_eq_one (ZMod p) F hF_ff).to_subtype
      rw [cardDegOnePlaces_def]
      exact Nat.card_le_card_of_injective _ Subtype.val_injective
    rw [hzero_places, Nat.le_zero] at hle0
    rw [hle0, Nat.cast_zero]; positivity
  · exact rs_threefold_htau_contra hp7 d hℓ hℓ_odd U hcardU h2 h3
      hcovA hcovB eA eB heA heB hcardB hgenusF
      (rs_case2b_exists_gal_hom hℓ.ne_zero A B hcovA hcovB hcardA hcardZ eZ_prod
        hF_ff hZ_ff hZ_diff hzero_places α (hrank_M.trans hq_eq_ℓ) hAM_eq_Z
        fun Q hQ1 ↦ rs_case2b_frob_alpha hF_ff hZ_ff hZ_diff hα_alg hα_nmem Q hQ1)

/-- Split out Case 1 / Case 2a / Case 2b over `A, B : IntermediateField F Ω` to keep the
elaboration context of `rs_threefold_cover_bound` free of auxiliary cover fields `X₀₁, X₂₀, X₂`. -/
private lemma rs_threefold_AB_bound
    (d : (ZMod p)ˣ) {ℓ : ℕ}
    (U : AddSubgroup (cmCurve.twistCurve (d : ZMod p)).toAffine.Point)
    [hell : (cmCurve.twistCurve (d : ZMod p)).IsElliptic]
    [Fact (Irreducible (twistCurvePoly (ZMod p)
      (rubinSilverbergCurve.g.map (Int.castRingHom (ZMod p))) (d : ZMod p)))]
    (A B : IntermediateField (HyperellipticField (ZMod p)
      (rubinSilverbergCurve.g.map (Int.castRingHom (ZMod p))) (d : ZMod p))
      (AlgebraicClosure (HyperellipticField (ZMod p)
        (rubinSilverbergCurve.g.map (Int.castRingHom (ZMod p))) (d : ZMod p))))
    (hcovA : IsUnramifiedAbelianCover (ZMod p) (HyperellipticField (ZMod p)
      (rubinSilverbergCurve.g.map (Int.castRingHom (ZMod p))) (d : ZMod p)) ↥A)
    (hcovB : IsUnramifiedAbelianCover (ZMod p) (HyperellipticField (ZMod p)
      (rubinSilverbergCurve.g.map (Int.castRingHom (ZMod p))) (d : ZMod p)) ↥B)
    (eA : Gal(↥A/HyperellipticField (ZMod p)
      (rubinSilverbergCurve.g.map (Int.castRingHom (ZMod p))) (d : ZMod p)) ≃*
      Multiplicative (((cmCurve.twistCurve (d : ZMod p)).toAffine.Point ⧸ U) ×
        ((cmCurve.twistCurve (d : ZMod p)).toAffine.Point ⧸ U)))
    (eB : Gal(↥B/HyperellipticField (ZMod p)
      (rubinSilverbergCurve.g.map (Int.castRingHom (ZMod p))) (d : ZMod p)) ≃*
      Multiplicative ((cmCurve.twistCurve (d : ZMod p)).toAffine.Point ⧸ U))
    (heA : ∀ P : { Q : TauCeti.Place (ZMod p) (HyperellipticField (ZMod p)
        (rubinSilverbergCurve.g.map (Int.castRingHom (ZMod p))) (d : ZMod p)) // Q.degree = 1 },
      eA (hcovA.placeFrob P.1) = Multiplicative.ofAdd
        (QuotientAddGroup.mk (rsEvalPlace (five_le_of_seven_lt hp7) (d : ZMod p) d.ne_zero 0 P),
         QuotientAddGroup.mk (rsEvalPlace (five_le_of_seven_lt hp7) (d : ZMod p) d.ne_zero 1 P)))
    (heB : ∀ P : { Q : TauCeti.Place (ZMod p) (HyperellipticField (ZMod p)
        (rubinSilverbergCurve.g.map (Int.castRingHom (ZMod p))) (d : ZMod p)) // Q.degree = 1 },
      eB (hcovB.placeFrob P.1) = Multiplicative.ofAdd
        (QuotientAddGroup.mk (rsEvalPlace (five_le_of_seven_lt hp7) (d : ZMod p) d.ne_zero 2 P)))
    (hℓ : ℓ.Prime) (hℓ_odd : 2 < ℓ)
    (hcardU : Nat.card ((cmCurve.twistCurve (d : ZMod p)).toAffine.Point ⧸ U) = ℓ)
    (h2 : (2 : ZMod p) ≠ 0) (h3 : (3 : ZMod p) ≠ 0)
    (hcardA : Module.finrank (HyperellipticField (ZMod p)
      (rubinSilverbergCurve.g.map (Int.castRingHom (ZMod p))) (d : ZMod p)) ↥A = ℓ ^ 2)
    (hcardB : Module.finrank (HyperellipticField (ZMod p)
      (rubinSilverbergCurve.g.map (Int.castRingHom (ZMod p))) (d : ZMod p)) ↥B = ℓ) :
    let F := HyperellipticField (ZMod p)
      (rubinSilverbergCurve.g.map (Int.castRingHom (ZMod p))) (d : ZMod p)
    (Nat.card { P : { Q : TauCeti.Place (ZMod p) F // Q.degree = 1 } //
        ∀ i : Fin 3, rsEvalPlace (five_le_of_seven_lt hp7) (d : ZMod p) d.ne_zero i P ∈ U } : ℝ) ≤
      ((p : ℝ) + 1) / (ℓ : ℝ) ^ 3 + (8 + 2 * (ℓ : ℝ) ^ (-(3 : ℤ))) * Real.sqrt p := by
  intro F
  let gK := rubinSilverbergCurve.g.map (Int.castRingHom (ZMod p))
  have hF_ff : TauCeti.IsFunctionField (ZMod p) F := HyperellipticField.isFunctionField
  have hg_sq : Squarefree gK := by
    dsimp only [gK]; rw [rubinSilverbergCurve_g]; exact squarefree_rubinSilverbergG_map h2 h3
  have hg_deg : gK.natDegree = 12 := by
    dsimp only [gK]; rw [rubinSilverbergCurve_g, rubinSilverbergG_map_natDegree h2 h3]
  have hexF : IsIntegrallyClosedIn (ZMod p) F :=
    HyperellipticField.isIntegrallyClosedIn h2 hg_sq (by rw [hg_deg]; decide) d.ne_zero
  have hgenusF : TauCeti.genus (ZMod p) F = 5 := by
    dsimp only [F]
    rw [HyperellipticField.genus_eq h2 hg_sq (by rw [hg_deg]; decide) d.ne_zero, hg_deg]
  have hweilF := Kummer.hasse_weil_bound hF_ff hexF
  rw [hgenusF, Nat.card_zmod] at hweilF
  have hdeg1_le : (cardDegOnePlaces (ZMod p) F : ℝ) ≤ (p : ℝ) + 1 + 10 * Real.sqrt p := by
    rw [Nat.cast_ofNat] at hweilF; linarith [(abs_sub_le_iff.mp hweilF).1]
  have _ := hcovA.finiteDimensional; have _ := hcovA.isGalois
  have _ := hcovB.finiteDimensional; have _ := hcovB.isGalois
  by_cases hinf : A ⊓ B = ⊥
  · let Z := A ⊔ B
    have _ : FiniteDimensional F ↥Z := compositum_finiteDimensional A B
    have _ : IsGalois F ↥Z := compositum_isGalois A B
    have hld_AB : A.LinearDisjoint B := IntermediateField.LinearDisjoint.of_inf_eq_bot hinf
    have hcardZ : Module.finrank F ↥Z = ℓ ^ 3 := by rw [hld_AB.finrank_sup, hcardA, hcardB]; ring
    let eZ_prod := compositumGaloisEquivProd A B hld_AB
    by_cases hZ_ic : IsIntegrallyClosedIn (ZMod p) ↥Z
    · exact rs_threefold_case1 hp7 d U A B hcovA hcovB eA eB heA heB
        hld_AB hcardZ hZ_ic hgenusF hdeg1_le
    · exact rs_threefold_case2b hp7 d U A B hcovA hcovB eA eB heA heB
        hℓ hℓ_odd hcardU h2 h3 hcardA hcardB hexF hcardZ eZ_prod hZ_ic hgenusF
  · have hB_le_A : B ≤ A := intermediateField_le_of_inf_ne_bot_prime hinf hℓ hcardB
    let _ : Algebra ↥B ↥A := (IntermediateField.inclusion hB_le_A).toAlgebra
    have _ : IsScalarTower F ↥B ↥A := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have _ : IsScalarTower (ZMod p) ↥B ↥A := intermediateField_zmod_scalarTower
    refine rs_threefold_htau_contra hp7 d hℓ hℓ_odd U hcardU h2 h3
      hcovA hcovB eA eB heA heB hcardB hgenusF ⟨AlgEquiv.restrictNormalHom ↥B, 1, fun P ↦ ?_⟩
    rw [mul_one]
    exact (lemma_A_6_i (M := ↥B) hcovA P.1).symm

/-- **Three-fold unramified abelian cover / `rsTau` bound**:
Given an odd prime `ℓ ∣ #G` (`p > 7`, `p % 4 = 1`, `ℓ ≠ p`) and a subgroup `U ≤ G` with
`Nat.card (G ⧸ U) = ℓ`, the number of degree-1 places `P` of `𝔽_p(C_d)` where all three
`evalPlace (rsMorphism i) P` lie in `U` is at most `(p + 1) / ℓ³ + (8 + 2 ℓ⁻³) √p`. -/
theorem rs_threefold_cover_bound
    (hp4 : p % 4 = 1) (d : (ZMod p)ˣ)
    {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓ_odd : 2 < ℓ) (hℓp : ℓ ≠ p)
    (U : AddSubgroup (cmCurve.twistCurve (d : ZMod p)).toAffine.Point)
    (hcardU : Nat.card ((cmCurve.twistCurve (d : ZMod p)).toAffine.Point ⧸ U) = ℓ) :
    let _hp2 : p ≠ 2 := by omega
    let h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod (by omega)
    let h3 : (3 : ZMod p) ≠ 0 := zmod_three_ne_zero (by omega)
    let _ : (cmCurve.twistCurve (d : ZMod p)).IsElliptic := cmCurve_twist_isElliptic h2 d.ne_zero
    let gK := rubinSilverbergCurve.g.map (Int.castRingHom (ZMod p))
    let _ : Fact (Irreducible (twistCurvePoly (ZMod p) gK (d : ZMod p))) :=
      ⟨irreducible_twistCurvePoly_rubinSilverberg h2 h3 d.ne_zero⟩
    let F := HyperellipticField (ZMod p) gK (d : ZMod p)
    let evalP (i : Fin 3) (P : { Q : TauCeti.Place (ZMod p) F // Q.degree = 1 }) :=
      evalPlace (rsMorphism i) (ZMod p) (d : ZMod p)
        (rsMorphism_hasGoodReductionAt i hp_fact.out (by omega)).xDenK_ne_zero_zmod
        (rsMorphism_hasGoodReductionAt i hp_fact.out (by omega)).rDenK_ne_zero_zmod
        ((rsMorphism i).twistXRat_ne_C_of_xRat_ne_C d.ne_zero
          (rsMorphism_hasGoodReductionAt i hp_fact.out (by omega)).xRat_ne_C_zmod) P
    (Nat.card { P : { Q : TauCeti.Place (ZMod p) F // Q.degree = 1 } //
        ∀ i : Fin 3, evalP i P ∈ U } : ℝ) ≤
      ((p : ℝ) + 1) / (ℓ : ℝ) ^ 3 + (8 + 2 * (ℓ : ℝ) ^ (-(3 : ℤ))) * Real.sqrt p := by
  intro _hp2 h2 h3 hell gK _ F evalP
  let W := (cmCurve.twistCurve (d : ZMod p)).toAffine
  have _ : W.IsElliptic := hell
  have hp5 : 5 ≤ p := by omega
  have hcop : Nat.Coprime (Nat.card (W.Point ⧸ U)) (p * 4) := by
    rw [hcardU]
    refine hℓ.coprime_iff_not_dvd.mpr fun hdvd ↦ ?_
    rcases hℓ.dvd_mul.mp hdvd with hp_d | h4_d
    · exact hℓp ((Nat.dvd_prime hp_fact.out).mp hp_d |>.resolve_left hℓ.ne_one)
    · have : ℓ ∣ 2 ^ 2 := by simpa using h4_d
      have h2eq := (Nat.dvd_prime Nat.prime_two).mp (hℓ.dvd_of_dvd_pow this) |>.resolve_left hℓ.ne_one
      omega
  obtain ⟨X₀₁, _, _, _, _, hcov₀₁, e₀₁, he₀₁⟩ := rs_lemma_4_2 hp5 d.ne_zero U hcop 0 1 (by decide)
  obtain ⟨X₂₀, _, _, _, _, hcov₂₀, e₂₀, he₂₀⟩ := rs_lemma_4_2 hp5 d.ne_zero U hcop 2 0 (by decide)
  have _ := hcov₀₁.finiteDimensional; have _ := hcov₀₁.isGalois
  have _ := hcov₂₀.finiteDimensional; have _ := hcov₂₀.isGalois
  let proj₁ : Gal(X₂₀/F) →* Multiplicative (W.Point ⧸ U) :=
    { toFun := fun σ ↦ Multiplicative.ofAdd (Multiplicative.toAdd (e₂₀ σ)).1
      map_one' := by rw [map_one, toAdd_one, Prod.fst_zero, ofAdd_zero]
      map_mul' := fun σ₁ σ₂ ↦ by rw [map_mul, toAdd_mul, Prod.fst_add, ofAdd_add] }
  have hproj₁_surj : Function.Surjective proj₁ := fun y ↦
    ⟨e₂₀.symm (Multiplicative.ofAdd (Multiplicative.toAdd y, 0)), by
      change Multiplicative.ofAdd (Multiplicative.toAdd (e₂₀ (e₂₀.symm
        (Multiplicative.ofAdd (Multiplicative.toAdd y, 0))))).1 = y
      rw [e₂₀.apply_symm_apply, toAdd_ofAdd, ofAdd_toAdd]⟩
  let H_snd := proj₁.ker
  let X₂ := IntermediateField.fixedField H_snd
  have hcov₂ := fixedField_isUnramifiedAbelianCover hcov₂₀ H_snd
  have _ := hcov₂.finiteDimensional; have _ := hcov₂.isGalois
  have _ : H_snd.Normal := ⟨fun n hn g ↦ by rw [hcov₂₀.comm g n, mul_assoc, mul_inv_cancel, mul_one]; exact hn⟩
  let qEquiv := QuotientGroup.quotientKerEquivOfSurjective proj₁ hproj₁_surj
  let e₂ : Gal(X₂/F) ≃* Multiplicative (W.Point ⧸ U) :=
    (IsGalois.normalAutEquivQuotient H_snd).symm.trans qEquiv
  have he₂ : ∀ P : { Q : TauCeti.Place (ZMod p) F // Q.degree = 1 },
      e₂ (hcov₂.placeFrob P.1) = Multiplicative.ofAdd (QuotientAddGroup.mk (evalP 2 P)) := fun P ↦ by
    change qEquiv ((IsGalois.normalAutEquivQuotient H_snd).symm (hcov₂.placeFrob P.1)) = _
    rw [← lemma_A_6_i_fixedField hcov₂₀ H_snd P.1, MulEquiv.symm_apply_apply]
    change Multiplicative.ofAdd (Multiplicative.toAdd (e₂₀ (hcov₂₀.placeFrob P.1))).1 = _
    rw [he₂₀ P]; rfl
  let Ω := AlgebraicClosure F
  let i₁ : X₀₁ →ₐ[F] Ω := IsAlgClosed.lift
  let i₂ : X₂ →ₐ[F] Ω := IsAlgClosed.lift
  let A : IntermediateField F Ω := i₁.fieldRange
  let B : IntermediateField F Ω := i₂.fieldRange
  let eA_iso : X₀₁ ≃ₐ[F] ↥A := AlgEquiv.ofInjectiveField i₁
  let eB_iso : X₂ ≃ₐ[F] ↥B := AlgEquiv.ofInjectiveField i₂
  have hcovA := hcov₀₁.of_algEquiv eA_iso
  have hcovB := hcov₂.of_algEquiv eB_iso
  have _ := hcovA.finiteDimensional; have _ := hcovA.isGalois
  have _ := hcovB.finiteDimensional; have _ := hcovB.isGalois
  let eA : Gal(↥A/F) ≃* Multiplicative ((W.Point ⧸ U) × (W.Point ⧸ U)) :=
    eA_iso.autCongr.symm.trans e₀₁
  let eB : Gal(↥B/F) ≃* Multiplicative (W.Point ⧸ U) :=
    eB_iso.autCongr.symm.trans e₂
  have heA : ∀ P : { Q : TauCeti.Place (ZMod p) F // Q.degree = 1 },
      eA (hcovA.placeFrob P.1) =
        Multiplicative.ofAdd (QuotientAddGroup.mk (evalP 0 P), QuotientAddGroup.mk (evalP 1 P)) := fun P ↦ by
    change e₀₁ (eA_iso.autCongr.symm (hcovA.placeFrob P.1)) = _
    rw [← placeFrob_autCongr hcov₀₁ eA_iso P.1, eA_iso.autCongr.symm_apply_apply]
    dsimp only [evalP, rsEvalPlace]
    exact he₀₁ P
  have heB : ∀ P : { Q : TauCeti.Place (ZMod p) F // Q.degree = 1 },
      eB (hcovB.placeFrob P.1) = Multiplicative.ofAdd (QuotientAddGroup.mk (evalP 2 P)) := fun P ↦ by
    change e₂ (eB_iso.autCongr.symm (hcovB.placeFrob P.1)) = _
    rw [← placeFrob_autCongr hcov₂ eB_iso P.1, eB_iso.autCongr.symm_apply_apply]
    exact he₂ P
  have hcardA : Module.finrank F ↥A = ℓ ^ 2 := by
    rw [← IsGalois.card_aut_eq_finrank F ↥A,
      Nat.card_congr (eA.toEquiv.trans Multiplicative.toAdd), Nat.card_prod, hcardU, sq]
  have hcardB : Module.finrank F ↥B = ℓ := by
    rw [← IsGalois.card_aut_eq_finrank F ↥B,
      Nat.card_congr (eB.toEquiv.trans Multiplicative.toAdd), hcardU]
  exact rs_threefold_AB_bound hp7 d U A B hcovA hcovB eA eB heA heB
    hℓ hℓ_odd hcardU h2 h3 hcardA hcardB

end ThreeFoldParams

end ThreeFoldCover

/-! ## Section 3: Lemma 8.9 (cover bound + fibres Cauchy–Schwarz bound) -/

section Lemma89

/-- Finiteness of the `𝔽_p`-rational point group of the CM twist curve `E_d`. -/
theorem rs_finite_twistPoint
    {p : ℕ} [Fact p.Prime] (d : (ZMod p)ˣ) :
    Finite (cmCurve.twistCurve (d : ZMod p)).toAffine.Point :=
  finite_point_of_finite _

private noncomputable abbrev rsEvalPt
    {p : ℕ} [hp_fact : Fact p.Prime] (hp5 : 5 ≤ p) (d : (ZMod p)ˣ) (i : Fin 3)
    (pt : HyperellipticAffinePoint (rubinSilverbergCurve.g.map (Int.castRingHom (ZMod p))) (d : ZMod p)) :
    (cmCurve.twistCurve (d : ZMod p)).toAffine.Point :=
  evalPointZMod (rsMorphism i) (rsMorphism_hasGoodReductionAt i hp_fact.out (by omega)) d.ne_zero pt

private noncomputable abbrev rsBadSpanSet
    {p : ℕ} [hp_fact : Fact p.Prime] (hp5 : 5 ≤ p) (d : (ZMod p)ˣ)
    {q : ℕ} (hq : q.Prime) : Finset (ZMod p) :=
  let _ : (cmCurve.twistCurve (d : ZMod p)).IsElliptic :=
    cmCurve_twist_isElliptic (two_ne_zero_zmod (by omega)) d.ne_zero
  let G := (cmCurve.twistCurve (d : ZMod p)).toAffine.Point
  let gK := rubinSilverbergCurve.g.map (Int.castRingHom (ZMod p))
  (goodTSet gK (d : ZMod p)).filter fun t ↦
    ¬ ∃ ht : t ∈ goodTSet gK (d : ZMod p),
      haveI : Fact q.Prime := ⟨hq⟩
      Submodule.span (ZMod q)
        ({ellMulQuotMk G q (rsEvalPt hp5 d 0 (chosenPoint gK (d : ZMod p) ht)),
          ellMulQuotMk G q (rsEvalPt hp5 d 1 (chosenPoint gK (d : ZMod p) ht)),
          ellMulQuotMk G q (rsEvalPt hp5 d 2 (chosenPoint gK (d : ZMod p) ht))} : Set (ellMulQuot G q)) = ⊤

private noncomputable def rs_hyperplaneFunctional (q : ℕ) :
    Option (ZMod q) → (ZMod q × ZMod q) →ₗ[ZMod q] ZMod q
  | none => LinearMap.snd (ZMod q) (ZMod q) (ZMod q)
  | some c => LinearMap.fst (ZMod q) (ZMod q) (ZMod q) + c • LinearMap.snd (ZMod q) (ZMod q) (ZMod q)

private lemma rs_hyperplaneFunctional_surjective (q : ℕ) (j : Option (ZMod q)) :
    Function.Surjective (rs_hyperplaneFunctional q j) := by
  intro z
  cases j with
  | none => exact ⟨(0, z), rfl⟩
  | some c => exact ⟨(z, 0), by simp [rs_hyperplaneFunctional]⟩

section NonSpanningHyperplane

variable {q : ℕ} [Fact q.Prime] {V : Type*} [AddCommGroup V] [Module (ZMod q) V]
  (φV : V ≃ₗ[ZMod q] ZMod q × ZMod q)
  (v : Fin 3 → V) (hnsp : Submodule.span (ZMod q) {v 0, v 1, v 2} ≠ ⊤)
include φV hnsp

private lemma rs_non_spanning_exists_hyperplane :
    ∃ j : Option (ZMod q), ∀ i : Fin 3, rs_hyperplaneFunctional q j (φV (v i)) = 0 := by
  let w : Fin 3 → ZMod q × ZMod q := fun i ↦ φV (v i)
  have hw_nsp : Submodule.span (ZMod q) {w 0, w 1, w 2} ≠ ⊤ := fun htop ↦ hnsp <| eq_top_iff.mpr fun x _ ↦ by
    have him := Submodule.mem_map_of_mem (f := φV.symm.toLinearMap) (htop ▸ Submodule.mem_top : φV x ∈ _)
    rw [LinearEquiv.coe_toLinearMap, φV.symm_apply_apply, Submodule.map_span] at him
    simpa [Set.image_insert_eq, Set.image_singleton, w] using him
  by_cases hsnd : ∀ i : Fin 3, (w i).2 = 0
  · exact ⟨none, fun i ↦ hsnd i⟩
  · push Not at hsnd
    obtain ⟨k, hk⟩ := hsnd
    let c : ZMod q := -(w k).1 / (w k).2
    refine ⟨some c, fun i ↦ ?_⟩
    have hdet : (w k).1 * (w i).2 - (w k).2 * (w i).1 = 0 := by
      by_contra hnz
      apply hw_nsp
      rw [eq_top_iff]
      intro z _
      let det := (w k).1 * (w i).2 - (w k).2 * (w i).1
      let α : ZMod q := det⁻¹ * ((w i).2 * z.1 - (w i).1 * z.2)
      let β : ZMod q := det⁻¹ * (-(w k).2 * z.1 + (w k).1 * z.2)
      have hz_eq : α • w k + β • w i = z := by
        have hinv : det * det⁻¹ = 1 := mul_inv_cancel₀ hnz
        ext1
        · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, α, β]; linear_combination z.1 * hinv
        · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, α, β]; linear_combination z.2 * hinv
      rw [← hz_eq]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ α (Submodule.subset_span (by fin_cases k <;> simp)))
        (Submodule.smul_mem _ β (Submodule.subset_span (by fin_cases i <;> simp)))
    change (w i).1 + c * (w i).2 = 0
    dsimp only [c]; field_simp [hk]; linear_combination -hdet

private lemma rs_non_spanning_exists_collinear :
    ∃ (u : V) (lam : Fin 3 → ZMod q), ∀ i : Fin 3, v i = lam i • u := by
  obtain ⟨j, hj⟩ := rs_non_spanning_exists_hyperplane φV v hnsp
  cases j with
  | none =>
    refine ⟨φV.symm (1, 0), fun i ↦ (φV (v i)).1, fun i ↦ φV.injective ?_⟩
    rw [map_smul, φV.apply_symm_apply]; ext1 <;> [simp; exact (hj i).trans (by simp)]
  | some c =>
    refine ⟨φV.symm (-c, 1), fun i ↦ (φV (v i)).2, fun i ↦ φV.injective ?_⟩
    rw [map_smul, φV.apply_symm_apply]; ext1
    · have h0 : (φV (v i)).1 + c * (φV (v i)).2 = 0 := hj i
      simp only [Prod.smul_fst, smul_eq_mul]; linear_combination h0
    · simp

end NonSpanningHyperplane

private lemma rs_sum_fin_real (m : ℕ) :
    ∑ x : Fin m, (x : ℝ) = (m : ℝ) * ((m : ℝ) - 1) / 2 := by
  induction m with
  | zero => simp
  | succ m ih => rw [Fin.sum_univ_castSucc]; simp [ih]; ring

private lemma rs_sum_sq_fin_real (m : ℕ) :
    ∑ x : Fin m, (x : ℝ) ^ 2 = ((m : ℝ) - 1) * (m : ℝ) * (2 * (m : ℝ) - 1) / 6 := by
  induction m with
  | zero => simp
  | succ m ih => rw [Fin.sum_univ_castSucc]; simp [ih]; ring

private lemma rs_sum_diff_sq_fin_real (m : ℕ) :
    ∑ x : Fin m, ∑ y : Fin m, ((x : ℝ) - (y : ℝ)) ^ 2 =
      (m : ℝ) ^ 2 * ((m : ℝ) ^ 2 - 1) / 6 := by
  have hlin : ∑ x : Fin m, ∑ y : Fin m, ((x : ℝ) - (y : ℝ)) ^ 2 =
      ∑ x : Fin m, ((m : ℝ) * (x : ℝ) ^ 2 - 2 * (x : ℝ) * ∑ y : Fin m, (y : ℝ) +
        ∑ y : Fin m, (y : ℝ) ^ 2) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_fin, nsmul_eq_mul, mul_assoc, ← Finset.mul_sum]
  rw [hlin, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum,
    rs_sum_fin_real m, rs_sum_sq_fin_real m]
  ring

private lemma rs_second_moment_fin3_real (m : ℕ) :
    ∑ a : Fin 3 → Fin m, ∑ b : Fin 3 → Fin m, ∑ i : Fin 3, ((a i : ℝ) - (b i : ℝ)) ^ 2 =
      (m : ℝ) ^ 6 * ((m : ℝ) ^ 2 - 1) / 2 := by
  have hterm (i : Fin 3) :
      ∑ a : Fin 3 → Fin m, ∑ b : Fin 3 → Fin m, ((a i : ℝ) - (b i : ℝ)) ^ 2 =
        (m : ℝ) ^ 4 * ((m : ℝ) ^ 2 * ((m : ℝ) ^ 2 - 1) / 6) := by
    let e := Fin.insertNthEquiv (fun _ : Fin 3 ↦ Fin m) i
    rw [← Equiv.sum_comp e, Finset.sum_congr rfl fun a _ ↦ (Equiv.sum_comp e _).symm]
    simp only [e, Fin.insertNthEquiv_apply, Fin.insertNth_apply_same, Fintype.sum_prod_type,
      Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum]
    rw [rs_sum_diff_sq_fin_real m]; push_cast; ring
  have hswap :
      ∑ a : Fin 3 → Fin m, ∑ b : Fin 3 → Fin m, ∑ i : Fin 3, ((a i : ℝ) - (b i : ℝ)) ^ 2 =
        ∑ i : Fin 3, ∑ a : Fin 3 → Fin m, ∑ b : Fin 3 → Fin m, ((a i : ℝ) - (b i : ℝ)) ^ 2 := by
    have hcomm : ∀ a : Fin 3 → Fin m,
        (∑ b : Fin 3 → Fin m, ∑ i : Fin 3, ((a i : ℝ) - (b i : ℝ)) ^ 2) =
          ∑ i : Fin 3, ∑ b : Fin 3 → Fin m, ((a i : ℝ) - (b i : ℝ)) ^ 2 :=
      fun _ ↦ Finset.sum_comm
    simp_rw [hcomm]
    exact Finset.sum_comm
  rw [hswap]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

private lemma rs_chosenPoint_inv_eval
    {p : ℕ} [hp_fact : Fact p.Prime] (hp5 : 5 ≤ p) (d : (ZMod p)ˣ)
    {t : ZMod p} (ht : t ∈ goodTSet (rubinSilverbergCurve.g.map (Int.castRingHom (ZMod p))) (d : ZMod p)) :
    let gK := rubinSilverbergCurve.g.map (Int.castRingHom (ZMod p))
    let pt := chosenPoint gK (d : ZMod p) ht
    pt ≠ pt.inv ∧ (∀ i : Fin 3, rsEvalPt hp5 d i pt.inv = -(rsEvalPt hp5 d i pt)) := by
  intro gK pt
  refine ⟨fun heq ↦ ?_, fun i ↦ evalPointZMod_inv _ _ _ _⟩
  have hw_eq : pt.w = pt.inv.w := congrArg HyperellipticAffinePoint.w heq
  have h2w : (2 : ZMod p) * pt.w = 0 := by
    have : pt.inv.w = -pt.w := rfl; rw [this] at hw_eq; linear_combination hw_eq
  rcases mul_eq_zero.mp h2w with h20 | hw0
  · exact two_ne_zero_zmod (by omega) h20
  · exact chosenW_ne_zero gK (d : ZMod p) ht hw0

private lemma rs_two_mul_card_le_sum_fibres
    {p : ℕ} [hp_fact : Fact p.Prime] (hp5 : 5 ≤ p) (d : (ZMod p)ˣ)
    [Fact (Irreducible (twistCurvePoly (ZMod p)
      (rubinSilverbergCurve.g.map (Int.castRingHom (ZMod p))) (d : ZMod p)))]
    {hg_sq : Squarefree (rubinSilverbergCurve.g.map (Int.castRingHom (ZMod p)))}
    {hg_deg : 0 < (rubinSilverbergCurve.g.map (Int.castRingHom (ZMod p))).natDegree}
    {S : Finset (ZMod p)}
    (hS : S ⊆ goodTSet (rubinSilverbergCurve.g.map (Int.castRingHom (ZMod p))) (d : ZMod p))
    {ι : Type*} [Fintype ι]
    (P_mem : ι → { Q : TauCeti.Place (ZMod p) (HyperellipticField (ZMod p)
      (rubinSilverbergCurve.g.map (Int.castRingHom (ZMod p))) (d : ZMod p)) // Q.degree = 1 } → Prop)
    (hcov : ∀ (t : S) (b : Bool),
      let h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod (by omega)
      let pt := chosenPoint (rubinSilverbergCurve.g.map (Int.castRingHom (ZMod p))) (d : ZMod p) (hS t.2)
      ∃ j : ι, P_mem j (placeOfAffinePoint h2 rubinSilverbergCurve hg_sq hg_deg d.ne_zero
        (if b then pt else pt.inv))) :
    2 * S.card ≤ ∑ j : ι, Nat.card { P // P_mem j P } := by
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod (by omega)
  let gK := rubinSilverbergCurve.g.map (Int.castRingHom (ZMod p))
  let F := HyperellipticField (ZMod p) gK (d : ZMod p)
  have _ : Finite { Q : TauCeti.Place (ZMod p) F // Q.degree = 1 } :=
    (finite_setOf_degree_eq_one (ZMod p) F HyperellipticField.isFunctionField).to_subtype
  let mapPt : S × Bool → { Q : TauCeti.Place (ZMod p) F // Q.degree = 1 } := fun ⟨t, b⟩ ↦
    let pt := chosenPoint gK (d : ZMod p) (hS t.2)
    placeOfAffinePoint h2 rubinSilverbergCurve hg_sq hg_deg d.ne_zero (if b then pt else pt.inv)
  have hmap_inj : Function.Injective mapPt := by
    rintro ⟨⟨t₁, ht₁⟩, b₁⟩ ⟨⟨t₂, ht₂⟩, b₂⟩ heq
    have hpt_eq := placeOfAffinePoint_injective h2 rubinSilverbergCurve hg_sq hg_deg d.ne_zero
      (congrArg Subtype.val heq)
    have ht_eq : t₁ = t₂ := by
      have ht' := congrArg HyperellipticAffinePoint.t hpt_eq
      cases b₁ <;> cases b₂ <;> (
        change (chosenPoint gK (d : ZMod p) (hS ht₁)).t = (chosenPoint gK (d : ZMod p) (hS ht₂)).t at ht'
        rwa [chosenPoint_t, chosenPoint_t] at ht')
    subst ht_eq
    have hne_inv := (rs_chosenPoint_inv_eval hp5 d (hS ht₁)).1
    cases b₁ <;> cases b₂
    · rfl
    · exact False.elim (hne_inv hpt_eq.symm)
    · exact False.elim (hne_inv hpt_eq)
    · rfl
  let jOf : S × Bool → ι := fun ⟨t, b⟩ ↦ Classical.choose (hcov t b)
  have hcard_prod : 2 * S.card = (Finset.univ : Finset (S × Bool)).card := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_coe, Fintype.card_bool, mul_comm]
  rw [hcard_prod, Finset.card_eq_sum_card_fiberwise (f := jOf) (t := Finset.univ)
    fun _ _ ↦ Finset.mem_univ _]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  let f_j : { tb : S × Bool // tb ∈ (Finset.univ : Finset (S × Bool)).filter fun tb ↦ jOf tb = j } →
      { P // P_mem j P } := fun ⟨tb, htb⟩ ↦
    ⟨mapPt tb, (Finset.mem_filter.mp htb).2 ▸ Classical.choose_spec (hcov tb.1 tb.2)⟩
  have hf_j_inj : Function.Injective f_j := fun ⟨a, _⟩ ⟨b, _⟩ h ↦
    Subtype.ext (hmap_inj (congrArg Subtype.val h))
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  exact Nat.card_le_card_of_injective f_j hf_j_inj

section Lemma89PQ

variable {p : ℕ} [hp_fact : Fact p.Prime] (hp7 : 7 < p) (d : (ZMod p)ˣ) {q : ℕ}
  (hq_mem : q ∈
    let h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod (by omega)
    let _ : (cmCurve.twistCurve (d : ZMod p)).IsElliptic := cmCurve_twist_isElliptic h2 d.ne_zero
    let _ : Finite (cmCurve.twistCurve (d : ZMod p)).toAffine.Point := rs_finite_twistPoint d
    primeSetP2 (cmCurve.twistCurve (d : ZMod p)).toAffine.Point)

private lemma rs_primeSetP2_info :
    let h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod (by omega)
    let _ : (cmCurve.twistCurve (d : ZMod p)).IsElliptic := cmCurve_twist_isElliptic h2 d.ne_zero
    let G := (cmCurve.twistCurve (d : ZMod p)).toAffine.Point
    let _ : Finite G := rs_finite_twistPoint d
    q.Prime ∧ q ∣ Nat.card G ∧ q ^ 2 ∣ Nat.card G ∧ q ≠ p ∧
    (haveI : Fact q.Prime := ⟨(mem_primeSetP2_iff.mp hq_mem).1⟩
     Module.finrank (ZMod q) (ellMulQuot G q) = 2 ∧
     Nat.card (ellMulQuot G q) = q ^ 2 ∧
     Nat.card ((ellMulQuotMk G q).ker) * q ^ 2 = Nat.card G) := by
  intro h2 hell G hfinG
  obtain ⟨hq_prime, hq_dvd, hq_dim⟩ := mem_primeSetP2_iff.mp hq_mem
  have _ : Fact q.Prime := ⟨hq_prime⟩
  obtain ⟨n₁, n₂, hn₁, hdvd₁₂, ⟨e⟩⟩ :=
    elliptic_zmod_structure (by omega : 3 ≤ p) (cmCurve.twistCurve (d : ZMod p))
  have hq_n1 : q ∣ n₁ := by
    by_contra hndvd
    have h1 := (ellMulQuot_finrank_of_structure hn₁ hdvd₁₂ e hq_prime hq_dvd).1 hndvd
    rw [hq_dim] at h1; omega
  have hq2_dvd : q ^ 2 ∣ Nat.card G := by
    rw [Nat.card_congr e.toEquiv, Nat.card_prod, Nat.card_zmod, Nat.card_zmod, sq]
    exact mul_dvd_mul hq_n1 (dvd_trans hq_n1 hdvd₁₂)
  have hG_le : Nat.card G ≤ 2 * p + 1 := by
    have htrace := (cmCurve.twistCurve (d : ZMod p)).frobeniusTrace_sq_le_four_mul_card
    have hcard := (cmCurve.twistCurve (d : ZMod p)).frobeniusTrace_eq_card_point (F := ZMod p)
    rw [Nat.card_zmod] at htrace hcard
    zify; nlinarith
  have hq_lt_p : q < p := by
    have hq2_le : q ^ 2 ≤ Nat.card G := Nat.le_of_dvd Nat.card_pos hq2_dvd
    have hq2_lt_p2 : q ^ 2 < p ^ 2 := by nlinarith
    nlinarith
  have hcard_V : Nat.card (ellMulQuot G q) = q ^ 2 := by
    have _ : Finite (ellMulQuot G q) := inferInstance
    let _ := Fintype.ofFinite (ellMulQuot G q)
    have _ : Module.Finite (ZMod q) (ellMulQuot G q) := Module.Finite.of_finite
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod q) (V := ellMulQuot G q),
      hq_dim, ZMod.card]
  have hlagrange : Nat.card ((ellMulQuotMk G q).ker) * q ^ 2 = Nat.card G := by
    have h := (ellMulQuotMk G q).ker.card_mul_index
    rw [AddSubgroup.index_eq_card, Nat.card_congr
      (QuotientAddGroup.quotientKerEquivOfSurjective (ellMulQuotMk G q) (ellMulQuotMk_surjective G q)).toEquiv,
      hcard_V] at h
    exact h
  exact ⟨hq_prime, hq_dvd, hq2_dvd, hq_lt_p.ne, hq_dim, hcard_V, hlagrange⟩

private lemma rs_lemma_8_9_cover_bound (hq2 : 2 < q) (hp4 : p % 4 = 1) :
    let _ : Finite (cmCurve.twistCurve (d : ZMod p)).toAffine.Point := rs_finite_twistPoint d
    ((rsBadSpanSet (by omega) d (mem_primeSetP2_iff.mp hq_mem).1).card : ℝ) ≤
      ((p : ℝ) + 1) * ((q : ℝ) + 1) / (2 * (q : ℝ) ^ 3) +
        (4 + (q : ℝ) ^ (-(3 : ℤ))) * ((q : ℝ) + 1) * Real.sqrt p := by
  intro _
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod (by omega)
  have _ : (cmCurve.twistCurve (d : ZMod p)).IsElliptic := cmCurve_twist_isElliptic h2 d.ne_zero
  let G := (cmCurve.twistCurve (d : ZMod p)).toAffine.Point
  let gK := rubinSilverbergCurve.g.map (Int.castRingHom (ZMod p))
  obtain ⟨hq_prime, _, _, hqp, hq_dim, _, _⟩ := rs_primeSetP2_info hp7 d hq_mem
  let B_q := rsBadSpanSet (by omega) d hq_prime
  have _ : Fact q.Prime := ⟨hq_prime⟩
  have h3 : (3 : ZMod p) ≠ 0 := zmod_three_ne_zero (by omega)
  have _ : Finite (ellMulQuot G q) := inferInstance
  let _ := Fintype.ofFinite (ellMulQuot G q)
  have _ : Module.Finite (ZMod q) (ellMulQuot G q) := Module.Finite.of_finite
  let φV : ellMulQuot G q ≃ₗ[ZMod q] ZMod q × ZMod q :=
    LinearEquiv.ofFinrankEq (ellMulQuot G q) (ZMod q × ZMod q)
      (by rw [hq_dim, Module.finrank_prod, Module.finrank_self])
  let π : Option (ZMod q) → G →+ ZMod q := fun j ↦
    ((rs_hyperplaneFunctional q j).toAddMonoidHom.comp φV.toAddEquiv.toAddMonoidHom).comp
      (ellMulQuotMk G q)
  let U : Option (ZMod q) → AddSubgroup G := fun j ↦ (π j).ker
  have hcardU : ∀ j : Option (ZMod q), Nat.card (G ⧸ U j) = q := fun j ↦ by
    have hsurj : Function.Surjective (π j) :=
      (rs_hyperplaneFunctional_surjective q j).comp
        (φV.surjective.comp (QuotientAddGroup.mk'_surjective _))
    rw [Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective (π j) hsurj).toEquiv, Nat.card_zmod]
  have hg_sq : Squarefree gK := by
    dsimp only [gK]; rw [rubinSilverbergCurve_g]; exact squarefree_rubinSilverbergG_map h2 h3
  have hg_deg : 0 < gK.natDegree := by
    dsimp only [gK]; rw [rubinSilverbergCurve_g, rubinSilverbergG_map_natDegree h2 h3]; decide
  have _ : Fact (Irreducible (twistCurvePoly (ZMod p) gK (d : ZMod p))) :=
    ⟨irreducible_twistCurvePoly_rubinSilverberg h2 h3 d.ne_zero⟩
  have hpick_j : ∀ (t : ZMod p) (htB : t ∈ B_q), ∃ j : Option (ZMod q),
      ∀ i : Fin 3, rsEvalPt (by omega) d i (chosenPoint gK (d : ZMod p) (Finset.mem_filter.mp htB).1) ∈ U j := by
    intro t htB
    have ht := (Finset.mem_filter.mp htB).1
    have hnot := (Finset.mem_filter.mp htB).2
    exact rs_non_spanning_exists_hyperplane φV
      (fun i ↦ ellMulQuotMk G q (rsEvalPt (by omega) d i (chosenPoint gK (d : ZMod p) ht)))
      fun hspan ↦ hnot ⟨ht, hspan⟩
  have hsum_le :
      2 * B_q.card ≤ ∑ j : Option (ZMod q),
        Nat.card { P : { Q : TauCeti.Place (ZMod p) (HyperellipticField (ZMod p) gK (d : ZMod p)) //
          Q.degree = 1 } // ∀ i : Fin 3, rsEvalPlace (by omega) (d : ZMod p) d.ne_zero i P ∈ U j } := by
    refine rs_two_mul_card_le_sum_fibres (by omega) d (hg_sq := hg_sq) (hg_deg := hg_deg)
      (Finset.filter_subset _ _)
      (fun j P ↦ ∀ i : Fin 3, rsEvalPlace (by omega) (d : ZMod p) d.ne_zero i P ∈ U j) fun t b ↦ ?_
    obtain ⟨j, hj⟩ := hpick_j t.1 t.2
    refine ⟨j, fun i ↦ ?_⟩
    change rsEvalPt (by omega) d i _ ∈ U j
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [(rs_chosenPoint_inv_eval (by omega) d (Finset.mem_filter.mp t.2).1).2 i]
      exact (U j).neg_mem (hj i)
    · exact hj i
  have hcover_each : ∀ j : Option (ZMod q),
      (Nat.card { P : { Q : TauCeti.Place (ZMod p) (HyperellipticField (ZMod p) gK (d : ZMod p)) //
          Q.degree = 1 } //
        ∀ i : Fin 3, rsEvalPlace (by omega) (d : ZMod p) d.ne_zero i P ∈ U j } : ℝ) ≤
        ((p : ℝ) + 1) / (q : ℝ) ^ 3 + (8 + 2 * (q : ℝ) ^ (-(3 : ℤ))) * Real.sqrt p :=
    fun j ↦ rs_threefold_cover_bound hp7 hp4 d hq_prime hq2 hqp (U j) (hcardU j)
  have hsum_real : (2 : ℝ) * (B_q.card : ℝ) ≤
      ((q : ℝ) + 1) *
        (((p : ℝ) + 1) / (q : ℝ) ^ 3 + (8 + 2 * (q : ℝ) ^ (-(3 : ℤ))) * Real.sqrt p) := by
    calc (2 : ℝ) * (B_q.card : ℝ)
        ≤ ∑ j : Option (ZMod q), _ := by exact_mod_cast hsum_le
      _ ≤ ∑ _j : Option (ZMod q),
            (((p : ℝ) + 1) / (q : ℝ) ^ 3 + (8 + 2 * (q : ℝ) ^ (-(3 : ℤ))) * Real.sqrt p) :=
          Finset.sum_le_sum fun j _ ↦ hcover_each j
      _ = ((q : ℝ) + 1) *
            (((p : ℝ) + 1) / (q : ℝ) ^ 3 + (8 + 2 * (q : ℝ) ^ (-(3 : ℤ))) * Real.sqrt p) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_option, ZMod.card, nsmul_eq_mul]
          push_cast; ring
  have hdiv : (B_q.card : ℝ) ≤
      ((q : ℝ) + 1) * (((p : ℝ) + 1) / (q : ℝ) ^ 3 + (8 + 2 * (q : ℝ) ^ (-(3 : ℤ))) * Real.sqrt p) / 2 := by
    linarith
  exact hdiv.trans_eq (by ring)

private lemma rs_lemma_8_9_fibres_bound (hq2 : 2 < q) :
    let h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod (by omega)
    let _ : (cmCurve.twistCurve (d : ZMod p)).IsElliptic := cmCurve_twist_isElliptic h2 d.ne_zero
    let G := (cmCurve.twistCurve (d : ZMod p)).toAffine.Point
    let _ : Finite G := rs_finite_twistPoint d
    ((rsBadSpanSet (by omega) d (mem_primeSetP2_iff.mp hq_mem).1).card : ℝ) ≤
      4 * (q : ℝ) ^ (-(1 : ℝ) / 3) * (Nat.card G : ℝ) := by
  intro h2 hell G _
  let gK := rubinSilverbergCurve.g.map (Int.castRingHom (ZMod p))
  obtain ⟨hq_prime, _, _, _, hq_dim, _, hlagrange⟩ := rs_primeSetP2_info hp7 d hq_mem
  let B_q := rsBadSpanSet (by omega) d hq_prime
  have _ : Fact q.Prime := ⟨hq_prime⟩
  obtain ⟨m, hm2, hqm, hkappa⟩ := lemma_8_9_kappa_bound hq_prime hq2
  have h3 : (3 : ZMod p) ≠ 0 := zmod_three_ne_zero (by omega)
  have hg_sq : Squarefree gK := by
    dsimp only [gK]; rw [rubinSilverbergCurve_g]; exact squarefree_rubinSilverbergG_map h2 h3
  have hg_deg : 0 < gK.natDegree := by
    dsimp only [gK]; rw [rubinSilverbergCurve_g, rubinSilverbergG_map_natDegree h2 h3]; decide
  have _ : Fact (Irreducible (twistCurvePoly (ZMod p) gK (d : ZMod p))) :=
    ⟨irreducible_twistCurvePoly_rubinSilverberg h2 h3 d.ne_zero⟩
  let F := HyperellipticField (ZMod p) gK (d : ZMod p)
  have _ : Finite (ellMulQuot G q) := inferInstance
  let _ := Fintype.ofFinite (ellMulQuot G q)
  have _ : Module.Finite (ZMod q) (ellMulQuot G q) := Module.Finite.of_finite
  let φV : ellMulQuot G q ≃ₗ[ZMod q] ZMod q × ZMod q :=
    LinearEquiv.ofFinrankEq (ellMulQuot G q) (ZMod q × ZMod q)
      (by rw [hq_dim, Module.finrank_prod, Module.finrank_self])
  have hcollinear : ∀ (t : ZMod p) (htB : t ∈ B_q),
      ∃ (u : ellMulQuot G q) (lam : Fin 3 → ZMod q), ∀ i : Fin 3,
        ellMulQuotMk G q (rsEvalPt (by omega) d i (chosenPoint gK (d : ZMod p) (Finset.mem_filter.mp htB).1)) =
          lam i • u := by
    intro t htB
    have ht := (Finset.mem_filter.mp htB).1
    have hnot := (Finset.mem_filter.mp htB).2
    exact rs_non_spanning_exists_collinear φV _ fun hspan ↦ hnot ⟨ht, hspan⟩
  let lamOf : B_q → Fin 3 → ZMod q := fun t ↦ Classical.choose (Classical.choose_spec (hcollinear t.1 t.2))
  let uOf : B_q → ellMulQuot G q := fun t ↦ Classical.choose (hcollinear t.1 t.2)
  have hlamOf_spec : ∀ (t : B_q) (i : Fin 3),
      ellMulQuotMk G q (rsEvalPt (by omega) d i
        (chosenPoint gK (d : ZMod p) (Finset.mem_filter.mp t.2).1)) =
      lamOf t i • uOf t := fun t ↦ Classical.choose_spec (Classical.choose_spec (hcollinear t.1 t.2))
  let ψ : B_q → (Fin 3 → Fin m) → ZMod q := fun t a ↦
    ∑ i : Fin 3, ((a i : ℕ) : ZMod q) * lamOf t i
  let Pairs : Finset ((Fin 3 → Fin m) × (Fin 3 → Fin m)) :=
    Finset.univ.filter fun ab ↦ ab.1 ≠ ab.2
  have hcoll_t : ∀ t : B_q,
      ((m : ℝ) ^ 3 * ((m : ℝ) ^ 3 - q)) / (q : ℝ) ≤
        ((Pairs.filter fun ab ↦ ψ t ab.1 = ψ t ab.2).card : ℝ) := fun t ↦ by
    let fibre : ZMod q → Finset (Fin 3 → Fin m) := fun y ↦ Finset.univ.filter fun a ↦ ψ t a = y
    have hsum_m3 : (∑ y : ZMod q, ((fibre y).card : ℝ)) = (m : ℝ) ^ 3 := by
      have hcard_eq : (∑ y : ZMod q, (fibre y).card) = (Finset.univ : Finset (Fin 3 → Fin m)).card :=
        (Finset.card_eq_sum_card_fiberwise (f := ψ t) (t := Finset.univ)
          fun _ _ ↦ Finset.mem_univ _).symm
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] at hcard_eq
      exact_mod_cast hcard_eq
    have hcs : ((m : ℝ) ^ 3) ^ 2 ≤ (q : ℝ) * ∑ y : ZMod q, ((fibre y).card : ℝ) ^ 2 := by
      have hqpos : (0 : ℝ) < q := by exact_mod_cast hq_prime.pos
      have hnn : 0 ≤ ∑ y : ZMod q, (((fibre y).card : ℝ) - (m : ℝ) ^ 3 / q) ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, ZMod.card, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul, hsum_m3] at hnn
      have hqne : (q : ℝ) ≠ 0 := hqpos.ne'
      have hnn' := mul_nonneg hqpos.le hnn
      field_simp [hqne] at hnn'
      linarith
    have hpair_eq : ∑ y : ZMod q, (fibre y).card ^ 2 =
        (Pairs.filter fun ab ↦ ψ t ab.1 = ψ t ab.2).card + m ^ 3 := by
      let AllColl := Finset.univ.filter fun ab : (Fin 3 → Fin m) × (Fin 3 → Fin m) ↦ ψ t ab.1 = ψ t ab.2
      have hall_sum : AllColl.card = ∑ y : ZMod q, (fibre y).card ^ 2 := by
        rw [Finset.card_eq_sum_card_fiberwise (f := fun ab ↦ ψ t ab.1)
          (t := Finset.univ) fun _ _ ↦ Finset.mem_univ _]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [show AllColl.filter (fun ab ↦ ψ t ab.1 = y) = fibre y ×ˢ fibre y by
          ext ⟨a, b⟩; simp only [AllColl, fibre, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_product]
          exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, h1 ▸ h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1.trans h2.symm, h1⟩⟩,
          Finset.card_product, sq]
      have hpart := Finset.card_filter_add_card_filter_not (s := AllColl) (p := fun ab ↦ ab.1 ≠ ab.2)
      have h1 : AllColl.filter (fun ab ↦ ab.1 ≠ ab.2) = Pairs.filter (fun ab ↦ ψ t ab.1 = ψ t ab.2) := by
        ext ab; simp only [AllColl, Pairs, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
      have h2 : (AllColl.filter (fun ab ↦ ¬ ab.1 ≠ ab.2)).card = m ^ 3 := by
        rw [show AllColl.filter (fun ab ↦ ¬ ab.1 ≠ ab.2) =
            (Finset.univ : Finset (Fin 3 → Fin m)).image (fun a ↦ (a, a)) by
          ext ⟨a, b⟩; simp only [AllColl, Finset.mem_filter, Finset.mem_univ, true_and, not_not,
            Finset.mem_image, Prod.mk.injEq]
          exact ⟨fun ⟨_, h⟩ ↦ ⟨a, rfl, h⟩, fun ⟨x, hx1, hx2⟩ ↦ ⟨by rw [← hx1, ← hx2], hx1.symm.trans hx2⟩⟩,
          Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).1,
          Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
      rw [← hall_sum, ← hpart, h1, h2]
    have hsum_sq_r : (∑ y : ZMod q, ((fibre y).card : ℝ) ^ 2) =
        ((Pairs.filter fun ab ↦ ψ t ab.1 = ψ t ab.2).card : ℝ) + (m : ℝ) ^ 3 := by
      exact_mod_cast hpair_eq
    rw [hsum_sq_r] at hcs
    rw [div_le_iff₀ (by exact_mod_cast hq_prime.pos)]
    linarith
  let K_q : AddSubgroup G := (ellMulQuotMk G q).ker
  let _ : Fintype K_q := Fintype.ofFinite K_q
  have hfibre_ab : ∀ ab ∈ Pairs,
      ((Finset.univ.filter fun t : B_q ↦ ψ t ab.1 = ψ t ab.2).card : ℝ) ≤
        2 * (Nat.card K_q : ℝ) *
          ∑ i : Fin 3, (((ab.1 i : ℕ) : ℝ) - ((ab.2 i : ℕ) : ℝ)) ^ 2 := by
    intro ⟨a, b⟩ hab
    have hne : a ≠ b := (Finset.mem_filter.mp hab).2
    let c : Fin 3 → ℤ := fun i ↦ ((a i : ℕ) : ℤ) - ((b i : ℕ) : ℤ)
    have hc : c ≠ 0 := fun hc0 ↦ hne (funext fun i ↦ by
      have hi : c i = 0 := congrFun hc0 i
      dsimp only [c] at hi; omega)
    let S_ab := B_q.filter fun t ↦ ∃ htB : t ∈ B_q, ψ ⟨t, htB⟩ a = ψ ⟨t, htB⟩ b
    have hSab_card : S_ab.card = (Finset.univ.filter fun t : B_q ↦ ψ t a = ψ t b).card := by
      symm; refine Finset.card_bij (fun t _ ↦ t.1) (fun t ht ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h) fun t ht ↦ ?_
      · simp only [S_ab, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
        exact ⟨t.2, t.2, ht⟩
      · simp only [S_ab, Finset.mem_filter] at ht
        exact ⟨⟨t, ht.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht.2.2⟩, rfl⟩
    let comb (P : { Q : TauCeti.Place (ZMod p) F // Q.degree = 1 }) : G :=
      c 0 • rsEvalPlace (by omega) (d : ZMod p) d.ne_zero 0 P +
      c 1 • rsEvalPlace (by omega) (d : ZMod p) d.ne_zero 1 P +
      c 2 • rsEvalPlace (by omega) (d : ZMod p) d.ne_zero 2 P
    have hnat_le : 2 * S_ab.card ≤
        ∑ R : K_q, Nat.card { P : { Q : TauCeti.Place (ZMod p) F // Q.degree = 1 } // comb P = R.1 } := by
      refine rs_two_mul_card_le_sum_fibres (by omega) d (hg_sq := hg_sq) (hg_deg := hg_deg)
        ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
        (fun (R : K_q) P ↦ comb P = R.1) fun t b₀ ↦ ?_
      obtain ⟨htB, hψ⟩ := (Finset.mem_filter.mp t.2).2
      have ht := (Finset.mem_filter.mp htB).1
      let pt := chosenPoint gK (d : ZMod p) ht
      have hcomb_pos :
          (c 0 • rsEvalPt (by omega) d 0 pt + c 1 • rsEvalPt (by omega) d 1 pt +
            c 2 • rsEvalPt (by omega) d 2 pt) ∈ K_q := by
        change ellMulQuotMk G q _ = 0
        rw [map_add, map_add, map_zsmul, map_zsmul, map_zsmul,
          hlamOf_spec ⟨t.1, htB⟩ 0, hlamOf_spec ⟨t.1, htB⟩ 1, hlamOf_spec ⟨t.1, htB⟩ 2]
        have hcast : ∀ (z : ℤ) (v : ellMulQuot G q), z • v = (z : ZMod q) • v :=
          fun z v ↦ (Int.cast_smul_eq_zsmul (ZMod q) z v).symm
        simp_rw [hcast, smul_smul, ← add_smul]
        have hsum0 : ((c 0 : ZMod q) * lamOf ⟨t.1, htB⟩ 0 + (c 1 : ZMod q) * lamOf ⟨t.1, htB⟩ 1 +
            (c 2 : ZMod q) * lamOf ⟨t.1, htB⟩ 2) = 0 := by
          have h0 : ψ ⟨t.1, htB⟩ a - ψ ⟨t.1, htB⟩ b = 0 := sub_eq_zero.mpr hψ
          dsimp only [ψ] at h0; rw [Fin.sum_univ_three, Fin.sum_univ_three] at h0
          push_cast [c]; linear_combination h0
        rw [hsum0, zero_smul]
      have hcomb_mem : comb (placeOfAffinePoint h2 rubinSilverbergCurve hg_sq hg_deg d.ne_zero
          (if b₀ then pt else pt.inv)) ∈ K_q := by
        change c 0 • rsEvalPt (by omega) d 0 _ + c 1 • rsEvalPt (by omega) d 1 _ +
          c 2 • rsEvalPt (by omega) d 2 _ ∈ K_q
        cases b₀
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hinv := (rs_chosenPoint_inv_eval (by omega) d ht).2
          have hsn : ∀ (z : ℤ) (g : G), z • (-g) = -(z • g) := fun z g ↦ smul_neg z g
          rw [hinv 0, hinv 1, hinv 2, hsn, hsn, hsn, ← neg_add, ← neg_add]
          exact K_q.neg_mem hcomb_pos
        · exact hcomb_pos
      exact ⟨⟨_, hcomb_mem⟩, rfl⟩
    have hnat_sum_le : 2 * S_ab.card ≤
        Nat.card K_q * (4 * (c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2).natAbs) := by
      calc 2 * S_ab.card
          ≤ ∑ R : K_q, Nat.card { P : { Q : TauCeti.Place (ZMod p) F // Q.degree = 1 } // comb P = R.1 } := hnat_le
        _ ≤ ∑ _R : K_q, 4 * (c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2).natAbs :=
            Finset.sum_le_sum fun R _ ↦ by
              have h := card_fibre_linearComb_le (by omega) d.ne_zero c hc R.1
              rw [← Nat.card_coe_set_eq] at h
              exact h
        _ = Nat.card K_q * (4 * (c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2).natAbs) := by
            rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, smul_eq_mul]
    have hcast_c : ((c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2).natAbs : ℝ) =
        ∑ i : Fin 3, (((a i : ℕ) : ℝ) - ((b i : ℕ) : ℝ)) ^ 2 := by
      have hnn : 0 ≤ c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2 := by positivity
      have hr : ((c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2).natAbs : ℝ) =
          (c 0 : ℝ) ^ 2 + (c 1 : ℝ) ^ 2 + (c 2 : ℝ) ^ 2 := by
        rw [← Int.cast_natCast (R := ℝ), Int.natCast_natAbs, abs_of_nonneg hnn]
        push_cast; rfl
      rw [hr, Fin.sum_univ_three]; push_cast [c]; rfl
    rw [hSab_card] at hnat_sum_le
    have hreal : (2 : ℝ) * ((Finset.univ.filter fun t : B_q ↦ ψ t a = ψ t b).card : ℝ) ≤
        (Nat.card K_q : ℝ) * (4 * ∑ i : Fin 3, (((a i : ℕ) : ℝ) - ((b i : ℕ) : ℝ)) ^ 2) := by
      simpa [hcast_c] using (by exact_mod_cast hnat_sum_le :
        (2 * (Finset.univ.filter fun t : B_q ↦ ψ t a = ψ t b).card : ℝ) ≤
          (Nat.card K_q * (4 * (c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2).natAbs) : ℝ))
    linarith
  have hdouble_lhs :
      (B_q.card : ℝ) * (((m : ℝ) ^ 3 * ((m : ℝ) ^ 3 - q)) / (q : ℝ)) ≤
        ∑ ab ∈ Pairs, ((Finset.univ.filter fun t : B_q ↦ ψ t ab.1 = ψ t ab.2).card : ℝ) := by
    have h1 : (B_q.card : ℝ) * (((m : ℝ) ^ 3 * ((m : ℝ) ^ 3 - q)) / (q : ℝ)) ≤
        ∑ t : B_q, ((Pairs.filter fun ab ↦ ψ t ab.1 = ψ t ab.2).card : ℝ) := by
      calc (B_q.card : ℝ) * (((m : ℝ) ^ 3 * ((m : ℝ) ^ 3 - q)) / (q : ℝ))
          = ∑ _t : B_q, (((m : ℝ) ^ 3 * ((m : ℝ) ^ 3 - q)) / (q : ℝ)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
        _ ≤ ∑ t : B_q, ((Pairs.filter fun ab ↦ ψ t ab.1 = ψ t ab.2).card : ℝ) :=
            Finset.sum_le_sum fun t _ ↦ hcoll_t t
    have hswap :
        (∑ t : B_q, (Pairs.filter fun ab ↦ ψ t ab.1 = ψ t ab.2).card) =
          ∑ ab ∈ Pairs, (Finset.univ.filter fun t : B_q ↦ ψ t ab.1 = ψ t ab.2).card := by
      simp_rw [Finset.card_filter]; exact Finset.sum_comm
    exact h1.trans_eq (by exact_mod_cast hswap)
  have hdouble_rhs :
      ∑ ab ∈ Pairs, ((Finset.univ.filter fun t : B_q ↦ ψ t ab.1 = ψ t ab.2).card : ℝ) ≤
        (Nat.card K_q : ℝ) * ((m : ℝ) ^ 6 * ((m : ℝ) ^ 2 - 1)) := by
    calc ∑ ab ∈ Pairs, ((Finset.univ.filter fun t : B_q ↦ ψ t ab.1 = ψ t ab.2).card : ℝ)
        ≤ ∑ ab ∈ Pairs, 2 * (Nat.card K_q : ℝ) *
            ∑ i : Fin 3, (((ab.1 i : ℕ) : ℝ) - ((ab.2 i : ℕ) : ℝ)) ^ 2 := Finset.sum_le_sum hfibre_ab
      _ = 2 * (Nat.card K_q : ℝ) *
            ∑ ab ∈ Pairs, ∑ i : Fin 3, (((ab.1 i : ℕ) : ℝ) - ((ab.2 i : ℕ) : ℝ)) ^ 2 := by rw [← Finset.mul_sum]
      _ ≤ 2 * (Nat.card K_q : ℝ) *
            ∑ a : Fin 3 → Fin m, ∑ b : Fin 3 → Fin m, ∑ i : Fin 3, ((a i : ℝ) - (b i : ℝ)) ^ 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [← Fintype.sum_prod_type']
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      _ = (Nat.card K_q : ℝ) * ((m : ℝ) ^ 6 * ((m : ℝ) ^ 2 - 1)) := by
          rw [rs_second_moment_fin3_real m]; ring
  have hcomb := hdouble_lhs.trans hdouble_rhs
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast hq_prime.pos
  have hqm_pos : (0 : ℝ) < (m : ℝ) ^ 3 - q := by
    have : (q : ℝ) < (m : ℝ) ^ 3 := by exact_mod_cast hqm
    linarith
  have hm3_pos : (0 : ℝ) < (m : ℝ) ^ 3 := by
    have : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    positivity
  have hK_eq : (Nat.card K_q : ℝ) = (Nat.card G : ℝ) / (q : ℝ) ^ 2 := by
    rw [eq_div_iff (pow_ne_zero 2 hq_pos.ne')]; exact_mod_cast hlagrange
  rw [hK_eq] at hcomb
  have hBq_le_kappa :
      (B_q.card : ℝ) ≤
        (((m : ℝ) ^ 3 * ((m : ℝ) ^ 2 - 1)) / ((q : ℝ) * ((m : ℝ) ^ 3 - q))) * (Nat.card G : ℝ) := by
    rw [← le_div_iff₀ (by positivity : 0 < ((m : ℝ) ^ 3 * ((m : ℝ) ^ 3 - q)) / (q : ℝ))] at hcomb
    calc (B_q.card : ℝ)
        ≤ ((Nat.card G : ℝ) / (q : ℝ) ^ 2 * ((m : ℝ) ^ 6 * ((m : ℝ) ^ 2 - 1))) /
            (((m : ℝ) ^ 3 * ((m : ℝ) ^ 3 - q)) / (q : ℝ)) := hcomb
      _ = (((m : ℝ) ^ 3 * ((m : ℝ) ^ 2 - 1)) / ((q : ℝ) * ((m : ℝ) ^ 3 - q))) * (Nat.card G : ℝ) := by
          field_simp [hq_pos.ne', hqm_pos.ne', hm3_pos.ne']
  exact hBq_le_kappa.trans (mul_le_mul_of_nonneg_right hkappa.le (Nat.cast_nonneg _))

end Lemma89PQ

/-- **Lemma 8.9** (ZERO external typeclasses):
For any prime `p > 7` with `p % 4 = 1`, `d : (ZMod p)ˣ`, and odd prime `q ∈ primeSetP2 G`,
the bad parameter set `B_q ⊆ goodTSet gK d` where `(pr_q(ϕ₁(c_t)), pr_q(ϕ₂(c_t)), pr_q(ϕ₃(c_t)))`
fails to span `G / qG` satisfies BOTH the 3-fold cover Weil bound and the Cauchy–Schwarz fibre bound. -/
theorem lemma_8_9
    {p : ℕ} [hp_fact : Fact p.Prime] (hp7 : 7 < p) (hp4 : p % 4 = 1) (d : (ZMod p)ˣ)
    {q : ℕ} (hq2 : 2 < q)
    (hq_mem : q ∈
      let h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod (by omega)
      let _ : (cmCurve.twistCurve (d : ZMod p)).IsElliptic := cmCurve_twist_isElliptic h2 d.ne_zero
      let _ : Finite (cmCurve.twistCurve (d : ZMod p)).toAffine.Point := rs_finite_twistPoint d
      primeSetP2 (cmCurve.twistCurve (d : ZMod p)).toAffine.Point) :
    let h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod (by omega)
    let _ : (cmCurve.twistCurve (d : ZMod p)).IsElliptic := cmCurve_twist_isElliptic h2 d.ne_zero
    let G := (cmCurve.twistCurve (d : ZMod p)).toAffine.Point
    let _ : Finite G := rs_finite_twistPoint d
    let gK := rubinSilverbergCurve.g.map (Int.castRingHom (ZMod p))
    let B_q := (goodTSet gK (d : ZMod p)).filter fun t ↦
      ¬ ∃ ht : t ∈ goodTSet gK (d : ZMod p),
        haveI : Fact q.Prime := ⟨(mem_primeSetP2_iff.mp hq_mem).1⟩
        Submodule.span (ZMod q)
          ({ellMulQuotMk G q (evalPointZMod (rsMorphism 0)
              (rsMorphism_hasGoodReductionAt 0 hp_fact.out (by omega)) d.ne_zero
              (chosenPoint gK (d : ZMod p) ht)),
            ellMulQuotMk G q (evalPointZMod (rsMorphism 1)
              (rsMorphism_hasGoodReductionAt 1 hp_fact.out (by omega)) d.ne_zero
              (chosenPoint gK (d : ZMod p) ht)),
            ellMulQuotMk G q (evalPointZMod (rsMorphism 2)
              (rsMorphism_hasGoodReductionAt 2 hp_fact.out (by omega)) d.ne_zero
              (chosenPoint gK (d : ZMod p) ht))} : Set (ellMulQuot G q)) = ⊤
    (B_q.card : ℝ) ≤
      ((p : ℝ) + 1) * ((q : ℝ) + 1) / (2 * (q : ℝ) ^ 3) +
        (4 + (q : ℝ) ^ (-(3 : ℤ))) * ((q : ℝ) + 1) * Real.sqrt p ∧
    (B_q.card : ℝ) ≤ 4 * (q : ℝ) ^ (-(1 : ℝ) / 3) * (Nat.card G : ℝ) :=
  ⟨rs_lemma_8_9_cover_bound hp7 d hq_mem hq2 hp4,
   rs_lemma_8_9_fibres_bound hp7 d hq_mem hq2⟩

end Lemma89
end Kummer
