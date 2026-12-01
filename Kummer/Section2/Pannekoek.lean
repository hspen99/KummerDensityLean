/-
Copyright (c) 2026 Kummer Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Kummer.Section2.Twists
public import Kummer.Section7.MestreForm
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.TwoTorsion
import TauCeti.NumberTheory.Padics.PadicIntegers

/-!
# Section 2 (continued): Unconditional proof of Pannekoek's ramified twist theorem

This file proves `Kummer.pannekoek_ramified_twist` (eliminating the external assumption
`PannekoekRamifiedTwist`, `[16, Prop. 4.33]`) and the resulting unconditional Proposition 2.5
(`Kummer.prop_2_5_unconditional`).

Given an elliptic curve `E : y² = x³ + a x + b` over `ℤ`, a prime `p > 7` with
`E.HasGoodReductionAt p` and `p ∤ a · b`, and `d ∈ ℚ_[p]ˣ` with `d.valuation = 1`:
- **Cases 1 & 2 (`#E_d(ℚ_p)[2] ≤ 2`)**: the subgroup `E_d⁰(ℚ_p)` (or `E_d⁰(ℚ_p) ⊔ ⟨T₁⟩`) is
  already all of `E_d(ℚ_p)` and topologically cyclic, so `lemma_2_4_dense` applies directly.
- **Case 3 (`#E_d(ℚ_p)[2] = 4`)**: the cubic `X³ + a X + b` splits over `ℤ_[p]` into three
  roots `e₁, e₂, e₃` that are nonzero and pairwise distinct mod `p`. By multiplicativity of the
  quadratic character on `𝔽_pˣ`, some cyclic ordering `(e_α, e_β, e_γ)` has `ē_β / ē_α = t₀²`
  in `𝔽_pˣ`. At `t₀`, Mestre's polynomial `mestreG E` vanishes simply (by `separable_mestreG_map`),
  while Mestre's two `x`-maps evaluate to `ē_α` and `ē_β`. Lifting `t₀` to `s ∈ ℤ` so that
  `D = g(s) ∈ ℚˣ` satisfies `v_p(D) = 1` and `d / D ≡ 1 (mod p)` (hence `IsSquare (d / D)` by
  Hensel's lemma), the two Mestre rational points `Q₁, Q₂ ∈ E_D(ℚ)` map to `P₁, P₂ ∈ E_d(ℚ_p)`
  such that `R₁ = P₁ - T_α` and `R₂ = P₂ - T_β` lie in `E_d⁰(ℚ_p)` with `‖x(Rᵢ)‖ = 1`.
  A pigeonhole index bound shows `E_d⁰(ℚ_p) / E_d¹(ℚ_p)` has size `p`, so `R₁` (and `2 • P₁ = 2 • R₁`)
  topologically generates `E_d⁰(ℚ_p)`. The closure of the image of `E_D(ℚ)` therefore contains
  `E_d⁰(ℚ_p)` together with `T_α, T_β`, hence all of `E_d(ℚ_p)`.
-/

@[expose] public section

open Polynomial WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical

namespace Kummer

/-! ### Section 1: Basic topological, polynomial, and finite-field helpers -/

section BasicHelpers

private lemma ramified_split_exists (E : EllipticModelℤ) {p : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (hgood : E.HasGoodReductionAt p) {d : ℚ_[p]} (hd : d ≠ 0) (hdv : d.valuation = 1)
    (e₀ : ramifiedGoodSubgroup E hp2 d ≃ₜ+ ℤ_[p]) (P : (E.twistCurve d).toAffine.Point) :
    ∃ R ∈ ramifiedGoodSubgroup E hp2 d, ∃ T ∈ torsionSubgroup (E.twistCurve d) 2, P = R + T := by
  let mul2 := mulTwoEquivRamifiedGoodSubgroup E hp2 d e₀
  let R := mul2.symm ⟨(2 : ℕ) • P, twice_mem_ramifiedGoodSubgroup E hp2 hgood hd hdv P⟩
  have h2R : (2 : ℕ) • (R : (E.twistCurve d).toAffine.Point) = (2 : ℕ) • P := by
    have hsub := mulTwoEquivRamifiedGoodSubgroup_apply E hp2 d e₀ R
    rw [show mulTwoEquivRamifiedGoodSubgroup E hp2 d e₀ R = mul2 R from rfl] at hsub
    rw [mul2.apply_symm_apply] at hsub
    exact (congrArg Subtype.val hsub).symm
  refine ⟨R.1, R.2, P - R.1, ?_, by abel⟩
  change (2 : ℕ) • (P - (R : (E.twistCurve d).toAffine.Point)) = 0
  rw [nsmul_sub, h2R, sub_self]

private lemma dense_zmultiples_in_subgroup {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    {p : ℕ} [Fact p.Prime] {E₀ : AddSubgroup G} (e₀ : E₀ ≃ₜ+ ℤ_[p]) {Q : E₀} (hu : IsUnit (e₀ Q))
    {K : AddSubgroup G} (hK_closed : IsClosed (K : Set G)) (hQK : (Q : G) ∈ K) : E₀ ≤ K := by
  have hdense : Dense (Set.range (fun n : ℤ ↦ n • e₀ Q)) :=
    (dense_range_zsmul_padicInt_iff (e₀ Q)).mpr hu
  have hcl_sub :
      closure (e₀.symm '' Set.range (fun n : ℤ ↦ n • e₀ Q)) = Set.univ :=
    ((homeomorph_dense_image e₀.symm.toHomeomorph _).mpr hdense).closure_eq
  have himg_sub :
      (fun z : E₀ ↦ (z : G)) ''
        (e₀.symm '' Set.range (fun n : ℤ ↦ n • e₀ Q)) ⊆ K := by
    rintro _ ⟨_, ⟨_, ⟨n, rfl⟩, rfl⟩, rfl⟩
    dsimp only
    rw [map_zsmul e₀.symm, e₀.symm_apply_apply, AddSubgroup.coe_zsmul]
    exact K.zsmul_mem hQK n
  intro R hR
  have hcl_mem :
      (⟨R, hR⟩ : E₀) ∈ closure (e₀.symm '' Set.range (fun n : ℤ ↦ n • e₀ Q)) := by
    rw [hcl_sub]
    trivial
  exact closure_minimal himg_sub hK_closed
    (image_closure_subset_closure_image continuous_subtype_val
      (Set.mem_image_of_mem _ hcl_mem))

private lemma poly_eval_add_mul_mod_sq (f : Polynomial ℤ) (a m b : ℤ) :
    ∃ R : ℤ, f.eval (a + m * b) = f.eval a + m * b * f.derivative.eval a + m ^ 2 * R := by
  induction f using Polynomial.induction_on' with
  | add f₁ f₂ h₁ h₂ =>
    obtain ⟨R₁, hR₁⟩ := h₁
    obtain ⟨R₂, hR₂⟩ := h₂
    refine ⟨R₁ + R₂, ?_⟩
    simp only [Polynomial.eval_add, Polynomial.derivative_add]
    linear_combination hR₁ + hR₂
  | monomial n c =>
    suffices hpow : ∀ k : ℕ, ∃ R : ℤ,
        (a + m * b) ^ k = a ^ k + m * b * ((k : ℤ) * a ^ (k - 1)) + m ^ 2 * R by
      rcases n with _ | k
      · exact ⟨0, by simp⟩
      · obtain ⟨R, hR⟩ := hpow (k + 1)
        simp only [Nat.add_sub_cancel] at hR
        refine ⟨c * R, ?_⟩
        simp only [Polynomial.eval_monomial, Polynomial.derivative_monomial,
          Nat.add_sub_cancel]
        linear_combination c * hR
    intro k
    induction k with
    | zero => exact ⟨0, by simp⟩
    | succ k ih =>
      obtain ⟨R, hR⟩ := ih
      rcases k with _ | k'
      · exact ⟨0, by simp⟩
      · simp only [Nat.add_sub_cancel] at hR ⊢
        refine ⟨b ^ 2 * ((k' + 1 : ℕ) : ℤ) * a ^ k' + R * (a + m * b), ?_⟩
        rw [pow_succ, hR]
        push_cast
        ring

section ZModHelpers

variable {p : ℕ} [Fact p.Prime]

private lemma eval_intCast_zmod (f : Polynomial ℤ) (a : ℤ) :
    ((f.eval a : ℤ) : ZMod p) = (f.map (Int.castRingHom (ZMod p))).eval (a : ZMod p) := by
  simp [Polynomial.eval_map]

private lemma exists_isSquare_of_mul_mul_eq_one
    {u v w : ZMod p} (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) (hprod : u * v * w = 1) :
    IsSquare u ∨ IsSquare v ∨ IsSquare w := by
  by_contra h
  push Not at h
  rcases h with ⟨hnu, hnv, hnw⟩
  have hchar : ∀ {c : ZMod p}, c ≠ 0 → ¬ IsSquare c →
      quadraticChar (ZMod p) c = -1 := fun hc hnc ↦ by
    simp [quadraticChar_apply, quadraticCharFun, hc, hnc]
  have h1 : quadraticChar (ZMod p) (u * v * w) = 1 := by
    rw [hprod, map_one]
  rw [map_mul, map_mul, hchar hu hnu, hchar hv hnv, hchar hw hnw] at h1
  norm_num at h1

end ZModHelpers

end BasicHelpers

/-! ### Section 2: Generator criterion in `ramifiedGoodSubgroup` via index pigeonhole -/

section RamifiedGeneratorCriterion

variable {p : ℕ} [Fact p.Prime] {E : EllipticModelℤ} {d : ℚ_[p]}

section CuspCoord

variable (hdlt : ‖d‖ < 1)
include hdlt

private lemma norm_y_sq_eq_norm_x_cube_ramified {x y : ℚ_[p]}
    (hns : (E.twistCurve d).toAffine.Nonsingular x y) (hx : 1 ≤ ‖x‖) : ‖y‖ ^ 2 = ‖x‖ ^ 3 ∧ 1 ≤ ‖y‖ := by
  have heq : y ^ 2 = x ^ 3 + (E.a : ℚ_[p]) * d ^ 2 * x + (E.b : ℚ_[p]) * d ^ 3 := by
    have h := hns.left
    simp [EllipticModelℤ.twistCurve, WeierstrassCurve.Affine.equation_iff] at h
    linear_combination h
  have hdnn : 0 ≤ ‖d‖ := norm_nonneg d
  have hxpos : 0 < ‖x‖ := lt_of_lt_of_le zero_lt_one hx
  have h1 : ‖(E.a : ℚ_[p]) * d ^ 2 * x‖ < ‖x ^ 3‖ := by
    rw [norm_mul, norm_mul, norm_pow, norm_pow]
    have hd2 : ‖d‖ ^ 2 < 1 := pow_lt_one₀ hdnn hdlt (by norm_num)
    have ha : ‖(E.a : ℚ_[p])‖ * ‖d‖ ^ 2 < 1 := by
      nlinarith [padic_norm_intCast_le_one (p := p) E.a, pow_nonneg hdnn 2]
    have hx3 : ‖x‖ ≤ ‖x‖ ^ 3 := le_self_pow₀ hx (by norm_num)
    nlinarith
  have h2 : ‖(E.b : ℚ_[p]) * d ^ 3‖ < ‖x ^ 3‖ := by
    rw [norm_mul, norm_pow, norm_pow]
    have hd3 : ‖d‖ ^ 3 < 1 := pow_lt_one₀ hdnn hdlt (by norm_num)
    have hb : ‖(E.b : ℚ_[p])‖ * ‖d‖ ^ 3 < 1 := by
      nlinarith [padic_norm_intCast_le_one (p := p) E.b, pow_nonneg hdnn 3]
    exact lt_of_lt_of_le hb (one_le_pow₀ hx)
  have hrest := lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt h1 h2)
  have hy2 : ‖y‖ ^ 2 = ‖x‖ ^ 3 := by
    have hmax :=
      (IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hrest.ne').trans
        (max_eq_left hrest.le)
    rw [← norm_pow, ← norm_pow, ← hmax, ← add_assoc, ← heq]
  have hy2_ge : (1 : ℝ) ≤ ‖y‖ ^ 2 := by
    rw [hy2]
    exact one_le_pow₀ hx
  exact ⟨hy2, by nlinarith [norm_nonneg y]⟩

private lemma mem_formalGroupLevel_one_of_gt (W_d : WeierstrassCurve ℤ_[p])
    (hW_eq : (W_d ⁄ ℚ_[p]) = E.twistCurve d) [(W_d ⁄ ℚ_[p]).IsElliptic]
    {x y : ℚ_[p]} (hns : (E.twistCurve d).toAffine.Nonsingular x y) (hx : 1 < ‖x‖) :
    pointAddEquivOfEq hW_eq.symm (.some x y hns) ∈ formalGroupLevel W_d 1 Nat.one_pos := by
  rw [mem_formalGroupLevel_iff]
  right
  have hnsW : (W_d ⁄ ℚ_[p]).toAffine.Nonsingular x y := hW_eq ▸ hns
  refine ⟨x, y, hnsW, pointAddEquivOfEq_some hW_eq.symm x y hns, hx, ?_⟩
  have ⟨hy2, _⟩ := norm_y_sq_eq_norm_x_cube_ramified hdlt hns hx.le
  have hx_ne : x ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hx
    linarith
  have hy_ne : y ≠ 0 := by
    intro h0
    rw [h0, norm_zero, zero_pow (by norm_num)] at hy2
    linarith [pow_pos (lt_trans zero_lt_one hx) 3]
  have hnorm_div : ‖-x / y‖ < 1 := by
    rw [norm_div, norm_neg]
    have hxpos : 0 < ‖x‖ := lt_trans zero_lt_one hx
    have hsq : (‖x‖ / ‖y‖) ^ 2 < 1 := by
      rw [div_pow, hy2]
      exact (div_lt_one (pow_pos hxpos 3)).mpr (by nlinarith [sq_pos_of_pos hxpos])
    nlinarith [div_nonneg (norm_nonneg x) (norm_nonneg y)]
  rw [padic_norm_lt_one_iff_le_inv] at hnorm_div
  exact (padic_norm_le_zpow_iff_le_valuation
    (div_ne_zero (neg_ne_zero.mpr hx_ne) hy_ne) 1).mp hnorm_div

private noncomputable def cuspParamLocal {x y : ℚ_[p]}
    (hns : (E.twistCurve d).toAffine.Nonsingular x y) (hx : 1 ≤ ‖x‖) : ℤ_[p] :=
  have hnorm : ‖x / y‖ ≤ 1 := by
    have ⟨hy2, _⟩ := norm_y_sq_eq_norm_x_cube_ramified hdlt hns hx
    rw [norm_div]
    have hxpos : 0 < ‖x‖ := lt_of_lt_of_le zero_lt_one hx
    have hsq : (‖x‖ / ‖y‖) ^ 2 ≤ 1 := by
      rw [div_pow, hy2]
      exact (div_le_one (pow_pos hxpos 3)).mpr (by nlinarith)
    nlinarith [div_nonneg (norm_nonneg x) (norm_nonneg y)]
  ⟨x / y, hnorm⟩

private noncomputable def cuspCoordMap (P : (E.twistCurve d).toAffine.Point) : ZMod p :=
  match P with
  | .zero => 0
  | .some x _ hns => if hx : 1 ≤ ‖x‖ then (cuspParamLocal hdlt hns hx).toZMod else 0

private lemma cuspCoordMap_eq_zero_iff {x y : ℚ_[p]}
    (hns : (E.twistCurve d).toAffine.Nonsingular x y) (hx : 1 ≤ ‖x‖) :
    cuspCoordMap hdlt (.some x y hns) = 0 ↔ 1 < ‖x‖ := by
  have ⟨hy2, _⟩ := norm_y_sq_eq_norm_x_cube_ramified hdlt hns hx
  simp only [cuspCoordMap, hx, ↓reduceDIte]
  rw [padicInt_toZMod_eq_zero_iff, padicInt_isUnit_iff_norm_eq_one]
  change ‖x / y‖ ≠ 1 ↔ 1 < ‖x‖
  rw [norm_div]
  have hxpos : 0 < ‖x‖ := lt_of_lt_of_le zero_lt_one hx
  have hypos : 0 < ‖y‖ := by
    refine lt_of_le_of_ne (norm_nonneg y) ?_
    intro h
    have hpos := pow_pos hxpos 3
    simp [← h, ← hy2] at hpos
  have hiff : ‖x‖ / ‖y‖ = 1 ↔ ‖x‖ = 1 := by
    constructor
    · intro h
      have hxy := (div_eq_one_iff_eq hypos.ne').mp h
      have hmul : ‖x‖ ^ 2 * (‖x‖ - 1) = 0 := by nlinarith [hy2, hxy]
      have hx1 := (mul_eq_zero.mp hmul).resolve_left (pow_pos hxpos 2).ne'
      linarith
    · intro h
      have hy2_eq : ‖y‖ ^ 2 = 1 := by
        rw [hy2, h, one_pow]
      have hy1 : ‖y‖ = 1 := by nlinarith [norm_nonneg y]
      rw [h, hy1, div_one]
  rw [ne_eq, not_iff_not.mpr hiff]
  exact ⟨fun hne ↦ lt_of_le_of_ne hx (Ne.symm hne), ne_of_gt⟩

private lemma cuspCoordMap_unit_eq {x y : ℚ_[p]}
    (hns : (E.twistCurve d).toAffine.Nonsingular x y) (hx_ge : 1 ≤ ‖x‖)
    (hc_ne : cuspCoordMap hdlt (.some x y hns) ≠ 0) :
    ‖x‖ = 1 ∧ ∃ X Y : ℤ_[p], (X : ℚ_[p]) = x ∧ (Y : ℚ_[p]) = y ∧
      X.toZMod = (cuspCoordMap hdlt (.some x y hns))⁻¹ ^ 2 ∧
      Y.toZMod = (cuspCoordMap hdlt (.some x y hns))⁻¹ ^ 3 ∧ Y.toZMod ≠ 0 := by
  have hx_eq : ‖x‖ = 1 := by
    refine le_antisymm (not_lt.mp ?_) hx_ge
    intro hlt
    exact hc_ne ((cuspCoordMap_eq_zero_iff hdlt hns hx_ge).mpr hlt)
  have ⟨hy_sq, _⟩ := norm_y_sq_eq_norm_x_cube_ramified hdlt hns hx_ge
  have hy_sq_eq : ‖y‖ ^ 2 = 1 := by
    rw [hy_sq, hx_eq, one_pow]
  have hy_eq : ‖y‖ = 1 := by nlinarith [norm_nonneg y]
  let X : ℤ_[p] := ⟨x, hx_eq.le⟩
  let Y : ℤ_[p] := ⟨y, hy_eq.le⟩
  let d_int : ℤ_[p] := ⟨d, hdlt.le⟩
  have hd_ker : d_int.toZMod = 0 := by
    rw [padicInt_toZMod_eq_zero_iff, padicInt_isUnit_iff_norm_eq_one]
    exact hdlt.ne
  have hX_ne : X.toZMod ≠ 0 :=
    mt (padicInt_toZMod_eq_zero_iff X).mp
      (not_not.mpr ((padicInt_isUnit_iff_norm_eq_one X).mpr hx_eq))
  have hY_ne : Y.toZMod ≠ 0 :=
    mt (padicInt_toZMod_eq_zero_iff Y).mp
      (not_not.mpr ((padicInt_isUnit_iff_norm_eq_one Y).mpr hy_eq))
  have hrel : Y.toZMod ^ 2 = X.toZMod ^ 3 := by
    have hc :
        Y ^ 2 = X ^ 3 + (E.a : ℤ_[p]) * d_int ^ 2 * X + (E.b : ℤ_[p]) * d_int ^ 3 := by
      ext
      have h := hns.left
      simp only [EllipticModelℤ.twistCurve, WeierstrassCurve.Affine.equation_iff] at h
      change y ^ 2 = x ^ 3 + (E.a : ℚ_[p]) * d ^ 2 * x + (E.b : ℚ_[p]) * d ^ 3
      linear_combination h
    simpa [hd_ker] using congrArg PadicInt.toZMod hc
  set t := cuspCoordMap hdlt (.some x y hns)
  have hxy : t * Y.toZMod = X.toZMod := by
    have hy_ne : y ≠ 0 := by
      intro h
      simp [h] at hy_eq
    have hm : cuspParamLocal hdlt hns hx_ge * Y = X := by
      ext
      change (x / y) * y = x
      exact div_mul_cancel₀ _ hy_ne
    simpa [t, cuspCoordMap, hx_ge] using congrArg PadicInt.toZMod hm
  have hX_pow : X.toZMod = t⁻¹ ^ 2 := by
    have hy3 : t ^ 2 * X.toZMod ^ 3 = X.toZMod ^ 2 := by
      rw [← hrel, ← mul_pow, hxy]
    have h1 : t ^ 2 * X.toZMod = 1 := by
      apply mul_left_cancel₀ (pow_ne_zero 2 hX_ne)
      linear_combination hy3
    rw [inv_pow]
    exact eq_inv_of_mul_eq_one_right h1
  have hY_pow : Y.toZMod = t⁻¹ ^ 3 := by
    apply mul_left_cancel₀ hc_ne
    have hpow : t * t⁻¹ ^ 3 = (t * t⁻¹) * t⁻¹ ^ 2 := by ring
    rw [hxy, hX_pow, hpow, mul_inv_cancel₀ hc_ne, one_mul]
  exact ⟨hx_eq, X, Y, rfl, rfl, hX_pow, hY_pow, hY_ne⟩

end CuspCoord

section RamifiedIndexBound

variable (hp2 : p ≠ 2) (hd : d ≠ 0) (hdv : d.valuation = 1)
include hd hdv

private lemma sub_mem_formalGroupLevel_of_cuspCoordMap_eq
    (W_d : WeierstrassCurve ℤ_[p]) (hW_eq : (W_d ⁄ ℚ_[p]) = E.twistCurve d)
    [(W_d ⁄ ℚ_[p]).IsElliptic] {P Q : (E.twistCurve d).toAffine.Point}
    (hP : P ∈ ramifiedGoodSubgroup E hp2 d) (hQ : Q ∈ ramifiedGoodSubgroup E hp2 d)
    (hceq : cuspCoordMap (padic_norm_lt_one_of_valuation_eq_one hd hdv) P =
            cuspCoordMap (padic_norm_lt_one_of_valuation_eq_one hd hdv) Q) :
    pointAddEquivOfEq hW_eq.symm (P - Q) ∈ formalGroupLevel W_d 1 Nat.one_pos := by
  have hdlt : ‖d‖ < 1 := padic_norm_lt_one_of_valuation_eq_one hd hdv
  let eW := pointAddEquivOfEq hW_eq.symm
  have hx_ge_of : ∀ {x y : ℚ_[p]} (hns : (E.twistCurve d).toAffine.Nonsingular x y),
      .some x y hns ∈ ramifiedGoodSubgroup E hp2 d → 1 ≤ ‖x‖ := by
    intro x y hns hR
    have hmem := (mem_ramifiedGoodSubgroup_iff_norm hp2 hd hdv _).mp hR
    simpa using hmem.resolve_left (by simp)
  have hmem_of_c0 : ∀ R ∈ ramifiedGoodSubgroup E hp2 d, cuspCoordMap hdlt R = 0 →
      eW R ∈ formalGroupLevel W_d 1 Nat.one_pos := by
    intro R hR hc0
    cases R with
    | zero =>
      change eW 0 ∈ _
      rw [map_zero]
      exact (formalGroupLevel W_d 1 Nat.one_pos).zero_mem
    | some x y hns =>
      exact mem_formalGroupLevel_one_of_gt hdlt W_d hW_eq hns
        ((cuspCoordMap_eq_zero_iff hdlt hns (hx_ge_of hns hR)).mp hc0)
  by_cases hc0 : cuspCoordMap hdlt P = 0
  · rw [map_sub]
    exact (formalGroupLevel W_d 1 Nat.one_pos).sub_mem
      (hmem_of_c0 P hP hc0) (hmem_of_c0 Q hQ (hceq.symm.trans hc0))
  · cases P with
    | zero => exact False.elim (hc0 rfl)
    | some x₁ y₁ h₁ =>
      cases Q with
      | zero => exact False.elim (hc0 (hceq.trans rfl))
      | some x₂ y₂ h₂ =>
        obtain ⟨hx₁_eq, X₁, Y₁, hX₁, hY₁, hX₁_pow, hY₁_pow, hY₁_ne⟩ :=
          cuspCoordMap_unit_eq hdlt h₁ (hx_ge_of h₁ hP) hc0
        obtain ⟨hx₂_eq, X₂, Y₂, hX₂, hY₂, hX₂_pow, hY₂_pow, _⟩ :=
          cuspCoordMap_unit_eq hdlt h₂ (hx_ge_of h₂ hQ) (hceq ▸ hc0)
        have hX_eq : X₁.toZMod = X₂.toZMod := by rw [hX₁_pow, hceq, hX₂_pow]
        have hY_eq : Y₁.toZMod = Y₂.toZMod := by rw [hY₁_pow, hceq, hY₂_pow]
        have htwo_zmod : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp2
        by_cases hx_eq : x₁ = x₂
        · subst hx_eq
          have hy_sq_eq : y₁ ^ 2 = y₂ ^ 2 := by
            have h1l := h₁.left
            have h2l := h₂.left
            simp [EllipticModelℤ.twistCurve, WeierstrassCurve.Affine.equation_iff] at h1l h2l
            linear_combination h1l - h2l
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy_sq_eq with rfl | hy_neg
          · rw [sub_self, map_zero]
            exact (formalGroupLevel W_d 1 Nat.one_pos).zero_mem
          · exfalso
            have hY_eq_neg : Y₁ = -Y₂ := by
              ext
              change (Y₁ : ℚ_[p]) = -(Y₂ : ℚ_[p])
              rw [hY₁, hY₂, hy_neg]
            have hY_neg : Y₁.toZMod = -Y₂.toZMod := by
              simpa using congrArg PadicInt.toZMod hY_eq_neg
            exact mul_ne_zero htwo_zmod hY₁_ne (by linear_combination hY_eq + hY_neg)
        · have h₂' : (E.twistCurve d).toAffine.Nonsingular x₂ (-y₂) := by
            simpa [EllipticModelℤ.twistCurve, WeierstrassCurve.Affine.negY] using
              (nonsingular_neg (W' := (E.twistCurve d).toAffine) x₂ y₂).mpr h₂
          have hnegQ :
              -(Point.some x₂ y₂ h₂ : (E.twistCurve d).toAffine.Point) =
                Point.some x₂ (-y₂) h₂' := by
            rw [Point.neg_some]
            congr 1
            simp [EllipticModelℤ.twistCurve, WeierstrassCurve.Affine.negY]
          set L := (E.twistCurve d).toAffine.slope x₁ x₂ y₁ (-y₂)
          set x₃ := (E.twistCurve d).toAffine.addX x₁ x₂ L
          set y₃ := (E.twistCurve d).toAffine.addY x₁ x₂ y₁ L
          obtain ⟨h₃, hadd⟩ : ∃ h₃,
              Point.some x₁ y₁ h₁ + Point.some x₂ (-y₂) h₂' =
                Point.some x₃ y₃ h₃ :=
            ⟨_, Point.add_some (fun h ↦ hx_eq h.1)⟩
          rw [sub_eq_add_neg, hnegQ, hadd]
          have hdx_lt : ‖x₁ - x₂‖ < 1 := by
            have h0 : (X₁ - X₂).toZMod = 0 := by rw [map_sub, hX_eq, sub_self]
            rw [padicInt_toZMod_eq_zero_iff, padicInt_isUnit_iff_norm_eq_one] at h0
            simpa [PadicInt.norm_def, PadicInt.coe_sub, hX₁, hX₂] using
              lt_of_le_of_ne (PadicInt.norm_le_one (X₁ - X₂)) h0
          have hdy_eq : ‖y₁ + y₂‖ = 1 := by
            have hne : (Y₁ + Y₂).toZMod ≠ 0 := by
              rw [map_add, ← hY_eq, ← two_mul]
              exact mul_ne_zero htwo_zmod hY₁_ne
            rw [ne_eq, padicInt_toZMod_eq_zero_iff, padicInt_isUnit_iff_norm_eq_one] at hne
            simpa [PadicInt.norm_def, PadicInt.coe_add, hY₁, hY₂] using not_not.mp hne
          have hL_eq : L = (y₁ + y₂) / (x₁ - x₂) := by
            dsimp only [L]
            rw [WeierstrassCurve.Affine.slope_of_X_ne hx_eq, sub_neg_eq_add]
          have hL_gt : 1 < ‖L‖ := by
            rw [hL_eq, norm_div, hdy_eq, one_div]
            exact one_lt_inv_iff₀.mpr
              ⟨norm_pos_iff.mpr (sub_ne_zero.mpr hx_eq), hdx_lt⟩
          have hL2_gt : 1 < ‖L ^ 2‖ := by
            rw [norm_pow]
            exact one_lt_pow₀ hL_gt (by norm_num)
          have hx12_le : ‖-x₁ - x₂‖ ≤ 1 := by
            rw [show -x₁ - x₂ = -(x₁ + x₂) by ring, norm_neg]
            exact (IsUltrametricDist.norm_add_le_max x₁ x₂).trans
              (max_le hx₁_eq.le hx₂_eq.le)
          have hx12_lt : ‖-x₁ - x₂‖ < ‖L ^ 2‖ := lt_of_le_of_lt hx12_le hL2_gt
          have hx₃_eq : x₃ = L ^ 2 + (-x₁ - x₂) := by
            simp [x₃, WeierstrassCurve.Affine.addX, EllipticModelℤ.twistCurve]
            ring
          have hx₃_gt : 1 < ‖x₃‖ := by
            rw [hx₃_eq,
              IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hx12_lt.ne',
              max_eq_left hx12_lt.le]
            exact hL2_gt
          exact mem_formalGroupLevel_one_of_gt hdlt W_d hW_eq h₃ hx₃_gt

/-- If `R ∈ ramifiedGoodSubgroup E hp2 d` has `‖R.xCoord‖ = 1` (for `p > 2`, `d.valuation = 1`),
then its image under `e₀ : ramifiedGoodSubgroup E hp2 d ≃ₜ+ ℤ_[p]` is a unit in `ℤ_[p]`. -/
private lemma isUnit_ramifiedEquiv_of_norm_xCoord_eq_one
    (e₀ : ramifiedGoodSubgroup E hp2 d ≃ₜ+ ℤ_[p])
    {R : (E.twistCurve d).toAffine.Point} (hR : R ∈ ramifiedGoodSubgroup E hp2 d)
    (hRx : ‖R.xCoord‖ = 1) : IsUnit (e₀ ⟨R, hR⟩) := by
  have hd_le : ‖d‖ ≤ 1 := padic_norm_le_one_of_valuation_eq_one hd hdv
  have hp1 : (1 : ℝ) < p := Nat.one_lt_cast.mpr (Fact.out : p.Prime).one_lt
  let W_d : WeierstrassCurve ℤ_[p] := E.twistCurve ⟨d, hd_le⟩
  have hW_eq : (W_d ⁄ ℚ_[p]) = E.twistCurve d :=
    twistCurve_baseChange_padicInt_eq E ⟨d, hd_le⟩
  have : (W_d ⁄ ℚ_[p]).IsElliptic := hW_eq ▸ E.isElliptic_twist_of_charZero hd
  let U : AddSubgroup (ramifiedGoodSubgroup E hp2 d) :=
    (AddSubgroup.map (pointAddEquivOfEq hW_eq).toAddMonoidHom
      (formalGroupLevel W_d 1 Nat.one_pos)).comap (ramifiedGoodSubgroup E hp2 d).subtype
  have hU_open : IsOpen (U : Set (ramifiedGoodSubgroup E hp2 d)) :=
    (isOpen_formalGroupLevel_mapped E W_d hW_eq 1 Nat.one_pos).preimage continuous_subtype_val
  let H : AddSubgroup ℤ_[p] := U.map e₀.toAddMonoidHom
  have hH_open : IsOpen (H : Set ℤ_[p]) := by
    have hH_img : (H : Set ℤ_[p]) = ⇑e₀ '' (U : Set (ramifiedGoodSubgroup E hp2 d)) := by
      ext z
      simp only [SetLike.mem_coe, H, AddSubgroup.mem_map, Set.mem_image]
      rfl
    rw [hH_img]
    exact e₀.toHomeomorph.isOpenMap _ hU_open
  have hH_ne : H ≠ ⊥ := by
    have hk_gt : 1 < (p - 1) * 1 := by
      have hp_two := (Fact.out : p.Prime).two_le
      omega
    let e_fg := formalGroupLevelContinuousAddEquivPadicInt W_d 1 hk_gt
    let Q := e_fg.symm 1
    have hQ_ne : Q.1 ≠ 0 := by
      intro h0
      have h10 : (1 : ℤ_[p]) = 0 :=
        (e_fg.apply_symm_apply 1).symm.trans
          ((congrArg e_fg (Subtype.ext h0)).trans (map_zero e_fg))
      exact one_ne_zero h10
    have hQ_mem : pointAddEquivOfEq hW_eq Q.1 ∈ ramifiedGoodSubgroup E hp2 d :=
      formalGroupLevel_one_le_ramifiedGoodSubgroup E hp2 hd hdv W_d hW_eq ⟨Q.1, Q.2, rfl⟩
    let Q_sub : ramifiedGoodSubgroup E hp2 d := ⟨pointAddEquivOfEq hW_eq Q.1, hQ_mem⟩
    intro hbot
    have hm : e₀ Q_sub ∈ (⊥ : AddSubgroup ℤ_[p]) :=
      hbot ▸ ⟨Q_sub, ⟨Q.1, Q.2, rfl⟩, rfl⟩
    rw [AddSubgroup.mem_bot] at hm
    have hQ_eq0 : pointAddEquivOfEq hW_eq Q.1 = 0 :=
      congrArg Subtype.val (e₀.injective (hm.trans (map_zero e₀).symm))
    exact hQ_ne ((pointAddEquivOfEq hW_eq).injective (hQ_eq0.trans (map_zero _).symm))
  obtain ⟨k, hk_eq⟩ :=
    padicInt_closed_addSubgroup_eq_pow H (isClosed_of_isOpen_addSubgroup hH_open) hH_ne
  have hR_not_U : (⟨R, hR⟩ : ramifiedGoodSubgroup E hp2 d) ∉ U := by
    rintro ⟨Q, hQ, hQR⟩
    change pointAddEquivOfEq hW_eq Q = R at hQR
    rcases (mem_formalGroupLevel_iff W_d 1 Nat.one_pos Q).mp hQ with
      rfl | ⟨x, y, hns, rfl, hx_gt, _⟩
    · have hR0 : R = 0 := hQR.symm.trans (pointAddEquivOfEq_zero hW_eq)
      rw [hR0, Point.xCoord_zero, norm_zero] at hRx
      norm_num at hRx
    · have hRx_eq : R.xCoord = x := by
        rw [← hQR, pointAddEquivOfEq_xCoord, Point.xCoord_some]
      rw [hRx_eq] at hRx
      linarith
  have heR_not_H : e₀ ⟨R, hR⟩ ∉ H := by
    rintro ⟨x, hxU, hxe⟩
    exact hR_not_U (e₀.injective hxe ▸ hxU)
  have hk_ne0 : k ≠ 0 := by
    intro hk0
    apply heR_not_H
    change e₀ ⟨R, hR⟩ ∈ (H : Set ℤ_[p])
    rw [hk_eq, hk0, pow_zero]
    exact one_dvd _
  have hk_le1 : k ≤ 1 := by
    have hdlt : ‖d‖ < 1 := padic_norm_lt_one_of_valuation_eq_one hd hdv
    let f : Fin (p + 1) → ZMod p := fun i ↦ cuspCoordMap hdlt (e₀.symm (i.1 : ℤ_[p])).1
    have hcard : Fintype.card (ZMod p) < Fintype.card (Fin (p + 1)) := by
      rw [ZMod.card, Fintype.card_fin]
      omega
    obtain ⟨i, j, hij, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
    obtain ⟨a, b, hab, hbp, hceq⟩ : ∃ a b : ℕ, a < b ∧ b ≤ p ∧
        cuspCoordMap hdlt (e₀.symm (b : ℤ_[p])).1 =
          cuspCoordMap hdlt (e₀.symm (a : ℤ_[p])).1 := by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
      · exact ⟨i.1, j.1, hlt, by omega, hfeq.symm⟩
      · exact ⟨j.1, i.1, hgt, by omega, hfeq⟩
    have hsub_fg :
        pointAddEquivOfEq hW_eq.symm
          ((e₀.symm (b : ℤ_[p])).1 - (e₀.symm (a : ℤ_[p])).1) ∈
            formalGroupLevel W_d 1 Nat.one_pos :=
      sub_mem_formalGroupLevel_of_cuspCoordMap_eq hp2 hd hdv W_d hW_eq
        (e₀.symm (b : ℤ_[p])).2 (e₀.symm (a : ℤ_[p])).2 hceq
    have hsub_U : e₀.symm (b : ℤ_[p]) - e₀.symm (a : ℤ_[p]) ∈ U :=
      ⟨_, hsub_fg, pointAddEquivOfEq_apply_symm hW_eq hW_eq.symm _⟩
    have hba_eq :
        e₀ (e₀.symm (b : ℤ_[p]) - e₀.symm (a : ℤ_[p])) = ((b - a : ℕ) : ℤ_[p]) := by
      rw [map_sub, e₀.apply_symm_apply, e₀.apply_symm_apply, Nat.cast_sub (le_of_lt hab)]
    have hba_H : (((b - a : ℕ) : ℤ_[p])) ∈ (H : Set ℤ_[p]) :=
      ⟨e₀.symm (b : ℤ_[p]) - e₀.symm (a : ℤ_[p]), hsub_U, hba_eq⟩
    rw [hk_eq] at hba_H
    have hnorm := (padicInt_dvd_iff_norm_le k ((b - a : ℕ) : ℤ_[p])).mp hba_H
    rw [PadicInt.coe_natCast] at hnorm
    set m : ℕ := b - a
    have hm_pos : 1 ≤ m := by omega
    rcases lt_or_eq_of_le (show m ≤ p by omega) with hm_lt | hm_eq
    · have hndvd : ¬ p ∣ m := fun hm ↦ by
        have hle := Nat.le_of_dvd hm_pos hm
        omega
      rw [padic_norm_ofNat_eq_one_of_not_dvd hndvd,
        ← zpow_zero (p : ℝ), zpow_le_zpow_iff_right₀ hp1] at hnorm
      omega
    · rw [hm_eq, padic_norm_natCast_eq_inv,
        ← zpow_neg_one, zpow_le_zpow_iff_right₀ hp1] at hnorm
      omega
  have hk1 : k = 1 := by omega
  rw [padicInt_isUnit_iff_not_prime_dvd]
  intro hpdvd
  apply heR_not_H
  change e₀ ⟨R, hR⟩ ∈ (H : Set ℤ_[p])
  rw [hk_eq, hk1, pow_one]
  exact hpdvd

end RamifiedIndexBound

end RamifiedGeneratorCriterion

/-! ### Section 3: Mestre point algebraic and `p`-adic calculations (Case 3) -/

section MestreCase3

variable (E : EllipticModelℤ)

private lemma mestreG_eval_rat (s : ℤ) :
    (((mestreG E).eval s : ℤ) : ℚ) = -(E.a : ℚ) * (E.b : ℚ) * ((s : ℚ) ^ 2 + 1) *
      ((E.b : ℚ) ^ 2 * ((s : ℚ) ^ 4 + (s : ℚ) ^ 2 + 1) ^ 3 +
        (E.a : ℚ) ^ 3 * (s : ℚ) ^ 4 * ((s : ℚ) ^ 2 + 1) ^ 2) := by
  simp only [mestreG, mestreH, mestreN, eval_mul, eval_add, eval_pow, eval_C, eval_X, eval_one]
  push_cast
  ring

private lemma mestre_rat_eq₁ {s : ℤ} (hs : s ≠ 0) (ha : E.a ≠ 0) :
    let sQ : ℚ := (s : ℚ); let D : ℚ := (((mestreG E).eval s : ℤ) : ℚ)
    let x₁ : ℚ := -(E.b : ℚ) * (sQ ^ 4 + sQ ^ 2 + 1) / ((E.a : ℚ) * sQ ^ 2 * (sQ ^ 2 + 1))
    let r₁ : ℚ := 1 / ((E.a : ℚ) ^ 2 * sQ ^ 3 * (sQ ^ 2 + 1) ^ 2)
    x₁ ^ 3 + (E.a : ℚ) * x₁ + (E.b : ℚ) = D * r₁ ^ 2 := by
  intro sQ D x₁ r₁
  have hsQ : sQ ≠ 0 := Int.cast_ne_zero.mpr hs
  have haQ : (E.a : ℚ) ≠ 0 := Int.cast_ne_zero.mpr ha
  have hhQ : sQ ^ 2 + 1 ≠ 0 := by positivity
  dsimp only [D, x₁, r₁]
  rw [mestreG_eval_rat]
  field_simp [haQ, hsQ, hhQ]
  ring

private lemma mestre_rat_eq₂ (s : ℤ) (ha : E.a ≠ 0) :
    let sQ : ℚ := (s : ℚ); let D : ℚ := (((mestreG E).eval s : ℤ) : ℚ)
    let x₂ : ℚ := -(E.b : ℚ) * (sQ ^ 4 + sQ ^ 2 + 1) / ((E.a : ℚ) * (sQ ^ 2 + 1))
    let r₂ : ℚ := 1 / ((E.a : ℚ) ^ 2 * (sQ ^ 2 + 1) ^ 2)
    x₂ ^ 3 + (E.a : ℚ) * x₂ + (E.b : ℚ) = D * r₂ ^ 2 := by
  intro sQ D x₂ r₂
  have haQ : (E.a : ℚ) ≠ 0 := Int.cast_ne_zero.mpr ha
  have hhQ : sQ ^ 2 + 1 ≠ 0 := by positivity
  dsimp only [D, x₂, r₂]
  rw [mestreG_eval_rat]
  field_simp [haQ, hhQ]
  ring

section MestreCase3Padic

variable {p : ℕ} [Fact p.Prime]

private lemma norm_le_one_of_cubic_root
    {e : ℚ_[p]} (he : e ^ 3 + (E.a : ℚ_[p]) * e + (E.b : ℚ_[p]) = 0) : ‖e‖ ≤ 1 := by
  by_contra hgt
  have h1lt : 1 < ‖e‖ := lt_of_not_ge hgt
  have hpos : 0 < ‖e‖ := lt_trans zero_lt_one h1lt
  have h1 : ‖(E.a : ℚ_[p]) * e‖ < ‖e ^ 3‖ := by
    rw [norm_mul, norm_pow]
    have ha := padic_norm_intCast_le_one (p := p) E.a
    nlinarith [sq_pos_of_pos hpos, norm_nonneg e]
  have h2 : ‖(E.b : ℚ_[p])‖ < ‖e ^ 3‖ := by
    rw [norm_pow]
    exact lt_of_le_of_lt (padic_norm_intCast_le_one E.b) (one_lt_pow₀ h1lt (by norm_num))
  have hsum := lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt h1 h2)
  have hlin : (E.a : ℚ_[p]) * e + (E.b : ℚ_[p]) = -(e ^ 3) := by linear_combination he
  rw [hlin, norm_neg] at hsum
  exact lt_irrefl _ hsum

private lemma mestre_zmod_identities
    {e₁ e₂ e₃ t₀ : ZMod p}
    (he₁ : e₁ ≠ 0) (he₂ : e₂ ≠ 0) (he₃ : e₃ ≠ 0) (hsum : e₁ + e₂ + e₃ = 0)
    (hquad : e₁ * e₂ + e₁ * e₃ + e₂ * e₃ = (E.a : ZMod p))
    (hprod : e₁ * e₂ * e₃ = -(E.b : ZMod p)) (htsq : t₀ ^ 2 = e₂ / e₁) :
    t₀ ≠ 0 ∧ t₀ ^ 2 + 1 ≠ 0 ∧ ((mestreG E).map (Int.castRingHom (ZMod p))).eval t₀ = 0 ∧
    -(E.b : ZMod p) * (t₀ ^ 4 + t₀ ^ 2 + 1) = (E.a : ZMod p) * t₀ ^ 2 * (t₀ ^ 2 + 1) * e₁ ∧
    -(E.b : ZMod p) * (t₀ ^ 4 + t₀ ^ 2 + 1) = (E.a : ZMod p) * (t₀ ^ 2 + 1) * e₂ := by
  have ht0_ne : t₀ ≠ 0 := by
    intro h0
    apply div_ne_zero he₂ he₁
    rw [← htsq, h0, zero_pow (by norm_num)]
  have hH_val : t₀ ^ 2 + 1 = -e₃ / e₁ := by
    rw [htsq]
    field_simp [he₁]
    linear_combination hsum
  have hN_val : t₀ ^ 4 + t₀ ^ 2 + 1 = -(E.a : ZMod p) / e₁ ^ 2 := by
    rw [show t₀ ^ 4 = (t₀ ^ 2) ^ 2 by ring, htsq]
    field_simp [he₁]
    linear_combination (e₁ + e₂) * hsum - hquad
  have hQ_zero : ((mestreQ E).map (Int.castRingHom (ZMod p))).eval t₀ = 0 := by
    have hmapC : ∀ n : ℤ, (C n).map (Int.castRingHom (ZMod p)) = C (n : ZMod p) := by
      intro n
      rw [Polynomial.map_C]
      rfl
    dsimp only [mestreQ, mestreN, mestreH]
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, hmapC,
      Polynomial.map_X, Polynomial.map_one, eval_add, eval_mul, eval_pow, eval_C,
      eval_X, eval_one, Int.cast_pow]
    rw [hN_val, hH_val, show t₀ ^ 4 = (t₀ ^ 2) ^ 2 by ring, htsq]
    field_simp [he₁]
    have hprod_sq : (e₁ * e₂ * e₃) ^ 2 = (E.b : ZMod p) ^ 2 := by
      rw [hprod]
      ring
    linear_combination (E.a : ZMod p) ^ 3 * hprod_sq
  have hG_zero : ((mestreG E).map (Int.castRingHom (ZMod p))).eval t₀ = 0 := by
    rw [mestreG_eq, Polynomial.map_mul, Polynomial.eval_mul, hQ_zero, mul_zero]
  have hx₁_id :
      -(E.b : ZMod p) * (t₀ ^ 4 + t₀ ^ 2 + 1) =
        (E.a : ZMod p) * t₀ ^ 2 * (t₀ ^ 2 + 1) * e₁ := by
    rw [hN_val, hH_val, htsq]
    field_simp [he₁]
    linear_combination (E.a : ZMod p) * hprod
  have hx₂_id :
      -(E.b : ZMod p) * (t₀ ^ 4 + t₀ ^ 2 + 1) = (E.a : ZMod p) * (t₀ ^ 2 + 1) * e₂ := by
    rw [hN_val, hH_val]
    field_simp [he₁]
    linear_combination (E.a : ZMod p) * hprod
  exact ⟨ht0_ne, hH_val ▸ div_ne_zero (neg_ne_zero.mpr he₃) he₁,
    hG_zero, hx₁_id, hx₂_id⟩

/-- Chord norm lemma: if `P = (d * x, d² * r / u)` lifts a Mestre point whose `x`-coordinate
reduces to the simple root `e_α` mod `p` (with `‖r‖ = ‖u‖ = 1` and `d = u² D_p`, `v_p(d) = 1`),
and `T = (d * e_α, 0)` is the corresponding `2`-torsion point, then `‖(P - T).xCoord‖ = 1`. -/
private lemma norm_xCoord_sub_twoTorsion_eq_one
    {d D_p u e_α e_β e_γ x r : ℚ_[p]} (hd : d ≠ 0) (hdv : d.valuation = 1)
    (hd_eq : d = u ^ 2 * D_p) (hu_norm : ‖u‖ = 1) (heα_le : ‖e_α‖ ≤ 1)
    (hvieta : (x - e_α) * (x - e_β) * (x - e_γ) = x ^ 3 + (E.a : ℚ_[p]) * x + (E.b : ℚ_[p]))
    (hαβ : ‖e_α - e_β‖ = 1) (hαγ : ‖e_α - e_γ‖ = 1) (hx_near : ‖x - e_α‖ < 1) (hr_norm : ‖r‖ = 1)
    (hx_eq : x ^ 3 + (E.a : ℚ_[p]) * x + (E.b : ℚ_[p]) = D_p * r ^ 2)
    (hnsP : (E.twistCurve d).toAffine.Nonsingular (d * x) (d ^ 2 * r / u))
    (hnsT : (E.twistCurve d).toAffine.Nonsingular (d * e_α) 0) :
    ‖((Point.some (d * x) (d ^ 2 * r / u) hnsP : (E.twistCurve d).toAffine.Point) -
      Point.some (d * e_α) 0 hnsT).xCoord‖ = 1 := by
  have hdlt : ‖d‖ < 1 := padic_norm_lt_one_of_valuation_eq_one hd hdv
  have hD_norm : ‖D_p‖ = ‖d‖ := by
    rw [hd_eq, norm_mul, norm_pow, hu_norm, one_pow, one_mul]
  have hsub_norm : ∀ {e' : ℚ_[p]}, ‖e_α - e'‖ = 1 → ‖x - e'‖ = 1 := by
    intro e' he'
    have hne : ‖e_α - e'‖ ≠ ‖x - e_α‖ := by
      rw [he']
      exact hx_near.ne'
    have hle : ‖x - e_α‖ ≤ ‖e_α - e'‖ := by
      rw [he']
      exact hx_near.le
    rw [show x - e' = (e_α - e') + (x - e_α) by ring,
      IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hne, max_eq_left hle, he']
  have hxα_norm : ‖x - e_α‖ = ‖d‖ := by
    simpa [hsub_norm hαβ, hsub_norm hαγ, hr_norm, hD_norm] using
      congrArg norm (hvieta.trans hx_eq)
  have hx_ne_eα : x ≠ e_α := by
    intro h0
    apply hd
    rw [← norm_eq_zero, ← hxα_norm, h0, sub_self, norm_zero]
  have hdx_ne : d * x ≠ d * e_α := fun h ↦ hx_ne_eα (mul_left_cancel₀ hd h)
  have hnegT :
      -(Point.some (d * e_α) 0 hnsT : (E.twistCurve d).toAffine.Point) =
        Point.some (d * e_α) 0 hnsT := by
    rw [Point.neg_some]
    congr 1
    simp [EllipticModelℤ.twistCurve, WeierstrassCurve.Affine.negY]
  set L := (E.twistCurve d).toAffine.slope (d * x) (d * e_α) (d ^ 2 * r / u) 0
  set x₃ := (E.twistCurve d).toAffine.addX (d * x) (d * e_α) L
  set y₃ := (E.twistCurve d).toAffine.addY (d * x) (d * e_α) (d ^ 2 * r / u) L
  obtain ⟨h₃, hadd⟩ : ∃ h₃,
      (Point.some (d * x) (d ^ 2 * r / u) hnsP : (E.twistCurve d).toAffine.Point) +
        Point.some (d * e_α) 0 hnsT = Point.some x₃ y₃ h₃ :=
    ⟨_, Point.add_some (fun h ↦ hdx_ne h.1)⟩
  rw [sub_eq_add_neg, hnegT, hadd, Point.xCoord_some]
  have hu_ne : u ≠ 0 := by
    intro h0
    simp [h0] at hu_norm
  have hL_eq : L = (d * r) / (u * (x - e_α)) := by
    dsimp only [L]
    rw [WeierstrassCurve.Affine.slope_of_X_ne hdx_ne, sub_zero]
    field_simp [hu_ne, sub_ne_zero.mpr hx_ne_eα, sub_ne_zero.mpr hdx_ne]
  have hL_norm : ‖L‖ = 1 := by
    rw [hL_eq, norm_div, norm_mul, norm_mul, hr_norm, hu_norm, hxα_norm, mul_one, one_mul,
      div_self (norm_ne_zero_iff.mpr hd)]
  have hx_le1 : ‖x‖ ≤ 1 := by
    rw [show x = e_α + (x - e_α) by ring]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le heα_le hx_near.le)
  have htail_lt : ‖-d * x - d * e_α‖ < 1 := by
    rw [show -d * x - d * e_α = -(d * (x + e_α)) by ring, norm_neg, norm_mul]
    have hsum_le : ‖x + e_α‖ ≤ 1 :=
      (IsUltrametricDist.norm_add_le_max x e_α).trans (max_le hx_le1 heα_le)
    exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg d) hsum_le) hdlt
  have hx₃_eq : x₃ = L ^ 2 + (-d * x - d * e_α) := by
    simp [x₃, WeierstrassCurve.Affine.addX, EllipticModelℤ.twistCurve]
    ring
  have hL2_norm : ‖L ^ 2‖ = 1 := by
    rw [norm_pow, hL_norm, one_pow]
  have hne_tail : ‖L ^ 2‖ ≠ ‖-d * x - d * e_α‖ := by
    rw [hL2_norm]
    exact htail_lt.ne'
  have hle_tail : ‖-d * x - d * e_α‖ ≤ ‖L ^ 2‖ := by
    rw [hL2_norm]
    exact htail_lt.le
  rw [hx₃_eq, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hne_tail,
    max_eq_left hle_tail, hL2_norm]

/-- Reduces the three `ℚ_[p]` Vieta identities for integral cubic roots modulo `p`. -/
private lemma vieta_padicInt_toZMod
    {e₁ e₂ e₃ : ℤ_[p]}
    (hsum : (e₁ : ℚ_[p]) + (e₂ : ℚ_[p]) + (e₃ : ℚ_[p]) = 0)
    (hquad : (e₁ : ℚ_[p]) * (e₂ : ℚ_[p]) + (e₁ : ℚ_[p]) * (e₃ : ℚ_[p]) +
      (e₂ : ℚ_[p]) * (e₃ : ℚ_[p]) = (E.a : ℚ_[p]))
    (hprod : (e₁ : ℚ_[p]) * (e₂ : ℚ_[p]) * (e₃ : ℚ_[p]) = -(E.b : ℚ_[p])) :
    e₁.toZMod + e₂.toZMod + e₃.toZMod = 0 ∧
    e₁.toZMod * e₂.toZMod + e₁.toZMod * e₃.toZMod +
      e₂.toZMod * e₃.toZMod = (E.a : ZMod p) ∧
    e₁.toZMod * e₂.toZMod * e₃.toZMod = -(E.b : ZMod p) := by
  have hsum_zmod : e₁.toZMod + e₂.toZMod + e₃.toZMod = 0 := by
    have hZ : e₁ + e₂ + e₃ = 0 := by
      ext
      simpa using hsum
    simpa [map_add] using congrArg PadicInt.toZMod hZ
  have hquad_zmod :
      e₁.toZMod * e₂.toZMod + e₁.toZMod * e₃.toZMod +
        e₂.toZMod * e₃.toZMod = (E.a : ZMod p) := by
    have hZ : e₁ * e₂ + e₁ * e₃ + e₂ * e₃ = (E.a : ℤ_[p]) := by
      ext
      simpa using hquad
    simpa [map_add, map_mul, map_intCast] using congrArg PadicInt.toZMod hZ
  have hprod_zmod : e₁.toZMod * e₂.toZMod * e₃.toZMod = -(E.b : ZMod p) := by
    have hZ : e₁ * e₂ * e₃ = -(E.b : ℤ_[p]) := by
      ext
      simpa using hprod
    simpa [map_mul, map_neg, map_intCast] using congrArg PadicInt.toZMod hZ
  exact ⟨hsum_zmod, hquad_zmod, hprod_zmod⟩

end MestreCase3Padic

section MestreCase3Main

variable {p : ℕ} [Fact p.Prime] (hp7 : 7 < p) (hgood : E.HasGoodReductionAt p)
  (hab : ¬ ((p : ℤ) ∣ E.a * E.b)) {d : ℚ_[p]} (hd : d ≠ 0) (hdv : d.valuation = 1)
include hp7 hgood hab hd hdv

/-- Given a cyclic ordering `(e_α, e_β, e_γ)` of the three integral roots of `X³ + a X + b = 0`
over `ℤ_[p]` such that `ē_β / ē_α = t₀²` in `ZMod p`, constructs `D = g(s) ∈ ℚˣ` with
`IsSquare (d / D)` and `IsPadicDenseTwist E p D`. -/
private lemma pannekoek_case3_ordered
    (e_α' e_β' e_γ' : ℤ_[p]) (t₀ : ZMod p)
    (hsum : (e_α' : ℚ_[p]) + (e_β' : ℚ_[p]) + (e_γ' : ℚ_[p]) = 0)
    (hquad : (e_α' : ℚ_[p]) * (e_β' : ℚ_[p]) + (e_α' : ℚ_[p]) * (e_γ' : ℚ_[p]) +
      (e_β' : ℚ_[p]) * (e_γ' : ℚ_[p]) = (E.a : ℚ_[p]))
    (hprod : (e_α' : ℚ_[p]) * (e_β' : ℚ_[p]) * (e_γ' : ℚ_[p]) = -(E.b : ℚ_[p]))
    (heα_ne : e_α'.toZMod ≠ 0) (heβ_ne : e_β'.toZMod ≠ 0) (heγ_ne : e_γ'.toZMod ≠ 0)
    (hαβ_ne : e_α'.toZMod ≠ e_β'.toZMod) (hβγ_ne : e_β'.toZMod ≠ e_γ'.toZMod)
    (hγα_ne : e_γ'.toZMod ≠ e_α'.toZMod) (htsq : t₀ ^ 2 = e_β'.toZMod / e_α'.toZMod) :
    ∃ D : ℚ, D ≠ 0 ∧ IsSquare (d / (D : ℚ_[p])) ∧ IsPadicDenseTwist E p D := by
  have hp2 : p ≠ 2 := by omega
  have hpa : ¬ ((p : ℤ) ∣ E.a) := fun h ↦ hab (dvd_mul_of_dvd_left h E.b)
  have hpb : ¬ ((p : ℤ) ∣ E.b) := fun h ↦ hab (dvd_mul_of_dvd_right h E.a)
  have ha_ne0 : E.a ≠ 0 := fun h ↦ hpa (h ▸ dvd_zero _)
  have ha_zmod : (E.a : ZMod p) ≠ 0 :=
    fun h ↦ hpa ((ZMod.intCast_zmod_eq_zero_iff_dvd E.a p).mp h)
  have hbad_not_dvd := not_dvd_mestreBadConst_of_good (by omega) hgood hpa hpb
  have hbad_zmod := mestreBadConst_zmod_ne_zero_of_not_dvd hbad_not_dvd
  -- Step 1: reduce Vieta and Mestre identities modulo `p`
  obtain ⟨hsum_zmod, hquad_zmod, hprod_zmod⟩ :=
    vieta_padicInt_toZMod E hsum hquad hprod
  obtain ⟨ht0_ne, hH_ne, hG_zero, hx₁_zmod, hx₂_zmod⟩ :=
    mestre_zmod_identities E heα_ne heβ_ne heγ_ne
      hsum_zmod hquad_zmod hprod_zmod htsq
  have hG'_ne : (((mestreG E).map (Int.castRingHom (ZMod p))).derivative).eval t₀ ≠ 0 := by
    have hG_sep := separable_mestreG_map E hbad_zmod
    rw [Polynomial.separable_def] at hG_sep
    obtain ⟨U, V, hUV⟩ := hG_sep
    have hev := congrArg (Polynomial.eval t₀) hUV
    rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul,
      Polynomial.eval_one, hG_zero, mul_zero, zero_add] at hev
    intro h0
    rw [h0, mul_zero] at hev
    exact zero_ne_one hev
  -- Step 2: lift `t₀` to `s ∈ ℤ` so `D = g(s) = p * m_s` satisfies `d = u² * D`
  obtain ⟨u_d, hu_d_eq⟩ := Padic.exists_eq_zpow_valuation_mul hd
  rw [hdv, zpow_one] at hu_d_eq
  have hu_d_zmod_ne : (u_d : ℤ_[p]).toZMod ≠ 0 :=
    fun h ↦ ((padicInt_toZMod_eq_zero_iff _).mp h) u_d.isUnit
  let s_base : ℤ := (t₀.val : ℤ)
  have hs_base_mod : (s_base : ZMod p) = t₀ := by simp [s_base]
  obtain ⟨q₀, hq₀⟩ : (p : ℤ) ∣ (mestreG E).eval s_base := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, eval_intCast_zmod, hs_base_mod]
    exact hG_zero
  set g'₀ : ZMod p := (((mestreG E).derivative.eval s_base : ℤ) : ZMod p)
  have hg'₀_eq :
      g'₀ = (((mestreG E).map (Int.castRingHom (ZMod p))).derivative).eval t₀ := by
    dsimp only [g'₀]
    rw [eval_intCast_zmod, hs_base_mod, Polynomial.derivative_map]
  have hg'₀_ne : g'₀ ≠ 0 := by
    rwa [hg'₀_eq]
  let k : ℤ := (((((u_d : ℤ_[p]).toZMod - (q₀ : ZMod p)) / g'₀).val) : ℤ)
  let s : ℤ := s_base + (p : ℤ) * k
  have hs_mod : (s : ZMod p) = t₀ := by simp [s, hs_base_mod]
  have hs_ne0 : s ≠ 0 := fun h0 ↦ ht0_ne (by rw [← hs_mod, h0, Int.cast_zero])
  obtain ⟨R_tay, hR_tay⟩ := poly_eval_add_mul_mod_sq (mestreG E) s_base (p : ℤ) k
  let m_s : ℤ := q₀ + k * (mestreG E).derivative.eval s_base + (p : ℤ) * R_tay
  have hGs_eq : (mestreG E).eval s = (p : ℤ) * m_s := by
    dsimp [s, m_s]
    rw [hR_tay, hq₀]
    ring
  have hms_mod : (m_s : ZMod p) = (u_d : ℤ_[p]).toZMod := by
    dsimp [m_s, k]
    push_cast
    rw [ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val,
      div_mul_cancel₀ _ hg'₀_ne, add_sub_cancel]
  have hms_ndvd : ¬ ((p : ℤ) ∣ m_s) := by
    rwa [← ZMod.intCast_zmod_eq_zero_iff_dvd, hms_mod]
  have hms_ne0 : m_s ≠ 0 := fun h ↦ hms_ndvd (h ▸ dvd_zero _)
  let D : ℚ := (((mestreG E).eval s : ℤ) : ℚ)
  have hD_cast : (D : ℚ_[p]) = (p : ℚ_[p]) * (m_s : ℚ_[p]) := by
    dsimp [D]
    rw [hGs_eq]
    push_cast
    rfl
  have hp_ne0 : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hD_ne : D ≠ 0 := by
    dsimp [D]
    rw [hGs_eq]
    exact Int.cast_ne_zero.mpr (mul_ne_zero hp_ne0 hms_ne0)
  have hD_p_ne : (D : ℚ_[p]) ≠ 0 := by
    apply Int.cast_ne_zero.mpr
    dsimp [D]
    rw [hGs_eq]
    exact mul_ne_zero hp_ne0 hms_ne0
  have hms_zmod_ne : ((m_s : ℤ_[p]).toZMod ≠ 0) := by
    simpa [map_intCast, hms_mod] using hu_d_zmod_ne
  have hud_mod : (u_d : ℤ_[p]).toZMod = (m_s : ℤ_[p]).toZMod * 1 ^ 2 := by
    simp [hms_mod]
  obtain ⟨u_int, ⟨hu_zmod, hu_mul⟩, _⟩ :=
    padicInt_hensel_sq_mul_unique hp2 (m_s : ℤ_[p]) hms_zmod_ne 1 one_ne_zero
      (u_d : ℤ_[p]) hud_mod
  let u : ℚ_[p] := (u_int : ℚ_[p])
  have hd_eq : d = u ^ 2 * (D : ℚ_[p]) := by
    have hm : (m_s : ℚ_[p]) * u ^ 2 = ((u_d : ℤ_[p]) : ℚ_[p]) := by
      simpa using congrArg ((↑) : ℤ_[p] → ℚ_[p]) hu_mul
    rw [hu_d_eq, ← hm, hD_cast]
    ring
  have hu_ne : u ≠ 0 := by
    intro h0
    apply hd
    rw [hd_eq, h0]
    ring
  have hu_zmod_ne : u_int.toZMod ≠ 0 := by simp [hu_zmod]
  have hu_norm : ‖u‖ = 1 :=
    (padicInt_isUnit_iff_norm_eq_one u_int).mp
      (not_not.mp ((padicInt_toZMod_eq_zero_iff u_int).not.mp hu_zmod_ne))
  -- Step 3: construct rational Mestre points `Q₁, Q₂` and map them to `E_d(ℚ_p)`
  let sQ : ℚ := (s : ℚ)
  have hsQ_ne : sQ ≠ 0 := Int.cast_ne_zero.mpr hs_ne0
  have haQ_ne : (E.a : ℚ) ≠ 0 := Int.cast_ne_zero.mpr ha_ne0
  have hhQ_ne : sQ ^ 2 + 1 ≠ 0 := by positivity
  let x₁ : ℚ := -(E.b : ℚ) * (sQ ^ 4 + sQ ^ 2 + 1) / ((E.a : ℚ) * sQ ^ 2 * (sQ ^ 2 + 1))
  let r₁ : ℚ := 1 / ((E.a : ℚ) ^ 2 * sQ ^ 3 * (sQ ^ 2 + 1) ^ 2)
  let x₂ : ℚ := -(E.b : ℚ) * (sQ ^ 4 + sQ ^ 2 + 1) / ((E.a : ℚ) * (sQ ^ 2 + 1))
  let r₂ : ℚ := 1 / ((E.a : ℚ) ^ 2 * (sQ ^ 2 + 1) ^ 2)
  have hr₁_ne : r₁ ≠ 0 :=
    div_ne_zero one_ne_zero
      (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 haQ_ne) (pow_ne_zero 3 hsQ_ne))
        (pow_ne_zero 2 hhQ_ne))
  have hr₂_ne : r₂ ≠ 0 :=
    div_ne_zero one_ne_zero (mul_ne_zero (pow_ne_zero 2 haQ_ne) (pow_ne_zero 2 hhQ_ne))
  have hm₁ := mestre_rat_eq₁ E hs_ne0 ha_ne0
  have hm₂ := mestre_rat_eq₂ E s ha_ne0
  have hQ_ns : ∀ (xr rr : ℚ), rr ≠ 0 →
      xr ^ 3 + (E.a : ℚ) * xr + (E.b : ℚ) = D * rr ^ 2 →
      (E.twistCurve D).toAffine.Nonsingular (D * xr) (D ^ 2 * rr) := by
    intro xr rr hrr heq
    refine ⟨?_, Or.inr ?_⟩
    · simp only [EllipticModelℤ.twistCurve, WeierstrassCurve.Affine.equation_iff]
      rw [show (D ^ 2 * rr) ^ 2 = D ^ 3 * (D * rr ^ 2) by ring, ← heq]
      ring
    · simp only [EllipticModelℤ.twistCurve, WeierstrassCurve.Affine.polynomialY,
        Polynomial.evalEval]
      have hne : (2 : ℚ) * (D ^ 2 * rr) ≠ 0 :=
        mul_ne_zero (by norm_num) (mul_ne_zero (pow_ne_zero 2 hD_ne) hrr)
      simpa using hne
  let Q₁ : (E.twistCurve D).toAffine.Point :=
    .some (D * x₁) (D ^ 2 * r₁) (hQ_ns x₁ r₁ hr₁_ne hm₁)
  let Q₂ : (E.twistCurve D).toAffine.Point :=
    .some (D * x₂) (D ^ 2 * r₂) (hQ_ns x₂ r₂ hr₂_ne hm₂)
  have h_base := twistCurve_baseChange_field_eq E ℚ ℚ_[p] D
  let φ_eq := pointContinuousAddEquivOfEq h_base
  let φ_tw := twistPointContinuousAddEquiv E hD_p_ne hd_eq hu_ne
  let e_total := φ_eq.trans φ_tw
  let φHom : (E.twistCurve D).toAffine.Point →+ (E.twistCurve d).toAffine.Point :=
    φ_tw.toAddMonoidHom.comp
      (φ_eq.toAddMonoidHom.comp (Point.baseChange ℚ ℚ_[p] (W' := (E.twistCurve D).toAffine)))
  have hφ_coords : ∀ (xr rr : ℚ)
      (hns : (E.twistCurve D).toAffine.Nonsingular (D * xr) (D ^ 2 * rr)),
      ∃ hnsP : (E.twistCurve d).toAffine.Nonsingular
          (d * (xr : ℚ_[p])) (d ^ 2 * (rr : ℚ_[p]) / u),
        φHom (.some (D * xr) (D ^ 2 * rr) hns) =
          .some (d * (xr : ℚ_[p])) (d ^ 2 * (rr : ℚ_[p]) / u) hnsP := by
    intro xr rr hns
    obtain ⟨h1_bc, h1_eq⟩ : ∃ h1_bc,
        (Point.baseChange ℚ ℚ_[p] (W' := (E.twistCurve D).toAffine))
          (.some (D * xr) (D ^ 2 * rr) hns) =
          .some (algebraMap ℚ ℚ_[p] (D * xr)) (algebraMap ℚ ℚ_[p] (D ^ 2 * rr)) h1_bc :=
      ⟨_, Point.map_some (W' := (E.twistCurve D).toAffine) (Algebra.ofId ℚ ℚ_[p]) hns⟩
    have h1_ns : (E.twistCurve (D : ℚ_[p])).toAffine.Nonsingular
        ((D : ℚ_[p]) * xr) ((D : ℚ_[p]) ^ 2 * rr) :=
      h_base ▸ by simpa [map_mul, map_pow, eq_ratCast] using h1_bc
    have h1 : φ_eq (Point.baseChange ℚ ℚ_[p] (W' := (E.twistCurve D).toAffine)
          (.some (D * xr) (D ^ 2 * rr) hns)) =
        .some ((D : ℚ_[p]) * xr) ((D : ℚ_[p]) ^ 2 * rr) h1_ns := by
      rw [h1_eq, pointContinuousAddEquivOfEq_apply]
      have hcast : ∀ {W₁ W₂ : WeierstrassCurve ℚ_[p]} (h : W₁ = W₂)
          {x y : ℚ_[p]} (hns₁ : W₁.toAffine.Nonsingular x y),
          AddEquiv.cast (M := fun V : WeierstrassCurve ℚ_[p] ↦ V.toAffine.Point)
            h (.some x y hns₁) = .some x y (h ▸ hns₁) := by
        intro W₁ W₂ h x y hns₁
        subst h
        rfl
      rw [hcast h_base]
      congr 1
    obtain ⟨h2', h2⟩ := twistPointAddEquiv_some E hD_p_ne hd_eq hu_ne h1_ns
    have hX : u ^ 2 * ((D : ℚ_[p]) * xr) = d * xr := by
      rw [hd_eq]
      ring
    have hY : u ^ 3 * ((D : ℚ_[p]) ^ 2 * rr) = d ^ 2 * rr / u := by
      rw [hd_eq]
      field_simp [hu_ne]
    refine ⟨hX ▸ hY ▸ h2', ?_⟩
    change φ_tw (φ_eq (Point.baseChange ℚ ℚ_[p] (W' := (E.twistCurve D).toAffine)
      (.some (D * xr) (D ^ 2 * rr) hns))) = _
    rw [h1, show (φ_tw : _ → _) = twistPointAddEquiv E hD_p_ne hd_eq hu_ne from rfl, h2]
    congr 1
  obtain ⟨hnsP₁, hP₁_eq⟩ := hφ_coords x₁ r₁ (hQ_ns x₁ r₁ hr₁_ne hm₁)
  obtain ⟨hnsP₂, hP₂_eq⟩ := hφ_coords x₂ r₂ (hQ_ns x₂ r₂ hr₂_ne hm₂)
  set P₁ := φHom Q₁
  set P₂ := φHom Q₂
  -- Step 4: construct `2`-torsion points `T_α, T_β` and check `‖(Pᵢ - Tᵢ).xCoord‖ = 1`
  have hvieta_all : ∀ t : ℚ_[p],
      (t - (e_α' : ℚ_[p])) * (t - (e_β' : ℚ_[p])) * (t - (e_γ' : ℚ_[p])) =
        t ^ 3 + (E.a : ℚ_[p]) * t + (E.b : ℚ_[p]) :=
    fun t ↦ by linear_combination -t ^ 2 * hsum + t * hquad - hprod
  have hdiff_norm :
      ∀ {a b : ℤ_[p]}, a.toZMod ≠ b.toZMod → ‖(a : ℚ_[p]) - (b : ℚ_[p])‖ = 1 := by
    intro a b hab'
    have hne : (a - b).toZMod ≠ 0 := by
      rw [map_sub]
      exact sub_ne_zero.mpr hab'
    rw [ne_eq, padicInt_toZMod_eq_zero_iff, padicInt_isUnit_iff_norm_eq_one] at hne
    simpa using not_not.mp hne
  have hαβ_norm := hdiff_norm hαβ_ne
  have hαγ_norm := hdiff_norm hγα_ne.symm
  have hβγ_norm := hdiff_norm hβγ_ne
  have hq_ne_of : ∀ {a b : ℚ_[p]}, ‖a - b‖ = 1 → a ≠ b := fun h1 h ↦ by simp [h] at h1
  have hnsT : ∀ (ea eb ec : ℚ_[p]), ea + eb + ec = 0 →
      ea * eb + ea * ec + eb * ec = (E.a : ℚ_[p]) → ea * eb * ec = -(E.b : ℚ_[p]) →
      ea ≠ eb → ea ≠ ec → (E.twistCurve d).toAffine.Nonsingular (d * ea) 0 := by
    intro ea eb ec hs1 hs2 hs3 hab' hac'
    refine ⟨?_, Or.inl ?_⟩
    · simp only [EllipticModelℤ.twistCurve, WeierstrassCurve.Affine.equation_iff]
      have hcub : ea ^ 3 + (E.a : ℚ_[p]) * ea + (E.b : ℚ_[p]) = 0 := by
        linear_combination ea ^ 2 * hs1 - ea * hs2 + hs3
      linear_combination -d ^ 3 * hcub
    · simp [EllipticModelℤ.twistCurve, WeierstrassCurve.Affine.polynomialX, Polynomial.evalEval]
      have hderiv_eq : 3 * ea ^ 2 + (E.a : ℚ_[p]) = (ea - eb) * (ea - ec) := by
        linear_combination 2 * ea * hs1 - hs2
      intro h0
      have hne0 : -(d ^ 2 * ((ea - eb) * (ea - ec))) ≠ 0 :=
        neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 2 hd)
          (mul_ne_zero (sub_ne_zero.mpr hab') (sub_ne_zero.mpr hac')))
      exact hne0 (by linear_combination h0 + d ^ 2 * hderiv_eq)
  have hnsTα := hnsT _ _ _ hsum hquad hprod (hq_ne_of hαβ_norm) (hq_ne_of hαγ_norm)
  have hnsTβ := hnsT _ _ _ (by linear_combination hsum) (by linear_combination hquad)
    (by linear_combination hprod) (hq_ne_of hαβ_norm).symm (hq_ne_of hβγ_norm)
  let T_α : (E.twistCurve d).toAffine.Point := .some (d * (e_α' : ℚ_[p])) 0 hnsTα
  let T_β : (E.twistCurve d).toAffine.Point := .some (d * (e_β' : ℚ_[p])) 0 hnsTβ
  have hT_two : ∀ (e : ℚ_[p]) (hns : (E.twistCurve d).toAffine.Nonsingular (d * e) 0),
      (Point.some (d * e) 0 hns : (E.twistCurve d).toAffine.Point) ∈
        torsionSubgroup (E.twistCurve d) 2 := by
    intro e hns
    change (2 : ℕ) • (Point.some (d * e) 0 hns : (E.twistCurve d).toAffine.Point) = 0
    rw [two_nsmul, Point.some_add_self_eq_zero_iff hns]
    simp [EllipticModelℤ.twistCurve, WeierstrassCurve.Affine.polynomialY, Polynomial.evalEval]
  have hTα_2 := hT_two _ hnsTα
  have hTβ_2 := hT_two _ hnsTβ
  have hTα_ne0 : T_α ≠ 0 := by simp [T_α]
  have hTβ_ne0 : T_β ≠ 0 := by simp [T_β]
  have hTαβ_ne : T_α ≠ T_β := fun h ↦
    hq_ne_of hαβ_norm
      (mul_left_cancel₀ hd (by simpa [T_α, T_β] using congrArg Point.xCoord h))
  have hint1 : ∀ {z : ℤ}, (z : ZMod p) ≠ 0 → ‖(z : ℚ_[p])‖ = 1 :=
    fun hz ↦ padic_norm_intCast_eq_one_of_not_dvd (by rwa [← ZMod.intCast_zmod_eq_zero_iff_dvd])
  have hden₁_zmod : ((E.a * s ^ 2 * (s ^ 2 + 1) : ℤ) : ZMod p) ≠ 0 := by
    push_cast
    rw [hs_mod]
    exact mul_ne_zero (mul_ne_zero ha_zmod (pow_ne_zero 2 ht0_ne)) hH_ne
  have hden₁_norm : ‖((E.a * s ^ 2 * (s ^ 2 + 1) : ℤ) : ℚ_[p])‖ = 1 := hint1 hden₁_zmod
  have hden₂_zmod : ((E.a * (s ^ 2 + 1) : ℤ) : ZMod p) ≠ 0 := by
    push_cast
    rw [hs_mod]
    exact mul_ne_zero ha_zmod hH_ne
  have hden₂_norm : ‖((E.a * (s ^ 2 + 1) : ℤ) : ℚ_[p])‖ = 1 := hint1 hden₂_zmod
  have hr₁_norm : ‖(r₁ : ℚ_[p])‖ = 1 := by
    have hr₁_eq :
        (r₁ : ℚ_[p]) = 1 / ((E.a ^ 2 * s ^ 3 * (s ^ 2 + 1) ^ 2 : ℤ) : ℚ_[p]) := by
      dsimp [r₁, sQ]
      push_cast
      rfl
    have hden_ne : ((E.a ^ 2 * s ^ 3 * (s ^ 2 + 1) ^ 2 : ℤ) : ZMod p) ≠ 0 := by
      push_cast
      rw [hs_mod]
      exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 ha_zmod) (pow_ne_zero 3 ht0_ne))
        (pow_ne_zero 2 hH_ne)
    rw [hr₁_eq, norm_div, norm_one, hint1 hden_ne, div_one]
  have hr₂_norm : ‖(r₂ : ℚ_[p])‖ = 1 := by
    have hr₂_eq : (r₂ : ℚ_[p]) = 1 / ((E.a ^ 2 * (s ^ 2 + 1) ^ 2 : ℤ) : ℚ_[p]) := by
      dsimp [r₂, sQ]
      push_cast
      rfl
    have hden_ne : ((E.a ^ 2 * (s ^ 2 + 1) ^ 2 : ℤ) : ZMod p) ≠ 0 := by
      push_cast
      rw [hs_mod]
      exact mul_ne_zero (pow_ne_zero 2 ha_zmod) (pow_ne_zero 2 hH_ne)
    rw [hr₂_eq, norm_div, norm_one, hint1 hden_ne, div_one]
  have hnear : ∀ (num den : ℤ) (e' : ℤ_[p]), ‖(den : ℚ_[p])‖ = 1 →
      ((num : ZMod p) = (den : ZMod p) * e'.toZMod) →
      ‖(num : ℚ_[p]) / (den : ℚ_[p]) - (e' : ℚ_[p])‖ < 1 := by
    intro num den e' hden hmod
    have hden_ne : (den : ℚ_[p]) ≠ 0 := fun h0 ↦ by simp [h0] at hden
    have hdiv_eq :
        (num : ℚ_[p]) / (den : ℚ_[p]) - (e' : ℚ_[p]) =
          ((num : ℚ_[p]) - (den : ℚ_[p]) * (e' : ℚ_[p])) / (den : ℚ_[p]) := by
      field_simp [hden_ne]
    rw [hdiv_eq, norm_div, hden, div_one]
    have h0 : ((num : ℤ_[p]) - (den : ℤ_[p]) * e').toZMod = 0 := by simp [hmod]
    rw [padicInt_toZMod_eq_zero_iff, padicInt_isUnit_iff_norm_eq_one] at h0
    exact lt_of_le_of_ne (PadicInt.norm_le_one ((num : ℤ_[p]) - (den : ℤ_[p]) * e')) h0
  have hx₁_near : ‖(x₁ : ℚ_[p]) - (e_α' : ℚ_[p])‖ < 1 := by
    have hx₁_eq :
        (x₁ : ℚ_[p]) =
          ((-E.b * (s ^ 4 + s ^ 2 + 1) : ℤ) : ℚ_[p]) /
            ((E.a * s ^ 2 * (s ^ 2 + 1) : ℤ) : ℚ_[p]) := by
      dsimp [x₁, sQ]
      push_cast
      rfl
    have hx₁_mod :
        ((-E.b * (s ^ 4 + s ^ 2 + 1) : ℤ) : ZMod p) =
          ((E.a * s ^ 2 * (s ^ 2 + 1) : ℤ) : ZMod p) * e_α'.toZMod := by
      push_cast
      rw [hs_mod]
      exact hx₁_zmod
    rw [hx₁_eq]
    exact hnear _ _ e_α' hden₁_norm hx₁_mod
  have hx₂_near : ‖(x₂ : ℚ_[p]) - (e_β' : ℚ_[p])‖ < 1 := by
    have hx₂_eq :
        (x₂ : ℚ_[p]) =
          ((-E.b * (s ^ 4 + s ^ 2 + 1) : ℤ) : ℚ_[p]) /
            ((E.a * (s ^ 2 + 1) : ℤ) : ℚ_[p]) := by
      dsimp [x₂, sQ]
      push_cast
      rfl
    have hx₂_mod :
        ((-E.b * (s ^ 4 + s ^ 2 + 1) : ℤ) : ZMod p) =
          ((E.a * (s ^ 2 + 1) : ℤ) : ZMod p) * e_β'.toZMod := by
      push_cast
      rw [hs_mod]
      exact hx₂_zmod
    rw [hx₂_eq]
    exact hnear _ _ e_β' hden₂_norm hx₂_mod
  let R₁ := P₁ - T_α
  let R₂ := P₂ - T_β
  have hR₁_norm : ‖R₁.xCoord‖ = 1 := by
    dsimp only [R₁, T_α]
    rw [hP₁_eq]
    exact norm_xCoord_sub_twoTorsion_eq_one E hd hdv hd_eq hu_norm
      (PadicInt.norm_le_one e_α') (hvieta_all (x₁ : ℚ_[p]))
      hαβ_norm hαγ_norm hx₁_near hr₁_norm (by exact_mod_cast hm₁) hnsP₁ hnsTα
  have hR₂_norm : ‖R₂.xCoord‖ = 1 := by
    dsimp only [R₂, T_β]
    rw [hP₂_eq]
    exact norm_xCoord_sub_twoTorsion_eq_one E hd hdv hd_eq hu_norm
      (PadicInt.norm_le_one e_β') (by linear_combination hvieta_all (x₂ : ℚ_[p]))
      (norm_sub_rev (e_β' : ℚ_[p]) (e_α' : ℚ_[p]) ▸ hαβ_norm) hβγ_norm
      hx₂_near hr₂_norm (by exact_mod_cast hm₂) hnsP₂ hnsTβ
  -- Step 5: deduce `H = ⊤` and hence `IsPadicDenseTwist E p D`
  let E₀ := ramifiedGoodSubgroup E hp2 d
  have hR₁_E₀ : R₁ ∈ E₀ :=
    (mem_ramifiedGoodSubgroup_iff_norm hp2 hd hdv R₁).mpr (Or.inr hR₁_norm.symm.le)
  have hR₂_E₀ : R₂ ∈ E₀ :=
    (mem_ramifiedGoodSubgroup_iff_norm hp2 hd hdv R₂).mpr (Or.inr hR₂_norm.symm.le)
  let e₀ := ramifiedGoodSubgroupEquivPadicInt E hp2 d hd hdv (Or.inl ⟨by omega, hgood⟩)
  have hR₁_unit :=
    isUnit_ramifiedEquiv_of_norm_xCoord_eq_one hp2 hd hdv e₀ hR₁_E₀ hR₁_norm
  let H := (φHom.range).topologicalClosure
  have hP₁_H : P₁ ∈ H := AddSubgroup.le_topologicalClosure _ ⟨Q₁, rfl⟩
  have hP₂_H : P₂ ∈ H := AddSubgroup.le_topologicalClosure _ ⟨Q₂, rfl⟩
  have h2R₁_H : (2 : ℤ) • R₁ ∈ H := by
    have h2eq : (2 : ℤ) • R₁ = (2 : ℤ) • P₁ := by
      dsimp [R₁]
      rw [zsmul_sub, show (2 : ℤ) • T_α = (2 : ℕ) • T_α from rfl, hTα_2, sub_zero]
    rw [h2eq]
    exact H.zsmul_mem hP₁_H 2
  have h2R₁_unit : IsUnit (e₀ ⟨(2 : ℤ) • R₁, E₀.zsmul_mem hR₁_E₀ 2⟩) := by
    have hsub :
        (⟨(2 : ℤ) • R₁, E₀.zsmul_mem hR₁_E₀ 2⟩ : E₀) =
          (2 : ℤ) • ⟨R₁, hR₁_E₀⟩ := rfl
    rw [hsub, map_zsmul, zsmul_eq_mul]
    exact (padicInt_isUnit_two hp2).mul hR₁_unit
  have hE₀_le_H : E₀ ≤ H :=
    dense_zmultiples_in_subgroup e₀ (Q := ⟨(2 : ℤ) • R₁, E₀.zsmul_mem hR₁_E₀ 2⟩)
      h2R₁_unit (AddSubgroup.isClosed_topologicalClosure _) h2R₁_H
  have hTα_eq : T_α = P₁ - R₁ := by
    dsimp [R₁]
    abel
  have hTα_H : T_α ∈ H := hTα_eq ▸ H.sub_mem hP₁_H (hE₀_le_H hR₁_E₀)
  have hTβ_eq : T_β = P₂ - R₂ := by
    dsimp [R₂]
    abel
  have hTβ_H : T_β ∈ H := hTβ_eq ▸ H.sub_mem hP₂_H (hE₀_le_H hR₂_E₀)
  have hH_top : H = ⊤ := by
    rw [eq_top_iff]
    intro P _
    obtain ⟨R, hR, T, hT, rfl⟩ := ramified_split_exists E hp2 hgood hd hdv e₀ P
    refine H.add_mem (hE₀_le_H hR) ?_
    rcases twoTorsion_card_le_four two_ne_zero E d
        hTα_2 hTβ_2 hT hTα_ne0 hTβ_ne0 hTαβ_ne with
      rfl | rfl | rfl | rfl
    · exact H.zero_mem
    · exact hTα_H
    · exact hTβ_H
    · exact H.add_mem hTα_H hTβ_H
  refine ⟨D, hD_ne, ⟨u, by rw [hd_eq, mul_div_cancel_right₀ _ hD_p_ne, sq]⟩, ?_⟩
  have himg :
      e_total '' Set.range (Point.baseChange ℚ ℚ_[p] (W' := (E.twistCurve D).toAffine)) =
        (φHom.range : Set (E.twistCurve d).toAffine.Point) := by
    ext P
    constructor
    · rintro ⟨_, ⟨Q, rfl⟩, rfl⟩
      exact ⟨Q, rfl⟩
    · rintro ⟨Q, rfl⟩
      exact ⟨Point.baseChange ℚ ℚ_[p] Q, ⟨Q, rfl⟩, rfl⟩
  have hdense : Dense
      (e_total '' Set.range (Point.baseChange ℚ ℚ_[p] (W' := (E.twistCurve D).toAffine))) := by
    rw [himg, dense_iff_closure_eq]
    change (H : Set (E.twistCurve d).toAffine.Point) = Set.univ
    rw [hH_top]
    rfl
  exact (homeomorph_dense_image e_total.toHomeomorph _).mp hdense

/-- Case 3: `E_d(ℚ_p)[2]` has two distinct nonzero points `T₁, T₂`. -/
private lemma pannekoek_case3_full_twoTorsion
    {T₁ T₂ : (E.twistCurve d).toAffine.Point}
    (hT₁_2 : T₁ ∈ torsionSubgroup (E.twistCurve d) 2) (hT₂_2 : T₂ ∈ torsionSubgroup (E.twistCurve d) 2)
    (hT₁_ne0 : T₁ ≠ 0) (hT₂_ne0 : T₂ ≠ 0) (hT₁₂_ne : T₁ ≠ T₂) :
    ∃ D : ℚ, D ≠ 0 ∧ IsSquare (d / (D : ℚ_[p])) ∧ IsPadicDenseTwist E p D := by
  have hp_gt2 : 2 < p := by omega
  cases T₁ with
  | zero => exact False.elim (hT₁_ne0 rfl)
  | some X₁ Y₁ hns₁ =>
    cases T₂ with
    | zero => exact False.elim (hT₂_ne0 rfl)
    | some X₂ Y₂ hns₂ =>
      have hY₁ := twoTorsion_some_eq two_ne_zero E d hns₁ hT₁_2
      have hY₂ := twoTorsion_some_eq two_ne_zero E d hns₂ hT₂_2
      subst hY₁ hY₂
      have hX₁₂ : X₁ ≠ X₂ := by
        intro h
        subst h
        exact hT₁₂_ne rfl
      let e₁ : ℚ_[p] := X₁ / d
      let e₂ : ℚ_[p] := X₂ / d
      let e₃ : ℚ_[p] := -(e₁ + e₂)
      have he₁₂ : e₁ ≠ e₂ := by
        intro h
        apply hX₁₂
        dsimp [e₁, e₂] at h
        rw [← mul_div_cancel₀ X₁ hd, ← mul_div_cancel₀ X₂ hd, h]
      have hroot_of_ns : ∀ {X : ℚ_[p]}, (E.twistCurve d).toAffine.Nonsingular X 0 →
          (X / d) ^ 3 + (E.a : ℚ_[p]) * (X / d) + (E.b : ℚ_[p]) = 0 := by
        intro X hns
        have h := hns.left
        simp only [EllipticModelℤ.twistCurve, WeierstrassCurve.Affine.equation_iff] at h
        rw [← mul_div_cancel₀ X hd] at h
        have hprod0 :
            d ^ 3 * ((X / d) ^ 3 + (E.a : ℚ_[p]) * (X / d) + (E.b : ℚ_[p])) = 0 := by
          linear_combination -h
        exact (mul_eq_zero.mp hprod0).resolve_left (pow_ne_zero 3 hd)
      have hroot₁ := hroot_of_ns hns₁
      have hroot₂ := hroot_of_ns hns₂
      have hsum : e₁ + e₂ + e₃ = 0 := by
        dsimp [e₃]
        ring
      have hquad : e₁ * e₂ + e₁ * e₃ + e₂ * e₃ = (E.a : ℚ_[p]) := by
        have hmul0 : (e₁ - e₂) * (e₁ ^ 2 + e₁ * e₂ + e₂ ^ 2 + (E.a : ℚ_[p])) = 0 := by
          linear_combination hroot₁ - hroot₂
        have hfac := (mul_eq_zero.mp hmul0).resolve_left (sub_ne_zero.mpr he₁₂)
        dsimp [e₃]
        linear_combination -hfac
      have hprod : e₁ * e₂ * e₃ = -(E.b : ℚ_[p]) := by
        linear_combination hroot₁ - e₁ ^ 2 * hsum + e₁ * hquad
      have hroot₃ : e₃ ^ 3 + (E.a : ℚ_[p]) * e₃ + (E.b : ℚ_[p]) = 0 := by
        linear_combination e₃ ^ 2 * hsum - e₃ * hquad + hprod
      let e₁' : ℤ_[p] := ⟨e₁, norm_le_one_of_cubic_root E hroot₁⟩
      let e₂' : ℤ_[p] := ⟨e₂, norm_le_one_of_cubic_root E hroot₂⟩
      let e₃' : ℤ_[p] := ⟨e₃, norm_le_one_of_cubic_root E hroot₃⟩
      have hpa : ¬ ((p : ℤ) ∣ E.a) := fun h ↦ hab (dvd_mul_of_dvd_left h E.b)
      have hpb : ¬ ((p : ℤ) ∣ E.b) := fun h ↦ hab (dvd_mul_of_dvd_right h E.a)
      have hbad_not_dvd := not_dvd_mestreBadConst_of_good hp_gt2 hgood hpa hpb
      obtain ⟨_, _, hb_zmod, hΔ_zmod⟩ :=
        (mestreBadConst_map_ne_zero_iff E).mp
          (mestreBadConst_zmod_ne_zero_of_not_dvd hbad_not_dvd)
      obtain ⟨hsum_zmod, hquad_zmod, hprod_zmod⟩ :=
        vieta_padicInt_toZMod E (e₁ := e₁') (e₂ := e₂') (e₃ := e₃') hsum hquad hprod
      have hprod_ne0 : e₁'.toZMod * e₂'.toZMod * e₃'.toZMod ≠ 0 := by
        rw [hprod_zmod]
        exact neg_ne_zero.mpr hb_zmod
      have he₁_ne : e₁'.toZMod ≠ 0 := fun h ↦ hprod_ne0 (by simp [h])
      have he₂_ne : e₂'.toZMod ≠ 0 := fun h ↦ hprod_ne0 (by simp [h])
      have he₃_ne : e₃'.toZMod ≠ 0 := fun h ↦ hprod_ne0 (by simp [h])
      have hdiscr_id :
          ((e₁'.toZMod - e₂'.toZMod) * (e₂'.toZMod - e₃'.toZMod) *
            (e₃'.toZMod - e₁'.toZMod)) ^ 2 =
            -(4 * (E.a : ZMod p) ^ 3 + 27 * (E.b : ZMod p) ^ 2) := by
        have he3_eq : e₃'.toZMod = -(e₁'.toZMod + e₂'.toZMod) := by
          linear_combination hsum_zmod
        have ha_eq :
            (E.a : ZMod p) =
              -(e₁'.toZMod ^ 2 + e₁'.toZMod * e₂'.toZMod + e₂'.toZMod ^ 2) := by
          rw [← hquad_zmod, he3_eq]
          ring
        have hb_eq :
            (E.b : ZMod p) = e₁'.toZMod * e₂'.toZMod * (e₁'.toZMod + e₂'.toZMod) := by
          rw [he3_eq] at hprod_zmod
          linear_combination hprod_zmod
        rw [he3_eq, ha_eq, hb_eq]
        ring
      have hdiscr_ne0 :
          (e₁'.toZMod - e₂'.toZMod) * (e₂'.toZMod - e₃'.toZMod) *
            (e₃'.toZMod - e₁'.toZMod) ≠ 0 :=
        fun h0 ↦ neg_ne_zero.mpr hΔ_zmod (by rw [← hdiscr_id, h0, zero_pow (by norm_num)])
      have h12_ne : e₁'.toZMod ≠ e₂'.toZMod := fun h ↦ hdiscr_ne0 (by simp [h])
      have h23_ne : e₂'.toZMod ≠ e₃'.toZMod := fun h ↦ hdiscr_ne0 (by simp [h])
      have h31_ne : e₃'.toZMod ≠ e₁'.toZMod := fun h ↦ hdiscr_ne0 (by simp [h])
      have hcyc :
          (e₂'.toZMod / e₁'.toZMod) * (e₃'.toZMod / e₂'.toZMod) *
            (e₁'.toZMod / e₃'.toZMod) = 1 := by
        field_simp [he₁_ne, he₂_ne, he₃_ne]
      rcases exists_isSquare_of_mul_mul_eq_one
          (div_ne_zero he₂_ne he₁_ne) (div_ne_zero he₃_ne he₂_ne)
          (div_ne_zero he₁_ne he₃_ne) hcyc with
        ⟨t₀, ht₀⟩ | ⟨t₀, ht₀⟩ | ⟨t₀, ht₀⟩
      · have htsq : t₀ ^ 2 = e₂'.toZMod / e₁'.toZMod := by
          rw [sq]
          exact ht₀.symm
        exact pannekoek_case3_ordered E hp7 hgood hab hd hdv e₁' e₂' e₃' t₀
          hsum hquad hprod he₁_ne he₂_ne he₃_ne h12_ne h23_ne h31_ne htsq
      · have htsq : t₀ ^ 2 = e₃'.toZMod / e₂'.toZMod := by
          rw [sq]
          exact ht₀.symm
        exact pannekoek_case3_ordered E hp7 hgood hab hd hdv e₂' e₃' e₁' t₀
          (by linear_combination hsum) (by linear_combination hquad) (by linear_combination hprod)
          he₂_ne he₃_ne he₁_ne h23_ne h31_ne h12_ne htsq
      · have htsq : t₀ ^ 2 = e₁'.toZMod / e₃'.toZMod := by
          rw [sq]
          exact ht₀.symm
        exact pannekoek_case3_ordered E hp7 hgood hab hd hdv e₃' e₁' e₂' t₀
          (by linear_combination hsum) (by linear_combination hquad) (by linear_combination hprod)
          he₃_ne he₁_ne he₂_ne h31_ne h12_ne h23_ne htsq

end MestreCase3Main

end MestreCase3

/-! ### Section 4: Main theorems (`pannekoek_ramified_twist` and `prop_2_5_unconditional`) -/

section MainTheorems

/-- **Pannekoek's ramified twist theorem (`[16, Prop. 4.33]`, unconditional)**:
For an elliptic curve `E/ℚ : y² = x³ + ax + b` with good reduction at a prime `p > 7` such that
`p ∤ ab`, every ramified local quadratic twist class `v_p(d) = 1` admits a global twist `D ∈ ℚˣ`
with `d / D ∈ (ℚ_pˣ)²` and `E_D(ℚ)` dense in `E_D(ℚ_p)`. -/
theorem pannekoek_ramified_twist
    (E : EllipticModelℤ) (p : ℕ) [Fact p.Prime]
    (hp7 : 7 < p) (hgood : E.HasGoodReductionAt p) (hab : ¬ ((p : ℤ) ∣ E.a * E.b))
    (d : ℚ_[p]) (hd : d ≠ 0) (hdv : d.valuation = 1) :
    ∃ D : ℚ, D ≠ 0 ∧ IsSquare (d / (D : ℚ_[p])) ∧ IsPadicDenseTwist E p D := by
  have hp2 : p ≠ 2 := by omega
  let E₀ := ramifiedGoodSubgroup E hp2 d
  have e₀ := ramifiedGoodSubgroupEquivPadicInt E hp2 d hd hdv (Or.inl ⟨by omega, hgood⟩)
  have hE₀_closed := isClosed_ramifiedGoodSubgroup E hp2 hd hdv
  have hE₀_open := isOpen_ramifiedGoodSubgroup E hp2 hd hdv
  let P₀ : (E.twistCurve d).toAffine.Point := (e₀.symm 1).1
  have hP₀_E₀ : P₀ ∈ E₀ := (e₀.symm 1).2
  have hP₀_gen : (AddSubgroup.zmultiples P₀).topologicalClosure = E₀ := by
    have hle : (AddSubgroup.zmultiples P₀).topologicalClosure ≤ E₀ :=
      AddSubgroup.topologicalClosure_minimal _
        (AddSubgroup.zmultiples_le.mpr hP₀_E₀) hE₀_closed
    have hP₀_cl : (P₀ : (E.twistCurve d).toAffine.Point) ∈
        (AddSubgroup.zmultiples P₀).topologicalClosure :=
      AddSubgroup.le_topologicalClosure _ (AddSubgroup.mem_zmultiples P₀)
    have hge : E₀ ≤ (AddSubgroup.zmultiples P₀).topologicalClosure :=
      dense_zmultiples_in_subgroup e₀ (Q := e₀.symm 1) (by simp [isUnit_one])
        (AddSubgroup.isClosed_topologicalClosure _) hP₀_cl
    exact le_antisymm hle hge
  by_cases hT0 : ∀ T ∈ torsionSubgroup (E.twistCurve d) 2, T = 0
  · refine lemma_2_4_dense E hd E₀ E₀ le_rfl hE₀_closed hE₀_open e₀
      hP₀_E₀ hP₀_gen ?_
    intro D hD u hu hd_eq
    rw [eq_top_iff]
    intro P _
    obtain ⟨R, hR, T, hT, rfl⟩ := ramified_split_exists E hp2 hgood hd hdv e₀ P
    rw [hT0 T hT, add_zero]
    exact AddSubgroup.mem_sup_left hR
  · push Not at hT0
    obtain ⟨T₁, hT₁_2, hT₁_ne0⟩ := hT0
    by_cases hT1 : ∀ T ∈ torsionSubgroup (E.twistCurve d) 2, T = 0 ∨ T = T₁
    · let P₁ : (E.twistCurve d).toAffine.Point := P₀ + T₁
      let Z : AddSubgroup (E.twistCurve d).toAffine.Point := E₀ ⊔ AddSubgroup.zmultiples T₁
      have hE₀Z : E₀ ≤ Z := le_sup_left
      have hZ_closed :=
        isClosed_of_isOpen_addSubgroup (isOpen_of_le_isOpen_addSubgroup hE₀Z hE₀_open)
      have hP₁_Z : P₁ ∈ Z :=
        AddSubgroup.add_mem Z (hE₀Z hP₀_E₀)
          (AddSubgroup.mem_sup_right (AddSubgroup.mem_zmultiples T₁))
      have hP₁_gen : (AddSubgroup.zmultiples P₁).topologicalClosure = Z := by
        let K := (AddSubgroup.zmultiples P₁).topologicalClosure
        have h2P₁ : (2 : ℤ) • P₁ = (2 : ℤ) • P₀ := by
          dsimp [P₁]
          rw [zsmul_add, show (2 : ℤ) • T₁ = (2 : ℕ) • T₁ from rfl, hT₁_2, add_zero]
        have h2P₁_K : (2 : ℤ) • P₁ ∈ K :=
          AddSubgroup.le_topologicalClosure _ (AddSubgroup.mem_zmultiples_iff.mpr ⟨2, rfl⟩)
        have h2P₀_mem_K : (2 : ℤ) • P₀ ∈ K := h2P₁ ▸ h2P₁_K
        have h2P₀_unit : IsUnit (e₀ ⟨(2 : ℤ) • P₀, E₀.zsmul_mem hP₀_E₀ 2⟩) := by
          have hsub :
              (⟨(2 : ℤ) • P₀, E₀.zsmul_mem hP₀_E₀ 2⟩ : E₀) =
                (2 : ℤ) • e₀.symm 1 := rfl
          rw [hsub, map_zsmul, e₀.apply_symm_apply]
          rw [show (2 : ℤ) • (1 : ℤ_[p]) = (2 : ℤ_[p]) by norm_num]
          exact padicInt_isUnit_two hp2
        have hE₀_le_K : E₀ ≤ K :=
          dense_zmultiples_in_subgroup e₀
            (Q := ⟨(2 : ℤ) • P₀, E₀.zsmul_mem hP₀_E₀ 2⟩)
            h2P₀_unit (AddSubgroup.isClosed_topologicalClosure _) h2P₀_mem_K
        have hP₁_K : P₁ ∈ K :=
          AddSubgroup.le_topologicalClosure _ (AddSubgroup.mem_zmultiples P₁)
        have hT₁_eq : T₁ = P₁ - P₀ := by
          dsimp [P₁]
          abel
        have hT₁_K : T₁ ∈ K := hT₁_eq ▸ K.sub_mem hP₁_K (hE₀_le_K hP₀_E₀)
        have hle : K ≤ Z :=
          AddSubgroup.topologicalClosure_minimal _ (AddSubgroup.zmultiples_le.mpr hP₁_Z) hZ_closed
        have hge : Z ≤ K := sup_le hE₀_le_K (AddSubgroup.zmultiples_le.mpr hT₁_K)
        exact le_antisymm hle hge
      refine lemma_2_4_dense E hd Z E₀ hE₀Z hZ_closed hE₀_open e₀ hP₁_Z hP₁_gen ?_
      intro D hD u hu hd_eq
      rw [eq_top_iff]
      intro P _
      obtain ⟨R, hR, T, hT, rfl⟩ := ramified_split_exists E hp2 hgood hd hdv e₀ P
      refine AddSubgroup.mem_sup_left (Z.add_mem (hE₀Z hR) ?_)
      rcases hT1 T hT with h0 | h1
      · exact h0.symm ▸ Z.zero_mem
      · exact h1.symm ▸ AddSubgroup.mem_sup_right (AddSubgroup.mem_zmultiples T₁)
    · push Not at hT1
      obtain ⟨T₂, hT₂_2, hT₂_ne0, hT₂_ne_T₁⟩ := hT1
      exact pannekoek_case3_full_twoTorsion E hp7 hgood hab hd hdv
        hT₁_2 hT₂_2 hT₁_ne0 hT₂_ne0 hT₂_ne_T₁.symm

/-- **Proposition 2.5 (unconditional, zero external assumptions)**:
Combines `prop_2_5_of_twoTorsion` and `pannekoek_ramified_twist`. -/
theorem prop_2_5_unconditional (E : EllipticModelℤ) {p : ℕ} [Fact p.Prime]
    (hp7 : 7 < p) (hgood : E.HasGoodReductionAt p)
    (hcond : (∃ T : (E.toWeierstrassCurve ℚ).toAffine.Point, T ≠ 0 ∧ (2 : ℕ) • T = 0) ∨
      ¬ ((p : ℤ) ∣ E.a * E.b))
    (d : ℚ_[p]) (hd : d ≠ 0) (hdv : d.valuation = 1) :
    ∃ D : ℚ, D ≠ 0 ∧ IsSquare (d / (D : ℚ_[p])) ∧ IsPadicDenseTwist E p D := by
  rcases hcond with h2T | hab
  · exact prop_2_5_of_twoTorsion E h2T (Or.inl ⟨by omega, hgood⟩) d hd hdv
  · exact pannekoek_ramified_twist E p hp7 hgood hab d hd hdv

end MainTheorems

end Kummer
