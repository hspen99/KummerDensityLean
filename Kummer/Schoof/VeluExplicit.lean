/-
Copyright (c) 2026 Kummer Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.AlgebraicGeometry.EllipticCurve.NormalForms
public import Mathlib.FieldTheory.IsSepClosed
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.BaseChange
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.FormalSeries.Hom
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Ring
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.VariableChange
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Velu.Isogeny

import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.CoordinateRing.VariableChange
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.LaurentExpansion
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Map.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Translation.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.WExpansion
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.BaseChange.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.BaseChange
import TauCeti.AlgebraicGeometry.EllipticCurve.NormalForms
import TauCeti.RingTheory.LaurentSeries.Basic
import Mathlib.RingTheory.HahnSeries.PowerSeries
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Explicit short-Weierstrass Vélu formulas and formal-group linear terms

This module proves:
1. Characteristic-free explicit short-Weierstrass Vélu curve formulas
   (`veluCurve_eq_shortWeierstrass`) and field base-change compatibility
   (`map_veluCurve_of_isShortNF`).
2. First-order formal-series coefficients for Vélu and variable-change isogenies
   (`coeff_one_formalSeries_veluIsogeny`, `coeff_one_formalSeries_variableChangeIsogeny`).
3. Compatibility of `Isogeny.formalSeries` and `Hom.formalSeries` with base change
   (`formalSeries_map`, `hom_formalSeries_map`).
-/

public section

open WeierstrassCurve PowerSeries HahnSeries LaurentSeries Polynomial
open TauCeti.Isogeny

namespace Kummer.Schoof

section Velu

variable {F : Type*} [Field F]

section LaurentHelpers

private noncomputable def polyToLaurent : F[X] →+* F⸨X⸩ :=
  (HahnSeries.ofPowerSeries ℤ F).comp Polynomial.coeToPowerSeries.ringHom

private lemma polyToLaurent_C (c : F) :
    polyToLaurent (Polynomial.C c) = HahnSeries.single 0 c := by
  simp [polyToLaurent, Polynomial.coeToPowerSeries.ringHom_apply, HahnSeries.C_apply]

private lemma polyToLaurent_X :
    polyToLaurent (Polynomial.X : F[X]) = HahnSeries.single 1 1 := by
  simp [polyToLaurent, Polynomial.coeToPowerSeries.ringHom_apply, HahnSeries.ofPowerSeries_X]

private lemma single_one_mul_single_neg_one :
    (HahnSeries.single (1 : ℤ) (1 : F)) * HahnSeries.single (-1) 1 = 1 := by
  rw [HahnSeries.single_mul_single, add_neg_cancel, mul_one, HahnSeries.single_zero_one]

private lemma single_neg_one_pow_mul_single_one_pow (k : ℕ) :
    (HahnSeries.single (-1 : ℤ) (1 : F)) ^ k * (HahnSeries.single (1 : ℤ) 1) ^ k = 1 := by
  rw [← mul_pow, mul_comm, single_one_mul_single_neg_one, one_pow]

private lemma single_zero_eq_algebraMap (c : F) :
    HahnSeries.single (0 : ℤ) c = algebraMap F F⸨X⸩ c := by
  change HahnSeries.single (0 : ℤ) c = algebraMap F F⟦ℤ⟧ c
  rw [HahnSeries.algebraMap_apply', ← PowerSeries.C_eq_algebraMap,
    HahnSeries.ofPowerSeries_C, HahnSeries.C_apply]

private lemma single_zero_sub (a b : F) :
    HahnSeries.single (0 : ℤ) (a - b) = HahnSeries.single 0 a - HahnSeries.single 0 b := by
  ext n; by_cases hn : n = 0 <;> simp [hn]

private lemma coeff_zero_ofPowerSeries_inv_formalU (W : WeierstrassCurve F) :
    (HahnSeries.ofPowerSeries ℤ F (W.formalU.invOfUnit 1)).coeff 0 = 1 := by
  change (HahnSeries.ofPowerSeries ℤ F (W.formalU.invOfUnit 1)).coeff ((0 : ℕ) : ℤ) = 1
  rw [HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_zero_eq_constantCoeff,
    PowerSeries.constantCoeff_invOfUnit]
  simp

private lemma orderTop_mul_ge {a b : F⸨X⸩} {ka kb k : ℤ}
    (ha : (ka : WithTop ℤ) ≤ a.orderTop) (hb : (kb : WithTop ℤ) ≤ b.orderTop)
    (hk : k ≤ ka + kb) : (k : WithTop ℤ) ≤ (a * b).orderTop := by
  rw [HahnSeries.orderTop_mul]
  exact (WithTop.coe_le_coe.mpr hk).trans (by rw [WithTop.coe_add]; exact add_le_add ha hb)

private lemma orderTop_ofPowerSeries_ge_zero (f : PowerSeries F) :
    ((0 : ℤ) : WithTop ℤ) ≤ (HahnSeries.ofPowerSeries ℤ F f).orderTop := by
  rw [HahnSeries.le_orderTop_iff_forall]
  intro j hj
  rw [HahnSeries.ofPowerSeries_apply]
  exact HahnSeries.embDomain_of_notMem_range fun ⟨n, hn⟩ ↦
    not_le.mpr (WithTop.coe_lt_coe.mp hj) (hn ▸ Nat.cast_nonneg n)

private lemma polyToLaurent_orderTop_ge_zero (p : F[X]) :
    ((0 : ℤ) : WithTop ℤ) ≤ (polyToLaurent p).orderTop :=
  orderTop_ofPowerSeries_ge_zero _

private lemma ofPowerSeries_X_pow_mul_le_orderTop (k : ℕ) (f : PowerSeries F) :
    ((k : ℤ) : WithTop ℤ) ≤
      (HahnSeries.ofPowerSeries ℤ F ((PowerSeries.X : PowerSeries F) ^ k * f)).orderTop := by
  rw [map_mul, map_pow, HahnSeries.ofPowerSeries_X, HahnSeries.single_pow, one_pow, nsmul_eq_mul,
    mul_one]
  exact orderTop_mul_ge (le_of_eq (HahnSeries.orderTop_single (one_ne_zero : (1 : F) ≠ 0)).symm)
    (orderTop_ofPowerSeries_ge_zero f) (by omega)

private lemma polyToLaurent_X_pow_mul_orderTop (k : ℕ) (p : F[X]) :
    ((k : ℤ) : WithTop ℤ) ≤
      (polyToLaurent ((Polynomial.X : F[X]) ^ k * p)).orderTop := by
  rw [polyToLaurent, RingHom.comp_apply, Polynomial.coeToPowerSeries.ringHom_apply,
    Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X]
  exact ofPowerSeries_X_pow_mul_le_orderTop k (p : PowerSeries F)

private lemma inv_powerSeries_orderTop_ge_zero (d : PowerSeries F)
    (hd : PowerSeries.constantCoeff d = 1) :
    ((0 : ℤ) : WithTop ℤ) ≤ ((HahnSeries.ofPowerSeries ℤ F d)⁻¹).orderTop := by
  have h : (HahnSeries.ofPowerSeries ℤ F d)⁻¹ =
      HahnSeries.ofPowerSeries ℤ F (d.invOfUnit 1) :=
    inv_eq_of_mul_eq_one_right (by rw [← map_mul, PowerSeries.mul_invOfUnit d 1 (by simp [hd]), map_one])
  rw [h]
  exact orderTop_ofPowerSeries_ge_zero _

private lemma orderTop_sub_mul_of_le {a a₀ b b₀ : F⸨X⸩} {ka kb ka0 kb0 k : ℤ}
    (ha : (ka : WithTop ℤ) ≤ (a - a₀).orderTop) (hb : (kb : WithTop ℤ) ≤ (b - b₀).orderTop)
    (ha₀ : (ka0 : WithTop ℤ) ≤ a₀.orderTop) (hb₀ : (kb0 : WithTop ℤ) ≤ b₀.orderTop)
    (h1 : k ≤ ka + kb0) (h2 : k ≤ ka0 + kb) (h3 : k ≤ ka + kb) :
    (k : WithTop ℤ) ≤ (a * b - a₀ * b₀).orderTop := by
  rw [show a * b - a₀ * b₀ = (a - a₀) * b₀ + a₀ * (b - b₀) + (a - a₀) * (b - b₀) by ring]
  refine le_trans (le_min (le_trans (le_min (orderTop_mul_ge ha hb₀ h1)
    (orderTop_mul_ge ha₀ hb h2)) HahnSeries.min_orderTop_le_orderTop_add)
    (orderTop_mul_ge ha hb h3)) HahnSeries.min_orderTop_le_orderTop_add

private lemma orderTop_le_of_sub_eq_add {a a₀ : F⸨X⸩} {k k₀ : ℤ}
    (hdiff : (k : WithTop ℤ) ≤ (a - a₀).orderTop)
    (ha₀ : (k₀ : WithTop ℤ) ≤ a₀.orderTop) (hk : k₀ ≤ k) :
    (k₀ : WithTop ℤ) ≤ a.orderTop := by
  rw [show a = a₀ + (a - a₀) by ring]
  exact le_trans (le_min ha₀ (le_trans (WithTop.coe_le_coe.mpr hk) hdiff))
    HahnSeries.min_orderTop_le_orderTop_add

private lemma orderTop_sub_le {a b : F⸨X⸩} {ka kb k : ℤ}
    (ha : (ka : WithTop ℤ) ≤ a.orderTop) (hb : (kb : WithTop ℤ) ≤ b.orderTop)
    (h1 : k ≤ ka) (h2 : k ≤ kb) : (k : WithTop ℤ) ≤ (a - b).orderTop := by
  rw [sub_eq_add_neg]
  exact le_trans (le_min ((WithTop.coe_le_coe.mpr h1).trans ha)
    (by rw [HahnSeries.orderTop_neg]; exact (WithTop.coe_le_coe.mpr h2).trans hb))
    HahnSeries.min_orderTop_le_orderTop_add

private lemma orderTop_add_le {a b : F⸨X⸩} {ka kb k : ℤ}
    (ha : (ka : WithTop ℤ) ≤ a.orderTop) (hb : (kb : WithTop ℤ) ≤ b.orderTop)
    (h1 : k ≤ ka) (h2 : k ≤ kb) : (k : WithTop ℤ) ≤ (a + b).orderTop :=
  le_trans (le_min ((WithTop.coe_le_coe.mpr h1).trans ha)
    ((WithTop.coe_le_coe.mpr h2).trans hb)) HahnSeries.min_orderTop_le_orderTop_add

private lemma orderTop_sum_ge {ι : Type*} (s : Finset ι) (f : ι → F⸨X⸩) {k : ℤ}
    (hf : ∀ i ∈ s, (k : WithTop ℤ) ≤ (f i).orderTop) :
    (k : WithTop ℤ) ≤ (∑ i ∈ s, f i).orderTop := by
  rw [HahnSeries.le_orderTop_iff_forall]
  intro j hj
  rw [HahnSeries.coeff_sum]
  exact Finset.sum_eq_zero fun i hi ↦ HahnSeries.coeff_eq_zero_of_lt_orderTop
    ((WithTop.coe_lt_coe.mpr (WithTop.coe_lt_coe.mp hj)).trans_le (hf i hi))

private lemma orderTop_single_neg_one_pow (k : ℕ) :
    ((-(k : ℤ) : ℤ) : WithTop ℤ) ≤ ((HahnSeries.single (-1 : ℤ) (1 : F)) ^ k).orderTop := by
  rw [HahnSeries.single_pow, one_pow, nsmul_eq_mul, mul_neg_one]
  exact le_of_eq (HahnSeries.orderTop_single one_ne_zero).symm

private lemma coeff_eq_of_lt_orderTop_sub {a b : F⸨X⸩} {i : ℤ}
    (h : (i : WithTop ℤ) < (a - b).orderTop) : a.coeff i = b.coeff i :=
  sub_eq_zero.mp (by rw [← HahnSeries.coeff_sub]; exact HahnSeries.coeff_eq_zero_of_lt_orderTop h)

private lemma orderTop_inv_of_orderTop_eq {a : F⸨X⸩} {m : ℤ} (h : a.orderTop = m) :
    a⁻¹.orderTop = ((-m : ℤ) : WithTop ℤ) := by
  have ha_ne : a ≠ 0 := by rw [← HahnSeries.orderTop_ne_top, h]; exact WithTop.coe_ne_top
  have h1 : a.orderTop + a⁻¹.orderTop = ((0 : ℤ) : WithTop ℤ) := by
    rw [← HahnSeries.orderTop_mul, mul_inv_cancel₀ ha_ne, HahnSeries.orderTop_one]; rfl
  rw [h] at h1
  cases ha' : a⁻¹.orderTop with
  | top => simp [ha'] at h1
  | coe n =>
    simp only [ha', ← WithTop.coe_add, WithTop.coe_inj] at h1
    rw [show n = -m by omega]

private lemma mul_single_one_pow_cancel (k : ℕ) (p : F⸨X⸩) :
    p = HahnSeries.single (-1) 1 ^ k * (p * HahnSeries.single 1 1 ^ k) := by
  rw [← mul_assoc, mul_comm (HahnSeries.single (-1 : ℤ) (1 : F) ^ k) p, mul_assoc,
    single_neg_one_pow_mul_single_one_pow, mul_one]

private lemma laurent_inv_formalU_approx (W : WeierstrassCurve F) [W.IsShortNF] :
    ((7 : ℤ) : WithTop ℤ) ≤
      (HahnSeries.ofPowerSeries ℤ F ((W.formalU).invOfUnit 1) -
        polyToLaurent (1 - Polynomial.C W.a₄ * Polynomial.X ^ 4 -
          Polynomial.C W.a₆ * Polynomial.X ^ 6)).orderTop := by
  let z : PowerSeries F := PowerSeries.X
  let w : PowerSeries F := W.formalW
  let u : PowerSeries F := W.formalU
  have hw : w = z ^ 3 + PowerSeries.C W.a₄ * z * w ^ 2 + PowerSeries.C W.a₆ * w ^ 3 := by
    have h := W.formalW_wEquation
    rw [W.wEquationRHS_def] at h
    simpa [W.a₁_of_isShortNF, W.a₂_of_isShortNF, W.a₃_of_isShortNF] using h
  have hwu : w = z ^ 3 * u := W.formalW_eq_X_pow_mul_formalU
  have hu : u = 1 + PowerSeries.C W.a₄ * z ^ 4 * u ^ 2 + PowerSeries.C W.a₆ * z ^ 6 * u ^ 3 :=
    mul_left_cancel₀ (pow_ne_zero 3 PowerSeries.X_ne_zero) <| by
      calc z ^ 3 * u = w := hwu.symm
        _ = z ^ 3 + PowerSeries.C W.a₄ * z * (z ^ 3 * u) ^ 2 +
              PowerSeries.C W.a₆ * (z ^ 3 * u) ^ 3 := by rw [hw, ← hwu]
        _ = _ := by ring
  let r : PowerSeries F := PowerSeries.C W.a₄ * u ^ 2 + PowerSeries.C W.a₆ * z ^ 2 * u ^ 3
  have hu1 : u = 1 + z ^ 4 * r := by
    rw [hu]; dsimp [r]; ring
  let r₁ : PowerSeries F := PowerSeries.C W.a₄ * r * (2 + z ^ 4 * r) +
    PowerSeries.C W.a₆ * z ^ 2 * r * (3 + 3 * z ^ 4 * r + z ^ 8 * r ^ 2)
  have hu_exp : u = 1 + PowerSeries.C W.a₄ * z ^ 4 + PowerSeries.C W.a₆ * z ^ 6 + z ^ 8 * r₁ := by
    rw [hu, hu1]; dsimp [r, r₁]; ring
  let p₀ : PowerSeries F := 1 - PowerSeries.C W.a₄ * z ^ 4 - PowerSeries.C W.a₆ * z ^ 6
  let v : PowerSeries F := u.invOfUnit 1
  have hvu : v * u = 1 :=
    mul_comm u v ▸ PowerSeries.mul_invOfUnit u 1 (by simp [u, W.constantCoeff_formalU])
  let r₂ : PowerSeries F := (PowerSeries.C W.a₄ + PowerSeries.C W.a₆ * z ^ 2) ^ 2 - p₀ * r₁
  have hv_diff : v - p₀ = z ^ 8 * (v * r₂) := by
    have h1pu : 1 - p₀ * u = z ^ 8 * r₂ := by
      rw [hu_exp]; dsimp [p₀, r₂]; ring
    calc v - p₀ = v * (1 - p₀ * u) := by rw [mul_sub, mul_one, mul_left_comm, hvu, mul_one]
      _ = z ^ 8 * (v * r₂) := by rw [h1pu]; ring
  have hp₀ : polyToLaurent (1 - Polynomial.C W.a₄ * Polynomial.X ^ 4 -
      Polynomial.C W.a₆ * Polynomial.X ^ 6) = HahnSeries.ofPowerSeries ℤ F p₀ := by
    simp [polyToLaurent, p₀, z]
  rw [hp₀, ← map_sub, hv_diff]
  exact (show (7 : WithTop ℤ) ≤ 8 by decide).trans (ofPowerSeries_X_pow_mul_le_orderTop 8 (v * r₂))

private lemma neg_some_xCoord_yCoord (W : WeierstrassCurve F) [W.IsShortNF]
    {x y : F} (h : (W.toAffine⁄F).toAffine.Nonsingular x y) :
    Affine.Point.xCoord (-Affine.Point.some x y h) = x ∧
    Affine.Point.yCoord (-Affine.Point.some x y h) = -y := by
  have hs : (W.toAffine⁄F).toAffine = W.toAffine := Affine.baseChange_self W.toAffine
  have ha1 : (W.toAffine⁄F).toAffine.a₁ = 0 := by rw [hs]; exact W.a₁_of_isShortNF
  have ha3 : (W.toAffine⁄F).toAffine.a₃ = 0 := by rw [hs]; exact W.a₃_of_isShortNF
  simp [Affine.Point.neg_some, Affine.Point.xCoord_some, Affine.Point.yCoord_some, Affine.negY]

end LaurentHelpers

section VeluCurve

variable [DecidableEq F]

/-- Vélu's `v`-sum `∑_{Q ∈ Φ \ {0}} (3 x_Q² + a₄)` for a short Weierstrass curve. -/
noncomputable def veluV (W : WeierstrassCurve F) (Φ : AddSubgroup (W.toAffine⁄F).toAffine.Point)
    [Finite Φ] : F :=
  let _ := Fintype.ofFinite Φ
  ∑ Q : Φ, if (Q : (W.toAffine⁄F).toAffine.Point) = 0 then 0 else
    3 * (Affine.Point.xCoord Q.1) ^ 2 + W.a₄

/-- Vélu's `w`-sum `∑_{Q ∈ Φ \ {0}} (5 x_Q³ + 3 a₄ x_Q + 2 a₆)` for a short Weierstrass curve. -/
noncomputable def veluW (W : WeierstrassCurve F) (Φ : AddSubgroup (W.toAffine⁄F).toAffine.Point)
    [Finite Φ] : F :=
  let _ := Fintype.ofFinite Φ
  ∑ Q : Φ, if (Q : (W.toAffine⁄F).toAffine.Point) = 0 then 0 else
    5 * (Affine.Point.xCoord Q.1) ^ 3 + 3 * W.a₄ * Affine.Point.xCoord Q.1 + 2 * W.a₆

lemma veluV_eq_sum_fintype (W : WeierstrassCurve F)
    (Φ : AddSubgroup (W.toAffine⁄F).toAffine.Point) [Fintype Φ] :
    veluV W Φ = ∑ Q : Φ, if (Q : (W.toAffine⁄F).toAffine.Point) = 0 then 0 else
      3 * (Affine.Point.xCoord Q.1) ^ 2 + W.a₄ := by
  classical
  unfold veluV
  convert rfl

lemma veluW_eq_sum_fintype (W : WeierstrassCurve F)
    (Φ : AddSubgroup (W.toAffine⁄F).toAffine.Point) [Fintype Φ] :
    veluW W Φ = ∑ Q : Φ, if (Q : (W.toAffine⁄F).toAffine.Point) = 0 then 0 else
      5 * (Affine.Point.xCoord Q.1) ^ 3 + 3 * W.a₄ * Affine.Point.xCoord Q.1 + 2 * W.a₆ := by
  classical
  unfold veluW
  convert rfl

private lemma laurent_translation_approx (W : WeierstrassCurve F) [W.IsShortNF] [W.IsElliptic]
    {xQ yQ : F} (hQ : (W.toAffine⁄F).toAffine.Nonsingular xQ yQ) :
    let L := W.functionFieldLaurentExpansion
    ((5 : ℤ) : WithTop ℤ) ≤
      (L (Affine.translation W.toAffine (Affine.Point.some xQ yQ hQ) (Affine.genericX W.toAffine)) -
        polyToLaurent (Polynomial.C xQ +
          Polynomial.C (2 * yQ) * Polynomial.X +
          Polynomial.C (3 * xQ ^ 2 + W.a₄) * Polynomial.X ^ 2 +
          Polynomial.C (4 * xQ * yQ) * Polynomial.X ^ 3 +
          Polynomial.C (5 * xQ ^ 3 + 3 * W.a₄ * xQ + 2 * W.a₆) * Polynomial.X ^ 4)).orderTop ∧
    ((4 : ℤ) : WithTop ℤ) ≤
      (L (Affine.translation W.toAffine (Affine.Point.some xQ yQ hQ) (Affine.genericY W.toAffine)) -
        polyToLaurent (Polynomial.C yQ +
          Polynomial.C (3 * xQ ^ 2 + W.a₄) * Polynomial.X +
          Polynomial.C (6 * xQ * yQ) * Polynomial.X ^ 2 +
          Polynomial.C (2 * (5 * xQ ^ 3 + 3 * W.a₄ * xQ + 2 * W.a₆)) * Polynomial.X ^ 3)).orderTop := by
  intro L
  let z : F⸨X⸩ := HahnSeries.single 1 1
  let zi : F⸨X⸩ := HahnSeries.single (-1) 1
  have hz_mul : z * zi = 1 := single_one_mul_single_neg_one
  have hz2_eq : zi ^ 2 * z ^ 2 = 1 := single_neg_one_pow_mul_single_one_pow 2
  have hz3_eq : zi ^ 3 * z ^ 3 = 1 := single_neg_one_pow_mul_single_one_pow 3
  have hQeq : yQ ^ 2 = xQ ^ 3 + W.a₄ * xQ + W.a₆ := by
    have heq := hQ.left
    rw [Affine.equation_iff, Affine.baseChange_self] at heq
    change yQ ^ 2 + W.a₁ * xQ * yQ + W.a₃ * yQ = xQ ^ 3 + W.a₂ * xQ ^ 2 + W.a₄ * xQ + W.a₆ at heq
    rw [W.a₁_of_isShortNF, W.a₂_of_isShortNF, W.a₃_of_isShortNF] at heq
    linear_combination heq
  set uinv : F⸨X⸩ := HahnSeries.ofPowerSeries ℤ F ((W.formalU).invOfUnit 1)
  let u₀P : F[X] := 1 - Polynomial.C W.a₄ * Polynomial.X ^ 4 - Polynomial.C W.a₆ * Polynomial.X ^ 6
  have huinv_approx : ((7 : ℤ) : WithTop ℤ) ≤ (uinv - polyToLaurent u₀P).orderTop :=
    laurent_inv_formalU_approx W
  have hLX : L (Affine.genericX W.toAffine) = zi ^ 2 * uinv := by simp [L, uinv, zi, HahnSeries.single_pow]
  have hLY : L (Affine.genericY W.toAffine) = -(zi ^ 3 * uinv) := by
    rw [show L (Affine.genericY W.toAffine) = W.functionFieldLaurentExpansion W.toAffine.genericY from rfl,
      W.functionFieldLaurentExpansion_genericY]
    simp [uinv, zi, HahnSeries.single_pow]
  have hXne : Affine.genericX W.toAffine ≠ algebraMap F W.toAffine.FunctionField xQ := by
    intro h
    have hc := congrArg (fun s : F⸨X⸩ ↦ s.coeff (-2)) (congrArg L h)
    have h1 : (L (Affine.genericX W.toAffine)).coeff (-2) = 1 := by
      rw [hLX, HahnSeries.single_pow, one_pow, show (2 : ℕ) • (-1 : ℤ) = -2 by decide,
        HahnSeries.coeff_single_mul, sub_self, one_mul, coeff_zero_ofPowerSeries_inv_formalU]
    have h2 : (L (algebraMap F W.toAffine.FunctionField xQ)).coeff (-2) = 0 := by
      rw [AlgHom.commutes, ← single_zero_eq_algebraMap, HahnSeries.coeff_single_of_ne (by decide)]
    exact one_ne_zero (h1 ▸ h2 ▸ hc)
  have hslope : (W.toAffine⁄W.toAffine.FunctionField).toAffine.slope (Affine.genericX W.toAffine)
      (algebraMap F W.toAffine.FunctionField xQ) (Affine.genericY W.toAffine)
      (algebraMap F W.toAffine.FunctionField yQ) =
      (Affine.genericY W.toAffine - algebraMap F W.toAffine.FunctionField yQ) /
        (Affine.genericX W.toAffine - algebraMap F W.toAffine.FunctionField xQ) := by
    simp only [Affine.slope, hXne, ↓reduceIte]
  rw [Affine.translation_apply_genericX_some W.toAffine hQ,
    Affine.translation_apply_genericY_some W.toAffine hQ, hslope]
  set X_s : F⸨X⸩ := L (Affine.genericX W.toAffine)
  set Y_s : F⸨X⸩ := L (Affine.genericY W.toAffine)
  set lam : F⸨X⸩ := (Y_s - HahnSeries.single 0 yQ) / (X_s - HahnSeries.single 0 xQ)
  have hXeq : L ((W.toAffine⁄W.toAffine.FunctionField).toAffine.addX
      (Affine.genericX W.toAffine) (algebraMap F _ xQ)
      ((Affine.genericY W.toAffine - algebraMap F _ yQ) /
        (Affine.genericX W.toAffine - algebraMap F _ xQ))) =
      lam ^ 2 - X_s - HahnSeries.single 0 xQ := by
    simp [Affine.addX, AlgHom.commutes, ← single_zero_eq_algebraMap, lam, X_s, Y_s]
  have hYeq : L ((W.toAffine⁄W.toAffine.FunctionField).toAffine.addY
      (Affine.genericX W.toAffine) (algebraMap F _ xQ) (Affine.genericY W.toAffine)
      ((Affine.genericY W.toAffine - algebraMap F _ yQ) /
        (Affine.genericX W.toAffine - algebraMap F _ xQ))) =
      -(Y_s + lam * (lam ^ 2 - X_s - HahnSeries.single 0 xQ - X_s)) := by
    have ha1 : (W.toAffine⁄W.toAffine.FunctionField).toAffine.a₁ = 0 := by
      change algebraMap F _ W.a₁ = 0; rw [W.a₁_of_isShortNF, map_zero]
    have ha2 : (W.toAffine⁄W.toAffine.FunctionField).toAffine.a₂ = 0 := by
      change algebraMap F _ W.a₂ = 0; rw [W.a₂_of_isShortNF, map_zero]
    have ha3 : (W.toAffine⁄W.toAffine.FunctionField).toAffine.a₃ = 0 := by
      change algebraMap F _ W.a₃ = 0; rw [W.a₃_of_isShortNF, map_zero]
    simp only [Affine.addY, Affine.negY, Affine.negAddY, Affine.addX, ha1, ha2, ha3,
      map_zero, map_neg, map_add, map_sub, map_mul, map_pow, map_div₀, AlgHom.commutes,
      ← single_zero_eq_algebraMap]
    dsimp only [lam, X_s, Y_s]; ring
  rw [hXeq, hYeq]
  let D : F⸨X⸩ := uinv - polyToLaurent (Polynomial.C xQ * Polynomial.X ^ 2)
  let N : F⸨X⸩ := -uinv - polyToLaurent (Polynomial.C yQ * Polynomial.X ^ 3)
  have hD_ps : D = HahnSeries.ofPowerSeries ℤ F
      ((W.formalU).invOfUnit 1 - PowerSeries.C xQ * PowerSeries.X ^ 2) := by
    simp [D, uinv, polyToLaurent, Polynomial.coeToPowerSeries.ringHom_apply]
  have hD_cc : PowerSeries.constantCoeff
      ((W.formalU).invOfUnit 1 - PowerSeries.C xQ * PowerSeries.X ^ 2) = 1 := by
    simp [W.constantCoeff_formalU]
  have hD_ne : D ≠ 0 := fun h ↦ one_ne_zero <| by
    have hc := congrArg (fun s : F⸨X⸩ ↦ s.coeff ((0 : ℕ) : ℤ)) (hD_ps ▸ h)
    rwa [HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_zero_eq_constantCoeff, hD_cc,
      HahnSeries.coeff_zero] at hc
  have hDinv_ord : ((0 : ℤ) : WithTop ℤ) ≤ D⁻¹.orderTop := hD_ps ▸ inv_powerSeries_orderTop_ge_zero _ hD_cc
  have hzlam : z * lam = N * D⁻¹ := by
    have hden : X_s - HahnSeries.single 0 xQ = zi ^ 2 * D := by
      rw [hLX, mul_sub]; congr 1
      rw [mul_single_one_pow_cancel 2 (HahnSeries.single 0 xQ), map_mul, map_pow, polyToLaurent_C,
        polyToLaurent_X]
    have hnum : Y_s - HahnSeries.single 0 yQ = zi ^ 3 * N := by
      rw [hLY, mul_sub, mul_neg]; congr 1
      rw [mul_single_one_pow_cancel 3 (HahnSeries.single 0 yQ), map_mul, map_pow, polyToLaurent_C,
        polyToLaurent_X]
    have hzi2 : zi ^ 2 ≠ 0 := pow_ne_zero 2 (HahnSeries.single_ne_zero one_ne_zero)
    calc z * lam = z * ((zi ^ 3 * N) / (zi ^ 2 * D)) := by rw [show lam = _ / _ from rfl, hden, hnum]
      _ = (z * zi * (zi ^ 2 * (zi ^ 2)⁻¹)) * (N * D⁻¹) := by rw [div_eq_mul_inv, mul_inv]; ring
      _ = N * D⁻¹ := by rw [hz_mul, one_mul, mul_inv_cancel₀ hzi2, one_mul]
  let D₀P : F[X] := u₀P - Polynomial.C xQ * Polynomial.X ^ 2
  let N₀P : F[X] := -u₀P - Polynomial.C yQ * Polynomial.X ^ 3
  let q₀P : F[X] :=
    -1 - Polynomial.C xQ * Polynomial.X ^ 2 - Polynomial.C yQ * Polynomial.X ^ 3 -
      Polynomial.C (xQ ^ 2) * Polynomial.X ^ 4 - Polynomial.C (xQ * yQ) * Polynomial.X ^ 5 -
      Polynomial.C (xQ ^ 3 + W.a₄ * xQ) * Polynomial.X ^ 6
  have hD_approx : ((7 : ℤ) : WithTop ℤ) ≤ (D - polyToLaurent D₀P).orderTop := by
    rw [show D - polyToLaurent D₀P = uinv - polyToLaurent u₀P by simp [D, D₀P]]
    exact huinv_approx
  have hN_approx : ((7 : ℤ) : WithTop ℤ) ≤ (N - polyToLaurent N₀P).orderTop := by
    rw [show N - polyToLaurent N₀P = -(uinv - polyToLaurent u₀P) by simp [N, N₀P]; abel,
      HahnSeries.orderTop_neg]
    exact huinv_approx
  have hD0_q0_dvd : ((7 : ℤ) : WithTop ℤ) ≤ (polyToLaurent (D₀P * q₀P - N₀P)).orderTop := by
    rw [show D₀P * q₀P - N₀P = Polynomial.X ^ 7 * (
        Polynomial.C (xQ ^ 2 * yQ + yQ * W.a₄) +
        Polynomial.C (xQ ^ 4 + xQ * W.a₆ + 2 * xQ ^ 2 * W.a₄) * Polynomial.X +
        Polynomial.C (yQ * W.a₆ + xQ * yQ * W.a₄) * Polynomial.X ^ 2 +
        Polynomial.C (xQ ^ 2 * W.a₆ + xQ ^ 3 * W.a₄ + xQ * W.a₄ ^ 2) * Polynomial.X ^ 3 +
        Polynomial.C (xQ * yQ * W.a₆) * Polynomial.X ^ 4 +
        Polynomial.C (xQ ^ 3 * W.a₆ + xQ * W.a₄ * W.a₆) * Polynomial.X ^ 5) by
      dsimp [D₀P, q₀P, N₀P, u₀P]; simp only [map_add, map_mul, map_pow, map_ofNat]; ring]
    exact polyToLaurent_X_pow_mul_orderTop 7 _
  have hDq0_ord : ((7 : ℤ) : WithTop ℤ) ≤ (D * polyToLaurent q₀P - N).orderTop := by
    rw [show D * polyToLaurent q₀P - N =
        (D - polyToLaurent D₀P) * polyToLaurent q₀P + polyToLaurent (D₀P * q₀P - N₀P) -
          (N - polyToLaurent N₀P) by simp only [map_sub, map_mul]; ring]
    exact orderTop_sub_le (orderTop_add_le
      (orderTop_mul_ge hD_approx (polyToLaurent_orderTop_ge_zero q₀P) (by omega))
      hD0_q0_dvd le_rfl le_rfl) hN_approx le_rfl le_rfl
  have hq0_ord : ((7 : ℤ) : WithTop ℤ) ≤ (z * lam - polyToLaurent q₀P).orderTop := by
    rw [show z * lam - polyToLaurent q₀P = -(D⁻¹ * (D * polyToLaurent q₀P - N)) by
      rw [hzlam, mul_sub, ← mul_assoc, inv_mul_cancel₀ hD_ne]; ring, HahnSeries.orderTop_neg]
    exact orderTop_mul_ge hDinv_ord hDq0_ord (by omega)
  have hq0_nonneg : ((0 : ℤ) : WithTop ℤ) ≤ (polyToLaurent q₀P).orderTop :=
    polyToLaurent_orderTop_ge_zero q₀P
  have hlam2_ord : ((7 : ℤ) : WithTop ℤ) ≤ ((z * lam) ^ 2 - polyToLaurent (q₀P ^ 2)).orderTop := by
    rw [sq, sq, map_mul]
    exact orderTop_sub_mul_of_le hq0_ord hq0_ord hq0_nonneg hq0_nonneg (by omega) (by omega) (by omega)
  let xPoly : F[X] := Polynomial.C xQ + Polynomial.C (2 * yQ) * Polynomial.X +
    Polynomial.C (3 * xQ ^ 2 + W.a₄) * Polynomial.X ^ 2 + Polynomial.C (4 * xQ * yQ) * Polynomial.X ^ 3 +
    Polynomial.C (5 * xQ ^ 3 + 3 * W.a₄ * xQ + 2 * W.a₆) * Polynomial.X ^ 4
  have hCQ : Polynomial.C yQ ^ 2 - (Polynomial.C xQ ^ 3 + Polynomial.C W.a₄ * Polynomial.C xQ +
      Polynomial.C W.a₆) = 0 := by simp only [← map_pow, ← map_mul, ← map_add, hQeq, sub_self]
  have hX_dvd : ((7 : ℤ) : WithTop ℤ) ≤
      (polyToLaurent (q₀P ^ 2 - u₀P - Polynomial.C xQ * Polynomial.X ^ 2 -
        Polynomial.X ^ 2 * xPoly)).orderTop := by
    rw [show q₀P ^ 2 - u₀P - Polynomial.C xQ * Polynomial.X ^ 2 - Polynomial.X ^ 2 * xPoly =
        Polynomial.X ^ 7 * (
          Polynomial.C (4 * xQ ^ 2 * yQ) +
          Polynomial.C (5 * xQ ^ 4 + 2 * xQ * W.a₆ + 4 * xQ ^ 2 * W.a₄) * Polynomial.X +
          Polynomial.C (4 * xQ ^ 3 * yQ + 2 * xQ * yQ * W.a₄) * Polynomial.X ^ 2 +
          Polynomial.C (3 * xQ ^ 5 + xQ ^ 2 * W.a₆ + 3 * xQ ^ 3 * W.a₄) * Polynomial.X ^ 3 +
          Polynomial.C (2 * xQ ^ 4 * yQ + 2 * xQ ^ 2 * yQ * W.a₄) * Polynomial.X ^ 4 +
          Polynomial.C (xQ ^ 6 + 2 * xQ ^ 4 * W.a₄ + xQ ^ 2 * W.a₄ ^ 2) * Polynomial.X ^ 5) by
      dsimp [q₀P, u₀P, xPoly]; simp only [map_add, map_mul, map_pow, map_ofNat]
      linear_combination (Polynomial.X ^ 6 + 2 * Polynomial.C xQ * Polynomial.X ^ 8 +
        Polynomial.C xQ ^ 2 * Polynomial.X ^ 10) * hCQ]
    exact polyToLaurent_X_pow_mul_orderTop 7 _
  have hX_approx : ((5 : ℤ) : WithTop ℤ) ≤
      (lam ^ 2 - X_s - HahnSeries.single 0 xQ - polyToLaurent xPoly).orderTop := by
    have hx_single : HahnSeries.single 0 xQ = zi ^ 2 * polyToLaurent (Polynomial.C xQ * Polynomial.X ^ 2) := by
      rw [mul_single_one_pow_cancel 2 (HahnSeries.single 0 xQ), map_mul, map_pow, polyToLaurent_C,
        polyToLaurent_X]
    have hxPoly_eq : polyToLaurent xPoly = zi ^ 2 * polyToLaurent (Polynomial.X ^ 2 * xPoly) := by
      rw [mul_single_one_pow_cancel 2 (polyToLaurent xPoly), map_mul, map_pow, polyToLaurent_X]; ring
    have hlam_sq : lam ^ 2 = zi ^ 2 * (z * lam) ^ 2 := by
      calc lam ^ 2 = (zi ^ 2 * z ^ 2) * lam ^ 2 := by rw [hz2_eq, one_mul]
        _ = zi ^ 2 * (z * lam) ^ 2 := by ring
    rw [show lam ^ 2 - X_s - HahnSeries.single 0 xQ - polyToLaurent xPoly =
        zi ^ 2 * (((z * lam) ^ 2 - polyToLaurent (q₀P ^ 2)) - (uinv - polyToLaurent u₀P) +
          polyToLaurent (q₀P ^ 2 - u₀P - Polynomial.C xQ * Polynomial.X ^ 2 -
            Polynomial.X ^ 2 * xPoly)) by
      rw [hlam_sq, hLX, hx_single, hxPoly_eq]; simp only [map_sub]; ring]
    exact orderTop_mul_ge (orderTop_single_neg_one_pow 2)
      (orderTop_add_le (orderTop_sub_le hlam2_ord huinv_approx le_rfl le_rfl) hX_dvd le_rfl le_rfl)
      (by omega)
  refine ⟨hX_approx, ?_⟩
  set x_sum : F⸨X⸩ := lam ^ 2 - X_s - HahnSeries.single 0 xQ
  have hY_rewrite : -(Y_s + lam * (x_sum - X_s)) =
      -(HahnSeries.single 0 yQ + (z * lam) * (zi * (x_sum - HahnSeries.single 0 xQ))) := by
    have hXsub_ne : X_s - HahnSeries.single 0 xQ ≠ 0 := fun h ↦ hXne <| L.injective <| by
      simpa [X_s, AlgHom.commutes, ← single_zero_eq_algebraMap] using sub_eq_zero.mp h
    have hlam_mul : lam * (X_s - HahnSeries.single 0 xQ) = Y_s - HahnSeries.single 0 yQ :=
      div_mul_cancel₀ _ hXsub_ne
    have hzz : (z * lam) * (zi * (x_sum - HahnSeries.single 0 xQ)) =
        lam * (x_sum - HahnSeries.single 0 xQ) := by
      calc (z * lam) * (zi * (x_sum - HahnSeries.single 0 xQ))
          = (z * zi) * (lam * (x_sum - HahnSeries.single 0 xQ)) := by ring
        _ = _ := by rw [hz_mul, one_mul]
    rw [hzz]; linear_combination hlam_mul
  rw [hY_rewrite]
  let xDiffP : F[X] := Polynomial.C (2 * yQ) + Polynomial.C (3 * xQ ^ 2 + W.a₄) * Polynomial.X +
    Polynomial.C (4 * xQ * yQ) * Polynomial.X ^ 2 +
    Polynomial.C (5 * xQ ^ 3 + 3 * W.a₄ * xQ + 2 * W.a₆) * Polynomial.X ^ 3
  have hxDiff_eq : polyToLaurent xPoly - HahnSeries.single 0 xQ = z * polyToLaurent xDiffP := by
    dsimp only [z]
    rw [← polyToLaurent_C xQ, ← map_sub, ← polyToLaurent_X, ← map_mul]
    congr 1; dsimp [xPoly, xDiffP]; ring
  have hxDiff_approx : ((4 : ℤ) : WithTop ℤ) ≤
      (zi * (x_sum - HahnSeries.single 0 xQ) - polyToLaurent xDiffP).orderTop := by
    have hzix : zi * (z * polyToLaurent xDiffP) = polyToLaurent xDiffP := by
      rw [← mul_assoc, mul_comm zi z, hz_mul, one_mul]
    rw [show zi * (x_sum - HahnSeries.single 0 xQ) - polyToLaurent xDiffP =
        zi * (x_sum - polyToLaurent xPoly) by
      calc _ = zi * (x_sum - HahnSeries.single 0 xQ) - zi * (z * polyToLaurent xDiffP) := by rw [hzix]
        _ = zi * (x_sum - polyToLaurent xPoly) := by rw [← hxDiff_eq]; ring]
    exact orderTop_mul_ge (le_of_eq (HahnSeries.orderTop_single (one_ne_zero : (1 : F) ≠ 0)).symm)
      hX_approx (by omega)
  have hprod_ord : ((4 : ℤ) : WithTop ℤ) ≤
      ((z * lam) * (zi * (x_sum - HahnSeries.single 0 xQ)) -
        polyToLaurent (q₀P * xDiffP)).orderTop := by
    rw [map_mul]
    exact orderTop_sub_mul_of_le hq0_ord hxDiff_approx hq0_nonneg
      (polyToLaurent_orderTop_ge_zero xDiffP) (by omega) (by omega) (by omega)
  let yPoly : F[X] := Polynomial.C yQ + Polynomial.C (3 * xQ ^ 2 + W.a₄) * Polynomial.X +
    Polynomial.C (6 * xQ * yQ) * Polynomial.X ^ 2 +
    Polynomial.C (2 * (5 * xQ ^ 3 + 3 * W.a₄ * xQ + 2 * W.a₆)) * Polynomial.X ^ 3
  have hy_dvd : ((4 : ℤ) : WithTop ℤ) ≤
      (polyToLaurent (-(Polynomial.C yQ + q₀P * xDiffP) - yPoly)).orderTop := by
    rw [show -(Polynomial.C yQ + q₀P * xDiffP) - yPoly = Polynomial.X ^ 4 * (
        Polynomial.C (9 * xQ ^ 2 * yQ + yQ * W.a₄) +
        Polynomial.C (14 * xQ ^ 4 + 8 * xQ * W.a₆ + 10 * xQ ^ 2 * W.a₄) * Polynomial.X +
        Polynomial.C (14 * xQ ^ 3 * yQ + 2 * yQ * W.a₆ + 6 * xQ * yQ * W.a₄) * Polynomial.X ^ 2 +
        Polynomial.C (12 * xQ ^ 5 + 6 * xQ ^ 2 * W.a₆ + 11 * xQ ^ 3 * W.a₄ + xQ * W.a₄ ^ 2) *
          Polynomial.X ^ 3 +
        Polynomial.C (9 * xQ ^ 4 * yQ + 2 * xQ * yQ * W.a₆ + 7 * xQ ^ 2 * yQ * W.a₄) *
          Polynomial.X ^ 4 +
        Polynomial.C (5 * xQ ^ 6 + 2 * xQ ^ 3 * W.a₆ + 8 * xQ ^ 4 * W.a₄ + 2 * xQ * W.a₄ * W.a₆ +
          3 * xQ ^ 2 * W.a₄ ^ 2) * Polynomial.X ^ 5) by
      dsimp [q₀P, xDiffP, yPoly]; simp only [map_add, map_mul, map_pow, map_ofNat]
      linear_combination (2 * Polynomial.X ^ 3 + 6 * Polynomial.C xQ * Polynomial.X ^ 5 +
        4 * Polynomial.C xQ ^ 2 * Polynomial.X ^ 7) * hCQ]
    exact polyToLaurent_X_pow_mul_orderTop 4 _
  rw [show -(HahnSeries.single 0 yQ + (z * lam) * (zi * (x_sum - HahnSeries.single 0 xQ))) -
      polyToLaurent yPoly =
      -(((z * lam) * (zi * (x_sum - HahnSeries.single 0 xQ)) - polyToLaurent (q₀P * xDiffP))) +
        polyToLaurent (-(Polynomial.C yQ + q₀P * xDiffP) - yPoly) by
    rw [← polyToLaurent_C yQ]; simp only [map_sub, map_neg, map_add, map_mul]; ring]
  exact orderTop_add_le (by rw [HahnSeries.orderTop_neg]; exact hprod_ord) hy_dvd le_rfl le_rfl

private lemma sum_two_mul_odd_yCoord (W : WeierstrassCurve F) [W.IsShortNF]
    (Φ : AddSubgroup (W.toAffine⁄F).toAffine.Point) [Fintype Φ] (g : F → F) :
    ∑ Q : Φ, (if (Q : (W.toAffine⁄F).toAffine.Point) = 0 then 0 else
      2 * g (Affine.Point.xCoord Q.1) * Affine.Point.yCoord Q.1) = 0 := by
  let h : Φ → F := fun Q ↦ if (Q : (W.toAffine⁄F).toAffine.Point) = 0 then 0 else
    g (Affine.Point.xCoord Q.1) * Affine.Point.yCoord Q.1
  have hneg : ∀ Q : Φ, h (-Q) = -h Q := by
    intro Q
    rcases hQ : (Q : (W.toAffine⁄F).toAffine.Point) with _ | ⟨x, y, hns⟩
    · change (Q : (W.toAffine⁄F).toAffine.Point) = 0 at hQ
      have hne : ((-Q : Φ) : (W.toAffine⁄F).toAffine.Point) = 0 := by simp [hQ]
      simp [h, hQ, hne]
    · have h1 := neg_some_xCoord_yCoord W hns
      have h2 : ((-Q : Φ) : (W.toAffine⁄F).toAffine.Point) = -Affine.Point.some x y hns := by simp [hQ]
      have hQ0 : Q ≠ 0 := fun e ↦ by simp [e] at hQ
      simp [h, h2, hQ, hQ0]
  have hsum : (∑ Q : Φ, h Q) + ∑ Q : Φ, h Q = 0 := by
    conv_lhs => arg 1; rw [← Equiv.sum_comp (Equiv.neg Φ) h]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun Q _ ↦ by dsimp [Equiv.neg]; rw [hneg Q, neg_add_cancel]
  calc ∑ Q : Φ, (if (Q : (W.toAffine⁄F).toAffine.Point) = 0 then 0 else
        2 * g (Affine.Point.xCoord Q.1) * Affine.Point.yCoord Q.1)
      = ∑ Q : Φ, 2 * h Q := Finset.sum_congr rfl fun Q _ ↦ by
          by_cases hQ : (Q : (W.toAffine⁄F).toAffine.Point) = 0
          · simp [h, show Q = 0 from Subtype.ext hQ]
          · simp [h, hQ, show Q ≠ 0 from fun e ↦ by simp [e] at hQ]; ring
    _ = (∑ Q : Φ, h Q) + ∑ Q : Φ, h Q := by rw [← Finset.mul_sum, two_mul]
    _ = 0 := hsum

section VeluShortNF

variable (W : WeierstrassCurve F) [W.IsShortNF] [W.IsElliptic]
  (Φ : AddSubgroup (W.toAffine⁄F).toAffine.Point) [Finite Φ]

private lemma veluX_veluY_laurent_approx :
    let L := W.functionFieldLaurentExpansion
    let zi : F⸨X⸩ := HahnSeries.single (-1) 1
    let V := veluV W Φ
    let U := veluW W Φ
    ((5 : ℤ) : WithTop ℤ) ≤
      (L (Affine.veluX W.toAffine Φ) -
        (zi ^ 2 + polyToLaurent (Polynomial.C (V - W.a₄) * Polynomial.X ^ 2 +
          Polynomial.C (U - W.a₆) * Polynomial.X ^ 4))).orderTop ∧
    ((4 : ℤ) : WithTop ℤ) ≤
      (L (Affine.veluY W.toAffine Φ) -
        (-(zi ^ 3) + polyToLaurent (Polynomial.C (V + W.a₄) * Polynomial.X +
          Polynomial.C (2 * U + W.a₆) * Polynomial.X ^ 3))).orderTop := by
  intro L zi V U
  classical
  let _ := Fintype.ofFinite Φ
  let z : F⸨X⸩ := HahnSeries.single 1 1
  have hz2_eq : zi ^ 2 * z ^ 2 = 1 := single_neg_one_pow_mul_single_one_pow 2
  have hz3_eq : zi ^ 3 * z ^ 3 = 1 := single_neg_one_pow_mul_single_one_pow 3
  set uinv : F⸨X⸩ := HahnSeries.ofPowerSeries ℤ F ((W.formalU).invOfUnit 1)
  let u₀P : F[X] := 1 - Polynomial.C W.a₄ * Polynomial.X ^ 4 - Polynomial.C W.a₆ * Polynomial.X ^ 6
  have huinv_approx : ((7 : ℤ) : WithTop ℤ) ≤ (uinv - polyToLaurent u₀P).orderTop :=
    laurent_inv_formalU_approx W
  have hLX : L (Affine.genericX W.toAffine) = zi ^ 2 * uinv := by simp [L, uinv, zi, HahnSeries.single_pow]
  have hLY : L (Affine.genericY W.toAffine) = -(zi ^ 3 * uinv) := by
    rw [show L (Affine.genericY W.toAffine) = W.functionFieldLaurentExpansion W.toAffine.genericY from rfl,
      W.functionFieldLaurentExpansion_genericY]
    simp [uinv, zi, HahnSeries.single_pow]
  have hLX_approx : ((5 : ℤ) : WithTop ℤ) ≤
      (L (Affine.genericX W.toAffine) - (zi ^ 2 - polyToLaurent (Polynomial.C W.a₄ * Polynomial.X ^ 2 +
        Polynomial.C W.a₆ * Polynomial.X ^ 4))).orderTop := by
    have hpoly : polyToLaurent u₀P = 1 - z ^ 2 * polyToLaurent (Polynomial.C W.a₄ * Polynomial.X ^ 2 +
        Polynomial.C W.a₆ * Polynomial.X ^ 4) := by
      dsimp [u₀P]; simp only [map_sub, map_add, map_mul, map_pow, map_one, polyToLaurent_X]; ring
    rw [show L (Affine.genericX W.toAffine) - (zi ^ 2 - polyToLaurent
        (Polynomial.C W.a₄ * Polynomial.X ^ 2 + Polynomial.C W.a₆ * Polynomial.X ^ 4)) =
        zi ^ 2 * (uinv - polyToLaurent u₀P) by
      rw [hLX, hpoly, mul_sub, mul_sub, mul_one, ← mul_assoc, hz2_eq, one_mul]]
    exact orderTop_mul_ge (orderTop_single_neg_one_pow 2) huinv_approx (by omega)
  have hLY_approx : ((4 : ℤ) : WithTop ℤ) ≤
      (L (Affine.genericY W.toAffine) - (-(zi ^ 3) + polyToLaurent (Polynomial.C W.a₄ * Polynomial.X +
        Polynomial.C W.a₆ * Polynomial.X ^ 3))).orderTop := by
    have hpoly : polyToLaurent u₀P = 1 - z ^ 3 * polyToLaurent (Polynomial.C W.a₄ * Polynomial.X +
        Polynomial.C W.a₆ * Polynomial.X ^ 3) := by
      dsimp [u₀P]; simp only [map_sub, map_add, map_mul, map_pow, map_one, polyToLaurent_X]; ring
    rw [show L (Affine.genericY W.toAffine) - (-(zi ^ 3) + polyToLaurent
        (Polynomial.C W.a₄ * Polynomial.X + Polynomial.C W.a₆ * Polynomial.X ^ 3)) =
        -(zi ^ 3 * (uinv - polyToLaurent u₀P)) by
      rw [hLY, hpoly, mul_sub, mul_sub, mul_one, ← mul_assoc, hz3_eq, one_mul]; ring,
      HahnSeries.orderTop_neg]
    exact orderTop_mul_ge (orderTop_single_neg_one_pow 3) huinv_approx (by omega)
  let px : Φ → F[X] := fun Q ↦
    if (Q : (W.toAffine⁄F).toAffine.Point) = 0 then 0 else
      Polynomial.C (2 * Affine.Point.yCoord Q.1) * Polynomial.X +
        Polynomial.C (3 * Affine.Point.xCoord Q.1 ^ 2 + W.a₄) * Polynomial.X ^ 2 +
        Polynomial.C (4 * Affine.Point.xCoord Q.1 * Affine.Point.yCoord Q.1) * Polynomial.X ^ 3 +
        Polynomial.C (5 * Affine.Point.xCoord Q.1 ^ 3 + 3 * W.a₄ * Affine.Point.xCoord Q.1 +
          2 * W.a₆) * Polynomial.X ^ 4
  let py : Φ → F[X] := fun Q ↦
    if (Q : (W.toAffine⁄F).toAffine.Point) = 0 then 0 else
      Polynomial.C (3 * Affine.Point.xCoord Q.1 ^ 2 + W.a₄) * Polynomial.X +
        Polynomial.C (6 * Affine.Point.xCoord Q.1 * Affine.Point.yCoord Q.1) * Polynomial.X ^ 2 +
        Polynomial.C (2 * (5 * Affine.Point.xCoord Q.1 ^ 3 + 3 * W.a₄ * Affine.Point.xCoord Q.1 +
          2 * W.a₆)) * Polynomial.X ^ 3
  have hsum_px : ∑ Q : Φ, px Q = Polynomial.C V * Polynomial.X ^ 2 + Polynomial.C U * Polynomial.X ^ 4 := by
    have h2y : ∑ Q : Φ, (if (Q : (W.toAffine⁄F).toAffine.Point) = 0 then 0 else
        2 * Affine.Point.yCoord Q.1) = 0 := by simpa using sum_two_mul_odd_yCoord W Φ (fun _ ↦ 1)
    have h4xy : ∑ Q : Φ, (if (Q : (W.toAffine⁄F).toAffine.Point) = 0 then 0 else
        4 * Affine.Point.xCoord Q.1 * Affine.Point.yCoord Q.1) = 0 := by
      convert sum_two_mul_odd_yCoord W Φ (fun x ↦ 2 * x) using 2 with Q; split_ifs <;> ring
    have h1 : ∀ Q : Φ, px Q =
        Polynomial.C (if (Q : (W.toAffine⁄F).toAffine.Point) = 0 then 0 else 2 * Affine.Point.yCoord Q.1) * Polynomial.X +
        Polynomial.C (if (Q : (W.toAffine⁄F).toAffine.Point) = 0 then 0 else 3 * Affine.Point.xCoord Q.1 ^ 2 + W.a₄) * Polynomial.X ^ 2 +
        Polynomial.C (if (Q : (W.toAffine⁄F).toAffine.Point) = 0 then 0 else 4 * Affine.Point.xCoord Q.1 * Affine.Point.yCoord Q.1) * Polynomial.X ^ 3 +
        Polynomial.C (if (Q : (W.toAffine⁄F).toAffine.Point) = 0 then 0 else 5 * Affine.Point.xCoord Q.1 ^ 3 + 3 * W.a₄ * Affine.Point.xCoord Q.1 + 2 * W.a₆) * Polynomial.X ^ 4 :=
      fun Q ↦ by dsimp [px]; split_ifs <;> simp
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.sum_mul, ← map_sum Polynomial.C,
      h2y, h4xy, ← veluV_eq_sum_fintype W Φ, ← veluW_eq_sum_fintype W Φ]
    simp [V, U]
  have hsum_py : ∑ Q : Φ, py Q = Polynomial.C V * Polynomial.X + Polynomial.C (2 * U) * Polynomial.X ^ 3 := by
    have h6xy : ∑ Q : Φ, (if (Q : (W.toAffine⁄F).toAffine.Point) = 0 then 0 else
        6 * Affine.Point.xCoord Q.1 * Affine.Point.yCoord Q.1) = 0 := by
      convert sum_two_mul_odd_yCoord W Φ (fun x ↦ 3 * x) using 2 with Q; split_ifs <;> ring
    have h2U : ∑ Q : Φ, (if (Q : (W.toAffine⁄F).toAffine.Point) = 0 then 0 else
        2 * (5 * Affine.Point.xCoord Q.1 ^ 3 + 3 * W.a₄ * Affine.Point.xCoord Q.1 + 2 * W.a₆)) = 2 * U := by
      rw [show (∑ Q : Φ, _) = ∑ Q : Φ, 2 * (if (Q : (W.toAffine⁄F).toAffine.Point) = 0 then 0 else
          5 * Affine.Point.xCoord Q.1 ^ 3 + 3 * W.a₄ * Affine.Point.xCoord Q.1 + 2 * W.a₆) from
        Finset.sum_congr rfl fun Q _ ↦ by split_ifs <;> ring, ← Finset.mul_sum, ← veluW_eq_sum_fintype]
    have h1 : ∀ Q : Φ, py Q =
        Polynomial.C (if (Q : (W.toAffine⁄F).toAffine.Point) = 0 then 0 else 3 * Affine.Point.xCoord Q.1 ^ 2 + W.a₄) * Polynomial.X +
        Polynomial.C (if (Q : (W.toAffine⁄F).toAffine.Point) = 0 then 0 else 6 * Affine.Point.xCoord Q.1 * Affine.Point.yCoord Q.1) * Polynomial.X ^ 2 +
        Polynomial.C (if (Q : (W.toAffine⁄F).toAffine.Point) = 0 then 0 else 2 * (5 * Affine.Point.xCoord Q.1 ^ 3 + 3 * W.a₄ * Affine.Point.xCoord Q.1 + 2 * W.a₆)) * Polynomial.X ^ 3 :=
      fun Q ↦ by dsimp [py]; split_ifs <;> simp
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.sum_mul, ← map_sum Polynomial.C,
      h6xy, h2U, ← veluV_eq_sum_fintype W Φ]
    simp [V]
  have hsplit_ite : ∀ (c : F⸨X⸩) (p : Φ → F[X]), p 0 = 0 →
      ∑ Q : Φ, (if (Q : (W.toAffine⁄F).toAffine.Point) = 0 then c else polyToLaurent (p Q)) =
      c + ∑ Q : Φ, polyToLaurent (p Q) := by
    intro c p hp0
    have hite : ∀ Q : Φ, (if (Q : (W.toAffine⁄F).toAffine.Point) = 0 then c else polyToLaurent (p Q)) =
        (if Q = 0 then c else 0) + polyToLaurent (p Q) := fun Q ↦ by
      by_cases hQ : Q = 0
      · subst hQ; simp [hp0]
      · simp [hQ, show (Q : (W.toAffine⁄F).toAffine.Point) ≠ 0 from fun e ↦ hQ (Subtype.ext e)]
    rw [Finset.sum_congr rfl fun Q _ ↦ hite Q, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp
  constructor
  · have hX_sum : L (Affine.veluX W.toAffine Φ) =
        ∑ Q : Φ, (L (Affine.translation W.toAffine Q.1 (Affine.genericX W.toAffine)) -
          HahnSeries.single 0 (Affine.Point.xCoord Q.1)) := by
      rw [Affine.veluX_def, map_sub, AlgHom.commutes, ← single_zero_eq_algebraMap, map_sum]
      simp_rw [← HahnSeries.C_apply]
      rw [map_sum (HahnSeries.C : F →+* F⸨X⸩), ← Finset.sum_sub_distrib]
    have hX_poly : zi ^ 2 + polyToLaurent (Polynomial.C (V - W.a₄) * Polynomial.X ^ 2 +
        Polynomial.C (U - W.a₆) * Polynomial.X ^ 4) =
        (zi ^ 2 - polyToLaurent (Polynomial.C W.a₄ * Polynomial.X ^ 2 +
          Polynomial.C W.a₆ * Polynomial.X ^ 4)) + ∑ Q : Φ, polyToLaurent (px Q) := by
      rw [← map_sum, hsum_px]; simp only [map_sub, map_add, map_mul, map_pow]; ring
    rw [hX_sum, hX_poly, ← hsplit_ite _ px (by simp [px]), ← Finset.sum_sub_distrib]
    refine orderTop_sum_ge Finset.univ _ fun Q _ ↦ ?_
    rcases hQ : (Q : (W.toAffine⁄F).toAffine.Point) with _ | ⟨xQ, yQ, hns⟩
    · change (Q : (W.toAffine⁄F).toAffine.Point) = 0 at hQ
      rw [← Affine.Point.zero_def]
      simpa [hQ, Affine.translation_zero] using hLX_approx
    · have hQval : Q.1 = Affine.Point.some xQ yQ hns := hQ
      simp only [hQval, Affine.Point.some_ne_zero, ↓reduceIte, px,
        Affine.Point.xCoord_some, Affine.Point.yCoord_some, sub_sub]
      rw [show HahnSeries.single 0 xQ + polyToLaurent _ =
          polyToLaurent (Polynomial.C xQ + Polynomial.C (2 * yQ) * Polynomial.X +
            Polynomial.C (3 * xQ ^ 2 + W.a₄) * Polynomial.X ^ 2 +
            Polynomial.C (4 * xQ * yQ) * Polynomial.X ^ 3 +
            Polynomial.C (5 * xQ ^ 3 + 3 * W.a₄ * xQ + 2 * W.a₆) * Polynomial.X ^ 4) by
        rw [← polyToLaurent_C xQ]; simp only [map_add]; ring]
      exact (laurent_translation_approx W hns).1
  · have hY_sum : L (Affine.veluY W.toAffine Φ) =
        ∑ Q : Φ, (L (Affine.translation W.toAffine Q.1 (Affine.genericY W.toAffine)) -
          HahnSeries.single 0 (Affine.Point.yCoord Q.1)) := by
      rw [Affine.veluY_def, map_sub, AlgHom.commutes, ← single_zero_eq_algebraMap, map_sum]
      simp_rw [← HahnSeries.C_apply]
      rw [map_sum (HahnSeries.C : F →+* F⸨X⸩), ← Finset.sum_sub_distrib]
    have hY_poly : -(zi ^ 3) + polyToLaurent (Polynomial.C (V + W.a₄) * Polynomial.X +
        Polynomial.C (2 * U + W.a₆) * Polynomial.X ^ 3) =
        (-(zi ^ 3) + polyToLaurent (Polynomial.C W.a₄ * Polynomial.X +
          Polynomial.C W.a₆ * Polynomial.X ^ 3)) + ∑ Q : Φ, polyToLaurent (py Q) := by
      rw [← map_sum, hsum_py]; simp only [map_add, map_mul, map_pow]; ring
    rw [hY_sum, hY_poly, ← hsplit_ite _ py (by simp [py]), ← Finset.sum_sub_distrib]
    refine orderTop_sum_ge Finset.univ _ fun Q _ ↦ ?_
    rcases hQ : (Q : (W.toAffine⁄F).toAffine.Point) with _ | ⟨xQ, yQ, hns⟩
    · change (Q : (W.toAffine⁄F).toAffine.Point) = 0 at hQ
      rw [← Affine.Point.zero_def]
      simpa [hQ, Affine.translation_zero] using hLY_approx
    · have hQval : Q.1 = Affine.Point.some xQ yQ hns := hQ
      simp only [hQval, Affine.Point.some_ne_zero, ↓reduceIte, py,
        Affine.Point.xCoord_some, Affine.Point.yCoord_some, sub_sub]
      rw [show HahnSeries.single 0 yQ + polyToLaurent _ =
          polyToLaurent (Polynomial.C yQ + Polynomial.C (3 * xQ ^ 2 + W.a₄) * Polynomial.X +
            Polynomial.C (6 * xQ * yQ) * Polynomial.X ^ 2 +
            Polynomial.C (2 * (5 * xQ ^ 3 + 3 * W.a₄ * xQ + 2 * W.a₆)) * Polynomial.X ^ 3) by
        rw [← polyToLaurent_C yQ]; simp only [map_add]; ring]
      exact (laurent_translation_approx W hns).2

/-- **Explicit short-Weierstrass Vélu curve** (characteristic-free): when `W` is in short normal
form, `W.toAffine.veluCurve Φ` has `A₁ = A₂ = A₃ = 0`, `A₄ = W.a₄ - 5 * veluV W Φ`, and
`A₆ = W.a₆ - 7 * veluW Φ`. -/
theorem veluCurve_eq_shortWeierstrass :
    W.toAffine.veluCurve Φ = ⟨0, 0, 0, W.a₄ - 5 * veluV W Φ, W.a₆ - 7 * veluW W Φ⟩ := by
  set L := W.functionFieldLaurentExpansion
  let zi : F⸨X⸩ := HahnSeries.single (-1) 1
  let z : F⸨X⸩ := HahnSeries.single 1 1
  set V := veluV W Φ
  set U := veluW W Φ
  set X_v : F⸨X⸩ := L (Affine.veluX W.toAffine Φ)
  set Y_v : F⸨X⸩ := L (Affine.veluY W.toAffine Φ)
  let X₀ : F⸨X⸩ := zi ^ 2 + polyToLaurent (Polynomial.C (V - W.a₄) * Polynomial.X ^ 2 +
    Polynomial.C (U - W.a₆) * Polynomial.X ^ 4)
  let Y₀ : F⸨X⸩ := -(zi ^ 3) + polyToLaurent (Polynomial.C (V + W.a₄) * Polynomial.X +
    Polynomial.C (2 * U + W.a₆) * Polynomial.X ^ 3)
  have hXY := veluX_veluY_laurent_approx W Φ
  have hX_ord : ((5 : ℤ) : WithTop ℤ) ≤ (X_v - X₀).orderTop := hXY.1
  have hY_ord : ((4 : ℤ) : WithTop ℤ) ≤ (Y_v - Y₀).orderTop := hXY.2
  have hX_tail : ((2 : ℤ) : WithTop ℤ) ≤ (X_v - zi ^ 2).orderTop := by
    rw [show X_v - zi ^ 2 = (X_v - X₀) + polyToLaurent ((Polynomial.X : F[X]) ^ 2 *
        (Polynomial.C (V - W.a₄) + Polynomial.C (U - W.a₆) * Polynomial.X ^ 2)) by
      dsimp [X₀]; simp only [map_mul, map_add, map_pow]; ring]
    exact orderTop_add_le hX_ord (polyToLaurent_X_pow_mul_orderTop 2 _) (by omega) le_rfl
  have hY_tail : ((1 : ℤ) : WithTop ℤ) ≤ (Y_v - (-(zi ^ 3))).orderTop := by
    rw [show Y_v - (-(zi ^ 3)) = (Y_v - Y₀) + polyToLaurent ((Polynomial.X : F[X]) ^ 1 *
        (Polynomial.C (V + W.a₄) + Polynomial.C (2 * U + W.a₆) * Polynomial.X ^ 2)) by
      dsimp [Y₀]; simp only [pow_one, map_mul, map_add, map_pow]; ring]
    exact orderTop_add_le hY_ord (polyToLaurent_X_pow_mul_orderTop 1 _) (by omega) le_rfl
  have hzi2 : ((-2 : ℤ) : WithTop ℤ) ≤ (zi ^ 2).orderTop := orderTop_single_neg_one_pow 2
  have hzi3 : ((-3 : ℤ) : WithTop ℤ) ≤ (zi ^ 3).orderTop := orderTop_single_neg_one_pow 3
  have hX₀_ord : ((-2 : ℤ) : WithTop ℤ) ≤ X₀.orderTop :=
    orderTop_add_le hzi2 (polyToLaurent_orderTop_ge_zero _) le_rfl (by omega)
  have hY₀_ord : ((-3 : ℤ) : WithTop ℤ) ≤ Y₀.orderTop :=
    orderTop_add_le (by rw [HahnSeries.orderTop_neg]; exact hzi3)
      (polyToLaurent_orderTop_ge_zero _) le_rfl (by omega)
  have hXv_ord : ((-2 : ℤ) : WithTop ℤ) ≤ X_v.orderTop :=
    orderTop_le_of_sub_eq_add hX_ord hX₀_ord (by decide)
  have hYv_ord : ((-3 : ℤ) : WithTop ℤ) ≤ Y_v.orderTop :=
    orderTop_le_of_sub_eq_add hY_ord hY₀_ord (by decide)
  have hY2_ord : ((1 : ℤ) : WithTop ℤ) ≤ (Y_v ^ 2 - Y₀ ^ 2).orderTop := by
    rw [sq, sq]; exact orderTop_sub_mul_of_le hY_ord hY_ord hY₀_ord hY₀_ord (by omega) (by omega) (by omega)
  have hX2_ord : ((3 : ℤ) : WithTop ℤ) ≤ (X_v ^ 2 - X₀ ^ 2).orderTop := by
    rw [sq, sq]; exact orderTop_sub_mul_of_le hX_ord hX_ord hX₀_ord hX₀_ord (by omega) (by omega) (by omega)
  have hX3_ord : ((1 : ℤ) : WithTop ℤ) ≤ (X_v ^ 3 - X₀ ^ 3).orderTop := by
    rw [show X_v ^ 3 = X_v ^ 2 * X_v by ring, show X₀ ^ 3 = X₀ ^ 2 * X₀ by ring]
    exact orderTop_sub_mul_of_le hX2_ord hX_ord
      (by rw [sq]; exact orderTop_mul_ge hX₀_ord hX₀_ord (k := -4) (by omega))
      hX₀_ord (by omega) (by omega) (by omega)
  have hshort_poly : ((1 : ℤ) : WithTop ℤ) ≤
      (Y₀ ^ 2 - X₀ ^ 3 - HahnSeries.single 0 (W.a₄ - 5 * V) * X₀ -
        HahnSeries.single 0 (W.a₆ - 7 * U)).orderTop := by
    let X₀P : F[X] := 1 + Polynomial.C (V - W.a₄) * Polynomial.X ^ 4 +
      Polynomial.C (U - W.a₆) * Polynomial.X ^ 6
    let Y₀P : F[X] := -1 + Polynomial.C (V + W.a₄) * Polynomial.X ^ 4 +
      Polynomial.C (2 * U + W.a₆) * Polynomial.X ^ 6
    have hz2_eq : zi ^ 2 * z ^ 2 = 1 := single_neg_one_pow_mul_single_one_pow 2
    have hz3_eq : zi ^ 3 * z ^ 3 = 1 := single_neg_one_pow_mul_single_one_pow 3
    have hz6_eq : zi ^ 6 * z ^ 6 = 1 := single_neg_one_pow_mul_single_one_pow 6
    have hz_eq : polyToLaurent (Polynomial.X : F[X]) = z := polyToLaurent_X
    have hX₀_eq : X₀ = zi ^ 2 * polyToLaurent X₀P := by
      symm
      calc zi ^ 2 * polyToLaurent X₀P
          = zi ^ 2 * (1 + polyToLaurent (Polynomial.C (V - W.a₄)) * z ^ 4 +
              polyToLaurent (Polynomial.C (U - W.a₆)) * z ^ 6) := by
            dsimp [X₀P]; simp only [map_add, map_mul, map_pow, map_one, hz_eq]
        _ = zi ^ 2 + polyToLaurent (Polynomial.C (V - W.a₄)) * ((zi ^ 2 * z ^ 2) * z ^ 2) +
              polyToLaurent (Polynomial.C (U - W.a₆)) * ((zi ^ 2 * z ^ 2) * z ^ 4) := by ring
        _ = X₀ := by
            rw [hz2_eq, one_mul]
            dsimp [X₀]; simp only [map_add, map_mul, map_pow, hz_eq]; ring
    have hY₀_eq : Y₀ = zi ^ 3 * polyToLaurent Y₀P := by
      symm
      calc zi ^ 3 * polyToLaurent Y₀P
          = zi ^ 3 * (-1 + polyToLaurent (Polynomial.C (V + W.a₄)) * z ^ 4 +
              polyToLaurent (Polynomial.C (2 * U + W.a₆)) * z ^ 6) := by
            dsimp [Y₀P]; simp only [map_add, map_mul, map_pow, map_neg, map_one, hz_eq]
        _ = -(zi ^ 3) + polyToLaurent (Polynomial.C (V + W.a₄)) * ((zi ^ 3 * z ^ 3) * z) +
              polyToLaurent (Polynomial.C (2 * U + W.a₆)) * ((zi ^ 3 * z ^ 3) * z ^ 3) := by ring
        _ = Y₀ := by
            rw [hz3_eq, one_mul]
            dsimp [Y₀]; simp only [map_add, map_mul, map_pow, hz_eq]; ring
    have ha4_eq : HahnSeries.single 0 (W.a₄ - 5 * V) * X₀ =
        zi ^ 6 * polyToLaurent (Polynomial.C (W.a₄ - 5 * V) * Polynomial.X ^ 4 * X₀P) := by
      rw [hX₀_eq, ← polyToLaurent_C (W.a₄ - 5 * V)]; simp only [map_mul, map_pow, hz_eq]
      have h4 : zi ^ 6 * (z ^ 6 * zi ^ 2) = zi ^ 6 * z ^ 4 := by
        calc zi ^ 6 * (z ^ 6 * zi ^ 2) = zi ^ 6 * (z ^ 4 * (z ^ 2 * zi ^ 2)) := by ring
          _ = zi ^ 6 * z ^ 4 := by rw [mul_comm (z ^ 2) (zi ^ 2), hz2_eq, mul_one]
      calc polyToLaurent (Polynomial.C (W.a₄ - 5 * V)) * (zi ^ 2 * polyToLaurent X₀P)
          = (zi ^ 6 * z ^ 6) * (polyToLaurent (Polynomial.C (W.a₄ - 5 * V)) *
              (zi ^ 2 * polyToLaurent X₀P)) := by rw [hz6_eq, one_mul]
        _ = zi ^ 6 * (z ^ 6 * zi ^ 2) * polyToLaurent (Polynomial.C (W.a₄ - 5 * V)) *
              polyToLaurent X₀P := by ring
        _ = zi ^ 6 * (polyToLaurent (Polynomial.C (W.a₄ - 5 * V)) * z ^ 4 *
              polyToLaurent X₀P) := by rw [h4]; ring
    have ha6_eq : HahnSeries.single 0 (W.a₆ - 7 * U) =
        zi ^ 6 * polyToLaurent (Polynomial.C (W.a₆ - 7 * U) * Polynomial.X ^ 6) := by
      rw [← polyToLaurent_C (W.a₆ - 7 * U)]; simp only [map_mul, map_pow, hz_eq]
      calc polyToLaurent (Polynomial.C (W.a₆ - 7 * U))
          = (zi ^ 6 * z ^ 6) * polyToLaurent (Polynomial.C (W.a₆ - 7 * U)) := by rw [hz6_eq, one_mul]
        _ = zi ^ 6 * (polyToLaurent (Polynomial.C (W.a₆ - 7 * U)) * z ^ 6) := by ring
    rw [show Y₀ ^ 2 - X₀ ^ 3 - HahnSeries.single 0 (W.a₄ - 5 * V) * X₀ -
        HahnSeries.single 0 (W.a₆ - 7 * U) =
        zi ^ 6 * polyToLaurent (Y₀P ^ 2 - X₀P ^ 3 -
          Polynomial.C (W.a₄ - 5 * V) * Polynomial.X ^ 4 * X₀P -
          Polynomial.C (W.a₆ - 7 * U) * Polynomial.X ^ 6) by
      rw [ha4_eq, hY₀_eq, hX₀_eq, ha6_eq]; simp only [map_sub, map_pow]; ring]
    have hp_factor : Y₀P ^ 2 - X₀P ^ 3 -
        Polynomial.C (W.a₄ - 5 * V) * Polynomial.X ^ 4 * X₀P -
        Polynomial.C (W.a₆ - 7 * U) * Polynomial.X ^ 6 =
        Polynomial.X ^ 8 * (
          (Polynomial.C (V + W.a₄) + Polynomial.C (2 * U + W.a₆) * Polynomial.X ^ 2) ^ 2 -
          (Polynomial.C (V - W.a₄) + Polynomial.C (U - W.a₆) * Polynomial.X ^ 2) ^ 2 *
            (3 + Polynomial.X ^ 4 * (Polynomial.C (V - W.a₄) +
              Polynomial.C (U - W.a₆) * Polynomial.X ^ 2)) -
          Polynomial.C (W.a₄ - 5 * V) * (Polynomial.C (V - W.a₄) +
            Polynomial.C (U - W.a₆) * Polynomial.X ^ 2)) := by
      dsimp [X₀P, Y₀P]; simp only [map_add, map_sub, map_mul, map_ofNat]; ring
    exact orderTop_mul_ge (orderTop_single_neg_one_pow 6)
      (hp_factor ▸ (show ((7 : ℤ) : WithTop ℤ) ≤ 8 by decide).trans
        (polyToLaurent_X_pow_mul_orderTop 8 _)) (by omega)
  have hshort_v : ((1 : ℤ) : WithTop ℤ) ≤
      (Y_v ^ 2 - X_v ^ 3 - HahnSeries.single 0 (W.a₄ - 5 * V) * X_v -
        HahnSeries.single 0 (W.a₆ - 7 * U)).orderTop := by
    rw [show Y_v ^ 2 - X_v ^ 3 - HahnSeries.single 0 (W.a₄ - 5 * V) * X_v -
        HahnSeries.single 0 (W.a₆ - 7 * U) =
        (Y_v ^ 2 - Y₀ ^ 2) - (X_v ^ 3 - X₀ ^ 3) -
          HahnSeries.single 0 (W.a₄ - 5 * V) * (X_v - X₀) +
          (Y₀ ^ 2 - X₀ ^ 3 - HahnSeries.single 0 (W.a₄ - 5 * V) * X₀ -
            HahnSeries.single 0 (W.a₆ - 7 * U)) by ring]
    have h4_ord : ((5 : ℤ) : WithTop ℤ) ≤ (HahnSeries.single 0 (W.a₄ - 5 * V) * (X_v - X₀)).orderTop := by
      have h0_ord : ((0 : ℤ) : WithTop ℤ) ≤ (HahnSeries.single (0 : ℤ) (W.a₄ - 5 * V)).orderTop := by
        rw [HahnSeries.le_orderTop_iff_forall]
        intro j hj; exact HahnSeries.coeff_single_of_ne (ne_of_lt (WithTop.coe_lt_coe.mp hj))
      exact orderTop_mul_ge h0_ord hX_ord (by omega)
    exact orderTop_add_le (orderTop_sub_le (orderTop_sub_le hY2_ord hX3_ord le_rfl le_rfl)
      h4_ord le_rfl (by omega)) hshort_poly le_rfl le_rfl
  set W' := W.toAffine.veluCurve Φ
  have heqL := congrArg L ((Affine.equation_baseChange_iff _ _ _).mp (Affine.equation_veluX_veluY W.toAffine Φ))
  simp only [map_add, map_mul, map_pow, AlgHom.commutes, ← single_zero_eq_algebraMap] at heqL
  let R : F⸨X⸩ :=
    HahnSeries.single 0 W'.a₁ * (X_v * Y_v) - HahnSeries.single 0 W'.a₂ * (X_v ^ 2) +
      HahnSeries.single 0 W'.a₃ * Y_v -
      HahnSeries.single 0 (W'.a₄ - (W.a₄ - 5 * V)) * X_v -
      HahnSeries.single 0 (W'.a₆ - (W.a₆ - 7 * U))
  have hR_eq : R = -(Y_v ^ 2 - X_v ^ 3 - HahnSeries.single 0 (W.a₄ - 5 * V) * X_v -
      HahnSeries.single 0 (W.a₆ - 7 * U)) := by
    have h0 : Y_v ^ 2 + HahnSeries.single 0 W'.a₁ * X_v * Y_v + HahnSeries.single 0 W'.a₃ * Y_v =
        X_v ^ 3 + HahnSeries.single 0 W'.a₂ * X_v ^ 2 + HahnSeries.single 0 W'.a₄ * X_v +
          HahnSeries.single 0 W'.a₆ := by simpa [X_v, Y_v, single_zero_eq_algebraMap] using heqL
    dsimp [R]; simp only [single_zero_sub]; linear_combination h0
  have hR_c : ∀ i : ℤ, i < 1 → R.coeff i = 0 := fun i hi ↦ HahnSeries.coeff_eq_zero_of_lt_orderTop
    (lt_of_lt_of_le (WithTop.coe_lt_coe.mpr hi)
      (by rw [hR_eq, HahnSeries.orderTop_neg]; exact hshort_v))
  have hXY_coeff : (X_v * Y_v).coeff (-5) = -1 := by
    have h_ord : ((-4 : ℤ) : WithTop ℤ) ≤ (X_v * Y_v - -(zi ^ 5)).orderTop := by
      rw [show -(zi ^ 5) = zi ^ 2 * (-(zi ^ 3)) by ring]
      exact orderTop_sub_mul_of_le hX_tail hY_tail hzi2
        (by rw [HahnSeries.orderTop_neg]; exact hzi3) (by omega) (by omega) (by omega)
    rw [coeff_eq_of_lt_orderTop_sub (lt_of_lt_of_le (by decide) h_ord)]
    simp [zi, HahnSeries.single_pow]
  have hX2_ord : ((-4 : ℤ) : WithTop ℤ) ≤ (X_v ^ 2).orderTop := by
    rw [sq]; exact orderTop_mul_ge hXv_ord hXv_ord (by omega)
  have hX2_coeff4 : (X_v ^ 2).coeff (-4) = 1 := by
    have h_ord : ((-1 : ℤ) : WithTop ℤ) ≤ (X_v ^ 2 - zi ^ 4).orderTop := by
      rw [sq, show zi ^ 4 = zi ^ 2 * zi ^ 2 by ring]
      exact orderTop_sub_mul_of_le hX_tail hX_tail hzi2 hzi2 (by omega) (by omega) (by omega)
    rw [coeff_eq_of_lt_orderTop_sub (lt_of_lt_of_le (by decide) h_ord)]
    simp [zi, HahnSeries.single_pow]
  have hY_coeff3 : Y_v.coeff (-3) = -1 := by
    rw [coeff_eq_of_lt_orderTop_sub (lt_of_lt_of_le (by decide) hY_tail)]
    simp [zi, HahnSeries.single_pow]
  have hX_coeff2 : X_v.coeff (-2) = 1 := by
    rw [coeff_eq_of_lt_orderTop_sub (lt_of_lt_of_le (by decide) hX_tail)]
    simp [zi, HahnSeries.single_pow]
  have ha1 : W'.a₁ = 0 := by
    have hc := hR_c (-5) (by decide)
    have hX2c : (X_v ^ 2).coeff (-5) = 0 := HahnSeries.coeff_eq_zero_of_lt_orderTop (lt_of_lt_of_le (by decide) hX2_ord)
    have hYc : Y_v.coeff (-5) = 0 := HahnSeries.coeff_eq_zero_of_lt_orderTop (lt_of_lt_of_le (by decide) hYv_ord)
    have hXc : X_v.coeff (-5) = 0 := HahnSeries.coeff_eq_zero_of_lt_orderTop (lt_of_lt_of_le (by decide) hXv_ord)
    simp only [R, HahnSeries.coeff_sub, HahnSeries.coeff_add, HahnSeries.coeff_single_zero_mul,
      hXY_coeff, hX2c, hYc, hXc, mul_zero, mul_neg_one, sub_zero, add_zero,
      HahnSeries.coeff_single_of_ne (by decide : (-5 : ℤ) ≠ 0), neg_eq_zero] at hc
    exact hc
  have ha2 : W'.a₂ = 0 := by
    have hc := hR_c (-4) (by decide)
    have hYc : Y_v.coeff (-4) = 0 := HahnSeries.coeff_eq_zero_of_lt_orderTop (lt_of_lt_of_le (by decide) hYv_ord)
    have hXc : X_v.coeff (-4) = 0 := HahnSeries.coeff_eq_zero_of_lt_orderTop (lt_of_lt_of_le (by decide) hXv_ord)
    simp only [R, ha1, HahnSeries.coeff_sub, HahnSeries.coeff_add, HahnSeries.coeff_single_zero_mul,
      hX2_coeff4, hYc, hXc, zero_mul, mul_one, mul_zero, zero_sub, sub_zero, add_zero,
      HahnSeries.coeff_single_of_ne (by decide : (-4 : ℤ) ≠ 0), neg_eq_zero] at hc
    exact hc
  have ha3 : W'.a₃ = 0 := by
    have hc := hR_c (-3) (by decide)
    have hXc : X_v.coeff (-3) = 0 := HahnSeries.coeff_eq_zero_of_lt_orderTop (lt_of_lt_of_le (by decide) hXv_ord)
    simp only [R, ha1, ha2, HahnSeries.coeff_sub, HahnSeries.coeff_add, HahnSeries.coeff_single_zero_mul,
      hY_coeff3, hXc, zero_mul, mul_neg_one, mul_zero, sub_zero, zero_add,
      HahnSeries.coeff_single_of_ne (by decide : (-3 : ℤ) ≠ 0), neg_eq_zero] at hc
    exact hc
  have ha4 : W'.a₄ = W.a₄ - 5 * V := by
    have hc := hR_c (-2) (by decide)
    simp only [R, ha1, ha2, ha3, HahnSeries.coeff_sub, HahnSeries.coeff_add,
      HahnSeries.coeff_single_zero_mul, hX_coeff2, zero_mul, sub_zero, zero_add, zero_sub,
      mul_one, HahnSeries.coeff_single_of_ne (by decide : (-2 : ℤ) ≠ 0)] at hc
    exact sub_eq_zero.mp (neg_eq_zero.mp hc)
  have ha6 : W'.a₆ = W.a₆ - 7 * U := by
    have hc := hR_c 0 (by decide)
    simp only [R, ha1, ha2, ha3, ha4, sub_self, HahnSeries.coeff_sub, HahnSeries.coeff_add,
      HahnSeries.coeff_single_zero_mul, zero_mul, zero_add, zero_sub,
      HahnSeries.coeff_single_same] at hc
    exact sub_eq_zero.mp (neg_eq_zero.mp hc)
  ext <;> simp [W', ha1, ha2, ha3, ha4, ha6]

instance isShortNF_veluCurve : (W.toAffine.veluCurve Φ).IsShortNF where
  a₁ := by rw [veluCurve_eq_shortWeierstrass]
  a₂ := by rw [veluCurve_eq_shortWeierstrass]
  a₃ := by rw [veluCurve_eq_shortWeierstrass]

end VeluShortNF

section PointMapBaseChange

variable {K : Type*} [Field K] [DecidableEq K] (W : WeierstrassCurve F) (f : F →+* K)

/-- Transport of points along an arbitrary field homomorphism `f : F →+* K` between
self-base-changed models `(W⁄F).Point` and `((W.map f)⁄K).Point`. -/
noncomputable def pointMapBaseChange :
    (W.toAffine⁄F).toAffine.Point →+ ((W.map f).toAffine⁄K).toAffine.Point :=
  letI : Algebra F K := f.toAlgebra
  have hbc : (W.toAffine⁄K).toAffine = (W.map f).toAffine := by ext <;> rfl
  (Affine.Point.equivBaseChangeSelf (W.map f).toAffine).toAddMonoidHom.comp
    ((AddEquiv.cast (M := fun V : Affine K ↦ V.Point) hbc).toAddMonoidHom.comp
      (Affine.Point.map (W' := W.toAffine) (Algebra.ofId F K)))

lemma pointMapBaseChange_injective : Function.Injective (pointMapBaseChange W f) := by
  let _ : Algebra F K := f.toAlgebra
  have hbc : (W.toAffine⁄K).toAffine = (W.map f).toAffine := by ext <;> rfl
  exact (Affine.Point.equivBaseChangeSelf (W.map f).toAffine).injective.comp
    ((AddEquiv.cast (M := fun V : Affine K ↦ V.Point) hbc).injective.comp
      (Affine.Point.map_injective (Algebra.ofId F K)))

@[simp]
lemma xCoord_pointMapBaseChange (Q : (W.toAffine⁄F).toAffine.Point) :
    Affine.Point.xCoord (pointMapBaseChange W f Q) = f (Affine.Point.xCoord Q) := by
  let _ : Algebra F K := f.toAlgebra
  rcases Q with _ | ⟨x, y, h⟩
  · change Affine.Point.xCoord (pointMapBaseChange W f 0) = f (Affine.Point.xCoord (0 : _))
    rw [map_zero]; simp
  · simp only [pointMapBaseChange, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
      Affine.Point.xCoord_equivBaseChangeSelf, Affine.Point.map_some, AddEquiv.cast_apply]
    rw [Affine.Point.cast_some (by ext <;> rfl), Affine.Point.xCoord_some,
      Affine.Point.xCoord_some]; rfl

@[simp]
lemma yCoord_pointMapBaseChange (Q : (W.toAffine⁄F).toAffine.Point) :
    Affine.Point.yCoord (pointMapBaseChange W f Q) = f (Affine.Point.yCoord Q) := by
  let _ : Algebra F K := f.toAlgebra
  rcases Q with _ | ⟨x, y, h⟩
  · change Affine.Point.yCoord (pointMapBaseChange W f 0) = f (Affine.Point.yCoord (0 : _))
    rw [map_zero]; simp
  · simp only [pointMapBaseChange, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
      Affine.Point.yCoord_equivBaseChangeSelf, Affine.Point.map_some, AddEquiv.cast_apply]
    rw [Affine.Point.cast_some (by ext <;> rfl), Affine.Point.yCoord_some,
      Affine.Point.yCoord_some]; rfl

end PointMapBaseChange

/-- Base change along `f : F →+* K` commutes with `veluCurve` when `Φ` maps onto `Φ'`. -/
theorem map_veluCurve_of_isShortNF {K : Type*} [Field K] [DecidableEq K] (f : F →+* K)
    (W : WeierstrassCurve F) [W.IsShortNF] [W.IsElliptic]
    (Φ : AddSubgroup (W.toAffine⁄F).toAffine.Point) [Finite Φ]
    (Φ' : AddSubgroup ((W.map f).toAffine⁄K).toAffine.Point) [Finite Φ']
    (hΦ : ∀ Q' : ((W.map f).toAffine⁄K).toAffine.Point, Q' ∈ Φ' ↔
      ∃ Q ∈ Φ, pointMapBaseChange W f Q = Q') :
    (W.toAffine.veluCurve Φ).map f = (W.map f).toAffine.veluCurve Φ' := by
  classical
  have : (W.map f).IsShortNF := W.isShortNF_map f
  have : (W.map f).IsElliptic := inferInstance
  let e : Φ ≃+ Φ' :=
    { toFun := fun Q ↦ ⟨pointMapBaseChange W f Q.1, (hΦ _).mpr ⟨Q.1, Q.2, rfl⟩⟩
      invFun := fun Q' ↦
        let Q := Classical.choose ((hΦ Q'.1).mp Q'.2)
        ⟨Q, (Classical.choose_spec ((hΦ Q'.1).mp Q'.2)).1⟩
      left_inv := fun Q ↦ Subtype.ext <| pointMapBaseChange_injective W f
        (Classical.choose_spec ((hΦ _).mp ((hΦ _).mpr ⟨Q.1, Q.2, rfl⟩))).2
      right_inv := fun Q' ↦ Subtype.ext (Classical.choose_spec ((hΦ Q'.1).mp Q'.2)).2
      map_add' := fun Q₁ Q₂ ↦ Subtype.ext ((pointMapBaseChange W f).map_add Q₁.1 Q₂.1) }
  have hzero : ∀ Q : Φ, (e Q : ((W.map f).toAffine⁄K).toAffine.Point) = 0 ↔
      (Q : (W.toAffine⁄F).toAffine.Point) = 0 := fun Q ↦
    (pointMapBaseChange_injective W f).eq_iff' (map_zero (pointMapBaseChange W f))
  let _ := Fintype.ofFinite Φ
  let _ := Fintype.ofFinite Φ'
  have hsum_map : ∀ (g₁ : F → F) (g₂ : K → K) (h0 : g₁ 0 = g₁ 0)
      (hg : ∀ x : F, f (g₁ x) = g₂ (f x)),
      f (∑ Q : Φ, if (Q : (W.toAffine⁄F).toAffine.Point) = 0 then 0 else g₁ (Affine.Point.xCoord Q.1)) =
        ∑ Q' : Φ', if (Q' : ((W.map f).toAffine⁄K).toAffine.Point) = 0 then 0 else
          g₂ (Affine.Point.xCoord Q'.1) := fun g₁ g₂ _ hg ↦ by
    rw [map_sum, ← Equiv.sum_comp e.toEquiv]
    refine Finset.sum_congr rfl fun Q _ ↦ ?_
    by_cases hQ : (Q : (W.toAffine⁄F).toAffine.Point) = 0
    · simp [hQ, (hzero Q).mpr hQ]
    · have hQe : pointMapBaseChange W f Q.1 ≠ 0 := fun h ↦ hQ ((hzero Q).mp h)
      change f (if (Q : (W.toAffine⁄F).toAffine.Point) = 0 then 0 else g₁ _) =
        if pointMapBaseChange W f Q.1 = 0 then 0 else g₂ (Affine.Point.xCoord (pointMapBaseChange W f Q.1))
      simp [hQ, hQe, hg]
  have hV : f (veluV W Φ) = veluV (W.map f) Φ' := by
    rw [veluV_eq_sum_fintype, veluV_eq_sum_fintype]
    exact hsum_map (fun x ↦ 3 * x ^ 2 + W.a₄) (fun x ↦ 3 * x ^ 2 + (W.map f).a₄) rfl
      fun x ↦ by simp [WeierstrassCurve.map, map_ofNat]
  have hU : f (veluW W Φ) = veluW (W.map f) Φ' := by
    rw [veluW_eq_sum_fintype, veluW_eq_sum_fintype]
    exact hsum_map (fun x ↦ 5 * x ^ 3 + 3 * W.a₄ * x + 2 * W.a₆)
      (fun x ↦ 5 * x ^ 3 + 3 * (W.map f).a₄ * x + 2 * (W.map f).a₆) rfl
      fun x ↦ by simp [WeierstrassCurve.map, map_ofNat]
  rw [veluCurve_eq_shortWeierstrass, veluCurve_eq_shortWeierstrass (W.map f) Φ']
  ext <;> simp [WeierstrassCurve.map, hV, hU, map_ofNat]

section VeluShortNF

variable (W : WeierstrassCurve F) [W.IsShortNF] [W.IsElliptic]
  (Φ : AddSubgroup (W.toAffine⁄F).toAffine.Point) [Finite Φ]

/-- The formal power series of a Vélu isogeny `W → W / Φ` (for `W` in short normal form) has
linear coefficient `1`. -/
theorem coeff_one_formalSeries_veluIsogeny :
    PowerSeries.coeff 1 (Affine.veluIsogeny W.toAffine Φ).formalSeries = 1 := by
  set φ := Affine.veluIsogeny W.toAffine Φ
  set L := W.functionFieldLaurentExpansion
  let zi : F⸨X⸩ := HahnSeries.single (-1) 1
  let z : F⸨X⸩ := HahnSeries.single 1 1
  set X_v : F⸨X⸩ := L (Affine.veluX W.toAffine Φ)
  set Y_v : F⸨X⸩ := L (Affine.veluY W.toAffine Φ)
  have hXY := veluX_veluY_laurent_approx W Φ
  have hX_tail : ((2 : ℤ) : WithTop ℤ) ≤ (X_v - zi ^ 2).orderTop := by
    rw [show X_v - zi ^ 2 = (X_v - (zi ^ 2 + polyToLaurent (Polynomial.C (veluV W Φ - W.a₄) *
        Polynomial.X ^ 2 + Polynomial.C (veluW W Φ - W.a₆) * Polynomial.X ^ 4))) +
        polyToLaurent ((Polynomial.X : F[X]) ^ 2 * (Polynomial.C (veluV W Φ - W.a₄) +
          Polynomial.C (veluW W Φ - W.a₆) * Polynomial.X ^ 2)) by
      simp only [map_mul, map_add, map_pow]; ring]
    exact orderTop_add_le hXY.1 (polyToLaurent_X_pow_mul_orderTop 2 _) (by omega) le_rfl
  have hY_tail : ((1 : ℤ) : WithTop ℤ) ≤ (Y_v - (-(zi ^ 3))).orderTop := by
    rw [show Y_v - (-(zi ^ 3)) = (Y_v - (-(zi ^ 3) + polyToLaurent
        (Polynomial.C (veluV W Φ + W.a₄) * Polynomial.X +
          Polynomial.C (2 * veluW W Φ + W.a₆) * Polynomial.X ^ 3))) +
        polyToLaurent ((Polynomial.X : F[X]) ^ 1 * (Polynomial.C (veluV W Φ + W.a₄) +
          Polynomial.C (2 * veluW W Φ + W.a₆) * Polynomial.X ^ 2)) by
      simp only [pow_one, map_mul, map_add, map_pow]; ring]
    exact orderTop_add_le hXY.2 (polyToLaurent_X_pow_mul_orderTop 1 _) (by omega) le_rfl
  have hY_c : Y_v.coeff (-3) = -1 := by
    rw [coeff_eq_of_lt_orderTop_sub (lt_of_lt_of_le (by decide) hY_tail)]
    simp [zi, HahnSeries.single_pow]
  have hY_ne : Y_v ≠ 0 := fun h ↦ by simp [h] at hY_c
  have hY_orderTop : Y_v.orderTop = ((-3 : ℤ) : WithTop ℤ) := le_antisymm
    (HahnSeries.orderTop_le_of_coeff_ne_zero (g := -3) (by simp [hY_c]))
    (orderTop_le_of_sub_eq_add hY_tail
      (by rw [HahnSeries.orderTop_neg]; exact orderTop_single_neg_one_pow 3) (by omega))
  have hYinv_ord : Y_v⁻¹.orderTop = ((3 : ℤ) : WithTop ℤ) :=
    orderTop_inv_of_orderTop_eq hY_orderTop
  have hnum_ord : ((2 : ℤ) : WithTop ℤ) ≤ (-X_v - z * Y_v).orderTop := by
    have hz3 : z * -(zi ^ 3) = -(zi ^ 2) := by
      calc z * -(zi ^ 3) = -((z * zi) * zi ^ 2) := by ring
        _ = -(zi ^ 2) := by rw [single_one_mul_single_neg_one, one_mul]
    rw [show -X_v - z * Y_v = -(X_v - zi ^ 2) - z * (Y_v - (-(zi ^ 3))) by rw [mul_sub, hz3]; ring]
    exact orderTop_sub_le (by rw [HahnSeries.orderTop_neg]; exact hX_tail)
      (orderTop_mul_ge (le_of_eq (HahnSeries.orderTop_single (one_ne_zero : (1 : F) ≠ 0)).symm)
        hY_tail (by omega)) le_rfl le_rfl
  have hser : (φ.formalSeries : F⸨X⸩) = -X_v / Y_v := by
    rw [φ.coe_formalSeries]
    dsimp only [φ]
    simp only [map_div₀, map_neg]
    rw [Affine.fieldPullback_veluIsogeny_genericX, Affine.fieldPullback_veluIsogeny_genericY]
  have hdiff_ord : ((5 : ℤ) : WithTop ℤ) ≤ ((φ.formalSeries : F⸨X⸩) - z).orderTop := by
    rw [show (φ.formalSeries : F⸨X⸩) - z = (-X_v - z * Y_v) * Y_v⁻¹ by
      rw [hser, div_eq_mul_inv, mul_sub_right_distrib, mul_assoc, mul_inv_cancel₀ hY_ne, mul_one]]
    exact orderTop_mul_ge hnum_ord (by rw [hYinv_ord]) (by omega)
  have hc := HahnSeries.coeff_eq_zero_of_lt_orderTop (lt_of_lt_of_le (by decide) hdiff_ord)
    (i := ((1 : ℕ) : ℤ))
  dsimp only [z] at hc
  rw [HahnSeries.coeff_sub, sub_eq_zero, HahnSeries.ofPowerSeries_apply_coeff,
    show ((1 : ℕ) : ℤ) = (1 : ℤ) from rfl, HahnSeries.coeff_single_same] at hc
  exact hc

end VeluShortNF

end VeluCurve

section BaseChangeFormalSeries

/-- The formal power series of `variableChangeIsogeny C h` has linear coefficient `C.u`. -/
theorem coeff_one_formalSeries_variableChangeIsogeny {W₁ W₂ : WeierstrassCurve F}
    (C : VariableChange F) (h : C • W₁.toAffine = W₂.toAffine) :
    PowerSeries.coeff 1 (variableChangeIsogeny C h).formalSeries = (C.u : F) := by
  set φ := variableChangeIsogeny C h
  set L := W₁.functionFieldLaurentExpansion
  let z : F⸨X⸩ := HahnSeries.single 1 1
  set X₁ : F⸨X⸩ := L (Affine.genericX W₁.toAffine)
  set Y₁ : F⸨X⸩ := L (Affine.genericY W₁.toAffine)
  have hX₁_ord : ((-2 : ℤ) : WithTop ℤ) ≤ X₁.orderTop := by
    rw [show X₁ = L (Affine.genericX W₁.toAffine) from rfl, W₁.functionFieldLaurentExpansion_genericX]
    exact orderTop_mul_ge (le_of_eq (HahnSeries.orderTop_single (one_ne_zero : (1 : F) ≠ 0)).symm)
      (orderTop_ofPowerSeries_ge_zero _) (by omega)
  have hY₁_orderTop : Y₁.orderTop = ((-3 : ℤ) : WithTop ℤ) := by
    have hY := W₁.functionFieldLaurentExpansion_genericY
    refine le_antisymm (HahnSeries.orderTop_le_of_coeff_ne_zero (g := -3) ?_) ?_
    · rw [show Y₁ = L (Affine.genericY W₁.toAffine) from rfl, hY, HahnSeries.coeff_single_mul,
        sub_self, coeff_zero_ofPowerSeries_inv_formalU, mul_one]
      exact neg_ne_zero.mpr one_ne_zero
    · rw [show Y₁ = L (Affine.genericY W₁.toAffine) from rfl, hY]
      exact orderTop_mul_ge (le_of_eq (HahnSeries.orderTop_single (neg_ne_zero.mpr one_ne_zero)).symm)
        (orderTop_ofPowerSeries_ge_zero _) (by omega)
  have hY1_ne : Y₁ ≠ 0 := by rw [← HahnSeries.orderTop_ne_top, hY₁_orderTop]; exact WithTop.coe_ne_top
  have hXY_exact : X₁ = -(z * Y₁) := by
    have hneg : -(X₁ * Y₁⁻¹) = z := by
      simpa only [X₁, Y₁, L, z, div_eq_mul_inv, map_mul, map_neg, map_inv₀,
        HahnSeries.ofPowerSeries_X, neg_mul] using
        W₁.functionFieldLaurentExpansion_neg_genericX_div_genericY
    have hm := congrArg (· * Y₁) hneg
    rw [neg_mul, mul_assoc, inv_mul_cancel₀ hY1_ne, mul_one] at hm
    exact neg_eq_iff_eq_neg.mp hm
  have hx : φ.fieldPullback (Affine.genericX W₂.toAffine) =
      algebraMap F W₁.toAffine.FunctionField ((C.u⁻¹ : F) ^ 2) * Affine.genericX W₁.toAffine +
        algebraMap F W₁.toAffine.FunctionField (-C.r * (C.u⁻¹ : F) ^ 2) := by
    simp only [Affine.genericX_def, fieldPullback_algebraMap, φ, variableChangeIsogeny_pullback,
      variableChangePullback_apply, Affine.CoordinateRing.mk, AdjoinRoot.mk_C,
      Affine.CoordinateRing.variableChangeEquiv_symm_of_X C h]
    simp [VariableChange.inv_def, ← IsScalarTower.algebraMap_apply]
  have hy : φ.fieldPullback (Affine.genericY W₂.toAffine) =
      algebraMap F W₁.toAffine.FunctionField ((C.u⁻¹ : F) ^ 3) * Affine.genericY W₁.toAffine +
        algebraMap F W₁.toAffine.FunctionField ((C.u⁻¹ : F) ^ 2 * (-C.s * (C.u⁻¹ : F))) *
          Affine.genericX W₁.toAffine +
        algebraMap F W₁.toAffine.FunctionField ((C.r * C.s - C.t) * (C.u⁻¹ : F) ^ 3) := by
    simp only [Affine.genericY_def, Affine.genericX_def, fieldPullback_algebraMap, φ,
      variableChangeIsogeny_pullback, variableChangePullback_apply, Affine.CoordinateRing.mk,
      AdjoinRoot.mk_X, Affine.CoordinateRing.variableChangeEquiv_symm_root C h]
    simp [VariableChange.inv_def, ← IsScalarTower.algebraMap_apply]
  set X₂ := L (φ.fieldPullback (Affine.genericX W₂.toAffine))
  set Y₂ := L (φ.fieldPullback (Affine.genericY W₂.toAffine))
  have hX₂_eq : X₂ = HahnSeries.single 0 ((C.u⁻¹ : F) ^ 2) * X₁ +
      HahnSeries.single 0 (-C.r * (C.u⁻¹ : F) ^ 2) := by
    dsimp [X₂]; rw [hx]
    simp only [map_add, map_mul, AlgHom.commutes, ← single_zero_eq_algebraMap,
      HahnSeries.single_mul_single, add_zero]; rfl
  have hY₂_eq : Y₂ = HahnSeries.single 0 ((C.u⁻¹ : F) ^ 3) * Y₁ +
      HahnSeries.single 0 ((C.u⁻¹ : F) ^ 2 * (-C.s * (C.u⁻¹ : F))) * X₁ +
      HahnSeries.single 0 ((C.r * C.s - C.t) * (C.u⁻¹ : F) ^ 3) := by
    dsimp [Y₂]; rw [hy]
    simp only [map_add, map_mul, AlgHom.commutes, ← single_zero_eq_algebraMap,
      HahnSeries.single_mul_single, add_zero]; rfl
  have hY₂_tail : ((-2 : ℤ) : WithTop ℤ) ≤
      (Y₂ - HahnSeries.single 0 ((C.u⁻¹ : F) ^ 3) * Y₁).orderTop := by
    rw [hY₂_eq, show HahnSeries.single 0 ((C.u⁻¹ : F) ^ 3) * Y₁ + _ + _ - _ =
      HahnSeries.single 0 ((C.u⁻¹ : F) ^ 2 * (-C.s * (C.u⁻¹ : F))) * X₁ +
      HahnSeries.single 0 ((C.r * C.s - C.t) * (C.u⁻¹ : F) ^ 3) by ring]
    exact orderTop_add_le (orderTop_mul_ge (by rw [HahnSeries.le_orderTop_iff_forall]; intro j hj; exact HahnSeries.coeff_single_of_ne (ne_of_lt (WithTop.coe_lt_coe.mp hj))) hX₁_ord (by omega))
      (by rw [HahnSeries.le_orderTop_iff_forall]; intro j hj; exact HahnSeries.coeff_single_of_ne (ne_of_lt (WithTop.coe_lt_coe.mp hj))) le_rfl (by omega)
  have hY₂_orderTop : Y₂.orderTop = ((-3 : ℤ) : WithTop ℤ) := by
    have hmain : (HahnSeries.single (0 : ℤ) ((C.u⁻¹ : F) ^ 3) * Y₁).coeff (-3) ≠ 0 := by
      rw [HahnSeries.coeff_single_mul, sub_zero, mul_ne_zero_iff]
      refine ⟨pow_ne_zero 3 (inv_ne_zero C.u.ne_zero), ?_⟩
      rw [show Y₁ = L (Affine.genericY W₁.toAffine) from rfl,
        W₁.functionFieldLaurentExpansion_genericY, HahnSeries.coeff_single_mul, sub_self,
        coeff_zero_ofPowerSeries_inv_formalU, mul_one]
      exact neg_ne_zero.mpr one_ne_zero
    have hY₂_c3 : Y₂.coeff (-3) ≠ 0 := by
      rwa [coeff_eq_of_lt_orderTop_sub (lt_of_lt_of_le (by decide) hY₂_tail)]
    exact le_antisymm (HahnSeries.orderTop_le_of_coeff_ne_zero hY₂_c3)
      (orderTop_le_of_sub_eq_add hY₂_tail
        (orderTop_mul_ge (by rw [HahnSeries.le_orderTop_iff_forall]; intro j hj; exact HahnSeries.coeff_single_of_ne (ne_of_lt (WithTop.coe_lt_coe.mp hj)))
          (le_of_eq hY₁_orderTop.symm) (by omega)) (by omega))
  have hY₂_ne : Y₂ ≠ 0 := by rw [← HahnSeries.orderTop_ne_top, hY₂_orderTop]; exact WithTop.coe_ne_top
  have hY₂inv_ord : Y₂⁻¹.orderTop = ((3 : ℤ) : WithTop ℤ) :=
    orderTop_inv_of_orderTop_eq hY₂_orderTop
  have hnum_ord : ((-1 : ℤ) : WithTop ℤ) ≤ (-X₂ - HahnSeries.single 1 (C.u : F) * Y₂).orderTop := by
    have hsc : HahnSeries.single 0 ((C.u⁻¹ : F) ^ 2) * z =
        HahnSeries.single 1 (C.u : F) * HahnSeries.single 0 ((C.u⁻¹ : F) ^ 3) := by
      rw [HahnSeries.single_mul_single, HahnSeries.single_mul_single, zero_add, add_zero, mul_one]
      congr 1; have hu : (C.u : F) ≠ 0 := C.u.ne_zero; field_simp
    have hcancel : HahnSeries.single 0 ((C.u⁻¹ : F) ^ 2) * (z * Y₁) -
        HahnSeries.single 1 (C.u : F) * (HahnSeries.single 0 ((C.u⁻¹ : F) ^ 3) * Y₁) = 0 := by
      rw [← mul_assoc, hsc]; ring
    rw [show -X₂ - HahnSeries.single 1 (C.u : F) * Y₂ =
        -HahnSeries.single 0 (-C.r * (C.u⁻¹ : F) ^ 2) -
          HahnSeries.single 1 (C.u : F) * (Y₂ - HahnSeries.single 0 ((C.u⁻¹ : F) ^ 3) * Y₁) by
      rw [hX₂_eq, hXY_exact]; linear_combination hcancel]
    exact orderTop_sub_le (by rw [HahnSeries.orderTop_neg, HahnSeries.le_orderTop_iff_forall]; intro j hj; exact HahnSeries.coeff_single_of_ne (ne_of_lt (WithTop.coe_lt_coe.mp hj)))
      (orderTop_mul_ge (le_of_eq (HahnSeries.orderTop_single C.u.ne_zero).symm) hY₂_tail (by omega))
      (by omega) le_rfl
  have hser : (φ.formalSeries : F⸨X⸩) = -X₂ / Y₂ := by
    rw [φ.coe_formalSeries]; simp only [map_div₀, map_neg]; rfl
  have hdiff_ord : ((2 : ℤ) : WithTop ℤ) ≤
      ((φ.formalSeries : F⸨X⸩) - HahnSeries.single 1 (C.u : F)).orderTop := by
    rw [show (φ.formalSeries : F⸨X⸩) - HahnSeries.single 1 (C.u : F) =
        (-X₂ - HahnSeries.single 1 (C.u : F) * Y₂) * Y₂⁻¹ by
      rw [hser, div_eq_mul_inv, mul_sub_right_distrib, mul_assoc, mul_inv_cancel₀ hY₂_ne, mul_one]]
    exact orderTop_mul_ge hnum_ord (by rw [hY₂inv_ord]) (by omega)
  have hc := HahnSeries.coeff_eq_zero_of_lt_orderTop (lt_of_lt_of_le (by decide) hdiff_ord)
    (i := ((1 : ℕ) : ℤ))
  rw [HahnSeries.coeff_sub, sub_eq_zero, HahnSeries.ofPowerSeries_apply_coeff,
    show ((1 : ℕ) : ℤ) = (1 : ℤ) from rfl, HahnSeries.coeff_single_same] at hc
  exact hc

section FormalSeriesMap

variable {K : Type*} [Field K] (ι : F →+* K)

private lemma formalU_map (W : WeierstrassCurve F) : formalU (W.map ι) = (formalU W).map ι := by
  have hw := W.map_formalW ι
  rw [formalW_eq_X_pow_mul_formalU, formalW_eq_X_pow_mul_formalU, map_mul, map_pow,
    PowerSeries.map_X] at hw
  exact mul_left_cancel₀ (pow_ne_zero 3 PowerSeries.X_ne_zero) hw

private lemma functionFieldLaurentExpansion_map (W : WeierstrassCurve F)
    (z : W.toAffine.FunctionField) :
    (W.map ι).functionFieldLaurentExpansion (Affine.FunctionField.map W.toAffine ι z) =
      (W.functionFieldLaurentExpansion z).map ι := by
  let h₁ : W.toAffine.FunctionField →+* K⸨X⸩ :=
    ((W.map ι).functionFieldLaurentExpansion).toRingHom.comp
      (Affine.FunctionField.map W.toAffine ι)
  let h₂ : W.toAffine.FunctionField →+* K⸨X⸩ :=
    (HahnSeries.mapRingHom ι).comp W.functionFieldLaurentExpansion.toRingHom
  have ha : ∀ a : F, h₁ (algebraMap F W.toAffine.FunctionField a) =
      h₂ (algebraMap F W.toAffine.FunctionField a) := fun a ↦ by
    simp only [h₁, h₂, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      Affine.FunctionField.map_algebraMap, AlgHom.commutes, ← single_zero_eq_algebraMap,
      HahnSeries.mapRingHom_apply]
    ext n; by_cases hn : n = 0 <;> simp [hn]
  have hfuinv : ((formalU (W.map ι)).invOfUnit 1) = ((formalU W).invOfUnit 1).map ι := by
    have hmul1 : (formalU (W.map ι)) * ((formalU (W.map ι)).invOfUnit 1) = 1 :=
      PowerSeries.mul_invOfUnit _ 1 (by simp [(W.map ι).constantCoeff_formalU])
    have hmul2 : (formalU (W.map ι)) * (((formalU W).invOfUnit 1).map ι) = 1 := by
      rw [formalU_map ι W, ← map_mul, PowerSeries.mul_invOfUnit _ 1 (by simp [W.constantCoeff_formalU]),
        map_one]
    calc _ = ((formalU (W.map ι)) * (((formalU W).invOfUnit 1).map ι)) *
            (formalU (W.map ι)).invOfUnit 1 := by rw [hmul2, one_mul]
      _ = (((formalU W).invOfUnit 1).map ι) *
            ((formalU (W.map ι)) * (formalU (W.map ι)).invOfUnit 1) := by ring
      _ = _ := by rw [hmul1, mul_one]
  have hms : ∀ (n : ℤ) (c : F),
      HahnSeries.mapRingHom ι (HahnSeries.single n c) = HahnSeries.single n (ι c) := fun n c ↦ by
    rw [HahnSeries.mapRingHom_apply]; ext k; by_cases hk : k = n <;> simp [hk]
  have hX : h₁ (Affine.genericX W.toAffine) = h₂ (Affine.genericX W.toAffine) := by
    simp only [h₁, h₂, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      Affine.FunctionField.map_genericX]
    change (W.map ι).functionFieldLaurentExpansion (W.map ι).toAffine.genericX =
      HahnSeries.mapRingHom ι (W.functionFieldLaurentExpansion W.toAffine.genericX)
    rw [functionFieldLaurentExpansion_genericX, functionFieldLaurentExpansion_genericX,
      map_mul (HahnSeries.mapRingHom ι), hms, ι.map_one, hfuinv, ← HahnSeries.map_ofPowerSeries,
      ← HahnSeries.mapRingHom_apply]
  have hY : h₁ (Affine.genericY W.toAffine) = h₂ (Affine.genericY W.toAffine) := by
    simp only [h₁, h₂, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      Affine.FunctionField.map_genericY]
    change (W.map ι).functionFieldLaurentExpansion (W.map ι).toAffine.genericY =
      HahnSeries.mapRingHom ι (W.functionFieldLaurentExpansion W.toAffine.genericY)
    rw [functionFieldLaurentExpansion_genericY, functionFieldLaurentExpansion_genericY,
      map_mul (HahnSeries.mapRingHom ι), hms, ι.map_neg, ι.map_one, hfuinv,
      ← HahnSeries.map_ofPowerSeries, ← HahnSeries.mapRingHom_apply]
  suffices h : h₁ = h₂ by
    simpa only [h₁, h₂, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      HahnSeries.mapRingHom_apply] using congrFun (congrArg DFunLike.coe h) z
  refine IsFractionRing.ringHom_ext (A := W.toAffine.CoordinateRing) fun x ↦ ?_
  change h₁ (algebraMap _ _ x) = h₂ (algebraMap _ _ x)
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective x
  have hbase : ∀ q : F[X], h₁ (algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
      (AdjoinRoot.mk W.toAffine.polynomial (Polynomial.C q))) =
      h₂ (algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
      (AdjoinRoot.mk W.toAffine.polynomial (Polynomial.C q))) := fun q ↦ by
    induction q using Polynomial.induction_on with
    | C a => rw [Affine.algebraMap_mk_C_C, ha a]
    | add _ _ ih₁ ih₂ => simp only [map_add] at ih₁ ih₂ ⊢; rw [ih₁, ih₂]
    | monomial n a ih =>
      rw [pow_succ, ← mul_assoc]; simp only [map_mul] at ih ⊢; rw [ih, ← Affine.genericX_def, hX]
  induction p using Polynomial.induction_on with
  | C q => exact hbase q
  | add _ _ ih₁ ih₂ => simp only [map_add] at ih₁ ih₂ ⊢; rw [ih₁, ih₂]
  | monomial n q ih =>
    rw [pow_succ, ← mul_assoc]; simp only [map_mul] at ih ⊢; rw [ih, ← Affine.genericY_def, hY]

/-- `Isogeny.formalSeries` commutes with base change along `ι : F →+* K`. -/
theorem formalSeries_map {W₁ W₂ : WeierstrassCurve F}
    (φ : TauCeti.Isogeny W₁.toAffine W₂.toAffine) :
    (φ.map ι).formalSeries = φ.formalSeries.map ι := by
  apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
  rw [← HahnSeries.map_ofPowerSeries, (φ.map ι).coe_formalSeries, φ.coe_formalSeries]
  change (W₁.map ι).functionFieldLaurentExpansion
      ((φ.map ι).fieldPullback (-(W₂.map ι).toAffine.genericX / (W₂.map ι).toAffine.genericY)) =
    (W₁.functionFieldLaurentExpansion (φ.fieldPullback (-W₂.toAffine.genericX / W₂.toAffine.genericY))).map ι
  rw [← functionFieldLaurentExpansion_map ι W₁]
  congr 1; simp only [map_div₀, map_neg]; congr 2
  · change (φ.map ι).fieldPullback (W₂.toAffine.map ι).genericX = _
    rw [← Affine.FunctionField.map_genericX]; exact φ.map_fieldPullback_map ι W₂.toAffine.genericX
  · change (φ.map ι).fieldPullback (W₂.toAffine.map ι).genericY = _
    rw [← Affine.FunctionField.map_genericY]; exact φ.map_fieldPullback_map ι W₂.toAffine.genericY

/-- `Hom.formalSeries` commutes with base change along `ι : F →+* K`. -/
theorem hom_formalSeries_map {W₁ W₂ : WeierstrassCurve F} (f : Hom W₁.toAffine W₂.toAffine) :
    (f.map ι).formalSeries = f.formalSeries.map ι := by
  rcases Hom.eq_zero_or_exists_ofIsogeny f with rfl | ⟨φ, rfl⟩
  · simp [Hom.zero_map]
  · rw [Hom.ofIsogeny_map, Hom.formalSeries_ofIsogeny, Hom.formalSeries_ofIsogeny, formalSeries_map]

end FormalSeriesMap

end BaseChangeFormalSeries

end Velu

end Kummer.Schoof
