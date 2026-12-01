/-
Copyright (c) 2026 Kummer Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Kummer.External
public import Mathlib.GroupTheory.Exponent
public import Mathlib.GroupTheory.FiniteAbelian.Basic
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.GaussSum
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
public import Mathlib.NumberTheory.SumTwoSquares
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Formula.TwoTorsion
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.DegreeOneReduction
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Frobenius.Fixed
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.TwoTorsion
public import TauCeti.AlgebraicGeometry.EllipticCurve.HasseBound
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Dual.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.BaseChange
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Charpoly
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Ordinary
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Supersingular
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Torsion
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.BaseChange
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.ComplexMultiplication
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Determinant
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.PointMap
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.IsSepClosed
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.KernelCard
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Surjective
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Torsion.Structure
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.WeilPairing.BaseChange
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.WeilPairing.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.WeilPairing.Bilinear
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.OneSubFrobenius.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.OneSubFrobenius.Kernel
public import TauCeti.AlgebraicGeometry.EllipticCurve.PointCount
public import TauCeti.GroupTheory.FiniteAbelian.PrimePowerRank
public import TauCeti.LinearAlgebra.BilinearForm.Basic
import TauCeti.Algebra.Group.Equiv.Pi
import TauCeti.Algebra.Module.Torsion.Basic
import TauCeti.Data.ZMod.Torsion

/-!
# Explicit 2-Descent and CM Structure on `E_d : y² = x³ - d²x`

This file establishes:
1. `two_descent_cmCurve`: explicit halving criterion `P ∈ 2 • E_d(K) ↔ IsSquare x ∧ IsSquare (x - d) ∧ IsSquare (x + d)`
   over any field `K` with `2 ≠ 0` and `d ≠ 0`, the exact 2-descent homomorphism `twoDescentMap` over
   `ZMod p`, and the `p ≡ 5 (mod 8)` non-2-divisibility of a 2-torsion point.
2. `cmCurve_mod_4_eq_3_card_and_exponent`: for prime `p ≡ 3 (mod 4)` and `d : (ZMod p)ˣ`,
   `#E_d(𝔽_p) = p + 1` and `#G / exp(G) ≤ 2`.
3. `cmCurve_mod_4_eq_1_structure`: for prime `p ≡ 1 (mod 4)`, existence of `a, b ∈ ℤ` with
   `Odd a`, `0 < b`, `Even b`, `a² + b² = p` controlling `#E_d(𝔽_p)` and the first invariant factor
   `n₁ = gcd (a ∓ 1) b`.
-/

public section

namespace Kummer

open WeierstrassCurve WeierstrassCurve.Affine TauCeti.Isogeny

/-! ## 0. Basic equations and ellipticity for `cmCurve.twistCurve d` -/

section Basic

variable {R : Type*} [CommRing R]

lemma cmCurve_twist_toAffine_a₁ (d : R) :
    (cmCurve.twistCurve d).toAffine.a₁ = 0 := by simp [cmCurve, EllipticModelℤ.twistCurve]

lemma cmCurve_twist_toAffine_a₂ (d : R) :
    (cmCurve.twistCurve d).toAffine.a₂ = 0 := by simp [cmCurve, EllipticModelℤ.twistCurve]

lemma cmCurve_twist_toAffine_a₃ (d : R) :
    (cmCurve.twistCurve d).toAffine.a₃ = 0 := by simp [cmCurve, EllipticModelℤ.twistCurve]

lemma cmCurve_twist_toAffine_a₄ (d : R) :
    (cmCurve.twistCurve d).toAffine.a₄ = -d ^ 2 := by simp [cmCurve, EllipticModelℤ.twistCurve]

lemma cmCurve_twist_toAffine_a₆ (d : R) :
    (cmCurve.twistCurve d).toAffine.a₆ = 0 := by simp [cmCurve, EllipticModelℤ.twistCurve]

lemma cmCurve_twist_toAffine_b₂ (d : R) : (cmCurve.twistCurve d).toAffine.b₂ = 0 := by
  rw [WeierstrassCurve.b₂, cmCurve_twist_toAffine_a₁, cmCurve_twist_toAffine_a₂]; ring

lemma cmCurve_twist_toAffine_b₄ (d : R) : (cmCurve.twistCurve d).toAffine.b₄ = -2 * d ^ 2 := by
  rw [WeierstrassCurve.b₄, cmCurve_twist_toAffine_a₁, cmCurve_twist_toAffine_a₃,
    cmCurve_twist_toAffine_a₄]; ring

lemma cmCurve_twist_toAffine_b₆ (d : R) : (cmCurve.twistCurve d).toAffine.b₆ = 0 := by
  rw [WeierstrassCurve.b₆, cmCurve_twist_toAffine_a₃, cmCurve_twist_toAffine_a₆]; ring

lemma cmCurve_twist_toAffine_b₈ (d : R) : (cmCurve.twistCurve d).toAffine.b₈ = -d ^ 4 := by
  rw [WeierstrassCurve.b₈, cmCurve_twist_toAffine_a₁, cmCurve_twist_toAffine_a₂,
    cmCurve_twist_toAffine_a₃, cmCurve_twist_toAffine_a₄, cmCurve_twist_toAffine_a₆]; ring

lemma cmCurve_twist_equation_iff (d x y : R) :
    (cmCurve.twistCurve d).toAffine.Equation x y ↔ y ^ 2 = x ^ 3 - d ^ 2 * x := by
  rw [WeierstrassCurve.Affine.equation_iff, cmCurve_twist_toAffine_a₁, cmCurve_twist_toAffine_a₂,
    cmCurve_twist_toAffine_a₃, cmCurve_twist_toAffine_a₄, cmCurve_twist_toAffine_a₆]
  ring_nf

end Basic

section BasicField

variable {K : Type*} [Field K]

lemma cmCurve_twist_isElliptic {d : K} (h2 : (2 : K) ≠ 0) (hd : d ≠ 0) :
    (cmCurve.twistCurve d).IsElliptic := by
  have hΔ : (cmCurve.twistCurve d).Δ = (2 : K) ^ 6 * d ^ 6 := by
    rw [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    simp [cmCurve, EllipticModelℤ.twistCurve]; ring
  rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero, hΔ]
  exact mul_ne_zero (pow_ne_zero 6 h2) (pow_ne_zero 6 hd)

lemma cmCurve_twist_negY (d x y : K) : (cmCurve.twistCurve d).toAffine.negY x y = -y := by
  rw [WeierstrassCurve.Affine.negY, cmCurve_twist_toAffine_a₁, cmCurve_twist_toAffine_a₃]; ring

lemma cmCurve_twist_nonsingular_iff {d : K} (h2 : (2 : K) ≠ 0) (hd : d ≠ 0) (x y : K) :
    (cmCurve.twistCurve d).toAffine.Nonsingular x y ↔ y ^ 2 = x ^ 3 - d ^ 2 * x := by
  have hΔ : (cmCurve.twistCurve d).toAffine.Δ ≠ 0 := (cmCurve_twist_isElliptic h2 hd).isUnit.ne_zero
  rw [← WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔ]
  exact cmCurve_twist_equation_iff d x y

end BasicField

/-! ## 1. Explicit 2-descent on `y² = x³ - d²x` (`two_descent_cmCurve`) -/

section HalvingCriterion

variable {K : Type*} [Field K] {d : K}

lemma cmCurve_twist_nonsingular_T₀ (h2 : (2 : K) ≠ 0) (hd : d ≠ 0) :
    (cmCurve.twistCurve d).toAffine.Nonsingular 0 0 :=
  (cmCurve_twist_nonsingular_iff h2 hd 0 0).mpr (by ring)

lemma cmCurve_twist_nonsingular_T₁ (h2 : (2 : K) ≠ 0) (hd : d ≠ 0) :
    (cmCurve.twistCurve d).toAffine.Nonsingular d 0 :=
  (cmCurve_twist_nonsingular_iff h2 hd d 0).mpr (by ring)

lemma cmCurve_twist_nonsingular_T₂ (h2 : (2 : K) ≠ 0) (hd : d ≠ 0) :
    (cmCurve.twistCurve d).toAffine.Nonsingular (-d) 0 :=
  (cmCurve_twist_nonsingular_iff h2 hd (-d) 0).mpr (by ring)

variable [DecidableEq K]

/-- Explicit 2-torsion classification on `y² = x³ - d² x` when `2 ≠ 0` and `d ≠ 0`. -/
theorem cmCurve_twist_twoTorsion_iff (h2 : (2 : K) ≠ 0) (hd : d ≠ 0)
    (P : (cmCurve.twistCurve d).toAffine.Point) :
    (2 : ℕ) • P = 0 ↔
      P = 0 ∨
        P = .some 0 0 (cmCurve_twist_nonsingular_T₀ h2 hd) ∨
        P = .some d 0 (cmCurve_twist_nonsingular_T₁ h2 hd) ∨
        P = .some (-d) 0 (cmCurve_twist_nonsingular_T₂ h2 hd) := by
  have : (cmCurve.twistCurve d).IsElliptic := cmCurve_twist_isElliptic h2 hd
  rw [two_nsmul]
  rcases P with _ | ⟨x, y, hP⟩
  · rw [← WeierstrassCurve.Affine.Point.zero_def, add_zero]
    simp
  · constructor
    · intro hadd
      have hy_eq : y = (cmCurve.twistCurve d).toAffine.negY x y := by
        by_contra hne
        rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne hne] at hadd
        exact WeierstrassCurve.Affine.Point.some_ne_zero _ hadd
      rw [cmCurve_twist_negY] at hy_eq
      have hy0 : y = 0 := by
        have : 2 * y = 0 := by linear_combination hy_eq
        exact (mul_eq_zero.mp this).resolve_left h2
      have heq := (cmCurve_twist_nonsingular_iff h2 hd x y).mp hP
      rw [hy0] at heq
      have hfac : x * (x - d) * (x + d) = 0 := by linear_combination -heq
      rcases mul_eq_zero.mp hfac with h1 | h3
      · rcases mul_eq_zero.mp h1 with rfl | h2'
        · right; left; subst hy0; rfl
        · have hx : x = d := sub_eq_zero.mp h2'
          right; right; left; subst hx hy0; rfl
      · have hx : x = -d := eq_neg_of_add_eq_zero_left h3
        right; right; right; subst hx hy0; rfl
    · rintro (h0 | hT0 | hT1 | hT2)
      · exact absurd h0 (WeierstrassCurve.Affine.Point.some_ne_zero _)
      · rcases hT0 with ⟨rfl, rfl⟩
        exact WeierstrassCurve.Affine.Point.add_self_of_Y_eq (by rw [cmCurve_twist_negY, neg_zero])
      · rcases hT1 with ⟨rfl, rfl⟩
        exact WeierstrassCurve.Affine.Point.add_self_of_Y_eq (by rw [cmCurve_twist_negY, neg_zero])
      · rcases hT2 with ⟨rfl, rfl⟩
        exact WeierstrassCurve.Affine.Point.add_self_of_Y_eq (by rw [cmCurve_twist_negY, neg_zero])

/-- Forward direction of the halving criterion: if `2 • Q = (x₀, y₀)` then `x₀`, `x₀ - d`,
and `x₀ + d` are all squares in `K`. -/
private lemma cmCurve_twist_squares_of_two_smul (h2 : (2 : K) ≠ 0) (hd : d ≠ 0)
    {x₀ y₀ : K} {h₀ : (cmCurve.twistCurve d).toAffine.Nonsingular x₀ y₀}
    (Q : (cmCurve.twistCurve d).toAffine.Point) (hQ : (2 : ℕ) • Q = .some x₀ y₀ h₀) :
    IsSquare x₀ ∧ IsSquare (x₀ - d) ∧ IsSquare (x₀ + d) := by
  have : (cmCurve.twistCurve d).IsElliptic := cmCurve_twist_isElliptic h2 hd
  let W := (cmCurve.twistCurve d).toAffine
  rw [two_nsmul] at hQ
  rcases Q with _ | ⟨x₁, y₁, h₁⟩
  · rw [← WeierstrassCurve.Affine.Point.zero_def, add_zero] at hQ
    exact absurd hQ.symm (WeierstrassCurve.Affine.Point.some_ne_zero _)
  have hy₁_ne : y₁ ≠ W.negY x₁ y₁ := by
    intro hy
    rw [WeierstrassCurve.Affine.Point.add_self_of_Y_eq hy] at hQ
    exact (WeierstrassCurve.Affine.Point.some_ne_zero h₀) hQ.symm
  have hy₁0 : y₁ ≠ 0 := by
    intro h0
    apply hy₁_ne
    rw [h0, cmCurve_twist_negY, neg_zero]
  have h2y₁ : 2 * y₁ ≠ 0 := mul_ne_zero h2 hy₁0
  rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne hy₁_ne] at hQ
  have hx₀_eq : x₀ = W.addX x₁ x₁ (W.slope x₁ x₁ y₁ y₁) := (WeierstrassCurve.Affine.Point.some.inj hQ).1.symm
  have hdup := WeierstrassCurve.Affine.addX_self_of_Y_ne h₁.1 hy₁_ne
  have heq₁ : y₁ ^ 2 = x₁ ^ 3 - d ^ 2 * x₁ := (cmCurve_twist_nonsingular_iff h2 hd x₁ y₁).mp h₁
  rw [cmCurve_twist_toAffine_b₂, cmCurve_twist_toAffine_b₄,
    cmCurve_twist_toAffine_b₆, cmCurve_twist_toAffine_b₈] at hdup
  have hden : 4 * x₁ ^ 3 + 0 * x₁ ^ 2 + 2 * (-2 * d ^ 2) * x₁ + 0 = (2 * y₁) ^ 2 := by
    linear_combination -4 * heq₁
  have hnum : x₁ ^ 4 - (-2 * d ^ 2) * x₁ ^ 2 - 2 * 0 * x₁ - (-d ^ 4) = (x₁ ^ 2 + d ^ 2) ^ 2 := by
    ring
  have hx₀_frac : x₀ = (x₁ ^ 2 + d ^ 2) ^ 2 / (2 * y₁) ^ 2 := by
    rw [hx₀_eq, hdup, hden, hnum]
  refine ⟨⟨(x₁ ^ 2 + d ^ 2) / (2 * y₁), ?_⟩, ⟨(x₁ ^ 2 - 2 * d * x₁ - d ^ 2) / (2 * y₁), ?_⟩,
      ⟨(x₁ ^ 2 + 2 * d * x₁ - d ^ 2) / (2 * y₁), ?_⟩⟩
  · rw [hx₀_frac]; field_simp [h2y₁]
  · rw [hx₀_frac]; field_simp [h2y₁]; linear_combination -4 * d * heq₁
  · rw [hx₀_frac]; field_simp [h2y₁]; linear_combination 4 * d * heq₁

/-- Converse direction of the halving criterion: if `x₀`, `x₀ - d`, and `x₀ + d` are squares in `K`,
then `(x₀, y₀) ∈ 2 • E_d(K)`. -/
private lemma cmCurve_twist_two_smul_of_squares (h2 : (2 : K) ≠ 0) (hd : d ≠ 0)
    {x₀ y₀ : K} (h₀ : (cmCurve.twistCurve d).toAffine.Nonsingular x₀ y₀)
    (hx : IsSquare x₀) (hxd : IsSquare (x₀ - d)) (hxp : IsSquare (x₀ + d)) :
    ∃ Q : (cmCurve.twistCurve d).toAffine.Point, (2 : ℕ) • Q = .some x₀ y₀ h₀ := by
  have : (cmCurve.twistCurve d).IsElliptic := cmCurve_twist_isElliptic h2 hd
  let W := (cmCurve.twistCurve d).toAffine
  rcases hx with ⟨a₀, ha₀⟩
  rcases hxd with ⟨b₀, hb₀⟩
  rcases hxp with ⟨c₀, hc₀⟩
  have ha₀' : a₀ ^ 2 = x₀ := by linear_combination -ha₀
  have hb₀' : b₀ ^ 2 = x₀ - d := by linear_combination -hb₀
  have hc₀' : c₀ ^ 2 = x₀ + d := by linear_combination -hc₀
  have heq₀ : y₀ ^ 2 = x₀ ^ 3 - d ^ 2 * x₀ := (cmCurve_twist_nonsingular_iff h2 hd x₀ y₀).mp h₀
  have hprod_sq : (a₀ * b₀ * c₀) ^ 2 = y₀ ^ 2 := by
    calc (a₀ * b₀ * c₀) ^ 2 = a₀ ^ 2 * b₀ ^ 2 * c₀ ^ 2 := by ring
      _ = x₀ * (x₀ - d) * (x₀ + d) := by rw [ha₀', hb₀', hc₀']
      _ = x₀ ^ 3 - d ^ 2 * x₀ := by ring
      _ = y₀ ^ 2 := heq₀.symm
  have hprod_sign : a₀ * b₀ * c₀ = y₀ ∨ -a₀ * b₀ * c₀ = y₀ := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hprod_sq with hpos | hneg
    · exact Or.inl hpos
    · exact Or.inr (by linear_combination -hneg)
  -- Pick sign of `a` so `a * b₀ * c₀ = y₀`
  obtain ⟨a, ha, habc₀⟩ : ∃ a : K, a ^ 2 = x₀ ∧ a * b₀ * c₀ = y₀ := by
    rcases hprod_sign with hpos | hneg
    · exact ⟨a₀, ha₀', hpos⟩
    · exact ⟨-a₀, by rw [neg_sq]; exact ha₀', hneg⟩
  -- Pick sign of `(b, c)` so `2 * a - b - c ≠ 0`
  obtain ⟨b, c, hb, hc, habc, hD⟩ :
      ∃ b c : K, b ^ 2 = x₀ - d ∧ c ^ 2 = x₀ + d ∧ a * b * c = y₀ ∧ 2 * a - b - c ≠ 0 := by
    by_cases hD0 : 2 * a - b₀ - c₀ ≠ 0
    · exact ⟨b₀, c₀, hb₀', hc₀', habc₀, hD0⟩
    · refine ⟨-b₀, -c₀, by rw [neg_sq]; exact hb₀', by rw [neg_sq]; exact hc₀',
        by linear_combination habc₀, ?_⟩
      intro hD1
      have hD0' : 2 * a - b₀ - c₀ = 0 := not_not.mp hD0
      have h4a : 4 * a = 0 := by linear_combination hD0' + hD1
      have h4 : (4 : K) ≠ 0 := by
        rw [show (4 : K) = 2 * 2 by norm_num]
        exact mul_ne_zero h2 h2
      have ha_zero : a = 0 := (mul_eq_zero.mp h4a).resolve_left h4
      have hbc : b₀ + c₀ = 0 := by linear_combination -(hD0') + 2 * ha_zero
      have hbc_sq : b₀ ^ 2 = c₀ ^ 2 := by
        have : b₀ = -c₀ := eq_neg_of_add_eq_zero_left hbc
        rw [this, neg_sq]
      have h2d : 2 * d = 0 := by
        rw [hbc_sq] at hb₀'
        linear_combination hb₀' - hc₀'
      exact mul_ne_zero h2 hd h2d
  let D : K := 2 * a - b - c
  let x₁ : K := d * (c - b) / D
  let y₁ : K := 2 * d ^ 2 / D
  have hy₁_ne0 : y₁ ≠ 0 := div_ne_zero (mul_ne_zero h2 (pow_ne_zero 2 hd)) hD
  have heq₁ : y₁ ^ 2 = x₁ ^ 3 - d ^ 2 * x₁ := by
    suffices ∀ D0 : K, D0 = 2 * a - b - c → D0 ≠ 0 →
        (2 * d ^ 2 / D0) ^ 2 = (d * (c - b) / D0) ^ 3 - d ^ 2 * (d * (c - b) / D0) from
      this D rfl hD
    intro D0 hD0_eq hD0_ne
    field_simp [hD0_ne]
    rw [hD0_eq]
    clear hD0_eq hD0_ne hy₁_ne0 D0 D x₁ y₁ h₀ heq₀ hprod_sq hprod_sign habc₀ ha₀' hb₀' hc₀' ha₀ hb₀ hc₀
    grobner
  have h₁ : W.Nonsingular x₁ y₁ := (cmCurve_twist_nonsingular_iff h2 hd x₁ y₁).mpr heq₁
  refine ⟨.some x₁ y₁ h₁, ?_⟩
  have hy₁_ne : y₁ ≠ W.negY x₁ y₁ := by
    rw [cmCurve_twist_negY]
    intro hy
    apply hy₁_ne0
    have : 2 * y₁ = 0 := by linear_combination hy
    exact (mul_eq_zero.mp this).resolve_left h2
  have hx_eq : W.addX x₁ x₁ (W.slope x₁ x₁ y₁ y₁) = x₀ := by
    have hdup := WeierstrassCurve.Affine.addX_self_of_Y_ne h₁.1 hy₁_ne
    rw [hdup, cmCurve_twist_toAffine_b₂, cmCurve_twist_toAffine_b₄,
      cmCurve_twist_toAffine_b₆, cmCurve_twist_toAffine_b₈]
    have hden_eq : 4 * x₁ ^ 3 + 0 * x₁ ^ 2 + 2 * (-2 * d ^ 2) * x₁ + 0 = (2 * y₁) ^ 2 := by
      linear_combination -4 * heq₁
    have hnum_eq : x₁ ^ 4 - (-2 * d ^ 2) * x₁ ^ 2 - 2 * 0 * x₁ - (-d ^ 4) = (x₁ ^ 2 + d ^ 2) ^ 2 := by
      ring
    have hx_a : (x₁ ^ 2 + d ^ 2) / (2 * y₁) = a := by
      suffices ∀ D0 : K, D0 = 2 * a - b - c → D0 ≠ 0 →
          ((d * (c - b) / D0) ^ 2 + d ^ 2) / (2 * (2 * d ^ 2 / D0)) = a from
        this D rfl hD
      intro D0 hD0_eq hD0_ne
      field_simp [hD0_ne, h2, hd]
      rw [hD0_eq]
      clear hD0_eq hD0_ne heq₁ h₁ hy₁_ne hdup hden_eq hnum_eq hy₁_ne0 D0 D x₁ y₁
        h₀ heq₀ hprod_sq hprod_sign habc₀ ha₀' hb₀' hc₀' ha₀ hb₀ hc₀
      grobner
    rw [hden_eq, hnum_eq, ← div_pow, hx_a, ha]
  rw [two_nsmul, WeierstrassCurve.Affine.Point.add_self_of_Y_ne hy₁_ne]
  congr 1
  rw [WeierstrassCurve.Affine.addY, cmCurve_twist_negY, WeierstrassCurve.Affine.negAddY, hx_eq]
  have hslope : W.slope x₁ x₁ y₁ y₁ = (3 * x₁ ^ 2 - d ^ 2) / (2 * y₁) := by
    rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hy₁_ne, cmCurve_twist_negY,
      cmCurve_twist_toAffine_a₁, cmCurve_twist_toAffine_a₂, cmCurve_twist_toAffine_a₄]
    ring
  rw [hslope]
  have h2y₁ : 2 * y₁ ≠ 0 := mul_ne_zero h2 hy₁_ne0
  rw [neg_eq_iff_add_eq_zero]
  have hsum : (3 * x₁ ^ 2 - d ^ 2) / (2 * y₁) * (x₀ - x₁) + y₁ + y₀ =
      ((3 * x₁ ^ 2 - d ^ 2) * (x₀ - x₁) + (y₁ + y₀) * (2 * y₁)) / (2 * y₁) := by
    field_simp [h2y₁]
    ring
  rw [hsum, div_eq_zero_iff]
  left
  suffices ∀ D0 : K, D0 = 2 * a - b - c → D0 ≠ 0 →
      (3 * (d * (c - b) / D0) ^ 2 - d ^ 2) * (a ^ 2 - d * (c - b) / D0) +
        (2 * d ^ 2 / D0 + a * b * c) * (2 * (2 * d ^ 2 / D0)) = 0 by
    simpa [x₁, y₁, ha, habc] using this D rfl hD
  intro D0 hD0_eq hD0_ne
  field_simp [hD0_ne]
  rw [hD0_eq]
  clear hD0_eq hD0_ne heq₁ h₁ hy₁_ne hx_eq hslope h2y₁ hsum hy₁_ne0 D0 D x₁ y₁
    h₀ heq₀ hprod_sq hprod_sign habc₀ ha₀' hb₀' hc₀' ha₀ hb₀ hc₀
  grobner

/-- **Theorem (`two_descent_cmCurve`)**: Over any field `K` with `2 ≠ 0` and `d ≠ 0`, an affine
point `(x₀, y₀)` on `E_d : y² = x³ - d² x` lies in `2 • E_d(K)` if and only if `x₀`, `x₀ - d`,
and `x₀ + d` are all squares in `K`. -/
theorem two_descent_cmCurve (h2 : (2 : K) ≠ 0) (hd : d ≠ 0)
    {x₀ y₀ : K} (h₀ : (cmCurve.twistCurve d).toAffine.Nonsingular x₀ y₀) :
    (∃ Q : (cmCurve.twistCurve d).toAffine.Point, (2 : ℕ) • Q = .some x₀ y₀ h₀) ↔
      IsSquare x₀ ∧ IsSquare (x₀ - d) ∧ IsSquare (x₀ + d) :=
  ⟨fun ⟨Q, hQ⟩ ↦ cmCurve_twist_squares_of_two_smul h2 hd Q hQ,
   fun ⟨hx, hxd, hxp⟩ ↦ cmCurve_twist_two_smul_of_squares h2 hd h₀ hx hxd hxp⟩

end HalvingCriterion

/-! ## 2. Exact `G / 2G` 2-descent homomorphism over `ZMod p` -/

section ZModTwoDescent

open MulChar

private abbrev cmT₀ {K : Type*} [Field K] {d : K} (h2 : (2 : K) ≠ 0) (hd : d ≠ 0) :
    (cmCurve.twistCurve d).toAffine.Point :=
  .some 0 0 (cmCurve_twist_nonsingular_T₀ h2 hd)

private abbrev cmT₁ {K : Type*} [Field K] {d : K} (h2 : (2 : K) ≠ 0) (hd : d ≠ 0) :
    (cmCurve.twistCurve d).toAffine.Point :=
  .some d 0 (cmCurve_twist_nonsingular_T₁ h2 hd)

private abbrev cmT₂ {K : Type*} [Field K] {d : K} (h2 : (2 : K) ≠ 0) (hd : d ≠ 0) :
    (cmCurve.twistCurve d).toAffine.Point :=
  .some (-d) 0 (cmCurve_twist_nonsingular_T₂ h2 hd)

private lemma cmCurve_twist_eq_T₀_of_x_eq {K : Type*} [Field K] {d : K} (h2 : (2 : K) ≠ 0)
    (hd : d ≠ 0) {x y : K} {hP : (cmCurve.twistCurve d).toAffine.Nonsingular x y} (hx : x = 0) :
    WeierstrassCurve.Affine.Point.some x y hP = cmT₀ h2 hd := by
  have hy : y = 0 := by simpa [hx] using (cmCurve_twist_nonsingular_iff h2 hd x y).mp hP
  subst hx hy; rfl

private lemma cmCurve_twist_eq_T₁_of_x_eq {K : Type*} [Field K] {d : K} (h2 : (2 : K) ≠ 0)
    (hd : d ≠ 0) {x y : K} {hP : (cmCurve.twistCurve d).toAffine.Nonsingular x y} (hx : x = d) :
    WeierstrassCurve.Affine.Point.some x y hP = cmT₁ h2 hd := by
  have heq := (cmCurve_twist_nonsingular_iff h2 hd x y).mp hP
  rw [hx] at heq
  have hy : y = 0 := sq_eq_zero_iff.mp (by linear_combination heq)
  subst hx hy; rfl

private lemma cmCurve_twist_eq_T₂_of_x_eq {K : Type*} [Field K] {d : K} (h2 : (2 : K) ≠ 0)
    (hd : d ≠ 0) {x y : K} {hP : (cmCurve.twistCurve d).toAffine.Nonsingular x y} (hx : x = -d) :
    WeierstrassCurve.Affine.Point.some x y hP = cmT₂ h2 hd := by
  have heq := (cmCurve_twist_nonsingular_iff h2 hd x y).mp hP
  rw [hx] at heq
  have hy : y = 0 := sq_eq_zero_iff.mp (by linear_combination heq)
  subst hx hy; rfl

private def sqInd (p : ℕ) [Fact p.Prime] (x : ZMod p) : ZMod 2 :=
  if quadraticChar (ZMod p) x = 1 then 0 else 1

private lemma sqInd_one {p : ℕ} [Fact p.Prime] : sqInd p 1 = 0 := by simp [sqInd]

private lemma sqInd_sq {p : ℕ} [Fact p.Prime] {x : ZMod p} (hx : x ≠ 0) :
    sqInd p (x ^ 2) = 0 := by simp [sqInd, quadraticChar_sq_one' hx]

private lemma sqInd_eq_zero_iff {p : ℕ} [Fact p.Prime] {x : ZMod p} (hx : x ≠ 0) :
    sqInd p x = 0 ↔ IsSquare x := by
  rw [sqInd, ← quadraticChar_one_iff_isSquare hx]
  rcases quadraticChar_dichotomy hx with h1 | h1 <;> simp [h1]

private lemma sqInd_mul {p : ℕ} [Fact p.Prime] {x y : ZMod p} (hx : x ≠ 0) (hy : y ≠ 0) :
    sqInd p (x * y) = sqInd p x + sqInd p y := by
  rw [sqInd, sqInd, sqInd, map_mul]
  rcases quadraticChar_dichotomy hx with h1 | h1 <;>
    rcases quadraticChar_dichotomy hy with h2 | h2 <;> simp [h1, h2]
  decide

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by fin_cases a <;> decide

private lemma sqInd_inv {p : ℕ} [Fact p.Prime] {x : ZMod p} (hx : x ≠ 0) :
    sqInd p x⁻¹ = sqInd p x := by
  have h : sqInd p (x * x⁻¹) = sqInd p x + sqInd p x⁻¹ := sqInd_mul hx (inv_ne_zero hx)
  rw [mul_inv_cancel₀ hx, sqInd_one] at h
  exact (by decide : ∀ a b : ZMod 2, (0 : ZMod 2) = a + b → b = a) (sqInd p x) (sqInd p x⁻¹) h

private lemma sqInd_div {p : ℕ} [Fact p.Prime] {x y : ZMod p} (hx : x ≠ 0) (hy : y ≠ 0) :
    sqInd p (x / y) = sqInd p x + sqInd p y := by
  rw [div_eq_mul_inv, sqInd_mul hx (inv_ne_zero hy), sqInd_inv hy]

private lemma sqInd_x_add_d {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {d : (ZMod p)ˣ} {x y : ZMod p}
    (hP : (cmCurve.twistCurve (d : ZMod p)).toAffine.Nonsingular x y)
    (hx0 : x ≠ 0) (hxd : x ≠ (d : ZMod p)) (hxnd : x ≠ -(d : ZMod p)) :
    sqInd p (x + (d : ZMod p)) = sqInd p x + sqInd p (x - (d : ZMod p)) := by
  have h2 := two_ne_zero_zmod hp2
  have hd : (d : ZMod p) ≠ 0 := d.ne_zero
  have heq := (cmCurve_twist_nonsingular_iff h2 hd x y).mp hP
  have hxd_ne : x - (d : ZMod p) ≠ 0 := sub_ne_zero.mpr hxd
  have hxp_ne : x + (d : ZMod p) ≠ 0 := fun h ↦ hxnd (eq_neg_of_add_eq_zero_left h)
  have hy_ne : y ≠ 0 := fun hy0 ↦ by
    have hfac : x * (x - (d : ZMod p)) * (x + (d : ZMod p)) = 0 := by
      rw [hy0] at heq; linear_combination -heq
    rcases mul_eq_zero.mp hfac with (h1 | h3)
    · rcases mul_eq_zero.mp h1 with h0 | h2'
      · exact hx0 h0
      · exact hxd_ne h2'
    · exact hxp_ne h3
  have hprod_sq : sqInd p x + sqInd p (x - (d : ZMod p)) + sqInd p (x + (d : ZMod p)) = 0 := by
    rw [← sqInd_mul hx0 hxd_ne, ← sqInd_mul (mul_ne_zero hx0 hxd_ne) hxp_ne,
      show x * (x - (d : ZMod p)) * (x + (d : ZMod p)) = y ^ 2 by linear_combination -heq,
      sqInd_sq hy_ne]
  exact (by decide : ∀ a b c : ZMod 2, a + b + c = 0 → c = a + b) _ _ _ hprod_sq

private def twoDescentFun (p : ℕ) [Fact p.Prime] (d : (ZMod p)ˣ)
    (P : (cmCurve.twistCurve (d : ZMod p)).toAffine.Point) : ZMod 2 × ZMod 2 :=
  match P with
  | 0 => (0, 0)
  | .some x _ _ =>
      if x = 0 then (sqInd p (-1), sqInd p (-(d : ZMod p)))
      else if x = (d : ZMod p) then (sqInd p (d : ZMod p), sqInd p 2)
      else (sqInd p x, sqInd p (x - (d : ZMod p)))

private lemma twoDescentFun_neg (p : ℕ) [Fact p.Prime] (d : (ZMod p)ˣ)
    (P : (cmCurve.twistCurve (d : ZMod p)).toAffine.Point) :
    twoDescentFun p d (-P) = twoDescentFun p d P := by
  rcases P with _ | ⟨x, y, hP⟩ <;> rfl

private lemma twoDescentFun_zero_x (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (d : (ZMod p)ˣ) :
    twoDescentFun p d (cmT₀ (two_ne_zero_zmod hp2) d.ne_zero) =
      (sqInd p (-1), sqInd p (-(d : ZMod p))) := by simp [twoDescentFun]

private lemma twoDescentFun_d_x (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (d : (ZMod p)ˣ) :
    twoDescentFun p d (cmT₁ (two_ne_zero_zmod hp2) d.ne_zero) =
      (sqInd p (d : ZMod p), sqInd p 2) := by simp [twoDescentFun, d.ne_zero]

private lemma twoDescentFun_neg_d_x (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (d : (ZMod p)ˣ) :
    twoDescentFun p d (cmT₂ (two_ne_zero_zmod hp2) d.ne_zero) =
      (sqInd p (-(d : ZMod p)), sqInd p (-2 * (d : ZMod p))) := by
  have h2 := two_ne_zero_zmod hp2
  have hd : (d : ZMod p) ≠ 0 := d.ne_zero
  have h2' : -(d : ZMod p) ≠ (d : ZMod p) := fun heq ↦
    mul_ne_zero h2 hd (by linear_combination -heq)
  simp [twoDescentFun, neg_ne_zero.mpr hd, h2', show -(d : ZMod p) - (d : ZMod p) = -2 * (d : ZMod p) by ring]

/-- Sum of the `2`-torsion points `T₀ = (0, 0)` and `T₁ = (d, 0)` on `E_d` over any field
with `2 ≠ 0` and `d ≠ 0`. -/
lemma cmCurve_twist_T₀_add_T₁_any {k : Type*} [Field k] [DecidableEq k] (h2 : (2 : k) ≠ 0)
    {d : k} (hd : d ≠ 0) :
    WeierstrassCurve.Affine.Point.some 0 0 (cmCurve_twist_nonsingular_T₀ h2 hd) +
      WeierstrassCurve.Affine.Point.some d 0 (cmCurve_twist_nonsingular_T₁ h2 hd) =
      WeierstrassCurve.Affine.Point.some (-d) 0 (cmCurve_twist_nonsingular_T₂ h2 hd) := by
  have : (cmCurve.twistCurve d).IsElliptic := cmCurve_twist_isElliptic h2 hd
  rw [WeierstrassCurve.Affine.Point.add_of_X_ne hd.symm]
  congr 1
  · simp [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.slope_of_X_ne hd.symm,
      cmCurve_twist_toAffine_a₁, cmCurve_twist_toAffine_a₂]
  · simp [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY,
      WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.slope_of_X_ne hd.symm,
      cmCurve_twist_toAffine_a₁, cmCurve_twist_toAffine_a₃]

private lemma twoDescentFun_add_T₀ {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (d : (ZMod p)ˣ)
    (P : (cmCurve.twistCurve (d : ZMod p)).toAffine.Point) :
    twoDescentFun p d (P + cmT₀ (two_ne_zero_zmod hp2) d.ne_zero) =
      twoDescentFun p d P + twoDescentFun p d (cmT₀ (two_ne_zero_zmod hp2) d.ne_zero) := by
  have h2 := two_ne_zero_zmod hp2
  have hd : (d : ZMod p) ≠ 0 := d.ne_zero
  have : (cmCurve.twistCurve (d : ZMod p)).IsElliptic := cmCurve_twist_isElliptic h2 hd
  let T₀ := cmT₀ h2 hd; let T₁ := cmT₁ h2 hd; let T₂ := cmT₂ h2 hd
  have h2T₀ : T₀ + T₀ = 0 :=
    WeierstrassCurve.Affine.Point.add_self_of_Y_eq (by rw [cmCurve_twist_negY, neg_zero])
  have hT₀T₁ : T₀ + T₁ = T₂ := cmCurve_twist_T₀_add_T₁_any h2 hd
  have hT₂T₀ : T₂ + T₀ = T₁ := by rw [← hT₀T₁, add_comm T₀ T₁, add_assoc, h2T₀, add_zero]
  rcases P with _ | ⟨x, y, hP⟩
  · rw [← WeierstrassCurve.Affine.Point.zero_def, zero_add]
    exact (zero_add (twoDescentFun p d T₀)).symm
  · by_cases hx0 : x = 0
    · rw [cmCurve_twist_eq_T₀_of_x_eq h2 hd hx0, h2T₀]
      ext <;> simp [twoDescentFun, zmod2_add_self]
    · by_cases hxd : x = (d : ZMod p)
      · rw [cmCurve_twist_eq_T₁_of_x_eq h2 hd hxd, add_comm T₁ T₀, hT₀T₁,
          twoDescentFun_neg_d_x p hp2 d, twoDescentFun_d_x p hp2 d, twoDescentFun_zero_x p hp2 d]
        ext <;> simp only [Prod.fst_add, Prod.snd_add]
        · rw [← sqInd_mul hd (neg_ne_zero.mpr one_ne_zero)]; congr 1; ring
        · rw [← sqInd_mul h2 (neg_ne_zero.mpr hd)]; congr 1; ring
      · by_cases hxnd : x = -(d : ZMod p)
        · rw [cmCurve_twist_eq_T₂_of_x_eq h2 hd hxnd, hT₂T₀, twoDescentFun_d_x p hp2 d,
            twoDescentFun_neg_d_x p hp2 d, twoDescentFun_zero_x p hp2 d]
          ext <;> simp only [Prod.fst_add, Prod.snd_add]
          · rw [show sqInd p (-(d : ZMod p)) = sqInd p (d : ZMod p) + sqInd p (-1) by
              rw [← sqInd_mul hd (neg_ne_zero.mpr one_ne_zero)]; congr 1; ring,
              add_assoc, zmod2_add_self, add_zero]
          · rw [show sqInd p (-2 * (d : ZMod p)) = sqInd p 2 + sqInd p (-(d : ZMod p)) by
              rw [← sqInd_mul h2 (neg_ne_zero.mpr hd)]; congr 1; ring,
              add_assoc, zmod2_add_self, add_zero]
        · have heq := (cmCurve_twist_nonsingular_iff h2 hd x y).mp hP
          have hxp_ne : x + (d : ZMod p) ≠ 0 := fun h ↦ hxnd (eq_neg_of_add_eq_zero_left h)
          have hxp_ind := sqInd_x_add_d hp2 hP hx0 hxd hxnd
          change twoDescentFun p d (WeierstrassCurve.Affine.Point.some x y hP + T₀) = _
          rw [show WeierstrassCurve.Affine.Point.some x y hP + T₀ =
              WeierstrassCurve.Affine.Point.some _ _ _ from WeierstrassCurve.Affine.Point.add_of_X_ne hx0]
          have hx3_eq : (cmCurve.twistCurve (d : ZMod p)).toAffine.addX x 0
              ((cmCurve.twistCurve (d : ZMod p)).toAffine.slope x 0 y 0) = -(d : ZMod p) ^ 2 / x := by
            simp only [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.slope_of_X_ne hx0,
              cmCurve_twist_toAffine_a₁, cmCurve_twist_toAffine_a₂, sub_zero]
            rw [div_pow, heq]; field_simp [hx0]; ring
          have hx3_ne0 : -(d : ZMod p) ^ 2 / x ≠ 0 := div_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 hd)) hx0
          have hx3_ned : -(d : ZMod p) ^ 2 / x ≠ (d : ZMod p) := fun h ↦ hxp_ne <| by
            have hmul : -(d : ZMod p) ^ 2 = (d : ZMod p) * x := (div_eq_iff hx0).mp h
            exact (mul_eq_zero.mp (by linear_combination -hmul)).resolve_left hd
          have hx3_sub_d : -(d : ZMod p) ^ 2 / x - (d : ZMod p) = -(d : ZMod p) * (x + (d : ZMod p)) / x := by
            field_simp [hx0]; ring
          simp only [twoDescentFun, hx0, ite_false, ite_true, hxd, hx3_eq, hx3_ne0, hx3_ned]
          ext <;> simp only [Prod.fst_add, Prod.snd_add]
          · rw [show -(d : ZMod p) ^ 2 / x = (-1) * (d : ZMod p) ^ 2 / x by ring,
              sqInd_div (mul_ne_zero (neg_ne_zero.mpr one_ne_zero) (pow_ne_zero 2 hd)) hx0,
              sqInd_mul (neg_ne_zero.mpr one_ne_zero) (pow_ne_zero 2 hd), sqInd_sq hd, add_zero, add_comm]
          · rw [hx3_sub_d, sqInd_div (mul_ne_zero (neg_ne_zero.mpr hd) hxp_ne) hx0,
              sqInd_mul (neg_ne_zero.mpr hd) hxp_ne, hxp_ind]
            exact (by decide : ∀ a b c : ZMod 2, c + (a + b) + a = b + c) _ _ _

private lemma twoDescentFun_add_T₁ {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (d : (ZMod p)ˣ)
    (P : (cmCurve.twistCurve (d : ZMod p)).toAffine.Point) :
    twoDescentFun p d (P + cmT₁ (two_ne_zero_zmod hp2) d.ne_zero) =
      twoDescentFun p d P + twoDescentFun p d (cmT₁ (two_ne_zero_zmod hp2) d.ne_zero) := by
  have h2 := two_ne_zero_zmod hp2
  have hd : (d : ZMod p) ≠ 0 := d.ne_zero
  have : (cmCurve.twistCurve (d : ZMod p)).IsElliptic := cmCurve_twist_isElliptic h2 hd
  let T₀ := cmT₀ h2 hd; let T₁ := cmT₁ h2 hd; let T₂ := cmT₂ h2 hd
  have h2T₁ : T₁ + T₁ = 0 :=
    WeierstrassCurve.Affine.Point.add_self_of_Y_eq (by rw [cmCurve_twist_negY, neg_zero])
  have hT₀T₁ : T₀ + T₁ = T₂ := cmCurve_twist_T₀_add_T₁_any h2 hd
  have hT₂T₁ : T₂ + T₁ = T₀ := by rw [← hT₀T₁, add_assoc, h2T₁, add_zero]
  rcases P with _ | ⟨x, y, hP⟩
  · rw [← WeierstrassCurve.Affine.Point.zero_def, zero_add]
    exact (zero_add (twoDescentFun p d T₁)).symm
  · by_cases hx0 : x = 0
    · rw [cmCurve_twist_eq_T₀_of_x_eq h2 hd hx0, hT₀T₁, twoDescentFun_neg_d_x p hp2 d,
        twoDescentFun_zero_x p hp2 d, twoDescentFun_d_x p hp2 d]
      ext <;> simp only [Prod.fst_add, Prod.snd_add]
      · rw [← sqInd_mul (neg_ne_zero.mpr one_ne_zero) hd]; congr 1; ring
      · rw [← sqInd_mul (neg_ne_zero.mpr hd) h2]; congr 1; ring
    · by_cases hxd : x = (d : ZMod p)
      · rw [cmCurve_twist_eq_T₁_of_x_eq h2 hd hxd, h2T₁]
        ext <;> simp [twoDescentFun, zmod2_add_self]
      · by_cases hxnd : x = -(d : ZMod p)
        · rw [cmCurve_twist_eq_T₂_of_x_eq h2 hd hxnd, hT₂T₁, twoDescentFun_zero_x p hp2 d,
            twoDescentFun_neg_d_x p hp2 d, twoDescentFun_d_x p hp2 d]
          ext <;> simp only [Prod.fst_add, Prod.snd_add]
          · rw [show sqInd p (-(d : ZMod p)) = sqInd p (-1) + sqInd p (d : ZMod p) by
              rw [← sqInd_mul (neg_ne_zero.mpr one_ne_zero) hd]; congr 1; ring,
              add_assoc, zmod2_add_self, add_zero]
          · rw [show sqInd p (-2 * (d : ZMod p)) = sqInd p (-(d : ZMod p)) + sqInd p 2 by
              rw [← sqInd_mul (neg_ne_zero.mpr hd) h2]; congr 1; ring,
              add_assoc, zmod2_add_self, add_zero]
        · have heq := (cmCurve_twist_nonsingular_iff h2 hd x y).mp hP
          have hxd_ne : x - (d : ZMod p) ≠ 0 := sub_ne_zero.mpr hxd
          have hxp_ne : x + (d : ZMod p) ≠ 0 := fun h ↦ hxnd (eq_neg_of_add_eq_zero_left h)
          have hxp_ind := sqInd_x_add_d hp2 hP hx0 hxd hxnd
          change twoDescentFun p d (WeierstrassCurve.Affine.Point.some x y hP + T₁) = _
          rw [show WeierstrassCurve.Affine.Point.some x y hP + T₁ =
              WeierstrassCurve.Affine.Point.some _ _ _ from WeierstrassCurve.Affine.Point.add_of_X_ne hxd]
          have hx3_eq : (cmCurve.twistCurve (d : ZMod p)).toAffine.addX x (d : ZMod p)
              ((cmCurve.twistCurve (d : ZMod p)).toAffine.slope x (d : ZMod p) y 0) =
              (d : ZMod p) * (x + (d : ZMod p)) / (x - (d : ZMod p)) := by
            simp only [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.slope_of_X_ne hxd,
              cmCurve_twist_toAffine_a₁, cmCurve_twist_toAffine_a₂, sub_zero]
            rw [div_pow, heq]; field_simp [hxd_ne]; ring
          have hx3_ne0 : (d : ZMod p) * (x + (d : ZMod p)) / (x - (d : ZMod p)) ≠ 0 :=
            div_ne_zero (mul_ne_zero hd hxp_ne) hxd_ne
          have hx3_ned : (d : ZMod p) * (x + (d : ZMod p)) / (x - (d : ZMod p)) ≠ (d : ZMod p) := fun h ↦
            mul_ne_zero h2 (pow_ne_zero 2 hd)
              (by linear_combination (div_eq_iff hxd_ne).mp h)
          have hx3_sub_d : (d : ZMod p) * (x + (d : ZMod p)) / (x - (d : ZMod p)) - (d : ZMod p) =
              2 * (d : ZMod p) ^ 2 / (x - (d : ZMod p)) := by field_simp [hxd_ne]; ring
          simp only [twoDescentFun, hx0, ite_false, ite_true, hd, hxd, hx3_eq, hx3_ne0, hx3_ned]
          ext <;> simp only [Prod.fst_add, Prod.snd_add]
          · rw [sqInd_div (mul_ne_zero hd hxp_ne) hxd_ne, sqInd_mul hd hxp_ne, hxp_ind]
            exact (by decide : ∀ a b c : ZMod 2, c + (a + b) + b = a + c) _ _ _
          · rw [hx3_sub_d, sqInd_div (mul_ne_zero h2 (pow_ne_zero 2 hd)) hxd_ne,
              sqInd_mul h2 (pow_ne_zero 2 hd), sqInd_sq hd, add_zero, add_comm]

private lemma twoDescentFun_add {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (d : (ZMod p)ˣ)
    (P Q : (cmCurve.twistCurve (d : ZMod p)).toAffine.Point) :
    twoDescentFun p d (P + Q) = twoDescentFun p d P + twoDescentFun p d Q := by
  have h2 := two_ne_zero_zmod hp2
  have hd : (d : ZMod p) ≠ 0 := d.ne_zero
  have : (cmCurve.twistCurve (d : ZMod p)).IsElliptic := cmCurve_twist_isElliptic h2 hd
  let T₀ := cmT₀ h2 hd; let T₁ := cmT₁ h2 hd; let T₂ := cmT₂ h2 hd
  have hT₀T₁ : T₀ + T₁ = T₂ := cmCurve_twist_T₀_add_T₁_any h2 hd
  have hadd_T₂ : ∀ R, twoDescentFun p d (R + T₂) = twoDescentFun p d R + twoDescentFun p d T₂ := fun R ↦ by
    have hT₂_val : twoDescentFun p d T₂ = twoDescentFun p d T₀ + twoDescentFun p d T₁ := by
      rw [← hT₀T₁]; exact twoDescentFun_add_T₁ hp2 d T₀
    rw [hT₂_val, ← hT₀T₁, ← add_assoc, twoDescentFun_add_T₁ hp2 d _,
      twoDescentFun_add_T₀ hp2 d R, add_assoc]
  by_cases hP0 : P = 0; · subst hP0; simp [twoDescentFun]
  by_cases hQ0 : Q = 0; · subst hQ0; simp [twoDescentFun]
  by_cases hPT0 : P = T₀; · subst hPT0; rw [add_comm, twoDescentFun_add_T₀ hp2 d Q, add_comm]
  by_cases hPT1 : P = T₁; · subst hPT1; rw [add_comm, twoDescentFun_add_T₁ hp2 d Q, add_comm]
  by_cases hPT2 : P = T₂; · subst hPT2; rw [add_comm, hadd_T₂ Q, add_comm]
  by_cases hQT0 : Q = T₀; · subst hQT0; exact twoDescentFun_add_T₀ hp2 d P
  by_cases hQT1 : Q = T₁; · subst hQT1; exact twoDescentFun_add_T₁ hp2 d P
  by_cases hQT2 : Q = T₂; · subst hQT2; exact hadd_T₂ P
  by_cases hsum0 : P + Q = 0
  · rw [hsum0, eq_neg_of_add_eq_zero_right hsum0, twoDescentFun_neg]
    exact Prod.ext (zmod2_add_self _).symm (zmod2_add_self _).symm
  have hsum_T : ∀ T, (∀ R, twoDescentFun p d (R + T) = twoDescentFun p d R + twoDescentFun p d T) →
      P + Q = T → twoDescentFun p d (P + Q) = twoDescentFun p d P + twoDescentFun p d Q :=
    fun T hT hsumT ↦ by
      have hPeq : P = (-Q) + T := by rw [← hsumT]; abel
      calc twoDescentFun p d (P + Q) = twoDescentFun p d T := by rw [hsumT]
        _ = twoDescentFun p d P + twoDescentFun p d Q := by
            have hself : twoDescentFun p d Q + twoDescentFun p d Q = (0 : ZMod 2 × ZMod 2) :=
              Prod.ext (zmod2_add_self _) (zmod2_add_self _)
            rw [hPeq, hT (-Q), twoDescentFun_neg, add_assoc, add_comm (twoDescentFun p d T),
              ← add_assoc, hself, zero_add]
  by_cases hsumT0 : P + Q = T₀; · exact hsum_T T₀ (twoDescentFun_add_T₀ hp2 d) hsumT0
  by_cases hsumT1 : P + Q = T₁; · exact hsum_T T₁ (twoDescentFun_add_T₁ hp2 d) hsumT1
  by_cases hsumT2 : P + Q = T₂; · exact hsum_T T₂ hadd_T₂ hsumT2
  rcases P with _ | ⟨x₁, y₁, h₁⟩; · exact (hP0 rfl).elim
  rcases Q with _ | ⟨x₂, y₂, h₂⟩; · exact (hQ0 rfl).elim
  have hx₁0 : x₁ ≠ 0 := fun h ↦ hPT0 (cmCurve_twist_eq_T₀_of_x_eq h2 hd h)
  have hx₁d : x₁ ≠ (d : ZMod p) := fun h ↦ hPT1 (cmCurve_twist_eq_T₁_of_x_eq h2 hd h)
  have hx₂0 : x₂ ≠ 0 := fun h ↦ hQT0 (cmCurve_twist_eq_T₀_of_x_eq h2 hd h)
  have hx₂d : x₂ ≠ (d : ZMod p) := fun h ↦ hQT1 (cmCurve_twist_eq_T₁_of_x_eq h2 hd h)
  by_cases hx12 : x₁ = x₂
  · have hy_eq : y₁ = y₂ := by
      have heq1 := (cmCurve_twist_nonsingular_iff h2 hd x₁ y₁).mp h₁
      have heq2 := (cmCurve_twist_nonsingular_iff h2 hd x₂ y₂).mp h₂
      rw [hx12] at heq1
      exact (sq_eq_sq_iff_eq_or_eq_neg.mp (heq1.trans heq2.symm)).resolve_right fun hneg ↦
        hsum0 (WeierstrassCurve.Affine.Point.add_of_Y_eq hx12 (by rw [cmCurve_twist_negY, hneg]))
    have hPQ : WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ =
        WeierstrassCurve.Affine.Point.some x₂ y₂ h₂ := by subst hx12 hy_eq; rfl
    rw [← hPQ] at hsum0 hsumT0 hsumT1 hsumT2 ⊢
    rcases hR : WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ +
        WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ with _ | ⟨x₃, y₃, h₃⟩
    · exact (hsum0 hR).elim
    have hsq := cmCurve_twist_squares_of_two_smul h2 hd
      (.some x₁ y₁ h₁) (by rw [two_nsmul]; exact hR)
    have hx₃0 : x₃ ≠ 0 := fun h ↦ hsumT0 (hR.trans (cmCurve_twist_eq_T₀_of_x_eq h2 hd h))
    have hx₃d : x₃ ≠ (d : ZMod p) := fun h ↦ hsumT1 (hR.trans (cmCurve_twist_eq_T₁_of_x_eq h2 hd h))
    have h3_ind : twoDescentFun p d (.some x₃ y₃ h₃) = (0, 0) := by
      simp only [twoDescentFun, hx₃0, ite_false, hx₃d]
      exact Prod.ext ((sqInd_eq_zero_iff hx₃0).mpr hsq.1)
        ((sqInd_eq_zero_iff (sub_ne_zero.mpr hx₃d)).mpr hsq.2.1)
    rw [h3_ind]
    exact Prod.ext (zmod2_add_self _).symm (zmod2_add_self _).symm
  · rw [WeierstrassCurve.Affine.Point.add_of_X_ne hx12] at hsumT0 hsumT1 hsumT2 ⊢
    set ℓ := (cmCurve.twistCurve (d : ZMod p)).toAffine.slope x₁ x₂ y₁ y₂
    set x₃ := (cmCurve.twistCurve (d : ZMod p)).toAffine.addX x₁ x₂ ℓ
    set y₃ := (cmCurve.twistCurve (d : ZMod p)).toAffine.addY x₁ x₂ y₁ ℓ
    set h₃ := WeierstrassCurve.Affine.nonsingular_add h₁ h₂ (fun hxy ↦ hx12 hxy.1)
    have hx₃0 : x₃ ≠ 0 := fun h ↦ hsumT0 (cmCurve_twist_eq_T₀_of_x_eq h2 hd h)
    have hx₃d : x₃ ≠ (d : ZMod p) := fun h ↦ hsumT1 (cmCurve_twist_eq_T₁_of_x_eq h2 hd h)
    have heq₁ := (cmCurve_twist_nonsingular_iff h2 hd x₁ y₁).mp h₁
    have heq₂ := (cmCurve_twist_nonsingular_iff h2 hd x₂ y₂).mp h₂
    have hℓ : ℓ = (y₁ - y₂) / (x₁ - x₂) := WeierstrassCurve.Affine.slope_of_X_ne hx12
    have hx₃_val : x₃ = ℓ ^ 2 - x₁ - x₂ := by
      simp [x₃, WeierstrassCurve.Affine.addX, cmCurve_twist_toAffine_a₁, cmCurve_twist_toAffine_a₂]
    let ν : ZMod p := y₁ - ℓ * x₁
    have hnu_sq : x₁ * x₂ * x₃ = ν ^ 2 := by
      dsimp [ν]; rw [hx₃_val, hℓ]; field_simp [sub_ne_zero.mpr hx12]
      linear_combination x₁ * x₂ * heq₁ + x₁ * x₂ * heq₂ - x₂ ^ 2 * heq₁ - x₁ ^ 2 * heq₂
    have hnud_sq : (x₁ - (d : ZMod p)) * (x₂ - (d : ZMod p)) * (x₃ - (d : ZMod p)) =
        (ℓ * (d : ZMod p) + ν) ^ 2 := by
      dsimp [ν]; rw [hx₃_val, hℓ]; field_simp [sub_ne_zero.mpr hx12]
      linear_combination ((x₁ - (d : ZMod p)) * (x₂ - (d : ZMod p)) - (x₂ - (d : ZMod p)) ^ 2) * heq₁ +
        ((x₁ - (d : ZMod p)) * (x₂ - (d : ZMod p)) - (x₁ - (d : ZMod p)) ^ 2) * heq₂
    have hnu_ne : ν ≠ 0 := fun h0 ↦ by
      rw [h0, zero_pow two_ne_zero, mul_eq_zero, mul_eq_zero] at hnu_sq
      rcases hnu_sq with (h1 | h2') | h3 <;> [exact hx₁0 h1; exact hx₂0 h2'; exact hx₃0 h3]
    have hnud_ne : ℓ * (d : ZMod p) + ν ≠ 0 := fun h0 ↦ by
      rw [h0, zero_pow two_ne_zero, mul_eq_zero, mul_eq_zero] at hnud_sq
      rcases hnud_sq with (h1 | h2') | h3 <;>
        [exact sub_ne_zero.mpr hx₁d h1; exact sub_ne_zero.mpr hx₂d h2'; exact sub_ne_zero.mpr hx₃d h3]
    change twoDescentFun p d (.some x₃ y₃ h₃) =
      twoDescentFun p d (.some x₁ y₁ h₁) + twoDescentFun p d (.some x₂ y₂ h₂)
    simp only [twoDescentFun, hx₃0, ite_false, hx₃d, hx₁0, hx₁d, hx₂0, hx₂d]
    have hswap : ∀ a b c : ZMod 2, a + b + c = 0 → c = a + b := by decide
    ext <;> simp only [Prod.fst_add, Prod.snd_add]
    · exact hswap _ _ _ <| by
        rw [← sqInd_mul hx₁0 hx₂0, ← sqInd_mul (mul_ne_zero hx₁0 hx₂0) hx₃0, hnu_sq, sqInd_sq hnu_ne]
    · exact hswap _ _ _ <| by
        rw [← sqInd_mul (sub_ne_zero.mpr hx₁d) (sub_ne_zero.mpr hx₂d),
          ← sqInd_mul (mul_ne_zero (sub_ne_zero.mpr hx₁d) (sub_ne_zero.mpr hx₂d))
            (sub_ne_zero.mpr hx₃d), hnud_sq, sqInd_sq hnud_ne]

/-- Exact 2-descent homomorphism `Φ₂ : E_d(𝔽_p) →+ 𝔽₂ × 𝔽₂` for odd primes `p`. -/
def twoDescentMap (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (d : (ZMod p)ˣ) :
    (cmCurve.twistCurve (d : ZMod p)).toAffine.Point →+ ZMod 2 × ZMod 2 where
  toFun := twoDescentFun p d
  map_zero' := rfl
  map_add' := twoDescentFun_add hp2 d

/-- The kernel of `twoDescentMap p hp2 d` is precisely `2 • E_d(𝔽_p)`. -/
theorem twoDescentMap_eq_zero_iff (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (d : (ZMod p)ˣ)
    (P : (cmCurve.twistCurve (d : ZMod p)).toAffine.Point) :
    twoDescentMap p hp2 d P = 0 ↔
      ∃ Q : (cmCurve.twistCurve (d : ZMod p)).toAffine.Point, (2 : ℕ) • Q = P := by
  have h2 := two_ne_zero_zmod hp2
  have hd : (d : ZMod p) ≠ 0 := d.ne_zero
  rcases P with _ | ⟨x, y, hP⟩
  · exact iff_of_true (map_zero _) ⟨0, rfl⟩
  rw [two_descent_cmCurve h2 hd hP]
  change twoDescentFun p d (.some x y hP) = (0, 0) ↔ _
  simp only [twoDescentFun, Prod.ext_iff]
  by_cases hx0 : x = 0
  · subst hx0; simp only [ite_true, zero_sub, zero_add]
    rw [sqInd_eq_zero_iff (neg_ne_zero.mpr one_ne_zero), sqInd_eq_zero_iff (neg_ne_zero.mpr hd)]
    refine ⟨fun ⟨hm1, hmd⟩ ↦ ⟨IsSquare.zero, hmd, by simpa using hm1.mul hmd⟩,
      fun ⟨_, ⟨u, hu⟩, ⟨v, hv⟩⟩ ↦ ⟨⟨v / u, ?_⟩, ⟨u, hu⟩⟩⟩
    have hu0 : u ≠ 0 := fun h0 ↦ neg_ne_zero.mpr hd (by simp [h0] at hu)
    field_simp [hu0]; linear_combination -(hv.symm + hu.symm)
  · by_cases hxd : x = (d : ZMod p)
    · subst hxd; simp only [hx0, ite_false, ite_true, sub_self]
      rw [sqInd_eq_zero_iff hd, sqInd_eq_zero_iff h2]
      refine ⟨fun ⟨hsqd, hsq2⟩ ↦ ⟨hsqd, IsSquare.zero, ?_⟩,
        fun ⟨⟨u, hu⟩, _, ⟨v, hv⟩⟩ ↦ ⟨⟨u, hu⟩, ⟨v / u, ?_⟩⟩⟩
      · rw [show (d : ZMod p) + (d : ZMod p) = 2 * (d : ZMod p) by ring]; exact hsq2.mul hsqd
      · have hu0 : u ≠ 0 := fun h0 ↦ hd (by simp [h0] at hu)
        field_simp [hu0]; linear_combination hv - 2 * hu
    · simp only [hx0, ite_false, hxd]
      rw [sqInd_eq_zero_iff hx0, sqInd_eq_zero_iff (sub_ne_zero.mpr hxd)]
      refine ⟨fun ⟨hsqx, hsqxd⟩ ↦ ⟨hsqx, hsqxd, ?_⟩, fun ⟨hsqx, hsqxd, _⟩ ↦ ⟨hsqx, hsqxd⟩⟩
      by_cases hxp : x + (d : ZMod p) = 0
      · rw [hxp]; exact IsSquare.zero
      · obtain ⟨u, hu⟩ := hsqx; obtain ⟨v, hv⟩ := hsqxd
        have hu0 : u ≠ 0 := fun h0 ↦ hx0 (by simpa [h0] using hu)
        have hv0 : v ≠ 0 := fun h0 ↦ sub_ne_zero.mpr hxd (by simpa [h0] using hv)
        refine ⟨y / (u * v), ?_⟩
        field_simp [hu0, hv0]
        rw [(cmCurve_twist_nonsingular_iff h2 hd x y).mp hP, sq, sq, ← hu, ← hv]; ring

/-- When `p ≡ 5 (mod 8)`, the 2-torsion point `(d, 0)` on `E_d(𝔽_p)` is not in `2 • E_d(𝔽_p)`. -/
theorem cmCurve_twoTorsion_not_mem_two_smul_of_mod_eight_eq_five {p : ℕ} [Fact p.Prime]
    (hp8 : p % 8 = 5) (d : (ZMod p)ˣ) :
    ∃ T : (cmCurve.twistCurve (d : ZMod p)).toAffine.Point,
      (2 : ℕ) • T = 0 ∧ ¬ ∃ Q : (cmCurve.twistCurve (d : ZMod p)).toAffine.Point, (2 : ℕ) • Q = T := by
  have hp2 : p ≠ 2 := by omega
  let T₁ := cmT₁ (two_ne_zero_zmod hp2) d.ne_zero
  refine ⟨T₁, (cmCurve_twist_twoTorsion_iff (two_ne_zero_zmod hp2) d.ne_zero T₁).mpr (by tauto), ?_⟩
  rw [← twoDescentMap_eq_zero_iff p hp2 d T₁]
  intro hzero
  have hsnd : (twoDescentFun p d T₁).2 = 0 := congrArg Prod.snd hzero
  rw [twoDescentFun_d_x p hp2 d] at hsnd
  dsimp only at hsnd
  rw [sqInd_eq_zero_iff (two_ne_zero_zmod hp2), ZMod.exists_sq_eq_two_iff hp2] at hsnd
  omega

end ZModTwoDescent

/-! ## 3. Abelian structure for elliptic curves over `𝔽_p` and `p ≡ 3 (mod 4)` -/

section AbelianStructureAndMod4Eq3

private lemma mem_addSubgroup_torsionBy_iff {A : Type*} [AddCommGroup A] {n : ℤ} {x : A} :
    x ∈ AddSubgroup.torsionBy A n ↔ n • x = 0 :=
  Submodule.mem_torsionBy_iff n x

private lemma point_cast_zero {K : Type*} [Field K] [DecidableEq K] {V₁ V₂ : WeierstrassCurve K}
    (h : V₁ = V₂) :
    AddEquiv.cast (M := fun V : WeierstrassCurve K ↦ V.toAffine.Point) h 0 = 0 := by
  subst h; rfl

private lemma point_cast_some {K : Type*} [Field K] [DecidableEq K] {V₁ V₂ : WeierstrassCurve K}
    (h : V₁ = V₂) {x y : K} (hx : V₁.toAffine.Nonsingular x y) :
    AddEquiv.cast (M := fun V : WeierstrassCurve K ↦ V.toAffine.Point) h
        (WeierstrassCurve.Affine.Point.some x y hx) =
      WeierstrassCurve.Affine.Point.some x y (h ▸ hx) := by
  subst h; rfl

private def zmodCastAddEquiv {m n : ℕ} (h : m = n) : ZMod m ≃+ ZMod n :=
  AddEquiv.cast (M := ZMod) h

@[simp]
private lemma zmodCastAddEquiv_rfl {n : ℕ} (h : n = n) (x : ZMod n) :
    zmodCastAddEquiv h x = x := rfl

@[simp]
private lemma zmodCastAddEquiv_symm_rfl {n : ℕ} (h : n = n) (x : ZMod n) :
    (zmodCastAddEquiv h).symm x = x := rfl

private lemma mapAlong_eq_baseChange_equivBaseChangeSelf {F K : Type*} [Field F] [Field K]
    [DecidableEq F] [DecidableEq K] [Algebra F K] (W : WeierstrassCurve.Affine F) (Q₀ : W.Point) :
    Q₀.mapAlong (algebraMap F K) (algebraMap F K).injective =
      WeierstrassCurve.Affine.Point.baseChange F K
        (WeierstrassCurve.Affine.Point.equivBaseChangeSelf W Q₀) := by
  rcases Q₀ with _ | ⟨x, y, hx⟩
  · rw [← WeierstrassCurve.Affine.Point.zero_def,
      WeierstrassCurve.Affine.Point.mapAlong_zero, map_zero, map_zero]
    rfl
  · rw [WeierstrassCurve.Affine.Point.mapAlong_some,
      WeierstrassCurve.Affine.Point.equivBaseChangeSelf_some]
    change WeierstrassCurve.Affine.Point.some (algebraMap F K x) (algebraMap F K y) _ =
      WeierstrassCurve.Affine.Point.map (Algebra.ofId F K) _
    rw [WeierstrassCurve.Affine.Point.map_some]
    rfl

private lemma exists_mapAlong_eq_baseChange {F K : Type*} [Field F] [Field K] [DecidableEq F]
    [DecidableEq K] [Algebra F K] (W : WeierstrassCurve.Affine F) (Q : (W⁄F).Point) :
    ∃ Q₀ : W.Point,
      Q₀.mapAlong (algebraMap F K) (algebraMap F K).injective =
        WeierstrassCurve.Affine.Point.baseChange F K Q := by
  let Q₀ := (WeierstrassCurve.Affine.Point.equivBaseChangeSelf W).symm Q
  exact ⟨Q₀, by rw [mapAlong_eq_baseChange_equivBaseChangeSelf, AddEquiv.apply_symm_apply]⟩

/-- Product CRT isomorphism `ZMod (∏ x ∈ s, f x) ≃+ (∀ x : s, ZMod (f x.1))` for pairwise
coprime moduli `f x`. -/
private lemma nonempty_zmod_prod_addEquiv_pi (s : Finset ℕ) (f : ℕ → ℕ)
    (hf : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → (f x).Coprime (f y)) :
    Nonempty (ZMod (∏ x ∈ s, f x) ≃+ (∀ x : s, ZMod (f x.1))) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      rw [Finset.prod_empty]
      exact ⟨{
        toFun := fun _ _ ↦ 0
        invFun := fun _ ↦ 0
        left_inv := fun _ ↦ Subsingleton.elim _ _
        right_inv := fun _ ↦ funext fun x ↦ (Finset.notMem_empty x.1 x.2).elim
        map_add' := fun _ _ ↦ funext fun x ↦ (Finset.notMem_empty x.1 x.2).elim }⟩
  | @insert a s has ih =>
      obtain ⟨e_s⟩ := ih fun x hx y hy hxy ↦
        hf x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy) hxy
      have hcop : (f a).Coprime (∏ x ∈ s, f x) := Nat.Coprime.prod_right fun x hx ↦
        hf a (Finset.mem_insert_self a s) x (Finset.mem_insert_of_mem hx) (fun heq ↦ has (heq ▸ hx))
      have e_crt := (ZMod.chineseRemainder hcop).toAddEquiv
      let e_pi : ZMod (f a) × (∀ x : s, ZMod (f x.1)) ≃+ (∀ x : ↥(insert a s), ZMod (f x.1)) :=
        { toFun := fun p x ↦
            if hx : x.1 = a then (by rw [hx]; exact p.1)
            else p.2 ⟨x.1, (Finset.mem_insert.mp x.2).resolve_left hx⟩
          invFun := fun g ↦
            (g ⟨a, Finset.mem_insert_self a s⟩, fun x ↦ g ⟨x.1, Finset.mem_insert_of_mem x.2⟩)
          left_inv := fun ⟨u, v⟩ ↦ Prod.ext (by simp)
            (funext fun ⟨x, hx⟩ ↦ by simp [show x ≠ a from fun h ↦ has (h ▸ hx)])
          right_inv := fun g ↦ funext fun ⟨x, hx⟩ ↦ by
            by_cases hxa : x = a <;> simp [hxa]; subst hxa; rfl
          map_add' := fun _ _ ↦ funext fun ⟨x, hx⟩ ↦ by
            by_cases hxa : x = a <;> simp [hxa]; subst hxa; rfl }
      rw [Finset.prod_insert has]
      exact ⟨(e_crt.trans ((AddEquiv.refl _).prodCongr e_s)).trans e_pi⟩

/-- Any finite abelian group whose `ℓ`-torsion has size `≤ ℓ²` for every prime `ℓ` is isomorphic
to `ZMod n₁ × ZMod n₂` with `0 < n₁` and `n₁ ∣ n₂`. -/
theorem finite_addCommGroup_rank_le_two_structure (G : Type*) [AddCommGroup G] [Finite G]
    (hℓ_bound : ∀ ℓ : ℕ, ℓ.Prime → Nat.card (AddSubgroup.torsionBy G (ℓ : ℤ)) ≤ ℓ ^ 2) :
    ∃ n₁ n₂ : ℕ, 0 < n₁ ∧ n₁ ∣ n₂ ∧ Nonempty (G ≃+ ZMod n₁ × ZMod n₂) := by
  classical
  obtain ⟨ι, hι, q, hq, e, ⟨eG⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite G
  let _ : Fintype ι := hι
  let ι' := {i : ι // 1 ≤ e i}
  let e_drop : (∀ i : ι, ZMod (q i ^ e i)) ≃+ (∀ i : ι', ZMod (q i.1 ^ e i.1)) :=
    { toFun := fun g i ↦ g i.1
      invFun := fun g i ↦ if h : 1 ≤ e i then g ⟨i, h⟩ else 0
      left_inv := fun g ↦ funext fun i ↦ by
        by_cases h : 1 ≤ e i
        · simp [h]
        · have : Subsingleton (ZMod (q i ^ e i)) := by rw [show e i = 0 by omega, pow_zero]; infer_instance
          exact Subsingleton.elim _ _
      right_inv := fun g ↦ funext fun ⟨i, hi⟩ ↦ by simp [hi]
      map_add' := fun _ _ ↦ rfl }
  let eG' : G ≃+ (∀ i : ι', ZMod (q i.1 ^ e i.1)) := (eG.trans (DirectSum.addEquivProd _)).trans e_drop
  have hne0 : ∀ i : ι', NeZero (q i.1 ^ e i.1) := fun i ↦ ⟨(pow_pos (hq i.1).pos _).ne'⟩
  let f : ℕ → Finset ι' := fun ℓ ↦ Finset.univ.filter (fun i : ι' ↦ q i.1 = ℓ)
  have hf_card : ∀ ℓ : ℕ, ℓ.Prime → (f ℓ).card ≤ 2 := by
    intro ℓ hℓ
    have _ : NeZero ℓ := ⟨hℓ.ne_zero⟩
    have hprod_le : Nat.card (AddSubgroup.torsionBy (∀ i : ι', ZMod (q i.1 ^ e i.1)) (ℓ : ℤ)) ≤ ℓ ^ 2 :=
      (Nat.card_congr (AddEquiv.torsionByCongr eG'.symm (ℓ : ℤ)).toEquiv).trans_le (hℓ_bound ℓ hℓ)
    have hcard_pi : Nat.card (AddSubgroup.torsionBy (∀ i : ι', ZMod (q i.1 ^ e i.1)) (ℓ : ℤ)) =
        ∏ i : ι', Nat.card (AddSubgroup.torsionBy (ZMod (q i.1 ^ e i.1)) (ℓ : ℤ)) := by
      rw [Nat.card_congr (TauCeti.AddSubgroup.torsionByPiEquiv _ (ℓ : ℤ)).toEquiv, Nat.card_pi]
    have hfac_eq : ∀ i ∈ f ℓ,
        Nat.card (AddSubgroup.torsionBy (ZMod (q i.1 ^ e i.1)) (ℓ : ℤ)) = ℓ := fun i hi ↦ by
      have hqi : q i.1 = ℓ := (Finset.mem_filter.mp hi).2
      have hdecomp : q i.1 ^ e i.1 = ℓ * ℓ ^ (e i.1 - 1) := by
        rw [hqi, ← pow_succ', Nat.sub_add_cancel i.2]
      have _ : NeZero (ℓ ^ (e i.1 - 1)) := ⟨(pow_pos hℓ.pos _).ne'⟩
      have e1 : AddSubgroup.torsionBy (ZMod (q i.1 ^ e i.1)) (ℓ : ℤ) ≃+
          AddSubgroup.torsionBy (ZMod (ℓ * ℓ ^ (e i.1 - 1))) (ℓ : ℤ) :=
        AddEquiv.cast (M := fun k ↦ AddSubgroup.torsionBy (ZMod k) (ℓ : ℤ)) hdecomp
      rw [Nat.card_congr (e1.trans (TauCeti.zmodTorsionByEquiv ℓ (ℓ ^ (e i.1 - 1))).symm).toEquiv,
        Nat.card_zmod]
    have hpow_le : ℓ ^ (f ℓ).card ≤ ℓ ^ 2 := by
      calc ℓ ^ (f ℓ).card = ∏ _i ∈ f ℓ, ℓ := (Finset.prod_const ℓ).symm
        _ = ∏ i ∈ f ℓ, Nat.card (AddSubgroup.torsionBy (ZMod (q i.1 ^ e i.1)) (ℓ : ℤ)) :=
            (Finset.prod_congr rfl hfac_eq).symm
        _ ≤ ∏ i : ι', Nat.card (AddSubgroup.torsionBy (ZMod (q i.1 ^ e i.1)) (ℓ : ℤ)) :=
            Finset.prod_le_prod_of_subset_of_one_le (Finset.subset_univ _)
              fun i _ _ ↦ Nat.card_pos
        _ ≤ ℓ ^ 2 := hcard_pi ▸ hprod_le
    exact (Nat.pow_le_pow_iff_right hℓ.one_lt).mp hpow_le
  let P : Finset ℕ := Finset.univ.image (fun i : ι' ↦ q i.1)
  have hP_prime : ∀ ℓ ∈ P, ℓ.Prime := fun ℓ hℓ ↦ by
    rcases Finset.mem_image.mp hℓ with ⟨i, _, rfl⟩; exact hq i.1
  let e_part : (∀ i : ι', ZMod (q i.1 ^ e i.1)) ≃+
      (∀ ℓ : P, ∀ i : f ℓ.1, ZMod (q i.1.1 ^ e i.1.1)) :=
    { toFun := fun g ℓ i ↦ g i.1
      invFun := fun g i ↦ g ⟨q i.1, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
        ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun g ↦ funext fun ⟨ℓ, hℓ⟩ ↦ funext fun ⟨i, hi⟩ ↦ by
        have hqi : q i.1 = ℓ := (Finset.mem_filter.mp hi).2; subst hqi; rfl
      map_add' := fun _ _ ↦ rfl }
  have hlocal : ∀ ℓ ∈ P, ∃ a b : ℕ, a ≤ b ∧
      Nonempty ((∀ i : f ℓ, ZMod (q i.1.1 ^ e i.1.1)) ≃+ ZMod (ℓ ^ a) × ZMod (ℓ ^ b)) := by
    intro ℓ hℓ
    have hne : (f ℓ).Nonempty := by
      rcases Finset.mem_image.mp hℓ with ⟨i, _, rfl⟩
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩
    have hle2 := hf_card ℓ (hP_prime ℓ hℓ)
    have hpos : 0 < (f ℓ).card := Finset.card_pos.mpr hne
    rcases Nat.lt_or_eq_of_le hle2 with h1 | h2
    · obtain ⟨i, hi⟩ := Finset.card_eq_one.mp (by omega : (f ℓ).card = 1)
      have hi_mem : i ∈ f ℓ := hi ▸ Finset.mem_singleton_self i
      have hqi : q i.1 = ℓ := (Finset.mem_filter.mp hi_mem).2
      let ci : ZMod (q i.1 ^ e i.1) ≃+ ZMod (ℓ ^ e i.1) := zmodCastAddEquiv (by rw [hqi])
      have _ : Subsingleton (ZMod (ℓ ^ 0)) := by rw [pow_zero]; infer_instance
      exact ⟨0, e i.1, Nat.zero_le _, ⟨{
        toFun := fun g ↦ (0, ci (g ⟨i, hi_mem⟩))
        invFun := fun p j ↦ by
          have hj : j.1 = i := Finset.mem_singleton.mp (hi ▸ j.2)
          exact (zmodCastAddEquiv (by rw [hj])).symm (ci.symm p.2)
        left_inv := fun g ↦ funext fun ⟨j, hj⟩ ↦ by
          obtain rfl : j = i := Finset.mem_singleton.mp (hi ▸ hj); simp [ci]
        right_inv := fun ⟨u, v⟩ ↦ Prod.ext (Subsingleton.elim _ _) (by simp [ci])
        map_add' := fun _ _ ↦ Prod.ext (Subsingleton.elim _ _)
          (by simp only [Pi.add_apply, map_add, Prod.snd_add]) }⟩⟩
    · obtain ⟨i, j, hij, hs⟩ := Finset.card_eq_two.mp h2
      have mk_pair : ∀ (u v : ι'), u ≠ v → f ℓ = {u, v} → e u.1 ≤ e v.1 →
          ∃ a b : ℕ, a ≤ b ∧
            Nonempty ((∀ k : f ℓ, ZMod (q k.1.1 ^ e k.1.1)) ≃+ ZMod (ℓ ^ a) × ZMod (ℓ ^ b)) :=
        fun u v huv huv_s hle ↦ by
          have hu_mem : u ∈ f ℓ := huv_s ▸ Finset.mem_insert_self u {v}
          have hv_mem : v ∈ f ℓ := huv_s ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v)
          have hqu : q u.1 = ℓ := (Finset.mem_filter.mp hu_mem).2
          have hqv : q v.1 = ℓ := (Finset.mem_filter.mp hv_mem).2
          let cu : ZMod (q u.1 ^ e u.1) ≃+ ZMod (ℓ ^ e u.1) := zmodCastAddEquiv (by rw [hqu])
          let cv : ZMod (q v.1 ^ e v.1) ≃+ ZMod (ℓ ^ e v.1) := zmodCastAddEquiv (by rw [hqv])
          refine ⟨e u.1, e v.1, hle, ⟨{
            toFun := fun g ↦ (cu (g ⟨u, hu_mem⟩), cv (g ⟨v, hv_mem⟩))
            invFun := fun p k ↦
              if hk : k.1 = u then (zmodCastAddEquiv (by rw [hk])).symm (cu.symm p.1)
              else by
                have hkv : k.1 = v := Finset.mem_singleton.mp
                  ((Finset.mem_insert.mp (huv_s ▸ k.2)).resolve_left hk)
                exact (zmodCastAddEquiv (by rw [hkv])).symm (cv.symm p.2)
            left_inv := fun g ↦ funext fun ⟨k, hk⟩ ↦ by
              by_cases hku : k = u
              · subst hku; simp [cu]
              · obtain rfl : k = v := Finset.mem_singleton.mp ((Finset.mem_insert.mp (huv_s ▸ hk)).resolve_left hku)
                simp [hku, cv]
            right_inv := fun ⟨_, _⟩ ↦ by simp [huv.symm, cu, cv]
            map_add' := fun _ _ ↦ Prod.ext (by simp [cu]) (by simp [cv]) }⟩⟩
      rcases le_total (e i.1) (e j.1) with hle | hle
      · exact mk_pair i j hij hs hle
      · exact mk_pair j i hij.symm (by rw [hs, Finset.pair_comm]) hle
  choose a b hab he_loc using fun ℓ : P ↦ hlocal ℓ.1 ℓ.2
  let a' : ℕ → ℕ := fun ℓ ↦ if h : ℓ ∈ P then a ⟨ℓ, h⟩ else 0
  let b' : ℕ → ℕ := fun ℓ ↦ if h : ℓ ∈ P then b ⟨ℓ, h⟩ else 0
  have hn₁_pos : 0 < ∏ ℓ ∈ P, ℓ ^ a' ℓ := Finset.prod_pos fun ℓ hℓ ↦ pow_pos (hP_prime ℓ hℓ).pos _
  have hn12 : ∏ ℓ ∈ P, ℓ ^ a' ℓ ∣ ∏ ℓ ∈ P, ℓ ^ b' ℓ :=
    Finset.prod_dvd_prod_of_dvd _ _ fun ℓ hℓ ↦ pow_dvd_pow ℓ (by simpa [a', b', hℓ] using hab ⟨ℓ, hℓ⟩)
  obtain ⟨ecrt_a⟩ := nonempty_zmod_prod_addEquiv_pi P (fun ℓ ↦ ℓ ^ a' ℓ) fun x hx y hy hxy ↦
    ((Nat.coprime_primes (hP_prime x hx) (hP_prime y hy)).mpr hxy).pow _ _
  obtain ⟨ecrt_b⟩ := nonempty_zmod_prod_addEquiv_pi P (fun ℓ ↦ ℓ ^ b' ℓ) fun x hx y hy hxy ↦
    ((Nat.coprime_primes (hP_prime x hx) (hP_prime y hy)).mpr hxy).pow _ _
  let e_loc' : (∀ ℓ : P, ∀ i : f ℓ.1, ZMod (q i.1.1 ^ e i.1.1)) ≃+
      (∀ ℓ : P, ZMod (ℓ.1 ^ a' ℓ.1) × ZMod (ℓ.1 ^ b' ℓ.1)) :=
    AddEquiv.piCongrRight fun ℓ ↦ (Classical.choice (he_loc ℓ)).trans
      ((zmodCastAddEquiv (by simp [a', ℓ.2] : ℓ.1 ^ a ℓ = ℓ.1 ^ a' ℓ.1)).prodCongr
        (zmodCastAddEquiv (by simp [b', ℓ.2] : ℓ.1 ^ b ℓ = ℓ.1 ^ b' ℓ.1)))
  exact ⟨∏ ℓ ∈ P, ℓ ^ a' ℓ, ∏ ℓ ∈ P, ℓ ^ b' ℓ, hn₁_pos, hn12,
    ⟨((eG'.trans e_part).trans e_loc').trans
      ((TauCeti.AddEquiv.arrowProdEquivProdArrow _ _).trans (ecrt_a.symm.prodCongr ecrt_b.symm))⟩⟩

private lemma exponent_zmod {n : ℕ} (hn : 0 < n) : AddMonoid.exponent (ZMod n) = n := by
  have : NeZero n := ⟨hn.ne'⟩
  rw [← ringChar_eq_addMonoidExponent, ZMod.ringChar_zmod_n]

private lemma natCard_torsionBy_zmod {n N : ℕ} (hn : 0 < n) (hN : 0 < N) :
    Nat.card (AddSubgroup.torsionBy (ZMod n) (N : ℤ)) = N.gcd n := by
  let g := N.gcd n
  have hg : 0 < g := Nat.gcd_pos_of_pos_left n hN
  have hd : 0 < n / g := Nat.div_pos (Nat.gcd_le_right N hn) hg
  have hn_eq : g * (n / g) = n := Nat.mul_div_cancel' (Nat.gcd_dvd_right N n)
  have _ : NeZero g := ⟨hg.ne'⟩
  have _ : NeZero (n / g) := ⟨hd.ne'⟩
  have heq_sub : AddSubgroup.torsionBy (ZMod n) (N : ℤ) = AddSubgroup.torsionBy (ZMod n) (g : ℤ) := by
    ext x
    simp only [mem_addSubgroup_torsionBy_iff]
    refine ⟨fun hNx ↦ ?_, fun hgx ↦ ?_⟩
    · have hbez : (g : ℤ) = N * Nat.gcdA N n + n * Nat.gcdB N n := Nat.gcd_eq_gcd_ab N n
      have hnx : (n : ℤ) • x = 0 := by rw [natCast_zsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
      calc (g : ℤ) • x = Nat.gcdA N n • ((N : ℤ) • x) + Nat.gcdB N n • ((n : ℤ) • x) := by
            rw [hbez, add_zsmul, mul_comm (N : ℤ), mul_zsmul, mul_comm (n : ℤ), mul_zsmul]
        _ = 0 := by rw [hNx, hnx, zsmul_zero, zsmul_zero, add_zero]
    · obtain ⟨k, hk⟩ := Nat.gcd_dvd_left N n
      rw [hk, Nat.cast_mul, mul_comm, mul_zsmul, hgx, zsmul_zero]
  have hcast := AddEquiv.cast (M := fun k ↦ AddSubgroup.torsionBy (ZMod k) (g : ℤ)) hn_eq.symm
  rw [heq_sub, Nat.card_congr (hcast.trans (TauCeti.zmodTorsionByEquiv g (n / g)).symm).toEquiv,
    Nat.card_zmod]

private lemma natCard_torsionBy_zmod_prod {n₁ n₂ N : ℕ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hN : 0 < N) :
    Nat.card (AddSubgroup.torsionBy (ZMod n₁ × ZMod n₂) (N : ℤ)) = N.gcd n₁ * N.gcd n₂ := by
  have heq : AddSubgroup.torsionBy (ZMod n₁ × ZMod n₂) (N : ℤ) ≃
      AddSubgroup.torsionBy (ZMod n₁) (N : ℤ) × AddSubgroup.torsionBy (ZMod n₂) (N : ℤ) :=
    { toFun := fun p ↦
        (⟨p.1.1, mem_addSubgroup_torsionBy_iff.2 (congrArg Prod.fst (mem_addSubgroup_torsionBy_iff.1 p.2))⟩,
         ⟨p.1.2, mem_addSubgroup_torsionBy_iff.2 (congrArg Prod.snd (mem_addSubgroup_torsionBy_iff.1 p.2))⟩)
      invFun := fun p ↦
        ⟨(p.1.1, p.2.1), mem_addSubgroup_torsionBy_iff.2 <|
          Prod.ext (mem_addSubgroup_torsionBy_iff.1 p.1.2) (mem_addSubgroup_torsionBy_iff.1 p.2.2)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr heq, Nat.card_prod, natCard_torsionBy_zmod hn₁ hN, natCard_torsionBy_zmod hn₂ hN]

private lemma point_finite_of_finite {F : Type*} [Field F] [Finite F]
    (W : WeierstrassCurve.Affine F) : Finite W.Point := by
  let enc : W.Point → Option (F × F) := fun
    | 0 => none
    | .some x y _ => some (x, y)
  refine Finite.of_injective enc fun P Q hPQ ↦ ?_
  rcases P with _ | ⟨x₁, y₁, h₁⟩ <;> rcases Q with _ | ⟨x₂, y₂, h₂⟩ <;> simp [enc] at hPQ
  · rfl
  · obtain ⟨rfl, rfl⟩ := hPQ; rfl

private lemma elliptic_zmod_card_lt_sq {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p)
    (W : WeierstrassCurve (ZMod p)) [W.IsElliptic] :
    Nat.card W.toAffine.Point < p ^ 2 := by
  have htrace := W.frobeniusTrace_sq_le_four_mul_card
  have hcard := W.frobeniusTrace_eq_card_point (F := ZMod p)
  rw [Nat.card_zmod] at htrace hcard
  by_contra hge
  push Not at hge
  have hpZ : (3 : ℤ) ≤ p := by exact_mod_cast hp3
  have hgeZ : (p : ℤ) ^ 2 ≤ Nat.card W.toAffine.Point := by exact_mod_cast hge
  have hneg : 2 * (p : ℤ) - 1 ≤ -W.frobeniusTrace := by nlinarith only [hcard, hgeZ, hpZ]
  have hsq : (2 * (p : ℤ) - 1) ^ 2 ≤ W.frobeniusTrace ^ 2 := by
    have : (2 * (p : ℤ) - 1) ^ 2 ≤ (-W.frobeniusTrace) ^ 2 := by nlinarith only [hneg, hpZ]
    linarith only [this, (by ring : (-W.frobeniusTrace) ^ 2 = W.frobeniusTrace ^ 2)]
  nlinarith only [htrace, hsq, hpZ]

private lemma natCast_algClosure_ne_zero_of_lt {p : ℕ} [Fact p.Prime] {n : ℕ}
    (hn0 : 0 < n) (hnp : n < p) :
    ((n : ℤ) : AlgebraicClosure (ZMod p)) ≠ 0 := by
  have hn_mod : (n : ZMod p) ≠ 0 := fun h0 ↦ by
    have hdvd : p ∣ n := (ZMod.natCast_eq_zero_iff n p).mp (by simpa using h0)
    exact absurd (Nat.le_of_dvd hn0 hdvd) (not_le_of_gt hnp)
  rw [show ((n : ℤ) : AlgebraicClosure (ZMod p)) = algebraMap (ZMod p) _ (n : ZMod p) by simp]
  exact (map_ne_zero _).mpr hn_mod

private lemma isElliptic_map {F K : Type*} [Field F] [Field K] (W : WeierstrassCurve F)
    [W.IsElliptic] (φ : F →+* K) : (W.map φ).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, WeierstrassCurve.map_Δ]
  exact (W.isElliptic_iff.mp inferInstance).map _

open scoped Classical in
private noncomputable def torsionMapAlongAlg {p : ℕ} [Fact p.Prime]
    (W : WeierstrassCurve (ZMod p)) [W.IsElliptic] (n : ℕ) :
    AddSubgroup.torsionBy W.toAffine.Point (n : ℤ) →
      AddSubgroup.torsionBy (W.map (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)))).toAffine.Point (n : ℤ) :=
  have : (W.map (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)))).IsElliptic := isElliptic_map W _
  fun P ↦ ⟨P.1.mapAlong (algebraMap (ZMod p) _) (algebraMap (ZMod p) _).injective, by
    rw [mem_addSubgroup_torsionBy_iff, ← WeierstrassCurve.Affine.Point.mapAlong_zsmul,
      mem_addSubgroup_torsionBy_iff.mp P.2, WeierstrassCurve.Affine.Point.mapAlong_zero]⟩

open scoped Classical in
private lemma torsionMapAlongAlg_injective {p : ℕ} [Fact p.Prime]
    (W : WeierstrassCurve (ZMod p)) [W.IsElliptic] (n : ℕ) :
    Function.Injective (torsionMapAlongAlg W n) := fun _ _ hPQ ↦ Subtype.ext <|
  WeierstrassCurve.Affine.Point.mapAlong_injective _ (algebraMap (ZMod p) _).injective
    (congrArg Subtype.val hPQ)

open scoped Classical in
private lemma torsionMapAlongAlg_surjective_of_card_eq {p : ℕ} [Fact p.Prime]
    (W : WeierstrassCurve (ZMod p)) [W.IsElliptic] (n : ℕ) (hn0 : 0 < n)
    (hn_K : ((n : ℤ) : AlgebraicClosure (ZMod p)) ≠ 0)
    (hcard_G : Nat.card (AddSubgroup.torsionBy W.toAffine.Point (n : ℤ)) = n ^ 2) :
    Function.Surjective (torsionMapAlongAlg W n) := by
  let WK := W.map (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)))
  have : WK.IsElliptic := isElliptic_map W _
  have hcard_K : Nat.card (AddSubgroup.torsionBy WK.toAffine.Point (n : ℤ)) = n ^ 2 := by
    simpa using WK.natCard_torsionBy hn_K
  have _ : Finite (AddSubgroup.torsionBy W.toAffine.Point (n : ℤ)) :=
    Nat.finite_of_card_ne_zero (by rw [hcard_G]; exact pow_ne_zero 2 hn0.ne')
  have _ : Finite (AddSubgroup.torsionBy WK.toAffine.Point (n : ℤ)) :=
    Nat.finite_of_card_ne_zero (by rw [hcard_K]; exact pow_ne_zero 2 hn0.ne')
  let _ := Fintype.ofFinite (AddSubgroup.torsionBy W.toAffine.Point (n : ℤ))
  let _ := Fintype.ofFinite (AddSubgroup.torsionBy WK.toAffine.Point (n : ℤ))
  exact ((Fintype.bijective_iff_injective_and_card (torsionMapAlongAlg W n)).mpr
    ⟨torsionMapAlongAlg_injective W n, by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcard_G, hcard_K]⟩).2

/-- For any elliptic curve `W` over `ZMod p` (`p ≥ 3`), `W(𝔽_p) ≃+ ZMod n₁ × ZMod n₂`
with `0 < n₁` and `n₁ ∣ n₂`. -/
theorem elliptic_zmod_structure {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p)
    (W : WeierstrassCurve (ZMod p)) [W.IsElliptic] :
    ∃ n₁ n₂ : ℕ, 0 < n₁ ∧ n₁ ∣ n₂ ∧ Nonempty (W.toAffine.Point ≃+ ZMod n₁ × ZMod n₂) := by
  have : Finite W.toAffine.Point := point_finite_of_finite W.toAffine
  refine finite_addCommGroup_rank_le_two_structure W.toAffine.Point fun ℓ hℓ ↦ ?_
  by_cases hℓp : ℓ = p
  · rw [hℓp]
    exact (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans
      (elliptic_zmod_card_lt_sq hp3 W).le
  · classical
    let K := AlgebraicClosure (ZMod p)
    have hℓ_mod : (ℓ : ZMod p) ≠ 0 := fun h0 ↦ hℓp
      ((hℓ.eq_one_or_self_of_dvd p ((ZMod.natCast_eq_zero_iff ℓ p).mp (by simpa using h0))).resolve_left
        (Fact.out : p.Prime).ne_one).symm
    have hℓK : ((ℓ : ℤ) : K) ≠ 0 := by
      rw [show ((ℓ : ℤ) : K) = algebraMap (ZMod p) K (ℓ : ZMod p) by simp]
      exact (map_ne_zero _).mpr hℓ_mod
    let WK := W.map (algebraMap (ZMod p) K)
    have : WK.IsElliptic := isElliptic_map W _
    have hcard_K : Nat.card (AddSubgroup.torsionBy WK.toAffine.Point (ℓ : ℤ)) = ℓ ^ 2 := by
      simpa using WK.natCard_torsionBy hℓK
    have _ : Finite (AddSubgroup.torsionBy WK.toAffine.Point (ℓ : ℤ)) :=
      Nat.finite_of_card_ne_zero (by rw [hcard_K]; exact pow_ne_zero 2 hℓ.ne_zero)
    exact (Nat.card_le_card_of_injective (torsionMapAlongAlg W ℓ)
      (torsionMapAlongAlg_injective W ℓ)).trans hcard_K.le

/-- **Theorem (`cmCurve_mod_4_eq_3_card_and_exponent`)**: For any prime `p ≡ 3 (mod 4)` and
`d : (ZMod p)ˣ`, `E_d(𝔽_p)` has order `p + 1` and `#G / exp(G) ≤ 2`. -/
theorem cmCurve_mod_4_eq_3_card_and_exponent {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 3)
    (d : (ZMod p)ˣ) :
    let G := (cmCurve.twistCurve (d : ZMod p)).toAffine.Point
    Nat.card G = p + 1 ∧ Nat.card G / AddMonoid.exponent G ≤ 2 := by
  classical
  intro G
  have hp2 : p ≠ 2 := by omega
  have hp3 : 3 ≤ p := by omega
  have : (cmCurve.twistCurve (d : ZMod p)).IsElliptic :=
    cmCurve_twist_isElliptic (two_ne_zero_zmod hp2) d.ne_zero
  have _ : Finite G := point_finite_of_finite (cmCurve.twistCurve (d : ZMod p)).toAffine
  have hcard : Nat.card G = p + 1 := by
    let W := (cmCurve.twistCurve (d : ZMod p)).toAffine
    let _ : Fintype {xy : ZMod p × ZMod p // W.Equation xy.1 xy.2} := Fintype.ofFinite _
    let _ : Fintype G := Fintype.ofFinite G
    have hG_eq : Nat.card G = 1 + Fintype.card {xy : ZMod p × ZMod p // W.Equation xy.1 xy.2} := by
      let e_opt : G ≃ Option {xy : ZMod p × ZMod p // W.Equation xy.1 xy.2} :=
        W.pointEquiv.trans
          { toFun := id, invFun := id, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
      rw [Nat.card_eq_fintype_card, Fintype.card_congr e_opt, Fintype.card_option, add_comm]
    have heq_sigma : {xy : ZMod p × ZMod p // W.Equation xy.1 xy.2} ≃
        Σ x : ZMod p, {y : ZMod p // y ^ 2 = x ^ 3 - (d : ZMod p) ^ 2 * x} :=
      { toFun := fun ⟨⟨x, y⟩, h⟩ ↦ ⟨x, ⟨y, (cmCurve_twist_equation_iff (d : ZMod p) x y).mp h⟩⟩
        invFun := fun ⟨x, ⟨y, h⟩⟩ ↦ ⟨⟨x, y⟩, (cmCurve_twist_equation_iff (d : ZMod p) x y).mpr h⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl }
    have hringChar : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
    have hm1_char : quadraticChar (ZMod p) (-1) = -1 :=
      quadraticChar_neg_one_iff_not_isSquare.mpr (by rw [ZMod.exists_sq_eq_neg_one_iff]; exact not_not.mpr hp4)
    have hS0 : ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 - (d : ZMod p) ^ 2 * x) = 0 := by
      have hneg : ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 - (d : ZMod p) ^ 2 * x) =
          -∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 - (d : ZMod p) ^ 2 * x) := by
        conv_lhs => rw [← Equiv.sum_comp (Equiv.neg (ZMod p))]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Equiv.neg_apply, show (-x) ^ 3 - (d : ZMod p) ^ 2 * (-x) =
          (-1) * (x ^ 3 - (d : ZMod p) ^ 2 * x) by ring, map_mul, hm1_char]; ring
      linarith
    have hsum_char : (Fintype.card {xy : ZMod p × ZMod p // W.Equation xy.1 xy.2} : ℤ) = p := by
      rw [Fintype.card_congr heq_sigma, Fintype.card_sigma, Nat.cast_sum]
      have hterm : ∀ x : ZMod p,
          (Fintype.card {y : ZMod p // y ^ 2 = x ^ 3 - (d : ZMod p) ^ 2 * x} : ℤ) =
            1 + quadraticChar (ZMod p) (x ^ 3 - (d : ZMod p) ^ 2 * x) := fun x ↦ by
        have hc : Fintype.card {y : ZMod p // y ^ 2 = x ^ 3 - (d : ZMod p) ^ 2 * x} =
            ({y : ZMod p | y ^ 2 = x ^ 3 - (d : ZMod p) ^ 2 * x}).toFinset.card := by
          rw [Set.toFinset_card]
          exact Fintype.card_congr ⟨fun y ↦ ⟨y.1, y.2⟩, fun y ↦ ⟨y.1, y.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
        linarith [hc, quadraticChar_card_sqrts hringChar (x ^ 3 - (d : ZMod p) ^ 2 * x)]
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ZMod.card,
        nsmul_eq_mul, mul_one, hS0, add_zero]
    exact_mod_cast (by rw [hG_eq]; push_cast; linarith : (Nat.card G : ℤ) = p + 1)
  obtain ⟨n₁, n₂, hn₁, hn12, ⟨eG⟩⟩ := elliptic_zmod_structure hp3 (cmCurve.twistCurve (d : ZMod p))
  have hcard_prod : Nat.card G = n₁ * n₂ := by
    rw [Nat.card_congr eG.toEquiv, Nat.card_prod, Nat.card_zmod, Nat.card_zmod]
  have hn₂ : 0 < n₂ := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hcard_prod; omega
  have hexp : AddMonoid.exponent G = n₂ := by
    rw [AddMonoid.exponent_eq_of_addEquiv eG, AddMonoid.exponent_prod,
      exponent_zmod hn₁, exponent_zmod hn₂]
    exact dvd_antisymm (lcm_dvd hn12 dvd_rfl) (dvd_lcm_right n₁ n₂)
  have hn₁_dvd_p1 : n₁ ∣ p + 1 := hcard ▸ hcard_prod ▸ dvd_mul_right n₁ n₂
  have htors_card : Nat.card (AddSubgroup.torsionBy G (n₁ : ℤ)) = n₁ ^ 2 := by
    rw [Nat.card_congr (AddEquiv.torsionByCongr eG (n₁ : ℤ)).toEquiv,
      natCard_torsionBy_zmod_prod hn₁ hn₂ hn₁, Nat.gcd_self, Nat.gcd_eq_left hn12, sq]
  let V := cmCurve.twistCurve (d : ZMod p)
  let K := AlgebraicClosure (ZMod p)
  let VK := V.map (algebraMap (ZMod p) K)
  have : NeZero n₁ := ⟨hn₁.ne'⟩
  have hn₁_lt_p : n₁ < p := by
    have hsq_le : n₁ ^ 2 ≤ p + 1 := by
      rw [← hcard, hcard_prod, sq]; exact Nat.mul_le_mul_left n₁ (Nat.le_of_dvd hn₂ hn12)
    by_contra hle; push Not at hle
    have := Nat.pow_le_pow_left hle 2; nlinarith [hp3]
  have hn₁_K : ((n₁ : ℤ) : K) ≠ 0 := natCast_algClosure_ne_zero_of_lt hn₁ hn₁_lt_p
  have hn₁_K_nat : (n₁ : K) ≠ 0 := by simpa using hn₁_K
  have hV_K : VK.IsElliptic := isElliptic_map V _
  have hsurj_K := torsionMapAlongAlg_surjective_of_card_eq V n₁ hn₁ hn₁_K htors_card
  obtain ⟨b⟩ := WeierstrassCurve.nonempty_basis_torsionBy VK n₁ hn₁_K_nat
  let ζu := (weilPairing VK n₁ hn₁_K_nat (b 0) (b 1)).toMul
  let ζ₀ : K := ((ζu : Kˣ) : K)
  have hζ₀ : IsPrimitiveRoot ζ₀ n₁ :=
    ⟨by simpa [ζ₀] using (mem_rootsOfUnity' n₁ ζu.1).mp ζu.2,
     fun l hl ↦ (ZMod.natCast_eq_zero_iff l n₁).1 <|
       LinearMap.IsAlt.eq_zero_of_smul_apply_basis_eq_zero
         b (isAlt_weilPairingBilin VK n₁ hn₁_K_nat) (separatingLeft_weilPairingBilin VK n₁ hn₁_K_nat) <| by
         rw [weilPairingBilin_apply, Nat.cast_smul_eq_nsmul]
         exact Additive.toMul.injective (by
           rw [toMul_nsmul]; exact Subtype.ext (Units.ext (by simpa [ζ₀] using hl)))⟩
  let σ : K →+* K := (FiniteField.frobeniusAlgHom (ZMod p) K).toRingHom
  have hV_eq : VK.map σ = VK := by
    dsimp [VK]; rw [WeierstrassCurve.map_map]; congr 1
    exact RingHom.ext (FiniteField.frobeniusAlgHom (ZMod p) K).commutes
  have hfix_tors : ∀ T : AddSubgroup.torsionBy VK.toAffine.Point (n₁ : ℤ),
      AddEquiv.torsionByCongr
        (AddEquiv.cast (M := fun U : WeierstrassCurve K ↦ U.toAffine.Point) hV_eq) n₁
        (VK.torsionMapAlong σ n₁ T) = T := fun T ↦ by
    obtain ⟨P, hP⟩ := hsurj_K T
    apply Subtype.ext
    rw [AddEquiv.torsionByCongr_apply_coe, WeierstrassCurve.coe_torsionMapAlong_apply,
      ← congrArg Subtype.val hP]
    dsimp only [torsionMapAlongAlg]
    rcases P.1 with _ | ⟨x₀, y₀, hx₀⟩
    · rw [← WeierstrassCurve.Affine.Point.zero_def, WeierstrassCurve.Affine.Point.mapAlong_zero,
        WeierstrassCurve.Affine.Point.mapAlong_zero, point_cast_zero hV_eq]
    · rw [WeierstrassCurve.Affine.Point.mapAlong_some, WeierstrassCurve.Affine.Point.mapAlong_some,
        point_cast_some hV_eq, WeierstrassCurve.Affine.Point.some.injEq]
      exact ⟨(FiniteField.frobeniusAlgHom (ZMod p) K).commutes x₀,
        (FiniteField.frobeniusAlgHom (ZMod p) K).commutes y₀⟩
  have hweil_eq := weilPairing_torsionMapAlong VK σ n₁ hn₁_K_nat (b 0) (b 1)
  have hweil_cast := weilPairing_torsionByCongr_cast (V₁ := VK.map σ) (V₂ := VK)
    hV_eq n₁ hn₁_K_nat (VK.torsionMapAlong σ n₁ (b 0)) (VK.torsionMapAlong σ n₁ (b 1))
  rw [hfix_tors (b 0), hfix_tors (b 1), hweil_eq] at hweil_cast
  have hζ_fix : σ ζ₀ = ζ₀ := by
    have hmu : restrictRootsOfUnity σ n₁ ζu = ζu := by
      simpa [ζu, toMul_ofMul] using (congrArg Additive.toMul hweil_cast).symm
    simpa [ζ₀, restrictRootsOfUnity_coe_apply] using congrArg (fun u : rootsOfUnity n₁ K ↦ ((u : Kˣ) : K)) hmu
  have hζ_pow_p : ζ₀ ^ p = ζ₀ := by
    have hσ_def : σ ζ₀ = ζ₀ ^ Fintype.card (ZMod p) := rfl
    exact (by rwa [ZMod.card, hζ_fix] at hσ_def : ζ₀ = ζ₀ ^ p).symm
  have hζ_pow_pm1 : ζ₀ ^ (p - 1) = 1 := mul_right_cancel₀ (hζ₀.ne_zero (by omega)) <| by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ p), hζ_pow_p, one_mul]
  have hn₁_dvd_2 : n₁ ∣ 2 := by
    rw [← show (p + 1) - (p - 1) = 2 by omega]
    exact Nat.dvd_sub hn₁_dvd_p1 (hζ₀.dvd_of_pow_eq_one (p - 1) hζ_pow_pm1)
  exact ⟨hcard, by rw [hcard_prod, hexp, Nat.mul_div_left n₁ hn₂]; exact Nat.le_of_dvd (by decide) hn₁_dvd_2⟩

end AbelianStructureAndMod4Eq3

/-! ## 4. CM structure theorem for `p ≡ 1 (mod 4)` (`cmCurve_mod_4_eq_1_structure`) -/

section CMStructureMod4Eq1

private lemma gaussianInt_finrank : Module.finrank ℤ GaussianInt = 2 := by
  let e : GaussianInt ≃ₗ[ℤ] (Fin 2 → ℤ) :=
    { toFun := fun z ↦ ![z.re, z.im]
      invFun := fun v ↦ ⟨v 0, v 1⟩
      left_inv := fun z ↦ by ext <;> simp
      right_inv := fun v ↦ by ext i; fin_cases i <;> simp
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp }
  rw [e.finrank_eq, Module.finrank_fin_fun]

private lemma sum_two_squares_prime_unique {p : ℕ} (hp : p.Prime)
    {a b u v : ℤ} (ha_odd : Odd a) (hb_even : Even b) (hu_odd : Odd u) (_hv_even : Even v)
    (hab : a ^ 2 + b ^ 2 = p) (huv : u ^ 2 + v ^ 2 = p) :
    (u = a ∨ u = -a) ∧ (v = b ∨ v = -b) := by
  have hp_pos : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hdiff : (a * v - b * u) * (a * v + b * u) = p * (a ^ 2 - u ^ 2) := by
    linear_combination a ^ 2 * huv - u ^ 2 * hab
  have hconcl : u ^ 2 = a ^ 2 → (u = a ∨ u = -a) ∧ (v = b ∨ v = -b) := fun hu2 ↦
    ⟨sq_eq_sq_iff_eq_or_eq_neg.mp hu2, sq_eq_sq_iff_eq_or_eq_neg.mp (by linear_combination huv - hab - hu2)⟩
  have hcase : ∀ s : ℤ, s = 1 ∨ s = -1 → (p : ℤ) ∣ a * v - s * (b * u) →
      (u = a ∨ u = -a) ∧ (v = b ∨ v = -b) := fun s hs ⟨k, hk⟩ ↦ by
    have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> ring
    by_cases hk0 : k = 0
    · have hav : a * v = s * (b * u) := sub_eq_zero.mp (by rw [hk0, mul_zero] at hk; exact hk)
      have hu2p : u ^ 2 * (p : ℤ) = a ^ 2 * (p : ℤ) := by
        calc u ^ 2 * (p : ℤ) = u ^ 2 * (a ^ 2 + b ^ 2) := by rw [hab]
          _ = a ^ 2 * u ^ 2 + (s * (b * u)) ^ 2 := by rw [mul_pow, hs2, one_mul]; ring
          _ = a ^ 2 * (u ^ 2 + v ^ 2) := by rw [← hav]; ring
          _ = a ^ 2 * (p : ℤ) := by rw [huv]
      exact hconcl (mul_right_cancel₀ hp_pos.ne' hu2p)
    · exfalso
      have hk2 : 1 ≤ k ^ 2 := by rcases lt_or_gt_of_ne hk0 with h | h <;> nlinarith
      have hcs : (a * v - s * (b * u)) ^ 2 + (a * u + s * (b * v)) ^ 2 = (p : ℤ) ^ 2 := by
        calc (a * v - s * (b * u)) ^ 2 + (a * u + s * (b * v)) ^ 2
            = (a ^ 2 + b ^ 2) * (u ^ 2 + v ^ 2) - (b ^ 2 * u ^ 2 + b ^ 2 * v ^ 2) * (1 - s ^ 2) := by ring
          _ = (p : ℤ) ^ 2 := by rw [hab, huv, hs2]; ring
      have hsq : (p : ℤ) ^ 2 ≤ (a * v - s * (b * u)) ^ 2 := by
        rw [hk, mul_pow]; nlinarith [sq_nonneg (p : ℤ)]
      have h0 : a * u + s * (b * v) = 0 := by nlinarith [sq_nonneg (a * u + s * (b * v))]
      have hev : Even (a * u) := by
        rw [eq_neg_of_add_eq_zero_left h0]
        exact (hb_even.mul_right v |>.mul_left s).neg
      exact Int.not_even_iff_odd.mpr (ha_odd.mul hu_odd) hev
  rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd ⟨a ^ 2 - u ^ 2, hdiff⟩ with hdvd | hdvd
  · exact hcase 1 (Or.inl rfl) (by simpa using hdvd)
  · exact hcase (-1) (Or.inr rfl) (by simpa [sub_eq_add_neg] using hdvd)

private instance cmCurve_twist_isShortNF {R : Type*} [CommRing R] (d : R) :
    (cmCurve.twistCurve d).toAffine.IsShortNF :=
  ⟨cmCurve_twist_toAffine_a₁ d, cmCurve_twist_toAffine_a₂ d, cmCurve_twist_toAffine_a₃ d⟩

private lemma gaussianInt_cm_sqrtd_fixed_T₁_false {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (d : (ZMod p)ˣ) {i : ZMod p} (hi : i ^ 2 = -1) :
    let W := (cmCurve.twistCurve (d : ZMod p)).toAffine
    have h2 := two_ne_zero_zmod hp2
    have hd := d.ne_zero
    have _ : W.IsElliptic := cmCurve_twist_isElliptic h2 hd
    let T₁ := WeierstrassCurve.Affine.Point.some (d : ZMod p) 0 (cmCurve_twist_nonsingular_T₁ h2 hd)
    (WeierstrassCurve.gaussianIntCMAction W (cmCurve_twist_toAffine_a₆ _) i hi Zsqrtd.sqrtd).pointMap T₁ ≠ T₁ := by
  intro W h2 hd _ T₁ hfix
  let f : Hom W W := WeierstrassCurve.gaussianIntCMAction W (cmCurve_twist_toAffine_a₆ _) i hi Zsqrtd.sqrtd
  have hf_sq : f * f = -1 := by
    dsimp only [f]; rw [← map_mul, show Zsqrtd.sqrtd * Zsqrtd.sqrtd = (-1 : GaussianInt) by ext <;> simp,
      map_neg, map_one]
  have hf_ne : f ≠ 0 := fun hf0 ↦ by
    have h1 : (1 : Hom W W) = 0 := neg_eq_zero.mp (by rw [← hf_sq, hf0, zero_mul])
    have hp1 : (1 : Hom W W).pointMap T₁ = T₁ := Hom.id_pointMap T₁
    rw [h1, Hom.zero_pointMap] at hp1
    exact WeierstrassCurve.Affine.Point.some_ne_zero _ hp1.symm
  let φ := Hom.toIsogeny hf_ne
  have hmap_mem := (Hom.pointMap_eq_iff (f := f) (P := T₁) (Q := T₁)).mp hfix
  rw [coe_pointEquivDegreeOnePlace_some, WeierstrassCurve.Affine.Point.equivBaseChangeSelf_some,
    (Hom.ofIsogeny_toIsogeny hf_ne).symm, Hom.tautologicalPoint_ofIsogeny,
    ← WeierstrassCurve.Affine.Point.some_coords (TauCeti.CoordinatePullback.tautologicalPoint_ne_zero _),
    some_sub_baseChange_mem_polePoints_iff] at hmap_mem
  have hx_val := hmap_mem.1
  rw [TauCeti.CoordinatePullback.xCoord_tautologicalPoint, ← AdjoinRoot.mk_C, ← CoordinateRing.mk,
    Hom.toIsogeny_pullback_apply,
    WeierstrassCurve.gaussianIntCMAction_sqrtd_mk_C_X (W := W) (cmCurve_twist_toAffine_a₆ _) hi] at hx_val
  have hT₁_eq : W.Equation (d : ZMod p) 0 := (cmCurve_twist_nonsingular_T₁ h2 hd).1
  let w := TauCeti.Place.ofPrime (ZMod p) W.FunctionField (CoordinateRing.pointPlace hT₁_eq)
  have hsum : w.valuation (algebraMap (ZMod p) W.FunctionField (-2 * (d : ZMod p))) < 1 := by
    have heq : algebraMap (ZMod p) W.FunctionField (-2 * (d : ZMod p)) =
        (-WeierstrassCurve.Affine.genericX W - algebraMap (ZMod p) W.FunctionField (d : ZMod p)) +
        (WeierstrassCurve.Affine.genericX W - algebraMap (ZMod p) W.FunctionField (d : ZMod p)) := by
      rw [map_mul, map_neg, map_ofNat]; ring
    rw [heq]
    exact (w.valuation.map_add_le_max' _ _).trans_lt
      (max_lt hx_val (WeierstrassCurve.Affine.valuation_pointPlace_genericX_sub_lt_one W hT₁_eq))
  rw [Valuation.IsTrivialOn.eq_one (v := w.valuation) (-2 * (d : ZMod p))
    (mul_ne_zero (neg_ne_zero.mpr h2) hd)] at hsum
  exact lt_irrefl 1 hsum

private lemma cmCurve_mod_4_eq_1_exists_ab {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) :
    ∃ a b : ℤ, Odd a ∧ 0 < b ∧ Even b ∧ a ^ 2 + b ^ 2 = p := by
  have _ : Fact p.Prime := ⟨hp⟩
  have hp_two : 2 ≤ p := hp.two_le
  have hp5 : 5 ≤ p := by omega
  obtain ⟨a₀, b₀, hab₀⟩ := Nat.Prime.sq_add_sq (p := p) (by omega)
  have mk : ∀ u v : ℕ, u ^ 2 + v ^ 2 = p → u % 2 = 1 → v % 2 = 0 →
      ∃ a b : ℤ, Odd a ∧ 0 < b ∧ Even b ∧ a ^ 2 + b ^ 2 = p := fun u v huv hu hv ↦ by
    have hv0 : v ≠ 0 := fun hz ↦ by
      rw [hz, zero_pow two_ne_zero, add_zero] at huv
      rcases hp.eq_one_or_self_of_dvd u ⟨u, by rw [← huv, sq]⟩ with h1 | hp_eq
      · rw [h1] at huv; omega
      · rw [hp_eq] at huv; nlinarith only [hp5, huv]
    exact ⟨u, v, Int.odd_iff.mpr (by omega), by exact_mod_cast Nat.pos_of_ne_zero hv0,
      Int.even_iff.mpr (by omega), by exact_mod_cast huv⟩
  have hsq4 (n : ℕ) : (n % 2 = 0 ∧ n ^ 2 % 4 = 0) ∨ (n % 2 = 1 ∧ n ^ 2 % 4 = 1) := by
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact Or.inl ⟨by omega, by rw [show (k + k) ^ 2 = 4 * k ^ 2 by ring]; exact Nat.mul_mod_right _ _⟩
    · exact Or.inr ⟨by omega, by rw [show (2 * k + 1) ^ 2 = 4 * (k ^ 2 + k) + 1 by ring,
        Nat.add_mod, Nat.mul_mod_right, zero_add]⟩
  have h4 := congrArg (· % 4) hab₀
  rcases hsq4 a₀ with ⟨ha2, ha4⟩ | ⟨ha2, ha4⟩ <;>
    rcases hsq4 b₀ with ⟨hb2, hb4⟩ | ⟨hb2, hb4⟩ <;> try omega
  · exact mk b₀ a₀ (by linarith) hb2 ha2
  · exact mk a₀ b₀ hab₀ ha2 hb2

private lemma cmCurve_mod_4_eq_1_frobenius_z {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1)
    (d : (ZMod p)ˣ) [(cmCurve.twistCurve (d : ZMod p)).IsElliptic]
    {a b : ℤ} (ha_odd : Odd a) (hb_even : Even b) (hab_eq : a ^ 2 + b ^ 2 = p) :
    let W := cmCurve.twistCurve (d : ZMod p)
    ∃ (i : ZMod p) (hi : i ^ 2 = -1), ∃ z : GaussianInt,
      WeierstrassCurve.gaussianIntCMAction W.toAffine (cmCurve_twist_toAffine_a₆ _) i hi z =
        Hom.ofIsogeny (frobeniusIsogeny W.toAffine) ∧
      z.im ≠ 0 ∧ z.re ^ 2 + z.im ^ 2 = p ∧
      (Nat.card W.toAffine.Point : ℤ) = p + 1 - 2 * z.re ∧
      (z.re = a ∨ z.re = -a) ∧ (z.im = b ∨ z.im = -b) := by
  classical
  intro W
  have hp_prime : p.Prime := Fact.out
  have hp_two : 2 ≤ p := hp_prime.two_le
  have hp2 : p ≠ 2 := by omega
  have hp5 : 5 ≤ p := by omega
  have h2 := two_ne_zero_zmod hp2
  have hd : (d : ZMod p) ≠ 0 := d.ne_zero
  let G := W.toAffine.Point
  have _ : Finite G := point_finite_of_finite W.toAffine
  let T₀ := cmT₀ h2 hd; let T₁ := cmT₁ h2 hd; let T₂ := cmT₂ h2 hd
  have hT₀₁ : T₀ ≠ T₁ := fun h ↦ hd ((WeierstrassCurve.Affine.Point.some.inj h).1.symm)
  have hT₀₂ : T₀ ≠ T₂ := fun h ↦ neg_ne_zero.mpr hd ((WeierstrassCurve.Affine.Point.some.inj h).1.symm)
  have hT₁₂ : T₁ ≠ T₂ := fun h ↦ mul_ne_zero h2 hd
    (by linear_combination (WeierstrassCurve.Affine.Point.some.inj h).1)
  have hG2_card : Nat.card (AddSubgroup.torsionBy G (2 : ℤ)) = 4 := by
    let φ : Fin 4 → AddSubgroup.torsionBy G (2 : ℤ) := fun k ↦
      ⟨match k with | 0 => 0 | 1 => T₀ | 2 => T₁ | 3 => T₂, by
        rw [mem_addSubgroup_torsionBy_iff, show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, natCast_zsmul,
          cmCurve_twist_twoTorsion_iff h2 hd]
        fin_cases k <;> tauto⟩
    have hbij : Function.Bijective φ := ⟨fun i j hij ↦ by
      have hv := congrArg Subtype.val hij
      dsimp only [φ] at hv
      fin_cases i <;> fin_cases j <;> first
        | rfl
        | exact absurd hv (Ne.symm (WeierstrassCurve.Affine.Point.some_ne_zero _))
        | exact absurd hv (WeierstrassCurve.Affine.Point.some_ne_zero _)
        | exact absurd hv hT₀₁
        | exact absurd hv hT₀₁.symm
        | exact absurd hv hT₀₂
        | exact absurd hv hT₀₂.symm
        | exact absurd hv hT₁₂
        | exact absurd hv hT₁₂.symm,
      by rintro ⟨P, hP⟩
         rw [mem_addSubgroup_torsionBy_iff, show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, natCast_zsmul,
           cmCurve_twist_twoTorsion_iff h2 hd] at hP
         rcases hP with rfl | rfl | rfl | rfl
         · exact ⟨0, rfl⟩
         · exact ⟨1, rfl⟩
         · exact ⟨2, rfl⟩
         · exact ⟨3, rfl⟩⟩
    rw [Nat.card_congr (Equiv.ofBijective φ hbij).symm, Nat.card_fin]
  have h4_dvd_G : 4 ∣ Nat.card G :=
    hG2_card ▸ AddSubgroup.card_addSubgroup_dvd_card (AddSubgroup.torsionBy G (2 : ℤ))
  have htrace_ne0 : W.frobeniusTrace ≠ 0 := fun h0 ↦ by
    have htr := W.frobeniusTrace_eq_card_point (F := ZMod p)
    rw [Nat.card_zmod, h0] at htr
    have hcard_eq : Nat.card G = p + 1 := by exact_mod_cast (by linarith only [htr] : (Nat.card G : ℤ) = p + 1)
    rw [hcard_eq] at h4_dvd_G; omega
  have htr_sq := W.frobeniusTrace_sq_le_four_mul_card
  rw [Nat.card_zmod] at htr_sq
  have hpZ5 : (5 : ℤ) ≤ p := by exact_mod_cast hp5
  have hnot_dvd : ¬ (p : ℤ) ∣ W.frobeniusTrace := fun ⟨k, hk⟩ ↦ by
    have hk0 : k ≠ 0 := fun h0 ↦ htrace_ne0 (by rw [hk, h0, mul_zero])
    have hk2 : 1 ≤ k ^ 2 := by rcases lt_or_gt_of_ne hk0 with h | h <;> nlinarith only [h]
    rw [hk, mul_pow] at htr_sq; nlinarith only [htr_sq, hk2, hpZ5]
  have hOrd : W.IsOrdinary p := (W.isOrdinary_iff_not_dvd_frobeniusTrace (p := p)).mpr hnot_dvd
  obtain ⟨i, hi_sq⟩ : ∃ i : ZMod p, i ^ 2 = -1 := by
    obtain ⟨i, hi⟩ := (ZMod.exists_sq_eq_neg_one_iff (p := p)).mpr (by omega)
    exact ⟨i, by rw [sq, ← hi]⟩
  let ι := WeierstrassCurve.gaussianIntCMAction W.toAffine (cmCurve_twist_toAffine_a₆ _) i hi_sq
  obtain ⟨z, hz⟩ := ι.surjective_of_isOrdinary hOrd gaussianInt_finrank
    (Hom.ofIsogeny (frobeniusIsogeny W.toAffine))
  have hchar_hom : (Hom.ofIsogeny (frobeniusIsogeny W.toAffine)) ^ 2 -
      W.frobeniusTrace • (Hom.ofIsogeny (frobeniusIsogeny W.toAffine)) +
      ((p : ℤ) : Hom W.toAffine W.toAffine) = 0 := by
    have hc := ofIsogeny_frobeniusIsogeny_comp_ofIsogeny_frobeniusIsogeny W.toAffine
    rw [Nat.card_zmod] at hc; rw [sq, Hom.mul_def, hc]; simp
  have hchar_z : z ^ 2 - (W.frobeniusTrace : ℤ) * z + (p : ℤ) = 0 := ι.injective' <| by
    rw [map_zero, map_add, map_sub, map_pow, map_mul, show ι.toRingHom z = ι z from rfl, hz,
      map_intCast, map_intCast]
    simpa [zsmul_eq_mul] using hchar_hom
  have him : z.im ≠ 0 := fun him0 ↦ by
    have hre : z.re ^ 2 - W.frobeniusTrace * z.re + (p : ℤ) = 0 := by
      have hchar_z' := hchar_z; rw [sq] at hchar_z'
      simpa [him0, sq] using congrArg Zsqrtd.re hchar_z'
    have hlt : W.frobeniusTrace ^ 2 < 4 * (p : ℤ) := by
      by_contra hge
      have heq : W.frobeniusTrace ^ 2 = 4 * (p : ℤ) := by linarith only [htr_sq, hge]
      have h2dvd : (2 : ℤ) ∣ W.frobeniusTrace :=
        (Int.Prime.dvd_mul' (by decide) ⟨2 * p, by linear_combination heq⟩).elim id id
      rcases h2dvd with ⟨t, ht⟩
      have hp_t : (p : ℤ) = t ^ 2 := mul_left_cancel₀ (by decide)
        (by linear_combination -heq + ht * (W.frobeniusTrace + 2 * t) : 4 * (p : ℤ) = 4 * t ^ 2)
      rw [← Int.natAbs_sq t] at hp_t
      have hp_t' : p = t.natAbs ^ 2 := Int.ofNat.inj hp_t
      rcases hp_prime.eq_one_or_self_of_dvd t.natAbs ⟨t.natAbs, by rw [hp_t', sq]⟩ with h1 | hp_t''
      · rw [h1] at hp_t'; omega
      · rw [hp_t''] at hp_t'; nlinarith only [hp5, hp_t']
    nlinarith only [hlt, sq_nonneg (2 * z.re - W.frobeniusTrace),
      (by linear_combination 4 * hre : (2 * z.re - W.frobeniusTrace) ^ 2 + (4 * (p : ℤ) - W.frobeniusTrace ^ 2) = 0)]
  have ha_eq : W.frobeniusTrace = 2 * z.re := by
    have hchar_z' := hchar_z; rw [sq] at hchar_z'
    have him_eq := congrArg Zsqrtd.im hchar_z'
    simp only [Zsqrtd.im_add, Zsqrtd.im_sub, Zsqrtd.im_mul, Zsqrtd.im_intCast, Zsqrtd.re_intCast,
      Zsqrtd.im_zero, zero_mul, add_zero] at him_eq
    linarith only [(mul_eq_zero.mp (by linear_combination him_eq : z.im * (2 * z.re - W.frobeniusTrace) = 0)).resolve_left him]
  have hz_sq : z.re ^ 2 + z.im ^ 2 = p := by
    have hchar_z' := hchar_z; rw [sq] at hchar_z'
    have hre_eq := congrArg Zsqrtd.re hchar_z'
    simp only [Zsqrtd.re_add, Zsqrtd.re_sub, Zsqrtd.re_mul, Zsqrtd.re_intCast, Zsqrtd.im_intCast,
      Zsqrtd.re_zero] at hre_eq
    rw [ha_eq] at hre_eq; linear_combination -hre_eq
  have hG_formula : (Nat.card G : ℤ) = p + 1 - 2 * z.re := by
    have htr := W.frobeniusTrace_eq_card_point (F := ZMod p)
    rw [Nat.card_zmod, ha_eq] at htr; linarith only [htr]
  have hzre_odd : Odd z.re := Int.odd_iff.mpr <| by
    have h4G : (4 : ℤ) ∣ p + 1 - 2 * z.re := hG_formula ▸ Int.natCast_dvd_natCast.mpr h4_dvd_G
    omega
  have hzim_even : Even z.im := (Int.even_pow (n := 2) |>.mp <| Int.even_iff.mpr <| by
    have hre_mod := Int.odd_iff.mp (hzre_odd.pow (n := 2))
    have hp_odd : (p : ℤ) % 2 = 1 := Int.odd_iff.mp (by exact_mod_cast hp_prime.odd_of_ne_two hp2)
    have hsq_mod : (z.re ^ 2 + z.im ^ 2) % 2 = (p : ℤ) % 2 := congrArg (· % 2) hz_sq
    omega).1
  obtain ⟨hzu, hzv⟩ := sum_two_squares_prime_unique hp_prime ha_odd hb_even hzre_odd hzim_even hab_eq hz_sq
  exact ⟨i, hi_sq, z, hz, him, hz_sq, hG_formula, hzu, hzv⟩

open scoped Classical in
private lemma frob_fixed_of_sub_one_pointMap_eq_zero {p : ℕ} [Fact p.Prime]
    (W : WeierstrassCurve (ZMod p)) [W.IsElliptic]
    (P : (W.map (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)))).toAffine.Point)
    (h0 : (Hom.ofIsogeny ((frobeniusIsogeny W.toAffine).map (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)))) - 1).pointMap P = 0) :
    ∃ Q₀ : W.toAffine.Point,
      Q₀.mapAlong (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))) (algebraMap (ZMod p) _).injective = P := by
  let K := AlgebraicClosure (ZMod p)
  let P_bc : (W⁄K).toAffine.Point := P
  have hfrob_P : WeierstrassCurve.Affine.Point.map (FiniteField.frobeniusAlgHom (ZMod p) K) P_bc = P := by
    have hsub0 : (Hom.ofIsogeny (baseChangeFrobenius K W.toAffine) - 1).pointMap P_bc = 0 := by
      rw [TauCeti.Isogeny.baseChangeFrobenius_def]; exact h0
    rw [Hom.sub_pointMap, Hom.one_def, Hom.id_pointMap, Hom.pointMap_ofIsogeny_baseChangeFrobenius] at hsub0
    exact sub_eq_zero.mp hsub0
  obtain ⟨Q, hQ⟩ := (WeierstrassCurve.Affine.Point.map_frobeniusAlgHom_eq_self_iff_mem_range_baseChange
    W P_bc).mp hfrob_P
  obtain ⟨Q₀, hQ₀⟩ := exists_mapAlong_eq_baseChange (K := K) W.toAffine Q
  exact ⟨Q₀, hQ₀.trans hQ⟩

open scoped Classical in
private lemma exists_ne_zero_torsionBy_of_card_eq_sq {p ℓ : ℕ} [Fact p.Prime] (hℓ : 2 ≤ ℓ)
    (WK : WeierstrassCurve (AlgebraicClosure (ZMod p))) [WK.IsElliptic]
    (hℓ_K : ((ℓ : ℤ) : AlgebraicClosure (ZMod p)) ≠ 0) :
    ∃ P : AddSubgroup.torsionBy WK.toAffine.Point (ℓ : ℤ), P ≠ 0 := by
  have hcard_ℓ : Nat.card (AddSubgroup.torsionBy WK.toAffine.Point (ℓ : ℤ)) = ℓ ^ 2 := by
    simpa using WK.natCard_torsionBy hℓ_K
  have _ : Finite (AddSubgroup.torsionBy WK.toAffine.Point (ℓ : ℤ)) :=
    Nat.finite_of_card_ne_zero (by rw [hcard_ℓ]; exact pow_ne_zero 2 (by omega))
  by_contra hall; push Not at hall
  have hsub : Subsingleton (AddSubgroup.torsionBy WK.toAffine.Point (ℓ : ℤ)) :=
    ⟨fun a b ↦ by rw [hall a, hall b]⟩
  have hle1 : Nat.card (AddSubgroup.torsionBy WK.toAffine.Point (ℓ : ℤ)) ≤ 1 := by
    let _ := Fintype.ofFinite (AddSubgroup.torsionBy WK.toAffine.Point (ℓ : ℤ))
    rw [Nat.card_eq_fintype_card]; exact Fintype.card_le_one_iff_subsingleton.mpr hsub
  nlinarith only [hcard_ℓ, hle1, hℓ]

private lemma cmCurve_mod_4_eq_1_gcd_eq_n1 {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    (d : (ZMod p)ˣ) [(cmCurve.twistCurve (d : ZMod p)).IsElliptic]
    {i : ZMod p} {hi : i ^ 2 = -1} {z : GaussianInt}
    (hz : WeierstrassCurve.gaussianIntCMAction (cmCurve.twistCurve (d : ZMod p)).toAffine
        (cmCurve_twist_toAffine_a₆ _) i hi z =
      Hom.ofIsogeny (frobeniusIsogeny (cmCurve.twistCurve (d : ZMod p)).toAffine))
    (him : z.im ≠ 0) (hz_sq : z.re ^ 2 + z.im ^ 2 = p)
    (hG_formula : (Nat.card (cmCurve.twistCurve (d : ZMod p)).toAffine.Point : ℤ) = p + 1 - 2 * z.re)
    {n₁ n₂ : ℕ} (hn₁_pos : 0 < n₁) (hn12 : n₁ ∣ n₂)
    (eG : (cmCurve.twistCurve (d : ZMod p)).toAffine.Point ≃+ ZMod n₁ × ZMod n₂) :
    n₁ = Int.gcd (z.re - 1) z.im := by
  classical
  have hp_prime : p.Prime := Fact.out
  have hp2 : p ≠ 2 := by omega
  have h2 := two_ne_zero_zmod hp2
  have hd : (d : ZMod p) ≠ 0 := d.ne_zero
  let W := cmCurve.twistCurve (d : ZMod p)
  let G := W.toAffine.Point
  have _ : Finite G := point_finite_of_finite W.toAffine
  let ι := WeierstrassCurve.gaussianIntCMAction W.toAffine (cmCurve_twist_toAffine_a₆ _) i hi
  have hcard_prod : Nat.card G = n₁ * n₂ := by
    rw [Nat.card_congr eG.toEquiv, Nat.card_prod, Nat.card_zmod, Nat.card_zmod]
  have hn₂_pos : 0 < n₂ := Nat.pos_of_ne_zero fun h0 ↦ by
    have hzero : Nat.card G = 0 := by rw [hcard_prod, h0, mul_zero]
    have hpos : 0 < Nat.card G := Nat.card_pos; omega
  have hG_lt_p2 : Nat.card G < p ^ 2 := elliptic_zmod_card_lt_sq (by omega) W
  let m : ℕ := Int.gcd (z.re - 1) z.im
  have hm_pos : 0 < m := Int.gcd_pos_iff.mpr (Or.inr him)
  let K := AlgebraicClosure (ZMod p)
  let WK := W.map (algebraMap (ZMod p) K)
  have hW_K : WK.IsElliptic := isElliptic_map W _
  have hfrob_sub_one : ∀ {k : ℕ} {w' : GaussianInt}, z - 1 = (k : GaussianInt) * w' →
      Hom.ofIsogeny ((frobeniusIsogeny W.toAffine).map (algebraMap (ZMod p) K)) - 1 =
        (k : ℤ) • ((ι w').map (algebraMap (ZMod p) K)) := fun {k w'} hzw' ↦ by
    have h1 : Hom.ofIsogeny (frobeniusIsogeny W.toAffine) - 1 = (k : ℤ) • ι w' := by
      calc Hom.ofIsogeny (frobeniusIsogeny W.toAffine) - 1 = ι (z - 1) := by rw [map_sub, hz, map_one]
        _ = ι ((k : ℤ) • w') := by rw [hzw', zsmul_eq_mul, Int.cast_natCast]
        _ = (k : ℤ) • ι w' := map_zsmul ι _ _
    have h2' := congrArg (fun h : Hom W.toAffine W.toAffine ↦ h.map (algebraMap (ZMod p) K)) h1
    rwa [Hom.map_sub, Hom.ofIsogeny_map, Hom.map_one, Hom.map_zsmul] at h2'
  have hm_dvd_n₁ : m ∣ n₁ := by
    rcases Int.gcd_dvd_left (z.re - 1) z.im with ⟨q₁, hq₁⟩
    rcases Int.gcd_dvd_right (z.re - 1) z.im with ⟨q₂, hq₂⟩
    let w : GaussianInt := ⟨q₁, q₂⟩
    have hzw : z - 1 = (m : GaussianInt) * w := by
      have hcoe : ((m : ℕ) : GaussianInt) = ⟨(m : ℤ), 0⟩ := rfl
      rw [hcoe]
      apply Zsqrtd.ext
      · simp only [Zsqrtd.re_sub, Zsqrtd.re_one, Zsqrtd.re_mul]; linarith [hq₁]
      · simp only [Zsqrtd.im_sub, Zsqrtd.im_one, Zsqrtd.im_mul]; linarith [hq₂]
    have hm_sq_dvd : m ^ 2 ∣ Nat.card G := by
      have hG_norm : (Nat.card G : ℤ) = (z.re - 1) ^ 2 + z.im ^ 2 := by
        linear_combination hG_formula - hz_sq
      have hdiv_sq : (m : ℤ) ^ 2 ∣ (z.re - 1) ^ 2 + z.im ^ 2 :=
        ⟨q₁ ^ 2 + q₂ ^ 2, by
          have h1 : z.re - 1 = (m : ℤ) * q₁ := hq₁
          have h2 : z.im = (m : ℤ) * q₂ := hq₂
          rw [h1, h2]; ring⟩
      rw [← hG_norm] at hdiv_sq
      exact_mod_cast hdiv_sq
    have hm_lt_p : m < p := by
      have hm2_lt : m ^ 2 < p ^ 2 := (Nat.le_of_dvd Nat.card_pos hm_sq_dvd).trans_lt hG_lt_p2
      by_contra hle; push Not at hle; have := Nat.pow_le_pow_left hle 2; omega
    have hm_K := natCast_algClosure_ne_zero_of_lt hm_pos hm_lt_p
    have hG_m_card : Nat.card (AddSubgroup.torsionBy G (m : ℤ)) = m ^ 2 := by
      have hsurj : Function.Surjective (torsionMapAlongAlg W m) := by
        rintro ⟨P, hP⟩
        have hmP : (m : ℤ) • P = 0 := mem_addSubgroup_torsionBy_iff.mp hP
        have hfrob_eq := hfrob_sub_one hzw
        obtain ⟨Q₀, hQ₀P⟩ := frob_fixed_of_sub_one_pointMap_eq_zero W P <| by
          rw [hfrob_eq, Hom.zsmul_pointMap, ← Hom.pointMap_zsmul, hmP, Hom.pointMap_zero]
        refine ⟨⟨Q₀, mem_addSubgroup_torsionBy_iff.2 ?_⟩, Subtype.ext hQ₀P⟩
        exact WeierstrassCurve.Affine.Point.mapAlong_injective _ (algebraMap (ZMod p) K).injective <| by
          rw [WeierstrassCurve.Affine.Point.mapAlong_zsmul, hQ₀P, hmP, WeierstrassCurve.Affine.Point.mapAlong_zero]
      rw [Nat.card_congr (Equiv.ofBijective _ ⟨torsionMapAlongAlg_injective W m, hsurj⟩)]
      simpa using WK.natCard_torsionBy hm_K
    have hprod_gcd : m.gcd n₁ * m.gcd n₂ = m ^ 2 := by
      rw [← natCard_torsionBy_zmod_prod hn₁_pos hn₂_pos hm_pos,
        ← Nat.card_congr (AddEquiv.torsionByCongr eG (m : ℤ)).toEquiv, hG_m_card]
    have hg1 : m.gcd n₁ ≤ m := Nat.gcd_le_left n₁ hm_pos
    have hg2 : m.gcd n₂ ≤ m := Nat.gcd_le_left n₂ hm_pos
    exact (by nlinarith only [hprod_gcd, hg1, hg2, hm_pos] : m.gcd n₁ = m) ▸ Nat.gcd_dvd_right m n₁
  have hn₁_dvd_m : n₁ ∣ m := by
    by_contra hndvd
    obtain ⟨ℓ, hℓ_gt⟩ : ∃ ℓ : ℕ, m.factorization ℓ < n₁.factorization ℓ := by
      by_contra hle; push Not at hle
      exact hndvd ((Nat.factorization_le_iff_dvd hn₁_pos.ne' hm_pos.ne').mp hle)
    have hℓ_prime : ℓ.Prime := by
      by_contra hnp; simp [Nat.factorization_eq_zero_of_not_prime _ hnp] at hℓ_gt
    let a_exp := m.factorization ℓ
    have hle_n₁ : ℓ ^ (a_exp + 1) ∣ n₁ := (hℓ_prime.pow_dvd_iff_le_factorization hn₁_pos.ne').mpr (by omega)
    have ha_dvd_m : ℓ ^ a_exp ∣ m := Nat.ordProj_dvd m ℓ
    have ha1_ndvd_m : ¬ ℓ ^ (a_exp + 1) ∣ m := fun hdvd ↦ by
      have := (hℓ_prime.pow_dvd_iff_le_factorization hm_pos.ne').mp hdvd; omega
    have hn₁_lt_p : n₁ < p := by
      have hn1_sq : n₁ ^ 2 ≤ Nat.card G := by
        rw [hcard_prod, sq]; exact Nat.mul_le_mul_left n₁ (Nat.le_of_dvd hn₂_pos hn12)
      by_contra hle; push Not at hle; have := Nat.pow_le_pow_left hle 2; omega
    have hpow_K := natCast_algClosure_ne_zero_of_lt (pow_pos hℓ_prime.pos _)
      ((Nat.le_of_dvd hn₁_pos hle_n₁).trans_lt hn₁_lt_p)
    have hℓ_K : ((ℓ : ℤ) : K) ≠ 0 := fun h0 ↦ hpow_K <| by
      simp only [Int.cast_natCast] at h0; push_cast; rw [h0, zero_pow (Nat.succ_ne_zero _)]
    have hℓa_K : (((ℓ ^ a_exp : ℕ) : ℤ) : K) ≠ 0 := fun h0 ↦ hpow_K <| by
      rw [Int.cast_natCast, pow_succ, Nat.cast_mul, ← Int.cast_natCast (ℓ ^ a_exp), h0, zero_mul]
    have hG_pow_card : Nat.card (AddSubgroup.torsionBy G ((ℓ ^ (a_exp + 1) : ℕ) : ℤ)) = (ℓ ^ (a_exp + 1)) ^ 2 := by
      rw [Nat.card_congr (AddEquiv.torsionByCongr eG _).toEquiv,
        natCard_torsionBy_zmod_prod hn₁_pos hn₂_pos (pow_pos hℓ_prime.pos _),
        Nat.gcd_eq_left hle_n₁, Nat.gcd_eq_left (hle_n₁.trans hn12), sq]
    have hsurj_pow := torsionMapAlongAlg_surjective_of_card_eq W (ℓ ^ (a_exp + 1))
      (pow_pos hℓ_prime.pos _) (by simpa using hpow_K) hG_pow_card
    rcases (Int.natCast_dvd.mpr ha_dvd_m).trans (Int.gcd_dvd_left _ _) with ⟨r₀, hr₀⟩
    rcases (Int.natCast_dvd.mpr ha_dvd_m).trans (Int.gcd_dvd_right _ _) with ⟨v₀, hv₀⟩
    have hnot_both : ¬ (((ℓ : ℤ) ∣ r₀) ∧ ((ℓ : ℤ) ∣ v₀)) := by
      rintro ⟨⟨r₁, hr₁⟩, ⟨v₁, hv₁⟩⟩
      exact ha1_ndvd_m <| Int.dvd_gcd ⟨r₁, by rw [hr₀, hr₁]; push_cast; rw [pow_succ]; ring⟩
        ⟨v₁, by rw [hv₀, hv₁]; push_cast; rw [pow_succ]; ring⟩
    let w₀ : GaussianInt := ⟨r₀, v₀⟩
    have hzw₀ : z - 1 = ((ℓ ^ a_exp : ℕ) : GaussianInt) * w₀ := by
      have hcoe : ((ℓ ^ a_exp : ℕ) : GaussianInt) = ⟨(ℓ ^ a_exp : ℕ), 0⟩ := rfl
      ext <;> simp [hcoe, w₀, hr₀, hv₀, mul_comm]
    have hw₀_kills : ∀ P ∈ AddSubgroup.torsionBy WK.toAffine.Point (ℓ : ℤ),
        ((ι w₀).map (algebraMap (ZMod p) K)).pointMap P = 0 := fun P hP ↦ by
      have hℓP : (ℓ : ℤ) • P = 0 := mem_addSubgroup_torsionBy_iff.mp hP
      obtain ⟨Q, hQ⟩ := WeierstrassCurve.Affine.zsmul_surjective WK.toAffine hℓa_K P
      dsimp only at hQ
      have hQ_tor : Q ∈ AddSubgroup.torsionBy WK.toAffine.Point ((ℓ ^ (a_exp + 1) : ℕ) : ℤ) := by
        rw [mem_addSubgroup_torsionBy_iff, show ((ℓ ^ (a_exp + 1) : ℕ) : ℤ) = (ℓ : ℤ) * ((ℓ ^ a_exp : ℕ) : ℤ) by
          push_cast; rw [pow_succ'], mul_zsmul, hQ, hℓP]
      obtain ⟨Q₀, hQ₀⟩ := hsurj_pow ⟨Q, hQ_tor⟩
      have hfrob_Q : (Hom.ofIsogeny ((frobeniusIsogeny W.toAffine).map (algebraMap (ZMod p) K)) - 1).pointMap Q = 0 := by
        let Q_bc : (W⁄K).toAffine.Point := Q
        have hfrob_base : (Hom.ofIsogeny (baseChangeFrobenius K W.toAffine) - 1).pointMap Q_bc = 0 := by
          rw [Hom.sub_pointMap, Hom.one_def, Hom.id_pointMap, Hom.pointMap_ofIsogeny_baseChangeFrobenius]
          have hmem : ∃ R : (W⁄(ZMod p)).Point, WeierstrassCurve.Affine.Point.baseChange (ZMod p) K R = Q_bc :=
            ⟨WeierstrassCurve.Affine.Point.equivBaseChangeSelf W.toAffine Q₀.1,
              ((congrArg Subtype.val hQ₀).symm.trans (mapAlong_eq_baseChange_equivBaseChangeSelf W.toAffine Q₀.1)).symm⟩
          rw [(WeierstrassCurve.Affine.Point.map_frobeniusAlgHom_eq_self_iff_mem_range_baseChange W Q_bc).mpr hmem, sub_self]
        rw [← TauCeti.Isogeny.baseChangeFrobenius_def]
        exact hfrob_base
      have hident := hfrob_sub_one hzw₀
      rw [hident, Hom.zsmul_pointMap, ← Hom.pointMap_zsmul, hQ] at hfrob_Q; exact hfrob_Q
    let f_i := (ι Zsqrtd.sqrtd).map (algebraMap (ZMod p) K)
    have hw₀_decomp_fn : (ι w₀).map (algebraMap (ZMod p) K) = r₀ • 1 + v₀ • f_i := by
      have hw : w₀ = r₀ • (1 : GaussianInt) + v₀ • Zsqrtd.sqrtd := by ext <;> simp [w₀, zsmul_eq_mul]
      have h1 := congrArg ι hw; rw [map_add, map_zsmul, map_zsmul, map_one] at h1
      have h2' := congrArg (fun h : Hom W.toAffine W.toAffine ↦ h.map (algebraMap (ZMod p) K)) h1
      rw [Hom.map_add, Hom.map_zsmul, Hom.map_zsmul, Hom.map_one] at h2'
      exact h2'
    have hw₀_kills' : ∀ P ∈ AddSubgroup.torsionBy WK.toAffine.Point (ℓ : ℤ),
        r₀ • P + v₀ • f_i.pointMap P = 0 := fun P hP ↦ by
      have hk := hw₀_kills P hP
      rwa [hw₀_decomp_fn, Hom.add_pointMap, Hom.zsmul_pointMap, Hom.zsmul_pointMap,
        Hom.one_def, Hom.id_pointMap] at hk
    have hf_i_sq : f_i.comp f_i = -1 := by
      have h1 : ι Zsqrtd.sqrtd * ι Zsqrtd.sqrtd = -1 := by
        rw [← map_mul, show Zsqrtd.sqrtd * Zsqrtd.sqrtd = (-1 : GaussianInt) by ext <;> simp, map_neg, map_one]
      simpa [Hom.mul_def, Hom.comp_map, Hom.map_neg, Hom.map_one, f_i] using
        congrArg (fun h : Hom W.toAffine W.toAffine ↦ h.map (algebraMap (ZMod p) K)) h1
    by_cases hℓ_dvd_v₀ : (ℓ : ℤ) ∣ v₀
    · have hℓ_ndvd_r₀ : ¬ (ℓ : ℤ) ∣ r₀ := fun hr ↦ hnot_both ⟨hr, hℓ_dvd_v₀⟩
      obtain ⟨P, hP_ne0⟩ := exists_ne_zero_torsionBy_of_card_eq_sq hℓ_prime.two_le WK hℓ_K
      have hℓP : (ℓ : ℤ) • P.1 = 0 := mem_addSubgroup_torsionBy_iff.mp P.2
      have hrP : r₀ • P.1 = 0 := by
        have hk := hw₀_kills' P.1 P.2
        rcases hℓ_dvd_v₀ with ⟨v₁, hv₁⟩
        have hvP : v₀ • f_i.pointMap P.1 = 0 := by
          rw [hv₁, mul_comm, mul_zsmul, ← Hom.pointMap_zsmul, hℓP, Hom.pointMap_zero, zsmul_zero]
        simpa [hvP] using hk
      have hord_eq_ℓ : addOrderOf P.1 = ℓ :=
        (hℓ_prime.eq_one_or_self_of_dvd _ (addOrderOf_dvd_of_nsmul_eq_zero (by rwa [← natCast_zsmul]))).resolve_left
          (fun h1 ↦ hP_ne0 (Subtype.ext (AddMonoid.addOrderOf_eq_one_iff.mp h1)))
      have hns_r : r₀.natAbs • P.1 = 0 := by
        rw [← natCast_zsmul]
        rcases Int.natAbs_eq r₀ with hpos | hneg
        · rw [← hpos, hrP]
        · rw [show (r₀.natAbs : ℤ) = -r₀ by linarith only [hneg], neg_zsmul, hrP, neg_zero]
      obtain ⟨k, hk⟩ := hord_eq_ℓ ▸ addOrderOf_dvd_iff_nsmul_eq_zero.mpr hns_r
      rcases Int.natAbs_eq r₀ with hpos | hneg
      · exact hℓ_ndvd_r₀ ⟨(k : ℤ), by rw [hpos, hk, Nat.cast_mul]⟩
      · exact hℓ_ndvd_r₀ ⟨-(k : ℤ), by rw [hneg, hk, Nat.cast_mul]; ring⟩
    · by_cases hℓ2 : ℓ = 2
      · subst hℓ2
        have hv₀_odd : Odd v₀ := Int.not_even_iff_odd.mp (mt even_iff_two_dvd.mp hℓ_dvd_v₀)
        by_cases hr₀_even : (2 : ℤ) ∣ r₀
        · obtain ⟨P, hP_ne0⟩ := exists_ne_zero_torsionBy_of_card_eq_sq (le_refl 2) WK hℓ_K
          have h2P : (2 : ℤ) • P.1 = 0 := mem_addSubgroup_torsionBy_iff.mp P.2
          have hfP0 : f_i.pointMap P.1 = 0 := by
            have hk := hw₀_kills' P.1 P.2
            rcases hr₀_even with ⟨r₁, hr₁⟩
            have hrP : r₀ • P.1 = 0 := by rw [hr₁, mul_comm, mul_zsmul, h2P, zsmul_zero]
            rcases hv₀_odd with ⟨v₁, hv₁⟩
            have h2fP : (2 : ℤ) • f_i.pointMap P.1 = 0 := by rw [← Hom.pointMap_zsmul, h2P, Hom.pointMap_zero]
            have hvP : v₀ • f_i.pointMap P.1 = f_i.pointMap P.1 := by
              rw [hv₁, add_zsmul, one_zsmul, mul_comm 2 v₁, mul_zsmul, h2fP, zsmul_zero, zero_add]
            simpa [hrP, hvP] using hk
          have hnegP : -P.1 = 0 := by
            have h1 : (-1 : Hom WK.toAffine WK.toAffine).pointMap P.1 = (f_i.comp f_i).pointMap P.1 := by rw [hf_i_sq]
            rw [Hom.neg_pointMap, Hom.one_def, Hom.id_pointMap, Hom.comp_pointMap, hfP0, Hom.pointMap_zero] at h1
            exact h1
          exact hP_ne0 (Subtype.ext (neg_eq_zero.mp hnegP))
        · have hr₀_odd : Odd r₀ := Int.not_even_iff_odd.mp (mt even_iff_two_dvd.mp hr₀_even)
          let T₁_pt := cmT₁ h2 hd
          let T₁_K := T₁_pt.mapAlong (algebraMap (ZMod p) K) (algebraMap (ZMod p) K).injective
          have hT₁_tor : T₁_K ∈ AddSubgroup.torsionBy WK.toAffine.Point (2 : ℤ) := by
            rw [mem_addSubgroup_torsionBy_iff, ← WeierstrassCurve.Affine.Point.mapAlong_zsmul]
            have h2T₁ : (2 : ℤ) • T₁_pt = 0 := by
              rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, natCast_zsmul, cmCurve_twist_twoTorsion_iff h2 hd]; tauto
            rw [h2T₁, WeierstrassCurve.Affine.Point.mapAlong_zero]
          have hk := hw₀_kills' T₁_K hT₁_tor
          have h2T₁K : (2 : ℤ) • T₁_K = 0 := mem_addSubgroup_torsionBy_iff.mp hT₁_tor
          have h2fT₁K : (2 : ℤ) • f_i.pointMap T₁_K = 0 := by rw [← Hom.pointMap_zsmul, h2T₁K, Hom.pointMap_zero]
          rcases hr₀_odd with ⟨r₁, hr₁⟩; rcases hv₀_odd with ⟨v₁, hv₁⟩
          have hr_eq : r₀ • T₁_K = T₁_K := by
            rw [hr₁, add_zsmul, one_zsmul, mul_comm 2 r₁, mul_zsmul, h2T₁K, zsmul_zero, zero_add]
          have hv_eq : v₀ • f_i.pointMap T₁_K = f_i.pointMap T₁_K := by
            rw [hv₁, add_zsmul, one_zsmul, mul_comm 2 v₁, mul_zsmul, h2fT₁K, zsmul_zero, zero_add]
          rw [show r₀ • T₁_K + v₀ • f_i.pointMap T₁_K = T₁_K + f_i.pointMap T₁_K from by rw [hr_eq, hv_eq],
            add_eq_zero_iff_eq_neg] at hk
          have hneg_eq : -T₁_K = T₁_K := by
            rw [← zero_add (-T₁_K), ← h2T₁K, show (2 : ℤ) = 1 + 1 by rfl, add_zsmul, one_zsmul]; abel
          have hfix_K : f_i.pointMap T₁_K = T₁_K := by rw [← neg_neg (f_i.pointMap T₁_K), ← hk, hneg_eq]
          exact gaussianInt_cm_sqrtd_fixed_T₁_false hp2 d hi <|
            WeierstrassCurve.Affine.Point.mapAlong_injective _ (algebraMap (ZMod p) K).injective <| by
              rw [← Hom.pointMap_map (ι Zsqrtd.sqrtd) (algebraMap (ZMod p) K) T₁_pt]; exact hfix_K
      · have _ : Fact ℓ.Prime := ⟨hℓ_prime⟩
        have hℓ_K_nat : (ℓ : K) ≠ 0 := by simpa using hℓ_K
        let T : AddSubgroup.torsionBy WK.toAffine.Point (ℓ : ℤ) →ₗ[ZMod ℓ]
            AddSubgroup.torsionBy WK.toAffine.Point (ℓ : ℤ) := f_i.torsionLinearMap ℓ
        have hT_eq_smul : (v₀ : ZMod ℓ) • T = (-r₀ : ZMod ℓ) • LinearMap.id := by
          ext P
          have hP := hw₀_kills' P.1 P.2
          have hP_sub : v₀ • f_i.pointMap P.1 = (-r₀) • P.1 := by rw [neg_zsmul]; exact eq_neg_of_add_eq_zero_right hP
          rw [LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.id_apply]
          change ((v₀ : ZMod ℓ) • T P).1 = ((-(r₀ : ZMod ℓ)) • P).1
          rw [neg_smul, Int.cast_smul_eq_zsmul (ZMod ℓ) v₀ (T P)]
          change v₀ • (T P).1 = -((r₀ : ZMod ℓ) • P).1
          rw [Int.cast_smul_eq_zsmul (ZMod ℓ) r₀ P, Hom.torsionLinearMap_apply, hP_sub, neg_zsmul]; simp
        let c : ZMod ℓ := (-r₀ : ZMod ℓ) / (v₀ : ZMod ℓ)
        have hT_c : T = c • LinearMap.id := by
          have hv0_ne : (v₀ : ZMod ℓ) ≠ 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd v₀ ℓ).not.mpr hℓ_dvd_v₀
          calc T = (v₀ : ZMod ℓ)⁻¹ • ((v₀ : ZMod ℓ) • T) := by rw [smul_smul, inv_mul_cancel₀ hv0_ne, one_smul]
            _ = c • LinearMap.id := by rw [hT_eq_smul, smul_smul, ← div_eq_inv_mul]
        obtain ⟨P, hP_ne0⟩ := exists_ne_zero_torsionBy_of_card_eq_sq hℓ_prime.two_le WK hℓ_K
        have hTT : T (T P) = (-1 : ZMod ℓ) • P := Subtype.ext <| by
          rw [Hom.torsionLinearMap_apply, Hom.torsionLinearMap_apply, ← Hom.comp_pointMap,
            hf_i_sq, Hom.neg_pointMap, Hom.one_def, Hom.id_pointMap, neg_one_smul]; rfl
        have hc_neg1 : c ^ 2 = -1 := eq_neg_of_add_eq_zero_left <| (smul_eq_zero.mp <| by
          rw [add_smul, one_smul, ← show T (T P) = (c ^ 2) • P by
            rw [hT_c, LinearMap.smul_apply, LinearMap.id_apply, LinearMap.smul_apply, LinearMap.id_apply, smul_smul, sq],
            hTT, neg_one_smul, neg_add_cancel]).resolve_right hP_ne0
        obtain ⟨b⟩ := WeierstrassCurve.nonempty_basis_torsionBy WK ℓ hℓ_K_nat
        have hdet_c : LinearMap.det T = c ^ 2 := by
          rw [← LinearMap.det_toMatrix b, hT_c, map_smul, Matrix.det_smul, Fintype.card_fin,
            LinearMap.toMatrix_id, Matrix.det_one, mul_one]
        have hf_deg1 : f_i.degree = 1 := by
          have hd4 := congrArg Hom.degree
            (by rw [hf_i_sq, ← Hom.mul_def, neg_mul_neg, one_mul, Hom.one_def] :
              (f_i.comp f_i).comp (f_i.comp f_i) = Hom.id WK.toAffine)
          rw [Hom.degree_comp, Hom.degree_comp, Hom.degree_id] at hd4
          exact Nat.eq_one_of_mul_eq_one_left (Nat.eq_one_of_mul_eq_one_left hd4)
        have hc_eq : (-1 : ZMod ℓ) = 1 := hc_neg1.symm.trans <| by
          rw [← hdet_c, Hom.det_torsionLinearMap (f := f_i) hℓ_K_nat, hf_deg1, Nat.cast_one]
        have h2zero : ((2 : ℕ) : ZMod ℓ) = 0 := by
          rw [show ((2 : ℕ) : ZMod ℓ) = (1 : ZMod ℓ) - (-1) by norm_num, hc_eq, sub_self]
        exact hℓ2 (Nat.prime_two.eq_one_or_self_of_dvd ℓ ((ZMod.natCast_eq_zero_iff 2 ℓ).mp h2zero) |>.resolve_left
          hℓ_prime.ne_one)
  exact Nat.dvd_antisymm hn₁_dvd_m hm_dvd_n₁

/-- **Theorem (`cmCurve_mod_4_eq_1_structure`)**: For any prime `p ≡ 1 (mod 4)`, there exist
`a, b ∈ ℤ` with `Odd a`, `0 < b`, `Even b`, `a² + b² = p` such that for every `d : (ZMod p)ˣ`,
`E_d(𝔽_p) ≃+ ZMod n₁ × ZMod n₂` with `0 < n₁`, `n₁ ∣ n₂`, and either
`(#G = |p + 1 - 2a| ∧ n₁ = gcd (a - 1) b)` or `(#G = |p + 1 + 2a| ∧ n₁ = gcd (a + 1) b)`. -/
theorem cmCurve_mod_4_eq_1_structure {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1) :
    ∃ a b : ℤ, Odd a ∧ 0 < b ∧ Even b ∧ a ^ 2 + b ^ 2 = p ∧
      ∀ d : (ZMod p)ˣ,
        let G := (cmCurve.twistCurve (d : ZMod p)).toAffine.Point
        ∃ n₁ n₂ : ℕ, 0 < n₁ ∧ n₁ ∣ n₂ ∧ Nonempty (G ≃+ ZMod n₁ × ZMod n₂) ∧
          ((Nat.card G = Int.natAbs (p + 1 - 2 * a) ∧ n₁ = Int.gcd (a - 1) b) ∨
           (Nat.card G = Int.natAbs (p + 1 + 2 * a) ∧ n₁ = Int.gcd (a + 1) b)) := by
  have hp_prime : p.Prime := Fact.out
  have hp_two : 2 ≤ p := hp_prime.two_le
  have hp2 : p ≠ 2 := by omega
  have hp3 : 3 ≤ p := by omega
  have hp5 : 5 ≤ p := by omega
  obtain ⟨a, b, ha_odd, hb_pos, hb_even, hab_eq⟩ := cmCurve_mod_4_eq_1_exists_ab hp_prime hp4
  refine ⟨a, b, ha_odd, hb_pos, hb_even, hab_eq, fun d ↦ ?_⟩
  intro G
  have _ : (cmCurve.twistCurve (d : ZMod p)).IsElliptic :=
    cmCurve_twist_isElliptic (two_ne_zero_zmod hp2) d.ne_zero
  obtain ⟨i, hi, z, hz, him, hz_sq, hG_formula, hzu, hzv⟩ :=
    cmCurve_mod_4_eq_1_frobenius_z hp4 d ha_odd hb_even hab_eq
  obtain ⟨n₁, n₂, hn₁_pos, hn12, ⟨eG⟩⟩ :=
    elliptic_zmod_structure hp3 (cmCurve.twistCurve (d : ZMod p))
  have hn₁_eq_m : n₁ = Int.gcd (z.re - 1) z.im :=
    cmCurve_mod_4_eq_1_gcd_eq_n1 hp5 d hz him hz_sq hG_formula hn₁_pos hn12 eG
  refine ⟨n₁, n₂, hn₁_pos, hn12, ⟨eG⟩, ?_⟩
  have hgcd_b : Int.gcd (z.re - 1) z.im = Int.gcd (z.re - 1) b := by
    rcases hzv with h | h <;> rw [h]; simp
  rcases hzu with hpos | hneg
  · left
    have hcard_eq : (Nat.card G : ℤ) = p + 1 - 2 * a := by rw [← hpos]; exact hG_formula
    have hnn : 0 ≤ (p : ℤ) + 1 - 2 * a := hcard_eq ▸ Nat.cast_nonneg _
    exact ⟨Int.ofNat.inj (by simpa [Int.natAbs_of_nonneg hnn] using hcard_eq),
      hn₁_eq_m.trans (by rw [hgcd_b, hpos])⟩
  · right
    have hcard_eq : (Nat.card G : ℤ) = p + 1 + 2 * a := by rw [hneg] at hG_formula; linarith only [hG_formula]
    have hnn : 0 ≤ (p : ℤ) + 1 + 2 * a := hcard_eq ▸ Nat.cast_nonneg _
    exact ⟨Int.ofNat.inj (by simpa [Int.natAbs_of_nonneg hnn] using hcard_eq),
      hn₁_eq_m.trans (by rw [hgcd_b, hneg, show (-a - 1 : ℤ) = -(a + 1) by ring, Int.neg_gcd])⟩

end CMStructureMod4Eq1

end Kummer
