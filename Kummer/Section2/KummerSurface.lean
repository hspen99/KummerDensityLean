/-
Copyright (c) 2026 Kummer Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Kummer.External
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.NumberTheory.Padics.Hensel

import Mathlib.Topology.Maps.OpenQuotient
import Mathlib.Topology.Separation.Hausdorff

/-!
# Smooth Kummer surfaces, quotient maps, and Proposition 2.1 / Theorem 1.6

This file formalises:
1. The smooth minimal desingularisation `KumPoint E K` of `(E × E) / [-1]`, with functorial
   base-change `KumPoint.map`.
2. Its `p`-adic topology (`T2Space`, open quotient map, affine chart embeddings), the open locus
   `Y ⊂ Kum(E × E)`, and `dense_Y_kumPoint` (density of `Y(ℚ_p)` in `Kum(E × E)(ℚ_p)` for every
   prime `p`, including `p = 2`, via `hensels_lemma`).
3. The quotient maps `kumQuot` (`q_d : (E_d \ E_d[2])² → Y`), `[16, Lemma 3.16]`, continuity,
   base-change compatibility, and quadratic twist compatibility.
4. Proposition 2.1 (`prop_2_1`), Theorem 1.6 (`thm_1_6`), and its single-prime specialization
   `thm_1_6_single`.
-/

@[expose] public section

open Filter Function Metric Polynomial Set Topology
open scoped LinearAlgebra.Projectivization WeierstrassCurve

namespace Kummer

namespace EllipticModelℤ

/-! ## Binary quartic and univariate cubic associated with `E` -/

section HomogCubic

variable (E : EllipticModelℤ)

section CommRing

variable (K : Type*) [CommRing K]

/-- The homogenized binary quartic form `F(U, V) = V * (U³ + a U V² + b V³)` of `E`. -/
def homogCubic (U V : K) : K :=
  V * (U ^ 3 + (E.a : K) * U * V ^ 2 + (E.b : K) * V ^ 3)

/-- The univariate Weierstrass cubic `f(X) = X³ + a X + b` of `E`. -/
noncomputable def cubicPoly : Polynomial K :=
  X ^ 3 + C (E.a : K) * X + C (E.b : K)

/-- The univariate polynomial `g(V) = V * (1 + a V² + b V³)` used on the chart `U = 1`. -/
noncomputable def invCubicPoly : Polynomial K :=
  X * (1 + C (E.a : K) * X ^ 2 + C (E.b : K) * X ^ 3)

@[simp]
lemma eval_cubicPoly (x : K) :
    (E.cubicPoly K).eval x = x ^ 3 + (E.a : K) * x + (E.b : K) := by
  simp [cubicPoly]

@[simp]
lemma eval_invCubicPoly (v : K) :
    (E.invCubicPoly K).eval v = v * (1 + (E.a : K) * v ^ 2 + (E.b : K) * v ^ 3) := by
  simp [invCubicPoly]

@[simp]
lemma homogCubic_one_right (u : K) :
    E.homogCubic K u 1 = (E.cubicPoly K).eval u := by
  simp [homogCubic]

@[simp]
lemma homogCubic_one_left (v : K) :
    E.homogCubic K 1 v = (E.invCubicPoly K).eval v := by
  simp [homogCubic]

@[simp]
lemma homogCubic_zero_right (u : K) :
    E.homogCubic K u 0 = 0 := by
  simp [homogCubic]

lemma homogCubic_smul (c u v : K) :
    E.homogCubic K (c * u) (c * v) = c ^ 4 * E.homogCubic K u v := by
  simp only [homogCubic]
  ring

lemma cubicPoly_ne_zero [Nontrivial K] :
    E.cubicPoly K ≠ 0 := by
  intro h
  have hc := congr_arg (fun p : Polynomial K ↦ p.coeff 3) h
  simp only [cubicPoly, coeff_add, coeff_X_pow, coeff_mul_X, coeff_C, coeff_zero] at hc
  norm_num at hc

lemma cubicPoly_bezout :
    C (-9 : K) * (C (2 * (E.a : K)) * X - C (3 * (E.b : K))) * E.cubicPoly K +
        (C (4 * (E.a : K) ^ 2) + C 3 * X * (C (2 * (E.a : K)) * X - C (3 * (E.b : K)))) *
          (E.cubicPoly K).derivative =
      C (4 * (E.a : K) ^ 3 + 27 * (E.b : K) ^ 2) := by
  have hd : (E.cubicPoly K).derivative = C 3 * X ^ 2 + C (E.a : K) := by
    simp only [cubicPoly, derivative_add, derivative_X_pow, derivative_C_mul_X, derivative_C,
      add_zero]
    norm_num
  rw [hd]
  simp only [cubicPoly, C_add, C_mul, C_pow, C_neg, map_ofNat]
  ring

end CommRing

lemma v_ne_zero_of_homogCubic_ne_zero {K : Type*} [CommRing K] {u v : K}
    (h : E.homogCubic K u v ≠ 0) : v ≠ 0 := by
  rintro rfl
  exact h (E.homogCubic_zero_right K u)

@[simp]
lemma map_homogCubic {K L : Type*} [CommRing K] [CommRing L]
    (f : K →+* L) (u v : K) :
    E.homogCubic L (f u) (f v) = f (E.homogCubic K u v) := by
  simp [homogCubic]

section Deriv

variable {K : Type*} [Field K] [CharZero K]

lemma cubicPoly_deriv_ne_zero_of_root {u : K} (hu : (E.cubicPoly K).eval u = 0) :
    (E.cubicPoly K).derivative.eval u ≠ 0 := by
  intro hdu
  have hbez := congr_arg (Polynomial.eval u) (E.cubicPoly_bezout K)
  simp only [eval_add, eval_mul, eval_sub, eval_C, eval_X, hu, hdu, mul_zero, add_zero] at hbez
  have hdiscr : (4 * (E.a : K) ^ 3 + 27 * (E.b : K) ^ 2) ≠ 0 := by
    exact_mod_cast E.discr_ne_zero
  exact hdiscr hbez.symm

lemma invCubicPoly_deriv_ne_zero_of_root {v : K} (hv : (E.invCubicPoly K).eval v = 0) :
    (E.invCubicPoly K).derivative.eval v ≠ 0 := by
  have hd : (E.invCubicPoly K).derivative =
      1 + C 3 * C (E.a : K) * X ^ 2 + C 4 * C (E.b : K) * X ^ 3 := by
    have hmul : E.invCubicPoly K = X + C (E.a : K) * X ^ 3 + C (E.b : K) * X ^ 4 := by
      simp only [invCubicPoly]; ring
    rw [hmul]
    simp only [derivative_add, derivative_X, derivative_C_mul, derivative_X_pow, Nat.cast_ofNat]
    ring
  rw [hd]
  simp only [eval_add, eval_one, eval_mul, eval_C, eval_X, eval_pow]
  rcases eq_or_ne v 0 with rfl | hv0
  · norm_num
  · have hcubic : 1 + (E.a : K) * v ^ 2 + (E.b : K) * v ^ 3 = 0 := by
      simpa [eval_invCubicPoly, hv0] using hv
    have hroot : (E.cubicPoly K).eval v⁻¹ = 0 := by
      simp only [eval_cubicPoly]; field_simp [hv0]; linear_combination hcubic
    have hderiv := E.cubicPoly_deriv_ne_zero_of_root hroot
    have hd' : (E.cubicPoly K).derivative = C 3 * X ^ 2 + C (E.a : K) := by
      simp only [cubicPoly, derivative_add, derivative_X_pow, derivative_C_mul_X, derivative_C,
        add_zero]; norm_num
    rw [hd'] at hderiv
    simp only [eval_add, eval_mul, eval_C, eval_X, eval_pow] at hderiv
    intro hzero
    apply hderiv
    field_simp [hv0]
    linear_combination 4 * hcubic - hzero

end Deriv

end HomogCubic

end EllipticModelℤ

/-! ## Smooth Kummer surface `Kum(E × E)` -/

/-- Validity predicate for a homogeneous representative `((U₁, V₁), (U₂, V₂), (M, N))`
of a point on the smooth minimal desingularisation `Kum(E × E)`. -/
def IsValidKumRep (E : EllipticModelℤ) (K : Type*) [CommRing K]
    (x : (K × K) × (K × K) × (K × K)) : Prop :=
  x.1 ≠ 0 ∧ x.2.1 ≠ 0 ∧ x.2.2 ≠ 0 ∧
    x.2.2.2 ^ 2 * E.homogCubic K x.1.1 x.1.2 =
      x.2.2.1 ^ 2 * E.homogCubic K x.2.1.1 x.2.1.2

/-- Valid representatives for points on `Kum(E × E)` over `K`. -/
def KumRep (E : EllipticModelℤ) (K : Type*) [CommRing K] : Type _ :=
  {x : (K × K) × (K × K) × (K × K) // IsValidKumRep E K x}

namespace KumRep

section Basic

variable {E : EllipticModelℤ} {K : Type*} [CommRing K]

/-- First `U`-coordinate `U₁`. -/
def u₁ (x : KumRep E K) : K := x.1.1.1

/-- First `V`-coordinate `V₁`. -/
def v₁ (x : KumRep E K) : K := x.1.1.2

/-- Second `U`-coordinate `U₂`. -/
def u₂ (x : KumRep E K) : K := x.1.2.1.1

/-- Second `V`-coordinate `V₂`. -/
def v₂ (x : KumRep E K) : K := x.1.2.1.2

/-- Fiber coordinate `M`. -/
def m (x : KumRep E K) : K := x.1.2.2.1

/-- Fiber coordinate `N`. -/
def n (x : KumRep E K) : K := x.1.2.2.2

@[ext]
lemma ext {x y : KumRep E K}
    (hu₁ : x.u₁ = y.u₁) (hv₁ : x.v₁ = y.v₁)
    (hu₂ : x.u₂ = y.u₂) (hv₂ : x.v₂ = y.v₂)
    (hm : x.m = y.m) (hn : x.n = y.n) : x = y := by
  apply Subtype.ext
  ext <;> assumption

/-- Constructor for `KumRep E K` from six coordinates and the defining conditions. -/
def mk' (u₁ v₁ u₂ v₂ m n : K) (h₁ : (u₁, v₁) ≠ 0) (h₂ : (u₂, v₂) ≠ 0) (h₃ : (m, n) ≠ 0)
    (heq : n ^ 2 * E.homogCubic K u₁ v₁ = m ^ 2 * E.homogCubic K u₂ v₂) : KumRep E K :=
  ⟨((u₁, v₁), (u₂, v₂), (m, n)), h₁, h₂, h₃, heq⟩

@[simp] lemma mk'_u₁ (u₁ v₁ u₂ v₂ m n : K) (h₁ h₂ h₃ heq) :
    (mk' (E := E) u₁ v₁ u₂ v₂ m n h₁ h₂ h₃ heq).u₁ = u₁ := rfl
@[simp] lemma mk'_v₁ (u₁ v₁ u₂ v₂ m n : K) (h₁ h₂ h₃ heq) :
    (mk' (E := E) u₁ v₁ u₂ v₂ m n h₁ h₂ h₃ heq).v₁ = v₁ := rfl
@[simp] lemma mk'_u₂ (u₁ v₁ u₂ v₂ m n : K) (h₁ h₂ h₃ heq) :
    (mk' (E := E) u₁ v₁ u₂ v₂ m n h₁ h₂ h₃ heq).u₂ = u₂ := rfl
@[simp] lemma mk'_v₂ (u₁ v₁ u₂ v₂ m n : K) (h₁ h₂ h₃ heq) :
    (mk' (E := E) u₁ v₁ u₂ v₂ m n h₁ h₂ h₃ heq).v₂ = v₂ := rfl
@[simp] lemma mk'_m (u₁ v₁ u₂ v₂ m n : K) (h₁ h₂ h₃ heq) :
    (mk' (E := E) u₁ v₁ u₂ v₂ m n h₁ h₂ h₃ heq).m = m := rfl
@[simp] lemma mk'_n (u₁ v₁ u₂ v₂ m n : K) (h₁ h₂ h₃ heq) :
    (mk' (E := E) u₁ v₁ u₂ v₂ m n h₁ h₂ h₃ heq).n = n := rfl

lemma uv₁_ne_zero (x : KumRep E K) : (x.u₁, x.v₁) ≠ 0 := x.2.1
lemma uv₂_ne_zero (x : KumRep E K) : (x.u₂, x.v₂) ≠ 0 := x.2.2.1
lemma mn_ne_zero (x : KumRep E K) : (x.m, x.n) ≠ 0 := x.2.2.2.1

lemma eq_equation (x : KumRep E K) :
    x.n ^ 2 * E.homogCubic K x.u₁ x.v₁ = x.m ^ 2 * E.homogCubic K x.u₂ x.v₂ :=
  x.2.2.2.2

/-- Swap `(U₁, V₁) ↔ (U₂, V₂)` and `M ↔ N`. -/
def swap (x : KumRep E K) : KumRep E K :=
  mk' x.u₂ x.v₂ x.u₁ x.v₁ x.n x.m x.uv₂_ne_zero x.uv₁_ne_zero
    (fun h ↦ x.mn_ne_zero (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)))
    x.eq_equation.symm

@[simp]
lemma swap_swap (x : KumRep E K) : x.swap.swap = x := by
  ext <;> rfl

@[simp] lemma swap_u₁ (x : KumRep E K) : x.swap.u₁ = x.u₂ := rfl
@[simp] lemma swap_v₁ (x : KumRep E K) : x.swap.v₁ = x.v₂ := rfl
@[simp] lemma swap_u₂ (x : KumRep E K) : x.swap.u₂ = x.u₁ := rfl
@[simp] lemma swap_v₂ (x : KumRep E K) : x.swap.v₂ = x.v₁ := rfl
@[simp] lemma swap_m (x : KumRep E K) : x.swap.m = x.n := rfl
@[simp] lemma swap_n (x : KumRep E K) : x.swap.n = x.m := rfl

end Basic

section Map

variable {E : EllipticModelℤ} {K L : Type*} [Field K] [Field L] (f : K →+* L)

/-- Base-change of a representative along a ring homomorphism between fields. -/
def map (x : KumRep E K) : KumRep E L :=
  mk' (f x.u₁) (f x.v₁) (f x.u₂) (f x.v₂) (f x.m) (f x.n)
    (by simpa [Prod.ext_iff] using x.uv₁_ne_zero)
    (by simpa [Prod.ext_iff] using x.uv₂_ne_zero)
    (by simpa [Prod.ext_iff] using x.mn_ne_zero)
    (by simpa only [map_mul, map_pow, EllipticModelℤ.map_homogCubic] using congrArg f x.eq_equation)

@[simp] lemma map_u₁ (x : KumRep E K) : (x.map f).u₁ = f x.u₁ := rfl
@[simp] lemma map_v₁ (x : KumRep E K) : (x.map f).v₁ = f x.v₁ := rfl
@[simp] lemma map_u₂ (x : KumRep E K) : (x.map f).u₂ = f x.u₂ := rfl
@[simp] lemma map_v₂ (x : KumRep E K) : (x.map f).v₂ = f x.v₂ := rfl
@[simp] lemma map_m (x : KumRep E K) : (x.map f).m = f x.m := rfl
@[simp] lemma map_n (x : KumRep E K) : (x.map f).n = f x.n := rfl

end Map

section Action

variable {E : EllipticModelℤ} {K : Type*} [Field K]

lemma smul_pair_ne_zero (c : Kˣ) {a b : K} (hab : (a, b) ≠ 0) :
    ((c : K) * a, (c : K) * b) ≠ 0 := by
  simpa [Prod.ext_iff, c.ne_zero] using hab

lemma smul_mn_ne_zero (c₁ c₂ μ : Kˣ) {m n : K} (hmn : (m, n) ≠ 0) :
    ((c₁ : K) ^ 2 * (μ : K) * m, (c₂ : K) ^ 2 * (μ : K) * n) ≠ 0 := by
  simpa [Prod.ext_iff, c₁.ne_zero, c₂.ne_zero, μ.ne_zero] using hmn

/-- Weighted scaling action of `(c₁, c₂, μ) ∈ (Kˣ)³` on `KumRep E K`:
`((c₁ U₁, c₁ V₁), (c₂ U₂, c₂ V₂), (c₁² μ M, c₂² μ N))`. -/
instance instSMul : SMul (Kˣ × Kˣ × Kˣ) (KumRep E K) where
  smul g x :=
    mk' ((g.1 : K) * x.u₁) ((g.1 : K) * x.v₁)
      ((g.2.1 : K) * x.u₂) ((g.2.1 : K) * x.v₂)
      ((g.1 : K) ^ 2 * (g.2.2 : K) * x.m) ((g.2.1 : K) ^ 2 * (g.2.2 : K) * x.n)
      (smul_pair_ne_zero g.1 x.uv₁_ne_zero)
      (smul_pair_ne_zero g.2.1 x.uv₂_ne_zero)
      (smul_mn_ne_zero g.1 g.2.1 g.2.2 x.mn_ne_zero)
      (by
        rw [EllipticModelℤ.homogCubic_smul, EllipticModelℤ.homogCubic_smul]
        linear_combination (norm := ring)
          (g.1 : K) ^ 4 * (g.2.1 : K) ^ 4 * (g.2.2 : K) ^ 2 * x.eq_equation)

@[simp] lemma smul_u₁ (g : Kˣ × Kˣ × Kˣ) (x : KumRep E K) : (g • x).u₁ = (g.1 : K) * x.u₁ := rfl
@[simp] lemma smul_v₁ (g : Kˣ × Kˣ × Kˣ) (x : KumRep E K) : (g • x).v₁ = (g.1 : K) * x.v₁ := rfl
@[simp] lemma smul_u₂ (g : Kˣ × Kˣ × Kˣ) (x : KumRep E K) : (g • x).u₂ = (g.2.1 : K) * x.u₂ := rfl
@[simp] lemma smul_v₂ (g : Kˣ × Kˣ × Kˣ) (x : KumRep E K) : (g • x).v₂ = (g.2.1 : K) * x.v₂ := rfl
@[simp] lemma smul_m (g : Kˣ × Kˣ × Kˣ) (x : KumRep E K) :
    (g • x).m = (g.1 : K) ^ 2 * (g.2.2 : K) * x.m := rfl
@[simp] lemma smul_n (g : Kˣ × Kˣ × Kˣ) (x : KumRep E K) :
    (g • x).n = (g.2.1 : K) ^ 2 * (g.2.2 : K) * x.n := rfl

instance instMulAction : MulAction (Kˣ × Kˣ × Kˣ) (KumRep E K) where
  one_smul x := by ext <;> simp
  mul_smul g h x := by ext <;> simp [mul_assoc] <;> ring

end Action

end KumRep

/-- The weighted scaling setoid on `KumRep E K` induced by the `(Kˣ)³`-action. -/
def kumSetoid (E : EllipticModelℤ) (K : Type*) [Field K] : Setoid (KumRep E K) :=
  MulAction.orbitRel (Kˣ × Kˣ × Kˣ) (KumRep E K)

lemma kumSetoid_iff {E : EllipticModelℤ} {K : Type*} [Field K] {x y : KumRep E K} :
    (kumSetoid E K).r x y ↔
      ∃ (c₁ c₂ μ : Kˣ),
        y.u₁ = (c₁ : K) * x.u₁ ∧ y.v₁ = (c₁ : K) * x.v₁ ∧
        y.u₂ = (c₂ : K) * x.u₂ ∧ y.v₂ = (c₂ : K) * x.v₂ ∧
        y.m = (c₁ : K) ^ 2 * (μ : K) * x.m ∧ y.n = (c₂ : K) ^ 2 * (μ : K) * x.n := by
  rw [kumSetoid, MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨⟨c₁, c₂, μ⟩, rfl⟩
    refine ⟨c₁⁻¹, c₂⁻¹, μ⁻¹, by simp, by simp, by simp, by simp, ?_, ?_⟩ <;>
      · simp only [KumRep.smul_m, KumRep.smul_n, Units.val_inv_eq_inv_val]
        field_simp [c₁.ne_zero, c₂.ne_zero, μ.ne_zero]
  · rintro ⟨c₁, c₂, μ, h1, h2, h3, h4, h5, h6⟩
    refine ⟨(c₁⁻¹, c₂⁻¹, μ⁻¹), ?_⟩
    ext <;> simp [h1, h2, h3, h4, h5, h6, ← mul_assoc] <;> field_simp [c₁.ne_zero, c₂.ne_zero, μ.ne_zero]

private lemma exists_unit_of_cross_eq {K : Type*} [Field K] {a b a' b' : K}
    (hab : (a, b) ≠ 0) (hab' : (a', b') ≠ 0) (hcross : a' * b = b' * a) :
    ∃ c : Kˣ, a' = (c : K) * a ∧ b' = (c : K) * b := by
  by_cases ha : a = 0
  · have hb : b ≠ 0 := fun hb0 ↦ hab (Prod.ext ha hb0)
    have ha' : a' = 0 := (mul_eq_zero.mp (by simpa [ha] using hcross)).resolve_right hb
    have hb' : b' ≠ 0 := fun hb0 ↦ hab' (Prod.ext ha' hb0)
    exact ⟨Units.mk0 (b' / b) (div_ne_zero hb' hb), by simp [ha, ha'], by simp [div_mul_cancel₀ _ hb]⟩
  · have ha' : a' ≠ 0 := fun ha0 ↦ hab' (Prod.ext ha0
      ((mul_eq_zero.mp (by simpa [ha0] using hcross.symm)).resolve_right ha))
    exact ⟨Units.mk0 (a' / a) (div_ne_zero ha' ha), by simp [div_mul_cancel₀ _ ha],
      by simp [div_mul_eq_mul_div, eq_div_iff ha, hcross.symm]⟩

/-- Polynomial cross-product characterization of `kumSetoid`, showing the equivalence relation is
cut out by polynomial equations and hence closed over `ℚ_[p]`. -/
lemma kumSetoid_iff_poly {E : EllipticModelℤ} {K : Type*} [Field K] {x y : KumRep E K} :
    (kumSetoid E K).r x y ↔
      y.u₁ * x.v₁ = y.v₁ * x.u₁ ∧
      y.u₂ * x.v₂ = y.v₂ * x.u₂ ∧
      y.m * y.u₂ ^ 2 * x.n * x.u₁ ^ 2 = y.n * y.u₁ ^ 2 * x.m * x.u₂ ^ 2 ∧
      y.m * y.v₂ ^ 2 * x.n * x.u₁ ^ 2 = y.n * y.u₁ ^ 2 * x.m * x.v₂ ^ 2 ∧
      y.m * y.u₂ ^ 2 * x.n * x.v₁ ^ 2 = y.n * y.v₁ ^ 2 * x.m * x.u₂ ^ 2 ∧
      y.m * y.v₂ ^ 2 * x.n * x.v₁ ^ 2 = y.n * y.v₁ ^ 2 * x.m * x.v₂ ^ 2 := by
  constructor
  · intro h
    rcases kumSetoid_iff.mp h with ⟨c₁, c₂, μ, hu₁, hv₁, hu₂, hv₂, hm, hn⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> · simp only [hu₁, hv₁, hu₂, hv₂, hm, hn]; ring
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    obtain ⟨c₁, hu₁, hv₁⟩ := exists_unit_of_cross_eq x.uv₁_ne_zero y.uv₁_ne_zero h1
    obtain ⟨c₂, hu₂, hv₂⟩ := exists_unit_of_cross_eq x.uv₂_ne_zero y.uv₂_ne_zero h2
    have hmn_cross : y.m * ((c₂ : K) ^ 2 * x.n) = y.n * ((c₁ : K) ^ 2 * x.m) := by
      have aux : ∀ {A₁ A₁' A₂ A₂' : K}, A₁ ≠ 0 → A₂ ≠ 0 →
          A₁' = (c₁ : K) * A₁ → A₂' = (c₂ : K) * A₂ →
          y.m * A₂' ^ 2 * x.n * A₁ ^ 2 = y.n * A₁' ^ 2 * x.m * A₂ ^ 2 →
          y.m * ((c₂ : K) ^ 2 * x.n) = y.n * ((c₁ : K) ^ 2 * x.m) := by
        intro A₁ A₁' A₂ A₂' hA₁ hA₂ hA₁' hA₂' heq
        rw [hA₁', hA₂'] at heq
        exact mul_right_cancel₀ (mul_ne_zero (pow_ne_zero 2 hA₁) (pow_ne_zero 2 hA₂))
          (by linear_combination heq)
      by_cases hxu₁ : x.u₁ = 0 <;> by_cases hxu₂ : x.u₂ = 0
      · exact aux (fun h ↦ x.uv₁_ne_zero (Prod.ext hxu₁ h))
          (fun h ↦ x.uv₂_ne_zero (Prod.ext hxu₂ h)) hv₁ hv₂ h6
      · exact aux (fun h ↦ x.uv₁_ne_zero (Prod.ext hxu₁ h)) hxu₂ hv₁ hu₂ h5
      · exact aux hxu₁ (fun h ↦ x.uv₂_ne_zero (Prod.ext hxu₂ h)) hu₁ hv₂ h4
      · exact aux hxu₁ hxu₂ hu₁ hu₂ h3
    have hmn_scaled_nz : ((c₁ : K) ^ 2 * x.m, (c₂ : K) ^ 2 * x.n) ≠ 0 := by
      simpa [Prod.ext_iff, c₁.ne_zero, c₂.ne_zero] using x.mn_ne_zero
    obtain ⟨μ, hm, hn⟩ := exists_unit_of_cross_eq hmn_scaled_nz y.mn_ne_zero hmn_cross
    exact kumSetoid_iff.mpr ⟨c₁, c₂, μ, hu₁, hv₁, hu₂, hv₂, by rw [hm]; ring, by rw [hn]; ring⟩

/-- The smooth minimal desingularisation `Kum(E × E)` over a field `K`. -/
def KumPoint (E : EllipticModelℤ) (K : Type*) [Field K] : Type _ :=
  Quotient (kumSetoid E K)

namespace KumPoint

section Algebra

/-- Quotient map from valid representatives to `KumPoint E K`. -/
def mk' (E : EllipticModelℤ) (K : Type*) [Field K] : KumRep E K → KumPoint E K :=
  Quotient.mk (kumSetoid E K)

lemma mk'_eq_mk'_iff {E : EllipticModelℤ} {K : Type*} [Field K] {x y : KumRep E K} :
    mk' E K x = mk' E K y ↔ (kumSetoid E K).r x y :=
  Quotient.eq

/-- Construct a `KumPoint` from explicit homogeneous coordinates. -/
def mk (E : EllipticModelℤ) {K : Type*} [Field K] (u₁ v₁ u₂ v₂ m n : K)
    (h₁ : (u₁, v₁) ≠ 0) (h₂ : (u₂, v₂) ≠ 0) (h₃ : (m, n) ≠ 0)
    (heq : n ^ 2 * E.homogCubic K u₁ v₁ = m ^ 2 * E.homogCubic K u₂ v₂) : KumPoint E K :=
  mk' E K (KumRep.mk' u₁ v₁ u₂ v₂ m n h₁ h₂ h₃ heq)

/-- Default point `[1 : 0; 1 : 0; 1 : 0] ∈ KumPoint E K`. -/
def defaultPoint (E : EllipticModelℤ) (K : Type*) [Field K] : KumPoint E K :=
  mk E 1 0 1 0 1 0 (by simp) (by simp) (by simp) (by simp)

instance {E : EllipticModelℤ} {K : Type*} [Field K] : Inhabited (KumPoint E K) :=
  ⟨defaultPoint E K⟩

/-- Swapping `(U₁, V₁) ↔ (U₂, V₂)` and `M ↔ N` on `KumPoint E K`. -/
def swap {E : EllipticModelℤ} (K : Type*) [Field K] : KumPoint E K ≃ KumPoint E K where
  toFun := Quotient.lift (fun x ↦ mk' E K x.swap) fun _ _ h ↦ Quotient.sound <| by
    rcases kumSetoid_iff.mp h with ⟨c₁, c₂, μ, hu₁, hv₁, hu₂, hv₂, hm, hn⟩
    exact kumSetoid_iff.mpr ⟨c₂, c₁, μ, hu₂, hv₂, hu₁, hv₁, hn, hm⟩
  invFun := Quotient.lift (fun x ↦ mk' E K x.swap) fun _ _ h ↦ Quotient.sound <| by
    rcases kumSetoid_iff.mp h with ⟨c₁, c₂, μ, hu₁, hv₁, hu₂, hv₂, hm, hn⟩
    exact kumSetoid_iff.mpr ⟨c₂, c₁, μ, hu₂, hv₂, hu₁, hv₁, hn, hm⟩
  left_inv R := Quotient.inductionOn R fun x ↦ by
    change Quotient.mk (kumSetoid E K) x.swap.swap = Quotient.mk (kumSetoid E K) x
    simp
  right_inv R := Quotient.inductionOn R fun x ↦ by
    change Quotient.mk (kumSetoid E K) x.swap.swap = Quotient.mk (kumSetoid E K) x
    simp

@[simp]
lemma swap_mk' {E : EllipticModelℤ} {K : Type*} [Field K] (x : KumRep E K) :
    swap K (mk' E K x) = mk' E K x.swap := rfl

/-- Functorial base-change map `Kum(E × E)(K) → Kum(E × E)(L)` induced by `f : K →+* L`. -/
def map {E : EllipticModelℤ} {K L : Type*} [Field K] [Field L] (f : K →+* L) :
    KumPoint E K → KumPoint E L :=
  Quotient.lift (fun x ↦ mk' E L (x.map f)) fun _ _ h ↦ Quotient.sound <| by
    rcases kumSetoid_iff.mp h with ⟨c₁, c₂, μ, hu₁, hv₁, hu₂, hv₂, hm, hn⟩
    refine kumSetoid_iff.mpr ⟨Units.map f c₁, Units.map f c₂, Units.map f μ, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [KumRep.map, ← map_mul] using congrArg f hu₁
    · simpa [KumRep.map, ← map_mul] using congrArg f hv₁
    · simpa [KumRep.map, ← map_mul] using congrArg f hu₂
    · simpa [KumRep.map, ← map_mul] using congrArg f hv₂
    · simpa [KumRep.map, ← map_mul, ← map_pow] using congrArg f hm
    · simpa [KumRep.map, ← map_mul, ← map_pow] using congrArg f hn

@[simp]
lemma map_mk' {E : EllipticModelℤ} {K L : Type*} [Field K] [Field L] (f : K →+* L)
    (x : KumRep E K) :
    map f (mk' E K x) = mk' E L (x.map f) := rfl

@[simp]
lemma map_id {E : EllipticModelℤ} {K : Type*} [Field K] (R : KumPoint E K) :
    map (RingHom.id K) R = R :=
  Quotient.inductionOn R fun x ↦ by
    change mk' E K (x.map (RingHom.id K)) = mk' E K x
    exact congrArg (mk' E K) (by ext <;> simp)

lemma map_comp {E : EllipticModelℤ} {K L M : Type*} [Field K] [Field L] [Field M]
    (g : L →+* M) (f : K →+* L) (R : KumPoint E K) :
    map (g.comp f) R = map g (map f R) :=
  Quotient.inductionOn R fun x ↦ by
    change mk' E M (x.map (g.comp f)) = mk' E M ((x.map f).map g)
    exact congrArg (mk' E M) (by ext <;> simp)

end Algebra

/-! ## `p`-adic topology, Hausdorffness, and open quotient map -/

section Topology

variable (E : EllipticModelℤ) (p : ℕ) [Fact p.Prime]

noncomputable instance instTopologicalSpaceKumRep : TopologicalSpace (KumRep E ℚ_[p]) :=
  TopologicalSpace.induced
    (Subtype.val : KumRep E ℚ_[p] → (ℚ_[p] × ℚ_[p]) × (ℚ_[p] × ℚ_[p]) × (ℚ_[p] × ℚ_[p]))
    inferInstance

instance instT2SpaceKumRep : T2Space (KumRep E ℚ_[p]) :=
  inferInstanceAs (T2Space {x : (ℚ_[p] × ℚ_[p]) × (ℚ_[p] × ℚ_[p]) × (ℚ_[p] × ℚ_[p]) //
    IsValidKumRep E ℚ_[p] x})

@[fun_prop] lemma continuous_kumRep_u₁ : Continuous (KumRep.u₁ (E := E) (K := ℚ_[p])) :=
  continuous_fst.comp (continuous_fst.comp continuous_subtype_val)
@[fun_prop] lemma continuous_kumRep_v₁ : Continuous (KumRep.v₁ (E := E) (K := ℚ_[p])) :=
  continuous_snd.comp (continuous_fst.comp continuous_subtype_val)
@[fun_prop] lemma continuous_kumRep_u₂ : Continuous (KumRep.u₂ (E := E) (K := ℚ_[p])) :=
  continuous_fst.comp (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))
@[fun_prop] lemma continuous_kumRep_v₂ : Continuous (KumRep.v₂ (E := E) (K := ℚ_[p])) :=
  continuous_snd.comp (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))
@[fun_prop] lemma continuous_kumRep_m : Continuous (KumRep.m (E := E) (K := ℚ_[p])) :=
  continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))
@[fun_prop] lemma continuous_kumRep_n : Continuous (KumRep.n (E := E) (K := ℚ_[p])) :=
  continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))

lemma continuous_kumRep_iff {α : Type*} [TopologicalSpace α] {f : α → KumRep E ℚ_[p]} :
    Continuous f ↔
      Continuous (fun a ↦ (f a).u₁) ∧ Continuous (fun a ↦ (f a).v₁) ∧
      Continuous (fun a ↦ (f a).u₂) ∧ Continuous (fun a ↦ (f a).v₂) ∧
      Continuous (fun a ↦ (f a).m) ∧ Continuous (fun a ↦ (f a).n) := by
  constructor
  · intro hf
    exact ⟨(continuous_kumRep_u₁ E p).comp hf, (continuous_kumRep_v₁ E p).comp hf,
      (continuous_kumRep_u₂ E p).comp hf, (continuous_kumRep_v₂ E p).comp hf,
      (continuous_kumRep_m E p).comp hf, (continuous_kumRep_n E p).comp hf⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    exact ((h1.prodMk h2).prodMk ((h3.prodMk h4).prodMk (h5.prodMk h6))).subtype_mk _

instance instContinuousConstSMulKumRep :
    ContinuousConstSMul (ℚ_[p]ˣ × ℚ_[p]ˣ × ℚ_[p]ˣ) (KumRep E ℚ_[p]) where
  continuous_const_smul g := by
    rw [continuous_kumRep_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [KumRep.smul_u₁, KumRep.smul_v₁, KumRep.smul_u₂, KumRep.smul_v₂,
        KumRep.smul_m, KumRep.smul_n] <;>
      fun_prop

/-- Quotient topology on `KumPoint E ℚ_[p]` induced from `KumRep E ℚ_[p]`. -/
instance instTopologicalSpaceKumPoint : TopologicalSpace (KumPoint E ℚ_[p]) :=
  inferInstanceAs (TopologicalSpace (Quotient (kumSetoid E ℚ_[p])))

theorem isQuotientMap_mk' : IsQuotientMap (mk' E ℚ_[p]) :=
  isQuotientMap_quotient_mk'

@[fun_prop]
theorem continuous_mk' : Continuous (mk' E ℚ_[p]) :=
  continuous_quotient_mk'

lemma preimage_image_mk' (U : Set (KumRep E ℚ_[p])) :
    mk' E ℚ_[p] ⁻¹' (mk' E ℚ_[p] '' U) =
      ⋃ g : ℚ_[p]ˣ × ℚ_[p]ˣ × ℚ_[p]ˣ, (fun x : KumRep E ℚ_[p] ↦ g • x) '' U := by
  ext x
  simp only [mem_preimage, mem_image, mem_iUnion]
  constructor
  · rintro ⟨y, hyU, hyx⟩
    rw [mk'_eq_mk'_iff] at hyx
    rcases (kumSetoid E ℚ_[p]).symm hyx with ⟨g, hgx⟩
    exact ⟨g, y, hyU, hgx⟩
  · rintro ⟨g, y, hyU, rfl⟩
    exact ⟨y, hyU, Quotient.sound ⟨g⁻¹, by simp⟩⟩

theorem isOpenMap_mk' : IsOpenMap (mk' E ℚ_[p]) := fun U hU ↦ by
  rw [← (isQuotientMap_mk' E p).isOpen_preimage, preimage_image_mk']
  exact isOpen_iUnion fun g ↦ (Homeomorph.smul g).isOpenMap U hU

theorem isOpenQuotientMap_mk' : IsOpenQuotientMap (mk' E ℚ_[p]) :=
  ⟨Quotient.mk''_surjective, continuous_mk' E p, isOpenMap_mk' E p⟩

theorem continuous_iff {α : Type*} [TopologicalSpace α] {f : KumPoint E ℚ_[p] → α} :
    Continuous f ↔ Continuous (f ∘ mk' E ℚ_[p]) :=
  (isQuotientMap_mk' E p).continuous_iff

/-- `KumPoint E ℚ_[p]` is Hausdorff (`T2Space`). -/
instance instT2SpaceKumPoint : T2Space (KumPoint E ℚ_[p]) := by
  rw [t2Space_iff_of_isOpenQuotientMap (isOpenQuotientMap_mk' E p)]
  have heq : {q : KumRep E ℚ_[p] × KumRep E ℚ_[p] | mk' E ℚ_[p] q.1 = mk' E ℚ_[p] q.2} =
      {q | q.2.u₁ * q.1.v₁ = q.2.v₁ * q.1.u₁} ∩
      {q | q.2.u₂ * q.1.v₂ = q.2.v₂ * q.1.u₂} ∩
      {q | q.2.m * q.2.u₂ ^ 2 * q.1.n * q.1.u₁ ^ 2 = q.2.n * q.2.u₁ ^ 2 * q.1.m * q.1.u₂ ^ 2} ∩
      {q | q.2.m * q.2.v₂ ^ 2 * q.1.n * q.1.u₁ ^ 2 = q.2.n * q.2.u₁ ^ 2 * q.1.m * q.1.v₂ ^ 2} ∩
      {q | q.2.m * q.2.u₂ ^ 2 * q.1.n * q.1.v₁ ^ 2 = q.2.n * q.2.v₁ ^ 2 * q.1.m * q.1.u₂ ^ 2} ∩
      {q | q.2.m * q.2.v₂ ^ 2 * q.1.n * q.1.v₁ ^ 2 = q.2.n * q.2.v₁ ^ 2 * q.1.m * q.1.v₂ ^ 2} := by
    ext ⟨x, y⟩
    simp only [mem_ofPred_eq, mem_inter_iff, mk'_eq_mk'_iff, kumSetoid_iff_poly]
    tauto
  rw [heq]
  refine (((((isClosed_eq (by fun_prop) (by fun_prop)).inter
    (isClosed_eq (by fun_prop) (by fun_prop))).inter
    (isClosed_eq (by fun_prop) (by fun_prop))).inter
    (isClosed_eq (by fun_prop) (by fun_prop))).inter
    (isClosed_eq (by fun_prop) (by fun_prop))).inter
    (isClosed_eq (by fun_prop) (by fun_prop))

@[fun_prop]
lemma continuous_swap : Continuous (swap (E := E) ℚ_[p]) := by
  rw [continuous_iff]
  refine (continuous_mk' E p).comp ?_
  rw [continuous_kumRep_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [KumRep.swap_u₁, KumRep.swap_v₁,
      KumRep.swap_u₂, KumRep.swap_v₂, KumRep.swap_m, KumRep.swap_n] <;>
    fun_prop

end Topology

end KumPoint

/-! ## Affine chart `(V₁ ≠ 0, V₂ ≠ 0, M ≠ 0)` and open subset `Y` -/

section ChartsAndY

section ChartAndYDefs

variable {E : EllipticModelℤ} {K : Type*} [Field K]

/-- Predicate for `R ∈ KumPoint E K` lying in the standard affine chart `V₁ ≠ 0 ∧ V₂ ≠ 0 ∧ M ≠ 0`. -/
def InChartV₁V₂M : KumPoint E K → Prop :=
  Quotient.lift (fun x : KumRep E K ↦ x.v₁ ≠ 0 ∧ x.v₂ ≠ 0 ∧ x.m ≠ 0) fun x y h ↦ by
    rcases kumSetoid_iff.mp h with ⟨c₁, c₂, μ, _, hv₁, _, hv₂, hm, _⟩
    simp only [hv₁, hv₂, hm, mul_ne_zero_iff, ne_eq, pow_eq_zero_iff',
      Units.ne_zero, false_and, not_false_eq_true, true_and]

@[simp]
lemma inChartV₁V₂M_mk' (x : KumRep E K) :
    InChartV₁V₂M (KumPoint.mk' E K x) ↔ x.v₁ ≠ 0 ∧ x.v₂ ≠ 0 ∧ x.m ≠ 0 := Iff.rfl

/-- Affine coordinates `(x₁, x₂, w) = (U₁/V₁, U₂/V₂, (V₁² N)/(V₂² M))` on the chart
`V₁ ≠ 0, V₂ ≠ 0, M ≠ 0`. -/
def chartV₁V₂M :
    {R : KumPoint E K // InChartV₁V₂M R} → K × K × K :=
  fun ⟨R, _⟩ ↦ Quotient.lift (fun x : KumRep E K ↦
    (x.u₁ / x.v₁, x.u₂ / x.v₂, x.v₁ ^ 2 * x.n / (x.v₂ ^ 2 * x.m))) (fun x y h ↦ by
      rcases kumSetoid_iff.mp h with ⟨c₁, c₂, μ, hu₁, hv₁, hu₂, hv₂, hm, hn⟩
      ext1 <;> [skip; ext1]
      · dsimp; by_cases hv1 : x.v₁ = 0 <;> [simp [hv₁, hv1]; (rw [hu₁, hv₁]; field_simp [c₁.ne_zero, hv1])]
      · dsimp; by_cases hv2 : x.v₂ = 0 <;> [simp [hv₂, hv2]; (rw [hu₂, hv₂]; field_simp [c₂.ne_zero, hv2])]
      · dsimp
        by_cases hv2 : x.v₂ = 0
        · simp [hv₂, hv2]
        · by_cases hm0 : x.m = 0
          · simp [hm, hm0]
          · rw [hv₁, hv₂, hm, hn]; field_simp [c₁.ne_zero, c₂.ne_zero, μ.ne_zero, hv2, hm0]) R

@[simp]
lemma chartV₁V₂M_mk' (x : KumRep E K)
    (hx : InChartV₁V₂M (KumPoint.mk' E K x)) :
    chartV₁V₂M ⟨KumPoint.mk' E K x, hx⟩ =
      (x.u₁ / x.v₁, x.u₂ / x.v₂, x.v₁ ^ 2 * x.n / (x.v₂ ^ 2 * x.m)) := rfl

/-- The open subset `Y ⊂ Kum(E × E)` parameterized by `{(x₁, x₂, z) : z ≠ 0 ∧ z² = f(x₁) f(x₂)}`. -/
def isY : KumPoint E K → Prop :=
  Quotient.lift (fun x : KumRep E K ↦
    x.v₁ ≠ 0 ∧ x.v₂ ≠ 0 ∧ x.m ≠ 0 ∧ x.n ≠ 0 ∧ E.homogCubic K x.u₁ x.v₁ ≠ 0) fun x y h ↦ by
      rcases kumSetoid_iff.mp h with ⟨c₁, c₂, μ, hu₁, hv₁, hu₂, hv₂, hm, hn⟩
      simp only [hv₁, hv₂, hm, hn, hu₁, EllipticModelℤ.homogCubic_smul,
        mul_ne_zero_iff, ne_eq, pow_eq_zero_iff', Units.ne_zero, false_and, not_false_eq_true,
        true_and]

@[simp]
lemma isY_mk' (x : KumRep E K) :
    isY (KumPoint.mk' E K x) ↔
      x.v₁ ≠ 0 ∧ x.v₂ ≠ 0 ∧ x.m ≠ 0 ∧ x.n ≠ 0 ∧ E.homogCubic K x.u₁ x.v₁ ≠ 0 := Iff.rfl

end ChartAndYDefs

/-- Canonical representative in `Y(K)` corresponding to `(x₁, x₂, z)` with `z ≠ 0` and
`z² = f(x₁) f(x₂)`. -/
noncomputable def yPoint (E : EllipticModelℤ) {K : Type*} [Field K] (x₁ x₂ z : K) (hz0 : z ≠ 0)
    (hz : z ^ 2 = (E.cubicPoly K).eval x₁ * (E.cubicPoly K).eval x₂) : KumPoint E K :=
  KumPoint.mk E x₁ 1 x₂ 1 ((E.cubicPoly K).eval x₁) z (by simp) (by simp)
    (fun h ↦ hz0 (congrArg Prod.snd h)) (by
      simp only [EllipticModelℤ.homogCubic_one_right]
      linear_combination (norm := ring) hz * (E.cubicPoly K).eval x₁)

lemma isY_yPoint (E : EllipticModelℤ) {K : Type*} [Field K] (x₁ x₂ z : K) (hz0 : z ≠ 0)
    (hz : z ^ 2 = (E.cubicPoly K).eval x₁ * (E.cubicPoly K).eval x₂) :
    isY (yPoint E x₁ x₂ z hz0 hz) := by
  have hf₁ : (E.cubicPoly K).eval x₁ ≠ 0 := fun h0 ↦
    hz0 (sq_eq_zero_iff.mp (by simpa [h0] using hz))
  rw [yPoint, KumPoint.mk, isY_mk']
  exact ⟨one_ne_zero, one_ne_zero, hf₁, hz0, by simpa using hf₁⟩

section YProps

variable {E : EllipticModelℤ} {K : Type*} [Field K]

lemma isY_iff_exists_coords (R : KumPoint E K) :
    isY R ↔ ∃ (x₁ x₂ z : K) (hz0 : z ≠ 0)
      (hz : z ^ 2 = (E.cubicPoly K).eval x₁ * (E.cubicPoly K).eval x₂),
      R = yPoint E x₁ x₂ z hz0 hz := by
  constructor
  · intro hR
    obtain ⟨x, rfl⟩ := Quotient.exists_rep R
    change isY (KumPoint.mk' E K x) at hR
    rw [isY_mk'] at hR
    rcases hR with ⟨hv₁, hv₂, hm, hn, hF₁⟩
    set x₁ := x.u₁ / x.v₁
    set x₂ := x.u₂ / x.v₂
    have hf₁ : (E.cubicPoly K).eval x₁ ≠ 0 := by
      intro h0; apply hF₁
      have : E.homogCubic K x.u₁ x.v₁ = x.v₁ ^ 4 * (E.cubicPoly K).eval x₁ := by
        simp only [EllipticModelℤ.homogCubic, EllipticModelℤ.eval_cubicPoly, x₁]
        field_simp [hv₁]
      rw [this, h0, mul_zero]
    set z := (E.cubicPoly K).eval x₁ * (x.v₁ ^ 2 * x.n) / (x.v₂ ^ 2 * x.m)
    have hz0 : z ≠ 0 := div_ne_zero (mul_ne_zero hf₁ (mul_ne_zero (pow_ne_zero 2 hv₁) hn))
      (mul_ne_zero (pow_ne_zero 2 hv₂) hm)
    have hz : z ^ 2 = (E.cubicPoly K).eval x₁ * (E.cubicPoly K).eval x₂ := by
      have heq := x.eq_equation
      simp only [EllipticModelℤ.homogCubic] at heq
      simp only [z, EllipticModelℤ.eval_cubicPoly, x₁, x₂]
      field_simp [hv₁, hv₂, hm]
      linear_combination (norm := ring)
        heq * (x.u₁ ^ 3 + (E.a : K) * x.u₁ * x.v₁ ^ 2 + (E.b : K) * x.v₁ ^ 3)
    refine ⟨x₁, x₂, z, hz0, hz, symm ?_⟩
    change KumPoint.mk E x₁ 1 x₂ 1 ((E.cubicPoly K).eval x₁) z _ _ _ _ = KumPoint.mk' E K x
    apply Quotient.sound
    refine kumSetoid_iff.mpr ⟨Units.mk0 x.v₁ hv₁, Units.mk0 x.v₂ hv₂,
      Units.mk0 (x.m / ((E.cubicPoly K).eval x₁ * x.v₁ ^ 2))
        (div_ne_zero hm (mul_ne_zero hf₁ (pow_ne_zero 2 hv₁))), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [KumRep.mk'_u₁, x₁, mul_div_cancel₀ _ hv₁]
    · simp [KumRep.mk'_v₁]
    · simp [KumRep.mk'_u₂, x₂, mul_div_cancel₀ _ hv₂]
    · simp [KumRep.mk'_v₂]
    · simp only [KumRep.mk'_m, Units.val_mk0]; field_simp [hv₁, hf₁]
    · simp only [KumRep.mk'_n, Units.val_mk0, z]; field_simp [hv₁, hv₂, hm, hf₁]
  · rintro ⟨x₁, x₂, z, hz0, hz, rfl⟩
    exact isY_yPoint E x₁ x₂ z hz0 hz

lemma isY_swap {R : KumPoint E K} :
    isY (KumPoint.swap K R) ↔ isY R := by
  obtain ⟨x, rfl⟩ := Quotient.exists_rep R
  change isY (KumPoint.mk' E K x.swap) ↔ isY (KumPoint.mk' E K x)
  simp only [isY_mk', KumRep.swap_v₁, KumRep.swap_v₂, KumRep.swap_m, KumRep.swap_n, KumRep.swap_u₁]
  have heq := x.eq_equation
  constructor <;> rintro ⟨ha, hb, hc, hd, hF⟩ <;> refine ⟨hb, ha, hd, hc, fun h0 ↦ ?_⟩
  · rw [h0, mul_zero] at heq
    rcases mul_eq_zero.mp heq.symm with hm2 | h0'
    · exact hd (sq_eq_zero_iff.mp hm2)
    · exact hF h0'
  · rw [h0, mul_zero] at heq
    rcases mul_eq_zero.mp heq with hn2 | h0'
    · exact hd (sq_eq_zero_iff.mp hn2)
    · exact hF h0'

end YProps

end ChartsAndY

/-! ## Density of `Y(ℚ_p)` in `Kum(E × E)(ℚ_p)` via Hensel's lemma -/

section DensityOfY

private lemma padic_prime_cast_ne_zero (p : ℕ) [Fact p.Prime] : (p : ℚ_[p]) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero

private lemma padic_prime_real_ne_zero (p : ℕ) [Fact p.Prime] : (p : ℝ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero

section PadicHelpers

variable {p : ℕ} [Fact p.Prime]

private lemma norm_mul_lt_of_lt_div_max {a b : ℚ_[p]} {δ : ℝ}
    (hb : ‖b‖ < δ / max ‖a‖ 1) : ‖a‖ * ‖b‖ < δ :=
  (mul_le_mul_of_nonneg_right (le_max_left ‖a‖ 1) (norm_nonneg b)).trans_lt
    ((mul_lt_mul_of_pos_left hb (by positivity)).trans_eq (mul_div_cancel₀ _ (by positivity)))

private lemma exists_pow_bound_coeff (Q : Polynomial ℚ_[p]) :
    ∃ k : ℕ, ∀ i, ‖Q.coeff i‖ ≤ (p : ℝ) ^ (k : ℤ) := by
  let B : ℝ := (Finset.range (Q.natDegree + 1)).sup'
    ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩ (fun i ↦ ‖Q.coeff i‖) + 1
  have hB : 0 < B := by
    have h0 : 0 ≤ (Finset.range (Q.natDegree + 1)).sup'
        ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩ (fun i ↦ ‖Q.coeff i‖) :=
      (norm_nonneg _).trans
        (Finset.le_sup' (fun i ↦ ‖Q.coeff i‖) (Finset.mem_range.mpr (Nat.zero_lt_succ _)))
    linarith
  obtain ⟨k, hk⟩ := PadicInt.exists_pow_neg_lt p (inv_pos.mpr hB)
  refine ⟨k, fun i ↦ ?_⟩
  by_cases hi : i < Q.natDegree + 1
  · have hle : ‖Q.coeff i‖ ≤ B :=
      (Finset.le_sup' (fun i ↦ ‖Q.coeff i‖) (Finset.mem_range.mpr hi)).trans (by linarith)
    have hpkpos : (0 : ℝ) < (p : ℝ) ^ (k : ℤ) :=
      zpow_pos (Nat.cast_pos.mpr (Fact.out : p.Prime).pos) _
    rw [zpow_neg, inv_lt_inv₀ hpkpos hB] at hk
    exact hle.trans hk.le
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), norm_zero]
    positivity

private lemma eval_coe_padicInt (G : Polynomial ℤ_[p]) (x : ℤ_[p]) :
    ((G.aeval x : ℤ_[p]) : ℚ_[p]) = (G.map PadicInt.Coe.ringHom).eval (x : ℚ_[p]) := by
  rw [Polynomial.aeval_def, Algebra.algebraMap_self, Polynomial.eval₂_id,
    ← PadicInt.Coe.ringHom_apply, ← Polynomial.eval_map_apply PadicInt.Coe.ringHom x,
    PadicInt.Coe.ringHom_apply]

private lemma exists_padic_root_near (P : Polynomial ℚ_[p]) (a : ℚ_[p])
    {ε : ℝ} {k m : ℕ}
    (hm : (p : ℝ) ^ (-(m : ℤ)) < ε)
    (hk : ∀ i, ‖(P.comp (C a + C ((p : ℚ_[p]) ^ m) * X)).coeff i‖ ≤ (p : ℝ) ^ (k : ℤ))
    (hHensel : ‖P.eval a‖ < (p : ℝ) ^ (-(k : ℤ) - 2 * (m : ℤ)) * ‖P.derivative.eval a‖ ^ 2) :
    ∃ z : ℚ_[p], P.eval z = 0 ∧ ‖z - a‖ < ε := by
  let L : Polynomial ℚ_[p] := C a + C ((p : ℚ_[p]) ^ m) * X
  let Q : Polynomial ℚ_[p] := P.comp L
  have hp0 : (p : ℚ_[p]) ≠ 0 := padic_prime_cast_ne_zero p
  have hpℝ : (p : ℝ) ≠ 0 := padic_prime_real_ne_zero p
  have hpk0 : (p : ℚ_[p]) ^ k ≠ 0 := pow_ne_zero k hp0
  have hlift_le : ∀ i, ‖(p : ℚ_[p]) ^ k * Q.coeff i‖ ≤ 1 := fun i ↦ by
    rw [norm_mul, Padic.norm_p_pow]
    calc (p : ℝ) ^ (-(k : ℤ)) * ‖Q.coeff i‖ ≤ (p : ℝ) ^ (-(k : ℤ)) * (p : ℝ) ^ (k : ℤ) := by
          gcongr; exact hk i
      _ = 1 := by rw [← zpow_add₀ hpℝ]; simp
  let F : Polynomial ℤ_[p] :=
    ∑ i ∈ Finset.range (Q.natDegree + 1),
      C (Padic.lift ((p : ℚ_[p]) ^ k * Q.coeff i) (hlift_le i)) * X ^ i
  have hFmap : F.map (PadicInt.Coe.ringHom (p := p)) = C ((p : ℚ_[p]) ^ k) * Q := by
    simp only [F, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
      Polynomial.map_X, PadicInt.Coe.ringHom_apply, PadicInt.coe_lift, C_mul, mul_assoc]
    rw [← Finset.mul_sum]
    exact congrArg (C ((p : ℚ_[p]) ^ k) * ·) Q.as_sum_range_C_mul_X_pow.symm
  have hnorm_F0 : ‖F.aeval (0 : ℤ_[p])‖ = (p : ℝ) ^ (-(k : ℤ)) * ‖P.eval a‖ := by
    rw [← PadicInt.norm_coe, eval_coe_padicInt, hFmap]
    simp [Q, L]
  have hnorm_Fd0 : ‖F.derivative.aeval (0 : ℤ_[p])‖ =
      (p : ℝ) ^ (-(k : ℤ)) * (‖P.derivative.eval a‖ * (p : ℝ) ^ (-(m : ℤ))) := by
    have h0 : ((0 : ℤ_[p]) : ℚ_[p]) = 0 := map_zero (PadicInt.Coe.ringHom (p := p))
    rw [← PadicInt.norm_coe, eval_coe_padicInt, ← derivative_map, hFmap, derivative_C_mul]
    simp only [Q, L, derivative_comp, derivative_add, derivative_C, zero_add,
      derivative_C_mul, derivative_X, mul_one, eval_mul, eval_C, eval_comp, eval_add,
      eval_X, h0, mul_zero, add_zero, norm_mul, Padic.norm_p_pow]
    ring
  have hh : ‖F.aeval (0 : ℤ_[p])‖ < ‖F.derivative.aeval (0 : ℤ_[p])‖ ^ 2 := by
    have hz : ∀ n : ℤ, ((p : ℝ) ^ n) ^ 2 = (p : ℝ) ^ (2 * n) := fun n ↦ by
      rw [sq, ← zpow_add₀ hpℝ]; congr 1; ring
    have hz3 : (p : ℝ) ^ (2 * -(k : ℤ)) * (p : ℝ) ^ (2 * -(m : ℤ)) =
        (p : ℝ) ^ (-(k : ℤ)) * (p : ℝ) ^ (-(k : ℤ) - 2 * (m : ℤ)) := by
      rw [← zpow_add₀ hpℝ, ← zpow_add₀ hpℝ]; congr 1; ring
    have hpow : ((p : ℝ) ^ (-(k : ℤ)) * (‖P.derivative.eval a‖ * (p : ℝ) ^ (-(m : ℤ)))) ^ 2 =
        (p : ℝ) ^ (-(k : ℤ)) * ((p : ℝ) ^ (-(k : ℤ) - 2 * (m : ℤ)) * ‖P.derivative.eval a‖ ^ 2) := by
      rw [mul_pow, mul_pow, hz, hz]
      calc _ = (p : ℝ) ^ (2 * -(k : ℤ)) * (p : ℝ) ^ (2 * -(m : ℤ)) *
          ‖P.derivative.eval a‖ ^ 2 := by ring
        _ = _ := by rw [hz3]; ring
    rw [hnorm_F0, hnorm_Fd0, hpow]
    exact mul_lt_mul_of_pos_left hHensel (zpow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _)
  obtain ⟨w, hw0, _⟩ := hensels_lemma hh
  refine ⟨a + (p : ℚ_[p]) ^ m * (w : ℚ_[p]), ?_, ?_⟩
  · have hcoe : ((F.aeval w : ℤ_[p]) : ℚ_[p]) = 0 := by simp [hw0]
    rw [eval_coe_padicInt, hFmap] at hcoe
    simp only [eval_mul, eval_C, Q, L, eval_comp, eval_add, eval_X] at hcoe
    exact (mul_eq_zero.mp hcoe).resolve_left hpk0
  · rw [add_sub_cancel_left, norm_mul, Padic.norm_p_pow]
    exact (mul_le_of_le_one_right (by positivity) (by rw [PadicInt.norm_coe]; exact w.norm_le_one)).trans_lt hm

private lemma exists_nonzero_padic_near (a : ℚ_[p]) {δ : ℝ} (hδ : 0 < δ) :
    ∃ a' : ℚ_[p], a' ≠ 0 ∧ ‖a' - a‖ < δ := by
  by_cases ha : a = 0
  · obtain ⟨r, hr⟩ := PadicInt.exists_pow_neg_lt p hδ
    exact ⟨(p : ℚ_[p]) ^ r, pow_ne_zero r (padic_prime_cast_ne_zero p),
      by simpa [ha, Padic.norm_p_pow] using hr⟩
  · exact ⟨a, ha, by simpa using hδ⟩

end PadicHelpers

section DensityHelpers

variable (E : EllipticModelℤ) {p : ℕ} [Fact p.Prime]

open scoped Classical in
private lemma exists_cubicPoly_ne_zero_near
    (a : ℚ_[p]) {δ : ℝ} (hδ : 0 < δ) :
    ∃ a' : ℚ_[p], (E.cubicPoly ℚ_[p]).eval a' ≠ 0 ∧ ‖a' - a‖ < δ := by
  obtain ⟨r, hr⟩ := PadicInt.exists_pow_neg_lt p hδ
  let f : ℕ → ℚ_[p] := fun j ↦ a + (p : ℚ_[p]) ^ r * (j : ℚ_[p])
  let S : Finset ℚ_[p] := (Finset.range 4).image f
  have hinj : Set.InjOn f (Finset.range 4) := fun i _ j _ hij ↦ by
    have : (i : ℚ_[p]) = (j : ℚ_[p]) :=
      mul_left_cancel₀ (pow_ne_zero r (padic_prime_cast_ne_zero p)) (add_left_cancel hij)
    exact_mod_cast this
  have hroots : (E.cubicPoly ℚ_[p]).roots.toFinset.card ≤ 3 := by
    have hdeg : (E.cubicPoly ℚ_[p]).natDegree ≤ 3 := by unfold EllipticModelℤ.cubicPoly; compute_degree!
    exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans hdeg)
  have hnot : ¬ S ⊆ (E.cubicPoly ℚ_[p]).roots.toFinset := fun hsub ↦ by
    have := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn hinj, Finset.card_range] at this
    omega
  obtain ⟨a', ha'S, ha'not⟩ := Finset.not_subset.mp hnot
  rcases Finset.mem_image.mp ha'S with ⟨j, _, rfl⟩
  refine ⟨f j, fun hev ↦ ha'not ?_, ?_⟩
  · rwa [Multiset.mem_toFinset, Polynomial.mem_roots (E.cubicPoly_ne_zero ℚ_[p])]
  · simp only [f, add_sub_cancel_left, norm_mul, Padic.norm_p_pow]
    exact (mul_le_of_le_one_right (by positivity)
      (by simpa using Padic.norm_int_le_one (p := p) j)).trans_lt hr

private lemma exists_homogCubic_ne_zero_near
    (u₂ v₂ : ℚ_[p]) (huv₂ : (u₂, v₂) ≠ 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ u₂' v₂' : ℚ_[p], v₂' ≠ 0 ∧ E.homogCubic ℚ_[p] u₂' v₂' ≠ 0 ∧
      ‖u₂' - u₂‖ < δ ∧ ‖v₂' - v₂‖ < δ := by
  by_cases hv₂ : v₂ = 0
  · have hu₂ : u₂ ≠ 0 := fun hu0 ↦ huv₂ (Prod.ext hu0 hv₂)
    have hcont : ContinuousAt (fun v : ℚ_[p] ↦ 1 + (E.a : ℚ_[p]) * v ^ 2 + (E.b : ℚ_[p]) * v ^ 3) 0 :=
      Continuous.continuousAt (by fun_prop)
    obtain ⟨δ', hδ', hball⟩ := Metric.continuousAt_iff.mp hcont 1 zero_lt_one
    obtain ⟨r₂, hr₂⟩ := PadicInt.exists_pow_neg_lt p (lt_min (div_pos hδ (by positivity : (0 : ℝ) < max ‖u₂‖ 1)) hδ')
    let v'' := (p : ℚ_[p]) ^ r₂
    have hv''_nz : v'' ≠ 0 := pow_ne_zero r₂ (padic_prime_cast_ne_zero p)
    have hne'' : 1 + (E.a : ℚ_[p]) * v'' ^ 2 + (E.b : ℚ_[p]) * v'' ^ 3 ≠ 0 := fun h0 ↦ by
      have hv''_small : ‖v''‖ < δ' := by
        rw [Padic.norm_p_pow]; exact hr₂.trans_le (min_le_right _ _)
      have := hball (by simpa [dist_eq_norm] using hv''_small)
      rw [h0] at this; simp [dist_eq_norm] at this
    refine ⟨u₂, u₂ * v'', mul_ne_zero hu₂ hv''_nz, ?_, by simpa using hδ, ?_⟩
    · rw [show E.homogCubic ℚ_[p] u₂ (u₂ * v'') = u₂ ^ 4 * E.homogCubic ℚ_[p] 1 v'' by
        simpa [mul_one] using E.homogCubic_smul ℚ_[p] u₂ 1 v'']
      exact mul_ne_zero (pow_ne_zero 4 hu₂) (by simpa [EllipticModelℤ.homogCubic] using mul_ne_zero hv''_nz hne'')
    · rw [hv₂, sub_zero, norm_mul]
      exact norm_mul_lt_of_lt_div_max (by rw [Padic.norm_p_pow]; exact hr₂.trans_le (min_le_left _ _))
  · obtain ⟨u', hfu', hu'⟩ := exists_cubicPoly_ne_zero_near E (u₂ / v₂)
      (div_pos hδ (by positivity : (0 : ℝ) < max ‖v₂‖ 1))
    refine ⟨v₂ * u', v₂, hv₂, ?_, ?_, by simpa using hδ⟩
    · rw [show E.homogCubic ℚ_[p] (v₂ * u') v₂ = v₂ ^ 4 * E.homogCubic ℚ_[p] u' 1 by
        simpa using E.homogCubic_smul ℚ_[p] v₂ u' 1]
      exact mul_ne_zero (pow_ne_zero 4 hv₂) (by simpa using hfu')
    · rw [show v₂ * u' - u₂ = v₂ * (u' - u₂ / v₂) by field_simp [hv₂], norm_mul]
      exact norm_mul_lt_of_lt_div_max hu'

private lemma dense_Y_from_n_eq_one
    (x₀ : KumRep E ℚ_[p]) (hn1 : x₀.n = 1)
    {U : Set (KumPoint E ℚ_[p])} (hU : IsOpen U) (hx₀U : KumPoint.mk' E ℚ_[p] x₀ ∈ U) :
    (U ∩ {R : KumPoint E ℚ_[p] | isY R}).Nonempty := by
  have heq1 : E.homogCubic ℚ_[p] x₀.u₁ x₀.v₁ = x₀.m ^ 2 * E.homogCubic ℚ_[p] x₀.u₂ x₀.v₂ := by
    simpa [hn1] using x₀.eq_equation
  by_cases halready : x₀.m ≠ 0 ∧ E.homogCubic ℚ_[p] x₀.u₂ x₀.v₂ ≠ 0
  · have hF₁ : E.homogCubic ℚ_[p] x₀.u₁ x₀.v₁ ≠ 0 := by
      rw [heq1]; exact mul_ne_zero (pow_ne_zero 2 halready.1) halready.2
    exact ⟨KumPoint.mk' E ℚ_[p] x₀, hx₀U, E.v_ne_zero_of_homogCubic_ne_zero hF₁,
      E.v_ne_zero_of_homogCubic_ne_zero halready.2, halready.1, by simp [hn1], hF₁⟩
  · have hF₁0 : E.homogCubic ℚ_[p] x₀.u₁ x₀.v₁ = 0 := by
      rw [heq1]
      by_cases hm0 : x₀.m = 0
      · simp [hm0]
      · have hF₂0 : E.homogCubic ℚ_[p] x₀.u₂ x₀.v₂ = 0 := by_contra fun h ↦ halready ⟨hm0, h⟩
        simp [hF₂0]
    have hVopen : IsOpen (KumPoint.mk' E ℚ_[p] ⁻¹' U) := hU.preimage (KumPoint.continuous_mk' E p)
    rw [KumPoint.instTopologicalSpaceKumRep, isOpen_induced_iff] at hVopen
    rcases hVopen with ⟨W, hWopen, hW⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hWopen x₀.1 (by
      have : x₀ ∈ KumPoint.mk' E ℚ_[p] ⁻¹' U := hx₀U
      rwa [← hW] at this)
    have hpert : ∀ (P₀ : Polynomial ℚ_[p]) (ξ₀ : ℚ_[p]) (ε₁ : ℝ), 0 < ε₁ →
        P₀.eval ξ₀ = 0 → P₀.derivative.eval ξ₀ ≠ 0 →
        (∀ ξ, ‖ξ - ξ₀‖ < ε₁ → ∃ u₁' v₁' : ℚ_[p],
          (u₁', v₁') ≠ 0 ∧ E.homogCubic ℚ_[p] u₁' v₁' = P₀.eval ξ ∧
          ‖u₁' - x₀.u₁‖ < ε ∧ ‖v₁' - x₀.v₁‖ < ε) →
        (U ∩ {R : KumPoint E ℚ_[p] | isY R}).Nonempty := by
      intro P₀ ξ₀ ε₁ hε₁ hP₀ hdP₀ hε_u₁v₁
      obtain ⟨m, hm⟩ := PadicInt.exists_pow_neg_lt p hε₁
      let Q₀ := P₀.comp (C ξ₀ + C ((p : ℚ_[p]) ^ m) * X)
      obtain ⟨k, hk⟩ := exists_pow_bound_coeff Q₀
      let rhsBound : ℝ := min 1 ((p : ℝ) ^ (-(k : ℤ) - 2 * (m : ℤ)) * ‖P₀.derivative.eval ξ₀‖ ^ 2)
      have hrhsBound : 0 < rhsBound :=
        lt_min zero_lt_one (mul_pos (zpow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _)
          (pow_pos (norm_pos_iff.mpr hdP₀) 2))
      let rhsFun : ℚ_[p] × ℚ_[p] × ℚ_[p] → ℚ_[p] := fun t ↦ t.1 ^ 2 * E.homogCubic ℚ_[p] t.2.1 t.2.2
      have hrhsCont : ContinuousAt rhsFun (x₀.m, x₀.u₂, x₀.v₂) :=
        Continuous.continuousAt (by dsimp only [rhsFun, EllipticModelℤ.homogCubic]; fun_prop)
      have hrhs0 : rhsFun (x₀.m, x₀.u₂, x₀.v₂) = 0 := by
        dsimp only [rhsFun]; rw [← heq1, hF₁0]
      obtain ⟨δ, hδpos, hδball⟩ := Metric.continuousAt_iff.mp hrhsCont rhsBound hrhsBound
      obtain ⟨m', hm'0, hm'dist⟩ := exists_nonzero_padic_near x₀.m (lt_min hε hδpos)
      obtain ⟨u₂', v₂', hv₂'0, hF₂'0, hu₂'dist, hv₂'dist⟩ :=
        exists_homogCubic_ne_zero_near E x₀.u₂ x₀.v₂ x₀.uv₂_ne_zero (lt_min hε hδpos)
      set c := m' ^ 2 * E.homogCubic ℚ_[p] u₂' v₂'
      have hc_small : ‖c‖ < rhsBound := by
        have hdist : dist (m', u₂', v₂') (x₀.m, x₀.u₂, x₀.v₂) < δ := by
          rw [Prod.dist_eq, max_lt_iff, Prod.dist_eq, max_lt_iff]
          simp only [dist_eq_norm]
          exact ⟨hm'dist.trans_le (min_le_right _ _),
            hu₂'dist.trans_le (min_le_right _ _), hv₂'dist.trans_le (min_le_right _ _)⟩
        simpa [rhsFun, hrhs0, dist_eq_norm, c] using hδball hdist
      let P : Polynomial ℚ_[p] := P₀ - C c
      have hP_hk : ∀ i, ‖(P.comp (C ξ₀ + C ((p : ℚ_[p]) ^ m) * X)).coeff i‖ ≤ (p : ℝ) ^ (k : ℤ) := by
        intro i
        rw [show P.comp (C ξ₀ + C ((p : ℚ_[p]) ^ m) * X) = Q₀ - C c by
          simp [P, Q₀, Polynomial.sub_comp], coeff_sub]
        rcases eq_or_ne i 0 with rfl | hi
        · simp only [coeff_C_zero, sub_eq_add_neg]
          refine (Padic.nonarchimedean _ _).trans (max_le (hk 0) ?_)
          rw [norm_neg]
          exact (hc_small.trans_le (min_le_left _ _)).le.trans
            (one_le_zpow₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le) (Int.natCast_nonneg k))
        · simp only [coeff_C_of_ne_zero hi, sub_zero]; exact hk i
      have hP_eval : ‖P.eval ξ₀‖ < (p : ℝ) ^ (-(k : ℤ) - 2 * (m : ℤ)) * ‖P.derivative.eval ξ₀‖ ^ 2 := by
        simpa [P, hP₀] using hc_small.trans_le (min_le_right _ _)
      obtain ⟨ξ', hPξ', hξ'dist⟩ := exists_padic_root_near P ξ₀ hm hP_hk hP_eval
      obtain ⟨u₁', v₁', huv₁'0, hF₁'eq, hu₁'dist, hv₁'dist⟩ := hε_u₁v₁ ξ' hξ'dist
      have hF₁' : E.homogCubic ℚ_[p] u₁' v₁' = m' ^ 2 * E.homogCubic ℚ_[p] u₂' v₂' := by
        have : P.eval ξ' = P₀.eval ξ' - c := by simp [P]
        rw [hF₁'eq]; exact sub_eq_zero.mp (this.symm.trans hPξ')
      have hF₁'0 : E.homogCubic ℚ_[p] u₁' v₁' ≠ 0 := by
        rw [hF₁']; exact mul_ne_zero (pow_ne_zero 2 hm'0) hF₂'0
      let x' : KumRep E ℚ_[p] :=
        KumRep.mk' u₁' v₁' u₂' v₂' m' 1 huv₁'0 (fun h ↦ hv₂'0 (congrArg Prod.snd h))
          (fun h ↦ hm'0 (congrArg Prod.fst h)) (by simpa using hF₁')
      have hx'dist : dist x'.1 x₀.1 < ε := by
        repeat rw [Prod.dist_eq, max_lt_iff]
        simp only [dist_eq_norm]
        exact ⟨⟨hu₁'dist, hv₁'dist⟩,
          ⟨⟨hu₂'dist.trans_le (min_le_left _ _), hv₂'dist.trans_le (min_le_left _ _)⟩,
           ⟨hm'dist.trans_le (min_le_left _ _), show ‖(1 : ℚ_[p]) - x₀.n‖ < ε by simp [hn1, hε]⟩⟩⟩
      exact ⟨KumPoint.mk' E ℚ_[p] x', show x' ∈ KumPoint.mk' E ℚ_[p] ⁻¹' U from
          by rw [← hW]; exact hball hx'dist,
        E.v_ne_zero_of_homogCubic_ne_zero hF₁'0, hv₂'0, hm'0, one_ne_zero, hF₁'0⟩
    by_cases hv₁0 : x₀.v₁ = 0
    · have hu₁0 : x₀.u₁ ≠ 0 := fun h ↦ x₀.uv₁_ne_zero (Prod.ext h hv₁0)
      have hroot : (E.invCubicPoly ℚ_[p]).eval 0 = 0 := by simp
      refine hpert (C (x₀.u₁ ^ 4) * E.invCubicPoly ℚ_[p]) 0 (ε / max ‖x₀.u₁‖ 1) (div_pos hε (by positivity))
        (by simp [hroot]) (by rw [derivative_C_mul]; simp [pow_ne_zero 4 hu₁0,
          E.invCubicPoly_deriv_ne_zero_of_root hroot]) fun ξ hξ ↦
        ⟨x₀.u₁, x₀.u₁ * ξ, fun h ↦ hu₁0 (congrArg Prod.fst h),
          by simpa [mul_one] using E.homogCubic_smul ℚ_[p] x₀.u₁ 1 ξ, by simpa using hε,
          by rw [hv₁0, sub_zero, norm_mul]; exact norm_mul_lt_of_lt_div_max (by simpa using hξ)⟩
    · have hroot : (E.cubicPoly ℚ_[p]).eval (x₀.u₁ / x₀.v₁) = 0 := by
        have hsmul : E.homogCubic ℚ_[p] (x₀.v₁ * (x₀.u₁ / x₀.v₁)) (x₀.v₁ * 1) =
            x₀.v₁ ^ 4 * (E.cubicPoly ℚ_[p]).eval (x₀.u₁ / x₀.v₁) := by
          simpa using E.homogCubic_smul ℚ_[p] x₀.v₁ (x₀.u₁ / x₀.v₁) 1
        rw [mul_div_cancel₀ _ hv₁0, mul_one, hF₁0] at hsmul
        exact (mul_eq_zero.mp hsmul.symm).resolve_left (pow_ne_zero 4 hv₁0)
      refine hpert (C (x₀.v₁ ^ 4) * E.cubicPoly ℚ_[p]) (x₀.u₁ / x₀.v₁) (ε / max ‖x₀.v₁‖ 1)
        (div_pos hε (by positivity)) (by simp [hroot])
        (by rw [derivative_C_mul]; simp [pow_ne_zero 4 hv₁0, E.cubicPoly_deriv_ne_zero_of_root hroot])
        fun ξ hξ ↦
        ⟨x₀.v₁ * ξ, x₀.v₁, fun h ↦ hv₁0 (congrArg Prod.snd h),
          by simpa [mul_one] using E.homogCubic_smul ℚ_[p] x₀.v₁ ξ 1,
          by rw [show x₀.v₁ * ξ - x₀.u₁ = x₀.v₁ * (ξ - x₀.u₁ / x₀.v₁) by field_simp [hv₁0], norm_mul]
             exact norm_mul_lt_of_lt_div_max hξ, by simpa using hε⟩

end DensityHelpers

/-- `Y(ℚ_p)` is dense in `Kum(E × E)(ℚ_p)` for every prime `p` (including `p = 2`). -/
theorem dense_Y_kumPoint (E : EllipticModelℤ) (p : ℕ) [Fact p.Prime] :
    Dense {R : KumPoint E ℚ_[p] | isY R} := by
  rw [dense_iff_inter_open]
  intro U hU ⟨R₀, hR₀U⟩
  obtain ⟨x₀, rfl⟩ := Quotient.exists_rep R₀
  change KumPoint.mk' E ℚ_[p] x₀ ∈ U at hR₀U
  have hscale : ∀ (y : KumRep E ℚ_[p]) (hy : y.n ≠ 0) {V : Set (KumPoint E ℚ_[p])},
      IsOpen V → KumPoint.mk' E ℚ_[p] y ∈ V → (V ∩ {R | isY R}).Nonempty := by
    intro y hy V hV hyV
    let y₁ : KumRep E ℚ_[p] := ((1 : ℚ_[p]ˣ), (1 : ℚ_[p]ˣ), (Units.mk0 y.n hy)⁻¹) • y
    have hy₁n : y₁.n = 1 := by simp [y₁, inv_mul_cancel₀ hy]
    have hy₁_eq : KumPoint.mk' E ℚ_[p] y₁ = KumPoint.mk' E ℚ_[p] y := by
      symm; refine Quotient.sound ⟨(1, 1, Units.mk0 y.n hy), ?_⟩
      change ((1 : ℚ_[p]ˣ), (1 : ℚ_[p]ˣ), Units.mk0 y.n hy) • y₁ = y
      dsimp only [y₁]; rw [← mul_smul]
      simp only [Prod.mk_mul_mk, one_mul, mul_inv_cancel]
      exact one_smul _ _
    exact dense_Y_from_n_eq_one E y₁ hy₁n hV (hy₁_eq ▸ hyV)
  by_cases hn0 : x₀.n = 0
  · have hm0 : x₀.swap.n ≠ 0 := fun h ↦ x₀.mn_ne_zero (Prod.ext h hn0)
    obtain ⟨R', hR'U₁, hR'Y⟩ := hscale x₀.swap hm0 (hU.preimage (KumPoint.continuous_swap E p))
      (by simpa using hR₀U)
    exact ⟨KumPoint.swap ℚ_[p] R', hR'U₁, isY_swap.mpr hR'Y⟩
  · exact hscale x₀ hn0 hU hR₀U

end DensityOfY

/-! ## Quotient maps `kumQuot` (`q_d`), `[16, Lemma 3.16]`, continuity, and compatibility -/

section KumQuot

section KumQuotDef

variable (E : EllipticModelℤ) {K : Type*} [Field K]

lemma equation_twistCurve_iff (d x y : K) :
    (E.twistCurve d).toAffine.Equation x y ↔
      y ^ 2 = x ^ 3 + (E.a : K) * d ^ 2 * x + (E.b : K) * d ^ 3 := by
  simp [EllipticModelℤ.twistCurve, WeierstrassCurve.Affine.equation_iff]

lemma homogCubic_div_of_twist_equation {d : K}
    (hd : d ≠ 0) {x y : K} (h : (E.twistCurve d).toAffine.Equation x y) :
    E.homogCubic K (x / d) 1 = y ^ 2 / d ^ 3 := by
  rw [equation_twistCurve_iff] at h
  simp only [EllipticModelℤ.homogCubic_one_right, EllipticModelℤ.eval_cubicPoly]
  field_simp [hd]
  linear_combination (norm := ring) h.symm

lemma two_nsmul_eq_zero_of_y_eq_zero [DecidableEq K]
    {d x y : K} (h : (E.twistCurve d).toAffine.Nonsingular x y) (hy : y = 0) :
    2 • (WeierstrassCurve.Affine.Point.some x y h) = 0 := by
  rw [two_nsmul]
  refine WeierstrassCurve.Affine.Point.add_self_of_Y_eq ?_
  simp [WeierstrassCurve.Affine.negY, EllipticModelℤ.twistCurve, hy]

lemma y_ne_zero_of_two_nsmul_ne_zero [DecidableEq K]
    {d : K} {P : (E.twistCurve d).toAffine.Point} (hP : 2 • P ≠ 0) :
    ∃ (x y : K) (h : (E.twistCurve d).toAffine.Nonsingular x y),
      P = .some x y h ∧ y ≠ 0 := by
  cases P with
  | zero =>
    exact absurd (by rw [← WeierstrassCurve.Affine.Point.zero_def, nsmul_zero]) hP
  | some x y h =>
    exact ⟨x, y, h, rfl, fun hy ↦ hP (two_nsmul_eq_zero_of_y_eq_zero E h hy)⟩

lemma two_nsmul_some_ne_zero_of_y_ne_zero [DecidableEq K]
    (h2 : (2 : K) ≠ 0) {d x y : K}
    (h : (E.twistCurve d).toAffine.Nonsingular x y) (hy : y ≠ 0) :
    2 • (WeierstrassCurve.Affine.Point.some x y h) ≠ 0 := by
  rw [two_nsmul]
  have hneg : y ≠ (E.twistCurve d).toAffine.negY x y := by
    simp only [WeierstrassCurve.Affine.negY, EllipticModelℤ.twistCurve]
    intro heq; apply hy
    exact (mul_eq_zero.mp (by linear_combination (norm := ring) heq : (2 : K) * y = 0)).resolve_left h2
  rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne hneg]
  exact WeierstrassCurve.Affine.Point.some_ne_zero _

open scoped Classical in
/-- The rational quotient map `q_d : E_d × E_d ⇢ Kum(E × E)` sending `((X₁, Y₁), (X₂, Y₂))`
(with `Y₁ ≠ 0, Y₂ ≠ 0`, i.e. on `(E_d \ E_d[2])²`) to `[X₁/d : 1; X₂/d : 1; Y₁ : Y₂]`. -/
noncomputable def kumQuot (d : K) (hd : d ≠ 0)
    (P Q : (E.twistCurve d).toAffine.Point) : KumPoint E K :=
  match P, Q with
  | .some x₁ y₁ h₁, .some x₂ y₂ h₂ =>
    if hy : y₁ ≠ 0 ∧ y₂ ≠ 0 then
      KumPoint.mk E (x₁ / d) 1 (x₂ / d) 1 y₁ y₂ (by simp) (by simp)
        (fun h ↦ hy.1 (congrArg Prod.fst h)) (by
          rw [homogCubic_div_of_twist_equation E hd h₁.left,
            homogCubic_div_of_twist_equation E hd h₂.left]
          ring)
    else
      KumPoint.defaultPoint E K
  | _, _ => KumPoint.defaultPoint E K

lemma kumQuot_some {d : K} (hd : d ≠ 0)
    {x₁ y₁ x₂ y₂ : K} {h₁ : (E.twistCurve d).toAffine.Nonsingular x₁ y₁}
    {h₂ : (E.twistCurve d).toAffine.Nonsingular x₂ y₂} (hy₁ : y₁ ≠ 0) (hy₂ : y₂ ≠ 0) :
    kumQuot E d hd (.some x₁ y₁ h₁) (.some x₂ y₂ h₂) =
      KumPoint.mk E (x₁ / d) 1 (x₂ / d) 1 y₁ y₂ (by simp) (by simp)
        (fun h ↦ hy₁ (congrArg Prod.fst h)) (by
          rw [homogCubic_div_of_twist_equation E hd h₁.left,
            homogCubic_div_of_twist_equation E hd h₂.left]
          ring) := by
  classical
  simp [kumQuot, hy₁, hy₂]

/-- `[16, Lemma 3.16]`: Every point `R ∈ Y(K)` is in the image of `q_d : (E_d \ E_d[2])² → Y`
for `d = f(x₁) ≠ 0`, `T = (d x₁, d²)`, `U = (d x₂, d z)`. -/
theorem lemma_3_16 [CharZero K] [DecidableEq K]
    {R : KumPoint E K} (hR : isY R) :
    ∃ (d : K) (hd : d ≠ 0) (T U : (E.twistCurve d).toAffine.Point),
      2 • T ≠ 0 ∧ 2 • U ≠ 0 ∧ kumQuot E d hd T U = R := by
  rw [isY_iff_exists_coords] at hR
  rcases hR with ⟨x₁, x₂, z, hz0, hz, rfl⟩
  set d := (E.cubicPoly K).eval x₁
  have hd : d ≠ 0 := fun hd0 ↦ hz0 (sq_eq_zero_iff.mp (by simpa [hd0] using hz))
  have : (E.twistCurve d).IsElliptic := E.isElliptic_twist_of_charZero hd
  have heqT : (E.twistCurve d).toAffine.Equation (d * x₁) (d ^ 2) := by
    rw [equation_twistCurve_iff]
    have hd' : d = x₁ ^ 3 + (E.a : K) * x₁ + (E.b : K) := by simp [d]
    linear_combination (norm := ring) d ^ 3 * hd'
  have heqU : (E.twistCurve d).toAffine.Equation (d * x₂) (d * z) := by
    rw [equation_twistCurve_iff]
    have hd' : d * (x₂ ^ 3 + (E.a : K) * x₂ + (E.b : K)) = z ^ 2 := by simpa [d] using hz.symm
    linear_combination (norm := ring) -d ^ 2 * hd'
  let T : (E.twistCurve d).toAffine.Point := WeierstrassCurve.Affine.Point.mk heqT
  let U : (E.twistCurve d).toAffine.Point := WeierstrassCurve.Affine.Point.mk heqU
  have hd2 : d ^ 2 ≠ 0 := pow_ne_zero 2 hd
  have hdz : d * z ≠ 0 := mul_ne_zero hd hz0
  refine ⟨d, hd, T, U, two_nsmul_some_ne_zero_of_y_ne_zero E two_ne_zero _ hd2,
    two_nsmul_some_ne_zero_of_y_ne_zero E two_ne_zero _ hdz, ?_⟩
  change kumQuot E d hd (.some (d * x₁) (d ^ 2) _) (.some (d * x₂) (d * z) _) =
    yPoint E x₁ x₂ z hz0 hz
  rw [kumQuot_some E hd hd2 hdz]
  apply Quotient.sound
  refine kumSetoid_iff.mpr ⟨1, 1, (Units.mk0 d hd)⁻¹, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [KumRep.mk'_u₁, mul_div_cancel_left₀ _ hd]
  · simp [KumRep.mk'_v₁]
  · simp [KumRep.mk'_u₂, mul_div_cancel_left₀ _ hd]
  · simp [KumRep.mk'_v₂]
  · simp [KumRep.mk'_m, d, field]
  · simp [KumRep.mk'_n, field, hd]

end KumQuotDef

/-! ### Continuity of `kumQuot` on `(E_d \ E_d[2])(ℚ_p)²` -/

section Continuity

open scoped Classical

variable (E : EllipticModelℤ)

private lemma pointToProj_mem_v2_iff {p : ℕ} [Fact p.Prime] {d : ℚ_[p]}
    (P : (E.twistCurve d).toAffine.Point) :
    pointToProj (E.twistCurve d) P ∈
      Projectivization.mk' ℚ_[p] '' {v : {v : Fin 3 → ℚ_[p] // v ≠ 0} | v.1 1 ≠ 0 ∧ v.1 2 ≠ 0} ↔
      2 • P ≠ 0 := by
  cases P with
  | zero =>
    rw [← WeierstrassCurve.Affine.Point.zero_def, nsmul_zero]
    simp only [pointToProj, ne_eq, not_true_eq_false, iff_false, mem_image,
      mem_ofPred_eq, not_exists, not_and]
    rintro ⟨v, hv⟩ ⟨_, hv2⟩ heq
    change Projectivization.mk ℚ_[p] v hv = Projectivization.mk ℚ_[p] ![0, 1, 0] _ at heq
    rw [Projectivization.mk_eq_mk_iff] at heq
    rcases heq with ⟨c, hc⟩
    exact hv2 (by simpa using (congr_fun hc 2).symm)
  | some x y h =>
    constructor
    · rintro ⟨⟨v, hv⟩, ⟨hv1, _⟩, heq⟩
      change Projectivization.mk ℚ_[p] v hv = Projectivization.mk ℚ_[p] ![x, y, 1] _ at heq
      rw [Projectivization.mk_eq_mk_iff] at heq
      rcases heq with ⟨c, hc⟩
      have hy : y ≠ 0 := fun hy0 ↦ hv1 <| by
        simpa [Units.smul_def, smul_eq_mul, hy0] using (congr_fun hc 1).symm
      exact two_nsmul_some_ne_zero_of_y_ne_zero E two_ne_zero h hy
    · intro h2
      obtain ⟨_, _, _, hEq, hy'⟩ := y_ne_zero_of_two_nsmul_ne_zero E h2
      have hy : y ≠ 0 := by cases hEq; exact hy'
      exact ⟨⟨![x, y, 1], vec_xy1_ne_zero x y⟩, ⟨by simp [hy], by simp⟩, rfl⟩

lemma isOpen_nonTwoTorsion (p : ℕ) [Fact p.Prime] (d : ℚ_[p]) :
    IsOpen {P : (E.twistCurve d).toAffine.Point | 2 • P ≠ 0} := by
  let V₂ : Set {v : Fin 3 → ℚ_[p] // v ≠ 0} := {v | v.1 1 ≠ 0 ∧ v.1 2 ≠ 0}
  have hV₂open : IsOpen V₂ :=
    (isOpen_ne.preimage ((continuous_apply 1).comp continuous_subtype_val)).inter
      (isOpen_ne.preimage ((continuous_apply 2).comp continuous_subtype_val))
  have hpre : {P : (E.twistCurve d).toAffine.Point | 2 • P ≠ 0} =
      pointToProj (E.twistCurve d) ⁻¹' (Projectivization.mk' ℚ_[p] '' V₂) := by
    ext P; exact (pointToProj_mem_v2_iff E P).symm
  rw [hpre]
  exact (Projectivization.isOpenMap_mk' V₂ hV₂open).preimage continuous_induced_dom

private lemma continuous_nonTwoTorsion_coords (p : ℕ) [Fact p.Prime]
    (d : ℚ_[p]) :
    Continuous (fun P : {P : (E.twistCurve d).toAffine.Point // 2 • P ≠ 0} ↦
      match P.1 with
      | 0 => (0, 0)
      | .some x y _ => (x, y)) := by
  let V₂ : Type _ := {v : {v : Fin 3 → ℚ_[p] // v ≠ 0} // v.1 1 ≠ 0 ∧ v.1 2 ≠ 0}
  let U₂ : Type _ := {q : ℙ ℚ_[p] (Fin 3 → ℚ_[p]) //
    q ∈ Projectivization.mk' ℚ_[p] '' {v : {v : Fin 3 → ℚ_[p] // v ≠ 0} | v.1 1 ≠ 0 ∧ v.1 2 ≠ 0}}
  let q₂ : V₂ → U₂ := fun v ↦ ⟨Projectivization.mk' ℚ_[p] v.1, v.1, v.2, rfl⟩
  have hV₂open : IsOpen {v : {v : Fin 3 → ℚ_[p] // v ≠ 0} | v.1 1 ≠ 0 ∧ v.1 2 ≠ 0} :=
    (isOpen_ne.preimage ((continuous_apply 1).comp continuous_subtype_val)).inter
      (isOpen_ne.preimage ((continuous_apply 2).comp continuous_subtype_val))
  have hq₂ : IsOpenQuotientMap q₂ := by
    constructor
    · rintro ⟨q, v, hv, rfl⟩; exact ⟨⟨v, hv⟩, rfl⟩
    · exact ((Projectivization.continuous_mk').comp continuous_subtype_val).subtype_mk _
    · intro W hW
      rw [isOpen_induced_iff] at hW
      rcases hW with ⟨W', hW', rfl⟩
      have himg : q₂ '' (Subtype.val ⁻¹' W') =
          Subtype.val ⁻¹' (Projectivization.mk' ℚ_[p] ''
            (W' ∩ {v : {v : Fin 3 → ℚ_[p] // v ≠ 0} | v.1 1 ≠ 0 ∧ v.1 2 ≠ 0})) := by
        ext ⟨q, hq⟩
        simp only [mem_image, mem_preimage, mem_inter_iff, mem_ofPred_eq]
        exact ⟨fun ⟨v, hvW', hEq⟩ ↦ ⟨v.1, ⟨hvW', v.2⟩, congrArg Subtype.val hEq⟩,
          fun ⟨v, ⟨hvW', hv12⟩, hEq⟩ ↦ ⟨⟨v, hv12⟩, hvW', Subtype.ext hEq⟩⟩
      rw [himg]
      exact (Projectivization.isOpenMap_mk' _ (hW'.inter hV₂open)).preimage continuous_subtype_val
  let fU₂ : U₂ → ℚ_[p] × ℚ_[p] := fun q ↦ (q.1.rep 0 / q.1.rep 2, q.1.rep 1 / q.1.rep 2)
  have hfU₂_comp : fU₂ ∘ q₂ = fun v : V₂ ↦ (v.1.1 0 / v.1.1 2, v.1.1 1 / v.1.1 2) := by
    funext v
    obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep ℚ_[p] v.1.1 v.1.2
    have hcoord : ∀ i, (Projectivization.mk' ℚ_[p] v.1).rep i = (c : ℚ_[p]) * v.1.1 i := fun i ↦ by
      simpa [Projectivization.mk'_eq_mk, Units.smul_def, smul_eq_mul] using congr_fun hc.symm i
    simp only [comp_apply, fU₂, q₂, hcoord]
    ext1 <;> field_simp [c.ne_zero, v.2.2]
  have hfU₂_cont : Continuous fU₂ := by
    rw [← hq₂.continuous_comp_iff, hfU₂_comp]
    refine Continuous.prodMk ?_ ?_ <;>
      exact ((continuous_apply _).comp (continuous_subtype_val.comp continuous_subtype_val)).div₀
        ((continuous_apply 2).comp (continuous_subtype_val.comp continuous_subtype_val)) (fun v ↦ v.2.2)
  let toU₂ : {P : (E.twistCurve d).toAffine.Point // 2 • P ≠ 0} → U₂ :=
    fun P ↦ ⟨pointToProj (E.twistCurve d) P.1, (pointToProj_mem_v2_iff E P.1).mpr P.2⟩
  have htoU₂ : Continuous toU₂ :=
    ((continuous_induced_dom (f := pointToProj (E.twistCurve d))).comp continuous_subtype_val).subtype_mk _
  have hcomp : (fun P : {P : (E.twistCurve d).toAffine.Point // 2 • P ≠ 0} ↦
      match P.1 with | 0 => (0, 0) | .some x y _ => (x, y)) = fU₂ ∘ toU₂ := by
    funext ⟨P, hP⟩
    cases P with
    | zero => exact absurd (by rw [← WeierstrassCurve.Affine.Point.zero_def, nsmul_zero]) hP
    | some x y h =>
      obtain ⟨_, _, _, hEq, hy'⟩ := y_ne_zero_of_two_nsmul_ne_zero E hP
      have hy : y ≠ 0 := by cases hEq; exact hy'
      let v : V₂ := ⟨⟨![x, y, 1], vec_xy1_ne_zero x y⟩, by simp [hy], by simp⟩
      have heq : q₂ v = toU₂ ⟨.some x y h, hP⟩ := by ext1; rfl
      simpa [v, comp_apply, ← heq] using (congr_fun hfU₂_comp v).symm
  rw [hcomp]
  exact hfU₂_cont.comp htoU₂

theorem continuousAt_kumQuot {p : ℕ} [Fact p.Prime] {d : ℚ_[p]} (hd : d ≠ 0)
    {P Q : (E.twistCurve d).toAffine.Point} (hP : 2 • P ≠ 0) (hQ : 2 • Q ≠ 0) :
    ContinuousAt (Function.uncurry (kumQuot E d hd)) (P, Q) := by
  let O := {R : (E.twistCurve d).toAffine.Point | 2 • R ≠ 0}
  have hO : IsOpen O := isOpen_nonTwoTorsion E p d
  let coords : O → ℚ_[p] × ℚ_[p] := fun R ↦ match R.1 with | 0 => (0, 0) | .some x y _ => (x, y)
  have hcoords : Continuous coords := continuous_nonTwoTorsion_coords E p d
  let OO := O ×ˢ O
  have hcontOn : ContinuousOn (Function.uncurry (kumQuot E d hd)) OO := by
    rw [continuousOn_iff_continuous_domRestrict]
    let e : OO → O × O := fun PQ ↦ (⟨PQ.1.1, PQ.2.1⟩, ⟨PQ.1.2, PQ.2.2⟩)
    have he : Continuous e :=
      (continuous_fst.comp continuous_subtype_val).subtype_mk _ |>.prodMk
        ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
    have hrep_cont : Continuous (fun PQ : OO ↦
        let c₁ := coords (e PQ).1
        let c₂ := coords (e PQ).2
        KumPoint.mk' E ℚ_[p] (KumRep.mk' (c₁.1 / d) 1 (c₂.1 / d) 1 c₁.2 c₂.2
          (by simp) (by simp) (fun h ↦ by
            rcases y_ne_zero_of_two_nsmul_ne_zero E (e PQ).1.2 with ⟨x, y, hns, hEq, hy⟩
            simp only [c₁, coords, hEq] at h
            exact hy (congrArg Prod.fst h))
          (by
            rcases y_ne_zero_of_two_nsmul_ne_zero E (e PQ).1.2 with ⟨x₁, y₁, h₁, hEq₁, _⟩
            rcases y_ne_zero_of_two_nsmul_ne_zero E (e PQ).2.2 with ⟨x₂, y₂, h₂, hEq₂, _⟩
            simp only [c₁, c₂, coords, hEq₁, hEq₂]
            rw [homogCubic_div_of_twist_equation E hd h₁.left,
              homogCubic_div_of_twist_equation E hd h₂.left]
            ring))) := by
      refine (KumPoint.continuous_mk' E p).comp ?_
      rw [KumPoint.continuous_kumRep_iff]
      simp only [KumRep.mk'_u₁, KumRep.mk'_v₁, KumRep.mk'_u₂, KumRep.mk'_v₂,
        KumRep.mk'_m, KumRep.mk'_n]
      exact ⟨(continuous_fst.comp (hcoords.comp (continuous_fst.comp he))).div_const d,
        continuous_const,
        (continuous_fst.comp (hcoords.comp (continuous_snd.comp he))).div_const d,
        continuous_const,
        continuous_snd.comp (hcoords.comp (continuous_fst.comp he)),
        continuous_snd.comp (hcoords.comp (continuous_snd.comp he))⟩
    refine hrep_cont.congr fun ⟨⟨P', Q'⟩, hP', hQ'⟩ ↦ ?_
    obtain ⟨x₁, y₁, h₁, hEq₁, hy₁⟩ := y_ne_zero_of_two_nsmul_ne_zero E hP'
    obtain ⟨x₂, y₂, h₂, hEq₂, hy₂⟩ := y_ne_zero_of_two_nsmul_ne_zero E hQ'
    dsimp only at hEq₁ hEq₂
    rw [OO.domRestrict_apply]
    dsimp only [Function.uncurry]
    conv_rhs => rw [hEq₁, hEq₂, kumQuot_some E hd hy₁ hy₂]
    exact congrArg (KumPoint.mk' E ℚ_[p]) (by ext <;> simp [coords, e, hEq₁, hEq₂])
  exact hcontOn.continuousAt ((hO.prod hO).mem_nhds ⟨hP, hQ⟩)

end Continuity

/-! ### Base-change compatibility and quadratic-twist isomorphism compatibility -/

section Compatibility

section TwistPointMap

variable (E : EllipticModelℤ) {K L : Type*} [Field K] [Field L] (f : K →+* L)

/-- Base-change map on points of a quadratic twist `E_d` along a field homomorphism `f : K →+* L`. -/
def twistPointMap (d : K) :
    (E.twistCurve d).toAffine.Point → (E.twistCurve (f d)).toAffine.Point
  | 0 => 0
  | .some x y h =>
    .some (f x) (f y) (by
      rw [← E.twistCurve_map f d]
      exact ((E.twistCurve d).toAffine.map_nonsingular f.injective x y).mpr h)

@[simp]
lemma twistPointMap_zero (d : K) : twistPointMap E f d 0 = 0 := rfl

@[simp]
lemma twistPointMap_some (d x y : K) (h : (E.twistCurve d).toAffine.Nonsingular x y) :
    twistPointMap E f d (.some x y h) = .some (f x) (f y) (by
      rw [← E.twistCurve_map f d]
      exact ((E.twistCurve d).toAffine.map_nonsingular f.injective x y).mpr h) := rfl

lemma kumQuot_map {d : K}
    (hd : d ≠ 0) (P Q : (E.twistCurve d).toAffine.Point) :
    KumPoint.map f (kumQuot E d hd P Q) =
      kumQuot E (f d) ((_root_.map_ne_zero f).mpr hd)
        (twistPointMap E f d P) (twistPointMap E f d Q) := by
  have hdef : KumPoint.map f (KumPoint.defaultPoint E K) = KumPoint.defaultPoint E L := by
    change KumPoint.mk' E L ((KumRep.mk' (1 : K) 0 1 0 1 0 _ _ _ _).map f) =
      KumPoint.mk' E L (KumRep.mk' 1 0 1 0 1 0 _ _ _ _)
    exact congrArg (KumPoint.mk' E L) (by ext <;> simp)
  cases P with
  | zero =>
    rw [← WeierstrassCurve.Affine.Point.zero_def, twistPointMap_zero]
    cases Q <;> simp [kumQuot, hdef]
  | some x₁ y₁ h₁ =>
    cases Q with
    | zero =>
      rw [← WeierstrassCurve.Affine.Point.zero_def, twistPointMap_zero]
      simp [kumQuot, hdef]
    | some x₂ y₂ h₂ =>
      by_cases hy : y₁ ≠ 0 ∧ y₂ ≠ 0
      · have hyf : f y₁ ≠ 0 ∧ f y₂ ≠ 0 :=
          ⟨(_root_.map_ne_zero f).mpr hy.1, (_root_.map_ne_zero f).mpr hy.2⟩
        rw [kumQuot_some E hd hy.1 hy.2, twistPointMap_some, twistPointMap_some,
          kumQuot_some E ((_root_.map_ne_zero f).mpr hd) hyf.1 hyf.2]
        change KumPoint.mk' E L ((KumRep.mk' (x₁ / d) 1 (x₂ / d) 1 y₁ y₂ _ _ _ _).map f) =
          KumPoint.mk' E L (KumRep.mk' (f x₁ / f d) 1 (f x₂ / f d) 1 (f y₁) (f y₂) _ _ _ _)
        exact congrArg (KumPoint.mk' E L) (by ext <;> simp)
      · have hyf : ¬ (f y₁ ≠ 0 ∧ f y₂ ≠ 0) := fun h ↦
          hy ⟨(_root_.map_ne_zero f).mp h.1, (_root_.map_ne_zero f).mp h.2⟩
        rw [twistPointMap_some, twistPointMap_some]
        dsimp only [kumQuot]
        rw [dite_eq_right hy, dite_eq_right hyf, hdef]

end TwistPointMap

section TwistIso

variable (E : EllipticModelℤ) {K : Type*} [Field K] (d d' u : K) (hu : u ≠ 0) (hd' : d' = u ^ 2 * d)

/-- Isomorphism `ψ : E_d(K) ≃ E_{d'}(K)` sending `(X, Y) ↦ (u² X, u³ Y)` for `d' = u² d` (`u ≠ 0`). -/
def twistIso :
    (E.twistCurve d).toAffine.Point ≃ (E.twistCurve d').toAffine.Point :=
  have scale_ns : ∀ {d₁ d₂ u₁ x y : K}, u₁ ≠ 0 → d₂ = u₁ ^ 2 * d₁ →
      (E.twistCurve d₁).toAffine.Nonsingular x y →
      (E.twistCurve d₂).toAffine.Nonsingular (u₁ ^ 2 * x) (u₁ ^ 3 * y) := by
    intro d₁ d₂ u₁ x y hu₁ hd₂ h
    rw [WeierstrassCurve.Affine.nonsingular_iff'] at h ⊢
    refine ⟨?_, ?_⟩
    · have heq := h.1
      rw [WeierstrassCurve.Affine.equation_iff'] at heq ⊢
      simp only [EllipticModelℤ.twistCurve] at heq ⊢
      rw [hd₂]; linear_combination (norm := ring) u₁ ^ 6 * heq
    · rcases h.2 with hdx | hdy
      · left; simp only [EllipticModelℤ.twistCurve] at hdx ⊢; rw [hd₂]
        intro h0; exact hdx (mul_left_cancel₀ (pow_ne_zero 4 hu₁) (by linear_combination (norm := ring) h0))
      · right; simp only [EllipticModelℤ.twistCurve] at hdy ⊢
        intro h0; exact hdy (mul_left_cancel₀ (pow_ne_zero 3 hu₁) (by linear_combination (norm := ring) h0))
  { toFun
      | 0 => 0
      | .some x y h => .some (u ^ 2 * x) (u ^ 3 * y) (scale_ns hu hd' h)
    invFun
      | 0 => 0
      | .some x y h => .some ((u⁻¹) ^ 2 * x) ((u⁻¹) ^ 3 * y)
          (scale_ns (inv_ne_zero hu) (by rw [hd']; field_simp [hu]) h)
    left_inv P := by cases P with | zero => rfl | some => simp [field, hu]
    right_inv P := by cases P with | zero => rfl | some => simp [field, hu] }

@[simp]
lemma twistIso_zero : twistIso E d d' u hu hd' 0 = 0 := rfl

lemma twistIso_some (x y : K) (h : (E.twistCurve d).toAffine.Nonsingular x y) :
    ∃ h', twistIso E d d' u hu hd' (.some x y h) = .some (u ^ 2 * x) (u ^ 3 * y) h' :=
  ⟨_, rfl⟩

end TwistIso

lemma two_nsmul_twistIso_ne_zero_iff (E : EllipticModelℤ) {K : Type*} [Field K] [CharZero K]
    [DecidableEq K] (d d' u : K) (hu : u ≠ 0) (hd' : d' = u ^ 2 * d)
    (P : (E.twistCurve d).toAffine.Point) :
    2 • twistIso E d d' u hu hd' P ≠ 0 ↔ 2 • P ≠ 0 := by
  cases P with
  | zero =>
    rw [← WeierstrassCurve.Affine.Point.zero_def, twistIso_zero, nsmul_zero, nsmul_zero]
    simp
  | some x y h =>
    obtain ⟨h', hEq⟩ := twistIso_some E d d' u hu hd' x y h
    rw [hEq]
    constructor <;> intro h2 <;> obtain ⟨_, _, _, h2Eq, hy'⟩ := y_ne_zero_of_two_nsmul_ne_zero E h2
    · have hy3 : u ^ 3 * y ≠ 0 := by cases h2Eq; exact hy'
      exact two_nsmul_some_ne_zero_of_y_ne_zero E two_ne_zero h (right_ne_zero_of_mul hy3)
    · have hy : y ≠ 0 := by cases h2Eq; exact hy'
      exact two_nsmul_some_ne_zero_of_y_ne_zero E two_ne_zero h' (mul_ne_zero (pow_ne_zero 3 hu) hy)

section TwistIsoTop

variable (E : EllipticModelℤ) {p : ℕ} [Fact p.Prime] (d d' u : ℚ_[p]) (hu : u ≠ 0)
  (hd' : d' = u ^ 2 * d)

lemma continuous_twistIso : Continuous (twistIso E d d' u hu hd') := by
  rw [continuous_induced_rng]
  let L : (Fin 3 → ℚ_[p]) →ₗ[ℚ_[p]] (Fin 3 → ℚ_[p]) :=
    { toFun := fun v ↦ ![u ^ 2 * v 0, u ^ 3 * v 1, v 2]
      map_add' := fun v w ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c v ↦ by ext i; fin_cases i <;> simp <;> ring }
  have hLinj : Function.Injective L := fun v w hvw ↦ by
    ext i; fin_cases i
    · exact mul_left_cancel₀ (pow_ne_zero 2 hu) (by simpa [L] using congr_fun hvw 0)
    · exact mul_left_cancel₀ (pow_ne_zero 3 hu) (by simpa [L] using congr_fun hvw 1)
    · simpa [L] using congr_fun hvw 2
  have hLcont : Continuous L := continuous_pi fun i ↦ by
    fin_cases i
    · exact continuous_const.mul (continuous_apply 0)
    · exact continuous_const.mul (continuous_apply 1)
    · exact continuous_apply 2
  have hcomp : pointToProj (E.twistCurve d') ∘ twistIso E d d' u hu hd' =
      Projectivization.map L hLinj ∘ pointToProj (E.twistCurve d) := by
    ext P
    cases P with
    | zero =>
      rw [← WeierstrassCurve.Affine.Point.zero_def]
      simp only [comp_apply, twistIso_zero, pointToProj, Projectivization.map_mk]
      symm; rw [Projectivization.mk_eq_mk_iff]
      exact ⟨Units.mk0 (u ^ 3) (pow_ne_zero 3 hu), by ext i; fin_cases i <;> simp [L]⟩
    | some x y h =>
      obtain ⟨h', hEq⟩ := twistIso_some E d d' u hu hd' x y h
      simp only [comp_apply, hEq, pointToProj, Projectivization.map_mk]
      rw [Projectivization.mk_eq_mk_iff]
      exact ⟨1, by ext i; fin_cases i <;> simp [L]⟩
  rw [hcomp]
  exact (Projectivization.continuous_map hLinj hLcont).comp continuous_induced_dom

/-- `twistIso` as a homeomorphism over `ℚ_[p]`. -/
noncomputable def twistIsoHomeomorph :
    (E.twistCurve d).toAffine.Point ≃ₜ (E.twistCurve d').toAffine.Point where
  toEquiv := twistIso E d d' u hu hd'
  continuous_toFun := continuous_twistIso E d d' u hu hd'
  continuous_invFun := by
    have hd : d = (u⁻¹) ^ 2 * d' := by rw [hd']; field_simp [hu]
    exact (continuous_twistIso E d' d u⁻¹ (inv_ne_zero hu) hd).congr fun P ↦ by cases P <;> rfl

end TwistIsoTop

/-- Compatibility of `kumQuot` with quadratic-twist isomorphisms: `q_{d'} ∘ (ψ × ψ) = q_d`. -/
theorem kumQuot_twist_compat (E : EllipticModelℤ) {K : Type*} [Field K] {d d' u : K} (hd : d ≠ 0)
    (hu : u ≠ 0) (hd' : d' = u ^ 2 * d) (P Q : (E.twistCurve d).toAffine.Point) :
    kumQuot E d' (by rw [hd']; exact mul_ne_zero (pow_ne_zero 2 hu) hd)
        (twistIso E d d' u hu hd' P) (twistIso E d d' u hu hd' Q) =
      kumQuot E d hd P Q := by
  have hd'_ne : d' ≠ 0 := by rw [hd']; exact mul_ne_zero (pow_ne_zero 2 hu) hd
  cases P with
  | zero =>
    rw [← WeierstrassCurve.Affine.Point.zero_def, twistIso_zero]
    cases Q <;> simp [kumQuot]
  | some x₁ y₁ h₁ =>
    cases Q with
    | zero =>
      rw [← WeierstrassCurve.Affine.Point.zero_def, twistIso_zero]
      simp [kumQuot]
    | some x₂ y₂ h₂ =>
      obtain ⟨h₁', hEq₁⟩ := twistIso_some E d d' u hu hd' x₁ y₁ h₁
      obtain ⟨h₂', hEq₂⟩ := twistIso_some E d d' u hu hd' x₂ y₂ h₂
      rw [hEq₁, hEq₂]
      by_cases hy : y₁ ≠ 0 ∧ y₂ ≠ 0
      · have hy' : u ^ 3 * y₁ ≠ 0 ∧ u ^ 3 * y₂ ≠ 0 :=
          ⟨mul_ne_zero (pow_ne_zero 3 hu) hy.1, mul_ne_zero (pow_ne_zero 3 hu) hy.2⟩
        rw [kumQuot_some E hd'_ne hy'.1 hy'.2, kumQuot_some E hd hy.1 hy.2]
        apply Quotient.sound
        refine kumSetoid_iff.mpr ⟨1, 1, (Units.mk0 (u ^ 3) (pow_ne_zero 3 hu))⁻¹, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          simp [hd', field, hu]
      · have hy' : ¬ (u ^ 3 * y₁ ≠ 0 ∧ u ^ 3 * y₂ ≠ 0) := fun h ↦
          hy ⟨right_ne_zero_of_mul h.1, right_ne_zero_of_mul h.2⟩
        dsimp only [kumQuot]
        rw [dite_eq_right hy', dite_eq_right hy]

end Compatibility

end KumQuot

/-! ## Transporting across `WeierstrassCurve.baseChange` -/

section BaseChangeTransport

open scoped Classical

/-- Equivalence between points of propositionally equal Weierstrass curves. -/
def pointCongr {K : Type*} [Field K] {W₁ W₂ : WeierstrassCurve K} (h : W₁ = W₂) :
    W₁.toAffine.Point ≃ W₂.toAffine.Point where
  toFun := h ▸ id
  invFun := h.symm ▸ id
  left_inv P := by cases h; rfl
  right_inv P := by cases h; rfl

lemma pointCongr_eq_zero_iff {K : Type*} [Field K] {W₁ W₂ : WeierstrassCurve K} (h : W₁ = W₂)
    (P : W₁.toAffine.Point) : pointCongr h P = 0 ↔ P = 0 := by
  cases h; rfl

/-- `pointCongr` over `ℚ_[p]` is a homeomorphism. -/
noncomputable def pointCongrHomeomorph {p : ℕ} [Fact p.Prime] {W₁ W₂ : WeierstrassCurve ℚ_[p]}
    (h : W₁ = W₂) :
    W₁.toAffine.Point ≃ₜ W₂.toAffine.Point where
  toEquiv := pointCongr h
  continuous_toFun := by cases h; exact continuous_id
  continuous_invFun := by cases h; exact continuous_id

private lemma pointCongr_some {K : Type*} [Field K] {W₁ W₂ : WeierstrassCurve K} (h : W₁ = W₂)
    (x y : K) (hns : W₁.toAffine.Nonsingular x y) :
    ∃ hns', pointCongr h (.some x y hns) = .some x y hns' := by
  cases h; exact ⟨hns, rfl⟩

private lemma pointCongr_baseChange_eq_twistPointMap (E : EllipticModelℤ) (p : ℕ) [Fact p.Prime]
    (D : ℚ) (P : ((E.twistCurve D) ⁄ ℚ).toAffine.Point) :
    pointCongr (E.twistCurve_baseChange ℚ ℚ_[p] D)
        (WeierstrassCurve.Affine.Point.baseChange (W' := E.twistCurve D) ℚ ℚ_[p] P) =
      twistPointMap E (algebraMap ℚ ℚ_[p]) D
        (pointCongr (E.twistCurve_baseChange ℚ ℚ D) P) := by
  have hq : ((E.twistCurve D) ⁄ ℚ) = E.twistCurve D := by simp
  have hqp : ((E.twistCurve D) ⁄ ℚ_[p]) = E.twistCurve (D : ℚ_[p]) := by simp
  cases P with
  | zero =>
    rw [← WeierstrassCurve.Affine.Point.zero_def]
    have h1 : pointCongr hq 0 = 0 := (pointCongr_eq_zero_iff hq 0).mpr rfl
    have h2 : WeierstrassCurve.Affine.Point.baseChange (W' := E.twistCurve D) ℚ ℚ_[p] 0 = 0 := rfl
    have h3 : pointCongr hqp 0 = 0 := (pointCongr_eq_zero_iff hqp 0).mpr rfl
    change pointCongr hqp (WeierstrassCurve.Affine.Point.baseChange (W' := E.twistCurve D) ℚ ℚ_[p] 0) =
      twistPointMap E (algebraMap ℚ ℚ_[p]) D (pointCongr hq 0)
    rw [h1, h2, h3, twistPointMap_zero]
  | some x y hns =>
    obtain ⟨_, hEq₁⟩ := pointCongr_some hq x y hns
    obtain ⟨hns', hbc⟩ : ∃ hns', WeierstrassCurve.Affine.Point.baseChange (W' := E.twistCurve D) ℚ ℚ_[p]
        (.some x y hns) = .some (algebraMap ℚ ℚ_[p] x) (algebraMap ℚ ℚ_[p] y) hns' := ⟨_, rfl⟩
    obtain ⟨_, hEq₂⟩ := pointCongr_some hqp (algebraMap ℚ ℚ_[p] x) (algebraMap ℚ ℚ_[p] y) hns'
    rw [hEq₁, hbc, hEq₂, twistPointMap_some]

end BaseChangeTransport

/-! ## Proposition 2.1 and Theorem 1.6 (`[16, Thm. 3.20]`) -/

section MainTheorems

open scoped Classical

variable (E : EllipticModelℤ)

/-- Density of `Kum(E × E)(ℚ)` inside `∏_{p ∈ S} Kum(E × E)(ℚ_p)` for a finite set `S` of primes. -/
def DenseInKummerProd (S : Finset ℕ) (hS : ∀ p ∈ S, Fact p.Prime) : Prop :=
  haveI : ∀ p : S, Fact p.1.Prime := fun p ↦ hS p.1 p.2
  Dense (Set.range fun Q : KumPoint E ℚ ↦ fun p : S ↦
    KumPoint.map (algebraMap ℚ ℚ_[p.1]) Q)

private lemma prop_2_1_point_eq (p : ℕ) [Fact p.Prime]
    (D : ℚ) (hD : D ≠ 0) (d u : ℚ_[p]) (hd : d ≠ 0) (hu_ne : u ≠ 0)
    (hu : d = u ^ 2 * (D : ℚ_[p]))
    (P Q : ((E.twistCurve D) ⁄ ℚ).toAffine.Point)
    (T' U' : (E.twistCurve d).toAffine.Point)
    (hT' : T' = twistIso E (D : ℚ_[p]) d u hu_ne hu
      (pointCongr (E.twistCurve_baseChange ℚ ℚ_[p] D)
        (WeierstrassCurve.Affine.Point.baseChange (W' := E.twistCurve D) ℚ ℚ_[p] P)))
    (hU' : U' = twistIso E (D : ℚ_[p]) d u hu_ne hu
      (pointCongr (E.twistCurve_baseChange ℚ ℚ_[p] D)
        (WeierstrassCurve.Affine.Point.baseChange (W' := E.twistCurve D) ℚ ℚ_[p] Q))) :
    KumPoint.map (algebraMap ℚ ℚ_[p])
      (kumQuot E D hD (pointCongr (E.twistCurve_baseChange ℚ ℚ D) P)
        (pointCongr (E.twistCurve_baseChange ℚ ℚ D) Q)) =
    kumQuot E d hd T' U' := by
  have hD_ne : (D : ℚ_[p]) ≠ 0 := Rat.cast_ne_zero.mpr hD
  rw [kumQuot_map E (algebraMap ℚ ℚ_[p]) hD,
    ← pointCongr_baseChange_eq_twistPointMap E p D P,
    ← pointCongr_baseChange_eq_twistPointMap E p D Q, hT', hU']
  exact (kumQuot_twist_compat E hD_ne hu_ne hu _ _).symm

private lemma exists_reduced_d_of_isY (p : ℕ) [Fact p.Prime]
    (R : KumPoint E ℚ_[p]) (hR : isY R) :
    ∃ (d : ℚ_[p]) (hd : d ≠ 0),
      (d.valuation = 0 ∨ d.valuation = 1) ∧
      ∃ (T U : (E.twistCurve d).toAffine.Point),
        2 • T ≠ 0 ∧ 2 • U ≠ 0 ∧ kumQuot E d hd T U = R := by
  classical
  obtain ⟨d₀, hd₀, T₀, U₀, hT₀2, hU₀2, hq₀⟩ := lemma_3_16 E hR
  let k : ℤ := d₀.valuation / 2
  let cval : ℚ_[p] := (p : ℚ_[p]) ^ (-k)
  have hcne : cval ≠ 0 := zpow_ne_zero _ (padic_prime_cast_ne_zero p)
  let d : ℚ_[p] := cval ^ 2 * d₀
  have hd : d ≠ 0 := mul_ne_zero (pow_ne_zero 2 hcne) hd₀
  have hval : d.valuation = 0 ∨ d.valuation = 1 := by
    have hlam : cval.valuation = -k := by
      simp only [cval, Padic.valuation_zpow, Padic.valuation_p, mul_one]
    have hsum : d.valuation = d₀.valuation % 2 := by
      rw [Padic.valuation_mul (pow_ne_zero 2 hcne) hd₀, Padic.valuation_pow cval 2, hlam]
      dsimp only [k]; omega
    omega
  refine ⟨d, hd, hval, twistIso E d₀ d cval hcne rfl T₀, twistIso E d₀ d cval hcne rfl U₀,
    (two_nsmul_twistIso_ne_zero_iff E d₀ d cval hcne rfl T₀).mpr hT₀2,
    (two_nsmul_twistIso_ne_zero_iff E d₀ d cval hcne rfl U₀).mpr hU₀2, ?_⟩
  rw [kumQuot_twist_compat E hd₀ hcne rfl T₀ U₀, hq₀]

/-- **Proposition 2.1**: Let `S` be a finite set of primes. Suppose that for every
`(d_p)_{p ∈ S} ∈ ∏_{p ∈ S} ℚ_p^×` with `v_p(d_p) ∈ {0, 1}` and `(T_p, U_p)_{p ∈ S} ∈ ∏ E_{d_p}(ℚ_p)^2`,
there exists `D ∈ ℚ^×` such that `d_p / D ∈ ℚ_p^{× 2}` for all `p ∈ S` and `(T_p, U_p)_{p ∈ S}`
lies in the closure of the image of `E_D(ℚ)^2` under the `ℚ_p`-isomorphisms `ψ_p : E_D → E_{d_p}`.
Then `Kum(E × E)(ℚ)` is dense in `∏_{p ∈ S} Kum(E × E)(ℚ_p)`. -/
theorem prop_2_1 (S : Finset ℕ) (hS : ∀ p ∈ S, Fact p.Prime)
    (h : haveI : ∀ p : S, Fact p.1.Prime := fun p ↦ hS p.1 p.2
      ∀ (d : ∀ p : S, ℚ_[p.1]) (_hd : ∀ p, d p ≠ 0)
        (_hval : ∀ p, (d p).valuation = 0 ∨ (d p).valuation = 1)
        (T U : ∀ p : S, (E.twistCurve (d p)).toAffine.Point),
      ∃ (D : ℚ) (_hD : D ≠ 0) (u : ∀ p : S, ℚ_[p.1])
        (hu : ∀ p, d p = u p ^ 2 * (D : ℚ_[p.1])),
        (T, U) ∈ closure (Set.range fun PQ : ((E.twistCurve D) ⁄ ℚ).toAffine.Point ×
            ((E.twistCurve D) ⁄ ℚ).toAffine.Point ↦
          (fun p : S ↦
            have hu_ne : u p ≠ 0 := by
              intro h0
              have hdp : d p = 0 := by rw [hu p, h0]; simp
              exact _hd p hdp
            twistIso E (D : ℚ_[p.1]) (d p) (u p) hu_ne (hu p)
              (pointCongr (E.twistCurve_baseChange ℚ ℚ_[p.1] D)
                (WeierstrassCurve.Affine.Point.baseChange (W' := E.twistCurve D) ℚ ℚ_[p.1] PQ.1)),
           fun p : S ↦
            have hu_ne : u p ≠ 0 := by
              intro h0
              have hdp : d p = 0 := by rw [hu p, h0]; simp
              exact _hd p hdp
            twistIso E (D : ℚ_[p.1]) (d p) (u p) hu_ne (hu p)
              (pointCongr (E.twistCurve_baseChange ℚ ℚ_[p.1] D)
                (WeierstrassCurve.Affine.Point.baseChange (W' := E.twistCurve D) ℚ ℚ_[p.1] PQ.2))))) :
    DenseInKummerProd E S hS := by
  have core : ∀ {S' : Type} [Finite S'] (p : S' → ℕ) [∀ i : S', Fact (p i).Prime],
      (∀ (d : ∀ i : S', ℚ_[p i]) (_hd : ∀ i, d i ≠ 0)
        (_hval : ∀ i, (d i).valuation = 0 ∨ (d i).valuation = 1)
        (T U : ∀ i : S', (E.twistCurve (d i)).toAffine.Point),
        ∃ (D : ℚ) (_hD : D ≠ 0) (u : ∀ i : S', ℚ_[p i])
          (hu : ∀ i, d i = u i ^ 2 * (D : ℚ_[p i])),
          (T, U) ∈ closure (Set.range fun PQ : ((E.twistCurve D) ⁄ ℚ).toAffine.Point ×
              ((E.twistCurve D) ⁄ ℚ).toAffine.Point ↦
            (fun i : S' ↦
              have hu_ne : u i ≠ 0 := fun h0 ↦ _hd i (by rw [hu i, h0]; simp)
              twistIso E (D : ℚ_[p i]) (d i) (u i) hu_ne (hu i)
                (pointCongr (E.twistCurve_baseChange ℚ ℚ_[p i] D)
                  (WeierstrassCurve.Affine.Point.baseChange (W' := E.twistCurve D) ℚ ℚ_[p i] PQ.1)),
             fun i : S' ↦
              have hu_ne : u i ≠ 0 := fun h0 ↦ _hd i (by rw [hu i, h0]; simp)
              twistIso E (D : ℚ_[p i]) (d i) (u i) hu_ne (hu i)
                (pointCongr (E.twistCurve_baseChange ℚ ℚ_[p i] D)
                  (WeierstrassCurve.Affine.Point.baseChange (W' := E.twistCurve D) ℚ ℚ_[p i] PQ.2))))) →
      Dense (Set.range fun Q : KumPoint E ℚ ↦ fun i : S' ↦
        KumPoint.map (algebraMap ℚ ℚ_[p i]) Q) := by
    intro S' _ p _ h'
    rw [dense_iff_inter_open]
    intro W hW hWne
    have hYprod_dense : Dense (Set.pi Set.univ fun i : S' ↦ {R : KumPoint E ℚ_[p i] | isY R}) :=
      dense_pi Set.univ fun i _ ↦ dense_Y_kumPoint E (p i)
    obtain ⟨R, hRW, hRY⟩ := (dense_iff_inter_open.mp hYprod_dense) W hW hWne
    simp only [Set.mem_pi, mem_univ, true_implies, mem_ofPred_eq] at hRY
    choose d hd hval T U hT2 hU2 hq₀ using fun i : S' ↦ exists_reduced_d_of_isY E (p i) (R i) (hRY i)
    have hq : (fun i : S' ↦ kumQuot E (d i) (hd i) (T i) (U i)) = R := funext hq₀
    obtain ⟨D, hD, u, hu, hTU⟩ := h' d hd hval T U
    let Φ : (∀ i : S', (E.twistCurve (d i)).toAffine.Point) ×
        (∀ i : S', (E.twistCurve (d i)).toAffine.Point) → (∀ i : S', KumPoint E ℚ_[p i]) :=
      fun TU i ↦ kumQuot E (d i) (hd i) (TU.1 i) (TU.2 i)
    have hΦcont : ContinuousAt Φ (T, U) := by
      rw [continuousAt_pi]
      intro i
      have hcomp : (fun TU : (∀ j : S', (E.twistCurve (d j)).toAffine.Point) ×
          (∀ j : S', (E.twistCurve (d j)).toAffine.Point) ↦ Φ TU i) =
          Function.uncurry (kumQuot E (d i) (hd i)) ∘ (fun TU ↦ (TU.1 i, TU.2 i)) := rfl
      rw [hcomp]
      have hproj : ContinuousAt (fun TU : (∀ j : S', (E.twistCurve (d j)).toAffine.Point) ×
          (∀ j : S', (E.twistCurve (d j)).toAffine.Point) ↦ (TU.1 i, TU.2 i)) (T, U) :=
        (((continuous_apply i).comp continuous_fst).prodMk
          ((continuous_apply i).comp continuous_snd)).continuousAt
      exact ContinuousAt.comp
        (f := fun TU : (∀ j : S', (E.twistCurve (d j)).toAffine.Point) ×
          (∀ j : S', (E.twistCurve (d j)).toAffine.Point) ↦ (TU.1 i, TU.2 i))
        (continuousAt_kumQuot E (hd i) (hT2 i) (hU2 i)) hproj
    let O₁ : Set (∀ i : S', (E.twistCurve (d i)).toAffine.Point) :=
      Set.pi Set.univ fun i : S' ↦ {P : (E.twistCurve (d i)).toAffine.Point | 2 • P ≠ 0}
    have hO₁ : IsOpen O₁ :=
      isOpen_set_pi Set.finite_univ fun i _ ↦ isOpen_nonTwoTorsion E (p i) (d i)
    have hO_open : IsOpen (O₁ ×ˢ O₁) := hO₁.prod hO₁
    have hΦW : Φ (T, U) ∈ W := by
      change (fun i : S' ↦ kumQuot E (d i) (hd i) (T i) (U i)) ∈ W
      rw [hq]
      exact hRW
    have hnhds : (O₁ ×ˢ O₁) ∩ Φ ⁻¹' W ∈ 𝓝 (T, U) :=
      Filter.inter_mem (hO_open.mem_nhds ⟨fun i _ ↦ hT2 i, fun i _ ↦ hU2 i⟩)
        (hΦcont.preimage_mem_nhds (hW.mem_nhds hΦW))
    obtain ⟨⟨T', U'⟩, ⟨_, hTU'_W⟩, ⟨⟨P, Q⟩, hPQ⟩⟩ := mem_closure_iff_nhds.mp hTU _ hnhds
    let Pℚ := pointCongr (E.twistCurve_baseChange ℚ ℚ D) P
    let Qℚ := pointCongr (E.twistCurve_baseChange ℚ ℚ D) Q
    let Rℚ := kumQuot E D hD Pℚ Qℚ
    have hdiag : (fun i : S' ↦ KumPoint.map (algebraMap ℚ ℚ_[p i]) Rℚ) = Φ (T', U') := by
      ext1 i
      have hu_ne : u i ≠ 0 := fun h0 ↦ hd i (by rw [hu i, h0]; simp)
      exact prop_2_1_point_eq E (p i) D hD (d i) (u i) (hd i) hu_ne (hu i) P Q (T' i) (U' i)
        (congr_fun (congrArg Prod.fst hPQ) i).symm (congr_fun (congrArg Prod.snd hPQ) i).symm
    exact ⟨_, hdiag ▸ hTU'_W, Set.mem_range_self Rℚ⟩
  exact @core ↥S inferInstance Subtype.val (fun p ↦ hS p.1 p.2) h

private lemma dense_twist_prod_of_dense_baseChange {S : Finset ℕ}
    [∀ q : S, Fact q.1.Prime] {D : ℚ} {d u : ∀ q : S, ℚ_[q.1]}
    (hu_ne : ∀ q : S, u q ≠ 0) (hu : ∀ q : S, d q = u q ^ 2 * (D : ℚ_[q.1]))
    (hdense : Dense (Set.range fun P : ((E.twistCurve D) ⁄ ℚ).toAffine.Point ↦
      fun q : S ↦ WeierstrassCurve.Affine.Point.baseChange (W' := E.twistCurve D) ℚ ℚ_[q.1] P))
    (T U : ∀ q : S, (E.twistCurve (d q)).toAffine.Point) :
    (T, U) ∈ closure (Set.range fun PQ : ((E.twistCurve D) ⁄ ℚ).toAffine.Point ×
        ((E.twistCurve D) ⁄ ℚ).toAffine.Point ↦
      (fun q : S ↦
        twistIso E (D : ℚ_[q.1]) (d q) (u q) (hu_ne q) (hu q)
          (pointCongr (E.twistCurve_baseChange ℚ ℚ_[q.1] D)
            (WeierstrassCurve.Affine.Point.baseChange (W' := E.twistCurve D) ℚ ℚ_[q.1] PQ.1)),
       fun q : S ↦
        twistIso E (D : ℚ_[q.1]) (d q) (u q) (hu_ne q) (hu q)
          (pointCongr (E.twistCurve_baseChange ℚ ℚ_[q.1] D)
            (WeierstrassCurve.Affine.Point.baseChange (W' := E.twistCurve D) ℚ ℚ_[q.1] PQ.2)))) := by
  let fBase : ((E.twistCurve D) ⁄ ℚ).toAffine.Point →
      (∀ q : S, ((E.twistCurve D) ⁄ ℚ_[q.1]).toAffine.Point) :=
    fun P q ↦ WeierstrassCurve.Affine.Point.baseChange (W' := E.twistCurve D) ℚ ℚ_[q.1] P
  let ψ : (∀ q : S, ((E.twistCurve D) ⁄ ℚ_[q.1]).toAffine.Point) ≃ₜ
      (∀ q : S, (E.twistCurve (d q)).toAffine.Point) :=
    Homeomorph.piCongrRight fun q ↦
      (pointCongrHomeomorph (E.twistCurve_baseChange ℚ ℚ_[q.1] D)).trans
        (twistIsoHomeomorph E (D : ℚ_[q.1]) (d q) (u q) (hu_ne q) (hu q))
  let ψ₂ := ψ.prodCongr ψ
  have hdense₂ : Dense (Set.range (Prod.map fBase fBase)) := by
    rw [Set.range_prodMap]; exact hdense.prod hdense
  have hdense_img : Dense (Set.range (ψ₂ ∘ Prod.map fBase fBase)) := by
    rw [Set.range_comp]
    exact ψ₂.surjective.denseRange.dense_of_mapsTo ψ₂.continuous hdense₂ (mapsTo_image ψ₂ _)
  exact hdense_img (T, U)

/-- **Theorem 1.6 (`[16, Thm. 3.20]`)**: If for every `(d_p)_{p ∈ S} ∈ ∏_{p ∈ S} ℚ_p^×` there
exists `D ∈ ℚ^×` with `d_p / D ∈ ℚ_p^{× 2}` for all `p ∈ S` and `E_D(ℚ)` dense in
`∏_{p ∈ S} E_D(ℚ_p)`, then `Kum(E × E)(ℚ)` is dense in `∏_{p ∈ S} Kum(E × E)(ℚ_p)`. -/
theorem thm_1_6 (S : Finset ℕ) (hS : ∀ p ∈ S, Fact p.Prime)
    (h : haveI : ∀ p : S, Fact p.1.Prime := fun p ↦ hS p.1 p.2
      ∀ (d : ∀ p : S, ℚ_[p.1]), (∀ p, d p ≠ 0) →
      ∃ (D : ℚ) (_hD : D ≠ 0),
        (∀ p : S, IsSquare (d p / (D : ℚ_[p.1]))) ∧
        Dense (Set.range fun P : ((E.twistCurve D) ⁄ ℚ).toAffine.Point ↦
          fun p : S ↦ WeierstrassCurve.Affine.Point.baseChange (W' := E.twistCurve D) ℚ ℚ_[p.1] P)) :
    DenseInKummerProd E S hS := by
  have : ∀ p : S, Fact p.1.Prime := fun p ↦ hS p.1 p.2
  refine prop_2_1 E S hS fun d hd _hval T U ↦ ?_
  obtain ⟨D, hD, hsq, hdense⟩ := h d hd
  have hsq' : ∀ p : S, ∃ u : ℚ_[p.1], d p = u ^ 2 * (D : ℚ_[p.1]) := fun p ↦ by
    rcases hsq p with ⟨u, hu⟩
    rw [div_eq_iff (Rat.cast_ne_zero.mpr hD)] at hu
    exact ⟨u, by rw [hu, sq]⟩
  choose u hu using hsq'
  exact ⟨D, hD, u, hu, dense_twist_prod_of_dense_baseChange E
    (fun p h0 ↦ hd p (by rw [hu p, h0]; simp)) hu hdense T U⟩

/-- Singleton `S = {p}` specialization of Proposition 2.1 / Theorem 1.6, consuming
`IsPadicDenseTwist` directly for classes `v_p(d) ∈ {0, 1}`. -/
theorem thm_1_6_single (p : ℕ) [Fact p.Prime]
    (h : ∀ d : ℚ_[p], d ≠ 0 → d.valuation ∈ ({0, 1} : Set ℤ) →
      ∃ D : ℚ, D ≠ 0 ∧ IsSquare (d / (D : ℚ_[p])) ∧ IsPadicDenseTwist E p D) :
    Dense (Set.range (KumPoint.map (E := E) (algebraMap ℚ ℚ_[p]))) := by
  let S : Finset ℕ := {p}
  have hS : ∀ q ∈ S, Fact q.Prime := fun q hq ↦ by
    rw [Finset.mem_singleton] at hq; subst hq; infer_instance
  have : ∀ q : S, Fact q.1.Prime := fun q ↦ hS q.1 q.2
  let p₀ : S := ⟨p, Finset.mem_singleton_self p⟩
  have hunique : ∀ q : S, q = p₀ := fun ⟨q, hq⟩ ↦ Subtype.ext (by simpa [S] using hq)
  let : Unique S := ⟨⟨p₀⟩, hunique⟩
  have hprod : DenseInKummerProd E S hS := by
    refine prop_2_1 E S hS fun d hd hval T U ↦ ?_
    obtain ⟨D, hD, ⟨u₀, hu₀⟩, hdense⟩ := h (d p₀) (hd p₀) (by simpa using hval p₀)
    rw [div_eq_iff (Rat.cast_ne_zero.mpr hD), ← sq] at hu₀
    let u : ∀ q : S, ℚ_[q.1] := fun q ↦ (hunique q).symm ▸ u₀
    have hu : ∀ q : S, d q = u q ^ 2 * (D : ℚ_[q.1]) := fun q ↦ by
      cases hunique q
      exact hu₀
    have hu_ne : ∀ q : S, u q ≠ 0 := fun q h0 ↦ hd q (by rw [hu q, h0]; simp)
    refine ⟨D, hD, u, hu, ?_⟩
    have hdense_pi : Dense (Set.range fun P : ((E.twistCurve D) ⁄ ℚ).toAffine.Point ↦
        fun q : S ↦ WeierstrassCurve.Affine.Point.baseChange (W' := E.twistCurve D) ℚ ℚ_[q.1] P) := by
      let ev : (∀ q : S, ((E.twistCurve D) ⁄ ℚ_[q.1]).toAffine.Point) ≃ₜ
          ((E.twistCurve D) ⁄ ℚ_[p]).toAffine.Point :=
        Homeomorph.piUnique (fun q : S ↦ ((E.twistCurve D) ⁄ ℚ_[q.1]).toAffine.Point)
      have hdense' : Dense (Set.range (ev ∘ fun P q ↦
          WeierstrassCurve.Affine.Point.baseChange (W' := E.twistCurve D) ℚ ℚ_[q.1] P)) := hdense
      rw [Set.range_comp] at hdense'
      exact ev.symm.surjective.denseRange.dense_of_mapsTo ev.symm.continuous hdense'
        (fun y hy ↦ by rcases hy with ⟨z, hz, rfl⟩; simpa using hz)
    exact dense_twist_prod_of_dense_baseChange E hu_ne hu hdense_pi T U
  let evK : (∀ q : S, KumPoint E ℚ_[q.1]) ≃ₜ KumPoint E ℚ_[p] :=
    Homeomorph.piUnique (fun q : S ↦ KumPoint E ℚ_[q.1])
  have hcomp : Set.range (KumPoint.map (E := E) (algebraMap ℚ ℚ_[p])) =
      evK '' Set.range (fun Q : KumPoint E ℚ ↦ fun q : S ↦ KumPoint.map (algebraMap ℚ ℚ_[q.1]) Q) := by
    ext R
    constructor
    · rintro ⟨Q, rfl⟩; exact ⟨_, ⟨Q, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨Q, rfl⟩, rfl⟩; exact ⟨Q, rfl⟩
  rw [hcomp]
  exact evK.surjective.denseRange.dense_of_mapsTo evK.continuous hprod (mapsTo_image evK _)

end MainTheorems

end Kummer
