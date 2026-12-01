/-
Copyright (c) 2026 Kummer Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kummer Verification Contributors
-/
module

public import Mathlib.Algebra.Polynomial.Bivariate
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import TauCeti.Analysis.Complex.ModularForms.LevelOne.JInputs
public import TauCeti.NumberTheory.BinaryQuadraticForm.HilbertClassPolynomial
public import TauCeti.NumberTheory.ModularForms.LevelOne.CyclicIsogenyPolynomial

import Mathlib.FieldTheory.Galois.Basic
import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices
import Mathlib.NumberTheory.Cyclotomic.Basic
import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
import Mathlib.NumberTheory.NumberField.Cyclotomic.Galois
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import TauCeti.Analysis.Complex.Fuchsian.LevelOne.Sphere
import TauCeti.Analysis.Complex.Periodic
import TauCeti.Analysis.Complex.UpperHalfPlane.CuspCoordinate
import TauCeti.Analysis.Complex.UpperHalfPlane.FixedDetMatrices
import TauCeti.NumberTheory.BinaryQuadraticForm.Content
import TauCeti.NumberTheory.BinaryQuadraticForm.OfMatrix
import TauCeti.NumberTheory.ModularForms.LevelOne.WeaklyHolomorphic
import TauCeti.NumberTheory.ModularForms.QExpansion.Laurent
import TauCeti.RingTheory.HahnSeries.Map
import TauCeti.RingTheory.LaurentSeries.Ramified

/-!
# Classical Modular Polynomials `Φ_N(X, Y)` and Diagonal Specializations

This file constructs the classical modular polynomial `modularPolynomial N : ℤ[X][X]`
whose evaluation at `Y = j(τ)` is `TauCeti.ModularForm.cyclicIsogenyPolynomial N j τ`,
and derives the properties of its diagonal specialization `diagModularPolynomial N : ℤ[X]`:

1. **Rational/Cyclotomic `q`-expansions and Galois descent**: For each primitive upper-triangular
   matrix `A = !![a, b; 0, d]` of determinant `N`, the function `τ ↦ j (A • τ)` has an explicit
   Laurent expansion in `q_N = exp (2 π i τ / N)` over `ℚ(ζ_N)` with algebraic-integer
   coefficients. Galois automorphisms `σ ∈ Gal(ℚ(ζ_N) / ℚ)` permute the representatives `A`,
   forcing the coefficients of `(cyclicIsogenyPolynomial N j τ).coeff k` to have integral
   `q`-expansions and hence be polynomials `P_k ∈ ℤ[X]` in `j`.
2. **Unit leading coefficient when `N` is non-square**: Comparing the `q_N`-order and leading
   coefficient of `diagModularPolynomial N` evaluated at `j` with `∏_A (j(τ) - j(A • τ))` shows
   that `|(diagModularPolynomial N).leadingCoeff| = 1` whenever `¬ IsSquare N`.
3. **Hilbert class polynomial roots**: Every complex root of `diagModularPolynomial N` (for
   non-square `N`) corresponds to a fixed point `τ ∈ ℍ` of a primitive determinant-`N` matrix,
   giving a root of `hilbertClassPolynomial D` for some `D` with `3 ≤ D ≤ 4 N` and
   `D % 4 = 0 ∨ D % 4 = 3`.
-/

public noncomputable section

open Complex Filter HahnSeries Matrix
open UpperHalfPlane hiding I
open scoped Manifold MatrixGroups LaurentSeries PowerSeries Polynomial Real Topology

local notation "𝕢" => Function.Periodic.qParam

namespace Kummer.Schoof

open TauCeti TauCeti.ModularForm FixedDetMatrices BinaryQuadraticForm

/-! ## Section 1: Integer Laurent Expansion of `j` -/

section JLaurentInt

/-- The integral power series `q * j(q) ∈ ℤ⟦X⟧` with constant term `1`. -/
private def jQInt : ℤ⟦X⟧ :=
  PowerSeries.mk fun n ↦ Classical.choose (exists_qExpansion_qParam_mul_j_coeff_eq_intCast n)

private theorem coeff_jQInt_cast (n : ℕ) :
    ((jQInt.coeff n : ℤ) : ℂ) = (qExpansion 1 (fun τ : ℍ ↦ 𝕢 1 τ * j τ)).coeff n := by
  simp only [jQInt, PowerSeries.coeff_mk]
  exact (Classical.choose_spec (exists_qExpansion_qParam_mul_j_coeff_eq_intCast n)).symm

@[simp]
private theorem coeff_jQInt_zero : jQInt.coeff 0 = 1 := by
  apply Int.cast_injective (α := ℂ)
  rw [coeff_jQInt_cast 0, qExpansion_qParam_mul_j_coeff_zero, Int.cast_one]

/-- The integral Laurent `q`-expansion of `j` in `ℤ⸨X⸩`: `q⁻¹ + 744 + 196884 q + ⋯`. -/
private def jLaurentInt : LaurentSeries ℤ :=
  HahnSeries.single (-1) 1 * (jQInt : LaurentSeries ℤ)

private theorem coeff_jLaurentInt_of_lt {n : ℤ} (hn : n < -1) : jLaurentInt.coeff n = 0 := by
  rw [jLaurentInt, HahnSeries.coeff_single_mul, one_mul, PowerSeries.coeff_coe]
  split_ifs with h
  · rfl
  · omega

@[simp]
private theorem coeff_jLaurentInt_neg_one : jLaurentInt.coeff (-1) = 1 := by
  simp [jLaurentInt, HahnSeries.coeff_single_mul, PowerSeries.coeff_coe]

private theorem coeff_jLaurentInt_eq (n : ℕ) :
    jLaurentInt.coeff ((n : ℤ) - 1) = jQInt.coeff n := by
  simp [jLaurentInt, HahnSeries.coeff_single_mul, PowerSeries.coeff_coe]

private theorem coeff_jLaurentInt_cast (n : ℤ) :
    ((jLaurentInt.coeff n : ℤ) : ℂ) = (UpperHalfPlane.laurentQExpansion 1 j).coeff n := by
  rw [jLaurentInt, laurentQExpansion_j]
  rcases lt_or_ge n (-1) with hn | hn
  · simp [HahnSeries.coeff_single_mul, PowerSeries.coeff_coe, show n + 1 < 0 by omega]
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k - 1 := ⟨(n + 1).toNat, by omega⟩
    simp [HahnSeries.coeff_single_mul, PowerSeries.coeff_coe, coeff_jQInt_cast]

private theorem map_jLaurentInt_eq :
    HahnSeries.mapRingHom (Int.castRingHom ℂ) jLaurentInt =
      UpperHalfPlane.laurentQExpansion 1 j := by
  ext n
  rw [HahnSeries.coeff_mapRingHom]
  exact coeff_jLaurentInt_cast n

private theorem orderTop_jLaurentInt : jLaurentInt.orderTop = (-1 : ℤ) :=
  HahnSeries.orderTop_eq_of_le (by simp) fun _ hb ↦ by
    by_contra! hlt; exact hb (coeff_jLaurentInt_of_lt hlt)

end JLaurentInt

/-! ## Section 2: Action & Primitivity of Representatives `primitiveReps N` -/

section Representatives

variable {N : ℕ} [NeZero N]

section RepProps

variable {A : FixedDetMatrix (Fin 2) ℤ N} (hA : A ∈ reps (N : ℤ))
include hA

private lemma rep_entry_properties :
    A.1 1 0 = 0 ∧ 0 < A.1 0 0 ∧ 0 ≤ A.1 0 1 ∧ 0 < A.1 1 1 ∧
      A.1 0 1 < A.1 1 1 ∧ A.1 0 0 * A.1 1 1 = N := by
  obtain ⟨h10, h00, h01, h11⟩ := hA
  have hmul : A.1 0 0 * A.1 1 1 = N := apply_zero_zero_mul_apply_one_one h10
  have hNpos : (0 : ℤ) < N := Int.natCast_pos.mpr (NeZero.pos N)
  have hd_pos : 0 < A.1 1 1 := by nlinarith
  have h01_lt : A.1 0 1 < A.1 1 1 := by rwa [abs_of_nonneg h01, abs_of_pos hd_pos] at h11
  exact ⟨h10, h00, h01, hd_pos, h01_lt, hmul⟩

private lemma rep_nat_properties :
    let a := (A.1 0 0).natAbs
    let b := (A.1 0 1).natAbs
    let d := (A.1 1 1).natAbs
    0 < a ∧ 0 < d ∧ b < d ∧ a * d = N ∧ (a : ℤ) = A.1 0 0 ∧ (b : ℤ) = A.1 0 1 ∧ (d : ℤ) = A.1 1 1 := by
  obtain ⟨_, h00, h01, hd_pos, hd_lt, hmul⟩ := rep_entry_properties hA
  refine ⟨Int.natAbs_pos.mpr h00.ne', Int.natAbs_pos.mpr hd_pos.ne', by omega, ?_,
    Int.natAbs_of_nonneg h00.le, Int.natAbs_of_nonneg h01, Int.natAbs_of_nonneg hd_pos.le⟩
  rw [← Int.natAbs_mul, hmul, Int.natAbs_natCast]

end RepProps

private lemma isPrimitive_upperTri_iff {a b d : ℤ} :
    TauCeti.IsPrimitive !![a, b; 0, d] ↔ Int.gcd a (Int.gcd b d) = 1 := by
  rw [TauCeti.isPrimitive_def]
  constructor
  · rintro ⟨f, hf⟩
    set g : ℕ := Int.gcd a (Int.gcd b d)
    have hga : (g : ℤ) ∣ a := Int.gcd_dvd_left a (Int.gcd b d)
    have hgd_bc : (g : ℤ) ∣ Int.gcd b d := Int.gcd_dvd_right a (Int.gcd b d)
    have hmat : !![a, b; 0, d] =
        a • !![(1 : ℤ), 0; 0, 0] + b • !![0, (1 : ℤ); 0, 0] + d • !![0, 0; 0, (1 : ℤ)] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [hmat, map_add, map_add, map_zsmul, map_zsmul, map_zsmul, zsmul_eq_mul, zsmul_eq_mul,
      zsmul_eq_mul] at hf
    exact Nat.dvd_one.mp (by exact_mod_cast (hf ▸ dvd_add (dvd_add (hga.mul_right _)
      ((hgd_bc.trans (Int.gcd_dvd_left b d)).mul_right _))
      ((hgd_bc.trans (Int.gcd_dvd_right b d)).mul_right _)))
  · intro hgcd
    have h1 := Int.gcd_eq_gcd_ab a (Int.gcd b d)
    have h2 := Int.gcd_eq_gcd_ab b d
    rw [hgcd, Nat.cast_one] at h1
    set u := Int.gcdA a (Int.gcd b d)
    set v := Int.gcdB a (Int.gcd b d) * Int.gcdA b d
    set w := Int.gcdB a (Int.gcd b d) * Int.gcdB b d
    refine ⟨{
      toFun := fun M ↦ u * M 0 0 + v * M 0 1 + w * M 1 1
      map_add' := fun M₁ M₂ ↦ by simp; ring
      map_smul' := fun r M ↦ by simp; ring }, ?_⟩
    change u * a + v * b + w * d = 1
    dsimp only [u, v, w]
    linear_combination -h1 - Int.gcdB a (Int.gcd b d) * h2

section RepProps

variable {A : FixedDetMatrix (Fin 2) ℤ N} (hA : A ∈ reps (N : ℤ))
include hA

private lemma isPrimitive_rep_iff :
    TauCeti.IsPrimitive A.1 ↔ Int.gcd (A.1 0 0) (Int.gcd (A.1 0 1) (A.1 1 1)) = 1 := by
  have h10 := (rep_entry_properties hA).1
  have hmat : A.1 = !![A.1 0 0, A.1 0 1; 0, A.1 1 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [h10]
  conv_lhs => rw [hmat]
  exact isPrimitive_upperTri_iff

private lemma coe_toGLReal_rep_smul (τ : ℍ) :
    ((toGLReal (NeZero.ne (N : ℤ)) A • τ : ℍ) : ℂ) =
      ((A.1 0 0 : ℂ) * τ + A.1 0 1) / A.1 1 1 := by
  have hdet : 0 < ((toGLReal (NeZero.ne (N : ℤ)) A).det : ℝ) := by
    rw [det_toGLReal]; exact Nat.cast_pos.mpr (NeZero.pos N)
  rw [UpperHalfPlane.coe_smul_of_det_pos hdet]
  simp [UpperHalfPlane.num, UpperHalfPlane.denom, toGLReal_apply, (rep_entry_properties hA).1]

private lemma im_toGLReal_rep_smul (τ : ℍ) :
    (toGLReal (NeZero.ne (N : ℤ)) A • τ).im = ((A.1 0 0 : ℝ) / A.1 1 1) * τ.im := by
  have hcoe : (toGLReal (NeZero.ne (N : ℤ)) A • τ).im =
      (((toGLReal (NeZero.ne (N : ℤ)) A • τ : ℍ) : ℂ)).im := rfl
  rw [hcoe, coe_toGLReal_rep_smul hA, show ((A.1 0 0 : ℂ) * τ + A.1 0 1) / A.1 1 1 =
      (((A.1 0 0 : ℝ) / A.1 1 1 : ℝ) : ℂ) * (τ : ℂ) + (((A.1 0 1 : ℝ) / A.1 1 1 : ℝ) : ℂ) by
    push_cast; ring]
  simp [Complex.add_im, Complex.mul_im]

private lemma qParam_one_toGLReal_rep_smul (τ : ℍ) :
    𝕢 1 ((toGLReal (NeZero.ne (N : ℤ)) A • τ : ℍ) : ℂ) =
      Complex.exp (2 * π * I * ((A.1 0 0 * A.1 0 1 : ℤ) : ℂ) / (N : ℂ)) *
        𝕢 (N : ℝ) (τ : ℂ) ^ ((A.1 0 0).natAbs ^ 2) := by
  have ⟨_, h00, _, hd_pos, _, hmul⟩ := rep_entry_properties hA
  rw [coe_toGLReal_rep_smul hA]
  simp only [Function.Periodic.qParam, Complex.ofReal_one, div_one, Complex.ofReal_natCast,
    ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  have ha0 : (A.1 0 0 : ℂ) ≠ 0 := by exact_mod_cast h00.ne'
  have hd0 : (A.1 1 1 : ℂ) ≠ 0 := by exact_mod_cast hd_pos.ne'
  have hN_eq : (N : ℂ) = (A.1 0 0 : ℂ) * (A.1 1 1 : ℂ) := by exact_mod_cast hmul.symm
  have ha_nat : ((A.1 0 0).natAbs : ℂ) = (A.1 0 0 : ℂ) := by
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg h00.le]
  push_cast; rw [ha_nat, hN_eq]; field_simp [ha0, hd0]; ring

end RepProps

private lemma periodic_j_toGLReal_rep (A : FixedDetMatrix (Fin 2) ℤ N) (hA : A ∈ reps (N : ℤ)) :
    Function.Periodic ((fun τ : ℍ ↦ j (toGLReal (NeZero.ne (N : ℤ)) A • τ)) ∘ ofComplex)
      ((N : ℝ) : ℂ) := by
  intro z
  rcases le_or_gt z.im 0 with him | him
  · have himN : (z + (N : ℂ)).im ≤ 0 := by simpa using him
    simp [ofComplex_apply_of_im_nonpos him, ofComplex_apply_of_im_nonpos himN]
  · have himN : 0 < (z + ((N : ℝ) : ℂ)).im := by simpa using him
    let τ : ℍ := ⟨z, him⟩
    let τN : ℍ := ⟨z + ((N : ℝ) : ℂ), himN⟩
    simp only [Function.comp_apply, ofComplex_apply_of_im_pos him, ofComplex_apply_of_im_pos himN]
    have ⟨_, _, _, hd_pos, _, hmul⟩ := rep_entry_properties hA
    let m : ℤ := (A.1 0 0) ^ 2
    have hT : toGLReal (NeZero.ne (N : ℤ)) A • τN =
        (ModularGroup.T ^ m) • (toGLReal (NeZero.ne (N : ℤ)) A • τ) := by
      ext1
      rw [UpperHalfPlane.modular_T_zpow_smul, UpperHalfPlane.coe_vadd,
        coe_toGLReal_rep_smul hA, coe_toGLReal_rep_smul hA]
      have hd0 : (A.1 1 1 : ℂ) ≠ 0 := by exact_mod_cast hd_pos.ne'
      have hN_eq : (N : ℂ) = (A.1 0 0 : ℂ) * (A.1 1 1 : ℂ) := by exact_mod_cast hmul.symm
      change ((A.1 0 0 : ℂ) * (z + ((N : ℝ) : ℂ)) + A.1 0 1) / A.1 1 1 =
        ((m : ℝ) : ℂ) + ((A.1 0 0 : ℂ) * z + A.1 0 1) / A.1 1 1
      dsimp [m]; push_cast; rw [hN_eq]; field_simp [hd0]; ring
    rw [hT, j_smul_SL2Z]

end Representatives

/-! ## Section 3: Meromorphicity at `∞` of Coefficients of `cyclicIsogenyPolynomial N j` -/

section Meromorphic

private lemma periodic_natCast_of_one {f : ℂ → ℂ} (hf : Function.Periodic f ((1 : ℝ) : ℂ)) (m : ℕ) :
    Function.Periodic f ((m : ℝ) : ℂ) := by
  intro z
  induction m with
  | zero => simp
  | succ k ih =>
    simp only [Nat.cast_add, Nat.cast_one, Complex.ofReal_add, Complex.ofReal_one, ← add_assoc]
    exact (hf _).trans ih

private lemma isBoundedAtImInfty_qParam_pow (k : ℕ) :
    IsBoundedAtImInfty (fun τ : ℍ ↦ 𝕢 1 τ ^ k) := by
  rw [UpperHalfPlane.isBoundedAtImInfty_iff]
  refine ⟨1, 0, fun τ _ ↦ ?_⟩
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) (Function.Periodic.norm_qParam_lt_one one_pos τ.im_pos).le

private theorem meromorphicAt_cuspFunction_of_qParam_pow_mul {h : ℝ} (hh : 0 < h) (K : ℕ)
    (f : ℍ → ℂ) (han : AnalyticAt ℂ (cuspFunction h fun τ : ℍ ↦ 𝕢 h τ ^ K * f τ) 0) :
    MeromorphicAt (cuspFunction h f) 0 := by
  have htw := TauCeti.UpperHalfPlane.cuspFunction_qParam_pow_mul_eventuallyEq hh K f
  have heq : cuspFunction h f =ᶠ[𝓝[≠] 0]
      fun q ↦ (q ^ K)⁻¹ * cuspFunction h (fun τ : ℍ ↦ 𝕢 h τ ^ K * f τ) q := by
    filter_upwards [htw, self_mem_nhdsWithin] with q h1 hq
    change cuspFunction h (fun τ : ℍ ↦ 𝕢 h τ ^ K * f τ) q = q ^ K * cuspFunction h f q at h1
    rw [h1, inv_mul_cancel_left₀ (pow_ne_zero K hq)]
  exact ((analyticAt_id.pow K).meromorphicAt.inv.mul han.meromorphicAt).congr heq.symm

section MeromorphicN

variable (N : ℕ) [NeZero N]

private lemma le_im_toGLReal_rep_smul {A : FixedDetMatrix (Fin 2) ℤ N} (hA : A ∈ reps (N : ℤ))
    (A₀ : ℝ) {τ : ℍ} (hτ : (max A₀ 0) * (A.1 1 1 : ℝ) / A.1 0 0 ≤ τ.im) :
    A₀ ≤ (toGLReal (NeZero.ne (N : ℤ)) A • τ).im := by
  obtain ⟨_, h00, _, hd_pos, _, _⟩ := rep_entry_properties hA
  have ha_pos : (0 : ℝ) < A.1 0 0 := by exact_mod_cast h00
  have hd_posR : (0 : ℝ) < A.1 1 1 := by exact_mod_cast hd_pos
  rw [im_toGLReal_rep_smul hA]
  have him : (max A₀ 0) * (A.1 1 1 : ℝ) / A.1 0 0 * ((A.1 0 0 : ℝ) / A.1 1 1) ≤
      ((A.1 0 0 : ℝ) / A.1 1 1) * τ.im :=
    mul_comm ((A.1 0 0 : ℝ) / A.1 1 1) τ.im ▸ mul_le_mul_of_nonneg_right hτ (by positivity)
  rw [show (max A₀ 0) * (A.1 1 1 : ℝ) / A.1 0 0 * ((A.1 0 0 : ℝ) / A.1 1 1) = max A₀ 0 by
    field_simp [ha_pos.ne', hd_posR.ne']] at him
  exact (le_max_left A₀ 0).trans him

private lemma isBoundedAtImInfty_qParam_pow_N_mul_j
    {A : FixedDetMatrix (Fin 2) ℤ N} (hA : A ∈ reps (N : ℤ)) :
    IsBoundedAtImInfty (fun τ : ℍ ↦ 𝕢 1 τ ^ N * j (toGLReal (NeZero.ne (N : ℤ)) A • τ)) := by
  have hbdd := isBoundedAtImInfty_qParam_mul_j
  rw [UpperHalfPlane.isBoundedAtImInfty_iff] at hbdd ⊢
  obtain ⟨M₀, A₀, hM₀⟩ := hbdd
  obtain ⟨_, h00, _, hd_pos, _, hmul⟩ := rep_entry_properties hA
  have hd_posR : (0 : ℝ) < A.1 1 1 := by exact_mod_cast hd_pos
  have ha_le_N : (A.1 0 0 : ℝ) / A.1 1 1 ≤ N := by
    have ha_posR : (0 : ℝ) < A.1 0 0 := by exact_mod_cast h00
    have hN_eq : (N : ℝ) = (A.1 0 0 : ℝ) * A.1 1 1 := by exact_mod_cast hmul.symm
    have h1d : (1 : ℝ) ≤ A.1 1 1 := by exact_mod_cast (by omega : (1 : ℤ) ≤ A.1 1 1)
    rw [hN_eq, div_le_iff₀ hd_posR]
    nlinarith
  refine ⟨max M₀ 0, (max A₀ 0) * (A.1 1 1 : ℝ) / A.1 0 0, fun τ hτ ↦ ?_⟩
  set τ' := toGLReal (NeZero.ne (N : ℤ)) A • τ
  have hbound : ‖𝕢 1 τ' * j τ'‖ ≤ M₀ := hM₀ τ' (le_im_toGLReal_rep_smul N hA A₀ hτ)
  have hq_norm_le : ‖𝕢 1 τ ^ N‖ ≤ ‖𝕢 1 τ'‖ := by
    rw [norm_pow, Function.Periodic.norm_qParam, Function.Periodic.norm_qParam,
      ← Real.exp_nat_mul]
    simp only [div_one]
    apply Real.exp_le_exp.mpr
    change (N : ℝ) * (-2 * π * τ.im) ≤ -2 * π * τ'.im
    dsimp only [τ']
    rw [im_toGLReal_rep_smul hA]
    nlinarith [show 0 ≤ 2 * π * τ.im by positivity]
  have hq'_ne : 𝕢 1 τ' ≠ 0 := Function.Periodic.qParam_ne_zero _
  rw [show 𝕢 1 τ ^ N * j τ' = (𝕢 1 τ ^ N / 𝕢 1 τ') * (𝕢 1 τ' * j τ') by field_simp [hq'_ne],
    norm_mul, norm_div]
  have hdiv_le : ‖𝕢 1 τ ^ N‖ / ‖𝕢 1 τ'‖ ≤ 1 :=
    (div_le_one (norm_pos_iff.mpr hq'_ne)).mpr hq_norm_le
  exact (mul_le_of_le_one_left (norm_nonneg _) hdiv_le).trans (hbound.trans (le_max_left _ _))

private lemma isBoundedAtImInfty_rep_mul_qParam_pow
    {A : FixedDetMatrix (Fin 2) ℤ N} (hA : A ∈ reps (N : ℤ)) :
    IsBoundedAtImInfty (fun τ : ℍ ↦
      𝕢 (N : ℝ) τ ^ ((A.1 0 0).natAbs ^ 2) * j (toGLReal (NeZero.ne (N : ℤ)) A • τ)) := by
  have hbdd := isBoundedAtImInfty_qParam_mul_j
  rw [UpperHalfPlane.isBoundedAtImInfty_iff] at hbdd ⊢
  obtain ⟨M₀, A₀, hM₀⟩ := hbdd
  obtain ⟨_, h00, _, hd_pos, _, hmul⟩ := rep_entry_properties hA
  have ha_pos : (0 : ℝ) < A.1 0 0 := by exact_mod_cast h00
  have hd_posR : (0 : ℝ) < A.1 1 1 := by exact_mod_cast hd_pos
  refine ⟨M₀, (max A₀ 0) * (A.1 1 1 : ℝ) / A.1 0 0, fun τ hτ ↦ ?_⟩
  set τ' := toGLReal (NeZero.ne (N : ℤ)) A • τ
  have hq_norm_eq : ‖𝕢 (N : ℝ) τ ^ ((A.1 0 0).natAbs ^ 2)‖ = ‖𝕢 1 τ'‖ := by
    rw [norm_pow, Function.Periodic.norm_qParam, Function.Periodic.norm_qParam, div_one,
      ← Real.exp_nat_mul]
    congr 1
    change (((A.1 0 0).natAbs ^ 2 : ℕ) : ℝ) * (-2 * π * τ.im / (N : ℝ)) = -2 * π * τ'.im
    dsimp only [τ']
    rw [im_toGLReal_rep_smul hA]
    have ha_nat : ((A.1 0 0).natAbs : ℝ) = (A.1 0 0 : ℝ) := by
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg h00.le]
    have hN_eq : (N : ℝ) = (A.1 0 0 : ℝ) * (A.1 1 1 : ℝ) := by exact_mod_cast hmul.symm
    rw [Nat.cast_pow, ha_nat, hN_eq]
    field_simp [ha_pos.ne', hd_posR.ne']
  rw [norm_mul, hq_norm_eq, ← norm_mul]
  exact hM₀ τ' (le_im_toGLReal_rep_smul N hA A₀ hτ)

private theorem analyticAt_cuspFunction_rep_mul_qParam_pow
    {A : FixedDetMatrix (Fin 2) ℤ N} (hA : A ∈ reps (N : ℤ)) :
    AnalyticAt ℂ (cuspFunction N fun τ : ℍ ↦
      𝕢 (N : ℝ) τ ^ ((A.1 0 0).natAbs ^ 2) * j (toGLReal (NeZero.ne (N : ℤ)) A • τ)) 0 := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hf_per := periodic_j_toGLReal_rep A hA
  refine UpperHalfPlane.analyticAt_cuspFunction_zero hNpos (fun z ↦ ?_) ?_
    (isBoundedAtImInfty_rep_mul_qParam_pow N hA)
  · have hq := TauCeti.UpperHalfPlane.periodic_qParam_comp_ofComplex (h := N) z
    have hf := hf_per z
    dsimp only [Function.comp_apply] at hq hf ⊢
    rw [hq, hf]
  · exact ((Function.Periodic.differentiable_qParam.mdifferentiable.comp
      mdifferentiable_coe).pow ((A.1 0 0).natAbs ^ 2)).mul
      (j_mdifferentiable.comp (mdifferentiable_toGLReal_smul (Nat.cast_pos.mpr (NeZero.pos N)) A))

private theorem meromorphicAt_cuspFunction_j_N : MeromorphicAt (cuspFunction N j) 0 := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hfun : (fun τ : ℍ ↦ 𝕢 (N : ℝ) τ ^ N * j τ) = fun τ : ℍ ↦ 𝕢 1 τ * j τ := by
    funext τ
    rw [show (N : ℝ) = (N : ℝ) * 1 from (mul_one _).symm,
      TauCeti.Periodic.qParam_nat_mul_pow (NeZero.ne N)]
  have hanN : AnalyticAt ℂ (cuspFunction N fun τ : ℍ ↦ 𝕢 (N : ℝ) τ ^ N * j τ) 0 :=
    hfun ▸ UpperHalfPlane.analyticAt_cuspFunction_zero hNpos
      (periodic_natCast_of_one periodic_qParam_mul_j_comp_ofComplex N)
      mdifferentiable_qParam_mul_j isBoundedAtImInfty_qParam_mul_j
  exact meromorphicAt_cuspFunction_of_qParam_pow_mul hNpos N j hanN

private theorem meromorphicAt_cuspFunction_j_rep
    {A : FixedDetMatrix (Fin 2) ℤ N} (hA : A ∈ reps (N : ℤ)) :
    MeromorphicAt (cuspFunction N fun τ : ℍ ↦ j (toGLReal (NeZero.ne (N : ℤ)) A • τ)) 0 :=
  meromorphicAt_cuspFunction_of_qParam_pow_mul (Nat.cast_pos.mpr (NeZero.pos N))
    ((A.1 0 0).natAbs ^ 2) _ (analyticAt_cuspFunction_rep_mul_qParam_pow N hA)

end MeromorphicN

private lemma isBoundedAtImInfty_qParam_pow_mul_coeff_prod {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (z : ι → ℍ → ℂ) (K : ℕ)
    (hz : ∀ i ∈ s, IsBoundedAtImInfty (fun τ : ℍ ↦ 𝕢 1 τ ^ K * z i τ)) :
    ∀ k : ℕ, IsBoundedAtImInfty (fun τ : ℍ ↦
      𝕢 1 τ ^ (K * s.card) * (∏ i ∈ s, (Polynomial.X - Polynomial.C (z i τ))).coeff k) := by
  induction s using Finset.induction_on with
  | empty =>
    intro k
    simp only [Finset.card_empty, mul_zero, pow_zero, Finset.prod_empty, one_mul,
      Polynomial.coeff_one]
    split_ifs <;> exact UpperHalfPlane.isBoundedAtImInfty_iff.mpr ⟨_, 0, fun _ _ ↦ le_rfl⟩
  | insert a s ha ih =>
    intro k
    rw [Finset.card_insert_of_notMem ha, mul_add, mul_one]
    have ih' := fun k ↦ ih (fun i hi ↦ hz i (Finset.mem_insert_of_mem hi)) k
    have ha_bdd := hz a (Finset.mem_insert_self a s)
    cases k with
    | zero =>
      have hfun : (fun τ : ℍ ↦ 𝕢 1 τ ^ (K * s.card + K) *
          (∏ i ∈ insert a s, (Polynomial.X - Polynomial.C (z i τ))).coeff 0) =
          -((fun τ : ℍ ↦ 𝕢 1 τ ^ K * z a τ) * (fun τ : ℍ ↦ 𝕢 1 τ ^ (K * s.card) *
            (∏ i ∈ s, (Polynomial.X - Polynomial.C (z i τ))).coeff 0)) := funext fun τ ↦ by
        simp only [Pi.neg_apply, Pi.mul_apply]
        rw [Finset.prod_insert ha, sub_mul, Polynomial.coeff_sub,
          Polynomial.coeff_X_mul_zero, Polynomial.coeff_C_mul, zero_sub, pow_add]; ring
      rw [hfun]
      exact (ha_bdd.mul (ih' 0)).neg
    | succ k =>
      have hfun : (fun τ : ℍ ↦ 𝕢 1 τ ^ (K * s.card + K) *
          (∏ i ∈ insert a s, (Polynomial.X - Polynomial.C (z i τ))).coeff (k + 1)) =
          (fun τ : ℍ ↦ 𝕢 1 τ ^ K) * (fun τ : ℍ ↦ 𝕢 1 τ ^ (K * s.card) *
            (∏ i ∈ s, (Polynomial.X - Polynomial.C (z i τ))).coeff k) +
            -((fun τ : ℍ ↦ 𝕢 1 τ ^ K * z a τ) * (fun τ : ℍ ↦ 𝕢 1 τ ^ (K * s.card) *
              (∏ i ∈ s, (Polynomial.X - Polynomial.C (z i τ))).coeff (k + 1))) := funext fun τ ↦ by
        simp only [Pi.add_apply, Pi.neg_apply, Pi.mul_apply]
        rw [Finset.prod_insert ha, sub_mul, Polynomial.coeff_sub,
          Polynomial.coeff_X_mul, Polynomial.coeff_C_mul, pow_add]; ring
      rw [hfun]
      exact Filter.BoundedAtFilter.add
        ((isBoundedAtImInfty_qParam_pow K).mul (ih' k)) (ha_bdd.mul (ih' (k + 1))).neg

section MeromorphicN

variable (N : ℕ) [NeZero N]

private theorem meromorphicAt_cuspFunction_coeff_cyclicIsogenyPolynomial (k : ℕ) :
    MeromorphicAt (cuspFunction 1 fun τ : ℍ ↦
      (cyclicIsogenyPolynomial N j τ).coeff k) 0 := by
  classical
  set s := primitiveReps (N : ℤ)
  set c : ℍ → ℂ := fun τ ↦ (cyclicIsogenyPolynomial N j τ).coeff k
  set M := N * s.card
  set g : ℍ → ℂ := fun τ ↦ 𝕢 1 τ ^ M * c τ
  have hc_per : Function.Periodic (c ∘ ofComplex) 1 :=
    UpperHalfPlane.periodic_comp_ofComplex fun τ ↦ by
      simp only [c, ← UpperHalfPlane.modular_T_smul, cyclicIsogenyPolynomial_smul j_smul_SL2Z]
  have hg_per : Function.Periodic (g ∘ ofComplex) 1 := fun z ↦ by
    have hq := TauCeti.UpperHalfPlane.periodic_qParam_comp_ofComplex (h := 1) z
    rw [Complex.ofReal_one] at hq
    have hc := hc_per z
    dsimp only [Function.comp_apply] at hq hc
    dsimp only [Function.comp_apply, g]
    rw [hq, hc]
  have hg_mdiff : MDiff g :=
    ((Function.Periodic.differentiable_qParam.mdifferentiable.comp mdifferentiable_coe).pow M).mul
      (mdifferentiable_coeff_cyclicIsogenyPolynomial j_mdifferentiable k)
  have hg_bdd : IsBoundedAtImInfty g := by
    have hcoeff : ∀ τ : ℍ, c τ =
        (∏ A ∈ s, (Polynomial.X - Polynomial.C (j (toGLReal (NeZero.ne (N : ℤ)) A • τ)))).coeff k := by
      intro τ; dsimp only [c]; rw [cyclicIsogenyPolynomial_def]
    simpa only [g, c, hcoeff, M] using
      isBoundedAtImInfty_qParam_pow_mul_coeff_prod s
        (fun A τ ↦ j (toGLReal (NeZero.ne (N : ℤ)) A • τ)) N
        (fun A hA ↦ isBoundedAtImInfty_qParam_pow_N_mul_j N (mem_primitiveReps.mp hA).1) k
  exact meromorphicAt_cuspFunction_of_qParam_pow_mul one_pos M c
    (UpperHalfPlane.analyticAt_cuspFunction_zero one_pos hg_per hg_mdiff hg_bdd)

end MeromorphicN

end Meromorphic

/-! ## Section 4: Cyclotomic `q_N`-Expansions and Galois Invariance -/

section CyclotomicExpansion

private local instance instIsCyclotomicExtensionRat (N : ℕ) [NeZero N] :
    IsCyclotomicExtension {N} ℚ (CyclotomicField N ℚ) :=
  haveI : NeZero (N : ℚ) := ⟨Nat.cast_ne_zero.mpr (NeZero.ne N)⟩
  CyclotomicField.isCyclotomicExtension N ℚ

variable (N : ℕ) [NeZero N]

private theorem zeta_zpow_eq_of_modEq {a b : ℤ} (h : a ≡ b [ZMOD (N : ℤ)]) :
    (IsCyclotomicExtension.zeta N ℚ (CyclotomicField N ℚ)) ^ a =
      (IsCyclotomicExtension.zeta N ℚ (CyclotomicField N ℚ)) ^ b := by
  set ζ := IsCyclotomicExtension.zeta N ℚ (CyclotomicField N ℚ)
  have hζ_ne : ζ ≠ 0 := (IsCyclotomicExtension.zeta_spec N ℚ (CyclotomicField N ℚ)).ne_zero (NeZero.ne N)
  obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp h
  rw [show b = a + (N : ℤ) * t by linarith, zpow_add₀ hζ_ne, _root_.zpow_mul, zpow_natCast,
    IsCyclotomicExtension.zeta_pow N ℚ (CyclotomicField N ℚ), _root_.one_zpow, mul_one]

/-- The complex embedding of `CyclotomicField N ℚ` sending `zeta N ℚ` to `exp (2 π i / N)`. -/
private def cycloEmbed : CyclotomicField N ℚ →+* ℂ :=
  have hζ := IsCyclotomicExtension.zeta_spec N ℚ (CyclotomicField N ℚ)
  have hζC : Complex.exp (2 * π * I / N) ∈ primitiveRoots N ℂ :=
    (mem_primitiveRoots (NeZero.pos N)).mpr (Complex.isPrimitiveRoot_exp N (NeZero.ne N))
  ((hζ.embeddingsEquivPrimitiveRoots ℂ (Polynomial.cyclotomic.irreducible_rat (NeZero.pos N))).symm
    ⟨Complex.exp (2 * π * I / N), hζC⟩).toRingHom

private theorem cycloEmbed_zeta :
    cycloEmbed N (IsCyclotomicExtension.zeta N ℚ (CyclotomicField N ℚ)) =
      Complex.exp (2 * π * I / N) := by
  dsimp [cycloEmbed]
  set hζ := IsCyclotomicExtension.zeta_spec N ℚ (CyclotomicField N ℚ)
  set hirr := Polynomial.cyclotomic.irreducible_rat (NeZero.pos N)
  set x : primitiveRoots N ℂ := ⟨Complex.exp (2 * π * I / N),
    (mem_primitiveRoots (NeZero.pos N)).mpr (Complex.isPrimitiveRoot_exp N (NeZero.ne N))⟩
  change ((hζ.embeddingsEquivPrimitiveRoots ℂ hirr).symm x :
      CyclotomicField N ℚ →ₐ[ℚ] ℂ)
      (IsCyclotomicExtension.zeta N ℚ (CyclotomicField N ℚ)) = Complex.exp (2 * π * I / N)
  rw [← IsPrimitiveRoot.embeddingsEquivPrimitiveRoots_apply_coe (hζ := hζ) ℂ hirr
      ((hζ.embeddingsEquivPrimitiveRoots ℂ hirr).symm x), Equiv.apply_symm_apply]

private theorem cycloEmbed_injective : Function.Injective (cycloEmbed N) :=
  RingHom.injective (cycloEmbed N)

/-- The `q_N`-expansion coefficient of `𝕢 N τ ^ (a^2) * j (A • τ)` at degree `n : ℕ`. -/
private def twistedRepQCoeff (A : FixedDetMatrix (Fin 2) ℤ N) (n : ℕ) :
    CyclotomicField N ℚ :=
  let a := (A.1 0 0).natAbs
  let b := (A.1 0 1).natAbs
  let K := a ^ 2
  let ζ := IsCyclotomicExtension.zeta N ℚ (CyclotomicField N ℚ)
  if K ∣ n then
    (jQInt.coeff (n / K) : CyclotomicField N ℚ) *
      ζ ^ ((a * b : ℤ) * ((n / K : ℤ) - 1))
  else 0

/-- The formal `q_N`-expansion `L_A ∈ (CyclotomicField N ℚ)⸨X⸩` of `j (A • τ)`. -/
private def repLaurentCyclo (A : FixedDetMatrix (Fin 2) ℤ N) :
    LaurentSeries (CyclotomicField N ℚ) :=
  let a := (A.1 0 0).natAbs
  HahnSeries.single (-((a ^ 2 : ℕ) : ℤ)) 1 *
    ((PowerSeries.mk (twistedRepQCoeff N A) : PowerSeries (CyclotomicField N ℚ)) :
      LaurentSeries (CyclotomicField N ℚ))

private theorem coeff_repLaurentCyclo (A : FixedDetMatrix (Fin 2) ℤ N)
    (hA : A ∈ reps (N : ℤ)) (m : ℤ) :
    (repLaurentCyclo N A).coeff m =
      let a := (A.1 0 0).natAbs
      let b := (A.1 0 1).natAbs
      let K := a ^ 2
      let ζ := IsCyclotomicExtension.zeta N ℚ (CyclotomicField N ℚ)
      if (K : ℤ) ∣ m then
        (jLaurentInt.coeff (m / K) : CyclotomicField N ℚ) * ζ ^ ((a * b : ℤ) * (m / K))
      else 0 := by
  dsimp only
  have ⟨ha, _, _, _, _, _, _⟩ := rep_nat_properties hA
  set a := (A.1 0 0).natAbs
  set b := (A.1 0 1).natAbs
  set K : ℕ := a ^ 2
  set ζ := IsCyclotomicExtension.zeta N ℚ (CyclotomicField N ℚ)
  have hKpos : 0 < K := pow_pos ha 2
  have hKZpos : (0 : ℤ) < K := Int.natCast_pos.mpr hKpos
  rw [repLaurentCyclo, HahnSeries.coeff_single_mul, one_mul, PowerSeries.coeff_coe]
  change (if m - -(K : ℤ) < 0 then 0 else
    (PowerSeries.mk (twistedRepQCoeff N A)).coeff (m - -(K : ℤ)).natAbs) =
    if (K : ℤ) ∣ m then
      (jLaurentInt.coeff (m / (K : ℤ)) : CyclotomicField N ℚ) * ζ ^ ((a * b : ℤ) * (m / (K : ℤ)))
    else 0
  by_cases hdiv : (K : ℤ) ∣ m
  · obtain ⟨k, rfl⟩ := hdiv
    simp only [dvd_mul_right, ↓reduceIte, Int.mul_ediv_cancel_left k hKZpos.ne']
    split_ifs with hkneg
    · have hklt : k < -1 := by nlinarith
      rw [coeff_jLaurentInt_of_lt hklt, Int.cast_zero, zero_mul]
    · have hge : -1 ≤ k := by by_contra! hlt; exact hkneg (by nlinarith)
      obtain ⟨n, hn⟩ : ∃ n : ℕ, k = (n : ℤ) - 1 := ⟨(k + 1).toNat, by omega⟩
      have hnat : ((K : ℤ) * k - -(K : ℤ)).natAbs = K * n := by
        rw [show (K : ℤ) * k - -(K : ℤ) = ((K * n : ℕ) : ℤ) by rw [hn]; push_cast; ring,
          Int.natAbs_natCast]
      have hdiv_int : ((K * n : ℕ) : ℤ) / (K : ℤ) = (n : ℤ) := by
        rw [Nat.cast_mul]; exact Int.mul_ediv_cancel_left (n : ℤ) hKZpos.ne'
      rw [hnat, PowerSeries.coeff_mk, twistedRepQCoeff]
      dsimp only [K, a, ζ]
      split_ifs with hdvd
      · rw [Nat.mul_div_right n (pow_pos ha 2), Nat.cast_mul, Nat.cast_pow,
          Int.mul_ediv_cancel_left (n : ℤ) (pow_ne_zero 2 (Int.natCast_ne_zero.mpr ha.ne')),
          hn, coeff_jLaurentInt_eq n]
      · exact absurd (dvd_mul_right ((A.1 0 0).natAbs ^ 2) n) hdvd
  · simp only [hdiv, ↓reduceIte]
    split_ifs with hneg
    · rfl
    · rw [PowerSeries.coeff_mk, twistedRepQCoeff]
      change (if K ∣ (m - -(K : ℤ)).natAbs then _ else 0) = 0
      split_ifs with hdvd
      · exfalso
        obtain ⟨c, hc⟩ := hdvd
        have h1 : ((m - -(K : ℤ)).natAbs : ℤ) = (K : ℤ) * c := by exact_mod_cast hc
        have h2 : ((m - -(K : ℤ)).natAbs : ℤ) = m + K := by
          rw [Int.natAbs_of_nonneg (not_lt.mp hneg)]; ring
        exact hdiv ⟨(c : ℤ) - 1, by linarith⟩
      · rfl

private theorem orderTop_repLaurentCyclo {A : FixedDetMatrix (Fin 2) ℤ N}
    (hA : A ∈ reps (N : ℤ)) :
    (repLaurentCyclo N A).orderTop = ((-((A.1 0 0).natAbs ^ 2 : ℤ) : ℤ) : WithTop ℤ) := by
  have ⟨ha, _, _, _, _, _, _⟩ := rep_nat_properties hA
  refine HahnSeries.orderTop_eq_of_le ?_ fun m hm ↦ ?_
  · rw [HahnSeries.mem_support, coeff_repLaurentCyclo N A hA]
    simp only [Nat.cast_pow, dvd_neg, dvd_refl, ↓reduceIte]
    have hdiv : (-(((A.1 0 0).natAbs : ℤ) ^ 2) / (((A.1 0 0).natAbs : ℤ) ^ 2)) = -1 := by
      rw [← mul_neg_one (((A.1 0 0).natAbs : ℤ) ^ 2)]
      exact Int.mul_ediv_cancel_left (-1 : ℤ) (pow_ne_zero 2 (Int.natCast_ne_zero.mpr ha.ne'))
    rw [hdiv, coeff_jLaurentInt_neg_one, Int.cast_one, one_mul]
    exact zpow_ne_zero _ ((IsCyclotomicExtension.zeta_spec N ℚ (CyclotomicField N ℚ)).ne_zero (NeZero.ne N))
  · rw [HahnSeries.mem_support, coeff_repLaurentCyclo N A hA] at hm
    by_contra! hlt
    simp only [Nat.cast_pow] at hm hlt
    split_ifs at hm with hdiv
    · obtain ⟨k, rfl⟩ := hdiv
      have hk_div : ((((A.1 0 0).natAbs : ℤ) ^ 2) * k) / (((A.1 0 0).natAbs : ℤ) ^ 2) = k :=
        Int.mul_ediv_cancel_left k (pow_ne_zero 2 (Int.natCast_ne_zero.mpr ha.ne'))
      have hk_lt : k < -1 := by
        have ha2_pos : (0 : ℤ) < ((A.1 0 0).natAbs : ℤ) ^ 2 :=
          sq_pos_of_pos (Int.natCast_pos.mpr ha)
        by_contra! hk_ge; nlinarith
      rw [hk_div, coeff_jLaurentInt_of_lt hk_lt, Int.cast_zero, zero_mul] at hm
      exact hm rfl
    · exact hm rfl

private theorem leadingCoeff_repLaurentCyclo {A : FixedDetMatrix (Fin 2) ℤ N}
    (hA : A ∈ reps (N : ℤ)) :
    (repLaurentCyclo N A).leadingCoeff =
      (IsCyclotomicExtension.zeta N ℚ (CyclotomicField N ℚ)) ^
        (-(((A.1 0 0).natAbs * (A.1 0 1).natAbs : ℕ) : ℤ)) := by
  have ⟨ha, _, _, _, _, _, _⟩ := rep_nat_properties hA
  set K := (A.1 0 0).natAbs ^ 2
  have hord := orderTop_repLaurentCyclo N hA
  have hne : repLaurentCyclo N A ≠ 0 := by rw [← HahnSeries.orderTop_ne_top, hord]; exact WithTop.coe_ne_top
  rw [HahnSeries.leadingCoeff_of_ne_zero hne]
  have huntop : (repLaurentCyclo N A).orderTop.untop (HahnSeries.orderTop_ne_top.mpr hne) = -(K : ℤ) :=
    WithTop.coe_inj.mp (by rw [WithTop.coe_untop, hord]; simp [K])
  rw [huntop, coeff_repLaurentCyclo N A hA]
  simp only [K, Nat.cast_pow, dvd_neg, dvd_refl, ↓reduceIte]
  have hdiv : (-(((A.1 0 0).natAbs : ℤ) ^ 2) / (((A.1 0 0).natAbs : ℤ) ^ 2)) = -1 := by
    rw [← mul_neg_one (((A.1 0 0).natAbs : ℤ) ^ 2)]
    exact Int.mul_ediv_cancel_left (-1 : ℤ) (pow_ne_zero 2 (Int.natCast_ne_zero.mpr ha.ne'))
  rw [hdiv, coeff_jLaurentInt_neg_one, Int.cast_one, one_mul, mul_neg_one, ← Nat.cast_mul]

private theorem isIntegral_coeff_repLaurentCyclo (A : FixedDetMatrix (Fin 2) ℤ N)
    (hA : A ∈ reps (N : ℤ)) (m : ℤ) :
    IsIntegral ℤ ((repLaurentCyclo N A).coeff m) := by
  rw [coeff_repLaurentCyclo N A hA]
  dsimp only
  split_ifs
  · refine IsIntegral.mul (isIntegral_intCast _) ?_
    set ζ := IsCyclotomicExtension.zeta N ℚ (CyclotomicField N ℚ)
    have hζ_int : IsIntegral ℤ ζ := ⟨Polynomial.X ^ N - 1,
      Polynomial.monic_X_pow_sub_C 1 (NeZero.ne N), by
        simp [ζ, IsCyclotomicExtension.zeta_pow N ℚ (CyclotomicField N ℚ)]⟩
    set e : ℤ := (A.1 0 0).natAbs * (A.1 0 1).natAbs * (m / (((A.1 0 0).natAbs ^ 2 : ℕ) : ℤ))
    have he_mod : e ≡ ((e % (N : ℤ)).toNat : ℤ) [ZMOD (N : ℤ)] := by
      rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.natCast_ne_zero.mpr (NeZero.ne N)))]
      exact (Int.mod_modEq e N).symm
    dsimp only [ζ]
    rw [zeta_zpow_eq_of_modEq N he_mod, zpow_natCast]
    exact hζ_int.pow _
  · exact isIntegral_zero

private theorem laurentQExpansion_rep_eq (A : FixedDetMatrix (Fin 2) ℤ N)
    (hA : A ∈ reps (N : ℤ)) :
    UpperHalfPlane.laurentQExpansion N (fun τ : ℍ ↦ j (toGLReal (NeZero.ne (N : ℤ)) A • τ)) =
      HahnSeries.mapRingHom (cycloEmbed N) (repLaurentCyclo N A) := by
  have ⟨ha, _, _, _, _, _, _⟩ := rep_nat_properties hA
  set a := (A.1 0 0).natAbs
  set b := (A.1 0 1).natAbs
  set K := a ^ 2
  have hKpos : 0 < K := pow_pos ha 2
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  set g : ℍ → ℂ := fun τ ↦ 𝕢 (N : ℝ) τ ^ K * j (toGLReal (NeZero.ne (N : ℤ)) A • τ)
  have han : AnalyticAt ℂ (cuspFunction N g) 0 := analyticAt_cuspFunction_rep_mul_qParam_pow N hA
  have hhasSum : ∀ τ : ℍ,
      HasSum (fun n : ℕ ↦ cycloEmbed N (twistedRepQCoeff N A n) • 𝕢 (N : ℝ) τ ^ n) (g τ) := by
    intro τ
    set τ' := toGLReal (NeZero.ne (N : ℤ)) A • τ
    have hbase := hasSum_qExpansion_qParam_mul_j τ'
    have ⟨_, h00, h01, _, _, _⟩ := rep_entry_properties hA
    have ha_nat : (a : ℤ) = A.1 0 0 := Int.natAbs_of_nonneg h00.le
    have hb_nat : (b : ℤ) = A.1 0 1 := Int.natAbs_of_nonneg h01
    set ζC := cycloEmbed N (IsCyclotomicExtension.zeta N ℚ (CyclotomicField N ℚ))
    have hζ_eq : ζC = Complex.exp (2 * π * I / N) := cycloEmbed_zeta N
    have hζC_ne : ζC ≠ 0 := hζ_eq ▸ Complex.exp_ne_zero _
    have hq' : 𝕢 1 (τ' : ℂ) = ζC ^ (a * b) * 𝕢 (N : ℝ) τ ^ K := by
      rw [qParam_one_toGLReal_rep_smul hA, hζ_eq, ← Complex.exp_nat_mul, ← ha_nat, ← hb_nat]
      congr 2; push_cast; ring
    have hrhs : ζC ^ (-(a * b : ℤ)) * (𝕢 1 τ' * j τ') = g τ := by
      rw [hq', ← mul_assoc, ← mul_assoc, ← zpow_natCast ζC (a * b), ← zpow_add₀ hζC_ne,
        Nat.cast_mul, neg_add_cancel, zpow_zero, one_mul]
    have hmul' := hrhs ▸ hbase.mul_left (ζC ^ (-(a * b : ℤ)))
    refine (Function.Injective.hasSum_iff
      (f := fun n ↦ cycloEmbed N (twistedRepQCoeff N A n) • 𝕢 (N : ℝ) τ ^ n)
      (g := fun m : ℕ ↦ K * m)
      (fun _ _ h ↦ Nat.eq_of_mul_eq_mul_left hKpos h)
      fun n hn ↦ ?_).mp (hmul'.congr_fun fun m ↦ ?_)
    · have hnd : ¬ (A.1 0 0).natAbs ^ 2 ∣ n := fun ⟨m, hm⟩ ↦ hn ⟨m, hm.symm⟩
      simp [twistedRepQCoeff, hnd]
    · dsimp only [Function.comp_apply]
      rw [twistedRepQCoeff]
      split_ifs with hdvd
      · rw [Nat.mul_div_right m (pow_pos ha 2), Nat.cast_mul, Nat.cast_pow,
          Int.mul_ediv_cancel_left (m : ℤ) (pow_ne_zero 2 (Int.natCast_ne_zero.mpr ha.ne')),
          map_mul, map_intCast, map_zpow₀, smul_eq_mul, ← coeff_jQInt_cast m, hq', mul_pow,
          ← pow_mul, ← pow_mul, ← zpow_natCast ζC (a * b * m)]
        have hexp : ζC ^ (-(a * b : ℤ)) * ζC ^ ((a * b * m : ℕ) : ℤ) =
            ζC ^ (((A.1 0 0).natAbs : ℤ) * ((A.1 0 1).natAbs : ℤ) * ((m : ℤ) - 1)) := by
          rw [← zpow_add₀ hζC_ne]; congr 1; dsimp only [a, b]; push_cast; ring
        calc ((jQInt.coeff m : ℂ) * ζC ^ (((A.1 0 0).natAbs : ℤ) * ((A.1 0 1).natAbs : ℤ) * ((m : ℤ) - 1))) *
              𝕢 (N : ℝ) τ ^ (K * m)
            = (jQInt.coeff m : ℂ) * (ζC ^ (-(a * b : ℤ)) * ζC ^ ((a * b * m : ℕ) : ℤ)) *
                𝕢 (N : ℝ) τ ^ (K * m) := by rw [hexp]
          _ = ζC ^ (-(a * b : ℤ)) * ((jQInt.coeff m : ℂ) *
                (ζC ^ ((a * b * m : ℕ) : ℤ) * 𝕢 (N : ℝ) τ ^ (K * m))) := by ring
      · exact absurd (dvd_mul_right ((A.1 0 0).natAbs ^ 2) m) hdvd
  have hqexp : qExpansion N g =
      PowerSeries.map (cycloEmbed N) (PowerSeries.mk (twistedRepQCoeff N A)) := by
    ext n; rw [PowerSeries.coeff_map, PowerSeries.coeff_mk]
    exact (TauCeti.UpperHalfPlane.qExpansion_coeff_unique hNpos han hhasSum n).symm
  rw [UpperHalfPlane.laurentQExpansion_eq_of_analyticAt_qParam_pow_mul hNpos han, hqexp,
    repLaurentCyclo, map_mul]
  congr 1
  · ext m; rw [HahnSeries.coeff_mapRingHom, HahnSeries.coeff_single, HahnSeries.coeff_single]
    by_cases hm : m = -(K : ℤ) <;> simp [hm, K, a]
  · rw [HahnSeries.mapRingHom_apply, HahnSeries.map_ofPowerSeries]

section GalRep

variable (u : (ZMod N)ˣ)

/-- Explicit Galois action on `reps (N : ℤ)` corresponding to `u : (ZMod N)ˣ`:
`!![a, b; 0, d] ↦ !![a, (u.val * b) % d; 0, d]`. -/
private def galRep (A : FixedDetMatrix (Fin 2) ℤ N) : FixedDetMatrix (Fin 2) ℤ N :=
  open scoped Classical in
  if hA : A ∈ reps (N : ℤ) then
    ⟨!![A.1 0 0, ((u.val.val : ℤ) * A.1 0 1) % A.1 1 1; 0, A.1 1 1], by
      have ⟨_, _, _, _, _, hmul⟩ := rep_entry_properties hA
      simpa [det_fin_two_of] using hmul⟩
  else A

private lemma galRep_of_mem {A : FixedDetMatrix (Fin 2) ℤ N} (hA : A ∈ reps (N : ℤ)) :
    (galRep N u A).1 = !![A.1 0 0, ((u.val.val : ℤ) * A.1 0 1) % A.1 1 1; 0, A.1 1 1] := by
  have h : galRep N u A = ⟨!![A.1 0 0, ((u.val.val : ℤ) * A.1 0 1) % A.1 1 1; 0, A.1 1 1], by
      have ⟨_, _, _, _, _, hmul⟩ := rep_entry_properties hA
      simpa [det_fin_two_of] using hmul⟩ := by
    simp only [galRep, hA, ↓reduceDIte]
    exact FixedDetMatrices.ext' (Fin 2) ℤ rfl
  exact congrArg Subtype.val h

private lemma galRep_mem_reps {A : FixedDetMatrix (Fin 2) ℤ N} (hA : A ∈ reps (N : ℤ)) :
    galRep N u A ∈ reps (N : ℤ) := by
  have ⟨_, h00, _, hd_pos, _, _⟩ := rep_entry_properties hA
  refine ⟨by simp [galRep_of_mem N u hA], by simp [galRep_of_mem N u hA, h00],
    by simp [galRep_of_mem N u hA, Int.emod_nonneg _ hd_pos.ne'], ?_⟩
  rw [galRep_of_mem N u hA]
  change |((u.val.val : ℤ) * A.1 0 1) % A.1 1 1| < |A.1 1 1|
  rw [abs_of_nonneg (Int.emod_nonneg _ hd_pos.ne'), abs_of_pos hd_pos]
  exact Int.emod_lt_of_pos _ hd_pos

private lemma galRep_mem_primitiveReps {A : FixedDetMatrix (Fin 2) ℤ N}
    (hA : A ∈ primitiveReps (N : ℤ)) : galRep N u A ∈ primitiveReps (N : ℤ) := by
  have ⟨hrep, hprim⟩ := mem_primitiveReps.mp hA
  have hrep' := galRep_mem_reps N u hrep
  refine mem_primitiveReps.mpr ⟨hrep', ?_⟩
  rw [isPrimitive_rep_iff hrep']; rw [isPrimitive_rep_iff hrep] at hprim
  have ⟨_, _, _, hd_pos, _, hmul⟩ := rep_entry_properties hrep
  rw [galRep_of_mem N u hrep]
  set a := A.1 0 0; set b := A.1 0 1; set d := A.1 1 1
  set b' := ((u.val.val : ℤ) * b) % d
  change Int.gcd a (Int.gcd b' d) = 1
  set g : ℕ := Int.gcd a (Int.gcd b' d)
  have hga : (g : ℤ) ∣ a := Int.gcd_dvd_left a _
  have hg_bc : (g : ℤ) ∣ Int.gcd b' d := Int.gcd_dvd_right a _
  have hgb' : (g : ℤ) ∣ b' := hg_bc.trans (Int.gcd_dvd_left b' d)
  have hgd : (g : ℤ) ∣ d := hg_bc.trans (Int.gcd_dvd_right b' d)
  have hgu_b : (g : ℤ) ∣ (u.val.val : ℤ) * b :=
    (Int.mul_ediv_add_emod ((u.val.val : ℤ) * b) d).symm ▸ dvd_add (hgd.mul_right _) hgb'
  have hcop : IsCoprime (u.val.val : ℤ) (N : ℤ) := Nat.isCoprime_iff_coprime.mpr
    ((ZMod.isUnit_iff_coprime u.val.val N).mp (by simp))
  have hgb : (g : ℤ) ∣ b := (hcop.of_isCoprime_of_dvd_right (hgd.trans ⟨a, by linarith⟩)).symm.dvd_of_dvd_mul_left hgu_b
  have dvd_natAbs : ∀ x : ℤ, (g : ℤ) ∣ x → g ∣ x.natAbs := fun x ⟨k, hk⟩ ↦
    ⟨k.natAbs, by rw [hk, Int.natAbs_mul, Int.natAbs_natCast]⟩
  exact Nat.dvd_one.mp (hprim ▸ Nat.dvd_gcd (dvd_natAbs a hga)
    (show g ∣ b.gcd d from Nat.dvd_gcd (dvd_natAbs b hgb) (dvd_natAbs d hgd)))

private lemma galRep_inv_cancel {A : FixedDetMatrix (Fin 2) ℤ N} (hA : A ∈ reps (N : ℤ)) :
    galRep N u⁻¹ (galRep N u A) = A := by
  have ⟨h10, _, h01, _, hd_lt, hmul⟩ := rep_entry_properties hA
  have hrep' := galRep_mem_reps N u hA
  apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j
  · simp [galRep_of_mem N u⁻¹ hrep', galRep_of_mem N u hA]
  · rw [galRep_of_mem N u⁻¹ hrep', galRep_of_mem N u hA]
    change (((u⁻¹.val.val : ℤ) * (((u.val.val : ℤ) * A.1 0 1) % A.1 1 1)) % A.1 1 1) = A.1 0 1
    have hu : ((u⁻¹.val.val : ℤ) * u.val.val) ≡ 1 [ZMOD (N : ℤ)] := by
      rw [← ZMod.intCast_eq_intCast_iff]
      have hval := congrArg (Units.val : (ZMod N)ˣ → ZMod N) (inv_mul_cancel u)
      simp only [Units.val_mul, Units.val_one] at hval; push_cast; simp [hval]
    have hmod_d := Int.ModEq.of_dvd ⟨A.1 0 0, by linarith⟩ hu
    rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod, ← mul_assoc,
      Int.mul_emod ((u⁻¹.val.val : ℤ) * u.val.val) (A.1 0 1), hmod_d, ← Int.mul_emod, one_mul,
      Int.emod_eq_of_lt h01 hd_lt]
  · simp [galRep_of_mem N u⁻¹ hrep', galRep_of_mem N u hA, h10]
  · simp [galRep_of_mem N u⁻¹ hrep', galRep_of_mem N u hA]

end GalRep

private lemma mapRingHom_gal_repLaurentCyclo
    (σ : CyclotomicField N ℚ ≃ₐ[ℚ] CyclotomicField N ℚ)
    {A : FixedDetMatrix (Fin 2) ℤ N} (hA : A ∈ reps (N : ℤ)) :
    HahnSeries.mapRingHom σ.toRingHom (repLaurentCyclo N A) =
      repLaurentCyclo N (galRep N (IsCyclotomicExtension.Rat.galEquivZMod N (CyclotomicField N ℚ) σ) A) := by
  set u := IsCyclotomicExtension.Rat.galEquivZMod N (CyclotomicField N ℚ) σ
  set A' := galRep N u A
  have hA' : A' ∈ reps (N : ℤ) := galRep_mem_reps N u hA
  have ⟨_, h00, h01, _, _, hmul⟩ := rep_entry_properties hA
  have ⟨_, _, h01', _, _, _⟩ := rep_entry_properties hA'
  have ha_eq : (A'.1 0 0).natAbs = (A.1 0 0).natAbs := by simp [A', galRep_of_mem N u hA]
  ext m
  rw [HahnSeries.coeff_mapRingHom, coeff_repLaurentCyclo N A hA, coeff_repLaurentCyclo N A' hA',
    ha_eq]
  dsimp only
  split_ifs with hdiv
  · simp only [map_mul, map_intCast, map_zpow₀]
    set ζ := IsCyclotomicExtension.zeta N ℚ (CyclotomicField N ℚ)
    have hσζ : σ.toRingHom ζ = ζ ^ u.val.val :=
      IsCyclotomicExtension.Rat.galEquivZMod_apply_of_pow_eq N (CyclotomicField N ℚ) σ
        (IsCyclotomicExtension.zeta_pow N ℚ (CyclotomicField N ℚ))
    rw [hσζ]
    congr 1
    rw [← zpow_natCast ζ u.val.val, ← _root_.zpow_mul]
    have hmod : (((A'.1 0 0).natAbs * (A'.1 0 1).natAbs : ℕ) : ℤ) ≡
        (u.val.val : ℤ) * (((A.1 0 0).natAbs * (A.1 0 1).natAbs : ℕ) : ℤ) [ZMOD (N : ℤ)] := by
      have hb'_eq : ((A'.1 0 1).natAbs : ℤ) = ((u.val.val : ℤ) * A.1 0 1) % A.1 1 1 := by
        rw [Int.natAbs_of_nonneg h01']; simp [A', galRep_of_mem N u hA]
      rw [Nat.cast_mul, Nat.cast_mul, hb'_eq, ha_eq, Int.natAbs_of_nonneg h00.le,
        Int.natAbs_of_nonneg h01, Int.ModEq]
      have hq := Int.mul_ediv_add_emod ((u.val.val : ℤ) * A.1 0 1) (A.1 1 1)
      have heq_mul : (A.1 0 0 : ℤ) * (((u.val.val : ℤ) * A.1 0 1) % A.1 1 1) =
          (u.val.val : ℤ) * (A.1 0 0 * A.1 0 1) -
            (N : ℤ) * (((u.val.val : ℤ) * A.1 0 1) / A.1 1 1) := by
        linear_combination A.1 0 0 * hq - hmul * (((u.val.val : ℤ) * A.1 0 1) / A.1 1 1)
      rw [heq_mul, Int.sub_emod, Int.mul_emod_right, sub_zero, Int.emod_emod]
    rw [mul_left_comm (u.val.val : ℤ), ← mul_assoc _ _ (m / _), ← Nat.cast_mul]
    dsimp only [ζ]
    rw [show ((((A.1 0 0).natAbs * (A.1 0 1).natAbs : ℕ) : ℤ) * (u.val.val : ℤ)) *
          (m / (((A.1 0 0).natAbs ^ 2 : ℕ) : ℤ)) =
        ((u.val.val : ℤ) * (((A.1 0 0).natAbs * (A.1 0 1).natAbs : ℕ) : ℤ)) *
          (m / (((A.1 0 0).natAbs ^ 2 : ℕ) : ℤ)) by ring]
    exact (zeta_zpow_eq_of_modEq N (hmod.mul_right (m / (((A.1 0 0).natAbs ^ 2 : ℕ) : ℤ)))).symm.trans
      (by rw [Nat.cast_mul, ha_eq, Nat.cast_pow])
  · simp

private theorem coeff_cyclicIsogenyPolynomial_laurentQExpansion_mem_int (k : ℕ) (n : ℤ) :
    (UpperHalfPlane.laurentQExpansion 1 fun τ : ℍ ↦
      (cyclicIsogenyPolynomial N j τ).coeff k).coeff n ∈
        (algebraMap ℤ ℂ).range := by
  classical
  have : IsGalois ℚ (CyclotomicField N ℚ) :=
    IsCyclotomicExtension.isGalois {N} ℚ (CyclotomicField N ℚ)
  have : FiniteDimensional ℚ (CyclotomicField N ℚ) :=
    IsCyclotomicExtension.finiteDimensional {N} ℚ (CyclotomicField N ℚ)
  set c : ℍ → ℂ := fun τ ↦ (cyclicIsogenyPolynomial N j τ).coeff k
  have hc_per : Function.Periodic (c ∘ ofComplex) 1 :=
    UpperHalfPlane.periodic_comp_ofComplex fun τ ↦ by
      simp only [c, ← UpperHalfPlane.modular_T_smul, cyclicIsogenyPolynomial_smul j_smul_SL2Z]
  have hexp : LaurentSeries.expand ℂ ⟨N, NeZero.pos N⟩ (UpperHalfPlane.laurentQExpansion 1 c) =
      UpperHalfPlane.laurentQExpansion N c := by
    simpa using (UpperHalfPlane.laurentQExpansion_pnat_mul hc_per
      (meromorphicAt_cuspFunction_coeff_cyclicIsogenyPolynomial N k) ⟨N, NeZero.pos N⟩).symm
  let polyC := fun (s : Finset (FixedDetMatrix (Fin 2) ℤ N)) (m : ℕ) (τ : ℍ) ↦
    (∏ A ∈ s, (Polynomial.X - Polynomial.C (j (toGLReal (NeZero.ne (N : ℤ)) A • τ)))).coeff m
  have hprod_aux : ∀ (s : Finset (FixedDetMatrix (Fin 2) ℤ N)), (∀ A ∈ s, A ∈ reps (N : ℤ)) →
      ∀ m : ℕ, MeromorphicAt (cuspFunction N (polyC s m)) 0 ∧
        UpperHalfPlane.laurentQExpansion N (polyC s m) =
          HahnSeries.mapRingHom (cycloEmbed N)
            ((∏ A ∈ s, (Polynomial.X - Polynomial.C (repLaurentCyclo N A))).coeff m) := by
    intro s hs
    induction s using Finset.induction_on with
    | empty =>
      intro m; simp only [polyC, Finset.prod_empty, Polynomial.coeff_one]
      split_ifs <;> exact ⟨UpperHalfPlane.meromorphicAt_cuspFunction_const _, by simp⟩
    | @insert A s hAs ih =>
      have ih' := ih fun B hB ↦ hs B (Finset.mem_insert_of_mem hB)
      have hA_rep := hs A (Finset.mem_insert_self A s)
      set fA : ℍ → ℂ := fun τ ↦ j (toGLReal (NeZero.ne (N : ℤ)) A • τ)
      have hfA_mer := meromorphicAt_cuspFunction_j_rep N hA_rep
      intro m
      cases m with
      | zero =>
        have hfun : polyC (insert A s) 0 = -(fA * polyC s 0) := by
          ext τ; simp [polyC, Finset.prod_insert hAs, sub_mul, fA]
        have hmer₂ := UpperHalfPlane.meromorphicAt_cuspFunction_mul hfA_mer (ih' 0).1
        refine ⟨hfun ▸ UpperHalfPlane.meromorphicAt_cuspFunction_neg hmer₂, ?_⟩
        rw [hfun, UpperHalfPlane.laurentQExpansion_neg hmer₂,
          UpperHalfPlane.laurentQExpansion_mul hfA_mer (ih' 0).1,
          laurentQExpansion_rep_eq N A hA_rep, (ih' 0).2,
          Finset.prod_insert hAs, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_X_mul_zero,
          Polynomial.coeff_C_mul, zero_sub, map_neg, map_mul]
      | succ m =>
        have hfun : polyC (insert A s) (m + 1) = polyC s m - fA * polyC s (m + 1) := by
          ext τ; simp [polyC, Finset.prod_insert hAs, sub_mul, fA]
        have hmer₂ := UpperHalfPlane.meromorphicAt_cuspFunction_mul hfA_mer (ih' (m + 1)).1
        refine ⟨hfun ▸ UpperHalfPlane.meromorphicAt_cuspFunction_sub (ih' m).1 hmer₂, ?_⟩
        rw [hfun, UpperHalfPlane.laurentQExpansion_sub (ih' m).1 hmer₂,
          UpperHalfPlane.laurentQExpansion_mul hfA_mer (ih' (m + 1)).1,
          (ih' m).2, laurentQExpansion_rep_eq N A hA_rep, (ih' (m + 1)).2,
          Finset.prod_insert hAs, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_X_mul,
          Polynomial.coeff_C_mul, map_sub, map_mul]
  obtain ⟨_, h_main⟩ := hprod_aux (primitiveReps (N : ℤ)) (fun A hA ↦ (mem_primitiveReps.mp hA).1) k
  have hc_eq : c = polyC (primitiveReps (N : ℤ)) k := by
    ext τ; dsimp only [c, polyC]; rw [cyclicIsogenyPolynomial_def]
  rw [← hc_eq, ← hexp] at h_main
  set S_cyclo : LaurentSeries (CyclotomicField N ℚ) :=
    (∏ A ∈ primitiveReps (N : ℤ), (Polynomial.X - Polynomial.C (repLaurentCyclo N A))).coeff k
  have hcoeff_eq : (UpperHalfPlane.laurentQExpansion 1 c).coeff n =
      cycloEmbed N (S_cyclo.coeff ((N : ℤ) * n)) := by
    set pN : ℕ+ := ⟨N, NeZero.pos N⟩
    have h1 := congrArg (fun s : LaurentSeries ℂ ↦ s.coeff ((pN : ℤ) * n)) h_main
    rw [LaurentSeries.coeff_expand_mul pN _ n, HahnSeries.coeff_mapRingHom] at h1
    simpa [pN] using h1
  set α : CyclotomicField N ℚ := S_cyclo.coeff ((N : ℤ) * n)
  have hgal : ∀ σ : (CyclotomicField N ℚ) ≃ₐ[ℚ] (CyclotomicField N ℚ), σ α = α := by
    intro σ
    set u := IsCyclotomicExtension.Rat.galEquivZMod N (CyclotomicField N ℚ) σ
    let Φ := Polynomial.mapRingHom (HahnSeries.mapRingHom (Γ := ℤ) σ.toRingHom)
    have hS : HahnSeries.mapRingHom σ.toRingHom S_cyclo = S_cyclo := by
      rw [show HahnSeries.mapRingHom σ.toRingHom S_cyclo =
        (∏ A ∈ primitiveReps (N : ℤ),
          (Polynomial.X - Polynomial.C (HahnSeries.mapRingHom σ.toRingHom (repLaurentCyclo N A)))).coeff k by
        dsimp only [S_cyclo]
        rw [← Polynomial.coeff_map, Polynomial.map_prod]
        congr 2; ext A; simp]
      congr 2
      refine Finset.prod_bij (fun A _ ↦ galRep N u A) (fun A hA ↦ galRep_mem_primitiveReps N u hA)
        (fun A₁ hA₁ A₂ hA₂ heq ↦ by
          have h1 := galRep_inv_cancel N u (mem_primitiveReps.mp hA₁).1
          have h2 := galRep_inv_cancel N u (mem_primitiveReps.mp hA₂).1
          simpa [h1, h2] using congrArg (galRep N u⁻¹) heq)
        (fun B hB ↦ ⟨galRep N u⁻¹ B, galRep_mem_primitiveReps N u⁻¹ hB, by
          simpa using galRep_inv_cancel N u⁻¹ (mem_primitiveReps.mp hB).1⟩)
        (fun A hA ↦ by
          rw [mapRingHom_gal_repLaurentCyclo N σ (mem_primitiveReps.mp hA).1])
    simpa [α] using congrArg (fun s : LaurentSeries (CyclotomicField N ℚ) ↦ s.coeff ((N : ℤ) * n)) hS
  have hmem_bot : α ∈ (⊥ : IntermediateField ℚ (CyclotomicField N ℚ)) := by
    rw [← IsGalois.fixedField_top]; exact fun σ ↦ hgal σ.1
  obtain ⟨q, hq⟩ := IntermediateField.mem_bot.mp hmem_bot
  have hint_S : ∀ P : (LaurentSeries (CyclotomicField N ℚ))[X],
      (∀ d : ℕ, ∀ m : ℤ, IsIntegral ℤ ((P.coeff d).coeff m)) →
      ∀ s : Finset (FixedDetMatrix (Fin 2) ℤ N), (∀ A ∈ s, A ∈ reps (N : ℤ)) →
      ∀ d : ℕ, ∀ m : ℤ,
        IsIntegral ℤ (((P * ∏ A ∈ s, (Polynomial.X - Polynomial.C (repLaurentCyclo N A))).coeff d).coeff m) := by
    intro P hP s
    induction s using Finset.induction_on generalizing P with
    | empty => intro _ d m; simpa using hP d m
    | @insert A s hAs ih =>
      intro hs d m
      rw [Finset.prod_insert hAs, ← mul_assoc]
      refine ih (P * (Polynomial.X - Polynomial.C (repLaurentCyclo N A))) (fun d' m' ↦ ?_)
        (fun B hB ↦ hs B (Finset.mem_insert_of_mem hB)) d m
      have hterm : ∀ d₀ (t : Finset (ℤ × ℤ)),
          IsIntegral ℤ (∑ x ∈ t, (P.coeff d₀).coeff x.1 * (repLaurentCyclo N A).coeff x.2) :=
        fun d₀ t ↦ IsIntegral.sum (s := t)
          (fun x : ℤ × ℤ ↦ (P.coeff d₀).coeff x.1 * (repLaurentCyclo N A).coeff x.2) fun x _ ↦
          (hP d₀ x.1).mul (isIntegral_coeff_repLaurentCyclo N A (hs A (Finset.mem_insert_self A s)) x.2)
      cases d' with
      | zero => simpa [mul_sub, HahnSeries.coeff_mul] using IsIntegral.neg (hterm 0 _)
      | succ d' =>
        simpa [mul_sub, HahnSeries.coeff_mul] using IsIntegral.sub (hP d' m') (hterm (d' + 1) _)
  have hα_int : IsIntegral ℤ α := by
    have h := hint_S 1 (fun d m ↦ by
      simp only [Polynomial.coeff_one]
      split_ifs
      · simp only [HahnSeries.coeff_one]; split_ifs <;> [exact isIntegral_one; exact isIntegral_zero]
      · simp [isIntegral_zero])
      (primitiveReps (N : ℤ)) (fun A hA ↦ (mem_primitiveReps.mp hA).1) k ((N : ℤ) * n)
    simpa [α, S_cyclo] using h
  have hq_int : IsIntegral ℤ q := by
    obtain ⟨p, hp_monic, hp_eval⟩ := hα_int
    refine ⟨p, hp_monic, FaithfulSMul.algebraMap_injective ℚ (CyclotomicField N ℚ) ?_⟩
    rw [map_zero, Polynomial.hom_eval₂, show (algebraMap ℚ (CyclotomicField N ℚ)).comp (algebraMap ℤ ℚ) =
      algebraMap ℤ (CyclotomicField N ℚ) by ext; simp, hq, hp_eval]
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hq_int
  refine ⟨z, ?_⟩
  rw [hcoeff_eq, ← hq, ← hz, ← IsScalarTower.algebraMap_apply ℤ ℚ (CyclotomicField N ℚ)]
  exact (by simp : cycloEmbed N (algebraMap ℤ (CyclotomicField N ℚ) z) = algebraMap ℤ ℂ z).symm

end CyclotomicExpansion

/-! ## Section 5: `modularPolynomial N` and `diagModularPolynomial N` -/

section ModularPolynomial

variable (N : ℕ) [NeZero N]

/-- The `k`-th coefficient polynomial of `Φ_N(X, Y)` as a polynomial in `Y = j` over `ℤ`. -/
private def modularCoeffPoly (k : ℕ) : ℤ[X] :=
  Classical.choose <|
    (TauCeti.ModularForm.exists_aeval_j_eq_iff (R := ℤ)).mpr
      ⟨TauCeti.ModularForm.mdifferentiable_coeff_cyclicIsogenyPolynomial j_mdifferentiable k,
       fun γ τ ↦ by rw [cyclicIsogenyPolynomial_smul j_smul_SL2Z],
       meromorphicAt_cuspFunction_coeff_cyclicIsogenyPolynomial N k,
       fun n _ ↦ coeff_cyclicIsogenyPolynomial_laurentQExpansion_mem_int N k n⟩

private theorem aeval_j_modularCoeffPoly (k : ℕ) (τ : ℍ) :
    Polynomial.aeval (j τ) (modularCoeffPoly N k) =
      (cyclicIsogenyPolynomial N j τ).coeff k :=
  Classical.choose_spec
    ((TauCeti.ModularForm.exists_aeval_j_eq_iff (R := ℤ)).mpr
      ⟨TauCeti.ModularForm.mdifferentiable_coeff_cyclicIsogenyPolynomial j_mdifferentiable k,
       fun γ τ ↦ by rw [cyclicIsogenyPolynomial_smul j_smul_SL2Z],
       meromorphicAt_cuspFunction_coeff_cyclicIsogenyPolynomial N k,
       fun n _ ↦ coeff_cyclicIsogenyPolynomial_laurentQExpansion_mem_int N k n⟩) τ

/-- The classical modular polynomial `Φ_N(X, Y) ∈ ℤ[Y][X]` whose specialization at `Y = j(τ)` is
`cyclicIsogenyPolynomial N j τ`. -/
def modularPolynomial : ℤ[X][X] :=
  ∑ k ∈ Finset.range ((primitiveReps (N : ℤ)).card + 1),
    Polynomial.monomial k (modularCoeffPoly N k)

/-- Evaluating a bivariate polynomial `Φ : ℤ[X][X]` at `(x, y)` in any commutative ring `R`. -/
def evalModular (Φ : ℤ[X][X]) {R : Type*} [CommRing R] (x y : R) : R :=
  Φ.eval₂ ((Polynomial.evalRingHom y).comp (Polynomial.mapRingHom (Int.castRingHom R))) x

theorem evalModular_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (Φ : ℤ[X][X]) (x y : R) :
    f (evalModular Φ x y) = evalModular Φ (f x) (f y) := by
  dsimp [evalModular]
  rw [Polynomial.hom_eval₂]
  congr 1
  apply Polynomial.ringHom_ext
  · intro n
    simp [map_intCast]
  · simp

theorem evalModular_modularPolynomial_eq_cyclicIsogenyPolynomial (τ : ℍ) (x : ℂ) :
    evalModular (modularPolynomial N) x (j τ) = (cyclicIsogenyPolynomial N j τ).eval x := by
  dsimp [evalModular, modularPolynomial]
  set M := (primitiveReps (N : ℤ)).card
  have h1 : (∑ k ∈ Finset.range (M + 1), Polynomial.monomial k (modularCoeffPoly N k)).eval₂
      ((Polynomial.evalRingHom (j τ)).comp (Polynomial.mapRingHom (Int.castRingHom ℂ))) x =
      ∑ k ∈ Finset.range (M + 1),
        (cyclicIsogenyPolynomial N j τ).coeff k * x ^ k := by
    change (Polynomial.eval₂RingHom ((Polynomial.evalRingHom (j τ)).comp
        (Polynomial.mapRingHom (Int.castRingHom ℂ))) x)
        (∑ k ∈ Finset.range (M + 1), Polynomial.monomial k (modularCoeffPoly N k)) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial, RingHom.comp_apply,
      Polynomial.coe_mapRingHom, Polynomial.coe_evalRingHom, ← Polynomial.eval₂_eq_eval_map]
    change Polynomial.eval₂ (algebraMap ℤ ℂ) (j τ) (modularCoeffPoly N k) * x ^ k = _
    rw [← Polynomial.aeval_def, aeval_j_modularCoeffPoly]
  rw [h1, Polynomial.eval_eq_sum_range, natDegree_cyclicIsogenyPolynomial]

/-- The diagonal specialization `Φ_N(X, X) ∈ ℤ[X]` of the classical modular polynomial. -/
def diagModularPolynomial : ℤ[X] :=
  (modularPolynomial N).eval₂ (RingHom.id ℤ[X]) Polynomial.X

theorem eval_diagModularPolynomial {R : Type*} [CommRing R] (x : R) :
    ((diagModularPolynomial N).map (Int.castRingHom R)).eval x =
      evalModular (modularPolynomial N) x x := by
  dsimp [diagModularPolynomial, evalModular]
  suffices h : ∀ (P : ℤ[X][X]) (x : R),
      ((P.eval₂ (RingHom.id ℤ[X]) Polynomial.X).map (Int.castRingHom R)).eval x =
        P.eval₂ ((Polynomial.evalRingHom x).comp (Polynomial.mapRingHom (Int.castRingHom R))) x from
    h (modularPolynomial N) x
  intro P x
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.eval₂_add, Polynomial.map_add, Polynomial.eval_add, hp, hq, Polynomial.eval₂_add]
  | monomial n a =>
    simp [Polynomial.eval₂_monomial, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.coe_mapRingHom]

private theorem aeval_j_diagModularPolynomial (τ : ℍ) :
    Polynomial.aeval (j τ) (diagModularPolynomial N) =
      (cyclicIsogenyPolynomial N j τ).eval (j τ) := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
  change ((diagModularPolynomial N).map (Int.castRingHom ℂ)).eval (j τ) = _
  rw [eval_diagModularPolynomial, evalModular_modularPolynomial_eq_cyclicIsogenyPolynomial]

end ModularPolynomial

/-! ## Section 6: Unit Leading Coefficient of `diagModularPolynomial N` -/

section UnitLeadingCoeff

private theorem orderTop_laurent_j_pow (k : ℕ) :
    (HahnSeries.mapRingHom (Int.castRingHom ℂ) jLaurentInt ^ k).orderTop =
      ((-(k : ℤ) : ℤ) : WithTop ℤ) := by
  rw [← map_pow, HahnSeries.mapRingHom_apply, HahnSeries.orderTop_map_of_injective _ Int.cast_injective]
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, HahnSeries.orderTop_mul, ih, orderTop_jLaurentInt]; norm_cast; omega

private theorem orderTop_laurent_poly (P : ℤ[X]) (hP : P ≠ 0) :
    (Polynomial.eval₂ (HahnSeries.C.comp (Int.castRingHom ℂ))
      (UpperHalfPlane.laurentQExpansion 1 j) P).orderTop =
        ((-(P.natDegree : ℤ) : ℤ) : WithTop ℤ) ∧
    (Polynomial.eval₂ (HahnSeries.C.comp (Int.castRingHom ℂ))
      (UpperHalfPlane.laurentQExpansion 1 j) P).leadingCoeff = (P.leadingCoeff : ℂ) := by
  rw [← map_jLaurentInt_eq]
  set f : ℤ[X] → LaurentSeries ℂ := fun Q ↦
    Polynomial.eval₂ (HahnSeries.C.comp (Int.castRingHom ℂ))
      (HahnSeries.mapRingHom (Int.castRingHom ℂ) jLaurentInt) Q
  have orderTop_hahnC : ∀ {r : ℂ}, r ≠ 0 → (HahnSeries.C r : LaurentSeries ℂ).orderTop = 0 :=
    fun hr ↦ by rw [HahnSeries.C_apply, HahnSeries.orderTop_single hr]; rfl
  have hlt : ∀ Q : ℤ[X], ((-(Q.natDegree : ℤ) : ℤ) : WithTop ℤ) ≤ (f Q).orderTop := by
    intro Q
    rw [show f Q = ∑ k ∈ Finset.range (Q.natDegree + 1),
        HahnSeries.C (Q.coeff k : ℂ) * (HahnSeries.mapRingHom (Int.castRingHom ℂ) jLaurentInt) ^ k by
      dsimp [f]; rw [Polynomial.eval₂_eq_sum_range]; rfl]
    refine Finset.sum_induction _
      (fun s : LaurentSeries ℂ ↦ ((-(Q.natDegree : ℤ) : ℤ) : WithTop ℤ) ≤ s.orderTop)
      (fun _ _ ha hb ↦ (le_min ha hb).trans HahnSeries.min_orderTop_le_orderTop_add) (by simp) ?_
    intro k hk
    by_cases hc : Q.coeff k = 0
    · simp [hc]
    · rw [HahnSeries.orderTop_mul, orderTop_laurent_j_pow k, orderTop_hahnC (by exact_mod_cast hc),
        zero_add]
      exact WithTop.coe_le_coe.mpr (by have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk); omega)
  have hf_split : f P = f P.eraseLead +
      HahnSeries.C (P.leadingCoeff : ℂ) *
        (HahnSeries.mapRingHom (Int.castRingHom ℂ) jLaurentInt) ^ P.natDegree := by
    dsimp [f]
    conv_lhs => rw [← Polynomial.eraseLead_add_C_mul_X_pow P]
    rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_pow,
      Polynomial.eval₂_X]
    rfl
  have hlc_ne : (P.leadingCoeff : ℂ) ≠ 0 := by exact_mod_cast Polynomial.leadingCoeff_ne_zero.mpr hP
  have hord_lead : (HahnSeries.C (P.leadingCoeff : ℂ) *
      (HahnSeries.mapRingHom (Int.castRingHom ℂ) jLaurentInt) ^ P.natDegree).orderTop =
      ((-(P.natDegree : ℤ) : ℤ) : WithTop ℤ) := by
    rw [HahnSeries.orderTop_mul, orderTop_laurent_j_pow P.natDegree, orderTop_hahnC hlc_ne, zero_add]
  have hord_erase : ((-(P.natDegree : ℤ) : ℤ) : WithTop ℤ) < (f P.eraseLead).orderTop := by
    by_cases he : P.eraseLead = 0
    · simp only [f, he, Polynomial.eval₂_zero, HahnSeries.orderTop_zero]
      exact WithTop.coe_lt_top _
    · have hdeg0 : P.natDegree ≠ 0 := fun h0 ↦ he (by
        rw [Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.eraseLead_C])
      have hdeg := Polynomial.eraseLead_natDegree_le P
      exact (WithTop.coe_lt_coe.mpr (by omega)).trans_le (hlt P.eraseLead)
  have hj_lc : (HahnSeries.mapRingHom (Int.castRingHom ℂ) jLaurentInt).leadingCoeff = 1 := by
    have hord1 : (HahnSeries.mapRingHom (Int.castRingHom ℂ) jLaurentInt).orderTop =
        ((-1 : ℤ) : WithTop ℤ) := by simpa using orderTop_laurent_j_pow 1
    have hne1 : HahnSeries.mapRingHom (Int.castRingHom ℂ) jLaurentInt ≠ 0 := by
      rw [← HahnSeries.orderTop_ne_top, hord1]; exact WithTop.coe_ne_top
    rw [HahnSeries.leadingCoeff_of_ne_zero hne1, show (HahnSeries.mapRingHom (Int.castRingHom ℂ) jLaurentInt).orderTop.untop
      (HahnSeries.orderTop_ne_top.mpr hne1) = -1 from WithTop.coe_inj.mp (by rw [WithTop.coe_untop, hord1]),
      HahnSeries.coeff_mapRingHom]
    simp
  have hpow_lc : ∀ n : ℕ, ((HahnSeries.mapRingHom (Int.castRingHom ℂ) jLaurentInt) ^ n).leadingCoeff = 1 := by
    intro n; induction n with
    | zero => simp
    | succ k ih => rw [pow_succ, HahnSeries.leadingCoeff_mul, ih, hj_lc, mul_one]
  have hlead_mono : (HahnSeries.C (P.leadingCoeff : ℂ) *
      (HahnSeries.mapRingHom (Int.castRingHom ℂ) jLaurentInt) ^ P.natDegree).leadingCoeff =
      (P.leadingCoeff : ℂ) := by
    rw [HahnSeries.leadingCoeff_mul, HahnSeries.C_apply, HahnSeries.leadingCoeff_of_single,
      hpow_lc, mul_one]
  change (f P).orderTop = _ ∧ (f P).leadingCoeff = _
  rw [hf_split]
  exact ⟨(HahnSeries.orderTop_add_eq_right (hord_lead.symm ▸ hord_erase)).trans hord_lead,
    (HahnSeries.leadingCoeff_add_eq_right (hord_lead.symm ▸ hord_erase)).trans hlead_mono⟩

theorem isUnit_leadingCoeff_diagModularPolynomial_of_not_isSquare
    {N : ℕ} [NeZero N] (hns : ¬ IsSquare N) :
    IsUnit (diagModularPolynomial N).leadingCoeff := by
  classical
  set P := diagModularPolynomial N
  set f : ℍ → ℂ := fun τ ↦ Polynomial.aeval (j τ) P
  have hf_mer_1 : MeromorphicAt (cuspFunction 1 f) 0 :=
    Polynomial.meromorphicAt_cuspFunction_aeval_j P
  have hf_per_1 : Function.Periodic (f ∘ ofComplex) 1 :=
    UpperHalfPlane.periodic_comp_ofComplex fun τ ↦ by
      simp only [f, ← UpperHalfPlane.modular_T_smul, j_smul_SL2Z]
  let pN : ℕ+ := ⟨N, NeZero.pos N⟩
  have hpN : ((pN : ℕ) : ℝ) * 1 = (N : ℝ) := by simp [pN]
  have hLHS : UpperHalfPlane.laurentQExpansion N f =
      LaurentSeries.expand ℂ pN
        (Polynomial.eval₂ (HahnSeries.C.comp (Int.castRingHom ℂ))
          (UpperHalfPlane.laurentQExpansion 1 j) P) := by
    have hmul := UpperHalfPlane.laurentQExpansion_pnat_mul hf_per_1 hf_mer_1 pN
    rw [hpN] at hmul
    rw [hmul, Polynomial.laurentQExpansion_aeval_j P,
      show algebraMap ℤ ℂ = Int.castRingHom ℂ by ext; simp]
  have hf_eq : f = fun τ ↦ ∏ A ∈ primitiveReps (N : ℤ),
      (j τ - j (toGLReal (NeZero.ne (N : ℤ)) A • τ)) := by
    ext τ
    change Polynomial.aeval (j τ) (diagModularPolynomial N) = _
    rw [aeval_j_diagModularPolynomial, cyclicIsogenyPolynomial_def, Polynomial.eval_prod]
    simp
  have hjN : MeromorphicAt (cuspFunction N j) 0 := meromorphicAt_cuspFunction_j_N N
  have hprod_eq : UpperHalfPlane.laurentQExpansion N f =
      ∏ A ∈ primitiveReps (N : ℤ),
        (UpperHalfPlane.laurentQExpansion N j -
          HahnSeries.mapRingHom (cycloEmbed N) (repLaurentCyclo N A)) := by
    have haux : ∀ s : Finset (FixedDetMatrix (Fin 2) ℤ N), (∀ A ∈ s, A ∈ primitiveReps (N : ℤ)) →
        MeromorphicAt (cuspFunction N fun τ : ℍ ↦
          ∏ A ∈ s, (j τ - j (toGLReal (NeZero.ne (N : ℤ)) A • τ))) 0 ∧
        UpperHalfPlane.laurentQExpansion N (fun τ : ℍ ↦
          ∏ A ∈ s, (j τ - j (toGLReal (NeZero.ne (N : ℤ)) A • τ))) =
        ∏ A ∈ s, (UpperHalfPlane.laurentQExpansion N j -
          HahnSeries.mapRingHom (cycloEmbed N) (repLaurentCyclo N A)) := by
      intro s hs
      induction s using Finset.induction_on with
      | empty => exact ⟨UpperHalfPlane.meromorphicAt_cuspFunction_const 1, by simp⟩
      | @insert A s hAs ih =>
        obtain ⟨ih_mer, ih_eq⟩ := ih fun B hB ↦ hs B (Finset.mem_insert_of_mem hB)
        have hA_rep := (mem_primitiveReps.mp (hs A (Finset.mem_insert_self A s))).1
        have hfA_mer := meromorphicAt_cuspFunction_j_rep N hA_rep
        have hA_mer := UpperHalfPlane.meromorphicAt_cuspFunction_sub hjN hfA_mer
        have hprod_fun : (fun τ : ℍ ↦
            ∏ B ∈ insert A s, (j τ - j (toGLReal (NeZero.ne (N : ℤ)) B • τ))) =
            (j - fun τ : ℍ ↦ j (toGLReal (NeZero.ne (N : ℤ)) A • τ)) *
              fun τ : ℍ ↦ ∏ B ∈ s, (j τ - j (toGLReal (NeZero.ne (N : ℤ)) B • τ)) := by
          ext τ; rw [Finset.prod_insert hAs]; rfl
        refine ⟨hprod_fun ▸ UpperHalfPlane.meromorphicAt_cuspFunction_mul hA_mer ih_mer, ?_⟩
        rw [hprod_fun, UpperHalfPlane.laurentQExpansion_mul hA_mer ih_mer,
          UpperHalfPlane.laurentQExpansion_sub hjN hfA_mer,
          laurentQExpansion_rep_eq N A hA_rep, ih_eq, Finset.prod_insert hAs]
    exact hf_eq ▸ (haux (primitiveReps (N : ℤ)) fun _ h ↦ h).2
  have hjN_eq : UpperHalfPlane.laurentQExpansion N j =
      LaurentSeries.expand ℂ pN (UpperHalfPlane.laurentQExpansion 1 j) := by
    simpa only [hpN] using UpperHalfPlane.laurentQExpansion_pnat_mul periodic_j_comp_ofComplex
      meromorphicAt_cuspFunction_j pN
  have hjN_ord : (UpperHalfPlane.laurentQExpansion N j).orderTop =
      ((-(N : ℤ) : ℤ) : WithTop ℤ) := by
    rw [hjN_eq, LaurentSeries.orderTop_expand, orderTop_laurentQExpansion_j,
      show (-1 : WithTop ℤ) = ((-1 : ℤ) : WithTop ℤ) by simp]
    change N • ((-1 : ℤ) : WithTop ℤ) = ((-(N : ℤ) : ℤ) : WithTop ℤ)
    rw [← WithTop.coe_nsmul]; norm_cast; simp
  have hjN_lc : (UpperHalfPlane.laurentQExpansion N j).leadingCoeff = 1 := by
    have hj_ne1 : UpperHalfPlane.laurentQExpansion 1 j ≠ 0 := by
      rw [← HahnSeries.orderTop_ne_top, orderTop_laurentQExpansion_j]; exact WithTop.coe_ne_top
    have huntop1 : (UpperHalfPlane.laurentQExpansion 1 j).orderTop.untop
        (HahnSeries.orderTop_ne_top.mpr hj_ne1) = -1 :=
      WithTop.coe_inj.mp (by rw [WithTop.coe_untop, orderTop_laurentQExpansion_j]; simp)
    rw [hjN_eq, LaurentSeries.leadingCoeff_expand, HahnSeries.leadingCoeff_of_ne_zero hj_ne1,
      huntop1, ← coeff_jLaurentInt_cast (-1), coeff_jLaurentInt_neg_one, Int.cast_one]
  have hfactor : ∀ A ∈ primitiveReps (N : ℤ),
      let factor := UpperHalfPlane.laurentQExpansion N j -
        HahnSeries.mapRingHom (cycloEmbed N) (repLaurentCyclo N A)
      factor ≠ 0 ∧ ‖factor.leadingCoeff‖ = 1 := by
    intro A hA
    have hrep := (mem_primitiveReps.mp hA).1
    obtain ⟨_, _, _, had, _, _, _⟩ := rep_nat_properties hrep
    set a := (A.1 0 0).natAbs
    have ha_sq_ne : a ^ 2 ≠ N := fun hsq ↦ hns ⟨a, by rw [← sq, hsq]⟩
    set S := HahnSeries.mapRingHom (cycloEmbed N) (repLaurentCyclo N A)
    have hS_ord : S.orderTop = ((-(a ^ 2 : ℤ) : ℤ) : WithTop ℤ) := by
      dsimp [S]
      rw [HahnSeries.mapRingHom_apply, HahnSeries.orderTop_map_of_injective _ (cycloEmbed_injective N),
        orderTop_repLaurentCyclo N hrep]
      exact congrArg (WithTop.some : ℤ → WithTop ℤ) (by simp [a])
    have hS_lc : ‖S.leadingCoeff‖ = 1 := by
      have hS_ne : repLaurentCyclo N A ≠ 0 := by
        rw [← HahnSeries.orderTop_ne_top, orderTop_repLaurentCyclo N hrep]; exact WithTop.coe_ne_top
      have hS_neC : S ≠ 0 := fun h0 ↦
        hS_ne (HahnSeries.mapRingHom_injective (cycloEmbed_injective N) (h0.trans (map_zero _).symm))
      have hS_ord' : S.orderTop = (repLaurentCyclo N A).orderTop := by
        dsimp [S]
        rw [HahnSeries.mapRingHom_apply, HahnSeries.orderTop_map_of_injective _ (cycloEmbed_injective N)]
      rw [HahnSeries.leadingCoeff_of_ne_zero hS_neC,
        show S.orderTop.untop (HahnSeries.orderTop_ne_top.mpr hS_neC) =
          (repLaurentCyclo N A).orderTop.untop (HahnSeries.orderTop_ne_top.mpr hS_ne) from
          WithTop.coe_inj.mp (by rw [WithTop.coe_untop, WithTop.coe_untop, hS_ord'])]
      dsimp [S]
      rw [HahnSeries.coeff_mapRingHom, ← HahnSeries.leadingCoeff_of_ne_zero hS_ne,
        leadingCoeff_repLaurentCyclo N hrep, map_zpow₀, cycloEmbed_zeta,
        show (2 * π * I / N : ℂ) = (((2 * π / N : ℝ) : ℂ) * I) by push_cast; ring,
        norm_zpow, Complex.norm_exp_ofReal_mul_I, _root_.one_zpow]
    rcases lt_or_gt_of_ne ha_sq_ne with hlt | hgt
    · have hord_lt' : (UpperHalfPlane.laurentQExpansion N j).orderTop < S.orderTop := by
        rw [hjN_ord, hS_ord]; exact WithTop.coe_lt_coe.mpr (neg_lt_neg (by exact_mod_cast hlt))
      refine ⟨fun h0 ↦ ?_, ?_⟩
      · have := HahnSeries.orderTop_sub hord_lt'
        rw [h0, HahnSeries.orderTop_zero, hjN_ord] at this
        cases this
      · rw [HahnSeries.leadingCoeff_sub hord_lt', hjN_lc, norm_one]
    · have hord_lt : S.orderTop < (UpperHalfPlane.laurentQExpansion N j).orderTop := by
        rw [hS_ord, hjN_ord]; exact WithTop.coe_lt_coe.mpr (neg_lt_neg (by exact_mod_cast hgt))
      refine ⟨fun h0 ↦ ?_, ?_⟩
      · have := HahnSeries.orderTop_sub hord_lt
        rw [show S - UpperHalfPlane.laurentQExpansion N j =
          -(UpperHalfPlane.laurentQExpansion N j - S) by ring, h0, neg_zero,
          HahnSeries.orderTop_zero, hS_ord] at this
        cases this
      · rw [← neg_sub S (UpperHalfPlane.laurentQExpansion N j), HahnSeries.leadingCoeff_neg,
          norm_neg, HahnSeries.leadingCoeff_sub hord_lt, hS_lc]
  have hnorm_prod : UpperHalfPlane.laurentQExpansion N f ≠ 0 ∧
      ‖(UpperHalfPlane.laurentQExpansion N f).leadingCoeff‖ = 1 := by
    rw [hprod_eq]
    refine Finset.prod_induction _ (fun s : LaurentSeries ℂ ↦ s ≠ 0 ∧ ‖s.leadingCoeff‖ = 1)
      (fun a b ⟨ha, hna⟩ ⟨hb, hnb⟩ ↦ ⟨mul_ne_zero ha hb, by
        rw [HahnSeries.leadingCoeff_mul, norm_mul, hna, hnb, mul_one]⟩)
      ⟨one_ne_zero, by simp⟩ fun A hA ↦ hfactor A hA
  have hP_ne : P ≠ 0 := fun hP0 ↦
    hnorm_prod.1 (by rw [hLHS, hP0, Polynomial.eval₂_zero, map_zero])
  obtain ⟨_, hlc⟩ := orderTop_laurent_poly P hP_ne
  rw [hLHS] at hnorm_prod
  simp only [LaurentSeries.leadingCoeff_expand, hlc, Complex.norm_intCast] at hnorm_prod
  have hnat : P.leadingCoeff.natAbs = 1 := by
    have := hnorm_prod.2
    rw [← Int.cast_abs, Int.abs_eq_natAbs] at this
    exact_mod_cast this
  exact Int.isUnit_iff.mpr (Int.natAbs_eq_iff.mp hnat)

end UnitLeadingCoeff

/-! ## Section 7: Roots of `diagModularPolynomial N` and Hilbert Class Polynomials -/

section ClassPolyRoots

theorem exists_isRoot_hilbertClassPolynomial_of_isRoot_diagModularPolynomial
    {N : ℕ} [NeZero N] (hns : ¬ IsSquare N) {z : ℂ}
    (hz : ((diagModularPolynomial N).map (Int.castRingHom ℂ)).IsRoot z) :
    ∃ D : ℕ, ∃ (_ : NeZero D), 3 ≤ D ∧ D ≤ 4 * N ∧ (D % 4 = 0 ∨ D % 4 = 3) ∧
      (hilbertClassPolynomial D).IsRoot z := by
  obtain ⟨τ, rfl⟩ := TauCeti.ModularForm.j_surjective z
  have hz_cyc : (cyclicIsogenyPolynomial N j τ).IsRoot (j τ) := by
    rwa [Polynomial.IsRoot, ← aeval_j_diagModularPolynomial N τ, Polynomial.aeval_def,
      Polynomial.eval₂_eq_eval_map]
  rw [Polynomial.IsRoot, cyclicIsogenyPolynomial_def, Polynomial.eval_prod,
    Finset.prod_eq_zero_iff] at hz_cyc
  obtain ⟨A, _, hA0⟩ := hz_cyc
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hA0
  obtain ⟨γ, hγ⟩ := TauCeti.ModularGroup.j_eq_j_iff.mp hA0
  have hγA_smul : toGLReal (NeZero.ne (N : ℤ)) (γ⁻¹ • A) • τ = τ := by
    rw [FixedDetMatrices.toGLReal_smul_smul, ← hγ, inv_smul_smul]
  set M := (γ⁻¹ • A).1
  have hM_det : M.det = (N : ℤ) := (γ⁻¹ • A).2
  set f₀ : BinaryQuadraticForm ℤ := ofMatrix M
  have hdet_pos : 0 < ((toGLReal (NeZero.ne (N : ℤ)) (γ⁻¹ • A)).det : ℝ) := by
    rw [det_toGLReal]; exact Nat.cast_pos.mpr (NeZero.pos N)
  have hquad : (f₀.a : ℂ) * (τ : ℂ) ^ 2 + f₀.b * (τ : ℂ) + f₀.c = 0 := by
    have hcoe := congrArg UpperHalfPlane.coe hγA_smul
    rw [UpperHalfPlane.coe_smul_of_det_pos hdet_pos,
      div_eq_iff (UpperHalfPlane.denom_ne_zero _ _)] at hcoe
    simp only [UpperHalfPlane.num, UpperHalfPlane.denom, toGLReal_apply] at hcoe
    change (((M 0 0 : ℤ) : ℝ) : ℂ) * τ + (((M 0 1 : ℤ) : ℝ) : ℂ) =
      (τ : ℂ) * ((((M 1 0 : ℤ) : ℝ) : ℂ) * τ + (((M 1 1 : ℤ) : ℝ) : ℂ)) at hcoe
    simp only [f₀, ofMatrix_a, ofMatrix_b, ofMatrix_c]
    push_cast at hcoe ⊢
    linear_combination -hcoe
  have hf₀_a_ne : f₀.a ≠ 0 := by
    intro ha0
    have hlin : ((f₀.b : ℝ) : ℂ) * τ + ((f₀.c : ℝ) : ℂ) = 0 := by simpa [ha0] using hquad
    have him := congrArg Complex.im hlin
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_im, zero_mul, add_zero,
      Complex.zero_im, Complex.ofReal_re] at him
    have hb0 : f₀.b = 0 := by exact_mod_cast (mul_eq_zero.mp him).resolve_right τ.im_pos.ne'
    have hc0 : f₀.c = 0 := by exact_mod_cast (by simpa [hb0] using hlin : ((f₀.c : ℝ) : ℂ) = 0)
    rw [ofMatrix_b] at hb0; rw [ofMatrix_c] at hc0; rw [ofMatrix_a] at ha0
    have hsq : (N : ℤ) = M 0 0 * M 0 0 := by
      rw [← hM_det, Matrix.det_fin_two, ha0, show M 0 1 = 0 by linarith,
        show M 1 1 = M 0 0 by linarith]
      ring
    refine hns ⟨(M 0 0).natAbs, ?_⟩
    exact_mod_cast (by
      rw [Nat.cast_mul]
      rcases Int.natAbs_eq (M 0 0) with h | h <;> rw [h] at hsq
      · exact hsq
      · linear_combination hsq : (N : ℤ) = ↑((M 0 0).natAbs * (M 0 0).natAbs))
  have hf₀_disc : f₀.discrim < 0 := by
    have hquadR : ((f₀.a : ℝ) : ℂ) * (τ : ℂ) ^ 2 + ((f₀.b : ℝ) : ℂ) * (τ : ℂ) + ((f₀.c : ℝ) : ℂ) = 0 := by
      simpa using hquad
    have him := congrArg Complex.im hquadR
    have hre := congrArg Complex.re hquadR
    have hτim : τ.im ≠ 0 := τ.im_pos.ne'
    have him' : (2 * (f₀.a : ℝ) * τ.re + f₀.b) * τ.im = 0 := by
      simp only [Complex.add_im, Complex.mul_im, sq, Complex.ofReal_re, Complex.ofReal_im,
        add_zero, zero_mul, Complex.zero_im] at him
      change (f₀.a : ℝ) * (τ.re * τ.im + τ.im * τ.re) + f₀.b * τ.im = 0 at him
      linear_combination him
    have hre_τ : (f₀.a : ℝ) * 2 * τ.re + f₀.b = 0 := by
      linarith [(mul_eq_zero.mp him').resolve_right hτim]
    have hre' : (f₀.a : ℝ) * (τ.re ^ 2 - τ.im ^ 2) + f₀.b * τ.re + f₀.c = 0 := by
      simpa [Complex.add_re, Complex.mul_re, sq, Complex.ofReal_re, Complex.ofReal_im] using hre
    have hcalc : -((f₀.b : ℝ) ^ 2 - 4 * f₀.a * f₀.c) = (2 * (f₀.a : ℝ) * τ.im) ^ 2 := by
      linear_combination (4 * (f₀.a : ℝ)) * hre' - (2 * (f₀.a : ℝ) * τ.re + (f₀.b : ℝ)) * hre_τ
    have hpos : 0 < (2 * (f₀.a : ℝ) * τ.im) ^ 2 :=
      sq_pos_of_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast hf₀_a_ne)) hτim)
    exact_mod_cast (by rw [BinaryQuadraticForm.discrim_def, discrim]; push_cast; linarith :
      ((f₀.discrim : ℤ) : ℝ) < 0)
  have hf₀_ne : f₀ ≠ 0 := fun h ↦ hf₀_a_ne (by rw [h]; rfl)
  set c₀ : ℕ := f₀.content
  have hc₀_pos : 0 < c₀ := f₀.content_pos_iff.mpr hf₀_ne
  set ε : ℤ := if 0 < f₀.a then 1 else -1
  have hε_sq : ε ^ 2 = 1 := by dsimp [ε]; split_ifs <;> norm_num
  set f₁ : BinaryQuadraticForm ℤ := ε • f₀.primPart
  have hf₁_prim : f₁.IsPrimitive := by
    dsimp [f₁, ε]; split_ifs
    · simpa using isPrimitive_primPart f₀ hf₀_ne
    · rw [neg_one_zsmul, isPrimitive_iff, content_neg, ← isPrimitive_iff]
      exact isPrimitive_primPart f₀ hf₀_ne
  have hmul_a : (c₀ : ℤ) * f₀.primPart.a = f₀.a :=
    (nsmul_eq_mul c₀ f₀.primPart.a).symm.trans (congrArg BinaryQuadraticForm.a f₀.content_smul_primPart)
  have hf₁_a_pos : 0 < f₁.a := by
    change 0 < ε * f₀.primPart.a
    dsimp [ε]; split_ifs with ha_pos
    · have : 0 < f₀.primPart.a := pos_of_mul_pos_right (hmul_a ▸ ha_pos) (Nat.cast_nonneg _)
      omega
    · have ha_neg : f₀.a < 0 := lt_of_le_of_ne (not_lt.mp ha_pos) hf₀_a_ne
      have : f₀.primPart.a < 0 := neg_of_mul_neg_right (hmul_a ▸ ha_neg) (Nat.cast_nonneg _)
      omega
  have hf₁_disc_rel : (c₀ : ℤ) ^ 2 * f₁.discrim = f₀.discrim := by
    have hf₁_disc : f₁.discrim = f₀.primPart.discrim := by
      change (ε * f₀.primPart.b) ^ 2 - 4 * (ε * f₀.primPart.a) * (ε * f₀.primPart.c) =
        f₀.primPart.b ^ 2 - 4 * f₀.primPart.a * f₀.primPart.c
      calc (ε * f₀.primPart.b) ^ 2 - 4 * (ε * f₀.primPart.a) * (ε * f₀.primPart.c)
          = ε ^ 2 * (f₀.primPart.b ^ 2 - 4 * f₀.primPart.a * f₀.primPart.c) := by ring
        _ = _ := by rw [hε_sq, one_mul]
    rw [hf₁_disc, f₀.discrim_eq_content_sq_mul]
  have hf₀_disc_M : f₀.discrim = M.trace ^ 2 - 4 * (N : ℤ) := by rw [discrim_ofMatrix, hM_det]
  have hf₁_disc_neg : f₁.discrim < 0 := by
    have hc_sq_pos : (0 : ℤ) < (c₀ : ℤ) ^ 2 := sq_pos_of_ne_zero (by exact_mod_cast hc₀_pos.ne')
    nlinarith
  set D : ℕ := (-f₁.discrim).natAbs
  have hD_pos : 0 < D := Int.natAbs_pos.mpr (by omega)
  have hD_eq : f₁.discrim = -(D : ℤ) := by
    dsimp [D]; rw [Int.natAbs_of_nonneg (by omega : 0 ≤ -f₁.discrim)]; ring
  have hD_le : D ≤ 4 * N := by
    have hc_sq_ge1 : (1 : ℤ) ≤ (c₀ : ℤ) ^ 2 := by nlinarith [hc₀_pos]
    have hrel : (c₀ : ℤ) ^ 2 * (D : ℤ) = 4 * (N : ℤ) - M.trace ^ 2 := by
      rw [hD_eq, hf₀_disc_M] at hf₁_disc_rel; linarith
    have : (D : ℤ) ≤ (c₀ : ℤ) ^ 2 * (D : ℤ) := by nlinarith [hD_pos]
    exact_mod_cast (by nlinarith [sq_nonneg M.trace] : (D : ℤ) ≤ 4 * (N : ℤ))
  have hD_mod4 : D % 4 = 0 ∨ D % 4 = 3 := by
    have hdisc_b : -(D : ℤ) = f₁.b ^ 2 - 4 * f₁.a * f₁.c := by
      rw [← hD_eq, BinaryQuadraticForm.discrim_def, discrim]
    rcases Int.even_or_odd f₁.b with ⟨k, hk⟩ | ⟨k, hk⟩
    · left
      have h4 : (D : ℤ) = 4 * (f₁.a * f₁.c - k ^ 2) := by
        rw [hk] at hdisc_b
        linarith [show (k + k) ^ 2 = 4 * k ^ 2 by ring]
      omega
    · right
      have h4 : (D : ℤ) + 1 = 4 * (f₁.a * f₁.c - k ^ 2 - k) := by
        rw [hk] at hdisc_b
        linarith [show (2 * k + 1) ^ 2 = 4 * k ^ 2 + 4 * k + 1 by ring]
      omega
  have hf₁_quad : (f₁.a : ℂ) * (τ : ℂ) ^ 2 + f₁.b * (τ : ℂ) + f₁.c = 0 := by
    set s : ℤ := ε * (c₀ : ℤ)
    have hs_ne : (s : ℂ) ≠ 0 := by
      have : s ≠ 0 := by dsimp [s, ε]; split_ifs <;> omega
      exact_mod_cast this
    have hf₀_eq : f₀ = s • f₁ := by
      dsimp [s, f₁]
      rw [smul_smul, show ε * (c₀ : ℤ) * ε = (c₀ : ℤ) by nlinarith [hε_sq], natCast_zsmul]
      exact f₀.content_smul_primPart.symm
    have heq_a : f₀.a = s * f₁.a := by rw [hf₀_eq]; rfl
    have heq_b : f₀.b = s * f₁.b := by rw [hf₀_eq]; rfl
    have heq_c : f₀.c = s * f₁.c := by rw [hf₀_eq]; rfl
    rw [heq_a, heq_b, heq_c] at hquad
    push_cast at hquad
    exact mul_left_cancel₀ hs_ne (by linear_combination hquad)
  have : NeZero D := ⟨hD_pos.ne'⟩
  have hf₁_mem : f₁ ∈ posDef D ⊓ primitiveForms (-D) :=
    (mem_posDef_inf_primitiveForms D).mpr ⟨hD_eq, hf₁_a_pos, hf₁_prim⟩
  have hτ_eq : τ = root ⟨f₁, hf₁_mem.1⟩ := (eq_root_iff ⟨f₁, hf₁_mem.1⟩ τ).mpr hf₁_quad
  refine ⟨D, ‹NeZero D›, by omega, hD_le, hD_mod4, (isRoot_hilbertClassPolynomial_iff D).mpr
    ⟨Quotient.mk _ ⟨f₁, hf₁_mem⟩, ?_⟩⟩
  rw [singularModulus_mk, ← hτ_eq]

end ClassPolyRoots

end Kummer.Schoof
