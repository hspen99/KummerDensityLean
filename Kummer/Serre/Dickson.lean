/-
Copyright (c) 2026 Kummer Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.ZMod.Units
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Borel

import Kummer.External
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.RingTheory.AdjoinRoot
import TauCeti.Data.ZMod.Units
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.CenterFinTwo
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.FixedPoints
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Simple
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Borel
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Lift
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Perfect
import TauCeti.Topology.Compactification.OnePoint.ProjectiveLine

/-!
# Dickson's Classification, Prime-Power Lifting, and Goursat's Lemma for `GL₂` / `SL₂`

This file develops the finite-group machinery modulo integers needed for Serre's open-image theorem:

1. **Cartan subgroups & normalizers** (`splitCartan`, `splitCartanNormalizer`, `nonSplitCartan`,
   `nonSplitCartanNormalizer`) with index-2 and trace-zero lemmas.
2. **Dickson's classification** (`dickson_classification`) for subgroups `G ≤ GL(2, ZMod p)` (`p ≥ 3`
   prime): either `SL(2, ZMod p) ≤ G`, `G` conjugates into the Borel subgroup, into the split or
   non-split Cartan normalizer, or `|[G]| ≤ 60` in `PGL(2, ZMod p)`.
3. **Prime-power lifting** (`sl2_zmod_prime_pow_eq_top`) for `SL(2, ZMod (p ^ n))` (`p ≥ 5` prime).
4. **Order divisibility** (`natCard_gl2_zmod_prime_pow`, `card_gl2_zmod_not_dvd`).
5. **Simplicity & Goursat's lemma** (`psl2_zmod_prime_isSimpleGroup`,
   `sl2_zmod_prime_normal_eq_top_or_le_center`, `goursat_sl2_single`, `goursat_sl2_product`,
   `goursat_gl2_sl_kernel`).
-/

public section

open Matrix OnePoint
open scoped MatrixGroups commutatorElement

namespace Kummer.Serre

private lemma z01 : (0 : Fin 2) ≠ 1 := by decide
private lemma z10 : (1 : Fin 2) ≠ 0 := by decide

private lemma sl_coe_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    {n : Type*} [DecidableEq n] [Fintype n] (g : Matrix.SpecialLinearGroup n R) :
    ((Matrix.SpecialLinearGroup.map f g : Matrix.SpecialLinearGroup n S) : Matrix n n S) =
      (g : Matrix n n R).map f := rfl

private lemma gl_coe_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    {n : Type*} [DecidableEq n] [Fintype n] (g : GL n R) :
    ((Matrix.GeneralLinearGroup.map f g : GL n S) : Matrix n n S) =
      (g : Matrix n n R).map f := rfl

/-! ## Section 1: Cartan Subgroups and Normalizers -/

section Cartan

private lemma gl_fin_two_inv_coe {R : Type*} [CommRing R] (g : GL (Fin 2) R) :
    ((g⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) =
      (g.det⁻¹ : Rˣ) • Matrix.adjugate (g : Matrix (Fin 2) (Fin 2) R) := by
  have hmul : ((g.det⁻¹ : Rˣ) • Matrix.adjugate (g : Matrix (Fin 2) (Fin 2) R)) *
      (g : Matrix (Fin 2) (Fin 2) R) = 1 := by
    rw [Matrix.smul_mul, Matrix.adjugate_mul, Units.smul_def, smul_smul,
      ← Matrix.GeneralLinearGroup.val_det_apply, ← Units.val_mul,
      inv_mul_cancel, Units.val_one, one_smul]
  have h2 := congrArg (· * ((g⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R)) hmul
  rw [Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one,
    Matrix.mul_one, Matrix.one_mul] at h2
  exact h2.symm

private lemma gl_fin_two_inv_entries {R : Type*} [CommRing R] (a : GL (Fin 2) R) :
    let u := (a.det⁻¹ : Rˣ).1
    ((a⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 0 0 = u * a 1 1 ∧
    ((a⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 0 1 = u * (-a 0 1) ∧
    ((a⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 1 0 = u * (-a 1 0) ∧
    ((a⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 1 1 = u * a 0 0 := by
  have h := gl_fin_two_inv_coe a
  rw [Matrix.adjugate_fin_two, Units.smul_def] at h
  exact ⟨congrFun (congrFun h 0) 0, congrFun (congrFun h 0) 1,
    congrFun (congrFun h 1) 0, congrFun (congrFun h 1) 1⟩

/-- The split Cartan subgroup of diagonal matrices in `GL (Fin 2) (ZMod p)`. -/
def splitCartan (p : ℕ) : Subgroup (GL (Fin 2) (ZMod p)) where
  carrier := { g | (g : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 1 = 0 ∧
    (g : Matrix (Fin 2) (Fin 2) (ZMod p)) 1 0 = 0 }
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    constructor <;>
    simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, ha.1, ha.2, hb.1, hb.2,
      mul_zero, zero_mul, add_zero]
  inv_mem' {a} ha := by
    obtain ⟨_, h01, h10, _⟩ := gl_fin_two_inv_entries a
    exact ⟨by simp [h01, ha.1], by simp [h10, ha.2]⟩

/-- The normalizer of the split Cartan subgroup (monomial matrices) in `GL (Fin 2) (ZMod p)`. -/
def splitCartanNormalizer (p : ℕ) : Subgroup (GL (Fin 2) (ZMod p)) where
  carrier := { g |
    ((g : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 1 = 0 ∧
      (g : Matrix (Fin 2) (Fin 2) (ZMod p)) 1 0 = 0) ∨
    ((g : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 0 = 0 ∧
      (g : Matrix (Fin 2) (Fin 2) (ZMod p)) 1 1 = 0) }
  one_mem' := Or.inl ⟨by simp, by simp⟩
  mul_mem' {a b} ha hb := by
    rcases ha with ⟨ha01, ha10⟩ | ⟨ha00, ha11⟩ <;> rcases hb with ⟨hb01, hb10⟩ | ⟨hb00, hb11⟩
    · exact Or.inl ⟨by simp [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, ha01, hb01],
        by simp [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, ha10, hb10]⟩
    · exact Or.inr ⟨by simp [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, ha01, hb00],
        by simp [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, ha10, hb11]⟩
    · exact Or.inr ⟨by simp [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, ha00, hb10],
        by simp [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, ha11, hb01]⟩
    · exact Or.inl ⟨by simp [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, ha00, hb11],
        by simp [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, ha11, hb00]⟩
  inv_mem' {a} ha := by
    obtain ⟨h00, h01, h10, h11⟩ := gl_fin_two_inv_entries a
    rcases ha with ⟨ha01, ha10⟩ | ⟨ha00, ha11⟩
    · exact Or.inl ⟨by simp [h01, ha01], by simp [h10, ha10]⟩
    · exact Or.inr ⟨by simp [h00, ha11], by simp [h11, ha00]⟩

theorem splitCartan_le_normalizer (p : ℕ) : splitCartan p ≤ splitCartanNormalizer p :=
  fun _ hg ↦ Or.inl hg

section SplitCartanLemmas

variable {p : ℕ}

@[simp]
theorem mem_splitCartan_iff {g : GL (Fin 2) (ZMod p)} :
    g ∈ splitCartan p ↔
      (g : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 1 = 0 ∧
      (g : Matrix (Fin 2) (Fin 2) (ZMod p)) 1 0 = 0 := Iff.rfl

theorem trace_eq_zero_of_mem_splitCartanNormalizer_notMem {g : GL (Fin 2) (ZMod p)}
    (hg : g ∈ splitCartanNormalizer p) (hg' : g ∉ splitCartan p) :
    Matrix.trace (g : Matrix (Fin 2) (Fin 2) (ZMod p)) = 0 := by
  rcases hg with hdiag | hanti
  · exact absurd hdiag hg'
  · simp [Matrix.trace_fin_two, hanti.1, hanti.2]

theorem mul_mem_splitCartan_of_notMem {g₁ g₂ : GL (Fin 2) (ZMod p)}
    (hg₁ : g₁ ∈ splitCartanNormalizer p) (hg₁' : g₁ ∉ splitCartan p)
    (hg₂ : g₂ ∈ splitCartanNormalizer p) (hg₂' : g₂ ∉ splitCartan p) :
    g₁ * g₂ ∈ splitCartan p := by
  rcases hg₁ with h1 | h1; · exact absurd h1 hg₁'
  rcases hg₂ with h2 | h2; · exact absurd h2 hg₂'
  rw [mem_splitCartan_iff]
  constructor <;> simp [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, h1.1, h1.2, h2.1, h2.2]

end SplitCartanLemmas

/-- The non-split Cartan subgroup attached to a non-square `d : ZMod p`. -/
def nonSplitCartan (p : ℕ) (d : ZMod p) (_hd : ¬ IsSquare d) : Subgroup (GL (Fin 2) (ZMod p)) where
  carrier := { g | (g : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 0 =
    (g : Matrix (Fin 2) (Fin 2) (ZMod p)) 1 1 ∧
    (g : Matrix (Fin 2) (Fin 2) (ZMod p)) 1 0 = d *
    (g : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 1 }
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    constructor <;>
    · simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, ha.1, ha.2, hb.1, hb.2]; ring
  inv_mem' {a} ha := by
    obtain ⟨h00, h01, h10, h11⟩ := gl_fin_two_inv_entries a
    exact ⟨by rw [h00, h11, ha.1], by rw [h10, h01, ha.2]; ring⟩

/-- The normalizer of the non-split Cartan subgroup in `GL (Fin 2) (ZMod p)`. -/
def nonSplitCartanNormalizer (p : ℕ) (d : ZMod p) (_hd : ¬ IsSquare d) :
    Subgroup (GL (Fin 2) (ZMod p)) where
  carrier := { g |
    ((g : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 0 =
      (g : Matrix (Fin 2) (Fin 2) (ZMod p)) 1 1 ∧
     (g : Matrix (Fin 2) (Fin 2) (ZMod p)) 1 0 =
      d * (g : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 1) ∨
    ((g : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 0 =
      -(g : Matrix (Fin 2) (Fin 2) (ZMod p)) 1 1 ∧
     (g : Matrix (Fin 2) (Fin 2) (ZMod p)) 1 0 =
      -d * (g : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 1) }
  one_mem' := Or.inl ⟨by simp, by simp⟩
  mul_mem' {a b} ha hb := by
    rcases ha with ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩ <;> rcases hb with ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩
    · exact Or.inl ⟨by simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, ha1, ha2, hb1, hb2]; ring,
        by simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, ha1, ha2, hb1, hb2]; ring⟩
    · exact Or.inr ⟨by simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, ha1, ha2, hb1, hb2]; ring,
        by simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, ha1, ha2, hb1, hb2]; ring⟩
    · exact Or.inr ⟨by simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, ha1, ha2, hb1, hb2]; ring,
        by simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, ha1, ha2, hb1, hb2]; ring⟩
    · exact Or.inl ⟨by simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, ha1, ha2, hb1, hb2]; ring,
        by simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, ha1, ha2, hb1, hb2]; ring⟩
  inv_mem' {a} ha := by
    obtain ⟨h00, h01, h10, h11⟩ := gl_fin_two_inv_entries a
    rcases ha with ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩
    · exact Or.inl ⟨by rw [h00, h11, ha1], by rw [h10, h01, ha2]; ring⟩
    · exact Or.inr ⟨by rw [h00, h11, ha1]; ring, by rw [h10, h01, ha2]; ring⟩

theorem nonSplitCartan_le_normalizer (p : ℕ) (d : ZMod p) (hd : ¬ IsSquare d) :
    nonSplitCartan p d hd ≤ nonSplitCartanNormalizer p d hd :=
  fun _ hg ↦ Or.inl hg

section NonSplitCartanLemmas

variable {p : ℕ} {d : ZMod p} {hd : ¬ IsSquare d}

@[simp]
theorem mem_nonSplitCartan_iff {g : GL (Fin 2) (ZMod p)} :
    g ∈ nonSplitCartan p d hd ↔
      (g : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 0 =
        (g : Matrix (Fin 2) (Fin 2) (ZMod p)) 1 1 ∧
      (g : Matrix (Fin 2) (Fin 2) (ZMod p)) 1 0 =
        d * (g : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 1 := Iff.rfl

theorem mem_nonSplitCartanNormalizer_iff {g : GL (Fin 2) (ZMod p)} :
    g ∈ nonSplitCartanNormalizer p d hd ↔
      g ∈ nonSplitCartan p d hd ∨
        ((g : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 0 =
          -(g : Matrix (Fin 2) (Fin 2) (ZMod p)) 1 1 ∧
         (g : Matrix (Fin 2) (Fin 2) (ZMod p)) 1 0 =
          -d * (g : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 1) :=
  Iff.rfl

theorem trace_eq_zero_of_mem_nonSplitCartanNormalizer_notMem {g : GL (Fin 2) (ZMod p)}
    (hg : g ∈ nonSplitCartanNormalizer p d hd) (hg' : g ∉ nonSplitCartan p d hd) :
    Matrix.trace (g : Matrix (Fin 2) (Fin 2) (ZMod p)) = 0 := by
  rcases hg with h1 | h2
  · exact absurd h1 hg'
  · simp [Matrix.trace_fin_two, h2.1]

theorem mul_mem_nonSplitCartan_of_notMem {g₁ g₂ : GL (Fin 2) (ZMod p)}
    (hg₁ : g₁ ∈ nonSplitCartanNormalizer p d hd) (hg₁' : g₁ ∉ nonSplitCartan p d hd)
    (hg₂ : g₂ ∈ nonSplitCartanNormalizer p d hd) (hg₂' : g₂ ∉ nonSplitCartan p d hd) :
    g₁ * g₂ ∈ nonSplitCartan p d hd := by
  rcases hg₁ with h1 | h1; · exact absurd h1 hg₁'
  rcases hg₂ with h2 | h2; · exact absurd h2 hg₂'
  rw [mem_nonSplitCartan_iff]
  constructor <;>
  · simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, h1.1, h1.2, h2.1, h2.2]; ring

end NonSplitCartanLemmas

section ZModSquares

variable {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p)
include hp3

/-- Over an odd prime `p`, there exists a non-square in `ZMod p`. -/
theorem exists_not_isSquare_zmod : ∃ d : ZMod p, ¬ IsSquare d :=
  FiniteField.exists_nonsquare (F := ZMod p) (by rw [ZMod.ringChar_zmod_n]; omega)

/-- Modulo an odd prime `p`, the ratio of two non-squares is a square. -/
theorem isSquare_div_of_not_isSquare {a b : ZMod p} (ha : ¬ IsSquare a) (hb : ¬ IsSquare b) :
    IsSquare (a / b) := by
  have hchar : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  have ha0 : a ≠ 0 := fun h ↦ ha ⟨0, by simp [h]⟩
  have hb0 : b ≠ 0 := fun h ↦ hb ⟨0, by simp [h]⟩
  have ha_pow : a ^ (Fintype.card (ZMod p) / 2) = -1 :=
    (FiniteField.pow_dichotomy hchar ha0).resolve_left ((FiniteField.isSquare_iff hchar ha0).not.mp ha)
  have hb_pow : b ^ (Fintype.card (ZMod p) / 2) = -1 :=
    (FiniteField.pow_dichotomy hchar hb0).resolve_left ((FiniteField.isSquare_iff hchar hb0).not.mp hb)
  rw [FiniteField.isSquare_iff hchar (div_ne_zero ha0 hb0), div_pow, ha_pow, hb_pow]
  simp

end ZModSquares

end Cartan

/-! ## Section 2: Dickson's Classification for `GL (Fin 2) (ZMod p)` -/

section DicksonClassification

private lemma eq_one_of_pow_prime_eq_one {G : Type*} [Group G] {p : ℕ} [Fact p.Prime]
    {x : G} (hp : x ^ p = 1) (hpm1 : x ^ (p - 1) = 1) : x = 1 := by
  have hcop : Nat.Coprime p (p - 1) := by
    have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
    rw [show p = (p - 1) + 1 by omega]
    exact Nat.coprime_self_add_left.mpr (Nat.coprime_one_left _)
  exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one (hcop ▸ Nat.dvd_gcd
    (orderOf_dvd_iff_pow_eq_one.mpr hp) (orderOf_dvd_iff_pow_eq_one.mpr hpm1)))

private lemma cayley_hamilton_fin_two {R : Type*} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R) :
    M * M - M.trace • M + M.det • (1 : Matrix (Fin 2) (Fin 2) R) = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private lemma transvection_upper_eq {R : Type*} [CommRing R] (b : R) :
    (Matrix.SpecialLinearGroup.transvection (ι := Fin 2) (F := R) z01 b :
      Matrix (Fin 2) (Fin 2) R) = !![1, b; 0, 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.SpecialLinearGroup.transvection_coe]

private lemma transvection_lower_eq {R : Type*} [CommRing R] (b : R) :
    (Matrix.SpecialLinearGroup.transvection (ι := Fin 2) (F := R) z10 b :
      Matrix (Fin 2) (Fin 2) R) = !![1, 0; b, 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.SpecialLinearGroup.transvection_coe]

private lemma orderOf_conj_unit {G : Type*} [Group G] (g x : G) :
    orderOf (g * x * g⁻¹) = orderOf x :=
  orderOf_injective (MulAut.conj g).toMonoidHom (MulAut.conj g).injective x

private def pglMap {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    PGL(2, R) →* PGL(2, S) :=
  QuotientGroup.lift (Subgroup.center (GL (Fin 2) R))
    (Matrix.ProjGenLinGroup.mk.comp (Matrix.GeneralLinearGroup.map φ)) fun g hg ↦ by
      rw [Matrix.GeneralLinearGroup.center_eq_range_scalar, MonoidHom.mem_range] at hg
      obtain ⟨u, rfl⟩ := hg
      simp only [MonoidHom.mem_ker, MonoidHom.comp_apply]
      rw [show (Matrix.GeneralLinearGroup.scalar (Fin 2) u).map φ =
        Matrix.GeneralLinearGroup.scalar (Fin 2) (Units.map φ.toMonoidHom u) from by
        ext i j; fin_cases i <;> fin_cases j <;> simp]
      exact Matrix.ProjGenLinGroup.mk_scalar _

@[simp]
private lemma pglMap_mk {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (g : GL (Fin 2) R) :
    pglMap φ (Matrix.ProjGenLinGroup.mk g) =
      Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.map φ g) := rfl

private lemma pglMap_injective {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (hφ : Function.Injective φ) : Function.Injective (pglMap φ) := by
  rw [injective_iff_map_eq_one]
  intro x hx
  obtain ⟨g, rfl⟩ := Matrix.ProjGenLinGroup.mk_surjective x
  rw [pglMap_mk, Matrix.ProjGenLinGroup.mk_eq_one,
    Matrix.GeneralLinearGroup.mem_center_iff_entries] at hx
  rw [Matrix.ProjGenLinGroup.mk_eq_one, Matrix.GeneralLinearGroup.mem_center_iff_entries]
  exact ⟨hφ (by simpa using hx.1), hφ (by simpa using hx.2.1), hφ (by simpa using hx.2.2)⟩

section OrderOfPrime

variable {p : ℕ} [Fact p.Prime]

private lemma det_eq_one_of_orderOf_prime {u : GL (Fin 2) (ZMod p)} (hu : orderOf u = p) :
    u.det = 1 :=
  eq_one_of_pow_prime_eq_one (p := p)
    (by rw [← map_pow, (congrArg (fun n ↦ u ^ n) hu.symm).trans (pow_orderOf_eq_one u), map_one])
    (by rw [← ZMod.card_units p]; exact pow_card_eq_one)

private lemma notMem_center_of_orderOf_prime {u : GL (Fin 2) (ZMod p)} (hu : orderOf u = p) :
    u ∉ Subgroup.center (GL (Fin 2) (ZMod p)) := by
  intro hc
  rw [Matrix.GeneralLinearGroup.center_eq_range_scalar, MonoidHom.mem_range] at hc
  obtain ⟨s, rfl⟩ := hc
  have hs_p : s ^ p = 1 := by
    have h1 : Matrix.GeneralLinearGroup.scalar (Fin 2) (s ^ p) = 1 := by
      rw [map_pow]
      exact (congrArg (fun n ↦ (Matrix.GeneralLinearGroup.scalar (Fin 2) s) ^ n) hu.symm).trans
        (pow_orderOf_eq_one _)
    exact Units.ext (by
      have h00 := congrArg (fun M : GL (Fin 2) (ZMod p) ↦ (M : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 0) h1
      simpa using h00)
  have hs1 : s = 1 := eq_one_of_pow_prime_eq_one (p := p) hs_p
    (by rw [← ZMod.card_units p]; exact pow_card_eq_one)
  rw [hs1, map_one, orderOf_one] at hu
  exact (Fact.out : p.Prime).ne_one hu.symm

private lemma irreducibility_X_sq_sub_C {d : ZMod p} (hd : ¬ IsSquare d) :
    Irreducible (Polynomial.X ^ 2 - Polynomial.C d) := by
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot
    (by rw [Polynomial.natDegree_X_pow_sub_C]; simp) fun x hx ↦ ?_
  simp only [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hx
  exact hd ⟨x, by simpa [sq] using hx.symm⟩

private lemma mat_pow_p_of_sub_scalar_sq_zero
    {A : Matrix (Fin 2) (Fin 2) (ZMod p)} {u : ZMod p}
    (hu : (A - u • 1) * (A - u • 1) = 0) :
    A ^ p = (u ^ p) • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) := by
  set N := A - u • 1
  have hA : A = u • 1 + N := by simp [N]
  have hpow : ∀ n : ℕ, 1 ≤ n →
      A ^ n = (u ^ n) • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + ((n : ZMod p) * u ^ (n - 1)) • N := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => simp [hA]
    | succ n hn ih =>
      rw [pow_succ, ih, hA]
      calc ((u ^ n) • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + ((n : ZMod p) * u ^ (n - 1)) • N) * (u • 1 + N)
          = (u ^ (n + 1)) • 1 + ((n : ZMod p) * u ^ (n - 1) * u + u ^ n) • N +
              ((n : ZMod p) * u ^ (n - 1)) • (N * N) := by
            simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
              smul_add, add_smul, smul_smul, pow_succ', mul_comm u ((n : ZMod p) * u ^ (n - 1))]
            abel
        _ = (u ^ (n + 1)) • 1 + (((n + 1 : ℕ) : ZMod p) * u ^ n) • N := by
            rw [hu, smul_zero, add_zero]
            congr 2; rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hn]; push_cast; ring
  simpa [ZMod.natCast_self] using hpow p (Fact.out : p.Prime).one_le

private lemma isSquare_algebraMap_adjoinRoot (hp3 : 3 ≤ p) {d : ZMod p} (hd : ¬ IsSquare d)
    (x : ZMod p) :
    IsSquare (algebraMap (ZMod p) (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C d)) x) := by
  by_cases hsq : IsSquare x
  · obtain ⟨s, rfl⟩ := hsq; exact ⟨algebraMap _ _ s, by rw [map_mul]⟩
  · obtain ⟨s, hs⟩ := isSquare_div_of_not_isSquare hp3 hsq hd
    have hd0 : d ≠ 0 := fun h0 ↦ hd ⟨0, by simp [h0]⟩
    have hroot2 : AdjoinRoot.root (Polynomial.X ^ 2 - Polynomial.C d) *
        AdjoinRoot.root (Polynomial.X ^ 2 - Polynomial.C d) = algebraMap (ZMod p) _ d := by
      have h := AdjoinRoot.eval₂_root (Polynomial.X ^ 2 - Polynomial.C d)
      simpa [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, sub_eq_zero, sq] using h
    refine ⟨algebraMap (ZMod p) _ s * AdjoinRoot.root _, ?_⟩
    calc algebraMap (ZMod p) _ x
        = algebraMap (ZMod p) _ (x / d * d) := by rw [div_mul_cancel₀ _ hd0]
      _ = (algebraMap (ZMod p) _ s * algebraMap (ZMod p) _ s) *
            (AdjoinRoot.root _ * AdjoinRoot.root _) := by rw [map_mul, hs, map_mul, hroot2]
      _ = _ := by ring

private lemma sl2_le_of_upper_and_lower (G : Subgroup (GL (Fin 2) (ZMod p)))
    (hup : ∀ t : ZMod p, (Matrix.SpecialLinearGroup.transvection (ι := Fin 2) (F := ZMod p)
      z01 t).toGL ∈ G)
    (hlo : ∀ t : ZMod p, (Matrix.SpecialLinearGroup.transvection (ι := Fin 2) (F := ZMod p)
      z10 t).toGL ∈ G) :
    ∀ A : SL(2, ZMod p), A.toGL ∈ G := by
  intro A
  let K : Subgroup SL(2, ZMod p) := G.comap Matrix.SpecialLinearGroup.toGL
  change A ∈ K
  have hS : ((ModularGroup.S : SL(2, ℤ)) : SL(2, ZMod p)) ∈ K := by
    have hprod : ((ModularGroup.S : SL(2, ℤ)) : SL(2, ZMod p)) =
        Matrix.SpecialLinearGroup.transvection z01 (-1) *
        Matrix.SpecialLinearGroup.transvection z10 1 *
        Matrix.SpecialLinearGroup.transvection z01 (-1) := by
      apply Subtype.ext
      simp only [Matrix.SpecialLinearGroup.coe_mul, transvection_upper_eq, transvection_lower_eq]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [ModularGroup.S, Matrix.mul_apply, Fin.sum_univ_two]
    rw [hprod]
    exact K.mul_mem (K.mul_mem (hup (-1)) (hlo 1)) (hup (-1))
  have hB : TauCeti.SL2Borel (ZMod p) ≤ K := by
    intro B hB
    rw [TauCeti.SL2Borel.mem_iff] at hB
    have ha : IsUnit (B 0 0) := IsUnit.of_mul_eq_one (B 1 1) (by simpa [hB] using B.fin_two_mul_sub_mul_eq_one)
    let a := B 0 0
    let ainv : ZMod p := ((ha.unit⁻¹ : (ZMod p)ˣ) : ZMod p)
    have ha1 : a * ainv = 1 := Units.mul_inv ha.unit
    have ha2 : ainv * a = 1 := Units.inv_mul ha.unit
    have hB11 : B 1 1 = ainv :=
      mul_left_cancel₀ ha.ne_zero (by rw [ha1]; simpa [a, hB] using B.fin_two_mul_sub_mul_eq_one)
    let Sinv : SL(2, ZMod p) := ⟨!![0, 1; -1, 0], by simp [Matrix.det_fin_two]⟩
    have hSinv : ((ModularGroup.S : SL(2, ℤ)) : SL(2, ZMod p))⁻¹ = Sinv := by
      apply inv_eq_of_mul_eq_one_right; apply Subtype.ext
      rw [Matrix.SpecialLinearGroup.coe_mul, sl_coe_map]
      ext i j; fin_cases i <;> fin_cases j <;> simp [ModularGroup.S, Sinv, Matrix.mul_apply, Fin.sum_univ_two]
    have hdiag : (Matrix.SpecialLinearGroup.transvection z01 (-a) *
        Matrix.SpecialLinearGroup.transvection z10 ainv *
        Matrix.SpecialLinearGroup.transvection z01 (-a) *
        ((ModularGroup.S : SL(2, ℤ)) : SL(2, ZMod p))⁻¹ : SL(2, ZMod p)) =
        ⟨!![a, 0; 0, ainv], by simp [Matrix.det_fin_two, ha1]⟩ := by
      rw [hSinv]; apply Subtype.ext
      simp only [Matrix.SpecialLinearGroup.coe_mul, transvection_upper_eq, transvection_lower_eq]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Sinv, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, Fin.zero_eta, Fin.mk_one] <;>
        first
        | linear_combination -a * ha1
        | linear_combination -a * ha1 + a * ha2
        | linear_combination -ha1
        | linear_combination ha2
    have hB_decomp : B = (Matrix.SpecialLinearGroup.transvection z01 (-a) *
        Matrix.SpecialLinearGroup.transvection z10 ainv *
        Matrix.SpecialLinearGroup.transvection z01 (-a) *
        ((ModularGroup.S : SL(2, ℤ)) : SL(2, ZMod p))⁻¹) *
        Matrix.SpecialLinearGroup.transvection z01 (ainv * B 0 1) := by
      apply Subtype.ext
      rw [Matrix.SpecialLinearGroup.coe_mul, hdiag, transvection_upper_eq]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, hB, hB11, a]
      rw [← mul_assoc, ha1, one_mul]
    rw [hB_decomp]
    exact K.mul_mem (K.mul_mem (K.mul_mem (K.mul_mem (hup _) (hlo _)) (hup _)) (K.inv_mem hS)) (hup _)
  have hle : Subgroup.closure (insert ((ModularGroup.S : SL(2, ℤ)) : SL(2, ZMod p))
      (TauCeti.SL2Borel (ZMod p) : Set (SL(2, ZMod p)))) ≤ K := by
    rw [Subgroup.closure_le]
    exact Set.insert_subset hS hB
  rw [TauCeti.SL2Borel.closure_insert_modularGroup_S_eq_top (F := ZMod p)] at hle
  exact hle (Subgroup.mem_top A)

end OrderOfPrime

section DicksonOddPrime

variable {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) (d : ZMod p) (hd : ¬ IsSquare d)
include hp3 d hd

private lemma trace_eq_two_of_orderOf_prime {u : GL (Fin 2) (ZMod p)} (hu : orderOf u = p) :
    Matrix.trace (u : Matrix (Fin 2) (Fin 2) (ZMod p)) = 2 := by
  have hdet_m : (u : Matrix (Fin 2) (Fin 2) (ZMod p)).det = 1 := by
    simpa [← Matrix.GeneralLinearGroup.val_det_apply] using congrArg Units.val (det_eq_one_of_orderOf_prime hu)
  set M : Matrix (Fin 2) (Fin 2) (ZMod p) := (u : Matrix (Fin 2) (Fin 2) (ZMod p))
  set t : ZMod p := M.trace
  have hCH' : M * M - t • M + 1 = 0 := by simpa [hdet_m] using cayley_hamilton_fin_two M
  have hMp : M ^ p = 1 := by
    change ((u ^ p : GL (Fin 2) (ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)) = _
    rw [(congrArg (fun n ↦ u ^ n) hu.symm).trans (pow_orderOf_eq_one u)]; rfl
  have h2_ne_ZMod := two_ne_zero_zmod (p := p) (by have := hp3; omega)
  by_contra ht
  by_cases htm2 : t = -2
  · have hN : (M - (-1 : ZMod p) • 1) * (M - (-1 : ZMod p) • 1) = 0 := by
      have : (M - (-1 : ZMod p) • 1) * (M - (-1 : ZMod p) • 1) = M * M - t • M + 1 := by
        rw [htm2]; ext i j; fin_cases i <;> fin_cases j <;> (simp [Matrix.mul_apply, Fin.sum_univ_two]; ring)
      rw [this, hCH']
    have hMp_val := mat_pow_p_of_sub_scalar_sq_zero hN
    rw [hMp, ((Fact.out : p.Prime).odd_of_ne_two (by omega)).neg_one_pow, _root_.neg_smul, one_smul] at hMp_val
    have h00 := congrFun (congrFun hMp_val 0) 0
    simp only [Matrix.one_apply_eq, Matrix.neg_apply] at h00
    exact h2_ne_ZMod (by linear_combination h00)
  have hdisc_ne : t ^ 2 - 4 ≠ 0 := fun h0 ↦ by
    rcases mul_eq_zero.mp (show (t - 2) * (t + 2) = 0 by linear_combination h0) with h | h
    · exact ht (sub_eq_zero.mp h)
    · exact htm2 (eq_neg_of_add_eq_zero_left h)
  let f : Polynomial (ZMod p) := Polynomial.X ^ 2 - Polynomial.C d
  have : Fact (Irreducible f) := ⟨irreducibility_X_sq_sub_C hd⟩
  let E := AdjoinRoot f
  have : CharP E p := charP_of_injective_algebraMap (algebraMap (ZMod p) E).injective p
  obtain ⟨δ, hδ⟩ := isSquare_algebraMap_adjoinRoot hp3 hd (t ^ 2 - 4)
  have h2_ne : (2 : E) ≠ 0 := fun h0 ↦ h2_ne_ZMod
    ((algebraMap (ZMod p) E).injective (by simpa [map_ofNat] using h0))
  have h4_ne : (4 : E) ≠ 0 := by rw [show (4 : E) = 2 * 2 by norm_num]; exact mul_ne_zero h2_ne h2_ne
  let lam₁ : E := (algebraMap (ZMod p) E t + δ) / 2
  let lam₂ : E := (algebraMap (ZMod p) E t - δ) / 2
  have hsum : lam₁ + lam₂ = algebraMap (ZMod p) E t := by simp only [lam₁, lam₂]; field_simp [h2_ne]; ring
  have hprod : lam₁ * lam₂ = 1 := by
    have hδ' : δ * δ = algebraMap (ZMod p) E t ^ 2 - 4 := by
      have hδ1 := hδ.symm
      simpa [E, map_sub, map_pow, map_ofNat] using hδ1
    simp only [lam₁, lam₂]; field_simp [h2_ne, h4_ne]
    calc (algebraMap (ZMod p) E t + δ) * (algebraMap (ZMod p) E t - δ)
        = algebraMap (ZMod p) E t ^ 2 - δ * δ := by ring
      _ = 2 ^ 2 := by rw [hδ']; ring
  have hlam_ne : lam₁ ≠ lam₂ := fun heq ↦ hdisc_ne <| (algebraMap (ZMod p) E).injective <| by
    have h2δ : 2 * δ = 0 := by
      have : (algebraMap (ZMod p) E t + δ) / 2 - (algebraMap (ZMod p) E t - δ) / 2 = 0 := sub_eq_zero.mpr heq
      field_simp [h2_ne] at this; linear_combination this
    have hδ0 : δ = 0 := (mul_eq_zero.mp h2δ).resolve_left h2_ne
    rw [hδ, hδ0, mul_zero, map_zero]
  let ME : Matrix (Fin 2) (Fin 2) E := M.map (algebraMap (ZMod p) E)
  have hME2 : ME * ME - algebraMap (ZMod p) E t • ME + 1 = 0 := by
    ext i j
    have h1 := congrArg (algebraMap (ZMod p) E) (congrFun (congrFun hCH' i) j)
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply, Matrix.zero_apply, map_sub, map_add, map_sum, map_mul, map_zero] at h1 ⊢
    split_ifs at h1 ⊢ <;> simpa [ME] using h1
  have hME_fac (μ ν : E) (hs : μ + ν = algebraMap (ZMod p) E t) (hp : μ * ν = 1) :
      (ME - μ • 1) * (ME - ν • 1) = 0 := by
    calc (ME - μ • 1) * (ME - ν • 1)
        = ME * ME - (μ + ν) • ME + (μ * ν) • 1 := by
          ext i j; fin_cases i <;> fin_cases j <;> (simp [Matrix.mul_apply, Fin.sum_univ_two]; ring)
      _ = 0 := by rw [hs, hp, one_smul, hME2]
  have hMEp : ME ^ p = 1 := by
    simpa [ME, ← RingHom.mapMatrix_apply, map_pow, map_one] using
      congrArg (Matrix.map · (algebraMap (ZMod p) E)) hMp
  have h_root_eq_one (μ ν : E) (hfac : (ME - μ • 1) * (ME - ν • 1) = 0)
      (htr_ne : algebraMap (ZMod p) E t ≠ 2 * ν) : μ = 1 := by
    have hne : ME - ν • 1 ≠ 0 := fun h0 ↦ htr_ne <| by
      have ht_eq : ME.trace = algebraMap (ZMod p) E t := by simp [ME, t, Matrix.trace_fin_two]
      rw [← ht_eq, sub_eq_zero.mp h0]; simp; ring
    have pow_sub_factor : ∀ n : ℕ, ∃ Q : Matrix (Fin 2) (Fin 2) E,
        ME ^ n - (μ ^ n) • (1 : Matrix (Fin 2) (Fin 2) E) = Q * (ME - μ • 1) := by
      intro n; induction n with
      | zero => exact ⟨0, by simp⟩
      | succ n ih =>
        obtain ⟨Q, hQ⟩ := ih
        refine ⟨ME * Q + (μ ^ n) • 1, ?_⟩
        calc ME ^ (n + 1) - (μ ^ (n + 1)) • 1
            = ME * (ME ^ n - (μ ^ n) • 1) + (μ ^ n) • (ME - μ • 1) := by
              rw [pow_succ', pow_succ, mul_sub, mul_smul_comm, mul_one, smul_sub, smul_smul]; abel
          _ = (ME * Q + (μ ^ n) • 1) * (ME - μ • 1) := by
              rw [hQ, add_mul, mul_assoc, smul_mul_assoc, one_mul]
    obtain ⟨Q, hQ⟩ := pow_sub_factor p
    have hmul0 : (1 - μ ^ p) • (ME - ν • 1) = 0 := by
      have h1 : (ME ^ p - (μ ^ p) • 1) * (ME - ν • 1) = Q * ((ME - μ • 1) * (ME - ν • 1)) := by
        rw [hQ, mul_assoc]
      rw [hfac, mul_zero, hMEp, sub_mul, one_mul, smul_mul_assoc, one_mul] at h1
      rwa [sub_smul, one_smul]
    have hμp : 1 - μ ^ p = 0 := by
      by_contra hnz
      exact hne (by rw [← one_smul E (ME - ν • 1), ← inv_mul_cancel₀ hnz, ← smul_smul, hmul0, smul_zero])
    have hμ_pow : (μ - 1) ^ p = 0 := by rw [sub_pow_char, one_pow]; linear_combination -(sub_eq_zero.mp hμp)
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hμ_pow)
  exact hlam_ne <|
    (h_root_eq_one lam₁ lam₂ (hME_fac lam₁ lam₂ hsum hprod) fun htr ↦
      hlam_ne (add_right_cancel (b := lam₂) (by rw [hsum, htr, two_mul]))).trans
    (h_root_eq_one lam₂ lam₁ (hME_fac lam₂ lam₁ (by rw [add_comm, hsum]) (by rw [mul_comm, hprod])) fun htr ↦
      hlam_ne (add_left_cancel (a := lam₁) (by rw [hsum, htr, two_mul])).symm).symm

private lemma exists_unique_fixedBy_of_orderOf_prime {u : GL (Fin 2) (ZMod p)} (hu : orderOf u = p) :
    ∃! x : OnePoint (ZMod p), u • x = x := by
  have htr : Matrix.trace (u : Matrix (Fin 2) (Fin 2) (ZMod p)) = 2 :=
    trace_eq_two_of_orderOf_prime hp3 d hd hu
  have hdet_m : (u : Matrix (Fin 2) (Fin 2) (ZMod p)).det = 1 := by
    simpa [← Matrix.GeneralLinearGroup.val_det_apply] using congrArg Units.val (det_eq_one_of_orderOf_prime hu)
  have hnc := notMem_center_of_orderOf_prime hu
  have had_eq : u 0 0 + u 1 1 = 2 := by simpa [Matrix.trace_fin_two] using htr
  have hdet_eq : u 0 0 * u 1 1 - u 0 1 * u 1 0 = 1 := by simpa [Matrix.det_fin_two] using hdet_m
  by_cases hc : u 1 0 = 0
  · have ha1 : u 0 0 = 1 :=
      sub_eq_zero.mp (eq_zero_of_pow_eq_zero (show (u 0 0 - 1) ^ 2 = 0 by
        linear_combination u 0 0 * had_eq - (by simpa [hc] using hdet_eq : u 0 0 * u 1 1 = 1)))
    have hd1 : u 1 1 = 1 := by linear_combination had_eq - ha1
    have hb0 : u 0 1 ≠ 0 := fun hb ↦ hnc <| by
      rw [Matrix.GeneralLinearGroup.center_eq_range_scalar, MonoidHom.mem_range]
      exact ⟨1, Units.ext (by ext i j; fin_cases i <;> fin_cases j <;> simp [ha1, hd1, hc, hb])⟩
    refine ⟨∞, OnePoint.smul_infty_eq_self_iff.mpr hc, fun y hy ↦ ?_⟩
    induction y using OnePoint.rec with
    | infty => rfl
    | coe k =>
      exfalso; rw [OnePoint.smul_some_eq_ite] at hy
      exact hb0 (by simpa [hc, hd1, ha1, one_ne_zero] using hy)
  · have hfix_iff (k : ZMod p) : u • (k : OnePoint (ZMod p)) = k ↔
        u 1 0 * k ^ 2 + (u 1 1 - u 0 0) * k - u 0 1 = 0 := by
      rw [← Matrix.GeneralLinearGroup.fixpointPolynomial_aeval_eq_zero_iff]
      simp [Matrix.GeneralLinearGroup.fixpointPolynomial, sq, sub_eq_add_neg]
    have hdisc : (u 1 1 - u 0 0) ^ 2 + 4 * u 1 0 * u 0 1 = 0 := by
      linear_combination (u 0 0 + u 1 1 + 2) * had_eq - 4 * hdet_eq
    have h2c : 2 * u 1 0 ≠ 0 := mul_ne_zero (two_ne_zero_zmod (p := p) (by have := hp3; omega)) hc
    let k₀ : ZMod p := -(u 1 1 - u 0 0) / (2 * u 1 0)
    have hk₀_eq : u 1 0 * k₀ ^ 2 + (u 1 1 - u 0 0) * k₀ - u 0 1 = 0 := by
      simp only [k₀]; field_simp [two_ne_zero_zmod (p := p) (by have := hp3; omega), hc]; linear_combination -hdisc
    refine ⟨(k₀ : OnePoint (ZMod p)), (hfix_iff k₀).mpr hk₀_eq, fun y hy ↦ ?_⟩
    induction y using OnePoint.rec with
    | infty => exact absurd (OnePoint.smul_infty_eq_self_iff.mp hy) hc
    | coe k =>
      have hlin : 2 * u 1 0 * k + (u 1 1 - u 0 0) = 0 :=
        eq_zero_of_pow_eq_zero (n := 2) (by linear_combination 4 * u 1 0 * (hfix_iff k).mp hy + hdisc)
      congr 1; apply mul_left_cancel₀ h2c
      simp only [k₀]; rw [mul_div_cancel₀ _ h2c]; linear_combination hlin

private lemma transvection_mem_of_orderOf_prime_unipotent
    (G : Subgroup (GL (Fin 2) (ZMod p))) {v : GL (Fin 2) (ZMod p)} (hvG : v ∈ G)
    (hv : orderOf v = p) {i j : Fin 2} (hij : i ≠ j) (hji : v j i = 0) :
    ∀ t : ZMod p, (Matrix.SpecialLinearGroup.transvection hij t).toGL ∈ G := by
  have htr : Matrix.trace (v : Matrix (Fin 2) (Fin 2) (ZMod p)) = 2 :=
    trace_eq_two_of_orderOf_prime hp3 d hd hv
  have hdet_m : (v : Matrix (Fin 2) (Fin 2) (ZMod p)).det = 1 := by
    simpa [← Matrix.GeneralLinearGroup.val_det_apply] using congrArg Units.val (det_eq_one_of_orderOf_prime hv)
  have had : v 0 0 + v 1 1 = 2 := by simpa [Matrix.trace_fin_two] using htr
  have hdd : v 0 0 * v 1 1 = 1 := by
    have h01_10 : v 0 1 * v 1 0 = 0 := by fin_cases i <;> fin_cases j <;> simp_all
    rw [Matrix.det_fin_two, h01_10, sub_zero] at hdet_m; exact hdet_m
  have hv00 : v 0 0 = 1 :=
    sub_eq_zero.mp (eq_zero_of_pow_eq_zero (show (v 0 0 - 1) ^ 2 = 0 by linear_combination v 0 0 * had - hdd))
  have hv11 : v 1 1 = 1 := by linear_combination had - hv00
  have hvij : v i j ≠ 0 := fun h0 ↦ notMem_center_of_orderOf_prime hv <| by
    rw [Matrix.GeneralLinearGroup.center_eq_range_scalar, MonoidHom.mem_range]
    refine ⟨1, Units.ext (by ext a b; fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;> simp_all)⟩
  let N : Matrix (Fin 2) (Fin 2) (ZMod p) := Matrix.single i j 1
  have hN2 : N * N = 0 := by
    ext a b; fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
      simp_all [N, Matrix.mul_apply, Fin.sum_univ_two]
  have hv_eq : (v : Matrix (Fin 2) (Fin 2) (ZMod p)) = 1 + v i j • N := by
    ext a b; fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;> simp_all [N]
  have hp_n : ∀ n : ℕ, ((v ^ n : GL (Fin 2) (ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)) =
      1 + ((n : ZMod p) * v i j) • N := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, Units.val_mul, ih]
      conv_lhs => arg 2; rw [hv_eq]
      simp only [add_mul, mul_add, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul,
        hN2, smul_zero, add_zero]
      rw [add_assoc, ← add_smul]
      congr 2; push_cast; ring
  intro t
  let k := (t * (v i j)⁻¹).val
  have hv_pow : v ^ k = (Matrix.SpecialLinearGroup.transvection hij t).toGL := by
    apply Units.ext
    rw [hp_n k, show (k : ZMod p) * v i j = t by
      simp [k, mul_assoc, inv_mul_cancel₀ hvij]]
    clear hv_eq hp_n
    ext a b
    change (1 + t • N) a b = (1 + Matrix.single i j t) a b
    simp [N, Matrix.single_apply]
  exact hv_pow ▸ G.pow_mem hvG k

lemma dickson_case_p_dvd (G : Subgroup (GL (Fin 2) (ZMod p))) (hdvd : p ∣ Nat.card G) :
    (∀ A : SL(2, ZMod p), A.toGL ∈ G) ∨
    (∃ g : GL (Fin 2) (ZMod p), ∀ x ∈ G, g * x * g⁻¹ ∈ TauCeti.GL2Borel (ZMod p)) := by
  obtain ⟨u₀, hu₀⟩ := exists_prime_orderOf_dvd_card' p hdvd
  have hu₀_gl : orderOf (u₀ : GL (Fin 2) (ZMod p)) = p :=
    (orderOf_injective G.subtype Subtype.val_injective u₀).symm ▸ hu₀
  obtain ⟨x₀, hx₀_fix, _⟩ := exists_unique_fixedBy_of_orderOf_prime hp3 d hd hu₀_gl
  by_cases hstab : ∀ x ∈ G, x • x₀ = x₀
  · right
    have hy₀ : ∃ y₀ : OnePoint (ZMod p), y₀ ≠ x₀ := by
      by_cases h0 : ((0 : ZMod p) : OnePoint (ZMod p)) = x₀
      · exact ⟨∞, by rw [← h0]; exact OnePoint.infty_ne_coe (0 : ZMod p)⟩
      · exact ⟨((0 : ZMod p) : OnePoint (ZMod p)), h0⟩
    obtain ⟨y₀, hy₀⟩ := hy₀
    obtain ⟨σ, _, _, hσinf⟩ := OnePoint.exists_smul_zero_infty_eq hy₀
    refine ⟨σ⁻¹, fun x hx ↦ ?_⟩
    rw [TauCeti.GL2Borel.mem_iff, ← OnePoint.smul_infty_eq_self_iff,
      inv_inv, mul_smul, mul_smul, hσinf, hstab x hx, ← hσinf, inv_smul_smul]
  · left
    push Not at hstab
    obtain ⟨g, hgG, hgx₀⟩ := hstab
    let u₁ : GL (Fin 2) (ZMod p) := g * (u₀ : GL (Fin 2) (ZMod p)) * g⁻¹
    have hu₁G : u₁ ∈ G := G.mul_mem (G.mul_mem hgG u₀.2) (G.inv_mem hgG)
    have hu₁_ord : orderOf u₁ = p := (orderOf_conj_unit g _).trans hu₀_gl
    obtain ⟨σ, _, hσ0, hσinf⟩ := OnePoint.exists_smul_zero_infty_eq (Ne.symm hgx₀)
    let G' : Subgroup (GL (Fin 2) (ZMod p)) :=
      { carrier := { y | σ * y * σ⁻¹ ∈ G }
        one_mem' := by simp
        mul_mem' := fun ha hb ↦ by
          change σ * (_ * _) * σ⁻¹ ∈ G
          rw [show ∀ a b : GL (Fin 2) (ZMod p), σ * (a * b) * σ⁻¹ = (σ * a * σ⁻¹) * (σ * b * σ⁻¹) by
            intros; group]
          exact G.mul_mem ha hb
        inv_mem' := fun ha ↦ by
          change σ * _⁻¹ * σ⁻¹ ∈ G
          rw [show ∀ a : GL (Fin 2) (ZMod p), σ * a⁻¹ * σ⁻¹ = (σ * a * σ⁻¹)⁻¹ by intros; group]
          exact G.inv_mem ha }
    let v₀ : GL (Fin 2) (ZMod p) := σ⁻¹ * (u₀ : GL (Fin 2) (ZMod p)) * σ
    let v₁ : GL (Fin 2) (ZMod p) := σ⁻¹ * u₁ * σ
    have hv₀G' : v₀ ∈ G' := by change σ * v₀ * σ⁻¹ ∈ G; simp [v₀, mul_assoc, u₀.2]
    have hv₁G' : v₁ ∈ G' := by change σ * v₁ * σ⁻¹ ∈ G; simp [v₁, mul_assoc, hu₁G]
    have hv₁_10 : v₁ 1 0 = 0 := OnePoint.smul_infty_eq_self_iff.mp <| by
      change (σ⁻¹ * (g * (u₀ : GL (Fin 2) (ZMod p)) * g⁻¹) * σ) • ∞ = ∞
      rw [mul_smul, mul_smul, hσinf, mul_smul, mul_smul, inv_smul_smul, hx₀_fix, ← hσinf, inv_smul_smul]
    have hv₀_0 : v₀ • ((0 : ZMod p) : OnePoint (ZMod p)) = (0 : ZMod p) := by
      change (σ⁻¹ * (u₀ : GL (Fin 2) (ZMod p)) * σ) • ((0 : ZMod p) : OnePoint (ZMod p)) = (0 : ZMod p)
      rw [mul_smul, mul_smul, hσ0, hx₀_fix, ← hσ0, inv_smul_smul]
    have hv₀_01 : v₀ 0 1 = 0 := by
      rw [OnePoint.smul_some_eq_ite] at hv₀_0
      split_ifs at hv₀_0 with hzero
      · exact absurd hv₀_0 (OnePoint.infty_ne_coe (0 : ZMod p))
      · simp only [mul_zero, zero_add] at hzero hv₀_0
        exact (div_eq_zero_iff.mp (OnePoint.coe_eq_coe.mp hv₀_0)).resolve_right hzero
    have hup := transvection_mem_of_orderOf_prime_unipotent hp3 d hd G' hv₁G'
      ((orderOf_conj_unit σ⁻¹ _).trans hu₁_ord) z01 hv₁_10
    have hlo := transvection_mem_of_orderOf_prime_unipotent hp3 d hd G' hv₀G'
      ((orderOf_conj_unit σ⁻¹ _).trans hu₀_gl) z10 hv₀_01
    intro A
    have hdetA' : ((σ⁻¹ * A.toGL * σ : GL (Fin 2) (ZMod p)) :
        Matrix (Fin 2) (Fin 2) (ZMod p)).det = 1 := by
      have hd1 : (σ⁻¹ * A.toGL * σ).det = 1 := by
        rw [map_mul, map_mul, map_inv, show A.toGL.det = 1 from Units.ext (by
          rw [Matrix.GeneralLinearGroup.val_det_apply]; exact A.prop), mul_one, inv_mul_cancel]
      rw [← Matrix.GeneralLinearGroup.val_det_apply]; exact congrArg Units.val hd1
    have hmem : (σ⁻¹ * A.toGL * σ) ∈ G' := by
      convert sl2_le_of_upper_and_lower G' hup hlo
        (⟨((σ⁻¹ * A.toGL * σ : GL (Fin 2) (ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)),
          hdetA'⟩ : SL(2, ZMod p)) using 1
      exact Units.ext rfl
    change σ * (σ⁻¹ * A.toGL * σ) * σ⁻¹ ∈ G at hmem
    simpa [mul_assoc] using hmem

end DicksonOddPrime

private lemma klein_three_orbits {n o₁ o₂ o₃ : ℕ}
    (ho₁ : 1 ≤ o₁) (ho₂ : 1 ≤ o₂) (ho₃ : 1 ≤ o₃)
    (h2₁ : 2 * o₁ ≤ n) (h2₂ : 2 * o₂ ≤ n) (h2₃ : 2 * o₃ ≤ n)
    (hd₁ : o₁ ∣ n) (hd₂ : o₂ ∣ n) (hd₃ : o₃ ∣ n)
    (hsum : (n - o₁) + (n - o₂) + (n - o₃) = 2 * n - 2) :
    n ≤ 60 ∨ (4 < n ∧ ((o₁ = 2 ∧ 2 < o₂ ∧ 2 < o₃) ∨ (o₂ = 2 ∧ 2 < o₁ ∧ 2 < o₃) ∨
      (o₃ = 2 ∧ 2 < o₁ ∧ 2 < o₂))) := by
  have helper {a b c : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
      (h2a : 2 * a ≤ n) (h2b : 2 * b ≤ n) (h2c : 2 * c ≤ n)
      (hda : a ∣ n) (hdb : b ∣ n) (hdc : c ∣ n) (hs : a + b + c = n + 2)
      (hba : b ≤ a) (hcb : c ≤ b) :
      n ≤ 60 ∨ (4 < n ∧ c = 2 ∧ 2 < a ∧ 2 < b) := by
    obtain ⟨da, hda_eq⟩ := hda; obtain ⟨db, hdb_eq⟩ := hdb; obtain ⟨dc, hdc_eq⟩ := hdc
    have hda2 : 2 ≤ da := by nlinarith
    have hdb2 : 2 ≤ db := by nlinarith
    have hdc2 : 2 ≤ dc := by nlinarith
    have hda_eq_2 : da = 2 := by
      by_contra hda3
      have h3a : 3 ≤ da := by omega
      have h3b : 3 ≤ db := by
        by_contra hlt; have : db = 2 := by omega
        nlinarith only [hda_eq, hdb_eq, hba, h3a, this, ha, hb]
      have h3c : 3 ≤ dc := by
        by_contra hlt; have : dc = 2 := by omega
        nlinarith only [hdb_eq, hdc_eq, hcb, h3b, this, hb, hc]
      nlinarith only [hda_eq, hdb_eq, hdc_eq, hs, h3a, h3b, h3c, ha, hb, hc]
    rw [hda_eq_2] at hda_eq
    have hdb3 : db = 2 ∨ db = 3 := by
      by_contra hdb4
      have hdb4' : 4 ≤ db := by omega
      have hdc4' : 4 ≤ dc := by
        by_contra hdc3
        rcases (by omega : dc = 2 ∨ dc = 3) with rfl | rfl <;>
          nlinarith only [hda_eq, hdb_eq, hdc_eq, hs, hba, hcb, hdb4', hb, hc]
      nlinarith only [hda_eq, hdb_eq, hdc_eq, hs, hdb4', hdc4', ha, hb, hc]
    rcases hdb3 with rfl | rfl
    · by_cases hn4 : n ≤ 4
      · exact Or.inl (by omega)
      · exact Or.inr ⟨by omega, by omega, by omega, by omega⟩
    · have hc6 : c * 6 = c * dc + 12 := by nlinarith only [hda_eq, hdb_eq, hdc_eq, hs]
      have hdc6 : dc < 6 := by nlinarith only [hc6, hc]
      have hdc_pos : 1 ≤ dc := by omega
      interval_cases dc <;> left <;> nlinarith only [hc6, hc, hdc_eq]
  have hsum' : o₁ + o₂ + o₃ = n + 2 := by omega
  rcases le_total o₁ o₂ with h12 | h21 <;> rcases le_total o₂ o₃ with h23 | h32 <;>
    rcases le_total o₁ o₃ with h13 | h31
  · rcases helper ho₃ ho₂ ho₁ h2₃ h2₂ h2₁ hd₃ hd₂ hd₁ (by omega) h23 h12 with h | ⟨hn4, h1, h2, h3⟩
    · exact Or.inl h
    · exact Or.inr ⟨hn4, Or.inl ⟨h1, h3, h2⟩⟩
  · rcases helper ho₃ ho₂ ho₁ h2₃ h2₂ h2₁ hd₃ hd₂ hd₁ (by omega) h23 h12 with h | ⟨hn4, h1, h2, h3⟩
    · exact Or.inl h
    · exact Or.inr ⟨hn4, Or.inl ⟨h1, h3, h2⟩⟩
  · rcases helper ho₂ ho₃ ho₁ h2₂ h2₃ h2₁ hd₂ hd₃ hd₁ (by omega) h32 h13 with h | ⟨hn4, h1, h2, h3⟩
    · exact Or.inl h
    · exact Or.inr ⟨hn4, Or.inl ⟨h1, h2, h3⟩⟩
  · rcases helper ho₂ ho₁ ho₃ h2₂ h2₁ h2₃ hd₂ hd₁ hd₃ (by omega) h12 h31 with h | ⟨hn4, h1, h2, h3⟩
    · exact Or.inl h
    · exact Or.inr ⟨hn4, Or.inr (Or.inr ⟨h1, h3, h2⟩)⟩
  · rcases helper ho₃ ho₁ ho₂ h2₃ h2₁ h2₂ hd₃ hd₁ hd₂ (by omega) h13 h21 with h | ⟨hn4, h1, h2, h3⟩
    · exact Or.inl h
    · exact Or.inr ⟨hn4, Or.inr (Or.inl ⟨h1, h3, h2⟩)⟩
  · rcases helper ho₁ ho₃ ho₂ h2₁ h2₃ h2₂ hd₁ hd₃ hd₂ (by omega) h31 h23 with h | ⟨hn4, h1, h2, h3⟩
    · exact Or.inl h
    · exact Or.inr ⟨hn4, Or.inr (Or.inl ⟨h1, h2, h3⟩)⟩
  · rcases helper ho₁ ho₂ ho₃ h2₁ h2₂ h2₃ hd₁ hd₂ hd₃ (by omega) h21 (by omega) with h | ⟨hn4, h1, h2, h3⟩
    · exact Or.inl h
    · exact Or.inr ⟨hn4, Or.inr (Or.inr ⟨h1, h2, h3⟩)⟩
  · rcases helper ho₁ ho₂ ho₃ h2₁ h2₂ h2₃ hd₁ hd₂ hd₃ (by omega) h21 h32 with h | ⟨hn4, h1, h2, h3⟩
    · exact Or.inl h
    · exact Or.inr ⟨hn4, Or.inr (Or.inr ⟨h1, h2, h3⟩)⟩

private lemma onePoint_map_smul {F E : Type*} [Field F] [DecidableEq F] [Field E] [DecidableEq E]
    [Algebra F E] (opMap : OnePoint F → OnePoint E)
    (hinf : opMap ∞ = ∞) (hcoe : ∀ c : F, opMap (c : OnePoint F) = (algebraMap F E c : OnePoint E))
    (g : GL (Fin 2) F) (y : OnePoint F) :
    opMap (g • y) = Matrix.GeneralLinearGroup.map (algebraMap F E) g • opMap y := by
  let gE := Matrix.GeneralLinearGroup.map (algebraMap F E) g
  induction y using OnePoint.rec with
  | infty =>
    rw [OnePoint.smul_infty_eq_ite, hinf, OnePoint.smul_infty_eq_ite]
    have h10 : g 1 0 = 0 ↔ gE 1 0 = 0 := by simp [gE]
    split_ifs with h1 h2 h2
    · exact hinf
    · exact absurd (h10.mp h1) h2
    · exact absurd (h10.mpr h2) h1
    · rw [hcoe]; simp
  | coe k =>
    rw [OnePoint.smul_some_eq_ite, hcoe, OnePoint.smul_some_eq_ite]
    have hden : g 1 0 * k + g 1 1 = 0 ↔ gE 1 0 * algebraMap F E k + gE 1 1 = 0 := by
      simp only [gE, gl_coe_map, Matrix.map_apply, ← map_mul, ← map_add]
      exact ⟨fun h ↦ by rw [h, map_zero], fun h ↦ (algebraMap F E).injective (by simpa using h)⟩
    split_ifs with h1 h2 h2
    · exact hinf
    · exact absurd (hden.mp h1) h2
    · exact absurd (hden.mpr h2) h1
    · rw [hcoe]; simp

private lemma dickson_cartan_of_invariant_pair {p : ℕ} [Fact p.Prime]
    (d : ZMod p) (hd : ¬ IsSquare d)
    (G : Subgroup (GL (Fin 2) (ZMod p)))
    {E : Type*} [Field E] [DecidableEq E] [Algebra (ZMod p) E]
    (α : E) (hα2 : α * α = algebraMap (ZMod p) E d)
    (Frob : E ≃ₐ[ZMod p] E) (hFrob_α : Frob α = -α)
    (hFrob_eq : ∀ y : E, ∃ a b : ZMod p, y = algebraMap (ZMod p) E a + algebraMap (ZMod p) E b * α)
    (hFrob_uniq : ∀ a b : ZMod p, algebraMap (ZMod p) E a + algebraMap (ZMod p) E b * α = 0 → a = 0 ∧ b = 0)
    (hFrob_fix : ∀ y : E, Frob y = y ↔ ∃ a : ZMod p, y = algebraMap (ZMod p) E a)
    (frobOP : OnePoint E ≃ OnePoint E)
    (hfrob_inf : frobOP ∞ = ∞)
    (hfrob_coe : ∀ c : E, frobOP (c : OnePoint E) = (Frob c : OnePoint E))
    (z₁ z₂ : OnePoint E) (hz12 : z₁ ≠ z₂)
    (hG_E : ∀ g ∈ G,
      ((Matrix.GeneralLinearGroup.map (algebraMap (ZMod p) E) g • z₁ = z₁ ∧
        Matrix.GeneralLinearGroup.map (algebraMap (ZMod p) E) g • z₂ = z₂) ∨
       (Matrix.GeneralLinearGroup.map (algebraMap (ZMod p) E) g • z₁ = z₂ ∧
        Matrix.GeneralLinearGroup.map (algebraMap (ZMod p) E) g • z₂ = z₁)))
    (hfrob_pair : (frobOP z₁ = z₁ ∧ frobOP z₂ = z₂) ∨ (frobOP z₁ = z₂ ∧ frobOP z₂ = z₁)) :
    (∃ g : GL (Fin 2) (ZMod p), ∀ x ∈ G, g * x * g⁻¹ ∈ splitCartanNormalizer p) ∨
    (∃ g : GL (Fin 2) (ZMod p), ∀ x ∈ G, g * x * g⁻¹ ∈ nonSplitCartanNormalizer p d hd) := by
  classical
  rcases hfrob_pair with ⟨hf1, hf2⟩ | ⟨hf1, hf2⟩
  · left
    let opMap : OnePoint (ZMod p) → OnePoint E :=
      OnePoint.rec ∞ (fun k ↦ (algebraMap (ZMod p) E k : OnePoint E))
    have hopMap_inj : Function.Injective opMap := fun a b hab ↦ by
      dsimp only [opMap] at hab
      induction a using OnePoint.rec <;> induction b using OnePoint.rec
      · rfl
      · exact absurd hab (OnePoint.infty_ne_coe _)
      · exact absurd hab (OnePoint.coe_ne_infty _)
      · congr 1; exact (algebraMap (ZMod p) E).injective (OnePoint.coe_eq_coe.mp hab)
    have hopMap_smul := onePoint_map_smul opMap rfl (fun _ ↦ rfl)
    have hlift : ∀ z : OnePoint E, frobOP z = z → ∃ y : OnePoint (ZMod p), opMap y = z := fun z hz ↦ by
      induction z using OnePoint.rec with
      | infty => exact ⟨∞, rfl⟩
      | coe c =>
        rw [hfrob_coe] at hz
        obtain ⟨a, rfl⟩ := (hFrob_fix c).mp (OnePoint.coe_eq_coe.mp hz)
        exact ⟨(a : OnePoint (ZMod p)), rfl⟩
    obtain ⟨y₁, rfl⟩ := hlift z₁ hf1
    obtain ⟨y₂, rfl⟩ := hlift z₂ hf2
    obtain ⟨σ, _, hσ0, hσinf⟩ := OnePoint.exists_smul_zero_infty_eq (fun h ↦ hz12 (congrArg opMap h.symm))
    refine ⟨σ⁻¹, fun g hg ↦ ?_⟩
    let M : GL (Fin 2) (ZMod p) := σ⁻¹ * g * σ
    have hact (w : OnePoint (ZMod p)) :
        opMap (M • w) =
          (Matrix.GeneralLinearGroup.map (algebraMap (ZMod p) E) σ)⁻¹ •
            (Matrix.GeneralLinearGroup.map (algebraMap (ZMod p) E) g •
              (Matrix.GeneralLinearGroup.map (algebraMap (ZMod p) E) σ • opMap w)) := by
      simp only [M, map_inv, mul_smul, hopMap_smul]
    have h0E := hact ((0 : ZMod p) : OnePoint (ZMod p))
    have hinfE := hact ∞
    rw [← hopMap_smul, hσ0] at h0E
    rw [← hopMap_smul, hσinf] at hinfE
    have hM_pair : (M • ((0 : ZMod p) : OnePoint (ZMod p)) = ((0 : ZMod p) : OnePoint (ZMod p)) ∧
          M • (∞ : OnePoint (ZMod p)) = ∞) ∨
        (M • ((0 : ZMod p) : OnePoint (ZMod p)) = ∞ ∧
          M • (∞ : OnePoint (ZMod p)) = ((0 : ZMod p) : OnePoint (ZMod p))) := by
      rcases hG_E g hg with ⟨hE1, hE2⟩ | ⟨hE1, hE2⟩
      · exact Or.inl ⟨hopMap_inj (by rw [h0E, hE2, ← hσ0, hopMap_smul, inv_smul_smul]),
          hopMap_inj (by rw [hinfE, hE1, ← hσinf, hopMap_smul, inv_smul_smul])⟩
      · exact Or.inr ⟨hopMap_inj (by rw [h0E, hE2, ← hσinf, hopMap_smul, inv_smul_smul]),
          hopMap_inj (by rw [hinfE, hE1, ← hσ0, hopMap_smul, inv_smul_smul])⟩
    rcases hM_pair with ⟨h0, hinf⟩ | ⟨h0, hinf⟩
    · refine Or.inl ⟨?_, OnePoint.smul_infty_eq_self_iff.mp hinf⟩
      rw [OnePoint.smul_some_eq_ite] at h0
      split_ifs at h0 with hzero
      · exact absurd h0 (OnePoint.infty_ne_coe _)
      · simp only [mul_zero, zero_add] at hzero h0
        exact (div_eq_zero_iff.mp (OnePoint.coe_eq_coe.mp h0)).resolve_right hzero
    · refine Or.inr ⟨?_, (by simpa [OnePoint.smul_some_eq_infty_iff] using h0 : M 1 1 = 0)⟩
      rw [OnePoint.smul_infty_eq_ite] at hinf
      split_ifs at hinf with h10
      · exact absurd hinf (OnePoint.infty_ne_coe _)
      · exact (div_eq_zero_iff.mp (OnePoint.coe_eq_coe.mp hinf)).resolve_right h10
  · right
    have hz1_ne_inf : z₁ ≠ ∞ := fun h ↦ by rw [h, hfrob_inf] at hf1; exact hz12 (h.trans hf1)
    obtain ⟨c₁, hc1⟩ := OnePoint.ne_infty_iff_exists.mp hz1_ne_inf
    obtain ⟨a, b, rfl⟩ := hFrob_eq c₁
    have hb0 : b ≠ 0 := fun hb ↦ hz12 <| by
      rw [← hf1, ← hc1, hfrob_coe, hb, map_zero, zero_mul, add_zero, Frob.commutes]
    have hz2_eq : z₂ = ((algebraMap (ZMod p) E a - algebraMap (ZMod p) E b * α : E) : OnePoint E) := by
      rw [← hf1, ← hc1, hfrob_coe]; congr 1
      simp only [map_add, map_mul, Frob.commutes, hFrob_α]; ring
    have hd0 : d ≠ 0 := fun h0 ↦ hd ⟨0, by simp [h0]⟩
    let M₀ : Matrix (Fin 2) (Fin 2) (ZMod p) := !![1, -a; 0, b * d]
    have hdet₀ : IsUnit M₀.det := by
      rw [Matrix.det_fin_two]; simp [M₀]; exact ⟨hb0, hd0⟩
    let g₀ : GL (Fin 2) (ZMod p) := Matrix.GeneralLinearGroup.mk'' M₀ hdet₀
    let g₀E := Matrix.GeneralLinearGroup.map (algebraMap (ZMod p) E) g₀
    have hα_ne0 : α ≠ 0 := fun h0 ↦ hd0 ((algebraMap (ZMod p) E).injective (by simpa [h0] using hα2.symm))
    have hbE : algebraMap (ZMod p) E b ≠ 0 := fun h0 ↦
      hb0 ((algebraMap (ZMod p) E).injective (by rw [map_zero]; exact h0))
    have hg₀_act (s : E) (hs : s = 1 ∨ s = -1) :
        g₀E • ((algebraMap (ZMod p) E a + s * (algebraMap (ZMod p) E b * α) : E) : OnePoint E) =
          ((s * α⁻¹ : E) : OnePoint E) := by
      rw [OnePoint.smul_some_eq_ite]
      have hden : g₀E 1 0 * (algebraMap (ZMod p) E a + s * (algebraMap (ZMod p) E b * α)) + g₀E 1 1 =
          algebraMap (ZMod p) E (b * d) := by simp [g₀E, g₀, M₀]
      split_ifs with hzero
      · exfalso; rw [hden] at hzero
        exact mul_ne_zero hb0 hd0 ((algebraMap (ZMod p) E).injective (by rw [map_zero]; exact hzero))
      · congr 1
        have hnum : g₀E 0 0 * (algebraMap (ZMod p) E a + s * (algebraMap (ZMod p) E b * α)) + g₀E 0 1 =
            s * (algebraMap (ZMod p) E b * α) := by simp [g₀E, g₀, M₀]
        rw [hden, hnum, map_mul, ← hα2]
        rw [div_eq_iff (mul_ne_zero hbE (mul_ne_zero hα_ne0 hα_ne0))]
        rcases hs with rfl | rfl <;> field_simp [hα_ne0]
    have hg₀_1 : g₀E • z₁ = ((α⁻¹ : E) : OnePoint E) := by
      rw [← hc1]; simpa using hg₀_act 1 (Or.inl rfl)
    have hg₀_2 : g₀E • z₂ = ((-α⁻¹ : E) : OnePoint E) := by
      rw [hz2_eq]; simpa [sub_eq_add_neg] using hg₀_act (-1) (Or.inr rfl)
    refine ⟨g₀, fun g hg ↦ ?_⟩
    let M : GL (Fin 2) (ZMod p) := g₀ * g * g₀⁻¹
    let ME := Matrix.GeneralLinearGroup.map (algebraMap (ZMod p) E) M
    have hM_eq : ME • ((α⁻¹ : E) : OnePoint E) = ((α⁻¹ : E) : OnePoint E) ∨
        ME • ((α⁻¹ : E) : OnePoint E) = ((-α⁻¹ : E) : OnePoint E) := by
      have hME_conj : ME = g₀E * Matrix.GeneralLinearGroup.map (algebraMap (ZMod p) E) g * g₀E⁻¹ := by
        simp only [ME, M, g₀E, map_mul, map_inv]
      rw [hME_conj, mul_smul, mul_smul, ← hg₀_1, inv_smul_smul]
      rcases hG_E g hg with ⟨hE1, _⟩ | ⟨hE1, _⟩
      · exact Or.inl (by rw [hE1, hg₀_1])
      · exact Or.inr (by rw [hE1, hg₀_2])
    have hden_ne : ME 1 0 * α⁻¹ + ME 1 1 ≠ 0 := fun h0 ↦ by
      have hmul : algebraMap (ZMod p) E (M 1 0) + algebraMap (ZMod p) E (M 1 1) * α = 0 := by
        calc algebraMap (ZMod p) E (M 1 0) + algebraMap (ZMod p) E (M 1 1) * α
            = (ME 1 0 * α⁻¹ + ME 1 1) * α := by
              simp only [ME, gl_coe_map, Matrix.map_apply, add_mul, mul_assoc, inv_mul_cancel₀ hα_ne0, mul_one]
          _ = 0 := by rw [h0, zero_mul]
      have h00 := hFrob_uniq (M 1 0) (M 1 1) hmul
      exact M.det_ne_zero (by rw [Matrix.det_fin_two, h00.1, h00.2]; ring)
    have hbranch (ε : ZMod p) (hε : ε = 1 ∨ ε = -1)
        (hsmul : ME • ((α⁻¹ : E) : OnePoint E) = ((algebraMap (ZMod p) E ε * α⁻¹ : E) : OnePoint E)) :
        M 0 0 = ε * M 1 1 ∧ M 1 0 = ε * d * M 0 1 := by
      rw [OnePoint.smul_some_eq_ite] at hsmul
      split_ifs at hsmul with hzero
      · exact absurd hzero hden_ne
      · have hcross := congrArg (· * α * α) ((div_eq_iff hden_ne).mp (OnePoint.coe_eq_coe.mp hsmul))
        simp only [ME, gl_coe_map, Matrix.map_apply] at hcross
        have hid : algebraMap (ZMod p) E (M 0 1 * d - ε * M 1 0) +
            algebraMap (ZMod p) E (M 0 0 - ε * M 1 1) * α = 0 := by
          simp only [map_sub, map_mul, ← hα2]
          have hcl : algebraMap (ZMod p) E (M 0 0) * α + algebraMap (ZMod p) E (M 0 1) * (α * α) =
              algebraMap (ZMod p) E ε * (algebraMap (ZMod p) E (M 1 0) + algebraMap (ZMod p) E (M 1 1) * α) := by
            calc algebraMap (ZMod p) E (M 0 0) * α + algebraMap (ZMod p) E (M 0 1) * (α * α)
                = (algebraMap (ZMod p) E (M 0 0) * (α⁻¹ * α)) * α +
                    algebraMap (ZMod p) E (M 0 1) * (α * α) := by rw [inv_mul_cancel₀ hα_ne0, mul_one]
              _ = (algebraMap (ZMod p) E (M 0 0) * α⁻¹ + algebraMap (ZMod p) E (M 0 1)) * α * α := by ring
              _ = (algebraMap (ZMod p) E ε * α⁻¹) *
                    (algebraMap (ZMod p) E (M 1 0) * α⁻¹ + algebraMap (ZMod p) E (M 1 1)) * α * α := hcross
              _ = algebraMap (ZMod p) E ε * (algebraMap (ZMod p) E (M 1 0) * (α⁻¹ * α) * (α⁻¹ * α) +
                    algebraMap (ZMod p) E (M 1 1) * (α⁻¹ * α) * α) := by ring
              _ = algebraMap (ZMod p) E ε * (algebraMap (ZMod p) E (M 1 0) + algebraMap (ZMod p) E (M 1 1) * α) := by
                    rw [inv_mul_cancel₀ hα_ne0]; ring
          linear_combination hcl
        have hz := hFrob_uniq _ _ hid
        refine ⟨sub_eq_zero.mp hz.2, ?_⟩
        rcases hε with rfl | rfl
        · linear_combination -hz.1
        · linear_combination hz.1
    rcases hM_eq with hfix | hswap
    · obtain ⟨h1, h2⟩ := hbranch 1 (Or.inl rfl) (by simpa using hfix)
      exact Or.inl ⟨by change M 0 0 = M 1 1; simpa using h1,
        by change M 1 0 = d * M 0 1; linear_combination h2⟩
    · obtain ⟨h1, h2⟩ := hbranch (-1) (Or.inr rfl) (by simpa using hswap)
      exact Or.inr ⟨by change M 0 0 = -M 1 1; simpa using h1,
        by change M 1 0 = -d * M 0 1; linear_combination h2⟩

private lemma adjoinRoot_quad_repr {p : ℕ} [Fact p.Prime] (d : ZMod p) (hd : ¬ IsSquare d)
    (y : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C d)) :
    ∃ a b : ZMod p, y = algebraMap (ZMod p) _ a + algebraMap (ZMod p) _ b * AdjoinRoot.root _ := by
  let f : Polynomial (ZMod p) := Polynomial.X ^ 2 - Polynomial.C d
  have hf : f ≠ 0 := (irreducibility_X_sq_sub_C hd).ne_zero
  let pb := AdjoinRoot.powerBasis hf
  have hdim : pb.dim = 2 := by rw [AdjoinRoot.powerBasis_dim, Polynomial.natDegree_X_pow_sub_C]
  let e : Fin 2 ≃ Fin pb.dim := (Fin.castOrderIso hdim).symm.toEquiv
  refine ⟨pb.basis.repr y (e 0), pb.basis.repr y (e 1), ?_⟩
  have hsum := pb.basis.sum_repr y
  rw [← Equiv.sum_comp e, Fin.sum_univ_two] at hsum
  dsimp only [pb, f] at hsum ⊢
  simpa [e, PowerBasis.basis_eq_pow, Algebra.smul_def, AdjoinRoot.powerBasis_gen] using hsum.symm

section DicksonOddPrimeNotPDvd

variable {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p)
include hp3

private lemma ncard_fixedBy_eq_two_of_pgl_not_dvd
    (H : Subgroup PGL(2, ZMod p)) (hH_ndvd : ¬ p ∣ Nat.card H)
    {E : Type*} [Field E] [DecidableEq E] [Algebra (ZMod p) E]
    (hE_sq : ∀ x : ZMod p, IsSquare (algebraMap (ZMod p) E x))
    (φH : H →* PGL(2, E))
    (hφH_eq : ∀ (x : H) (g : GL (Fin 2) (ZMod p)), Matrix.ProjGenLinGroup.mk g = x →
      φH x = Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.map (algebraMap (ZMod p) E) g))
    (hφH_inj : Function.Injective φH)
    [MulAction H (OnePoint E)]
    (hsmul_eq : ∀ (x : H) (g : GL (Fin 2) (ZMod p)), Matrix.ProjGenLinGroup.mk g = x →
      ∀ z : OnePoint E, x • z = Matrix.GeneralLinearGroup.map (algebraMap (ZMod p) E) g • z)
    (x : H) (hx1 : x ≠ 1) :
    (MulAction.fixedBy (OnePoint E) x).ncard = 2 := by
  classical
  have h2_ne_ZMod := two_ne_zero_zmod (p := p) (by have := hp3; omega)
  have h2_ne_E : (2 : E) ≠ 0 := fun h0 ↦
    h2_ne_ZMod ((algebraMap (ZMod p) E).injective (by simpa [map_ofNat] using h0))
  obtain ⟨g, -, hgx⟩ := Subgroup.mem_map.mp (show (x : PGL(2, ZMod p)) ∈ Subgroup.map Matrix.ProjGenLinGroup.mk ⊤ by
    obtain ⟨g, hg⟩ := Matrix.ProjGenLinGroup.mk_surjective (x : PGL(2, ZMod p))
    exact ⟨g, Subgroup.mem_top g, hg⟩)
  let gE : GL (Fin 2) E := Matrix.GeneralLinearGroup.map (algebraMap (ZMod p) E) g
  have hgE_eq := hφH_eq x g hgx
  have hgE_nc : gE ∉ Subgroup.center (GL (Fin 2) E) := by
    rw [← Matrix.ProjGenLinGroup.mk_eq_one, ← hgE_eq]
    exact fun h0 ↦ hx1 (hφH_inj (by simpa using h0))
  have hmem_iff (z : OnePoint E) : z ∈ MulAction.fixedBy (OnePoint E) x ↔ gE • z = z := by
    change x • z = z ↔ gE • z = z; rw [hsmul_eq x g hgx z]
  have hx_pow_ne : x ^ p ≠ 1 := fun hp1 ↦ by
    rcases (Fact.out : p.Prime).eq_one_or_self_of_dvd _ (orderOf_dvd_iff_pow_eq_one.mpr hp1) with h1 | hp
    · exact hx1 (orderOf_eq_one_iff.mp h1)
    · apply hH_ndvd; have hdvd := orderOf_dvd_natCard x; rwa [hp] at hdvd
  have hgp_center_contra {u : ZMod p}
      (hN : ((g : Matrix (Fin 2) (Fin 2) (ZMod p)) - u • 1) *
        ((g : Matrix (Fin 2) (Fin 2) (ZMod p)) - u • 1) = 0) : False := by
    have hgp := mat_pow_p_of_sub_scalar_sq_zero hN
    have hg_sc : g ^ p ∈ Subgroup.center (GL (Fin 2) (ZMod p)) := by
      rw [Matrix.GeneralLinearGroup.mem_center_iff_entries]
      refine ⟨?_, ?_, ?_⟩ <;> simp [hgp]
    apply hx_pow_ne; apply Subtype.ext
    change (x : PGL(2, ZMod p)) ^ p = 1
    rw [← hgx, ← map_pow, Matrix.ProjGenLinGroup.mk_eq_one]
    exact hg_sc
  have hpair_card : (MulAction.fixedBy (OnePoint E) x).ncard = 2 := by
    by_cases hc : g 1 0 = 0
    · have hne_diag : g 0 0 ≠ g 1 1 := fun hdiag ↦ hgp_center_contra (u := g 0 0) <| by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two, hc, hdiag]
      let z₂ : OnePoint E := (algebraMap (ZMod p) E (g 0 1 / (g 1 1 - g 0 0)) : OnePoint E)
      have hz_inf : ∞ ∈ MulAction.fixedBy (OnePoint E) x := by
        rw [hmem_iff, OnePoint.smul_infty_eq_self_iff]; simp [gE, hc]
      have hz_two : z₂ ∈ MulAction.fixedBy (OnePoint E) x := by
        rw [hmem_iff, OnePoint.smul_some_eq_ite]
        have h11 : g 1 1 ≠ 0 := fun h0 ↦ g.det_ne_zero (by rw [Matrix.det_fin_two, hc, h0]; simp)
        split_ifs with hzero
        · exfalso; apply h11; exact (algebraMap (ZMod p) E).injective (by simpa [gE, hc] using hzero)
        · congr 1
          change (algebraMap (ZMod p) E (g 0 0) * algebraMap (ZMod p) E (g 0 1 / (g 1 1 - g 0 0)) +
            algebraMap (ZMod p) E (g 0 1)) /
            (algebraMap (ZMod p) E (g 1 0) * algebraMap (ZMod p) E (g 0 1 / (g 1 1 - g 0 0)) +
              algebraMap (ZMod p) E (g 1 1)) = algebraMap (ZMod p) E (g 0 1 / (g 1 1 - g 0 0))
          rw [hc, map_zero, zero_mul, zero_add, ← map_mul, ← map_add, ← map_div₀]
          congr 1
          have hsub0 : g 1 1 - g 0 0 ≠ 0 := sub_ne_zero.mpr hne_diag.symm
          field_simp; ring
      have hfix_eq : MulAction.fixedBy (OnePoint E) x = ({∞, z₂} : Set (OnePoint E)) := by
        ext z; refine ⟨fun hz ↦ ?_, fun hz ↦ by rcases hz with rfl | rfl <;> assumption⟩
        cases z using OnePoint.rec with
        | infty => exact Or.inl rfl
        | coe y =>
          rw [hmem_iff, OnePoint.smul_some_eq_ite] at hz
          have hg10 : gE 1 0 = 0 := by simp [gE, hc]
          have hg11 : gE 1 1 ≠ 0 := fun h0 ↦ g.det_ne_zero <| by
            have h11_0 : g 1 1 = 0 := (algebraMap (ZMod p) E).injective (by simpa [gE] using h0)
            rw [Matrix.det_fin_two, hc, h11_0]; simp
          simp only [hg10, zero_mul, zero_add, hg11, ↓reduceIte] at hz
          have hy_eq : (gE 0 0 * y + gE 0 1) / gE 1 1 = y := OnePoint.coe_eq_coe.mp hz
          have hsub_E : gE 1 1 - gE 0 0 ≠ 0 := fun h0 ↦ hne_diag <|
            (algebraMap (ZMod p) E).injective (sub_eq_zero.mp (by simpa [gE] using h0)).symm
          have hy_val : y = algebraMap (ZMod p) E (g 0 1 / (g 1 1 - g 0 0)) := by
            have hlin : (gE 1 1 - gE 0 0) * y = gE 0 1 := by
              have hmul := (div_eq_iff hg11).mp hy_eq; linear_combination -hmul
            rw [map_div₀, map_sub]; exact eq_div_of_mul_eq hsub_E (by rw [mul_comm]; exact hlin)
          exact Or.inr (congrArg OnePoint.some hy_val)
      rw [hfix_eq, Set.ncard_pair (OnePoint.infty_ne_coe _)]
    · let Δ : ZMod p := (g 1 1 - g 0 0) ^ 2 + 4 * g 1 0 * g 0 1
      have hΔ0 : Δ ≠ 0 := fun hΔ ↦ by
        let u : ZMod p := (g 0 0 + g 1 1) / 2
        have hu2 : u ^ 2 = (g : Matrix (Fin 2) (Fin 2) (ZMod p)).det := by
          simp only [u, Matrix.det_fin_two]; field_simp [h2_ne_ZMod]; linear_combination hΔ
        have htr : (g : Matrix (Fin 2) (Fin 2) (ZMod p)).trace = 2 * u := by
          simp only [u, Matrix.trace_fin_two]; field_simp [h2_ne_ZMod]
        apply hgp_center_contra (u := u)
        calc ((g : Matrix (Fin 2) (Fin 2) (ZMod p)) - u • 1) *
              ((g : Matrix (Fin 2) (Fin 2) (ZMod p)) - u • 1)
            = (g : Matrix _ _ _) * (g : Matrix _ _ _) - (2 * u) • (g : Matrix _ _ _) + (u ^ 2) • 1 := by
              ext i j; fin_cases i <;> fin_cases j <;> (simp [Matrix.mul_apply, Fin.sum_univ_two]; ring)
          _ = 0 := by rw [← htr, hu2]; exact cayley_hamilton_fin_two _
      obtain ⟨δ, hδ⟩ := hE_sq Δ
      have hδ0 : δ ≠ 0 := fun h0 ↦ hΔ0 ((algebraMap (ZMod p) E).injective (by rw [hδ, h0, mul_zero, map_zero]))
      have hcE : gE 1 0 ≠ 0 := fun h0 ↦ hc ((algebraMap (ZMod p) E).injective (by simpa [gE] using h0))
      have h2c : 2 * gE 1 0 ≠ 0 := mul_ne_zero h2_ne_E hcE
      let r₁ : E := (-(gE 1 1 - gE 0 0) + δ) / (2 * gE 1 0)
      let r₂ : E := (-(gE 1 1 - gE 0 0) - δ) / (2 * gE 1 0)
      have hne_r : r₁ ≠ r₂ := fun h0 ↦ hδ0 <| mul_left_cancel₀ h2_ne_E <| by
        have h1 := (div_left_inj₀ h2c).mp h0
        simpa using (show 2 * δ = 0 by linear_combination h1)
      have hδ2 : δ * δ = (gE 1 1 - gE 0 0) ^ 2 + 4 * gE 1 0 * gE 0 1 := by
        simpa [Δ, gE, map_add, map_mul, map_sub, map_pow, map_ofNat] using hδ.symm
      have hr_fix (s : E) (hs : s * s = δ * δ) :
          (((-(gE 1 1 - gE 0 0) + s) / (2 * gE 1 0) : E) : OnePoint E) ∈
            MulAction.fixedBy (OnePoint E) x := by
        rw [hmem_iff, ← Matrix.GeneralLinearGroup.fixpointPolynomial_aeval_eq_zero_iff]
        have hzero : gE 1 0 * (-(gE 1 1 - gE 0 0) + s) ^ 2 +
            (gE 1 1 - gE 0 0) * (-(gE 1 1 - gE 0 0) + s) * (2 * gE 1 0) -
            gE 0 1 * (2 * gE 1 0) ^ 2 = 0 := by
          linear_combination (gE 1 0) * (hs.trans hδ2)
        have hdiv : gE 1 0 * ((-(gE 1 1 - gE 0 0) + s) / (2 * gE 1 0)) ^ 2 +
            (gE 1 1 - gE 0 0) * ((-(gE 1 1 - gE 0 0) + s) / (2 * gE 1 0)) - gE 0 1 = 0 := by
          calc gE 1 0 * ((-(gE 1 1 - gE 0 0) + s) / (2 * gE 1 0)) ^ 2 +
                (gE 1 1 - gE 0 0) * ((-(gE 1 1 - gE 0 0) + s) / (2 * gE 1 0)) - gE 0 1
              = (gE 1 0 * (-(gE 1 1 - gE 0 0) + s) ^ 2 +
                  (gE 1 1 - gE 0 0) * (-(gE 1 1 - gE 0 0) + s) * (2 * gE 1 0) -
                  gE 0 1 * (2 * gE 1 0) ^ 2) / (2 * gE 1 0) ^ 2 := by field_simp [h2c]
            _ = 0 := by rw [hzero, zero_div]
        simpa [Matrix.GeneralLinearGroup.fixpointPolynomial, sq, sub_eq_add_neg] using hdiv
      have hfix_eq : MulAction.fixedBy (OnePoint E) x = ({(r₁ : OnePoint E), (r₂ : OnePoint E)} : Set (OnePoint E)) := by
        ext z; refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
        · cases z using OnePoint.rec with
          | infty =>
            exfalso; apply hcE
            rw [hmem_iff, OnePoint.smul_infty_eq_self_iff] at hz; exact hz
          | coe y =>
            rw [hmem_iff, ← Matrix.GeneralLinearGroup.fixpointPolynomial_aeval_eq_zero_iff] at hz
            have hpoly : gE 1 0 * y ^ 2 + (gE 1 1 - gE 0 0) * y - gE 0 1 = 0 := by
              simpa [Matrix.GeneralLinearGroup.fixpointPolynomial, sq, sub_eq_add_neg] using hz
            have hsq : (2 * gE 1 0 * y + (gE 1 1 - gE 0 0)) ^ 2 = δ ^ 2 := by
              calc (2 * gE 1 0 * y + (gE 1 1 - gE 0 0)) ^ 2
                  = 4 * gE 1 0 * (gE 1 0 * y ^ 2 + (gE 1 1 - gE 0 0) * y - gE 0 1) +
                      ((gE 1 1 - gE 0 0) ^ 2 + 4 * gE 1 0 * gE 0 1) := by ring
                _ = δ * δ := by rw [hpoly, mul_zero, zero_add, hδ2]
                _ = δ ^ 2 := by ring
            rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
            · exact Or.inl (congrArg OnePoint.some (eq_div_of_mul_eq h2c (by linear_combination hpos)))
            · exact Or.inr (congrArg OnePoint.some (eq_div_of_mul_eq h2c (by linear_combination hneg)))
        · rcases hz with rfl | rfl
          · exact hr_fix δ rfl
          · simpa [r₂, sub_eq_add_neg] using hr_fix (-δ) (by ring)
      rw [hfix_eq, Set.ncard_pair (fun h ↦ hne_r (OnePoint.coe_eq_coe.mp h))]
  exact hpair_card

end DicksonOddPrimeNotPDvd

private lemma klein_orbit_double_count {H α : Type*} [Group H] [Fintype H] [DecidableEq H]
    [Fintype α] [DecidableEq α] [MulAction H α]
    [DecidableEq (Quotient (MulAction.orbitRel H α))]
    (hfix2 : ∀ x : H, x ≠ 1 → (MulAction.fixedBy α x).ncard = 2) :
    let X : Finset α := Finset.univ.filter fun z ↦ ∃ x : H, x ≠ 1 ∧ x • z = z
    let π : α → Quotient (MulAction.orbitRel H α) := Quotient.mk (MulAction.orbitRel H α)
    ∑ q ∈ X.image π, (Fintype.card H - (Finset.univ.filter fun z ↦ π z = q).card) =
      2 * Fintype.card H - 2 := by
  classical
  let _ : Setoid α := MulAction.orbitRel H α
  intro X π
  have hX_inv : ∀ (x : H) (z : α), x • z ∈ X ↔ z ∈ X := fun x z ↦ by
    simp only [X, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨y, hy1, hyz⟩ ↦ ⟨x⁻¹ * y * x, fun h0 ↦ hy1 (by
        calc y = x * (x⁻¹ * y * x) * x⁻¹ := by group
          _ = 1 := by rw [h0]; group), by simp [mul_smul, hyz]⟩,
      fun ⟨y, hy1, hyz⟩ ↦ ⟨x * y * x⁻¹, fun h0 ↦ hy1 (by
        calc y = x⁻¹ * (x * y * x⁻¹) * x := by group
          _ = 1 := by rw [h0]; group), by simp [mul_smul, inv_smul_smul, hyz]⟩⟩
  have hn_pos : 1 ≤ Fintype.card H := Fintype.card_pos
  let pairs := ((Finset.univ : Finset H).erase 1 ×ˢ X).filter fun p ↦ p.1 • p.2 = p.2
  have hLHS : pairs.card = 2 * Fintype.card H - 2 := by
    rw [Finset.card_filter, Finset.sum_product]
    have h_each : ∀ x ∈ (Finset.univ : Finset H).erase 1, (∑ z ∈ X, if x • z = z then 1 else 0) = 2 :=
      fun x hx ↦ by
        have hx1 : x ≠ 1 := (Finset.mem_erase.mp hx).1
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one, ← Set.ncard_coe_finset]
        have hset : ((X.filter fun z ↦ x • z = z : Finset α) : Set α) = MulAction.fixedBy α x := by
          ext z; simp only [Finset.mem_coe, Finset.mem_filter, X, Finset.mem_univ, true_and]
          exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨⟨x, hx1, h⟩, h⟩⟩
        rw [hset]; exact hfix2 x hx1
    rw [Finset.sum_congr rfl h_each, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
      smul_eq_mul, Finset.card_univ]
    omega
  let O : Quotient (MulAction.orbitRel H α) → Finset α := fun q ↦ Finset.univ.filter fun z ↦ π z = q
  have h1 : pairs.card = ∑ z ∈ X, (Nat.card (MulAction.stabilizer H z) - 1) := by
    rw [Finset.card_filter, Finset.sum_product_right]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    have hfilt : ((Finset.univ : Finset H).erase 1).filter (fun x ↦ x • z = z) =
        ((Finset.univ : Finset H).filter (fun x ↦ x • z = z)).erase 1 := by
      ext x; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
    have h1mem : (1 : H) ∈ Finset.univ.filter (fun x : H ↦ x • z = z) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, one_smul H z⟩
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one, hfilt, Finset.card_erase_of_mem h1mem]
    congr 1
    rw [Nat.card_eq_fintype_card, Fintype.card_of_subtype
      ((Finset.univ : Finset H).filter fun x ↦ x • z = z) fun x ↦ by simp [MulAction.mem_stabilizer_iff]]
  have hRHS : pairs.card = ∑ q ∈ X.image π, (Fintype.card H - (O q).card) := by
    rw [h1, ← Finset.sum_fiberwise_of_maps_to (fun z hz ↦ Finset.mem_image_of_mem π hz)
      (fun z ↦ Nat.card (MulAction.stabilizer H z) - 1)]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    have hX_fib : X.filter (fun z ↦ π z = q) = O q := by
      ext z; simp only [O, Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
      intro hz_q; obtain ⟨z₀, hz₀X, hz₀q⟩ := Finset.mem_image.mp hq
      obtain ⟨h, rfl⟩ := Quotient.exact (hz_q.trans hz₀q.symm)
      exact (hX_inv h z₀).mpr hz₀X
    rw [hX_fib]
    have h_orbit_eq : ∀ z ∈ O q, (O q).card * Nat.card (MulAction.stabilizer H z) = Fintype.card H := by
      intro z hz
      have hrel_iff (w : α) : w ∈ O q ↔ w ∈ MulAction.orbit H z := by
        simp only [O, Finset.mem_filter, Finset.mem_univ, true_and, MulAction.mem_orbit_iff]
        exact ⟨fun hw ↦ Quotient.exact (hw.trans (Finset.mem_filter.mp hz).2.symm),
          fun ⟨h, hEq⟩ ↦ hEq ▸ (show π (h • z) = π z from Quotient.sound ⟨h, rfl⟩).trans
            (Finset.mem_filter.mp hz).2⟩
      rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card,
        Nat.card_congr (Equiv.subtypeEquivRight hrel_iff), ← Nat.card_eq_fintype_card (α := H)]
      have horb_card : (MulAction.orbit H z).toFinset.card * Nat.card (MulAction.stabilizer H z) = Fintype.card H := by
        rw [Nat.card_eq_fintype_card, ← Fintype.card_coe]
        convert MulAction.card_orbit_mul_card_stabilizer_eq_card_group H z
        simp only [Set.mem_toFinset]
      rw [Nat.card_eq_fintype_card (α := H), ← horb_card]; congr 1
      rw [Nat.card_eq_fintype_card, ← Fintype.card_coe]
      exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ Set.mem_toFinset.symm)
    obtain ⟨z₀, hz₀⟩ : (O q).Nonempty := by
      obtain ⟨z₀, _, rfl⟩ := Finset.mem_image.mp hq
      exact ⟨z₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    have hconst : ∀ z ∈ O q, Nat.card (MulAction.stabilizer H z) = Nat.card (MulAction.stabilizer H z₀) :=
      fun z hz ↦ mul_left_cancel₀ (Finset.card_pos.mpr ⟨z₀, hz₀⟩).ne'
        ((h_orbit_eq z hz).trans (h_orbit_eq z₀ hz₀).symm)
    have hadd : (∑ z ∈ O q, (Nat.card (MulAction.stabilizer H z) - 1)) + (O q).card =
        ∑ z ∈ O q, Nat.card (MulAction.stabilizer H z) := calc
      ∑ _ ∈ O q, (Nat.card (MulAction.stabilizer H _) - 1) + (O q).card
          = ∑ z ∈ O q, (Nat.card (MulAction.stabilizer H z) - 1) + ∑ _ ∈ O q, (1 : ℕ) := by
            rw [show (O q).card = ∑ _ ∈ O q, (1 : ℕ) from by simp]
      _ = ∑ z ∈ O q, ((Nat.card (MulAction.stabilizer H z) - 1) + 1) := by rw [Finset.sum_add_distrib]
      _ = ∑ z ∈ O q, Nat.card (MulAction.stabilizer H z) :=
          Finset.sum_congr rfl fun z _ ↦ Nat.sub_add_cancel Nat.card_pos
    have hsum_stab : ∑ z ∈ O q, (Nat.card (MulAction.stabilizer H z) - 1) =
        Fintype.card H - (O q).card := by
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, h_orbit_eq z₀ hz₀] at hadd
      omega
    exact hsum_stab
  exact hRHS.symm.trans hLHS

private lemma klein_inv_pair_or_card_le_60 {H α : Type*} [Group H] [Fintype H] [DecidableEq H]
    [Fintype α] [DecidableEq α] [MulAction H α] (frobOP : α ≃ α)
    (hfrob_H_conj : ∀ (x : H) (z : α), frobOP (x • z) = x • frobOP z)
    (hfix2 : ∀ x : H, x ≠ 1 → (MulAction.fixedBy α x).ncard = 2) :
    Nat.card H ≤ 60 ∨ ∃ z₁ z₂ : α, z₁ ≠ z₂ ∧
      (∀ x : H, (x • z₁ = z₁ ∧ x • z₂ = z₂) ∨ (x • z₁ = z₂ ∧ x • z₂ = z₁)) ∧
      ((frobOP z₁ = z₁ ∧ frobOP z₂ = z₂) ∨ (frobOP z₁ = z₂ ∧ frobOP z₂ = z₁)) := by
  classical
  let _ : Setoid α := MulAction.orbitRel H α
  let X : Finset α := Finset.univ.filter fun z ↦ ∃ x : H, x ≠ 1 ∧ x • z = z
  let π : α → Quotient (MulAction.orbitRel H α) := Quotient.mk (MulAction.orbitRel H α)
  let Orbs := X.image π
  let O : Quotient (MulAction.orbitRel H α) → Finset α := fun q ↦ Finset.univ.filter fun z ↦ π z = q
  have hX_inv : ∀ (x : H) (z : α), x • z ∈ X ↔ z ∈ X := fun x z ↦ by
    simp only [X, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨y, hy1, hyz⟩ ↦ ⟨x⁻¹ * y * x, fun h0 ↦ hy1 (by
        calc y = x * (x⁻¹ * y * x) * x⁻¹ := by group
          _ = 1 := by rw [h0]; group), by simp [mul_smul, hyz]⟩,
      fun ⟨y, hy1, hyz⟩ ↦ ⟨x * y * x⁻¹, fun h0 ↦ hy1 (by
        calc y = x⁻¹ * (x * y * x⁻¹) * x := by group
          _ = 1 := by rw [h0]; group), by simp [mul_smul, inv_smul_smul, hyz]⟩⟩
  have hX_frob : ∀ z : α, frobOP z ∈ X ↔ z ∈ X := fun z ↦ by
    simp only [X, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨x, hx1, hxz⟩ ↦ ⟨x, hx1, frobOP.injective (by rw [hfrob_H_conj, hxz])⟩,
      fun ⟨x, hx1, hxz⟩ ↦ ⟨x, hx1, by rw [← hfrob_H_conj, hxz]⟩⟩
  have h_double : ∑ q ∈ Orbs, (Fintype.card H - (O q).card) = 2 * Fintype.card H - 2 :=
    klein_orbit_double_count hfix2
  have hO_props : ∀ q ∈ Orbs, 1 ≤ (O q).card ∧ (O q).card ∣ Fintype.card H ∧
      2 * (O q).card ≤ Fintype.card H := by
    intro q hq
    obtain ⟨z₀, hz₀X, hz₀q⟩ := Finset.mem_image.mp hq
    have hz₀O : z₀ ∈ O q := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz₀q⟩
    have hrel_iff (w : α) : w ∈ O q ↔ w ∈ MulAction.orbit H z₀ := by
      simp only [O, Finset.mem_filter, Finset.mem_univ, true_and, MulAction.mem_orbit_iff]
      exact ⟨fun hw ↦ Quotient.exact (hw.trans hz₀q.symm),
        fun ⟨h, hEq⟩ ↦ hEq ▸ (show π (h • z₀) = π z₀ from Quotient.sound ⟨h, rfl⟩).trans hz₀q⟩
    have hmul : (O q).card * Fintype.card (MulAction.stabilizer H z₀) = Fintype.card H := by
      rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card (α := O q),
        Nat.card_congr (Equiv.subtypeEquivRight hrel_iff),
        ← Nat.card_eq_fintype_card (α := MulAction.stabilizer H z₀)]
      convert MulAction.card_orbit_mul_card_stabilizer_eq_card_group H z₀ <;>
        exact Nat.card_eq_fintype_card
    have hstab2 : 2 ≤ Fintype.card (MulAction.stabilizer H z₀) := by
      simp only [X, Finset.mem_filter, Finset.mem_univ, true_and] at hz₀X
      obtain ⟨x, hx1, hxz⟩ := hz₀X
      have hlt : 1 < Fintype.card (MulAction.stabilizer H z₀) :=
        Fintype.one_lt_card_iff.mpr ⟨1, ⟨x, MulAction.mem_stabilizer_iff.mpr hxz⟩,
          fun h ↦ hx1 (congrArg Subtype.val h).symm⟩
      omega
    exact ⟨Finset.card_pos.mpr ⟨z₀, hz₀O⟩, ⟨_, hmul.symm⟩,
      by rw [← hmul, mul_comm]; exact Nat.mul_le_mul_left _ hstab2⟩
  rw [Nat.card_eq_fintype_card]
  set n := Fintype.card H
  by_cases hn1 : n ≤ 1
  · exact Or.inl (by omega)
  have hOrbs_lt4 : Orbs.card < 4 := by
    by_contra h4
    have hsum_ge : Orbs.card * n ≤ 2 * (∑ q ∈ Orbs, (n - (O q).card)) := by
      calc Orbs.card * n = ∑ _ ∈ Orbs, n := by simp
        _ ≤ ∑ q ∈ Orbs, 2 * (n - (O q).card) :=
            Finset.sum_le_sum fun q hq ↦ by have := (hO_props q hq).2.2; omega
        _ = 2 * ∑ q ∈ Orbs, (n - (O q).card) := by rw [Finset.mul_sum]
    rw [h_double] at hsum_ge
    have h4n : 4 * n ≤ Orbs.card * n := Nat.mul_le_mul_right n (by omega)
    omega
  have hOrbs_ne0 : Orbs.card ≠ 0 := fun h0 ↦ by
    rw [Finset.card_eq_zero.mp h0, Finset.sum_empty] at h_double; omega
  have hOrbs_ne1 : Orbs.card ≠ 1 := fun h1 ↦ by
    obtain ⟨q, hq_eq⟩ := Finset.card_eq_one.mp h1
    rw [hq_eq, Finset.sum_singleton] at h_double
    have := (hO_props q (hq_eq ▸ Finset.mem_singleton_self q)).1; omega
  have hpair_from_orb (q : Quotient (MulAction.orbitRel H α)) (hcard2 : (O q).card = 2)
      (hfrob_q : ∀ z ∈ O q, frobOP z ∈ O q) :
      ∃ z₁ z₂ : α, z₁ ≠ z₂ ∧
        (∀ x : H, (x • z₁ = z₁ ∧ x • z₂ = z₂) ∨ (x • z₁ = z₂ ∧ x • z₂ = z₁)) ∧
        ((frobOP z₁ = z₁ ∧ frobOP z₂ = z₂) ∨ (frobOP z₁ = z₂ ∧ frobOP z₂ = z₁)) := by
    obtain ⟨z₁, z₂, hz12, hOq_eq⟩ := Finset.card_eq_two.mp hcard2
    have hz1O : z₁ ∈ O q := hOq_eq ▸ Finset.mem_insert_self z₁ {z₂}
    have hz2O : z₂ ∈ O q := hOq_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self z₂)
    have hact (x : H) (z : α) (hz : z ∈ O q) : x • z ∈ O q := by
      simp only [O, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      exact (show π (x • z) = π z from Quotient.sound ⟨x, rfl⟩).trans hz
    refine ⟨z₁, z₂, hz12, fun x ↦ ?_, ?_⟩
    · have h1 := hact x z₁ hz1O; have h2 := hact x z₂ hz2O
      rw [hOq_eq, Finset.mem_insert, Finset.mem_singleton] at h1 h2
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exact absurd (MulAction.injective x (h1.trans h2.symm)) hz12
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr ⟨h1, h2⟩
      · exact absurd (MulAction.injective x (h1.trans h2.symm)) hz12
    · have hf1 := hfrob_q z₁ hz1O; have hf2 := hfrob_q z₂ hz2O
      rw [hOq_eq, Finset.mem_insert, Finset.mem_singleton] at hf1 hf2
      rcases hf1 with hf1 | hf1 <;> rcases hf2 with hf2 | hf2
      · exact absurd (frobOP.injective (hf1.trans hf2.symm)) hz12
      · exact Or.inl ⟨hf1, hf2⟩
      · exact Or.inr ⟨hf1, hf2⟩
      · exact absurd (frobOP.injective (hf1.trans hf2.symm)) hz12
  rcases (by omega : Orbs.card = 2 ∨ Orbs.card = 3) with h2 | h3
  · right
    obtain ⟨q₁, q₂, hq12, hOq_eq⟩ := Finset.card_eq_two.mp h2
    have hq1 : q₁ ∈ Orbs := hOq_eq ▸ Finset.mem_insert_self q₁ {q₂}
    have hq2 : q₂ ∈ Orbs := hOq_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q₂)
    rw [hOq_eq, Finset.sum_pair hq12] at h_double
    have ho1 := hO_props q₁ hq1; have ho2 := hO_props q₂ hq2
    obtain ⟨z₁, hz1_eq⟩ := Finset.card_eq_one.mp (by omega : (O q₁).card = 1)
    obtain ⟨z₂, hz2_eq⟩ := Finset.card_eq_one.mp (by omega : (O q₂).card = 1)
    have hz1O : z₁ ∈ O q₁ := hz1_eq ▸ Finset.mem_singleton_self z₁
    have hz2O : z₂ ∈ O q₂ := hz2_eq ▸ Finset.mem_singleton_self z₂
    have hz12 : z₁ ≠ z₂ := fun heq ↦ hq12 <|
      (Finset.mem_filter.mp hz1O).2.symm.trans (heq ▸ (Finset.mem_filter.mp hz2O).2)
    have hmem_X (q' : Quotient (MulAction.orbitRel H α)) (z' : α) (hq' : q' ∈ Orbs)
        (hz'_eq : O q' = {z'}) : z' ∈ X := by
      obtain ⟨w, hwX, hwq⟩ := Finset.mem_image.mp hq'
      have hwO : w ∈ O q' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwq⟩
      rw [hz'_eq, Finset.mem_singleton] at hwO; rwa [← hwO]
    have hX_sub (z : α) (hz : z ∈ X) : z = z₁ ∨ z = z₂ := by
      have hmem : π z ∈ Orbs := Finset.mem_image_of_mem π hz
      rw [hOq_eq, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with hq | hq
      · exact Or.inl <| Finset.mem_singleton.mp (hz1_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩)
      · exact Or.inr <| Finset.mem_singleton.mp (hz2_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩)
    refine ⟨z₁, z₂, hz12, fun x ↦ Or.inl ⟨?_, ?_⟩, ?_⟩
    · exact Finset.mem_singleton.mp (hz1_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (show π (x • z₁) = π z₁ from Quotient.sound ⟨x, rfl⟩).trans (Finset.mem_filter.mp hz1O).2⟩)
    · exact Finset.mem_singleton.mp (hz2_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (show π (x • z₂) = π z₂ from Quotient.sound ⟨x, rfl⟩).trans (Finset.mem_filter.mp hz2O).2⟩)
    · have hf1 := hX_sub (frobOP z₁) ((hX_frob z₁).mpr (hmem_X q₁ z₁ hq1 hz1_eq))
      have hf2 := hX_sub (frobOP z₂) ((hX_frob z₂).mpr (hmem_X q₂ z₂ hq2 hz2_eq))
      rcases hf1 with hf1 | hf1 <;> rcases hf2 with hf2 | hf2
      · exact absurd (frobOP.injective (hf1.trans hf2.symm)) hz12
      · exact Or.inl ⟨hf1, hf2⟩
      · exact Or.inr ⟨hf1, hf2⟩
      · exact absurd (frobOP.injective (hf1.trans hf2.symm)) hz12
  · obtain ⟨q₁, q₂, q₃, h12, h13, h23, hOrbs_eq⟩ := Finset.card_eq_three.mp h3
    have hq1 : q₁ ∈ Orbs := by rw [hOrbs_eq]; simp
    have hq2 : q₂ ∈ Orbs := by rw [hOrbs_eq]; simp
    have hq3 : q₃ ∈ Orbs := by rw [hOrbs_eq]; simp
    rw [hOrbs_eq, Finset.sum_insert (by simp [h12, h13]), Finset.sum_pair h23, ← add_assoc] at h_double
    have hp1 := hO_props q₁ hq1; have hp2 := hO_props q₂ hq2; have hp3' := hO_props q₃ hq3
    rcases klein_three_orbits hp1.1 hp2.1 hp3'.1 hp1.2.2 hp2.2.2 hp3'.2.2
      hp1.2.1 hp2.2.1 hp3'.2.1 h_double with h60 | ⟨_, huniq⟩
    · exact Or.inl h60
    · right
      have hfrob_uniq (q_star : Quotient (MulAction.orbitRel H α)) (hq_star : q_star ∈ Orbs)
          (hc2 : (O q_star).card = 2) (hgt : ∀ q' ∈ Orbs, q' ≠ q_star → 2 < (O q').card) :
          ∀ z ∈ O q_star, frobOP z ∈ O q_star := by
        intro z hz
        have hz_X : z ∈ X := by
          obtain ⟨z₀, hz₀X, hz₀q⟩ := Finset.mem_image.mp hq_star
          obtain ⟨h, rfl⟩ := Quotient.exact ((Finset.mem_filter.mp hz).2.trans hz₀q.symm)
          exact (hX_inv h z₀).mpr hz₀X
        have hbij : Finset.image frobOP (O q_star) = O (π (frobOP z)) := by
          ext w
          simp only [Finset.mem_image, O, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun ⟨u, hu, hEq⟩ ↦ hEq ▸ (by
              obtain ⟨h, rfl⟩ := Quotient.exact (hu.trans (Finset.mem_filter.mp hz).2.symm)
              rw [hfrob_H_conj]; exact Quotient.sound ⟨h, rfl⟩),
            fun hw ↦ by
              obtain ⟨h, rfl⟩ := Quotient.exact hw
              exact ⟨h • z, (show π (h • z) = π z from Quotient.sound ⟨h, rfl⟩).trans
                (Finset.mem_filter.mp hz).2, hfrob_H_conj h z⟩⟩
        have hf_orb_card : (O (π (frobOP z))).card = 2 := by
          rw [← hbij, Finset.card_image_of_injective _ frobOP.injective, hc2]
        by_contra hnot
        have := hgt _ (Finset.mem_image_of_mem π ((hX_frob z).mpr hz_X))
          fun heq ↦ hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩)
        omega
      have hbranch (q_star : Quotient (MulAction.orbitRel H α)) (hq_star : q_star ∈ Orbs)
          (hc2 : (O q_star).card = 2) (hgt : ∀ q' ∈ Orbs, q' ≠ q_star → 2 < (O q').card) :=
        hpair_from_orb q_star hc2 (hfrob_uniq q_star hq_star hc2 hgt)
      rcases huniq with ⟨hc1, hgt2, hgt3⟩ | ⟨hc2, hgt1, hgt3⟩ | ⟨hc3, hgt1, hgt2⟩
      · refine hbranch q₁ hq1 hc1 fun q' hq' hne ↦ ?_
        rw [hOrbs_eq] at hq'; simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
        rcases hq' with rfl | rfl | rfl <;> [exact absurd rfl hne; exact hgt2; exact hgt3]
      · refine hbranch q₂ hq2 hc2 fun q' hq' hne ↦ ?_
        rw [hOrbs_eq] at hq'; simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
        rcases hq' with rfl | rfl | rfl <;> [exact hgt1; exact absurd rfl hne; exact hgt3]
      · refine hbranch q₃ hq3 hc3 fun q' hq' hne ↦ ?_
        rw [hOrbs_eq] at hq'; simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
        rcases hq' with rfl | rfl | rfl <;> [exact hgt1; exact hgt2; exact absurd rfl hne]

section DicksonOddPrimeMain

variable {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) (d : ZMod p) (hd : ¬ IsSquare d)
include hp3

private lemma dickson_case_not_p_dvd (G : Subgroup (GL (Fin 2) (ZMod p))) (hndvd : ¬ p ∣ Nat.card G) :
    (∃ g : GL (Fin 2) (ZMod p), ∀ x ∈ G, g * x * g⁻¹ ∈ splitCartanNormalizer p) ∨
    (∃ g : GL (Fin 2) (ZMod p), ∀ x ∈ G, g * x * g⁻¹ ∈ nonSplitCartanNormalizer p d hd) ∨
    Nat.card (G.map Matrix.ProjGenLinGroup.mk) ≤ 60 := by
  classical
  let f : Polynomial (ZMod p) := Polynomial.X ^ 2 - Polynomial.C d
  have hf_irred : Irreducible f := irreducibility_X_sq_sub_C hd
  have : Fact (Irreducible f) := ⟨hf_irred⟩
  let E := AdjoinRoot f
  have : Finite E := by
    have : Module.Finite (ZMod p) E := (AdjoinRoot.powerBasis hf_irred.ne_zero).finite
    exact Module.finite_of_finite (ZMod p)
  have : Fintype E := Fintype.ofFinite E
  let α : E := AdjoinRoot.root f
  have hα2 : α * α = algebraMap (ZMod p) E d := by
    change AdjoinRoot.root f * AdjoinRoot.root f = AdjoinRoot.of f d
    have h := AdjoinRoot.eval₂_root f
    simpa [f, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, sub_eq_zero, sq] using h
  have h2_ne_ZMod := two_ne_zero_zmod (p := p) (by have := hp3; omega)
  have hneg_root : Polynomial.eval₂ (Algebra.ofId (ZMod p) E) (-α) f = 0 := by
    simp only [f, pow_two, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_X,
      Polynomial.eval₂_C, neg_mul_neg]
    change α * α - algebraMap (ZMod p) E d = 0; rw [hα2, sub_self]
  let FrobHom : E →ₐ[ZMod p] E := AdjoinRoot.liftAlgHom f (Algebra.ofId (ZMod p) E) (-α) hneg_root
  have hFrob_α : FrobHom α = -α := AdjoinRoot.liftAlgHom_root f _ (-α) hneg_root
  have hFrob_inv : FrobHom.comp FrobHom = AlgHom.id (ZMod p) E := by
    apply AdjoinRoot.algHom_ext; change FrobHom (FrobHom α) = α; simp [hFrob_α]
  let Frob : E ≃ₐ[ZMod p] E := AlgEquiv.ofAlgHom FrobHom FrobHom hFrob_inv hFrob_inv
  have hFrob_eq := adjoinRoot_quad_repr d hd
  have hFrob_uniq (a b : ZMod p) (hab : algebraMap (ZMod p) E a + algebraMap (ZMod p) E b * α = 0) :
      a = 0 ∧ b = 0 := by
    have hF : Frob (algebraMap (ZMod p) E a + algebraMap (ZMod p) E b * α) =
        algebraMap (ZMod p) E a - algebraMap (ZMod p) E b * α := by
      simp [Frob, hFrob_α, AlgHom.commutes]; ring
    have h2a : algebraMap (ZMod p) E (2 * a) = 0 := by
      rw [map_mul, map_ofNat]
      linear_combination hab + hF.symm.trans (by rw [hab, map_zero])
    have ha0 : a = 0 := mul_left_cancel₀ h2_ne_ZMod
      ((algebraMap (ZMod p) E).injective (by simpa using h2a))
    have hbα : algebraMap (ZMod p) E b * α = 0 := by simpa [ha0] using hab
    exact ⟨ha0, (mul_eq_zero.mp hbα).elim
      (fun hbE ↦ (algebraMap (ZMod p) E).injective (by simpa using hbE))
      (fun hα0 ↦ False.elim (hd ⟨0, by
        have := (algebraMap (ZMod p) E).injective (by simpa [hα0] using hα2.symm); simp [this]⟩))⟩
  have hFrob_fix (y : E) : Frob y = y ↔ ∃ a : ZMod p, y = algebraMap (ZMod p) E a := by
    constructor
    · intro hy; obtain ⟨a, b, rfl⟩ := hFrob_eq y
      have hF : Frob (algebraMap (ZMod p) E a + algebraMap (ZMod p) E b * α) =
          algebraMap (ZMod p) E a - algebraMap (ZMod p) E b * α := by simp [Frob, hFrob_α]; ring
      rw [hF] at hy
      have hb0 := (hFrob_uniq 0 (2 * b) (by rw [map_zero, zero_add, map_mul, map_ofNat]; linear_combination -hy)).2
      exact ⟨a, by
        rw [show b = 0 from mul_left_cancel₀ h2_ne_ZMod (by rw [mul_zero]; exact hb0),
          map_zero, zero_mul, add_zero]⟩
    · rintro ⟨a, rfl⟩; exact Frob.commutes a
  let frobOP : OnePoint E ≃ OnePoint E :=
    { toFun := OnePoint.rec ∞ (fun y ↦ (Frob y : OnePoint E))
      invFun := OnePoint.rec ∞ (fun y ↦ (Frob y : OnePoint E))
      left_inv := fun z ↦ by
        induction z using OnePoint.rec with
        | infty => rfl
        | coe y => change ((FrobHom.comp FrobHom) y : OnePoint E) = y; rw [hFrob_inv]; rfl
      right_inv := fun z ↦ by
        induction z using OnePoint.rec with
        | infty => rfl
        | coe y => change ((FrobHom.comp FrobHom) y : OnePoint E) = y; rw [hFrob_inv]; rfl }
  have hfrobOP_smul (g : GL (Fin 2) (ZMod p)) (z : OnePoint E) :
      frobOP ((Matrix.GeneralLinearGroup.map (algebraMap (ZMod p) E) g) • z) =
        (Matrix.GeneralLinearGroup.map (algebraMap (ZMod p) E) g) • frobOP z := by
    let gE := Matrix.GeneralLinearGroup.map (algebraMap (ZMod p) E) g
    have hentry (i j) : Frob (gE i j) = gE i j := Frob.commutes (g i j)
    induction z using OnePoint.rec with
    | infty =>
      change frobOP (gE • ∞) = gE • frobOP ∞
      rw [show frobOP ∞ = ∞ from rfl, OnePoint.smul_infty_eq_ite]
      split_ifs with hz
      · rfl
      · change (Frob (gE 0 0 / gE 1 0) : OnePoint E) = _
        rw [map_div₀, hentry 0 0, hentry 1 0]
    | coe k =>
      change frobOP (gE • (k : OnePoint E)) = gE • frobOP (k : OnePoint E)
      rw [show frobOP (k : OnePoint E) = (Frob k : OnePoint E) from rfl,
        OnePoint.smul_some_eq_ite, OnePoint.smul_some_eq_ite]
      have hden : Frob (gE 1 0 * k + gE 1 1) = gE 1 0 * Frob k + gE 1 1 := by
        rw [map_add, map_mul, hentry 1 0, hentry 1 1]
      split_ifs with hz1 hz2 hz2
      · rfl
      · exfalso; exact hz2 (by simpa [hz1] using hden.symm)
      · exfalso; exact hz1 (Frob.injective (by simpa [hz2] using hden))
      · change (Frob ((gE 0 0 * k + gE 0 1) / (gE 1 0 * k + gE 1 1)) : OnePoint E) = _
        rw [map_div₀, map_add, map_mul, hentry 0 0, hentry 0 1, hden]
  let H : Subgroup PGL(2, ZMod p) := G.map Matrix.ProjGenLinGroup.mk
  have : Finite PGL(2, ZMod p) := Quotient.finite _
  have : Finite H := Subtype.finite
  have : Fintype H := Fintype.ofFinite H
  have hH_ndvd : ¬ p ∣ Nat.card H := fun hdH ↦ hndvd <| hdH.trans <|
    Subgroup.card_dvd_of_surjective (f := Matrix.ProjGenLinGroup.mk.subgroupMap G)
      (MonoidHom.subgroupMap_surjective Matrix.ProjGenLinGroup.mk G)
  let φH : H →* PGL(2, E) := (pglMap (algebraMap (ZMod p) E)).comp H.subtype
  have hφH_inj : Function.Injective φH :=
    (pglMap_injective _ (algebraMap (ZMod p) E).injective).comp Subtype.val_injective
  let _ : MulAction H (OnePoint E) := MulAction.compHom (OnePoint E) φH
  have hfrob_H_conj (x : H) (z : OnePoint E) : frobOP (x • z) = x • frobOP z := by
    obtain ⟨g, -, hgx⟩ := Subgroup.mem_map.mp x.2
    have hsmul (w : OnePoint E) : x • w = Matrix.GeneralLinearGroup.map (algebraMap (ZMod p) E) g • w := by
      change φH x • w = _; simp [φH, ← hgx, pglMap_mk, OnePoint.pglMk_smul]
    rw [hsmul z, hsmul (frobOP z), hfrobOP_smul]
  have hfix2 := ncard_fixedBy_eq_two_of_pgl_not_dvd hp3 H hH_ndvd
    (isSquare_algebraMap_adjoinRoot hp3 hd) φH
    (fun x g hgx ↦ by simp [φH, ← hgx, pglMap_mk]; rfl) hφH_inj
    (fun x g hgx z ↦ by change φH x • z = _; simp [φH, ← hgx, pglMap_mk, OnePoint.pglMk_smul]; rfl)
  rcases klein_inv_pair_or_card_le_60 frobOP hfrob_H_conj hfix2 with h60 | ⟨z₁, z₂, hz12, hG_pair, hfrob_pair⟩
  · exact Or.inr (Or.inr h60)
  have hG_E (g : GL (Fin 2) (ZMod p)) (hg : g ∈ G) :
      ((Matrix.GeneralLinearGroup.map (algebraMap (ZMod p) E) g • z₁ = z₁ ∧
        Matrix.GeneralLinearGroup.map (algebraMap (ZMod p) E) g • z₂ = z₂) ∨
       (Matrix.GeneralLinearGroup.map (algebraMap (ZMod p) E) g • z₁ = z₂ ∧
        Matrix.GeneralLinearGroup.map (algebraMap (ZMod p) E) g • z₂ = z₁)) := by
    let x : H := ⟨Matrix.ProjGenLinGroup.mk g, Subgroup.mem_map_of_mem _ hg⟩
    have hx_eq (z : OnePoint E) : Matrix.GeneralLinearGroup.map (algebraMap (ZMod p) E) g • z = x • z := by
      change _ = φH x • z; simp [φH, x, pglMap_mk, OnePoint.pglMk_smul]
    simpa [hx_eq] using hG_pair x
  rcases dickson_cartan_of_invariant_pair d hd G α hα2 Frob
      (show Frob α = -α from hFrob_α) hFrob_eq hFrob_uniq hFrob_fix
      frobOP rfl (fun _ ↦ rfl) z₁ z₂ hz12 hG_E hfrob_pair with hSC | hNSC
  · exact Or.inl hSC
  · exact Or.inr (Or.inl hNSC)

theorem dickson_classification (G : Subgroup (GL (Fin 2) (ZMod p))) :
    (∀ A : SL(2, ZMod p), A.toGL ∈ G) ∨
    (∃ g : GL (Fin 2) (ZMod p), ∀ x ∈ G, g * x * g⁻¹ ∈ TauCeti.GL2Borel (ZMod p)) ∨
    (∃ g : GL (Fin 2) (ZMod p), ∀ x ∈ G, g * x * g⁻¹ ∈ splitCartanNormalizer p) ∨
    (∃ g : GL (Fin 2) (ZMod p), ∀ x ∈ G, g * x * g⁻¹ ∈ nonSplitCartanNormalizer p d hd) ∨
    Nat.card (G.map Matrix.ProjGenLinGroup.mk) ≤ 60 := by
  by_cases hdvd : p ∣ Nat.card G
  · rcases dickson_case_p_dvd hp3 d hd G hdvd with hSL | hBorel
    · exact Or.inl hSL
    · exact Or.inr (Or.inl hBorel)
  · rcases dickson_case_not_p_dvd hp3 d hd G hdvd with hSC | hNSC | h60
    · exact Or.inr (Or.inr (Or.inl hSC))
    · exact Or.inr (Or.inr (Or.inr (Or.inl hNSC)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h60)))

end DicksonOddPrimeMain

end DicksonClassification

/-! ## Section 3: Prime-Power Lifting (`SL(2, ZMod (p ^ n))`) -/

section PrimePowerLift

section PrimePowerBasic

variable {p : ℕ} [Fact p.Prime]

private lemma zmod_castHom_isLocalHom {d a : ℕ} (hpd : p ∣ d) (hdvd : d ∣ p ^ a) :
    IsLocalHom (ZMod.castHom hdvd (ZMod d)) := ⟨fun x hx ↦ by
  have hx_val : IsUnit (x.val : ZMod d) := by simpa [ZMod.castHom_apply] using hx
  rw [ZMod.isUnit_iff_coprime] at hx_val
  rw [← ZMod.natCast_zmod_val x, ZMod.isUnit_iff_coprime]
  have hp_prime : p.Prime := Fact.out
  have hnot_x : ¬ p ∣ x.val := fun hdx ↦
    hp_prime.not_dvd_one (hx_val ▸ Nat.dvd_gcd hdx hpd)
  exact (hp_prime.coprime_iff_not_dvd.mpr hnot_x).symm.pow_right a⟩

private lemma zmod_castHom_ker_dvd {d m : ℕ} [NeZero m] (hdvd : d ∣ m) {x : ZMod m}
    (hx : ZMod.castHom hdvd (ZMod d) x = 0) :
    d ∣ x.val ∧ ∃ y : ZMod m, x = (d : ZMod m) * y := by
  have hx' : (x.val : ZMod d) = 0 := by
    calc (x.val : ZMod d) = ZMod.castHom hdvd (ZMod d) (x.val : ZMod m) := (map_natCast _ _).symm
      _ = ZMod.castHom hdvd (ZMod d) x := by rw [ZMod.natCast_zmod_val]
      _ = 0 := hx
  have hd_val : d ∣ x.val := (ZMod.natCast_eq_zero_iff x.val d).mp hx'
  obtain ⟨k, hk⟩ := hd_val
  exact ⟨⟨k, hk⟩, (k : ZMod m), by conv_lhs => rw [← ZMod.natCast_zmod_val x, hk, Nat.cast_mul]⟩

private lemma sl2_lie_irreducible (hp3 : 3 ≤ p)
    (V : AddSubgroup (Matrix (Fin 2) (Fin 2) (ZMod p)))
    (hV_tr : ∀ A ∈ V, A.trace = 0)
    (hV_conj : ∀ (g : SL(2, ZMod p)) A, A ∈ V →
      (g : Matrix (Fin 2) (Fin 2) (ZMod p)) * A *
        ((g⁻¹ : SL(2, ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)) ∈ V)
    (hV_ne : V ≠ ⊥) :
    ∀ A : Matrix (Fin 2) (Fin 2) (ZMod p), A.trace = 0 → A ∈ V := by
  have h2_ne := two_ne_zero_zmod (p := p) (by have := hp3; omega)
  have hscale (A : Matrix (Fin 2) (Fin 2) (ZMod p)) (t : ZMod p) (hA : A ∈ V) : t • A ∈ V := by
    rw [show t • A = (t.val : ℕ) • A by ext i j; simp]; exact V.nsmul_mem hA t.val
  let U : SL(2, ZMod p) := Matrix.SpecialLinearGroup.transvection z01 1
  have hU : (U : Matrix (Fin 2) (Fin 2) (ZMod p)) = !![1, 1; 0, 1] := transvection_upper_eq 1
  have hUinv : ((U⁻¹ : SL(2, ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)) = !![1, -1; 0, 1] := by
    rw [show U⁻¹ = Matrix.SpecialLinearGroup.transvection z01 (-1) from
      Matrix.SpecialLinearGroup.transvection_inv _ _]
    exact transvection_upper_eq (-1)
  let S : SL(2, ZMod p) := ((ModularGroup.S : SL(2, ℤ)) : SL(2, ZMod p))
  have hS : (S : Matrix (Fin 2) (Fin 2) (ZMod p)) = !![0, -1; 1, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [S, ModularGroup.S]
  have hSinv : ((S⁻¹ : SL(2, ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)) = !![0, 1; -1, 0] := by
    let S' : SL(2, ZMod p) := ⟨!![0, 1; -1, 0], by simp [Matrix.det_fin_two]⟩
    have hSb : S * S' = 1 := Subtype.ext <| by
      change (S : Matrix (Fin 2) (Fin 2) (ZMod p)) * (S' : Matrix (Fin 2) (Fin 2) (ZMod p)) = 1
      rw [hS]; ext i j; fin_cases i <;> fin_cases j <;> simp [S', Matrix.mul_apply, Fin.sum_univ_two]
    have hSinv_eq : S⁻¹ = S' := mul_left_cancel (a := S) (by rw [mul_inv_cancel, hSb])
    rw [hSinv_eq]
  let E₁₂ : Matrix (Fin 2) (Fin 2) (ZMod p) := !![0, 1; 0, 0]
  let E₂₁ : Matrix (Fin 2) (Fin 2) (ZMod p) := !![0, 0; 1, 0]
  let H₀ : Matrix (Fin 2) (Fin 2) (ZMod p) := !![1, 0; 0, -1]
  have hconjU (M : Matrix (Fin 2) (Fin 2) (ZMod p)) (htr : M.trace = 0) :
      (U : Matrix _ _ _) * M * ((U⁻¹ : SL(2, ZMod p)) : Matrix _ _ _) - M =
        !![M 1 0, -2 * M 0 0 - M 1 0; 0, -M 1 0] := by
    have hd : M 1 1 = -M 0 0 := eq_neg_of_add_eq_zero_right (by simpa [Matrix.trace_fin_two] using htr)
    rw [hU, hUinv]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.vecMul, dotProduct, Matrix.mul_apply, Fin.sum_univ_two, hd]; ring
  have hE12_of_smul (M : Matrix (Fin 2) (Fin 2) (ZMod p)) (c : ZMod p) (hc : c ≠ 0)
      (hMV : M ∈ V) (hME : M = c • E₁₂) : E₁₂ ∈ V := by
    rw [← (inv_smul_eq_iff₀ hc).mpr hME]; exact hscale M _ hMV
  have hE12 : E₁₂ ∈ V := by
    obtain ⟨A, hAV, hAne⟩ : ∃ A ∈ V, A ≠ 0 := by
      by_contra hnone; push Not at hnone; exact hV_ne (eq_bot_iff.mpr fun x hx ↦ hnone x hx)
    have hAtr := hV_tr A hAV
    let B := (U : Matrix _ _ _) * A * ((U⁻¹ : SL(2, ZMod p)) : Matrix _ _ _) - A
    have hBV : B ∈ V := V.sub_mem (hV_conj U A hAV) hAV
    have hB_eq := hconjU A hAtr
    by_cases hc : A 1 0 = 0
    · by_cases ha : A 0 0 = 0
      · have hd : A 1 1 = 0 := by simpa [Matrix.trace_fin_two, ha] using hAtr
        exact hE12_of_smul A (A 0 1) (fun hb0 ↦ hAne (by
          ext i j; fin_cases i <;> fin_cases j <;> simp [ha, hb0, hc, hd])) hAV
          (by ext i j; fin_cases i <;> fin_cases j <;> simp [E₁₂, ha, hc, hd])
      · exact hE12_of_smul B (-2 * A 0 0) (mul_ne_zero (neg_ne_zero.mpr h2_ne) ha) hBV
          (by dsimp only [B]; rw [hB_eq]; ext i j; fin_cases i <;> fin_cases j <;> simp [E₁₂, hc])
    · let C := (U : Matrix _ _ _) * B * ((U⁻¹ : SL(2, ZMod p)) : Matrix _ _ _) - B
      have hCV : C ∈ V := V.sub_mem (hV_conj U B hBV) hBV
      have hB_mat : B = !![A 1 0, -2 * A 0 0 - A 1 0; 0, -A 1 0] := hB_eq
      exact hE12_of_smul C (-2 * A 1 0) (mul_ne_zero (neg_ne_zero.mpr h2_ne) hc) hCV
        (by dsimp only [C]; rw [hconjU B (hV_tr B hBV), hB_mat]; ext i j; fin_cases i <;> fin_cases j <;> simp [E₁₂])
  have hE21 : E₂₁ ∈ V := by
    have hSE : (S : Matrix _ _ _) * E₁₂ * ((S⁻¹ : SL(2, ZMod p)) : Matrix _ _ _) = -E₂₁ := by
      rw [hS, hSinv]; ext i j; fin_cases i <;> fin_cases j <;>
        simp [E₁₂, E₂₁, Matrix.mul_apply, Fin.sum_univ_two]
    have hV_SE : -((S : Matrix _ _ _) * E₁₂ * ((S⁻¹ : SL(2, ZMod p)) : Matrix _ _ _)) ∈ V :=
      V.neg_mem (hV_conj S E₁₂ hE12)
    rwa [hSE, neg_neg] at hV_SE
  have hH0 : H₀ ∈ V := by
    have hUE := hconjU E₂₁ (by simp [E₂₁, Matrix.trace_fin_two])
    have hsum : H₀ = ((U : Matrix _ _ _) * E₂₁ * ((U⁻¹ : SL(2, ZMod p)) : Matrix _ _ _) - E₂₁) + E₁₂ := by
      rw [hUE]; ext i j; fin_cases i <;> fin_cases j <;> simp [H₀, E₁₂, E₂₁]
    exact hsum ▸ V.add_mem (V.sub_mem (hV_conj U E₂₁ hE21) hE21) hE12
  intro A hAtr
  have hd : A 1 1 = -A 0 0 := eq_neg_of_add_eq_zero_right (by simpa [Matrix.trace_fin_two] using hAtr)
  rw [show A = A 0 0 • H₀ + A 0 1 • E₁₂ + A 1 0 • E₂₁ by
    ext i j; fin_cases i <;> fin_cases j <;> simp [H₀, E₁₂, E₂₁, hd]]
  exact V.add_mem (V.add_mem (hscale H₀ _ hH0) (hscale E₁₂ _ hE12)) (hscale E₂₁ _ hE21)

private lemma sum_range_zmod_eq_zero (hp3 : 3 ≤ p) :
    ∑ j ∈ Finset.range p, (j : ZMod p) = 0 := by
  have h2sum : ∀ n : ℕ, 2 * ∑ j ∈ Finset.range n, j = n * (n - 1) := by
    intro n; induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; rcases n with _ | n' <;> simp; ring
  have hc := congrArg (Nat.cast : ℕ → ZMod p) (h2sum p)
  push_cast at hc; rw [ZMod.natCast_self, zero_mul] at hc
  exact mul_left_cancel₀ (two_ne_zero_zmod (p := p) (by have := hp3; omega)) (by simpa using hc)

end PrimePowerBasic

section PrimeGeFive

variable {p : ℕ} [Fact p.Prime]

private lemma sum_sq_range_zmod_eq_zero (hp5 : 5 ≤ p) :
    ∑ j ∈ Finset.range p, (j : ZMod p) ^ 2 = 0 := by
  have h6sum : ∀ n : ℕ, 6 * ∑ j ∈ Finset.range (n + 1), j ^ 2 = n * (n + 1) * (2 * n + 1) := by
    intro n; induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; ring
  have hc := congrArg (Nat.cast : ℕ → ZMod p) (h6sum (p - 1))
  rw [Nat.sub_add_cancel (by omega : 1 ≤ p)] at hc
  push_cast at hc; rw [ZMod.natCast_self, mul_zero, zero_mul] at hc
  have h6z : (6 : ZMod p) ≠ 0 := fun h0 ↦ by
    rcases (Fact.out : p.Prime).dvd_mul.mp (show p ∣ 2 * 3 from (ZMod.natCast_eq_zero_iff 6 p).mp h0) with h2 | h3
    · exact absurd (Nat.le_of_dvd (by norm_num) h2) (by omega)
    · exact absurd (Nat.le_of_dvd (by norm_num) h3) (by omega)
  exact mul_left_cancel₀ h6z (by simpa using hc)

private lemma pow_p_lift_upper_transvection (hp5 : 5 ≤ p) (g : SL(2, ZMod (p ^ 2)))
    (hg : Matrix.SpecialLinearGroup.map (ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)) g =
      Matrix.SpecialLinearGroup.transvection z01 1) :
    g ^ p = Matrix.SpecialLinearGroup.transvection z01 (p : ZMod (p ^ 2)) := by
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 (by omega)⟩
  let R := ZMod (p ^ 2)
  let U : Matrix (Fin 2) (Fin 2) R := !![1, 1; 0, 1]
  have hp_sq : (p : R) * p = 0 := by rw [← Nat.cast_mul, ← pow_two, ZMod.natCast_self]
  let φ := ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)
  have hdiff (i j : Fin 2) : φ ((g : Matrix (Fin 2) (Fin 2) R) i j - U i j) = 0 := by
    have h1 := congrFun (congrFun (congrArg
      (fun x : SL(2, ZMod p) ↦ (x : Matrix (Fin 2) (Fin 2) (ZMod p))) hg) i) j
    rw [sl_coe_map _ _, Matrix.map_apply, transvection_upper_eq] at h1
    have hU_map : φ (U i j) = (!![(1 : ZMod p), 1; 0, 1] : Matrix (Fin 2) (Fin 2) (ZMod p)) i j := by
      fin_cases i <;> fin_cases j <;> simp [U]
    rw [map_sub, h1, hU_map, sub_self]
  choose X hX using fun i j ↦ (zmod_castHom_ker_dvd (dvd_pow_self p (by omega)) (hdiff i j)).2
  let XM : Matrix (Fin 2) (Fin 2) R := Matrix.of X
  have hg_eq : (g : Matrix (Fin 2) (Fin 2) R) = U + (p : R) • XM := by
    ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, XM, Matrix.of_apply]
    linear_combination hX i j
  have hpow_exp (k : ℕ) : (U + (p : R) • XM) ^ k =
      U ^ k + (p : R) • ∑ j ∈ Finset.range k, U ^ j * XM * U ^ (k - 1 - j) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have h_last : ((p : R) • ∑ j ∈ Finset.range k, U ^ j * XM * U ^ (k - 1 - j)) * ((p : R) • XM) = 0 := by
        rw [smul_mul_assoc, mul_smul_comm, smul_smul, hp_sq, zero_smul]
      rw [pow_succ, ih, mul_add, add_mul, add_mul, h_last, add_zero, Finset.sum_range_succ]
      have hsum : (p : R) • (∑ j ∈ Finset.range k, U ^ j * XM * U ^ (k - 1 - j)) * U =
          (p : R) • ∑ j ∈ Finset.range k, U ^ j * XM * U ^ (k + 1 - 1 - j) := by
        rw [smul_mul_assoc, Finset.sum_mul]; congr 1
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjk : j < k := Finset.mem_range.mp hj
        rw [mul_assoc, ← pow_succ]; congr 2; omega
      rw [← pow_succ, hsum, show U ^ k * ((p : R) • XM) =
        (p : R) • (U ^ k * XM * U ^ (k + 1 - 1 - k)) by simp, add_assoc, ← smul_add]
  have hUpow (k : ℕ) : U ^ k = !![1, (k : R); 0, 1] := by
    induction k with
    | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
    | succ k ih =>
      rw [pow_succ, ih]; ext i j; fin_cases i <;> fin_cases j <;>
        simp [U, Matrix.mul_apply, Fin.sum_univ_two, Nat.cast_add]; ring
  have hsum_zero : (p : R) • ∑ j ∈ Finset.range p, U ^ j * XM * U ^ (p - 1 - j) = 0 := by
    have hdiv_sum (i k : Fin 2) :
        φ ((∑ j ∈ Finset.range p, U ^ j * XM * U ^ (p - 1 - j)) i k) = 0 := by
      simp only [Matrix.sum_apply, map_sum]
      have hs0 := sum_range_zmod_eq_zero (p := p) (by omega)
      have hs2 := sum_sq_range_zmod_eq_zero hp5
      have hs1_const : (∑ _j ∈ Finset.range p, (1 : ZMod p)) = 0 := by simp
      have hterm (j : ℕ) (hj : j ∈ Finset.range p) :
          φ ((U ^ j * XM * U ^ (p - 1 - j)) i k) =
            ((!![1, (j : ZMod p); 0, 1] : Matrix (Fin 2) (Fin 2) (ZMod p)) * XM.map φ *
              !![1, -(1 : ZMod p) - (j : ZMod p); 0, 1]) i k := by
        rw [hUpow j, hUpow (p - 1 - j)]
        have hjk : j < p := Finset.mem_range.mp hj
        have hcast_l : φ ((p - 1 - j : ℕ) : R) = -(1 : ZMod p) - (j : ZMod p) := by
          have hz := congrArg (Nat.cast : ℕ → ZMod p) (by omega : (p - 1 - j : ℕ) + 1 + j = p)
          push_cast at hz; rw [ZMod.natCast_self] at hz
          rw [map_natCast]; linear_combination hz
        fin_cases i <;> fin_cases k <;>
          simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, hcast_l]
      rw [Finset.sum_congr rfl hterm]
      set a := φ (XM 0 0); set b := φ (XM 0 1); set c := φ (XM 1 0); set e := φ (XM 1 1)
      fin_cases i <;> fin_cases k <;>
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.map_apply]
      · calc ∑ x ∈ Finset.range p, ((1 * a + (x : ZMod p) * c) * 1 + (1 * b + (x : ZMod p) * e) * 0)
            = a * ∑ _x ∈ Finset.range p, (1 : ZMod p) + c * ∑ x ∈ Finset.range p, (x : ZMod p) := by
              simp only [one_mul, mul_one, mul_zero, add_zero, Finset.sum_add_distrib, Finset.mul_sum]
              congr 1; exact Finset.sum_congr rfl fun x _ ↦ mul_comm _ _
          _ = 0 := by rw [hs1_const, hs0]; ring
      · calc ∑ x ∈ Finset.range p, ((1 * a + (x : ZMod p) * c) * (-1 - (x : ZMod p)) +
                (1 * b + (x : ZMod p) * e) * 1)
            = (b - a) * (∑ _x ∈ Finset.range p, (1 : ZMod p)) +
                (e - a - c) * (∑ x ∈ Finset.range p, (x : ZMod p)) -
                c * (∑ x ∈ Finset.range p, (x : ZMod p) ^ 2) := by
              simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun x _ ↦ by ring
          _ = 0 := by rw [hs1_const, hs0, hs2]; ring
      · simp [Finset.sum_const]
      · calc ∑ x ∈ Finset.range p, ((0 * a + 1 * c) * (-1 - (x : ZMod p)) + (0 * b + 1 * e) * 1)
            = (e - c) * (∑ _x ∈ Finset.range p, (1 : ZMod p)) - c * (∑ x ∈ Finset.range p, (x : ZMod p)) := by
              simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl fun x _ ↦ by ring
          _ = 0 := by rw [hs1_const, hs0]; ring
    ext i j
    obtain ⟨y, hy⟩ := (zmod_castHom_ker_dvd (dvd_pow_self p (by omega)) (hdiv_sum i j)).2
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply, hy, ← mul_assoc, hp_sq, zero_mul]
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_pow, hg_eq, hpow_exp p, hsum_zero, add_zero, hUpow p, transvection_upper_eq]

private lemma pow_p_lift_congruence_kernel (hp5 : 5 ≤ p) {m : ℕ} (hm : 2 ≤ m)
    (g : SL(2, ZMod (p ^ (m + 1))))
    (hg : Matrix.SpecialLinearGroup.map
        (ZMod.castHom (Nat.pow_dvd_pow p (Nat.le_succ m)) (ZMod (p ^ m))) g =
      Matrix.SpecialLinearGroup.transvection z01 ((p ^ (m - 1) : ℕ) : ZMod (p ^ m))) :
    g ^ p = Matrix.SpecialLinearGroup.transvection z01 ((p ^ m : ℕ) : ZMod (p ^ (m + 1))) := by
  let R := ZMod (p ^ (m + 1))
  let φ := ZMod.castHom (Nat.pow_dvd_pow p (Nat.le_succ m)) (ZMod (p ^ m))
  let E₁₂ : Matrix (Fin 2) (Fin 2) R := !![0, 1; 0, 0]
  let T : Matrix (Fin 2) (Fin 2) R := 1 + (p ^ (m - 1) : R) • E₁₂
  have hdiff (i j : Fin 2) : φ ((g : Matrix (Fin 2) (Fin 2) R) i j - T i j) = 0 := by
    have h1 := congrFun (congrFun (congrArg
      (fun x : SL(2, ZMod (p ^ m)) ↦ (x : Matrix (Fin 2) (Fin 2) (ZMod (p ^ m)))) hg) i) j
    rw [sl_coe_map _ _, Matrix.map_apply, transvection_upper_eq] at h1
    have hT_map : φ (T i j) = !![(1 : ZMod (p ^ m)), ((p ^ (m - 1) : ℕ) : ZMod (p ^ m)); 0, 1] i j := by
      fin_cases i <;> fin_cases j <;> simp [T, E₁₂, map_natCast]
    rw [map_sub, h1, hT_map, sub_self]
  choose Y hY using fun i j ↦ (zmod_castHom_ker_dvd (Nat.pow_dvd_pow p (Nat.le_succ m)) (hdiff i j)).2
  let YM : Matrix (Fin 2) (Fin 2) R := Matrix.of Y
  let N : Matrix (Fin 2) (Fin 2) R := (p ^ (m - 1) : R) • (E₁₂ + (p : R) • YM)
  have hg_eq : (g : Matrix (Fin 2) (Fin 2) R) = 1 + N := by
    ext i j
    have hm_eq : (p : R) ^ (m - 1) * p = (p : R) ^ m := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    simp only [Matrix.add_apply, Matrix.one_apply, N, Matrix.smul_apply, smul_eq_mul,
      YM, Matrix.of_apply, mul_add, ← mul_assoc, hm_eq]
    have hTij : T i j = (if i = j then 1 else 0) + (p : R) ^ (m - 1) * E₁₂ i j := by
      simp [T, Matrix.one_apply]
    have hy' : (g : Matrix (Fin 2) (Fin 2) R) i j - T i j = (p : R) ^ m * Y i j := by
      simpa [Nat.cast_pow] using hY i j
    linear_combination hy' + hTij
  have hbinom : (1 + N) ^ p = ∑ k ∈ Finset.range (p + 1), (p.choose k) • N ^ k := by
    rw [add_comm 1 N, (Commute.one_right N).add_pow p]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [one_pow, mul_one, show ((p.choose k : ℕ) : Matrix (Fin 2) (Fin 2) R) =
      (p.choose k) • (1 : Matrix (Fin 2) (Fin 2) R) by rw [nsmul_eq_mul, mul_one], mul_smul_comm, mul_one]
  have hk_zero : ∀ k ∈ Finset.range (p + 1), k ≠ 0 → k ≠ 1 → (p.choose k : ℕ) • N ^ k = 0 := by
    intro k hk hk0 hk1
    have hkp : k ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hk2 : 2 ≤ k := by omega
    rw [show N ^ k = ((p ^ (k * (m - 1)) : ℕ) : R) • (E₁₂ + (p : R) • YM) ^ k by
      simp only [N, smul_pow, ← pow_mul, mul_comm (m - 1) k, Nat.cast_pow],
      ← Nat.cast_smul_eq_nsmul R, smul_smul]
    suffices h : (p.choose k : R) * (p : R) ^ (k * (m - 1)) = 0 by ext i j; simp [h]
    rcases eq_or_lt_of_le hkp with hkp_eq | hklt
    · rw [hkp_eq, Nat.choose_self, Nat.cast_one, one_mul, ← Nat.cast_pow]
      have : m + 1 ≤ p * (m - 1) := by have := Nat.mul_le_mul_right (m - 1) hp5; omega
      exact (ZMod.natCast_eq_zero_iff _ (p ^ (m + 1))).mpr (Nat.pow_dvd_pow p this)
    · obtain ⟨c, hc⟩ := Nat.Prime.dvd_choose_self (Fact.out : p.Prime) hk0 hklt
      have : m + 1 ≤ k * (m - 1) + 1 := by have := Nat.mul_le_mul_right (m - 1) hk2; omega
      have hpow0 : (p : R) ^ (k * (m - 1) + 1) = 0 := by
        rw [← Nat.cast_pow]; exact (ZMod.natCast_eq_zero_iff _ (p ^ (m + 1))).mpr (Nat.pow_dvd_pow p this)
      rw [hc, Nat.cast_mul, mul_comm (p : R) (c : R), mul_assoc, ← pow_succ', hpow0, mul_zero]
  have hsum_terms : (∑ k ∈ Finset.range (p + 1), (p.choose k) • N ^ k) = 1 + (p : R) • N := by
    have hp1 : 1 ∈ Finset.range (p + 1) := Finset.mem_range.mpr (by omega)
    have hp0 : 0 ∈ Finset.range (p + 1) := Finset.mem_range.mpr (by omega)
    rw [← Finset.add_sum_erase _ _ hp0,
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨by omega, hp1⟩),
      Finset.sum_eq_zero (fun x hx ↦ by
        have hx' := Finset.mem_erase.mp hx; have hx'' := Finset.mem_erase.mp hx'.2
        exact hk_zero x hx''.2 hx''.1 hx'.1),
      add_zero, Nat.choose_zero_right, one_smul, pow_zero, Nat.choose_one_right, pow_one, Nat.cast_smul_eq_nsmul]
  have hpN_eq : (p : R) • N = (p ^ m : R) • E₁₂ := by
    have hm1 : (p : R) * (p : R) ^ (m - 1) = (p : R) ^ m := by
      rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (by omega)]
    have hm2 : (p : R) * ((p : R) ^ (m - 1) * (p : R)) = 0 := by
      rw [← mul_assoc, hm1, ← pow_succ, ← Nat.cast_pow, ZMod.natCast_self]
    ext i j; simp only [N, Matrix.smul_apply, smul_eq_mul, Matrix.add_apply]
    linear_combination E₁₂ i j * hm1 + YM i j * hm2
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_pow, hg_eq, hbinom, hsum_terms, hpN_eq, transvection_upper_eq]
  ext i j; fin_cases i <;> fin_cases j <;> simp [E₁₂]

private noncomputable def sl2LogKer {m : ℕ} (A : SL(2, ZMod (p ^ (m + 1)))) :
    Matrix (Fin 2) (Fin 2) (ZMod p) :=
  Matrix.of fun i j ↦
    ((((A : Matrix _ _ (ZMod (p ^ (m + 1)))) i j -
      (1 : Matrix _ _ (ZMod (p ^ (m + 1)))) i j).val / p ^ m : ℕ) : ZMod p)

private lemma sl2LogKer_eq {m : ℕ} {A : SL(2, ZMod (p ^ (m + 1)))}
    (hA : A ∈ (Matrix.SpecialLinearGroup.map
      (ZMod.castHom (Nat.pow_dvd_pow p (Nat.le_succ m)) (ZMod (p ^ m)))).ker) (i j : Fin 2) :
    (A : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (m + 1)))) i j =
      (1 : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (m + 1)))) i j +
        (p ^ m : ZMod (p ^ (m + 1))) * ((sl2LogKer A i j).val : ZMod (p ^ (m + 1))) := by
  let R := ZMod (p ^ (m + 1))
  let φ := ZMod.castHom (Nat.pow_dvd_pow p (Nat.le_succ m)) (ZMod (p ^ m))
  have h1 := congrFun (congrFun (congrArg
    (fun x : SL(2, ZMod (p ^ m)) ↦ (x : Matrix (Fin 2) (Fin 2) (ZMod (p ^ m)))) hA) i) j
  rw [sl_coe_map _ _, Matrix.map_apply, Matrix.SpecialLinearGroup.coe_one] at h1
  have hsub : φ ((A : Matrix (Fin 2) (Fin 2) R) i j - (1 : Matrix (Fin 2) (Fin 2) R) i j) = 0 := by
    rw [map_sub, h1, show φ ((1 : Matrix (Fin 2) (Fin 2) R) i j) =
      (1 : Matrix (Fin 2) (Fin 2) (ZMod (p ^ m))) i j by
        simp only [Matrix.one_apply]; split_ifs <;> simp only [map_one, map_zero], sub_self]
  have hd := (zmod_castHom_ker_dvd (Nat.pow_dvd_pow p (Nat.le_succ m)) hsub).1
  let q := ((A : Matrix _ _ R) i j - (1 : Matrix _ _ R) i j).val / p ^ m
  have hq_lt : q < p := by
    rw [Nat.div_lt_iff_lt_mul (pow_pos (Fact.out : p.Prime).pos m), ← pow_succ']
    exact ZMod.val_lt _
  have hlog_val : (sl2LogKer A i j).val = q := by
    change ((q : ℕ) : ZMod p).val = q; rw [ZMod.val_natCast, Nat.mod_eq_of_lt hq_lt]
  rw [hlog_val]
  have hz := congrArg (Nat.cast : ℕ → R) (Nat.mul_div_cancel' hd).symm
  rw [ZMod.natCast_zmod_val, Nat.cast_mul, Nat.cast_pow] at hz
  linear_combination hz

private lemma sl2LogKer_tr {m : ℕ} (hm : 1 ≤ m) {A : SL(2, ZMod (p ^ (m + 1)))}
    (hA : A ∈ (Matrix.SpecialLinearGroup.map
      (ZMod.castHom (Nat.pow_dvd_pow p (Nat.le_succ m)) (ZMod (p ^ m)))).ker) :
    (sl2LogKer A).trace = 0 := by
  let R := ZMod (p ^ (m + 1))
  have h00 := sl2LogKer_eq hA 0 0; have h11 := sl2LogKer_eq hA 1 1
  have h01 := sl2LogKer_eq hA 0 1; have h10 := sl2LogKer_eq hA 1 0
  simp only [Matrix.one_apply_eq, Matrix.one_apply_ne z01, Matrix.one_apply_ne z10, zero_add] at h00 h11 h01 h10
  have hp2m : (p : R) ^ m * (p : R) ^ m = 0 := by
    rw [← pow_add, ← Nat.cast_pow]
    exact (ZMod.natCast_eq_zero_iff (p ^ (m + m)) (p ^ (m + 1))).mpr (Nat.pow_dvd_pow p (by omega))
  have hm1 : (1 + (p : R) ^ m * ((sl2LogKer A 0 0).val : R)) *
        (1 + (p : R) ^ m * ((sl2LogKer A 1 1).val : R)) -
      ((p : R) ^ m * ((sl2LogKer A 0 1).val : R)) *
        ((p : R) ^ m * ((sl2LogKer A 1 0).val : R)) = 1 := by
    rw [← h00, ← h11, ← h01, ← h10, ← Matrix.det_fin_two]; exact A.prop
  have hdet_exp : (p : R) ^ m * (((sl2LogKer A 0 0).val : R) + ((sl2LogKer A 1 1).val : R)) = 0 := by
    calc (p : R) ^ m * (((sl2LogKer A 0 0).val : R) + ((sl2LogKer A 1 1).val : R))
        = (1 + (p : R) ^ m * ((sl2LogKer A 0 0).val : R)) *
            (1 + (p : R) ^ m * ((sl2LogKer A 1 1).val : R)) -
            ((p : R) ^ m * ((sl2LogKer A 0 1).val : R)) *
            ((p : R) ^ m * ((sl2LogKer A 1 0).val : R)) - 1 -
            ((p : R) ^ m * (p : R) ^ m) * (((sl2LogKer A 0 0).val : R) * ((sl2LogKer A 1 1).val : R) -
              ((sl2LogKer A 0 1).val : R) * ((sl2LogKer A 1 0).val : R)) := by ring
      _ = 0 := by rw [hm1, hp2m]; ring
  have hsum_val : p ^ (m + 1) ∣ p ^ m * ((sl2LogKer A 0 0).val + (sl2LogKer A 1 1).val) :=
    (ZMod.natCast_eq_zero_iff _ _).mp (by push_cast; exact hdet_exp)
  have hp_dvd_sum : p ∣ (sl2LogKer A 0 0).val + (sl2LogKer A 1 1).val := by
    rw [pow_succ'] at hsum_val
    exact Nat.dvd_of_mul_dvd_mul_left (pow_pos (Fact.out : p.Prime).pos m) (by simpa [mul_comm] using hsum_val)
  rw [show (sl2LogKer A).trace = (((sl2LogKer A 0 0).val + (sl2LogKer A 1 1).val : ℕ) : ZMod p) by
    simp [Matrix.trace_fin_two]]
  exact (ZMod.natCast_eq_zero_iff _ p).mpr hp_dvd_sum

private lemma sl2LogKer_zmod_eq_of_pm {m : ℕ} {x y : ℤ}
    (h : ((p ^ m : ℕ) : ZMod (p ^ (m + 1))) * (x : ZMod (p ^ (m + 1))) =
      ((p ^ m : ℕ) : ZMod (p ^ (m + 1))) * (y : ZMod (p ^ (m + 1)))) :
    (x : ZMod p) = (y : ZMod p) := by
  have hz : ((p ^ m : ℤ) * (x - y) : ℤ) ≡ 0 [ZMOD ((p ^ (m + 1) : ℕ) : ℤ)] := by
    rw [Int.modEq_zero_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast; rw [mul_sub, sub_eq_zero]; simpa using h
  rw [Int.modEq_zero_iff_dvd, Int.natCast_pow, pow_succ] at hz
  have hdvd := Int.dvd_of_mul_dvd_mul_left (pow_pos (Int.natCast_pos.mpr (Fact.out : p.Prime).pos) m).ne' hz
  rw [← sub_eq_zero, ← (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd]; push_cast; rfl

private lemma sl2LogKer_mul {m : ℕ} (hm : 1 ≤ m) {A B : SL(2, ZMod (p ^ (m + 1)))}
    (hA : A ∈ (Matrix.SpecialLinearGroup.map
      (ZMod.castHom (Nat.pow_dvd_pow p (Nat.le_succ m)) (ZMod (p ^ m)))).ker)
    (hB : B ∈ (Matrix.SpecialLinearGroup.map
      (ZMod.castHom (Nat.pow_dvd_pow p (Nat.le_succ m)) (ZMod (p ^ m)))).ker) :
    sl2LogKer (A * B) = sl2LogKer A + sl2LogKer B := by
  let R := ZMod (p ^ (m + 1))
  have hp2m : (p : R) ^ m * (p : R) ^ m = 0 := by
    rw [← pow_add, ← Nat.cast_pow]
    exact (ZMod.natCast_eq_zero_iff (p ^ (m + m)) (p ^ (m + 1))).mpr (Nat.pow_dvd_pow p (by omega))
  ext i j
  have hAB := sl2LogKer_eq ((Matrix.SpecialLinearGroup.map _).ker.mul_mem hA hB) i j
  let MA : Matrix (Fin 2) (Fin 2) R := Matrix.of fun a b ↦ ((sl2LogKer A a b).val : R)
  let MB : Matrix (Fin 2) (Fin 2) R := Matrix.of fun a b ↦ ((sl2LogKer B a b).val : R)
  have hAe : (A : Matrix (Fin 2) (Fin 2) R) = 1 + (p : R) ^ m • MA := by
    ext a b; simp [MA, sl2LogKer_eq hA a b]
  have hBe : (B : Matrix (Fin 2) (Fin 2) R) = 1 + (p : R) ^ m • MB := by
    ext a b; simp [MB, sl2LogKer_eq hB a b]
  have hmul_entry : ((A * B : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) i j =
      (1 : Matrix (Fin 2) (Fin 2) R) i j +
        (p : R) ^ m * (((sl2LogKer A i j).val : R) + ((sl2LogKer B i j).val : R)) := by
    have hprod : ((A * B : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) = 1 + (p : R) ^ m • (MA + MB) := by
      rw [Matrix.SpecialLinearGroup.coe_mul, hAe, hBe]
      calc (1 + (p : R) ^ m • MA) * (1 + (p : R) ^ m • MB)
          = 1 + (p : R) ^ m • MB + ((p : R) ^ m • MA + ((p : R) ^ m * (p : R) ^ m) • (MA * MB)) := by
            rw [add_mul, mul_add, mul_add, one_mul, mul_one, one_mul, smul_mul_assoc, mul_smul_comm, smul_smul]
        _ = 1 + (p : R) ^ m • (MA + MB) := by
            rw [hp2m, zero_smul, add_zero, smul_add, add_comm ((p : R) ^ m • MA) ((p : R) ^ m • MB), add_assoc]
    rw [hprod]; simp [MA, MB, mul_add]
  have hpm_diff := (add_left_cancel (hmul_entry.symm.trans hAB)).symm
  simpa [ZMod.natCast_zmod_val] using sl2LogKer_zmod_eq_of_pm (p := p) (m := m)
    (x := (sl2LogKer (A * B) i j).val) (y := (sl2LogKer A i j).val + (sl2LogKer B i j).val)
    (by simpa [Nat.cast_pow, Nat.cast_add] using hpm_diff)

private lemma sl2_zmod_prime_pow_step (hp5 : 5 ≤ p) {m : ℕ} (hm : 1 ≤ m)
    (H : Subgroup (SL(2, ZMod (p ^ (m + 1)))))
    (hsurj_m : H.map (Matrix.SpecialLinearGroup.map
      (ZMod.castHom (Nat.pow_dvd_pow p (Nat.le_succ m)) (ZMod (p ^ m)))) = ⊤) :
    H = ⊤ := by
  let R := ZMod (p ^ (m + 1))
  let red : SL(2, R) →* SL(2, ZMod (p ^ m)) :=
    Matrix.SpecialLinearGroup.map (ZMod.castHom (Nat.pow_dvd_pow p (Nat.le_succ m)) (ZMod (p ^ m)))
  let red_p : SL(2, R) →* SL(2, ZMod p) :=
    Matrix.SpecialLinearGroup.map (ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p))
  have : IsLocalHom (ZMod.castHom (Nat.pow_dvd_pow p (Nat.le_succ m)) (ZMod (p ^ m))) :=
    zmod_castHom_isLocalHom (dvd_pow_self p (by omega)) (Nat.pow_dvd_pow p (Nat.le_succ m))
  have : IsLocalHom (ZMod.castHom (dvd_pow_self p (by omega : m + 1 ≠ 0)) (ZMod p)) :=
    zmod_castHom_isLocalHom dvd_rfl (dvd_pow_self p (by omega))
  have hloc_m : IsLocalHom (ZMod.castHom (dvd_pow_self p (by omega : m ≠ 0)) (ZMod p)) :=
    zmod_castHom_isLocalHom dvd_rfl (dvd_pow_self p (by omega))
  have hsurj_p : H.map red_p = ⊤ := eq_top_iff.mpr fun A _ ↦ by
    obtain ⟨A', hA'⟩ := Matrix.SpecialLinearGroup.map_surjective (n := Fin 2)
      (ZMod.castHom (dvd_pow_self p (by omega : m ≠ 0)) (ZMod p)) (ZMod.castHom_surjective _) A
    obtain ⟨g, hgH, hgrep⟩ := hsurj_m ▸ Subgroup.mem_top A'
    refine ⟨g, hgH, ?_⟩
    rw [← hA', ← hgrep]; ext i j
    simp only [red_p, sl_coe_map, Matrix.map_apply]
    rw [← ZMod.natCast_zmod_val ((g : Matrix (Fin 2) (Fin 2) R) i j), map_natCast, map_natCast, map_natCast]
  have hT_mem : Matrix.SpecialLinearGroup.transvection z01 ((p ^ m : ℕ) : R) ∈ H := by
    rcases Nat.eq_or_lt_of_le hm with rfl | hm2
    · obtain ⟨g, hgH, hgrep⟩ := hsurj_p ▸ Subgroup.mem_top (Matrix.SpecialLinearGroup.transvection z01 (1 : ZMod p))
      rw [show (p ^ 1 : ℕ) = p from pow_one p,
        ← pow_p_lift_upper_transvection hp5 g (by simpa [red_p] using hgrep)]
      exact H.pow_mem hgH p
    · obtain ⟨g, hgH, hgrep⟩ := hsurj_m ▸ Subgroup.mem_top
        (Matrix.SpecialLinearGroup.transvection z01 ((p ^ (m - 1) : ℕ) : ZMod (p ^ m)))
      exact (pow_p_lift_congruence_kernel hp5 hm2 g hgrep) ▸ H.pow_mem hgH p
  have hlog_inj {A B : SL(2, R)} (hA : A ∈ red.ker) (hB : B ∈ red.ker) (hlog : sl2LogKer A = sl2LogKer B) :
      A = B := by
    apply Subtype.ext; ext i j; rw [sl2LogKer_eq hA i j, sl2LogKer_eq hB i j, hlog]
  let V : AddSubgroup (Matrix (Fin 2) (Fin 2) (ZMod p)) :=
    { carrier := { M | ∃ A ∈ H, A ∈ red.ker ∧ sl2LogKer A = M }
      zero_mem' := ⟨1, H.one_mem, red.ker.one_mem, by ext i j; simp [sl2LogKer]⟩
      add_mem' := by
        rintro _ _ ⟨A, hAH, hAk, rfl⟩ ⟨B, hBH, hBk, rfl⟩
        exact ⟨A * B, H.mul_mem hAH hBH, red.ker.mul_mem hAk hBk, sl2LogKer_mul hm hAk hBk⟩
      neg_mem' := by
        rintro _ ⟨A, hAH, hAk, rfl⟩
        refine ⟨A⁻¹, H.inv_mem hAH, red.ker.inv_mem hAk, ?_⟩
        have hadd := sl2LogKer_mul hm hAk (red.ker.inv_mem hAk)
        rw [mul_inv_cancel, show sl2LogKer (1 : SL(2, R)) = 0 by ext i j; simp [sl2LogKer]] at hadd
        exact eq_neg_of_add_eq_zero_right hadd.symm }
  have hV_tr : ∀ M ∈ V, M.trace = 0 := by rintro _ ⟨A, _, hAk, rfl⟩; exact sl2LogKer_tr hm hAk
  have hV_conj : ∀ (g : SL(2, ZMod p)) M, M ∈ V →
      (g : Matrix _ _ (ZMod p)) * M * ((g⁻¹ : SL(2, ZMod p)) : Matrix _ _ (ZMod p)) ∈ V := by
    rintro g _ ⟨A, hAH, hAk, rfl⟩
    obtain ⟨gR, hgRH, hgRp⟩ := hsurj_p ▸ Subgroup.mem_top g
    have hconj_H : gR * A * gR⁻¹ ∈ H := H.mul_mem (H.mul_mem hgRH hAH) (H.inv_mem hgRH)
    have hconj_k : gR * A * gR⁻¹ ∈ red.ker := by
      simp only [MonoidHom.mem_ker, map_mul, map_inv, MonoidHom.mem_ker.mp hAk, mul_one, mul_inv_cancel]
    refine ⟨gR * A * gR⁻¹, hconj_H, hconj_k, ?_⟩
    let Mlog : Matrix (Fin 2) (Fin 2) R := Matrix.of (fun i j ↦ ((sl2LogKer A i j).val : R))
    have hinvR : (gR : Matrix (Fin 2) (Fin 2) R) * ((gR⁻¹ : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) = 1 := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
    have hA_eq : (A : Matrix (Fin 2) (Fin 2) R) = 1 + (p : R) ^ m • Mlog := by
      ext i j; simp [Mlog, sl2LogKer_eq hAk i j]
    have hconj_eq : ((gR * A * gR⁻¹ : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) =
        1 + (p : R) ^ m • ((gR : Matrix (Fin 2) (Fin 2) R) * Mlog * ((gR⁻¹ : SL(2, R)) : Matrix (Fin 2) (Fin 2) R)) := by
      rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, hA_eq,
        mul_add, mul_one, add_mul, Matrix.mul_smul, Matrix.smul_mul, hinvR]
    ext i j
    let φp := ZMod.castHom (dvd_pow_self p (by omega : m + 1 ≠ 0)) (ZMod p)
    have hp_diff : (p : R) ^ m * ((sl2LogKer (gR * A * gR⁻¹) i j).val : R) =
        (p : R) ^ m * (((gR : Matrix (Fin 2) (Fin 2) R) * Mlog *
          ((gR⁻¹ : SL(2, R)) : Matrix (Fin 2) (Fin 2) R)) i j) := by
      have hc := congrFun (congrFun hconj_eq i) j
      have hc2 := sl2LogKer_eq hconj_k i j
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hc hc2
      exact add_left_cancel (hc2.symm.trans hc)
    have hzmod := sl2LogKer_zmod_eq_of_pm (p := p) (m := m)
      (x := (sl2LogKer (gR * A * gR⁻¹) i j).val)
      (y := (((gR : Matrix (Fin 2) (Fin 2) R) * Mlog *
        ((gR⁻¹ : SL(2, R)) : Matrix (Fin 2) (Fin 2) R)) i j).val)
      (by simpa [Nat.cast_pow, ZMod.natCast_zmod_val] using hp_diff)
    have hlhs : φp (((gR : Matrix (Fin 2) (Fin 2) R) * Mlog *
        ((gR⁻¹ : SL(2, R)) : Matrix (Fin 2) (Fin 2) R)) i j) =
        ((g : Matrix (Fin 2) (Fin 2) (ZMod p)) * sl2LogKer A *
          ((g⁻¹ : SL(2, ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p))) i j := by
      have hphi_gR (a b) : φp ((gR : Matrix (Fin 2) (Fin 2) R) a b) = (g : Matrix _ _ (ZMod p)) a b := by
        rw [← hgRp]; rfl
      have hphi_gRinv (a b) : φp (((gR⁻¹ : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) a b) =
          ((g⁻¹ : SL(2, ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)) a b := by
        rw [← hgRp, ← map_inv red_p gR]; rfl
      have hphi_val (a b) : φp (Mlog a b) = sl2LogKer A a b := by simp [Mlog]
      simp only [Matrix.mul_apply, Fin.sum_univ_two, map_add, map_mul, hphi_gR, hphi_gRinv, hphi_val]
    simp only [Int.cast_natCast, ZMod.natCast_zmod_val] at hzmod
    rw [hzmod, ← hlhs]; simp [φp, ZMod.castHom_apply]
  have hV_ne : V ≠ ⊥ := by
    have hTk : Matrix.SpecialLinearGroup.transvection z01 ((p ^ m : ℕ) : R) ∈ red.ker := by
      rw [MonoidHom.mem_ker]; apply Subtype.ext
      rw [sl_coe_map _ _, transvection_upper_eq, Matrix.SpecialLinearGroup.coe_one]
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.map_apply, map_natCast]
      rw [← Nat.cast_pow, ZMod.natCast_self]
    have hlogT : sl2LogKer (Matrix.SpecialLinearGroup.transvection z01 ((p ^ m : ℕ) : R)) = !![0, 1; 0, 0] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [sl2LogKer, transvection_upper_eq]
      rw [← Nat.cast_pow, ZMod.val_natCast,
        Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt (by omega)),
        Nat.div_self (pow_pos (Fact.out : p.Prime).pos m), Nat.cast_one]
    intro hbot
    have hmem : !![(0 : ZMod p), 1; 0, 0] ∈ V := hlogT ▸ ⟨_, hT_mem, hTk, rfl⟩
    rw [hbot] at hmem; simpa using congrFun (congrFun hmem 0) 1
  have hker_le_H : red.ker ≤ H := fun A hAk ↦ by
    obtain ⟨B, hBH, hBk, hBlog⟩ := sl2_lie_irreducible (by omega) V hV_tr hV_conj hV_ne
      (sl2LogKer A) (sl2LogKer_tr hm hAk)
    rwa [← hlog_inj hBk hAk hBlog]
  rw [eq_top_iff]; intro A _
  obtain ⟨B, hBH, hBred⟩ := hsurj_m ▸ Subgroup.mem_top (red A)
  have hAB := hker_le_H (show A * B⁻¹ ∈ red.ker by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hBred, mul_inv_cancel])
  simpa using H.mul_mem hAB hBH

/-- Any subgroup of `SL(2, ZMod (p ^ n))` (`p ≥ 5` prime, `1 ≤ n`) surjecting onto `SL(2, ZMod p)`
equals `⊤`. -/
theorem sl2_zmod_prime_pow_eq_top (hp5 : 5 ≤ p) {n : ℕ} (hn : 1 ≤ n) (H : Subgroup (SL(2, ZMod (p ^ n))))
    (hsurj : H.map (Matrix.SpecialLinearGroup.map
      (ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p))) = ⊤) :
    H = ⊤ := by
  suffices h : ∀ k : ℕ, 1 ≤ k → ∀ (hk : k ≤ n),
      H.map (Matrix.SpecialLinearGroup.map (n := Fin 2)
        (ZMod.castHom (Nat.pow_dvd_pow p hk) (ZMod (p ^ k)))) = ⊤ by
    have hid : Matrix.SpecialLinearGroup.map (n := Fin 2)
        (ZMod.castHom (Nat.pow_dvd_pow p le_rfl) (ZMod (p ^ n))) = MonoidHom.id _ := by
      ext A i j; simp [ZMod.castHom_self]
    simpa [hid] using h n hn le_rfl
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    intro hk1
    let φe : ZMod (p ^ 1) ≃+* ZMod p := ZMod.ringEquivCongr (pow_one p)
    let e1 : SL(2, ZMod (p ^ 1)) →* SL(2, ZMod p) := Matrix.SpecialLinearGroup.map φe.toRingHom
    have he1_inj : Function.Injective e1 := fun a b hab ↦ Subtype.ext <| Matrix.ext fun i j ↦
      φe.injective (congrFun (congrFun (congrArg
        (fun x : SL(2, ZMod p) ↦ (x : Matrix (Fin 2) (Fin 2) (ZMod p))) hab) i) j)
    have he1_comp : e1.comp (Matrix.SpecialLinearGroup.map (n := Fin 2)
        (ZMod.castHom (Nat.pow_dvd_pow p hk1) (ZMod (p ^ 1)))) =
        Matrix.SpecialLinearGroup.map (n := Fin 2) (ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p)) := by
      ext A i j
      change φe (ZMod.castHom (Nat.pow_dvd_pow p hk1) (ZMod (p ^ 1)) (A i j)) =
        ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p) (A i j)
      rw [← ZMod.natCast_zmod_val (A i j), map_natCast, map_natCast, map_natCast]
    rw [eq_top_iff]; intro x _
    have hx : e1 x ∈ Subgroup.map (Matrix.SpecialLinearGroup.map (n := Fin 2)
        (ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p))) H := hsurj ▸ Subgroup.mem_top _
    rw [← he1_comp, ← Subgroup.map_map] at hx
    obtain ⟨y, hy, hyx⟩ := Subgroup.mem_map.mp hx
    rwa [← he1_inj hyx]
  | succ k hk ih =>
    intro hkn
    let φ1 := Matrix.SpecialLinearGroup.map (n := Fin 2)
      (ZMod.castHom (Nat.pow_dvd_pow p hkn) (ZMod (p ^ (k + 1))))
    let φ2 := Matrix.SpecialLinearGroup.map (n := Fin 2)
      (ZMod.castHom (Nat.pow_dvd_pow p (Nat.le_succ k)) (ZMod (p ^ k)))
    have hcomp : (H.map φ1).map φ2 = H.map (Matrix.SpecialLinearGroup.map
        (ZMod.castHom (Nat.pow_dvd_pow p (Nat.le_of_succ_le hkn)) (ZMod (p ^ k)))) := by
      rw [Subgroup.map_map]; congr 1; ext A i j; simp [φ1, φ2]
    exact sl2_zmod_prime_pow_step hp5 hk (H.map φ1) (hcomp.symm ▸ ih (Nat.le_of_succ_le hkn))

end PrimeGeFive

end PrimePowerLift

/-! ## Section 4: Order of `GL (Fin 2) (ZMod M)` and Non-Divisibility -/

section OrderDivisibility

/-- Size of `GL (Fin 2) (ZMod (p ^ e))` for a prime `p` and `1 ≤ e`. -/
theorem natCard_gl2_zmod_prime_pow {p : ℕ} [Fact p.Prime] {e : ℕ} (he : 1 ≤ e) :
    Nat.card (GL (Fin 2) (ZMod (p ^ e))) = p ^ (4 * (e - 1)) * ((p ^ 2 - 1) * (p ^ 2 - p)) := by
  have : NeZero (p ^ e) := ⟨pow_ne_zero e (Fact.out : p.Prime).ne_zero⟩
  let φ : ZMod (p ^ e) →+* ZMod p := ZMod.castHom (dvd_pow_self p (Nat.pos_iff_ne_zero.mp he)) (ZMod p)
  let red : GL (Fin 2) (ZMod (p ^ e)) →* GL (Fin 2) (ZMod p) := Matrix.GeneralLinearGroup.map φ
  have hφ_loc : IsLocalHom φ := zmod_castHom_isLocalHom (p := p) dvd_rfl (dvd_pow_self p (Nat.pos_iff_ne_zero.mp he))
  have hdet_lift (M : Matrix (Fin 2) (Fin 2) (ZMod (p ^ e))) {B : Matrix (Fin 2) (Fin 2) (ZMod p)}
      (hB : IsUnit B.det) (hM : M.map φ = B) : IsUnit M.det :=
    hφ_loc.map_nonunit M.det (by rw [RingHom.map_det, show φ.mapMatrix M = M.map φ from rfl, hM]; exact hB)
  have hred_surj : Function.Surjective red := fun B ↦ by
    let M : Matrix (Fin 2) (Fin 2) (ZMod (p ^ e)) := Matrix.of fun i j ↦ ((B i j).val : ZMod (p ^ e))
    have hM_map : M.map φ = (B : Matrix (Fin 2) (Fin 2) (ZMod p)) := by ext i j; simp [M, φ]
    exact ⟨Matrix.GeneralLinearGroup.mk'' M (hdet_lift M B.det.isUnit hM_map), Units.ext hM_map⟩
  have hcard_p : Nat.card (GL (Fin 2) (ZMod p)) = (p ^ 2 - 1) * (p ^ 2 - p) := by
    rw [TauCeti.natCard_GL_fin_two_eq_sq_sub_one_mul (ZMod p), Nat.card_eq_fintype_card, ZMod.card,
      Nat.mul_sub, mul_one, ← sq]
  have hcard_ker : Nat.card red.ker = p ^ (4 * (e - 1)) := by
    have : NeZero (p ^ (e - 1)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
    let toF : red.ker → (Fin 2 × Fin 2 → ZMod (p ^ (e - 1))) := fun g idx ↦
      ((((g.1 : Matrix (Fin 2) (Fin 2) (ZMod (p ^ e))) idx.1 idx.2 -
        (1 : Matrix (Fin 2) (Fin 2) (ZMod (p ^ e))) idx.1 idx.2).val / p : ℕ) : ZMod (p ^ (e - 1)))
    have hp_dvd (g : red.ker) (i j : Fin 2) :
        p ∣ ((g.1 : Matrix (Fin 2) (Fin 2) (ZMod (p ^ e))) i j -
          (1 : Matrix (Fin 2) (Fin 2) (ZMod (p ^ e))) i j).val := by
      have h1 := congrFun (congrFun (congrArg (fun x : GL (Fin 2) (ZMod p) ↦
        (x : Matrix (Fin 2) (Fin 2) (ZMod p))) g.2) i) j
      simp only [red, gl_coe_map, Matrix.map_apply, Matrix.GeneralLinearGroup.coe_one] at h1
      have hsub : φ ((g.1 : Matrix _ _ _) i j - (1 : Matrix _ _ _) i j) = 0 := by
        rw [map_sub, h1, show φ ((1 : Matrix (Fin 2) (Fin 2) (ZMod (p ^ e))) i j) =
          (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) i j by fin_cases i <;> fin_cases j <;> simp, sub_self]
      exact (zmod_castHom_ker_dvd (dvd_pow_self p (by omega)) hsub).1
    have hq_lt (x : ZMod (p ^ e)) : x.val / p < p ^ (e - 1) := by
      rw [Nat.div_lt_iff_lt_mul (Fact.out : p.Prime).pos, mul_comm, ← pow_succ', Nat.sub_add_cancel he]
      exact ZMod.val_lt x
    have hbij : Function.Bijective toF := by
      refine ⟨fun g₁ g₂ h12 ↦ Subtype.ext (Units.ext (Matrix.ext fun i j ↦ ?_)), fun f ↦ ?_⟩
      · have hval := congrArg ZMod.val (congrFun h12 (i, j))
        simp only [toF, ZMod.val_natCast, Nat.mod_eq_of_lt (hq_lt _)] at hval
        have hnat : ((g₁.1 : Matrix (Fin 2) (Fin 2) (ZMod (p ^ e))) i j -
              (1 : Matrix (Fin 2) (Fin 2) (ZMod (p ^ e))) i j).val =
            ((g₂.1 : Matrix (Fin 2) (Fin 2) (ZMod (p ^ e))) i j -
              (1 : Matrix (Fin 2) (Fin 2) (ZMod (p ^ e))) i j).val := by
          rw [← Nat.mul_div_cancel' (hp_dvd g₁ i j), ← Nat.mul_div_cancel' (hp_dvd g₂ i j), hval]
        have hz := congrArg (Nat.cast : ℕ → ZMod (p ^ e)) hnat
        rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at hz
        linear_combination hz
      · let M : Matrix (Fin 2) (Fin 2) (ZMod (p ^ e)) :=
          1 + (p : ZMod (p ^ e)) • Matrix.of fun i j ↦ ((f (i, j)).val : ZMod (p ^ e))
        have hM_map : M.map φ = 1 := by
          ext i j; fin_cases i <;> fin_cases j <;>
            simp [M, φ, map_add, map_mul, map_one, map_natCast]
        let g := Matrix.GeneralLinearGroup.mk'' M
          (hdet_lift M (by simp : IsUnit (1 : Matrix (Fin 2) (Fin 2) (ZMod p)).det) hM_map)
        refine ⟨⟨g, Units.ext hM_map⟩, funext fun ⟨i, j⟩ ↦ ?_⟩
        have hval_eq : (M i j - (1 : Matrix (Fin 2) (Fin 2) (ZMod (p ^ e))) i j).val =
            p * (f (i, j)).val := by
          rw [show M i j - (1 : Matrix _ _ _) i j = ((p * (f (i, j)).val : ℕ) : ZMod (p ^ e)) by simp [M],
            ZMod.val_natCast, Nat.mod_eq_of_lt]
          calc p * (f (i, j)).val < p * p ^ (e - 1) :=
                Nat.mul_lt_mul_of_pos_left (ZMod.val_lt _) (Fact.out : p.Prime).pos
            _ = p ^ e := by rw [← pow_succ', Nat.sub_add_cancel he]
        change ((((M i j - (1 : Matrix _ _ _) i j).val / p : ℕ)) : ZMod (p ^ (e - 1))) = f (i, j)
        rw [hval_eq, Nat.mul_div_right _ (Fact.out : p.Prime).pos, ZMod.natCast_zmod_val]
    rw [Nat.card_congr (Equiv.ofBijective toF hbij), Nat.card_eq_fintype_card,
      Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, ZMod.card, ← pow_mul]
    ring
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup red.ker,
    Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective red hred_surj).toEquiv,
    mul_comm, hcard_ker, hcard_p]

/-- CRT decomposition for `GL (Fin 2) (ZMod (a * b))` when `a` and `b` are coprime. -/
noncomputable def gl2ZModMulEquivProd {a b : ℕ} (hab : Nat.Coprime a b) :
    GL (Fin 2) (ZMod (a * b)) ≃* GL (Fin 2) (ZMod a) × GL (Fin 2) (ZMod b) :=
  let e := ZMod.chineseRemainder hab
  { toFun := fun g ↦
      (Matrix.GeneralLinearGroup.map ((RingHom.fst (ZMod a) (ZMod b)).comp e.toRingHom) g,
       Matrix.GeneralLinearGroup.map ((RingHom.snd (ZMod a) (ZMod b)).comp e.toRingHom) g)
    invFun := fun p ↦ Matrix.GeneralLinearGroup.map e.symm.toRingHom
      (Matrix.GeneralLinearGroup.mk'' (Matrix.of fun i j ↦ (p.1 i j, p.2 i j)) (by
        rw [isUnit_iff_exists_inv]
        refine ⟨(Matrix.of fun i j ↦ ((p.1⁻¹ : GL (Fin 2) (ZMod a)) i j,
          (p.2⁻¹ : GL (Fin 2) (ZMod b)) i j)).det, Prod.ext ?_ ?_⟩
        · change (p.1 : Matrix (Fin 2) (Fin 2) (ZMod a)).det *
              ((p.1⁻¹ : GL (Fin 2) (ZMod a)) : Matrix (Fin 2) (Fin 2) (ZMod a)).det = 1
          rw [← Matrix.GeneralLinearGroup.val_det_apply, ← Matrix.GeneralLinearGroup.val_det_apply,
            ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one]
        · change (p.2 : Matrix (Fin 2) (Fin 2) (ZMod b)).det *
              ((p.2⁻¹ : GL (Fin 2) (ZMod b)) : Matrix (Fin 2) (Fin 2) (ZMod b)).det = 1
          rw [← Matrix.GeneralLinearGroup.val_det_apply, ← Matrix.GeneralLinearGroup.val_det_apply,
            ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one]))
    left_inv := fun _ ↦ Units.ext (Matrix.ext fun _ _ ↦ by simp [e])
    right_inv := fun ⟨_, _⟩ ↦ Prod.ext (Units.ext (Matrix.ext fun _ _ ↦ by simp [e]))
      (Units.ext (Matrix.ext fun _ _ ↦ by simp [e]))
    map_mul' := fun _ _ ↦ Prod.ext (map_mul _ _ _) (map_mul _ _ _) }

/-- If `q ≥ 5` is prime and all prime factors of `M ≥ 1` are `< q`, then `q ∤ |GL(2, ZMod M)|`. -/
theorem card_gl2_zmod_not_dvd {q M : ℕ} [Fact q.Prime] (hq5 : 5 ≤ q) (hM : 1 ≤ M)
    (hlt : ∀ p : ℕ, p.Prime → p ∣ M → p < q) :
    ¬ q ∣ Nat.card (GL (Fin 2) (ZMod M)) := by
  induction M using Nat.strong_induction_on with
  | _ M ih =>
    rcases Nat.eq_or_lt_of_le hM with rfl | hM1
    · have : Subsingleton (GL (Fin 2) (ZMod 1)) :=
        ⟨fun _ _ ↦ Units.ext (Matrix.ext fun _ _ ↦ Subsingleton.elim _ _)⟩
      have : Nonempty (GL (Fin 2) (ZMod 1)) := ⟨1⟩
      rw [Nat.card_unique]
      exact (Fact.out : q.Prime).not_dvd_one
    · let p := M.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have : Fact p.Prime := ⟨hp⟩
      have hpM : p ∣ M := Nat.minFac_dvd M
      have hpq : p < q := hlt p hp hpM
      let e := M.factorization p
      have he1 : 1 ≤ e := hp.factorization_pos_of_dvd (by omega) hpM
      let m := M / p ^ e
      have hM_eq : p ^ e * m = M := Nat.mul_div_cancel' (Nat.ordProj_dvd M p)
      have hcop : Nat.Coprime (p ^ e) m :=
        Nat.Coprime.pow_left e (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl hp (by omega)))
      have hm1 : 1 ≤ m := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.ordProj_dvd M p)) (pow_pos hp.pos e)
      have hm_lt : m < M := hM_eq ▸ lt_mul_of_one_lt_left (by omega) (one_lt_pow₀ hp.one_lt (by omega))
      have hm_ndvd : ¬ q ∣ Nat.card (GL (Fin 2) (ZMod m)) :=
        ih m hm_lt hm1 fun r hr hrm ↦ hlt r hr (hrm.trans (hM_eq ▸ dvd_mul_left m (p ^ e)))
      rw [show Nat.card (GL (Fin 2) (ZMod M)) =
          Nat.card (GL (Fin 2) (ZMod (p ^ e))) * Nat.card (GL (Fin 2) (ZMod m)) by
          rw [← hM_eq, Nat.card_congr (gl2ZModMulEquivProd hcop).toEquiv, Nat.card_prod],
        (Fact.out : q.Prime).dvd_mul, natCard_gl2_zmod_prime_pow he1]
      rintro (hq_pe | hq_m)
      · have hq_prime : q.Prime := Fact.out
        have hq_odd : Odd q := hq_prime.odd_of_ne_two (by omega)
        have hp_le_qm1 : p + 1 < q := by
          rcases eq_or_lt_of_le hp.two_le with hp2 | hp3
          · omega
          · have hp_odd := hp.odd_of_ne_two (by omega)
            rcases hq_odd with ⟨kq, rfl⟩; rcases hp_odd with ⟨kp, hkp⟩; omega
        have hsub : (p ^ 2 - 1) * (p ^ 2 - p) = (p - 1) * (p + 1) * p * (p - 1) := by
          have : 1 ≤ p := hp.one_le
          zify [this, show 1 ≤ p ^ 2 from one_le_pow₀ this, show p ≤ p ^ 2 from Nat.le_self_pow (by omega) p]
          ring
        rcases hq_prime.dvd_mul.mp hq_pe with hq_pow | hq_rem
        · exact absurd (Nat.le_of_dvd hp.pos (hq_prime.dvd_of_dvd_pow hq_pow)) (by omega)
        · have hp2 : 2 ≤ p := hp.two_le
          rw [hsub, hq_prime.dvd_mul, hq_prime.dvd_mul, hq_prime.dvd_mul] at hq_rem
          rcases hq_rem with ((h | h) | h) | h <;>
            exact absurd (Nat.le_of_dvd (by first | exact hp.pos | omega) h) (by omega)
      · exact hm_ndvd hq_m

end OrderDivisibility

/-! ## Section 5: Simplicity of `PSL(2, ZMod p)` and Goursat's Lemma -/

section SimplicityAndGoursat

private lemma two_sq_ne_one_zmod {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) : (2 : ZMod p) ^ 2 ≠ 1 := fun h0 ↦ by
  have h3 : (3 : ZMod p) = 0 := by linear_combination h0
  have := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 3 p).mp h3); omega

private lemma sl2_commutator_eq_top {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) :
    commutator (SL(2, ZMod p)) = ⊤ :=
  Matrix.SpecialLinearGroup.commutator_eq_top (two_ne_zero_zmod (by omega)) (two_sq_ne_one_zmod hp5)

/-- Canonical isomorphism `SL(2, K) ≃* TauCeti.GLSymplecticFin 1 K`. -/
private def sl2MulEquivGLSymplecticFin1 (K : Type*) [Field K] :
    SL(2, K) ≃* TauCeti.GLSymplecticFin 1 K where
  toFun A := ⟨A.toGL, by
    rw [TauCeti.GLSymplecticFin.mem_iff]
    have hJ : TauCeti.JFin 1 K = !![0, -1; 1, 0] := by
      rw [TauCeti.JFin_eq_submatrix]
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.J, finSumFinEquiv, Fin.addCases]
    have hdet : (A : Matrix (Fin 2) (Fin 2) K) 0 0 * (A : Matrix (Fin 2) (Fin 2) K) 1 1 -
        (A : Matrix (Fin 2) (Fin 2) K) 0 1 * (A : Matrix (Fin 2) (Fin 2) K) 1 0 = 1 :=
      (Matrix.det_fin_two _).symm.trans A.prop
    rw [hJ]
    change (A : Matrix (Fin 2) (Fin 2) K) * !![0, -1; 1, 0] * (A : Matrix (Fin 2) (Fin 2) K)ᵀ = !![0, -1; 1, 0]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · ring
    · linear_combination -hdet
    · linear_combination hdet
    · ring⟩
  invFun M := ⟨((M : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K), TauCeti.GLSymplecticFin.det_eq_one M⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext (Units.ext rfl)
  map_mul' A B := Subtype.ext (map_mul Matrix.SpecialLinearGroup.toGL A B)

/-- `PSL(2, ZMod p)` is a simple group for every prime `p ≥ 5`. -/
theorem psl2_zmod_prime_isSimpleGroup {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) :
    IsSimpleGroup (SL(2, ZMod p) ⧸ Subgroup.center (SL(2, ZMod p))) := by
  have := TauCeti.GLSymplecticFin.isSimpleGroup_quotient_center_of_sq_ne_one
    (K := ZMod p) (m := 1) (two_ne_zero_zmod (by omega)) (two_sq_ne_one_zmod hp5)
  let e := sl2MulEquivGLSymplecticFin1 (ZMod p)
  have hcent_map : (Subgroup.center (SL(2, ZMod p))).map e.toMonoidHom =
      Subgroup.center (TauCeti.GLSymplecticFin 1 (ZMod p)) := by
    ext y; refine ⟨?_, fun hy ↦ ?_⟩
    · rintro ⟨x, hx, rfl⟩
      rw [SetLike.mem_coe, Subgroup.mem_center_iff] at hx
      rw [Subgroup.mem_center_iff]
      intro z; obtain ⟨w, rfl⟩ := e.surjective z
      simp only [MulEquiv.coe_toMonoidHom, ← map_mul, hx w]
    · obtain ⟨x, rfl⟩ := e.surjective y
      refine ⟨x, Subgroup.mem_center_iff.mpr fun w ↦ e.injective ?_, rfl⟩
      simpa [map_mul] using Subgroup.mem_center_iff.mp hy (e w)
  exact (QuotientGroup.congr _ _ e hcent_map).isSimpleGroup

private lemma commutator_mul_center {G : Type*} [Group G] {n₁ n₂ z₁ z₂ : G}
    (hz₁ : z₁ ∈ Subgroup.center G) (hz₂ : z₂ ∈ Subgroup.center G) :
    ⁅n₁ * z₁, n₂ * z₂⁆ = ⁅n₁, n₂⁆ := by
  have c₁ := Subgroup.mem_center_iff.mp hz₁
  have c₂ := Subgroup.mem_center_iff.mp hz₂
  rw [commutatorElement_def, commutatorElement_def, _root_.mul_inv_rev, _root_.mul_inv_rev]
  calc n₁ * z₁ * (n₂ * z₂) * (z₁⁻¹ * n₁⁻¹) * (z₂⁻¹ * n₂⁻¹)
      = n₁ * (z₁ * n₂) * z₂ * z₁⁻¹ * n₁⁻¹ * z₂⁻¹ * n₂⁻¹ := by simp only [mul_assoc]
    _ = n₁ * (n₂ * z₁) * z₂ * z₁⁻¹ * n₁⁻¹ * z₂⁻¹ * n₂⁻¹ := by rw [(c₁ n₂).symm]
    _ = n₁ * n₂ * (z₁ * z₂) * z₁⁻¹ * n₁⁻¹ * z₂⁻¹ * n₂⁻¹ := by simp only [mul_assoc]
    _ = n₁ * n₂ * (z₂ * z₁) * z₁⁻¹ * n₁⁻¹ * z₂⁻¹ * n₂⁻¹ := by rw [(c₁ z₂).symm]
    _ = n₁ * n₂ * z₂ * (z₁ * z₁⁻¹) * n₁⁻¹ * z₂⁻¹ * n₂⁻¹ := by simp only [mul_assoc]
    _ = n₁ * n₂ * (z₂ * n₁⁻¹) * z₂⁻¹ * n₂⁻¹ := by rw [mul_inv_cancel, mul_one]; simp only [mul_assoc]
    _ = n₁ * n₂ * (n₁⁻¹ * z₂) * z₂⁻¹ * n₂⁻¹ := by rw [(c₂ n₁⁻¹).symm]
    _ = n₁ * n₂ * n₁⁻¹ * (z₂ * z₂⁻¹) * n₂⁻¹ := by simp only [mul_assoc]
    _ = n₁ * n₂ * n₁⁻¹ * n₂⁻¹ := by rw [mul_inv_cancel, mul_one]

/-- Every normal subgroup of `SL(2, ZMod p)` (`p ≥ 5` prime) is either `⊤` or contained in `center`. -/
theorem sl2_zmod_prime_normal_eq_top_or_le_center {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    (N : Subgroup (SL(2, ZMod p))) [N.Normal] :
    N = ⊤ ∨ N ≤ Subgroup.center (SL(2, ZMod p)) := by
  have := psl2_zmod_prime_isSimpleGroup hp5
  let π := QuotientGroup.mk' (Subgroup.center (SL(2, ZMod p)))
  have : (N.map π).Normal := Subgroup.Normal.map inferInstance π (QuotientGroup.mk'_surjective _)
  rcases Subgroup.Normal.eq_bot_or_eq_top (N.map π) with hbot | htop
  · right; intro x hx
    have hx' : π x = 1 := by simpa [hbot] using Subgroup.mem_map_of_mem π hx
    exact (QuotientGroup.eq_one_iff x).mp hx'
  · left
    rw [eq_top_iff, ← sl2_commutator_eq_top hp5, commutator_def, Subgroup.commutator_le]
    intro a _ b _
    obtain ⟨n₁, hn₁N, ha_eq⟩ := Subgroup.mem_map.mp (htop ▸ Subgroup.mem_top (π a))
    obtain ⟨n₂, hn₂N, hb_eq⟩ := Subgroup.mem_map.mp (htop ▸ Subgroup.mem_top (π b))
    have hcent_mem (n x : SL(2, ZMod p)) (h : π n = π x) : n⁻¹ * x ∈ Subgroup.center (SL(2, ZMod p)) :=
      (QuotientGroup.eq_one_iff _).mp (by change π (n⁻¹ * x) = 1; rw [map_mul, map_inv, h, inv_mul_cancel])
    have hcomm_eq : ⁅a, b⁆ = ⁅n₁, n₂⁆ := by
      calc ⁅a, b⁆ = ⁅n₁ * (n₁⁻¹ * a), n₂ * (n₂⁻¹ * b)⁆ := by simp only [mul_inv_cancel_left]
        _ = ⁅n₁, n₂⁆ := commutator_mul_center (hcent_mem n₁ a ha_eq) (hcent_mem n₂ b hb_eq)
    rw [hcomm_eq, commutatorElement_def]
    exact N.mul_mem (N.mul_mem (N.mul_mem hn₁N hn₂N) (N.inv_mem hn₁N)) (N.inv_mem hn₂N)

private lemma orderOf_transvection_one {p : ℕ} [Fact p.Prime] :
    orderOf (Matrix.SpecialLinearGroup.transvection (F := ZMod p) z01 1) = p := by
  have hpow (k : ℕ) : (((Matrix.SpecialLinearGroup.transvection (F := ZMod p) z01 1 ^ k :
      SL(2, ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p))) = !![1, (k : ZMod p); 0, 1] := by
    induction k with
    | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
    | succ k ih =>
      rw [pow_succ, Matrix.SpecialLinearGroup.coe_mul, ih, transvection_upper_eq]
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
  refine orderOf_eq_of_pow_and_pow_div_prime
    (Subtype.ext (by rw [hpow, Matrix.SpecialLinearGroup.coe_one]; ext i j; fin_cases i <;> fin_cases j <;> simp))
    fun q hq hqp h1 ↦ ?_
  have hq01 := congrFun (congrFun (congrArg
    (fun x : SL(2, ZMod p) ↦ (x : Matrix (Fin 2) (Fin 2) (ZMod p))) h1) 0) 1
  rw [hpow (p / q), Matrix.SpecialLinearGroup.coe_one] at hq01
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1)] at hq01
  have hle := Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd (Fact.out : p.Prime).pos hqp) hq.pos)
    ((ZMod.natCast_eq_zero_iff (p / q) p).mp hq01)
  have hlt : p / q < p := Nat.div_lt_self (Fact.out : p.Prime).pos hq.one_lt
  omega

/-- Goursat's lemma against a single factor `SL(2, ZMod p)`: if a subgroup `H ≤ G₁ × SL(2, ZMod p)`
surjects onto `SL(2, ZMod p)` and `p ≥ 5` does not divide `|G₁|`, then `{1} × SL(2, ZMod p) ≤ H`. -/
theorem goursat_sl2_single {G₁ : Type*} [Group G₁] [Finite G₁] {p : ℕ} [Fact p.Prime]
    (hp5 : 5 ≤ p) (hndvd : ¬ p ∣ Nat.card G₁)
    (H : Subgroup (G₁ × SL(2, ZMod p)))
    (hsurj : H.map (MonoidHom.snd G₁ (SL(2, ZMod p))) = ⊤) :
    ∀ s : SL(2, ZMod p), (1, s) ∈ H := by
  let N₂ : Subgroup (SL(2, ZMod p)) := H.comap (MonoidHom.inr G₁ (SL(2, ZMod p)))
  have : N₂.Normal := ⟨fun n hn g ↦ by
    obtain ⟨⟨g₁, g₂⟩, hmem, rfl⟩ := Subgroup.mem_map.mp (hsurj ▸ Subgroup.mem_top g)
    have hres : (g₁, g₂) * (1, n) * (g₁, g₂)⁻¹ = (1, g₂ * n * g₂⁻¹) := by ext <;> simp
    change (1, (g₁, g₂).2 * n * (g₁, g₂).2⁻¹) ∈ H
    rw [← hres]; exact H.mul_mem (H.mul_mem hmem hn) (H.inv_mem hmem)⟩
  rcases sl2_zmod_prime_normal_eq_top_or_le_center hp5 N₂ with htop | hcent
  · exact fun s ↦ show s ∈ N₂ by rw [htop]; exact Subgroup.mem_top s
  · exfalso
    let u : SL(2, ZMod p) := Matrix.SpecialLinearGroup.transvection (F := ZMod p) z01 1
    obtain ⟨⟨g₁, g₂⟩, hmem, hg₂⟩ := Subgroup.mem_map.mp (hsurj ▸ Subgroup.mem_top u)
    change g₂ = u at hg₂
    let m := Nat.card G₁
    have : Fintype G₁ := Fintype.ofFinite G₁
    have hg₁_pow : g₁ ^ m = 1 := by
      rw [show m = Fintype.card G₁ from Nat.card_eq_fintype_card]; exact pow_card_eq_one
    have hpow_cent := hcent (show g₂ ^ m ∈ N₂ by change (1, g₂ ^ m) ∈ H; rw [← hg₁_pow]; exact H.pow_mem hmem m)
    rcases Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one (γ := g₂ ^ m) |>.mp hpow_cent with
      h1 | hm1
    · have hdvd := orderOf_dvd_of_pow_eq_one h1
      rw [hg₂, orderOf_transvection_one] at hdvd
      exact hndvd hdvd
    · have h2 : g₂ ^ (m * 2) = 1 := by rw [pow_mul, hm1]; simp
      have hdvd := orderOf_dvd_of_pow_eq_one h2
      rw [hg₂, orderOf_transvection_one] at hdvd
      have hcop : Nat.Coprime p 2 := (Fact.out : p.Prime).coprime_iff_not_dvd.mpr fun h2p ↦ by
        have := Nat.le_of_dvd (by norm_num) h2p; omega
      exact hndvd (hcop.dvd_of_dvd_mul_right hdvd)

private lemma natCard_sl2_dvd_gl2 (M : ℕ) :
    Nat.card (SL(2, ZMod M)) ∣ Nat.card (GL (Fin 2) (ZMod M)) := by
  let φ : SL(2, ZMod M) →* GL (Fin 2) (ZMod M) := Matrix.SpecialLinearGroup.toGL
  have hinj : Function.Injective φ := fun a b h ↦ Subtype.ext (Matrix.ext fun i j ↦
    congrArg (fun x : GL (Fin 2) (ZMod M) ↦ (x : Matrix (Fin 2) (Fin 2) (ZMod M)) i j) h)
  rw [Nat.card_congr (Equiv.ofInjective φ hinj)]
  exact Subgroup.card_subgroup_dvd_card φ.range

/-- Goursat's lemma for products of `SL(2, ZMod (q ^ e q))` with primes `q ≥ 5`. -/
theorem goursat_sl2_product {S : Finset ℕ} {e : ℕ → ℕ}
    (hS : ∀ q ∈ S, q.Prime ∧ 5 ≤ q ∧ 1 ≤ e q)
    (H : Subgroup (∀ q : S, SL(2, ZMod (q.1 ^ e q.1))))
    (hsurj : ∀ q : S, H.map ((Matrix.SpecialLinearGroup.map
      (ZMod.castHom (dvd_pow_self q.1 (by have := (hS q.1 q.2).2.2; omega)) (ZMod q.1))).comp
        (Pi.evalMonoidHom (fun r : S ↦ SL(2, ZMod (r.1 ^ e r.1))) q)) = ⊤) :
    H = ⊤ := by
  suffices ∀ (n : ℕ) (S : Finset ℕ), S.card = n →
      ∀ (hS : ∀ q ∈ S, q.Prime ∧ 5 ≤ q ∧ 1 ≤ e q)
        (H : Subgroup (∀ q : S, SL(2, ZMod (q.1 ^ e q.1)))),
        (∀ q : S, H.map ((Matrix.SpecialLinearGroup.map
          (ZMod.castHom (dvd_pow_self q.1 (by have := (hS q.1 q.2).2.2; omega)) (ZMod q.1))).comp
            (Pi.evalMonoidHom (fun r : S ↦ SL(2, ZMod (r.1 ^ e r.1))) q)) = ⊤) →
        H = ⊤ from this S.card S rfl hS H hsurj
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro S hcard hS H hsurj
    rcases S.eq_empty_or_nonempty with rfl | hS_ne
    · exact eq_top_iff.mpr fun x _ ↦ (show x = 1 from funext fun q ↦ (Finset.notMem_empty q.1 q.2).elim) ▸ H.one_mem
    · let q₀ := S.max' hS_ne
      have hq₀ : q₀ ∈ S := S.max'_mem hS_ne
      obtain ⟨hq₀_prime, hq₀_5, hq₀_e⟩ := hS q₀ hq₀
      have : Fact q₀.Prime := ⟨hq₀_prime⟩
      let S' := S.erase q₀
      have hS'_card : S'.card < n := hcard ▸ Finset.card_erase_lt_of_mem hq₀
      have hS' : ∀ r ∈ S', r.Prime ∧ 5 ≤ r ∧ 1 ≤ e r := fun r hr ↦ hS r (Finset.mem_of_mem_erase hr)
      let G₁ := ∀ r : S', SL(2, ZMod (r.1 ^ e r.1))
      let G₂ := SL(2, ZMod (q₀ ^ e q₀))
      let eProd : (∀ q : S, SL(2, ZMod (q.1 ^ e q.1))) ≃* G₁ × G₂ :=
        { toFun := fun x ↦ (fun r ↦ x ⟨r.1, Finset.mem_of_mem_erase r.2⟩, x ⟨q₀, hq₀⟩)
          invFun := fun p q ↦ if h : q = ⟨q₀, hq₀⟩ then h ▸ p.2
            else p.1 ⟨q.1, Finset.mem_erase.mpr ⟨fun hq ↦ h (Subtype.ext hq), q.2⟩⟩
          left_inv := fun x ↦ funext fun ⟨q, hq⟩ ↦ by
            by_cases h : (⟨q, hq⟩ : S) = ⟨q₀, hq₀⟩
            · simp only [Subtype.mk.injEq] at h; subst h; simp
            · simp [h]
          right_inv := fun ⟨_, _⟩ ↦ Prod.ext (funext fun r ↦ by
            simp [show (⟨r.1, Finset.mem_of_mem_erase r.2⟩ : S) ≠ ⟨q₀, hq₀⟩ from
              fun h ↦ (Finset.mem_erase.mp r.2).1 (congrArg Subtype.val h)]) (by simp)
          map_mul' := fun _ _ ↦ Prod.ext rfl rfl }
      let H' : Subgroup (G₁ × G₂) := H.map eProd.toMonoidHom
      let H₁ : Subgroup G₁ := H'.map (MonoidHom.fst G₁ G₂)
      have hH₁_surj (r : S') : H₁.map ((Matrix.SpecialLinearGroup.map
          (ZMod.castHom (dvd_pow_self r.1 (by have := (hS' r.1 r.2).2.2; omega)) (ZMod r.1))).comp
            (Pi.evalMonoidHom (fun t : S' ↦ SL(2, ZMod (t.1 ^ e t.1))) r)) = ⊤ := by
        have hcomp : ((Matrix.SpecialLinearGroup.map
            (ZMod.castHom (dvd_pow_self r.1 (Nat.pos_iff_ne_zero.mp (hS' r.1 r.2).2.2)) (ZMod r.1))).comp
              (Pi.evalMonoidHom (fun t : S' ↦ SL(2, ZMod (t.1 ^ e t.1))) r)).comp
                ((MonoidHom.fst G₁ G₂).comp eProd.toMonoidHom) =
            (Matrix.SpecialLinearGroup.map
              (ZMod.castHom (dvd_pow_self r.1 (Nat.pos_iff_ne_zero.mp (hS r.1 (Finset.mem_of_mem_erase r.2)).2.2)) (ZMod r.1))).comp
                (Pi.evalMonoidHom (fun t : S ↦ SL(2, ZMod (t.1 ^ e t.1))) ⟨r.1, Finset.mem_of_mem_erase r.2⟩) := by
          ext x; rfl
        rw [show H₁ = (H.map eProd.toMonoidHom).map (MonoidHom.fst G₁ G₂) from rfl,
          Subgroup.map_map, Subgroup.map_map, MonoidHom.comp_assoc, hcomp]
        exact hsurj ⟨r.1, Finset.mem_of_mem_erase r.2⟩
      have hH₁_top : H₁ = ⊤ := ih S'.card hS'_card S' rfl hS' H₁ hH₁_surj
      let red₀ : G₂ →* SL(2, ZMod q₀) :=
        Matrix.SpecialLinearGroup.map (ZMod.castHom (dvd_pow_self q₀ (by omega)) (ZMod q₀))
      let φ₂ : G₁ × G₂ →* G₁ × SL(2, ZMod q₀) := MonoidHom.prodMap (MonoidHom.id G₁) red₀
      have hφ₂_surj : (H'.map φ₂).map (MonoidHom.snd G₁ (SL(2, ZMod q₀))) = ⊤ := by
        have hcomp : (MonoidHom.snd G₁ (SL(2, ZMod q₀))).comp (φ₂.comp eProd.toMonoidHom) =
            red₀.comp (Pi.evalMonoidHom (fun t : S ↦ SL(2, ZMod (t.1 ^ e t.1))) ⟨q₀, hq₀⟩) := by
          ext x; rfl
        rw [show H' = H.map eProd.toMonoidHom from rfl, Subgroup.map_map, Subgroup.map_map,
          MonoidHom.comp_assoc, hcomp]
        exact hsurj ⟨q₀, hq₀⟩
      have : ∀ r : S', NeZero (r.1 ^ e r.1) := fun r ↦ ⟨pow_ne_zero _ (hS' r.1 r.2).1.ne_zero⟩
      have : ∀ r : S', Fintype (SL(2, ZMod (r.1 ^ e r.1))) := fun r ↦ Fintype.ofFinite _
      have hG₁_ndvd : ¬ q₀ ∣ Nat.card G₁ := by
        rw [Nat.card_eq_fintype_card, Fintype.card_pi]
        intro hdvd
        obtain ⟨r, -, hr_dvd⟩ := Prime.exists_mem_finset_dvd (Fact.out : q₀.Prime).prime hdvd
        rw [← Nat.card_eq_fintype_card] at hr_dvd
        refine card_gl2_zmod_not_dvd hq₀_5 (Nat.one_le_pow _ _ (hS' r.1 r.2).1.pos) ?_
          (dvd_trans hr_dvd (natCard_sl2_dvd_gl2 (r.1 ^ e r.1)))
        intro p hp hp_dvd
        have hp_eq : p = r.1 := (Nat.prime_dvd_prime_iff_eq hp (hS' r.1 r.2).1).mp (hp.dvd_of_dvd_pow hp_dvd)
        exact hp_eq ▸ lt_of_le_of_ne (S.le_max' r.1 (Finset.mem_of_mem_erase r.2)) (Finset.mem_erase.mp r.2).1
      have hsingle := goursat_sl2_single hq₀_5 hG₁_ndvd (H'.map φ₂) hφ₂_surj
      let K₂ : Subgroup G₂ := H'.comap (MonoidHom.inr G₁ G₂)
      have hK₂_red : K₂.map red₀ = ⊤ := eq_top_iff.mpr fun s _ ↦ by
        obtain ⟨⟨g₁, g₂⟩, hg_mem, hg_eq⟩ := Subgroup.mem_map.mp (hsingle s)
        have hg₁ : g₁ = 1 := congrArg Prod.fst hg_eq
        have hg₂ : red₀ g₂ = s := congrArg Prod.snd hg_eq
        refine Subgroup.mem_map.mpr ⟨g₂, ?_, hg₂⟩
        change (1, g₂) ∈ H'; rw [← hg₁]; exact hg_mem
      have hK₂_top : K₂ = ⊤ := sl2_zmod_prime_pow_eq_top hq₀_5 hq₀_e K₂ hK₂_red
      have hH'_top : H' = ⊤ := eq_top_iff.mpr fun ⟨x₁, x₂⟩ _ ↦ by
        obtain ⟨⟨y₁, y₂⟩, hy_mem, hy_eq⟩ := Subgroup.mem_map.mp (hH₁_top ▸ Subgroup.mem_top x₁)
        have hxy : (x₁, y₂) ∈ H' := by rw [← (hy_eq : y₁ = x₁)]; exact hy_mem
        have hk₂ : (1, y₂⁻¹ * x₂) ∈ H' := by change (y₂⁻¹ * x₂) ∈ K₂; rw [hK₂_top]; exact Subgroup.mem_top _
        exact (show (x₁, y₂) * (1, y₂⁻¹ * x₂) = (x₁, x₂) by ext <;> simp) ▸ H'.mul_mem hxy hk₂
      exact eq_top_iff.mpr fun x _ ↦ by
        obtain ⟨y, hy, hyx⟩ := Subgroup.mem_map.mp (hH'_top ▸ Subgroup.mem_top (eProd x))
        rwa [← eProd.injective hyx]

/-- CRT decomposition for `SL(2, ZMod (a * b))` when `a` and `b` are coprime. -/
def sl2ZModMulEquivProd {a b : ℕ} (hab : Nat.Coprime a b) :
    SL(2, ZMod (a * b)) ≃* SL(2, ZMod a) × SL(2, ZMod b) :=
  let e := ZMod.chineseRemainder hab
  { toFun := fun g ↦
      (Matrix.SpecialLinearGroup.map ((RingHom.fst (ZMod a) (ZMod b)).comp e.toRingHom) g,
       Matrix.SpecialLinearGroup.map ((RingHom.snd (ZMod a) (ZMod b)).comp e.toRingHom) g)
    invFun := fun p ↦ Matrix.SpecialLinearGroup.map e.symm.toRingHom
      ⟨Matrix.of fun i j ↦ (p.1 i j, p.2 i j), by
        have h1 : (Matrix.of fun i j ↦ (p.1 i j, p.2 i j)).det =
            ((p.1 : Matrix (Fin 2) (Fin 2) (ZMod a)).det,
             (p.2 : Matrix (Fin 2) (Fin 2) (ZMod b)).det) := by
          rw [Matrix.det_fin_two, Matrix.det_fin_two, Matrix.det_fin_two]; rfl
        rw [h1, p.1.prop, p.2.prop]; rfl⟩
    left_inv := fun _ ↦ Subtype.ext (Matrix.ext fun _ _ ↦ by
      simp only [sl_coe_map, Matrix.map_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
        RingHom.coe_comp, Function.comp_apply, RingHom.coe_fst, RingHom.coe_snd]
      exact e.symm_apply_apply _)
    right_inv := fun ⟨_, _⟩ ↦ Prod.ext
      (Subtype.ext (Matrix.ext fun _ _ ↦ by
        simp only [sl_coe_map, Matrix.map_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
          RingHom.coe_comp, Function.comp_apply, RingHom.coe_fst]
        exact congrArg Prod.fst (e.apply_symm_apply _)))
      (Subtype.ext (Matrix.ext fun _ _ ↦ by
        simp only [sl_coe_map, Matrix.map_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
          RingHom.coe_comp, Function.comp_apply, RingHom.coe_snd]
        exact congrArg Prod.snd (e.apply_symm_apply _)))
    map_mul' := fun _ _ ↦ Prod.ext (map_mul _ _ _) (map_mul _ _ _) }

private def sl2ZModCongr {a b : ℕ} (h : a = b) : SL(2, ZMod a) ≃* SL(2, ZMod b) where
  toFun := Matrix.SpecialLinearGroup.map (ZMod.ringEquivCongr h).toRingHom
  invFun := Matrix.SpecialLinearGroup.map (ZMod.ringEquivCongr h).symm.toRingHom
  left_inv _ := Subtype.ext (Matrix.ext fun _ _ ↦ by
    simp only [sl_coe_map, Matrix.map_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
      RingEquiv.symm_apply_apply])
  right_inv _ := Subtype.ext (Matrix.ext fun _ _ ↦ by
    simp only [sl_coe_map, Matrix.map_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
      RingEquiv.apply_symm_apply])
  map_mul' := map_mul _

private def sl2ZModPiEquivAuxN (e : ℕ → ℕ) :
    ∀ (n : ℕ) (S : Finset ℕ), S.card = n → (∀ q ∈ S, q.Prime) →
      Σ' (φ : SL(2, ZMod (∏ q ∈ S, q ^ e q)) ≃* (∀ q : S, SL(2, ZMod (q.1 ^ e q.1)))),
        ∀ q : S, (Pi.evalMonoidHom (fun r : S ↦ SL(2, ZMod (r.1 ^ e r.1))) q).comp φ.toMonoidHom =
          Matrix.SpecialLinearGroup.map
            (ZMod.castHom (Finset.dvd_prod_of_mem (fun r ↦ r ^ e r) q.2) (ZMod (q.1 ^ e q.1)))
  | 0, S, hcard, _ => by
    obtain rfl := Finset.card_eq_zero.mp hcard
    refine ⟨{
      toFun := fun _ q ↦ (Finset.notMem_empty q.1 q.2).elim
      invFun := fun _ ↦ 1
      left_inv := fun _ ↦ Subtype.ext (Matrix.ext fun _ _ ↦ by
        have : Subsingleton (ZMod (∏ q ∈ (∅ : Finset ℕ), q ^ e q)) := by
          rw [Finset.prod_empty]; infer_instance
        exact Subsingleton.elim _ _)
      right_inv := fun _ ↦ funext fun q ↦ (Finset.notMem_empty q.1 q.2).elim
      map_mul' := fun _ _ ↦ funext fun q ↦ (Finset.notMem_empty q.1 q.2).elim },
      fun q ↦ (Finset.notMem_empty q.1 q.2).elim⟩
  | n + 1, S, hcard, hS => by
    classical
    have hne : S.Nonempty := Finset.card_pos.mp (by omega : 0 < S.card)
    refine (fun q (hq : q ∈ S) ↦ ?_) (S.min' hne) (S.min'_mem hne)
    let S' := S.erase q
    have hS' : ∀ r ∈ S', r.Prime := fun r hr ↦ hS r (Finset.mem_of_mem_erase hr)
    obtain ⟨φ', hφ'⟩ := sl2ZModPiEquivAuxN e n S' (by rw [Finset.card_erase_of_mem hq, hcard]; simp) hS'
    have hcop : Nat.Coprime (q ^ e q) (∏ r ∈ S', r ^ e r) :=
      Nat.Coprime.pow_left _ (Nat.Coprime.prod_right fun r hr ↦ Nat.Coprime.pow_right _
        ((hS q hq).coprime_iff_not_dvd.mpr fun hd ↦
          (Finset.mem_erase.mp hr).1 ((Nat.prime_dvd_prime_iff_eq (hS q hq) (hS' r hr)).mp hd).symm))
    have hprod : ∏ r ∈ S, r ^ e r = q ^ e q * ∏ r ∈ S', r ^ e r :=
      (Finset.mul_prod_erase S (fun r ↦ r ^ e r) hq).symm
    let eProd := (sl2ZModCongr hprod).trans (sl2ZModMulEquivProd hcop)
    let eMid : SL(2, ZMod (q ^ e q)) × SL(2, ZMod (∏ r ∈ S', r ^ e r)) ≃*
        SL(2, ZMod (q ^ e q)) × (∀ r : S', SL(2, ZMod (r.1 ^ e r.1))) :=
      { toFun := fun p ↦ (p.1, φ' p.2)
        invFun := fun p ↦ (p.1, φ'.symm p.2)
        left_inv := fun ⟨_, p₂⟩ ↦ Prod.ext rfl (φ'.symm_apply_apply p₂)
        right_inv := fun ⟨_, p₂⟩ ↦ Prod.ext rfl (φ'.apply_symm_apply p₂)
        map_mul' := fun ⟨_, _⟩ ⟨_, _⟩ ↦ Prod.ext rfl (map_mul φ' _ _) }
    let eSplit : SL(2, ZMod (q ^ e q)) × (∀ r : S', SL(2, ZMod (r.1 ^ e r.1))) ≃*
        (∀ r : S, SL(2, ZMod (r.1 ^ e r.1))) :=
      { toFun := fun p r ↦ if h : r.1 = q then h ▸ p.1 else p.2 ⟨r.1, Finset.mem_erase.mpr ⟨h, r.2⟩⟩
        invFun := fun p ↦ (p ⟨q, hq⟩, fun r ↦ p ⟨r.1, Finset.mem_of_mem_erase r.2⟩)
        left_inv := fun ⟨_, _⟩ ↦ Prod.ext (by simp) (funext fun r ↦ by
          simp [(Finset.mem_erase.mp r.2).1])
        right_inv := fun _ ↦ funext fun ⟨r, hr⟩ ↦ by
          by_cases h : r = q
          · subst h; simp
          · simp [h]
        map_mul' := fun _ _ ↦ funext fun ⟨r, hr⟩ ↦ by
          by_cases h : r = q
          · subst h; simp
          · simp [h] }
    let φ := (eProd.trans eMid).trans eSplit
    refine ⟨φ, fun r ↦ MonoidHom.ext fun g ↦ ?_⟩
    have : NeZero (∏ t ∈ S, t ^ e t) :=
      ⟨Finset.prod_ne_zero_iff.mpr fun t ht ↦ pow_ne_zero _ (hS t ht).ne_zero⟩
    by_cases h : r.1 = q
    · subst h
      rw [show ((Pi.evalMonoidHom (fun t : S ↦ SL(2, ZMod (t.1 ^ e t.1))) r).comp φ.toMonoidHom) g =
          (eProd g).1 by simp [φ, eSplit, eMid]]
      let f : ZMod (∏ t ∈ S, t ^ e t) →+* ZMod (r.1 ^ e r.1) :=
        ((RingHom.fst (ZMod (r.1 ^ e r.1)) (ZMod (∏ t ∈ S', t ^ e t))).comp
          (ZMod.chineseRemainder hcop).toRingHom).comp (ZMod.ringEquivCongr hprod).toRingHom
      have hf : f = ZMod.castHom (Finset.dvd_prod_of_mem (fun t ↦ t ^ e t) r.2) (ZMod (r.1 ^ e r.1)) :=
        Subsingleton.elim _ _
      exact Subtype.ext (Matrix.ext fun i j ↦ congrArg (fun φr : ZMod (∏ t ∈ S, t ^ e t) →+*
        ZMod (r.1 ^ e r.1) ↦ φr (g i j)) hf)
    · have hrS : r.1 ∈ S' := Finset.mem_erase.mpr ⟨h, r.2⟩
      rw [show ((Pi.evalMonoidHom (fun t : S ↦ SL(2, ZMod (t.1 ^ e t.1))) r).comp φ.toMonoidHom) g =
          ((Pi.evalMonoidHom (fun t : S' ↦ SL(2, ZMod (t.1 ^ e t.1))) ⟨r.1, hrS⟩).comp φ'.toMonoidHom)
            (eProd g).2 by simp [φ, eSplit, eMid, h], hφ' ⟨r.1, hrS⟩]
      let f : ZMod (∏ t ∈ S, t ^ e t) →+* ZMod (r.1 ^ e r.1) :=
        ((ZMod.castHom (Finset.dvd_prod_of_mem (fun t ↦ t ^ e t) hrS) (ZMod (r.1 ^ e r.1))).comp
          ((RingHom.snd (ZMod (q ^ e q)) (ZMod (∏ t ∈ S', t ^ e t))).comp
            (ZMod.chineseRemainder hcop).toRingHom)).comp (ZMod.ringEquivCongr hprod).toRingHom
      have hf : f = ZMod.castHom (Finset.dvd_prod_of_mem (fun t ↦ t ^ e t) r.2) (ZMod (r.1 ^ e r.1)) :=
        Subsingleton.elim _ _
      exact Subtype.ext (Matrix.ext fun i j ↦ congrArg (fun φr : ZMod (∏ t ∈ S, t ^ e t) →+*
        ZMod (r.1 ^ e r.1) ↦ φr (g i j)) hf)

private def sl2ZModPiEquivAux (e : ℕ → ℕ) (S : Finset ℕ) (hS : ∀ q ∈ S, q.Prime) :
    Σ' (φ : SL(2, ZMod (∏ q ∈ S, q ^ e q)) ≃* (∀ q : S, SL(2, ZMod (q.1 ^ e q.1)))),
      ∀ q : S, (Pi.evalMonoidHom (fun r : S ↦ SL(2, ZMod (r.1 ^ e r.1))) q).comp φ.toMonoidHom =
        Matrix.SpecialLinearGroup.map
          (ZMod.castHom (Finset.dvd_prod_of_mem (fun r ↦ r ^ e r) q.2) (ZMod (q.1 ^ e q.1))) :=
  sl2ZModPiEquivAuxN e S.card S rfl hS

/-- Goursat's lemma for `GL(2, ZMod (M₀ * ∏ q ∈ S, q ^ e q))`: if the reduction mod every
`q ∈ S` contains `SL(2, ZMod q)` and every prime factor of `M₀` is `< q`, then the kernel
of `SL(2) → SL(2, ZMod M₀)` lies in `G`. -/
theorem goursat_gl2_sl_kernel {M₀ : ℕ} (hM₀ : 1 ≤ M₀) {S : Finset ℕ} {e : ℕ → ℕ}
    (hS : ∀ q ∈ S, q.Prime ∧ 5 ≤ q ∧ 1 ≤ e q)
    (hlt : ∀ q ∈ S, ∀ p : ℕ, p.Prime → p ∣ M₀ → p < q)
    (G : Subgroup (GL (Fin 2) (ZMod (M₀ * ∏ q ∈ S, q ^ e q))))
    (hsurj : ∀ q (hq : q ∈ S), ∀ s : SL(2, ZMod q),
      s.toGL ∈ G.map (Matrix.GeneralLinearGroup.map (ZMod.castHom
        (dvd_trans (dvd_pow_self q (Nat.pos_iff_ne_zero.mp (hS q hq).2.2))
          (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun r ↦ r ^ e r) hq) M₀)) (ZMod q)))) :
    ∀ s : SL(2, ZMod (M₀ * ∏ q ∈ S, q ^ e q)),
      Matrix.SpecialLinearGroup.map (ZMod.castHom (dvd_mul_right M₀ _) (ZMod M₀)) s = 1 →
      s.toGL ∈ G := by
  let N_S := ∏ q ∈ S, q ^ e q
  have : NeZero N_S := ⟨Finset.prod_ne_zero_iff.mpr fun q hq ↦ pow_ne_zero _ (hS q hq).1.ne_zero⟩
  have : NeZero (M₀ * N_S) := ⟨mul_ne_zero (by omega) NeZero.out⟩
  have hM₀_cop : Nat.Coprime M₀ N_S := Nat.Coprime.prod_right fun q hq ↦ Nat.Coprime.pow_right _
    ((hS q hq).1.coprime_iff_not_dvd.mpr fun hqm₀ ↦ Nat.lt_irrefl q (hlt q hq q (hS q hq).1 hqm₀)).symm
  let L : Subgroup (SL(2, ZMod (M₀ * N_S))) := G.comap Matrix.SpecialLinearGroup.toGL
  have hL_surj (q : ℕ) (hq : q ∈ S) :
      L.map (Matrix.SpecialLinearGroup.map (ZMod.castHom
        (dvd_trans (dvd_pow_self q (Nat.pos_iff_ne_zero.mp (hS q hq).2.2))
          (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun r ↦ r ^ e r) hq) M₀)) (ZMod q))) = ⊤ := by
    have : Fact q.Prime := ⟨(hS q hq).1⟩
    rw [eq_top_iff, ← sl2_commutator_eq_top (hS q hq).2.1, commutator_def, Subgroup.commutator_le]
    intro a _ b _
    have hcast_dvd := dvd_trans (dvd_pow_self q (Nat.pos_iff_ne_zero.mp (hS q hq).2.2))
      (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun r ↦ r ^ e r) hq) M₀)
    obtain ⟨ga, hga, hga_eq⟩ := Subgroup.mem_map.mp (hsurj q hq a)
    obtain ⟨gb, hgb, hgb_eq⟩ := Subgroup.mem_map.mp (hsurj q hq b)
    have hdet1 : ((⁅ga, gb⁆ : GL (Fin 2) (ZMod (M₀ * N_S))).val :
        Matrix (Fin 2) (Fin 2) (ZMod (M₀ * N_S))).det = 1 := by
      have h1 : Matrix.GeneralLinearGroup.det ⁅ga, gb⁆ = 1 := by
        rw [map_commutatorElement, commutatorElement_def, mul_comm ga.det gb.det,
          mul_inv_cancel_right, mul_inv_cancel]
      simpa [← Matrix.GeneralLinearGroup.val_det_apply] using congrArg Units.val h1
    let cSL : SL(2, ZMod (M₀ * N_S)) :=
      ⟨(⁅ga, gb⁆ : GL (Fin 2) (ZMod (M₀ * N_S))).val, hdet1⟩
    have hcSL_L : cSL ∈ L := by
      change cSL.toGL ∈ G
      rw [show cSL.toGL = ⁅ga, gb⁆ from Units.ext rfl, commutatorElement_def]
      exact G.mul_mem (G.mul_mem (G.mul_mem hga hgb) (G.inv_mem hga)) (G.inv_mem hgb)
    refine Subgroup.mem_map.mpr ⟨cSL, hcSL_L, Subtype.ext (Matrix.ext fun i j ↦ ?_)⟩
    have hgl_eq : Matrix.GeneralLinearGroup.map (ZMod.castHom hcast_dvd (ZMod q)) ⁅ga, gb⁆ =
        (⁅a, b⁆ : SL(2, ZMod q)).toGL := by
      rw [map_commutatorElement, hga_eq, hgb_eq, ← map_commutatorElement Matrix.SpecialLinearGroup.toGL a b]
    exact congrArg (fun x : GL (Fin 2) (ZMod q) ↦ (x : Matrix (Fin 2) (Fin 2) (ZMod q)) i j) hgl_eq
  obtain ⟨φS, hφS⟩ := sl2ZModPiEquivAux e S fun q hq ↦ (hS q hq).1
  let eCRT : SL(2, ZMod (M₀ * N_S)) ≃* SL(2, ZMod M₀) × (∀ q : S, SL(2, ZMod (q.1 ^ e q.1))) :=
    (sl2ZModMulEquivProd hM₀_cop).trans (MulEquiv.prodCongr (MulEquiv.refl _) φS)
  let H₀ : Subgroup (∀ q : S, SL(2, ZMod (q.1 ^ e q.1))) :=
    (L.map eCRT.toMonoidHom).comap (MonoidHom.inr _ _)
  have hc1 : ((RingHom.fst (ZMod M₀) (ZMod N_S)).comp (ZMod.chineseRemainder hM₀_cop).toRingHom) =
      ZMod.castHom (dvd_mul_right M₀ N_S) (ZMod M₀) := Subsingleton.elim _ _
  have hH₀_surj (q : S) : H₀.map ((Matrix.SpecialLinearGroup.map
      (ZMod.castHom (dvd_pow_self q.1 (by have := (hS q.1 q.2).2.2; omega)) (ZMod q.1))).comp
        (Pi.evalMonoidHom (fun r : S ↦ SL(2, ZMod (r.1 ^ e r.1))) q)) = ⊤ := by
    have : Fact q.1.Prime := ⟨(hS q.1 q.2).1⟩
    have hq5 := (hS q.1 q.2).2.1
    let πq : SL(2, ZMod (M₀ * N_S)) →* SL(2, ZMod M₀) × SL(2, ZMod q.1) :=
      (Matrix.SpecialLinearGroup.map (ZMod.castHom (dvd_mul_right M₀ N_S) (ZMod M₀))).prod
        (Matrix.SpecialLinearGroup.map (ZMod.castHom
          (dvd_trans (dvd_pow_self q.1 (Nat.pos_iff_ne_zero.mp (hS q.1 q.2).2.2))
            (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun r ↦ r ^ e r) q.2) M₀)) (ZMod q.1)))
    have hπq_surj : (L.map πq).map (MonoidHom.snd _ _) = ⊤ := by
      rw [Subgroup.map_map]
      exact (show (MonoidHom.snd (SL(2, ZMod M₀)) (SL(2, ZMod q.1))).comp πq = _ from rfl) ▸
        hL_surj q.1 q.2
    have : NeZero M₀ := ⟨by omega⟩
    have hndvd : ¬ q.1 ∣ Nat.card (SL(2, ZMod M₀)) := fun hdvd ↦
      card_gl2_zmod_not_dvd hq5 hM₀ (hlt q.1 q.2) (dvd_trans hdvd (natCard_sl2_dvd_gl2 M₀))
    have hsingle := goursat_sl2_single hq5 hndvd (L.map πq) hπq_surj
    refine eq_top_iff.mpr fun s _ ↦ ?_
    obtain ⟨u, huL, hu_eq⟩ := Subgroup.mem_map.mp (hsingle s)
    have heCRT1 : (eCRT u).1 = 1 := by
      change Matrix.SpecialLinearGroup.map _ u = 1
      rw [hc1]; exact congrArg Prod.fst hu_eq
    have heCRT2_mem : (eCRT u).2 ∈ H₀ := by
      change (1, (eCRT u).2) ∈ L.map eCRT.toMonoidHom
      rw [← heCRT1]; exact Subgroup.mem_map.mpr ⟨u, huL, rfl⟩
    refine Subgroup.mem_map.mpr ⟨(eCRT u).2, heCRT2_mem, ?_⟩
    dsimp only [MonoidHom.comp_apply, Pi.evalMonoidHom_apply]
    have hcomp_q : (φS (sl2ZModMulEquivProd hM₀_cop u).2) q =
        Matrix.SpecialLinearGroup.map
          (ZMod.castHom (Finset.dvd_prod_of_mem (fun r ↦ r ^ e r) q.2) (ZMod (q.1 ^ e q.1)))
          (sl2ZModMulEquivProd hM₀_cop u).2 :=
      congrArg (fun f : SL(2, ZMod N_S) →* SL(2, ZMod (q.1 ^ e q.1)) ↦
        f ((sl2ZModMulEquivProd hM₀_cop u).2)) (hφS q)
    change Matrix.SpecialLinearGroup.map _ ((φS (sl2ZModMulEquivProd hM₀_cop u).2) q) = s
    have hs_eq : Matrix.SpecialLinearGroup.map (ZMod.castHom
        (dvd_trans (dvd_pow_self q.1 (Nat.pos_iff_ne_zero.mp (hS q.1 q.2).2.2))
          (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun r ↦ r ^ e r) q.2) M₀)) (ZMod q.1)) u = s :=
      congrArg Prod.snd hu_eq
    rw [hcomp_q, ← hs_eq]
    refine Subtype.ext (Matrix.ext fun i j ↦ ?_)
    have hc2 : ((RingHom.snd (ZMod M₀) (ZMod N_S)).comp (ZMod.chineseRemainder hM₀_cop).toRingHom) =
        ZMod.castHom (dvd_mul_left N_S M₀) (ZMod N_S) := Subsingleton.elim _ _
    have hc3 : ((ZMod.castHom (dvd_pow_self q.1 (Nat.pos_iff_ne_zero.mp (hS q.1 q.2).2.2)) (ZMod q.1)).comp
        (ZMod.castHom (Finset.dvd_prod_of_mem (fun r ↦ r ^ e r) q.2) (ZMod (q.1 ^ e q.1)))).comp
          (ZMod.castHom (dvd_mul_left N_S M₀) (ZMod N_S)) =
        ZMod.castHom (dvd_trans (dvd_pow_self q.1 (Nat.pos_iff_ne_zero.mp (hS q.1 q.2).2.2))
          (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun r ↦ r ^ e r) q.2) M₀)) (ZMod q.1) :=
      Subsingleton.elim _ _
    change (ZMod.castHom (dvd_pow_self q.1 (Nat.pos_iff_ne_zero.mp (hS q.1 q.2).2.2)) (ZMod q.1))
      ((ZMod.castHom (Finset.dvd_prod_of_mem (fun r ↦ r ^ e r) q.2) (ZMod (q.1 ^ e q.1)))
        ((Matrix.SpecialLinearGroup.map ((RingHom.snd (ZMod M₀) (ZMod N_S)).comp
          (ZMod.chineseRemainder hM₀_cop).toRingHom) u : Matrix (Fin 2) (Fin 2) (ZMod N_S)) i j)) = _
    rw [hc2]
    simp only [sl_coe_map, Matrix.map_apply]
    exact congrArg (fun f : ZMod (M₀ * N_S) →+* ZMod q.1 ↦
      f ((u : Matrix (Fin 2) (Fin 2) (ZMod (M₀ * N_S))) i j)) hc3
  have hH₀_top : H₀ = ⊤ := goursat_sl2_product hS H₀ hH₀_surj
  intro s hs
  have hs1 : (eCRT s).1 = 1 := by
    change Matrix.SpecialLinearGroup.map _ s = 1; rw [hc1]; exact hs
  have hs_map : eCRT s ∈ L.map eCRT.toMonoidHom :=
    (show eCRT s = (1, (eCRT s).2) from Prod.ext hs1 rfl) ▸
      (show (1, (eCRT s).2) ∈ L.map eCRT.toMonoidHom by
        change (eCRT s).2 ∈ H₀; rw [hH₀_top]; exact Subgroup.mem_top _)
  obtain ⟨u, huL, hu_eq⟩ := Subgroup.mem_map.mp hs_map
  exact eCRT.injective hu_eq ▸ huL

end SimplicityAndGoursat

end Kummer.Serre
