/-
Copyright (c) 2026 Kummer Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Kummer.External
public import Kummer.Preliminaries.PadicElliptic
public import Kummer.Preliminaries.TwoDescentAndCM
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.RingTheory.AdjoinRoot
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.TwoTorsion
import TauCeti.NumberTheory.Padics.PadicIntegers

/-!
# Section 2: Local p-adic structure and density on quadratic twists

This file formalizes the local results of Section 2:
- `ramifiedGoodSubgroup` and Lemma 2.2 (`twice_mem_ramifiedGoodSubgroup`),
- `ramifiedGoodSubgroupEquivPadicInt` (`p ≥ 5` good reduction, and `p = 3` for `cmCurve`),
- Lemma 2.3 (`lemma_2_3`, `lemma_2_3_split`, `lemma_2_3_of_equiv`),
- `cmCurveQ2Structure` (`p = 2` structure of `cmCurve.twistCurve d`),
- Lemma 2.4 (`lemma_2_4` and `lemma_2_4_dense`),
- Proposition 2.5 (`prop_2_5_of_twoTorsion`, zero external classes) covering `5 ≤ p` with
  good reduction and a rational 2-torsion point, and ALL primes `p` including
  `p = 2, 3, 5, 7` for `cmCurve` (the general ramified-twist theorem and full Proposition 2.5
  live unconditionally in `Kummer.Section2.Pannekoek`),
- Lemma 2.6 (`lemma_2_6`, `lemma_2_6_ker`).
-/

open WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical

public section

namespace Kummer

/-! ### Helper equivalences and basic p-adic / point lemmas -/

section Helpers

section PointAddEquivOfEq

variable {F : Type*} [Field F] {W₁ W₂ : WeierstrassCurve F}

/-- Group isomorphism between affine point groups of equal Weierstrass curves over a field. -/
noncomputable def pointAddEquivOfEq (h : W₁ = W₂) :
    W₁.toAffine.Point ≃+ W₂.toAffine.Point where
  toFun P := by subst h; exact P
  invFun P := by subst h; exact P
  left_inv P := by subst h; rfl
  right_inv P := by subst h; rfl
  map_add' P Q := by subst h; rfl

lemma pointAddEquivOfEq_zero (h : W₁ = W₂) :
    pointAddEquivOfEq h 0 = 0 := by
  subst h; rfl

lemma pointAddEquivOfEq_some (h : W₁ = W₂) (x y : F) (hns : W₁.toAffine.Nonsingular x y) :
    pointAddEquivOfEq h (.some x y hns) = .some x y (h ▸ hns) := by
  subst h; rfl

@[simp]
lemma pointAddEquivOfEq_apply_symm (h₁ : W₁ = W₂) (h₂ : W₂ = W₁) (P : W₂.toAffine.Point) :
    pointAddEquivOfEq h₁ (pointAddEquivOfEq h₂ P) = P := by
  subst h₁; rfl

@[simp]
lemma pointAddEquivOfEq_xCoord (h : W₁ = W₂) (P : W₁.toAffine.Point) :
    (pointAddEquivOfEq h P).xCoord = P.xCoord := by
  subst h; rfl

private noncomputable def pointAddEquivOfEqDec (d₁ d₂ : DecidableEq F)
    (h : W₁ = W₂) :
    @AddEquiv W₁.toAffine.Point W₂.toAffine.Point
      (@WeierstrassCurve.Affine.Point.instAdd F _ W₁.toAffine d₁)
      (@WeierstrassCurve.Affine.Point.instAdd F _ W₂.toAffine d₂) := by
  subst h
  obtain rfl := Subsingleton.elim d₁ d₂
  exact @AddEquiv.refl W₁.toAffine.Point (@WeierstrassCurve.Affine.Point.instAdd F _ W₁.toAffine d₁)

end PointAddEquivOfEq

section TwoTorsionHelpers

variable {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) (E : EllipticModelℤ) (d : F)
include h2

/-- Every nonzero point in `torsionSubgroup (E.twistCurve d) 2` has `y = 0` when `Char ≠ 2`. -/
lemma twoTorsion_some_eq {x y : F} (hns : (E.twistCurve d).toAffine.Nonsingular x y)
    (h2T : (2 : ℕ) • (Point.some x y hns : (E.twistCurve d).toAffine.Point) = 0) :
    y = 0 := by
  rw [two_nsmul, Point.some_add_self_eq_zero_iff hns] at h2T
  simp only [EllipticModelℤ.twistCurve, WeierstrassCurve.Affine.evalEval_polynomialY,
    zero_mul, add_zero] at h2T
  exact (mul_eq_zero.mp h2T).resolve_left h2

lemma twoTorsion_card_le_four {T₁ T₂ T₃ : (E.twistCurve d).toAffine.Point}
    (h1 : T₁ ∈ torsionSubgroup (E.twistCurve d) 2)
    (h2T : T₂ ∈ torsionSubgroup (E.twistCurve d) 2)
    (h3 : T₃ ∈ torsionSubgroup (E.twistCurve d) 2)
    (h10 : T₁ ≠ 0) (h20 : T₂ ≠ 0) (h12 : T₁ ≠ T₂) :
    T₃ = 0 ∨ T₃ = T₁ ∨ T₃ = T₂ ∨ T₃ = T₁ + T₂ := by
  by_cases h30 : T₃ = 0
  · exact Or.inl h30
  have h120 : T₁ + T₂ ≠ 0 := fun hsum ↦ h12 <| by
    have hT2 : (T₂ : (E.twistCurve d).toAffine.Point) + T₂ = 0 := by rw [← two_smul ℕ]; exact h2T
    rw [eq_neg_of_add_eq_zero_left hsum, (eq_neg_of_add_eq_zero_left hT2).symm]
  have h12_1 : T₁ + T₂ ≠ T₁ := fun h ↦ h20 (by simpa using congrArg (· - T₁) h)
  have h12_2 : T₁ + T₂ ≠ T₂ := fun h ↦ h10 (by simpa using congrArg (· - T₂) h)
  have hx_eq : ∀ {P Q : (E.twistCurve d).toAffine.Point},
      P ∈ torsionSubgroup (E.twistCurve d) 2 → Q ∈ torsionSubgroup (E.twistCurve d) 2 →
      P ≠ 0 → Q ≠ 0 → P.xCoord = Q.xCoord → P = Q := by
    intro P Q hP hQ hP0 hQ0 hx
    rcases P with _ | ⟨xp, yp, hnp⟩; · exact absurd rfl hP0
    rcases Q with _ | ⟨xq, yq, hnq⟩; · exact absurd rfl hQ0
    obtain rfl : yp = 0 := twoTorsion_some_eq h2 E d hnp hP
    obtain rfl : yq = 0 := twoTorsion_some_eq h2 E d hnq hQ
    obtain rfl : xp = xq := by simpa using hx
    rfl
  let cubic : Polynomial F := Polynomial.X ^ 3 +
    Polynomial.C ((E.a : F) * d ^ 2) * Polynomial.X + Polynomial.C ((E.b : F) * d ^ 3)
  have hdeg : cubic.natDegree = 3 := by dsimp [cubic]; compute_degree!
  have hcubic_ne : cubic ≠ 0 := fun hc0 ↦ by simp [hc0] at hdeg
  have hroot : ∀ {P : (E.twistCurve d).toAffine.Point},
      P ∈ torsionSubgroup (E.twistCurve d) 2 → P ≠ 0 → cubic.IsRoot P.xCoord := by
    intro P hP hP0
    rcases P with _ | ⟨xp, yp, hnp⟩; · exact absurd rfl hP0
    have hyp : yp = 0 := twoTorsion_some_eq h2 E d hnp hP
    have heq := hnp.left
    simp only [EllipticModelℤ.twistCurve, WeierstrassCurve.Affine.equation_iff, hyp] at heq
    simp only [Polynomial.IsRoot, cubic, Point.xCoord_some, Polynomial.eval_add,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C]
    linear_combination -heq
  have h12_mem := (torsionSubgroup (E.twistCurve d) 2).add_mem h1 h2T
  have hx12 : T₁.xCoord ≠ T₂.xCoord := fun h ↦ h12 (hx_eq h1 h2T h10 h20 h)
  have hx1_12 : T₁.xCoord ≠ (T₁ + T₂).xCoord := fun h ↦ h12_1.symm (hx_eq h1 h12_mem h10 h120 h)
  have hx2_12 : T₂.xCoord ≠ (T₁ + T₂).xCoord := fun h ↦ h12_2.symm (hx_eq h2T h12_mem h20 h120 h)
  let S : Finset F := {T₁.xCoord, T₂.xCoord, (T₁ + T₂).xCoord}
  have hScard : S.card = 3 := by simp [S, hx12, hx1_12, hx2_12]
  have hSsub : S ⊆ cubic.roots.toFinset := by
    intro x hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hcubic_ne]
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact hroot h1 h10
    · exact hroot h2T h20
    · exact hroot h12_mem h120
  have hcard_le : cubic.roots.toFinset.card ≤ 3 :=
    (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans_eq hdeg)
  have hSeq : S = cubic.roots.toFinset := Finset.eq_of_subset_of_card_le hSsub (by omega)
  have hx3_mem : T₃.xCoord ∈ S := by
    rw [hSeq, Multiset.mem_toFinset, Polynomial.mem_roots hcubic_ne]; exact hroot h3 h30
  simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx3_mem
  rcases hx3_mem with hx | hx | hx
  · exact Or.inr (Or.inl (hx_eq h3 h1 h30 h10 hx))
  · exact Or.inr (Or.inr (Or.inl (hx_eq h3 h2T h30 h20 hx)))
  · exact Or.inr (Or.inr (Or.inr (hx_eq h3 h12_mem h30 h120 hx)))

end TwoTorsionHelpers

lemma cmCurve_double_xCoord {F : Type*} [Field F] {d : F}
    {x y : F} (hns : (cmCurve.twistCurve d).toAffine.Nonsingular x y)
    (hy0 : y ≠ 0) (hy_neg : ¬ (x = x ∧ y = (cmCurve.twistCurve d).toAffine.negY x y)) :
    let L := (cmCurve.twistCurve d).toAffine.slope x x y y
    let x₂ := (cmCurve.twistCurve d).toAffine.addX x x L
    x₂ = (x ^ 2 + d ^ 2) ^ 2 / (4 * y ^ 2) := by
  have hcurve : y ^ 2 = x ^ 3 - d ^ 2 * x := by
    have h := hns.left
    simp [cmCurve, EllipticModelℤ.twistCurve, WeierstrassCurve.Affine.equation_iff] at h
    linear_combination h
  have hne : y ≠ (cmCurve.twistCurve d).toAffine.negY x y := fun hy ↦ hy_neg ⟨rfl, hy⟩
  have hL : (cmCurve.twistCurve d).toAffine.slope x x y y = (3 * x ^ 2 - d ^ 2) / (2 * y) := by
    rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hne]; simp [cmCurve, EllipticModelℤ.twistCurve]; ring
  have hx₂ : (cmCurve.twistCurve d).toAffine.addX x x ((cmCurve.twistCurve d).toAffine.slope x x y y) =
      ((cmCurve.twistCurve d).toAffine.slope x x y y) ^ 2 - 2 * x := by
    simp [WeierstrassCurve.Affine.addX, cmCurve, EllipticModelℤ.twistCurve]; ring
  have h2 : (2 : F) ≠ 0 := fun h20 ↦ hne <| by
    simp only [cmCurve, EllipticModelℤ.twistCurve, WeierstrassCurve.Affine.negY, zero_mul, sub_zero]
    linear_combination y * h20
  have h4 : (4 : F) ≠ 0 := by rw [show (4 : F) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
  dsimp only
  rw [hx₂, hL]
  field_simp [hy0, h2, h4]
  linear_combination -32 * x * hcurve

section PointContEquivHelpers

variable {p : ℕ} [Fact p.Prime] {W₁ W₂ : WeierstrassCurve ℚ_[p]}

/-- Topological group isomorphism between p-adic affine point groups of equal Weierstrass
curves. -/
noncomputable def pointContinuousAddEquivOfEq (h : W₁ = W₂) :
    W₁.toAffine.Point ≃ₜ+ W₂.toAffine.Point :=
  { pointAddEquivOfEq h with
    continuous_toFun := by subst h; exact continuous_id
    continuous_invFun := by subst h; exact continuous_id }

/-- Applying `pointContinuousAddEquivOfEq` agrees with `AddEquiv.cast`. -/
lemma pointContinuousAddEquivOfEq_apply (h : W₁ = W₂) (P : W₁.toAffine.Point) :
    pointContinuousAddEquivOfEq h P =
      AddEquiv.cast (M := fun V : WeierstrassCurve ℚ_[p] ↦ V.toAffine.Point) h P := by
  subst h; rfl

end PointContEquivHelpers

/-- Product of two topological group isomorphisms. -/
noncomputable def prodContinuousAddEquiv {A B C D : Type*}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup D]
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C] [TopologicalSpace D]
    (e₁ : A ≃ₜ+ B) (e₂ : C ≃ₜ+ D) : (A × C) ≃ₜ+ (B × D) where
  toAddEquiv := e₁.toAddEquiv.prodCongr e₂.toAddEquiv
  continuous_toFun := (e₁.continuous.comp continuous_fst).prodMk (e₂.continuous.comp continuous_snd)
  continuous_invFun := (e₁.symm.continuous.comp continuous_fst).prodMk (e₂.symm.continuous.comp continuous_snd)

lemma twistCurve_baseChange_padicInt_eq (E : EllipticModelℤ) {p : ℕ} [Fact p.Prime]
    (d : ℤ_[p]) :
    ((E.twistCurve d) ⁄ ℚ_[p]) = E.twistCurve (d : ℚ_[p]) := by
  ext <;> simp [EllipticModelℤ.twistCurve]

lemma twistCurve_baseChange_field_eq (E : EllipticModelℤ) (K L : Type*) [Field K] [Field L]
    [Algebra K L] (d : K) :
    ((E.twistCurve d) ⁄ L) = E.twistCurve (algebraMap K L d) := by
  ext <;> simp [EllipticModelℤ.twistCurve]

lemma twistCurve_map_toZMod_eq (E : EllipticModelℤ) {p : ℕ} [Fact p.Prime]
    (d : ℤ_[p]) :
    (E.twistCurve d).map PadicInt.toZMod = E.twistCurve d.toZMod := by
  ext <;> simp [EllipticModelℤ.twistCurve]

lemma isClosed_of_isOpen_addSubgroup {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] {H : AddSubgroup G} (hH : IsOpen (H : Set G)) :
    IsClosed (H : Set G) :=
  AddSubgroup.isClosed_of_isOpen H hH

lemma isOpen_of_le_isOpen_addSubgroup {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] {U H : AddSubgroup G} (hUH : U ≤ H)
    (hU : IsOpen (U : Set G)) : IsOpen (H : Set G) := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  have hcoset : IsOpen ((fun y : G ↦ y - x) ⁻¹' (U : Set G)) :=
    hU.preimage (continuous_id.sub continuous_const)
  exact Filter.mem_of_superset (hcoset.mem_nhds (by simp)) fun y hy ↦ by
    simpa using H.add_mem (hUH hy) hx

lemma compactSpace_of_continuousAddEquiv {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    [TopologicalSpace G] [TopologicalSpace H] [CompactSpace H] (e : G ≃ₜ+ H) :
    CompactSpace G :=
  e.symm.toHomeomorph.compactSpace

/-- The additive subgroup `p ^ k • ℤ_[p]` of `ℤ_[p]`. -/
def padicIntPowSubgroup (p : ℕ) [Fact p.Prime] (k : ℕ) : AddSubgroup ℤ_[p] where
  carrier := {z : ℤ_[p] | ((p : ℤ_[p]) ^ k) ∣ z}
  zero_mem' := dvd_zero _
  add_mem' ha hb := dvd_add ha hb
  neg_mem' ha := dvd_neg.mpr ha

section PadicHelpers

variable {p : ℕ} [Fact p.Prime]

lemma padic_norm_natCast_eq_inv : ‖(p : ℚ_[p])‖ = (p : ℝ)⁻¹ :=
  Padic.norm_p

lemma padicInt_dvd_iff_norm_le (k : ℕ) (z : ℤ_[p]) :
    ((p : ℤ_[p]) ^ k) ∣ z ↔ ‖(z : ℚ_[p])‖ ≤ (p : ℝ) ^ (-(k : ℤ)) := by
  rw [← Ideal.mem_span_singleton, ← PadicInt.norm_le_pow_iff_mem_span_pow, PadicInt.norm_def]

lemma padic_norm_lt_one_iff_le_inv (x : ℚ_[p]) :
    ‖x‖ < 1 ↔ ‖x‖ ≤ (p : ℝ) ^ (-1 : ℤ) := by
  have hp : (1 : ℝ) < p := Nat.one_lt_cast.mpr (Fact.out : p.Prime).one_lt
  by_cases hx : x = 0
  · subst hx; simp
  · constructor
    · intro h
      rw [← zpow_zero (p : ℝ), ← neg_zero, Padic.norm_eq_zpow_neg_valuation hx,
        zpow_lt_zpow_iff_right₀ hp] at h
      exact (padic_norm_le_zpow_iff_le_valuation hx 1).mpr (by omega)
    · intro h
      exact lt_of_le_of_lt h (by rw [zpow_neg_one]; exact inv_lt_one_of_one_lt₀ hp)

lemma padic_norm_eq_inv_of_valuation_eq_one {d : ℚ_[p]}
    (hd : d ≠ 0) (hdv : d.valuation = 1) : ‖d‖ = (p : ℝ) ^ (-1 : ℤ) :=
  (padic_norm_eq_zpow_iff_valuation_eq hd 1).mpr hdv

lemma padic_norm_le_one_of_valuation_eq_one {d : ℚ_[p]}
    (hd : d ≠ 0) (hdv : d.valuation = 1) : ‖d‖ ≤ 1 :=
  le_of_lt (by rw [padic_norm_lt_one_iff_le_inv, padic_norm_eq_inv_of_valuation_eq_one hd hdv])

lemma padic_norm_lt_one_of_valuation_eq_one {d : ℚ_[p]}
    (hd : d ≠ 0) (hdv : d.valuation = 1) : ‖d‖ < 1 := by
  rw [padic_norm_lt_one_iff_le_inv, padic_norm_eq_inv_of_valuation_eq_one hd hdv]

lemma padic_one_le_norm_iff (x : ℚ_[p]) :
    1 ≤ ‖x‖ ↔ x ≠ 0 ∧ x.valuation ≤ 0 := by
  by_cases hx : x = 0
  · subst hx; simp
  · have hp : (1 : ℝ) < p := Nat.one_lt_cast.mpr (Fact.out : p.Prime).one_lt
    simp only [hx, ne_eq, not_false_eq_true, true_and]
    rw [Padic.norm_eq_zpow_neg_valuation hx, ← zpow_zero (p : ℝ), zpow_le_zpow_iff_right₀ hp]
    omega

lemma padic_norm_intCast_le_one (n : ℤ) : ‖(n : ℚ_[p])‖ ≤ 1 :=
  PadicInt.norm_le_one (n : ℤ_[p])

private lemma padic_norm_mul_le_one {a b : ℚ_[p]}
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) : ‖a * b‖ ≤ 1 := by
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg b) ha).trans hb

private lemma norm_add_lt {a b : ℚ_[p]} {c : ℝ} (ha : ‖a‖ < c) (hb : ‖b‖ < c) : ‖a + b‖ < c :=
  (IsUltrametricDist.norm_add_le_max a b).trans_lt (max_lt ha hb)

private lemma norm_add_le_one {a b : ℚ_[p]} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) : ‖a + b‖ ≤ 1 :=
  (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)

private lemma norm_add_eq_left_of_lt {a b : ℚ_[p]} (h : ‖b‖ < ‖a‖) : ‖a + b‖ = ‖a‖ :=
  (IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (ne_of_gt h)).trans (max_eq_left_of_lt h)

lemma padicInt_isUnit_iff_norm_eq_one (z : ℤ_[p]) :
    IsUnit z ↔ ‖(z : ℚ_[p])‖ = 1 := by
  rw [PadicInt.isUnit_iff, PadicInt.norm_def]

lemma padicInt_toZMod_eq_zero_iff (z : ℤ_[p]) :
    z.toZMod = 0 ↔ ¬ IsUnit z := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod]
  exact IsLocalRing.mem_maximalIdeal z

private lemma toZMod_eq_zero_iff_norm_lt_one (z : ℤ_[p]) :
    z.toZMod = 0 ↔ ‖(z : ℚ_[p])‖ < 1 := by
  rw [padicInt_toZMod_eq_zero_iff, PadicInt.not_isUnit_iff, PadicInt.norm_def]

private lemma toZMod_ne_zero_of_norm_eq_one {z : ℤ_[p]} (h : ‖(z : ℚ_[p])‖ = 1) :
    z.toZMod ≠ 0 := by
  rw [ne_eq, padicInt_toZMod_eq_zero_iff, padicInt_isUnit_iff_norm_eq_one]
  exact not_not.mpr h

lemma padic_norm_intCast_eq_one_of_not_dvd {n : ℤ}
    (hn : ¬ ((p : ℤ) ∣ n)) : ‖(n : ℚ_[p])‖ = 1 :=
  PadicInt.isUnit_iff.mp (PadicInt.isUnit_intCast_iff.mpr hn)

lemma padic_norm_ofNat_eq_one_of_not_dvd {n : ℕ}
    (hn : ¬ (p ∣ n)) : ‖(n : ℚ_[p])‖ = 1 :=
  PadicInt.isUnit_iff.mp (PadicInt.isUnit_natCast_iff.mpr hn)

lemma padicInt_isUnit_iff_not_prime_dvd (z : ℤ_[p]) :
    IsUnit z ↔ ¬ ((p : ℤ_[p]) ∣ z) :=
  (not_iff_comm.mp PadicInt.not_isUnit_iff_dvd).symm

lemma padicInt_isUnit_natCast_of_not_dvd {n : ℕ}
    (hn : ¬ (p ∣ n)) : IsUnit (n : ℤ_[p]) :=
  PadicInt.isUnit_natCast_iff.mpr hn

lemma padicInt_isUnit_two (hp2 : p ≠ 2) : IsUnit (2 : ℤ_[p]) :=
  PadicInt.isUnit_two hp2

lemma padicInt_norm_eq_zpow_neg_valuation {z : ℤ_[p]} (hz : z ≠ 0) :
    ‖(z : ℚ_[p])‖ = (p : ℝ) ^ (-(z.valuation : ℤ)) :=
  PadicInt.norm_eq_zpow_neg_valuation hz

lemma padicInt_closed_addSubgroup_eq_pow
    (H : AddSubgroup ℤ_[p]) (hH_closed : IsClosed (H : Set ℤ_[p])) (hH_ne : H ≠ ⊥) :
    ∃ k : ℕ, (H : Set ℤ_[p]) = {z : ℤ_[p] | ((p : ℤ_[p]) ^ k) ∣ z} := by
  have hp1 : (1 : ℝ) < p := Nat.one_lt_cast.mpr (Fact.out : p.Prime).one_lt
  have hex : ∃ n : ℕ, ∃ z ∈ H, z ≠ 0 ∧ z.valuation = n := by
    by_contra h
    push Not at h
    exact hH_ne (eq_bot_iff.mpr fun z hz ↦ by by_contra hz0; exact h z.valuation z hz hz0 rfl)
  let k : ℕ := Nat.find hex
  obtain ⟨z₀, hz₀H, hz₀_ne, hz₀_val⟩ := Nat.find_spec hex
  have hk_min : ∀ z ∈ H, z ≠ 0 → k ≤ z.valuation := fun z hzH hz0 ↦
    Nat.find_min' hex ⟨z, hzH, hz0, rfl⟩
  refine ⟨k, Set.Subset.antisymm ?_ ?_⟩
  · intro x hxH
    by_cases hx0 : x = 0
    · subst hx0; exact dvd_zero _
    · have hk_le : k ≤ x.valuation := hk_min x hxH hx0
      change ((p : ℤ_[p]) ^ k) ∣ x
      rw [padicInt_dvd_iff_norm_le, padicInt_norm_eq_zpow_neg_valuation hx0,
        zpow_le_zpow_iff_right₀ hp1]
      omega
  · rintro _ ⟨w, rfl⟩
    let u := PadicInt.unitCoeff hz₀_ne
    have hk_eq : z₀.valuation = k := hz₀_val
    have hz₀_eq : (p : ℤ_[p]) ^ k * (u : ℤ_[p]) = z₀ := by
      rw [← hk_eq, mul_comm]; exact (PadicInt.unitCoeff_spec hz₀_ne).symm
    let q : ℤ_[p] := (u⁻¹ : ℤ_[p]ˣ) * w
    have hdense : Dense (Set.range (fun n : ℤ ↦ n • (1 : ℤ_[p]))) :=
      (dense_range_zsmul_padicInt_iff (1 : ℤ_[p])).mpr isUnit_one
    have hmul_cont : Continuous (fun y : ℤ_[p] ↦ z₀ * y) := continuous_const.mul continuous_id
    have hmem : z₀ * q ∈ (H : Set ℤ_[p]) := by
      have hcl : z₀ * q ∈ closure ((fun y : ℤ_[p] ↦ z₀ * y) '' Set.range (fun n : ℤ ↦ n • (1 : ℤ_[p]))) := by
        have hsub := image_closure_subset_closure_image hmul_cont (s := Set.range (fun n : ℤ ↦ n • (1 : ℤ_[p])))
        rw [hdense.closure_eq] at hsub
        exact hsub ⟨q, Set.mem_univ q, rfl⟩
      exact closure_minimal (by
        rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
        simpa [zsmul_eq_mul, mul_comm] using H.zsmul_mem hz₀H n) hH_closed hcl
    have hq_eq : z₀ * q = (p : ℤ_[p]) ^ k * w := by
      rw [← hz₀_eq]; dsimp [q]
      rw [mul_assoc, ← mul_assoc (u : ℤ_[p]), Units.mul_inv, one_mul]
    simpa [hq_eq] using hmem

/-- Continuous group automorphism of `ℤ_[p]` given by multiplication by a unit. -/
noncomputable def mulUnitContinuousAddEquiv {u : ℤ_[p]} (hu : IsUnit u) :
    ℤ_[p] ≃ₜ+ ℤ_[p] where
  toFun z := u * z
  invFun z := (↑(hu.unit⁻¹) : ℤ_[p]) * z
  left_inv z := by dsimp only; rw [← mul_assoc, hu.val_inv_mul, one_mul]
  right_inv z := by dsimp only; rw [← mul_assoc, hu.mul_val_inv, one_mul]
  map_add' x y := mul_add u x y
  continuous_toFun := continuous_const.mul continuous_id
  continuous_invFun := continuous_const.mul continuous_id

/-- Topological group isomorphism from `ℤ_[p]` onto `padicIntPowSubgroup p k`. -/
noncomputable def mulPowContinuousAddEquiv (k : ℕ) :
    ℤ_[p] ≃ₜ+ padicIntPowSubgroup p k := by
  have hp0 : ((p : ℤ_[p]) ^ k) ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  let e : ℤ_[p] ≃+ padicIntPowSubgroup p k :=
    { toFun := fun x ↦ ⟨(p : ℤ_[p]) ^ k * x, ⟨x, rfl⟩⟩
      invFun := fun z ↦ Classical.choose z.2
      left_inv := fun x ↦ mul_left_cancel₀ hp0
        (Classical.choose_spec (⟨x, rfl⟩ : ((p : ℤ_[p]) ^ k) ∣ (p : ℤ_[p]) ^ k * x)).symm
      right_inv := fun z ↦ Subtype.ext (Classical.choose_spec z.2).symm
      map_add' := fun x y ↦ by ext; simp [mul_add] }
  have hcont : Continuous e := Continuous.subtype_mk (continuous_const.mul continuous_id) _
  exact
    { toAddEquiv := e
      continuous_toFun := hcont
      continuous_invFun := hcont.homeoOfEquivCompactToT2.symm.continuous }

lemma isOpen_padicInt_pow_dvd (k : ℕ) :
    IsOpen (padicIntPowSubgroup p k : Set ℤ_[p]) := by
  have hset : (padicIntPowSubgroup p k : Set ℤ_[p]) =
      (IsLocalRing.maximalIdeal ℤ_[p] ^ k : Ideal ℤ_[p]) := by
    ext z
    change ((p : ℤ_[p]) ^ k) ∣ z ↔ z ∈ IsLocalRing.maximalIdeal ℤ_[p] ^ k
    rw [padicInt_dvd_iff_norm_le, mem_maximalIdeal_pow_iff_norm_coe_le]
  rw [hset]
  exact (isClopen_maximalIdeal_pow k).isOpen

end PadicHelpers

end Helpers

/-! ### Section 1: Ramified good-reduction subgroup and Lemma 2.2 -/

section RamifiedGoodSubgroup

private lemma twistCurve_eq_iff {F : Type*} [Field F] {E : EllipticModelℤ} {d x y : F}
    (hns : (E.twistCurve d).toAffine.Nonsingular x y) :
    y ^ 2 = x ^ 3 + (E.a : F) * d ^ 2 * x + (E.b : F) * d ^ 3 := by
  have h := hns.left
  simp only [EllipticModelℤ.twistCurve, WeierstrassCurve.Affine.equation_iff] at h
  linear_combination h

section RamifiedCusp

variable {p : ℕ} [Fact p.Prime] {E : EllipticModelℤ} {d : ℚ_[p]}

/-- Pointwise condition defining `E_d⁰(ℚ_p)` when `d.valuation = 1`: `P = 0 ∨ 1 ≤ ‖P.xCoord‖`
(equivalently `P = 0 ∨ (P.xCoord ≠ 0 ∧ P.xCoord.valuation ≤ 0)`). -/
def IsGoodRamifiedPoint (P : (E.twistCurve d).toAffine.Point) : Prop :=
  P = 0 ∨ 1 ≤ ‖P.xCoord‖

private lemma norm_y_sq_eq_norm_x_cube_of_one_le (hdlt : ‖d‖ < 1) {x y : ℚ_[p]}
    (hns : (E.twistCurve d).toAffine.Nonsingular x y) (hx : 1 ≤ ‖x‖) :
    ‖y‖ ^ 2 = ‖x‖ ^ 3 ∧ 1 ≤ ‖y‖ := by
  have heq := twistCurve_eq_iff hns
  have hdnonneg : 0 ≤ ‖d‖ := norm_nonneg d
  have hxpos : 0 < ‖x‖ := lt_of_lt_of_le zero_lt_one hx
  have h1 : ‖(E.a : ℚ_[p]) * d ^ 2 * x‖ < ‖x ^ 3‖ := by
    rw [norm_mul, norm_mul, norm_pow, norm_pow]
    have hd2 : ‖d‖ ^ 2 < 1 := pow_lt_one₀ hdnonneg hdlt (by norm_num)
    calc ‖(E.a : ℚ_[p])‖ * ‖d‖ ^ 2 * ‖x‖
        ≤ 1 * ‖d‖ ^ 2 * ‖x‖ := by gcongr; exact padic_norm_intCast_le_one E.a
      _ < 1 * ‖x‖ := mul_lt_mul_of_pos_right (by simpa using hd2) hxpos
      _ ≤ ‖x‖ ^ 3 := by rw [one_mul]; exact le_self_pow₀ hx (by norm_num)
  have h2 : ‖(E.b : ℚ_[p]) * d ^ 3‖ < ‖x ^ 3‖ := by
    rw [norm_mul, norm_pow, norm_pow]
    calc ‖(E.b : ℚ_[p])‖ * ‖d‖ ^ 3
        ≤ 1 * ‖d‖ ^ 3 := by gcongr; exact padic_norm_intCast_le_one E.b
      _ < 1 := by rw [one_mul]; exact pow_lt_one₀ hdnonneg hdlt (by norm_num)
      _ ≤ ‖x‖ ^ 3 := one_le_pow₀ hx
  have hrest := norm_add_lt h1 h2
  have hnorm_rhs : ‖x ^ 3 + ((E.a : ℚ_[p]) * d ^ 2 * x + (E.b : ℚ_[p]) * d ^ 3)‖ = ‖x ^ 3‖ :=
    norm_add_eq_left_of_lt hrest
  have hy2 : ‖y‖ ^ 2 = ‖x‖ ^ 3 := by
    rw [← norm_pow, ← norm_pow, ← hnorm_rhs, ← add_assoc, ← heq]
  have hy1 : 1 ≤ ‖y‖ := by
    have : (1 : ℝ) ≤ ‖y‖ ^ 2 := by rw [hy2]; exact one_le_pow₀ hx
    nlinarith [norm_nonneg y]
  exact ⟨hy2, hy1⟩

private noncomputable def cuspParam (hdlt : ‖d‖ < 1) {x y : ℚ_[p]}
    (hns : (E.twistCurve d).toAffine.Nonsingular x y) (hx : 1 ≤ ‖x‖) : ℤ_[p] :=
  ⟨x / y, by
    have ⟨hy2, _⟩ := norm_y_sq_eq_norm_x_cube_of_one_le hdlt hns hx
    change ‖x / y‖ ≤ 1
    rw [norm_div]
    have hsq : (‖x‖ / ‖y‖) ^ 2 ≤ 1 := by
      rw [div_pow, hy2]
      have hxpos : 0 < ‖x‖ := lt_of_lt_of_le zero_lt_one hx
      exact (div_le_one (pow_pos hxpos 3)).mpr (by nlinarith)
    nlinarith [div_nonneg (norm_nonneg x) (norm_nonneg y)]⟩

private lemma cuspParam_toZMod_eq_zero_iff (hdlt : ‖d‖ < 1) {x y : ℚ_[p]}
    (hns : (E.twistCurve d).toAffine.Nonsingular x y) (hx : 1 ≤ ‖x‖) :
    (cuspParam hdlt hns hx).toZMod = 0 ↔ 1 < ‖x‖ := by
  have ⟨hy2, _⟩ := norm_y_sq_eq_norm_x_cube_of_one_le hdlt hns hx
  have hunit : IsUnit (cuspParam hdlt hns hx) ↔ ‖x‖ = 1 := by
    rw [padicInt_isUnit_iff_norm_eq_one]
    change ‖x / y‖ = 1 ↔ ‖x‖ = 1
    rw [norm_div]
    have hxpos : 0 < ‖x‖ := lt_of_lt_of_le zero_lt_one hx
    have hypos : 0 < ‖y‖ := by
      have : 0 < ‖y‖ ^ 2 := by rw [hy2]; exact pow_pos hxpos 3
      exact lt_of_le_of_ne (norm_nonneg y) (fun h ↦ by simp [← h] at this)
    constructor
    · intro h
      have hxy : ‖x‖ = ‖y‖ := (div_eq_one_iff_eq (ne_of_gt hypos)).mp h
      have hne : ‖x‖ ^ 2 * (‖x‖ - 1) = 0 := by linarith [show ‖x‖ ^ 2 = ‖x‖ ^ 3 by rw [← hy2, ← hxy]]
      linarith [(mul_eq_zero.mp hne).resolve_left (ne_of_gt (pow_pos hxpos 2))]
    · intro h
      have hy1 : ‖y‖ = 1 := by nlinarith [norm_nonneg y, show ‖y‖ ^ 2 = 1 by rw [hy2, h, one_pow]]
      rw [h, hy1, div_one]
  rw [padicInt_toZMod_eq_zero_iff, hunit]
  exact ⟨fun hne ↦ lt_of_le_of_ne hx (Ne.symm hne), ne_of_gt⟩

private noncomputable def cuspCoordRed (hdlt : ‖d‖ < 1)
    (P : (E.twistCurve d).toAffine.Point) : ZMod p :=
  match P with
  | .zero => 0
  | .some x _ hns => if hx : 1 ≤ ‖x‖ then (cuspParam hdlt hns hx).toZMod else 0

private lemma cuspCoordRed_zero (hdlt : ‖d‖ < 1) :
    cuspCoordRed hdlt (0 : (E.twistCurve d).toAffine.Point) = 0 := rfl

private lemma cuspCoordRed_some_of_le (hdlt : ‖d‖ < 1) {x y : ℚ_[p]}
    (hns : (E.twistCurve d).toAffine.Nonsingular x y) (hx : 1 ≤ ‖x‖) :
    cuspCoordRed hdlt (Point.some x y hns) = (cuspParam hdlt hns hx).toZMod := by
  simp [cuspCoordRed, hx]

private lemma curve_norm_sub_eq_of_unit (hdlt : ‖d‖ < 1) {x y : ℚ_[p]}
    (hns : (E.twistCurve d).toAffine.Nonsingular x y) (hx : ‖x‖ = 1) :
    ‖y ^ 2 - x ^ 3‖ < 1 ∧ ‖y‖ = 1 := by
  have heq : y ^ 2 - x ^ 3 = (E.a : ℚ_[p]) * d ^ 2 * x + (E.b : ℚ_[p]) * d ^ 3 := by
    linear_combination twistCurve_eq_iff hns
  have hdnonneg : 0 ≤ ‖d‖ := norm_nonneg d
  have h1 : ‖(E.a : ℚ_[p]) * d ^ 2 * x‖ < 1 := by
    rw [norm_mul, norm_mul, norm_pow, hx, mul_one]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (pow_nonneg hdnonneg 2) (padic_norm_intCast_le_one E.a))
      (pow_lt_one₀ hdnonneg hdlt (by norm_num))
  have h2 : ‖(E.b : ℚ_[p]) * d ^ 3‖ < 1 := by
    rw [norm_mul, norm_pow]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (pow_nonneg hdnonneg 3) (padic_norm_intCast_le_one E.b))
      (pow_lt_one₀ hdnonneg hdlt (by norm_num))
  have ⟨hy2, _⟩ := norm_y_sq_eq_norm_x_cube_of_one_le hdlt hns (le_of_eq hx.symm)
  have hy1 : ‖y‖ = 1 := by nlinarith [norm_nonneg y, show ‖y‖ ^ 2 = 1 by rw [hy2, hx, one_pow]]
  exact ⟨heq ▸ norm_add_lt h1 h2, hy1⟩

private lemma norm_gt_one_sq_ge (hdlt : ‖d‖ < 1) {x y : ℚ_[p]}
    (hns : (E.twistCurve d).toAffine.Nonsingular x y) (hx : 1 < ‖x‖) :
    (p : ℝ) ^ 2 ≤ ‖x‖ ∧ 1 < ‖y‖ ∧ ‖y‖ < ‖x‖ ^ 2 := by
  have hp_gt : (1 : ℝ) < p := Nat.one_lt_cast.mpr (Fact.out : p.Prime).one_lt
  have ⟨hy2, _⟩ := norm_y_sq_eq_norm_x_cube_of_one_le hdlt hns (le_of_lt hx)
  have hx0 : x ≠ 0 := fun h ↦ by rw [h, norm_zero] at hx; linarith
  have hy0 : y ≠ 0 := fun h ↦ by
    rw [h, norm_zero, zero_pow (by norm_num)] at hy2
    linarith [pow_pos (lt_trans zero_lt_one hx) 3]
  have hval : 2 * y.valuation = 3 * x.valuation := by
    rw [Padic.norm_eq_zpow_neg_valuation hy0, Padic.norm_eq_zpow_neg_valuation hx0,
      ← zpow_natCast, ← zpow_mul, ← zpow_natCast, ← zpow_mul] at hy2
    have hinj := (zpow_right_strictMono₀ hp_gt).injective hy2
    omega
  have hxval_neg : x.valuation < 0 := by
    rw [Padic.norm_eq_zpow_neg_valuation hx0, ← zpow_zero (p : ℝ),
      zpow_lt_zpow_iff_right₀ hp_gt] at hx
    omega
  have hxge2 : (p : ℝ) ^ 2 ≤ ‖x‖ := by
    rw [Padic.norm_eq_zpow_neg_valuation hx0, ← zpow_natCast, zpow_le_zpow_iff_right₀ hp_gt]
    omega
  have hygt1 : 1 < ‖y‖ := by
    have : 1 < ‖y‖ ^ 2 := by rw [hy2]; exact one_lt_pow₀ hx (by norm_num)
    nlinarith [norm_nonneg y]
  have hyltx2 : ‖y‖ < ‖x‖ ^ 2 := by
    have hx3lt4 : ‖x‖ ^ 3 < (‖x‖ ^ 2) ^ 2 := by
      have hxpos : 0 < ‖x‖ ^ 3 := pow_pos (lt_trans zero_lt_one hx) 3
      nlinarith
    have : ‖y‖ ^ 2 < (‖x‖ ^ 2) ^ 2 := hy2.symm ▸ hx3lt4
    nlinarith [norm_nonneg y, sq_nonneg ‖x‖]
  exact ⟨hxge2, hygt1, hyltx2⟩

private lemma mem_formalGroupLevel_one_of_one_lt_x (hdlt : ‖d‖ < 1)
    (W_d : WeierstrassCurve ℤ_[p]) (hW_eq : ((W_d) ⁄ ℚ_[p]) = E.twistCurve d)
    [(W_d ⁄ ℚ_[p]).IsElliptic] {x y : ℚ_[p]}
    (hns : (E.twistCurve d).toAffine.Nonsingular x y) (hx : 1 < ‖x‖) :
    pointAddEquivOfEq hW_eq.symm (.some x y hns) ∈ formalGroupLevel W_d 1 Nat.one_pos := by
  rw [mem_formalGroupLevel_iff]
  right
  have hy₂ := norm_y_sq_eq_norm_x_cube_of_one_le hdlt hns hx.le
  have hx_ne : x ≠ 0 := fun h ↦ by rw [h, norm_zero] at hx; linarith
  have hy_ne : y ≠ 0 := fun h ↦ by have := hy₂.2; rw [h, norm_zero] at this; linarith
  refine ⟨x, y, by simp only [hW_eq]; exact hns, pointAddEquivOfEq_some hW_eq.symm x y hns, hx, ?_⟩
  have hnorm_div : ‖-x / y‖ < 1 := by
    rw [norm_div, norm_neg]
    have hsq : (‖x‖ / ‖y‖) ^ 2 < 1 := by
      rw [div_pow, hy₂.1]
      have hxpos : 0 < ‖x‖ := zero_lt_one.trans hx
      exact (div_lt_one (pow_pos hxpos 3)).mpr (by nlinarith [sq_pos_of_pos hxpos])
    nlinarith [div_nonneg (norm_nonneg x) (norm_nonneg y)]
  rw [padic_norm_lt_one_iff_le_inv] at hnorm_div
  exact (padic_norm_le_zpow_iff_le_valuation (div_ne_zero (neg_ne_zero.mpr hx_ne) hy_ne) 1).mp hnorm_div

end RamifiedCusp

section RamifiedCuspAdd

variable {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {E : EllipticModelℤ} {d : ℚ_[p]}
include hp2

private lemma isGoodRamifiedPoint_add_ker_of_unit (hdlt : ‖d‖ < 1)
    {x₁ y₁ x₂ y₂ : ℚ_[p]} (h₁ : (E.twistCurve d).toAffine.Nonsingular x₁ y₁)
    (h₂ : (E.twistCurve d).toAffine.Nonsingular x₂ y₂)
    (hx₁ : 1 < ‖x₁‖) (hx₂ : ‖x₂‖ = 1) :
    IsGoodRamifiedPoint (Point.some x₁ y₁ h₁ + Point.some x₂ y₂ h₂) ∧
    cuspCoordRed hdlt (Point.some x₁ y₁ h₁ + Point.some x₂ y₂ h₂) =
      cuspCoordRed hdlt (Point.some x₁ y₁ h₁) + cuspCoordRed hdlt (Point.some x₂ y₂ h₂) := by
  have hne_x : x₁ ≠ x₂ := fun h ↦ by subst h; linarith
  have hxy : ¬ (x₁ = x₂ ∧ y₁ = (E.twistCurve d).toAffine.negY x₂ y₂) := fun ⟨h, _⟩ ↦ hne_x h
  have hx₁₂_ne : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hne_x
  have hnorm_dx : ‖x₁ - x₂‖ = ‖x₁‖ := by
    rw [sub_eq_add_neg]; exact norm_add_eq_left_of_lt (by simpa [hx₂] using hx₁)
  have ⟨hy₁2, _⟩ := norm_y_sq_eq_norm_x_cube_of_one_le hdlt h₁ (le_of_lt hx₁)
  have ⟨_, hy₁_gt1, hy₁lt⟩ := norm_gt_one_sq_ge hdlt h₁ hx₁
  have ⟨_, hy₂1⟩ := curve_norm_sub_eq_of_unit hdlt h₂ hx₂
  have hnorm_dy : ‖y₁ - y₂‖ = ‖y₁‖ := by
    rw [sub_eq_add_neg]; exact norm_add_eq_left_of_lt (by simpa [hy₂1] using hy₁_gt1)
  set L := (E.twistCurve d).toAffine.slope x₁ x₂ y₁ y₂
  set x₃ := (E.twistCurve d).toAffine.addX x₁ x₂ L
  set y₃ := (E.twistCurve d).toAffine.addY x₁ x₂ y₁ L
  obtain ⟨h₃, hadd⟩ : ∃ h₃, Point.some x₁ y₁ h₁ + Point.some x₂ y₂ h₂ = Point.some x₃ y₃ h₃ :=
    ⟨_, WeierstrassCurve.Affine.Point.add_some hxy⟩
  have hL_eq : L = (y₁ - y₂) / (x₁ - x₂) := WeierstrassCurve.Affine.slope_of_X_ne hne_x
  have hx₃_eq : x₃ = L ^ 2 - x₁ - x₂ := by
    simp [x₃, WeierstrassCurve.Affine.addX, EllipticModelℤ.twistCurve]
  have hy₃_eq : y₃ = L * (x₁ - x₃) - y₁ := by
    rw [hx₃_eq]; dsimp [y₃]
    simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
      WeierstrassCurve.Affine.negY, WeierstrassCurve.Affine.addX, EllipticModelℤ.twistCurve]
    ring
  have hcurve₁ := twistCurve_eq_iff h₁
  have hcurve₂ := twistCurve_eq_iff h₂
  have hcurve₃ := twistCurve_eq_iff h₃
  have hnum : (x₃ - x₂) * (x₁ - x₂) ^ 2 =
      -2 * y₁ * y₂ + (3 * x₁ * x₂ ^ 2 - 2 * x₂ ^ 3 + y₂ ^ 2 +
        (E.a : ℚ_[p]) * d ^ 2 * x₁ + (E.b : ℚ_[p]) * d ^ 3) := by
    rw [hx₃_eq, hL_eq]; field_simp [hx₁₂_ne]; linear_combination hcurve₁
  have htwo_norm : ‖(2 : ℚ_[p])‖ = 1 :=
    padicInt_isUnit_iff_norm_eq_one (2 : ℤ_[p]) |>.mp (padicInt_isUnit_two hp2)
  have hterm0 : ‖-2 * y₁ * y₂‖ = ‖y₁‖ := by
    rw [norm_mul, norm_mul, norm_neg, htwo_norm, hy₂1, one_mul, mul_one]
  have hx₁_lt_y₁ : ‖x₁‖ < ‖y₁‖ := by
    have : ‖x₁‖ ^ 2 < ‖y₁‖ ^ 2 := by rw [hy₁2]; nlinarith [zero_lt_one.trans hx₁]
    nlinarith [norm_nonneg x₁, norm_nonneg y₁]
  have hrest_norm : ‖3 * x₁ * x₂ ^ 2 - 2 * x₂ ^ 3 + y₂ ^ 2 +
      (E.a : ℚ_[p]) * d ^ 2 * x₁ + (E.b : ℚ_[p]) * d ^ 3‖ < ‖y₁‖ := by
    have hta : ‖(3 : ℚ_[p]) * x₁ * x₂ ^ 2‖ ≤ ‖x₁‖ := by
      rw [norm_mul, norm_mul, norm_pow, hx₂, one_pow, mul_one]
      exact mul_le_of_le_one_left (norm_nonneg x₁) (by simpa using padic_norm_intCast_le_one (p := p) 3)
    have htb : ‖(-2 : ℚ_[p]) * x₂ ^ 3‖ ≤ 1 := by
      rw [norm_mul, norm_neg, htwo_norm, norm_pow, hx₂, one_pow, mul_one]
    have htc : ‖y₂ ^ 2‖ = 1 := by rw [norm_pow, hy₂1, one_pow]
    have htd : ‖(E.a : ℚ_[p]) * d ^ 2 * x₁‖ ≤ ‖x₁‖ := by
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _)
        (padic_norm_mul_le_one (padic_norm_intCast_le_one E.a)
          (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg d) hdlt.le))
    have hte : ‖(E.b : ℚ_[p]) * d ^ 3‖ ≤ 1 :=
      padic_norm_mul_le_one (padic_norm_intCast_le_one E.b)
        (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg d) hdlt.le)
    simp only [sub_eq_add_neg]
    refine norm_add_lt (norm_add_lt (norm_add_lt (norm_add_lt
      (hta.trans_lt hx₁_lt_y₁) (by simpa [neg_mul] using htb.trans_lt hy₁_gt1))
      (htc.trans_lt hy₁_gt1)) (htd.trans_lt hx₁_lt_y₁)) (hte.trans_lt hy₁_gt1)
  have hnum_norm : ‖(x₃ - x₂) * (x₁ - x₂) ^ 2‖ = ‖y₁‖ := by
    rw [hnum, norm_add_eq_left_of_lt (hterm0.symm ▸ hrest_norm), hterm0]
  have hdx₃_norm : ‖x₃ - x₂‖ = ‖y₁‖ / ‖x₁‖ ^ 2 := by
    rw [norm_mul, norm_pow, hnorm_dx] at hnum_norm
    exact (eq_div_iff (pow_ne_zero 2 (lt_trans zero_lt_one hx₁).ne')).mpr hnum_norm
  have hdx₃_lt : ‖x₃ - x₂‖ < 1 := by
    rw [hdx₃_norm, div_lt_one (pow_pos (lt_trans zero_lt_one hx₁) 2)]; exact hy₁lt
  have hx₃_norm : ‖x₃‖ = 1 := by
    rw [show x₃ = x₂ + (x₃ - x₂) by ring, norm_add_eq_left_of_lt (hx₂.symm ▸ hdx₃_lt), hx₂]
  have hy₃_sum_eq : y₃ + y₂ = L * (x₂ - x₃) := by rw [hy₃_eq, hL_eq]; field_simp [hx₁₂_ne]; ring
  have hy₃_sum_norm : ‖y₃ + y₂‖ = 1 := by
    rw [hy₃_sum_eq, norm_mul, hL_eq, norm_div, hnorm_dy, hnorm_dx, norm_sub_rev, hdx₃_norm]
    have hxpos : 0 < ‖x₁‖ := lt_trans zero_lt_one hx₁
    rw [show (‖y₁‖ / ‖x₁‖) * (‖y₁‖ / ‖x₁‖ ^ 2) = ‖y₁‖ ^ 2 / ‖x₁‖ ^ 3 by ring, hy₁2,
      div_self (pow_pos hxpos 3).ne']
  have hdy₃_lt : ‖y₃ - y₂‖ < 1 := by
    have hdiff_sq : y₃ ^ 2 - y₂ ^ 2 = (x₃ - x₂) * (x₃ ^ 2 + x₃ * x₂ + x₂ ^ 2 + (E.a : ℚ_[p]) * d ^ 2) := by
      rw [hcurve₃, hcurve₂]; ring
    have hfac_norm : ‖x₃ ^ 2 + x₃ * x₂ + x₂ ^ 2 + (E.a : ℚ_[p]) * d ^ 2‖ ≤ 1 :=
      norm_add_le_one (norm_add_le_one (norm_add_le_one (by rw [norm_pow, hx₃_norm, one_pow])
        (by rw [norm_mul, hx₃_norm, hx₂, mul_one])) (by rw [norm_pow, hx₂, one_pow]))
        (padic_norm_mul_le_one (padic_norm_intCast_le_one E.a)
          (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg d) hdlt.le))
    have hsq_lt : ‖(y₃ - y₂) * (y₃ + y₂)‖ < 1 := by
      rw [show (y₃ - y₂) * (y₃ + y₂) = y₃ ^ 2 - y₂ ^ 2 by ring, hdiff_sq, norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) hfac_norm).trans_lt hdx₃_lt
    rwa [norm_mul, hy₃_sum_norm, mul_one] at hsq_lt
  rw [hadd]
  refine ⟨Or.inr (by simp [hx₃_norm]), ?_⟩
  rw [cuspCoordRed_some_of_le hdlt h₁ hx₁.le, cuspCoordRed_some_of_le hdlt h₂ hx₂.symm.le,
    cuspCoordRed_some_of_le hdlt h₃ hx₃_norm.symm.le,
    (cuspParam_toZMod_eq_zero_iff hdlt h₁ hx₁.le).mpr hx₁, zero_add]
  have hdiff_param : (cuspParam hdlt h₃ hx₃_norm.symm.le - cuspParam hdlt h₂ hx₂.symm.le).toZMod = 0 := by
    rw [toZMod_eq_zero_iff_norm_lt_one]
    change ‖(x₃ / y₃ : ℚ_[p]) - (x₂ / y₂ : ℚ_[p])‖ < 1
    have hy₂_ne : y₂ ≠ 0 := fun h ↦ by simp [h] at hy₂1
    have ⟨_, hy₃1⟩ := curve_norm_sub_eq_of_unit hdlt h₃ hx₃_norm
    have hy₃_ne : y₃ ≠ 0 := fun h ↦ by simp [h] at hy₃1
    rw [show x₃ / y₃ - x₂ / y₂ = ((x₃ - x₂) * y₂ + x₂ * (y₂ - y₃)) / (y₃ * y₂) by
      field_simp [hy₃_ne, hy₂_ne]; ring, norm_div, norm_mul, hy₃1, hy₂1, mul_one, div_one]
    exact norm_add_lt (by rwa [norm_mul, hy₂1, mul_one]) (by rwa [norm_mul, hx₂, one_mul, norm_sub_rev])
  exact (sub_eq_zero.mp (by simpa using hdiff_param))

omit hp2 in
private lemma cuspParam_unit_toZMod (hdlt : ‖d‖ < 1) {x y : ℚ_[p]}
    (hns : (E.twistCurve d).toAffine.Nonsingular x y) (hx : ‖x‖ = 1)
    {X Y : ℤ_[p]} (hX : (X : ℚ_[p]) = x) (hY : (Y : ℚ_[p]) = y) :
    let tbar := (cuspParam hdlt hns hx.symm.le).toZMod
    tbar ≠ 0 ∧ Y.toZMod ≠ 0 ∧ Y.toZMod ^ 2 = X.toZMod ^ 3 ∧
      tbar * Y.toZMod = X.toZMod ∧ X.toZMod = tbar⁻¹ ^ 2 ∧ Y.toZMod = tbar⁻¹ ^ 3 := by
  have ⟨hsub, hy1⟩ := curve_norm_sub_eq_of_unit hdlt hns hx
  have ht_ne : (cuspParam hdlt hns hx.symm.le).toZMod ≠ 0 := fun h ↦ by
    have := (cuspParam_toZMod_eq_zero_iff hdlt hns hx.symm.le).mp h; linarith
  have hX_ne : X.toZMod ≠ 0 := toZMod_ne_zero_of_norm_eq_one (hX ▸ hx)
  have hY_ne : Y.toZMod ≠ 0 := toZMod_ne_zero_of_norm_eq_one (hY ▸ hy1)
  have hrel : Y.toZMod ^ 2 = X.toZMod ^ 3 := by
    have h0 : (Y ^ 2 - X ^ 3).toZMod = 0 := by
      rw [toZMod_eq_zero_iff_norm_lt_one]; simpa [hX, hY] using hsub
    simpa [sub_eq_zero] using h0
  have hxy : (cuspParam hdlt hns hx.symm.le).toZMod * Y.toZMod = X.toZMod := by
    have : cuspParam hdlt hns hx.symm.le * Y = X := by
      ext; change (x / y) * (Y : ℚ_[p]) = (X : ℚ_[p])
      rw [hX, hY]; exact div_mul_cancel₀ _ (fun h ↦ by simp [h] at hy1)
    simpa using congrArg PadicInt.toZMod this
  have hX_pow : X.toZMod = (cuspParam hdlt hns hx.symm.le).toZMod⁻¹ ^ 2 := by
    have hy3 : (cuspParam hdlt hns hx.symm.le).toZMod ^ 2 * Y.toZMod ^ 2 = X.toZMod ^ 2 := by
      calc _ = ((cuspParam hdlt hns hx.symm.le).toZMod * Y.toZMod) ^ 2 := by ring
        _ = X.toZMod ^ 2 := by rw [hxy]
    rw [hrel] at hy3
    have hmul1 : (cuspParam hdlt hns hx.symm.le).toZMod ^ 2 * X.toZMod = 1 :=
      mul_left_cancel₀ (pow_ne_zero 2 hX_ne) (by linear_combination hy3)
    rw [inv_pow]
    exact eq_inv_of_mul_eq_one_right (by simpa [mul_comm] using hmul1)
  have hY_pow : Y.toZMod = (cuspParam hdlt hns hx.symm.le).toZMod⁻¹ ^ 3 := by
    calc Y.toZMod = (cuspParam hdlt hns hx.symm.le).toZMod⁻¹ *
          ((cuspParam hdlt hns hx.symm.le).toZMod * Y.toZMod) := by field_simp [ht_ne]
      _ = (cuspParam hdlt hns hx.symm.le).toZMod⁻¹ *
          (cuspParam hdlt hns hx.symm.le).toZMod⁻¹ ^ 2 := by rw [hxy, hX_pow]
      _ = (cuspParam hdlt hns hx.symm.le).toZMod⁻¹ ^ 3 := by ring
  exact ⟨ht_ne, hY_ne, hrel, hxy, hX_pow, hY_pow⟩

private lemma isGoodRamifiedPoint_add_units (hdlt : ‖d‖ < 1)
    {x₁ y₁ x₂ y₂ : ℚ_[p]} (h₁ : (E.twistCurve d).toAffine.Nonsingular x₁ y₁)
    (h₂ : (E.twistCurve d).toAffine.Nonsingular x₂ y₂)
    (hx₁ : ‖x₁‖ = 1) (hx₂ : ‖x₂‖ = 1) :
    IsGoodRamifiedPoint (Point.some x₁ y₁ h₁ + Point.some x₂ y₂ h₂) ∧
    cuspCoordRed hdlt (Point.some x₁ y₁ h₁ + Point.some x₂ y₂ h₂) =
      cuspCoordRed hdlt (Point.some x₁ y₁ h₁) + cuspCoordRed hdlt (Point.some x₂ y₂ h₂) := by
  have ⟨_, hy₁1⟩ := curve_norm_sub_eq_of_unit hdlt h₁ hx₁
  have ⟨_, hy₂1⟩ := curve_norm_sub_eq_of_unit hdlt h₂ hx₂
  have htwo_norm : ‖(2 : ℚ_[p])‖ = 1 :=
    padicInt_isUnit_iff_norm_eq_one (2 : ℤ_[p]) |>.mp (padicInt_isUnit_two hp2)
  let t₁ : ℤ_[p] := cuspParam hdlt h₁ hx₁.symm.le
  let t₂ : ℤ_[p] := cuspParam hdlt h₂ hx₂.symm.le
  let t1bar : ZMod p := t₁.toZMod
  let t2bar : ZMod p := t₂.toZMod
  let X₁ : ℤ_[p] := ⟨x₁, hx₁.le⟩
  let Y₁ : ℤ_[p] := ⟨y₁, hy₁1.le⟩
  let X₂ : ℤ_[p] := ⟨x₂, hx₂.le⟩
  let Y₂ : ℤ_[p] := ⟨y₂, hy₂1.le⟩
  let d_int : ℤ_[p] := ⟨d, hdlt.le⟩
  have hd_ker : d_int.toZMod = 0 := (toZMod_eq_zero_iff_norm_lt_one d_int).mpr hdlt
  obtain ⟨ht₁_ne, hY₁_ne, hrel₁, hxy₁, hX₁_pow, hY₁_pow⟩ :
      t1bar ≠ 0 ∧ Y₁.toZMod ≠ 0 ∧ Y₁.toZMod ^ 2 = X₁.toZMod ^ 3 ∧
        t1bar * Y₁.toZMod = X₁.toZMod ∧ X₁.toZMod = t1bar⁻¹ ^ 2 ∧ Y₁.toZMod = t1bar⁻¹ ^ 3 :=
    cuspParam_unit_toZMod hdlt h₁ hx₁ (X := X₁) (Y := Y₁) rfl rfl
  obtain ⟨ht₂_ne, hY₂_ne, hrel₂, hxy₂, hX₂_pow, hY₂_pow⟩ :
      t2bar ≠ 0 ∧ Y₂.toZMod ≠ 0 ∧ Y₂.toZMod ^ 2 = X₂.toZMod ^ 3 ∧
        t2bar * Y₂.toZMod = X₂.toZMod ∧ X₂.toZMod = t2bar⁻¹ ^ 2 ∧ Y₂.toZMod = t2bar⁻¹ ^ 3 :=
    cuspParam_unit_toZMod hdlt h₂ hx₂ (X := X₂) (Y := Y₂) rfl rfl
  have htwo_zmod : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp2
  rw [cuspCoordRed_some_of_le hdlt h₁ hx₁.symm.le, cuspCoordRed_some_of_le hdlt h₂ hx₂.symm.le]
  change IsGoodRamifiedPoint (Point.some x₁ y₁ h₁ + Point.some x₂ y₂ h₂) ∧
    cuspCoordRed hdlt (Point.some x₁ y₁ h₁ + Point.some x₂ y₂ h₂) = t1bar + t2bar
  by_cases hneg : x₁ = x₂ ∧ y₁ = (E.twistCurve d).toAffine.negY x₂ y₂
  · have hsum0 : Point.some x₁ y₁ h₁ + Point.some x₂ y₂ h₂ = 0 := by
      rcases hneg with ⟨rfl, hy⟩
      have hneg' : Point.some x₁ y₁ h₁ = -Point.some x₁ y₂ h₂ := by rw [Point.neg_some]; congr 1
      rw [hneg', neg_add_cancel]
    rw [hsum0]
    refine ⟨Or.inl rfl, ?_⟩
    rw [cuspCoordRed_zero]
    rcases hneg with ⟨rfl, hy⟩
    have hy' : y₁ = -y₂ := by simpa [EllipticModelℤ.twistCurve, WeierstrassCurve.Affine.negY] using hy
    have hsumt : t₁ + t₂ = 0 := Subtype.ext (by
      change (x₁ / y₁ + x₁ / y₂ : ℚ_[p]) = 0; rw [hy', div_neg, neg_add_cancel])
    simpa [t1bar, t2bar] using (congrArg PadicInt.toZMod hsumt).symm
  · set L := (E.twistCurve d).toAffine.slope x₁ x₂ y₁ y₂
    set x₃ := (E.twistCurve d).toAffine.addX x₁ x₂ L
    set y₃ := (E.twistCurve d).toAffine.addY x₁ x₂ y₁ L
    obtain ⟨h₃, hadd⟩ : ∃ h₃, Point.some x₁ y₁ h₁ + Point.some x₂ y₂ h₂ = Point.some x₃ y₃ h₃ :=
      ⟨_, WeierstrassCurve.Affine.Point.add_some hneg⟩
    rw [hadd]
    have hx₃_eq : x₃ = L ^ 2 - x₁ - x₂ := by
      simp [x₃, WeierstrassCurve.Affine.addX, EllipticModelℤ.twistCurve]
    have hy₃_eq : y₃ = L * (x₁ - x₃) - y₁ := by
      rw [hx₃_eq]; dsimp [y₃]
      simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
        WeierstrassCurve.Affine.negY, WeierstrassCurve.Affine.addX, EllipticModelℤ.twistCurve]
      ring
    by_cases hsum_zero : t1bar + t2bar = 0
    · have hX_eq : X₁.toZMod = X₂.toZMod := by
        rw [hX₁_pow, hX₂_pow, eq_neg_of_add_eq_zero_right hsum_zero, inv_neg, neg_sq]
      have hY_neg : Y₁.toZMod = -Y₂.toZMod := by
        rw [hY₁_pow, hY₂_pow, eq_neg_of_add_eq_zero_right hsum_zero, inv_neg]; ring
      have hne_x : x₁ ≠ x₂ := by
        intro hx; subst hx; apply hneg; refine ⟨rfl, ?_⟩
        have hsq : y₁ ^ 2 = y₂ ^ 2 := by linear_combination twistCurve_eq_iff h₁ - twistCurve_eq_iff h₂
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with rfl | hy
        · exfalso; exact (mul_ne_zero htwo_zmod hY₂_ne) (by
            have : Y₁.toZMod = Y₂.toZMod := rfl
            rw [this] at hY_neg; linear_combination hY_neg)
        · simpa [EllipticModelℤ.twistCurve, WeierstrassCurve.Affine.negY] using hy
      have hdx_lt : ‖x₁ - x₂‖ < 1 :=
        (toZMod_eq_zero_iff_norm_lt_one (X₁ - X₂)).mp (by rw [map_sub, hX_eq, sub_self])
      have hdy_eq : ‖y₁ - y₂‖ = 1 := by
        have hne : (Y₁ - Y₂).toZMod ≠ 0 := by
          rw [map_sub, hY_neg, show -Y₂.toZMod - Y₂.toZMod = -(2 * Y₂.toZMod) by ring, neg_ne_zero]
          exact mul_ne_zero htwo_zmod hY₂_ne
        by_contra hne1
        exact hne ((toZMod_eq_zero_iff_norm_lt_one (Y₁ - Y₂)).mpr
          (lt_of_le_of_ne (PadicInt.norm_le_one (Y₁ - Y₂)) hne1))
      have hL_gt : 1 < ‖L‖ := by
        have hL_slope : L = (y₁ - y₂) / (x₁ - x₂) := WeierstrassCurve.Affine.slope_of_X_ne hne_x
        rw [hL_slope, norm_div, hdy_eq, one_div]
        exact one_lt_inv_iff₀.mpr ⟨norm_pos_iff.mpr (sub_ne_zero.mpr hne_x), hdx_lt⟩
      have hx₃_gt : 1 < ‖x₃‖ := by
        have hL2_gt : 1 < ‖L ^ 2‖ := by rw [norm_pow]; exact one_lt_pow₀ hL_gt (by norm_num)
        have hx12_le : ‖-x₁ - x₂‖ ≤ 1 := by
          rw [show -x₁ - x₂ = -(x₁ + x₂) by ring, norm_neg]
          exact norm_add_le_one hx₁.le hx₂.le
        rw [hx₃_eq, show L ^ 2 - x₁ - x₂ = L ^ 2 + (-x₁ - x₂) by ring,
          norm_add_eq_left_of_lt (hx12_le.trans_lt hL2_gt)]
        exact hL2_gt
      refine ⟨Or.inr (by simp [hx₃_gt.le]), ?_⟩
      rw [cuspCoordRed_some_of_le hdlt h₃ hx₃_gt.le,
        (cuspParam_toZMod_eq_zero_iff hdlt h₃ hx₃_gt.le).mpr hx₃_gt, hsum_zero]
    · have htan_zmod : ∀ (L_int : ℤ_[p]), t1bar = t2bar →
          (2 : ZMod p) * Y₁.toZMod * L_int.toZMod = 3 * X₁.toZMod ^ 2 →
          L_int.toZMod = (t1bar ^ 2 + t1bar * t2bar + t2bar ^ 2) / (t1bar * t2bar * (t1bar + t2bar)) := by
        intro L_int ht_eq hrel_zmod
        rw [hX₁_pow, hY₁_pow] at hrel_zmod
        have hL_eval : L_int.toZMod = 3 * t1bar⁻¹ / 2 := by
          apply mul_left_cancel₀ (mul_ne_zero htwo_zmod (pow_ne_zero 3 (inv_ne_zero ht₁_ne)))
          calc 2 * t1bar⁻¹ ^ 3 * L_int.toZMod = 3 * (t1bar⁻¹ ^ 2) ^ 2 := by linear_combination hrel_zmod
            _ = 2 * t1bar⁻¹ ^ 3 * (3 * t1bar⁻¹ / 2) := by field_simp [ht₁_ne, htwo_zmod]
        have ht2_ne : t1bar + t1bar ≠ 0 := by rwa [← ht_eq] at hsum_zero
        rw [← ht_eq, hL_eval]
        exact eq_div_of_mul_eq (mul_ne_zero (mul_ne_zero ht₁_ne ht₁_ne) ht2_ne)
          (by field_simp [ht₁_ne, htwo_zmod]; ring)
      have hL_data : ∃ L_int : ℤ_[p], (L_int : ℚ_[p]) = L ∧
          L_int.toZMod = (t1bar ^ 2 + t1bar * t2bar + t2bar ^ 2) / (t1bar * t2bar * (t1bar + t2bar)) := by
        by_cases hx_eq : x₁ = x₂
        · have hy_eq : y₁ = y₂ := by
            have hsq : y₁ ^ 2 = y₂ ^ 2 := by
              subst hx_eq; linear_combination twistCurve_eq_iff h₁ - twistCurve_eq_iff h₂
            rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with rfl | hy
            · rfl
            · exact absurd ⟨hx_eq, by simpa [EllipticModelℤ.twistCurve, WeierstrassCurve.Affine.negY] using hy⟩ hneg
          have hy0 : y₁ ≠ (E.twistCurve d).toAffine.negY x₂ y₂ := fun hy ↦ hneg ⟨hx_eq, hy⟩
          have hL_eq : L = (3 * x₁ ^ 2 + (E.a : ℚ_[p]) * d ^ 2) / (2 * y₁) := by
            rw [show L = (E.twistCurve d).toAffine.slope x₁ x₂ y₁ y₂ from rfl,
              WeierstrassCurve.Affine.slope_of_Y_ne hx_eq hy0]
            simp [EllipticModelℤ.twistCurve, hx_eq, hy_eq]; ring
          have hL_norm : ‖L‖ ≤ 1 := by
            rw [hL_eq, norm_div, norm_mul, htwo_norm, hy₁1, one_mul, div_one]
            exact norm_add_le_one (by rw [norm_mul, norm_pow, hx₁, one_pow, mul_one]; exact padic_norm_intCast_le_one 3)
              (padic_norm_mul_le_one (padic_norm_intCast_le_one E.a)
                (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg d) hdlt.le))
          let L_int : ℤ_[p] := ⟨L, hL_norm⟩
          refine ⟨L_int, rfl, htan_zmod L_int (by simp [t1bar, t2bar, t₁, t₂, cuspParam, hx_eq, hy_eq]) ?_⟩
          have hL_rel : (2 : ℤ_[p]) * Y₁ * L_int = 3 * X₁ ^ 2 + (E.a : ℤ_[p]) * d_int ^ 2 := by
            ext
            have hy1_ne : (2 : ℚ_[p]) * y₁ ≠ 0 :=
              mul_ne_zero (fun h ↦ by simp [h] at htwo_norm) (fun h ↦ by simp [h] at hy₁1)
            change 2 * y₁ * L = 3 * x₁ ^ 2 + (E.a : ℚ_[p]) * d ^ 2
            rw [hL_eq, mul_div_cancel₀ _ hy1_ne]
          have hz := congrArg PadicInt.toZMod hL_rel
          simpa [hd_ker, map_ofNat] using hz
        · by_cases hdx : ‖x₁ - x₂‖ = 1
          · have hL_eq : L = (y₁ - y₂) / (x₁ - x₂) := WeierstrassCurve.Affine.slope_of_X_ne hx_eq
            have hL_norm : ‖L‖ ≤ 1 := by
              rw [hL_eq, norm_div, hdx, div_one]
              exact (norm_sub_le_max).trans (max_le hy₁1.le hy₂1.le)
            let L_int : ℤ_[p] := ⟨L, hL_norm⟩
            have hL_rel : (X₁ - X₂) * L_int = Y₁ - Y₂ := by
              ext; change (x₁ - x₂) * L = y₁ - y₂
              rw [hL_eq, mul_div_cancel₀ _ (sub_ne_zero.mpr hx_eq)]
            have hrel_zmod := congrArg PadicInt.toZMod hL_rel
            simp only [map_mul, map_sub, hX₁_pow, hX₂_pow, hY₁_pow, hY₂_pow] at hrel_zmod
            have hX_ne : (t1bar⁻¹ ^ 2 - t2bar⁻¹ ^ 2 : ZMod p) ≠ 0 := by
              rw [← hX₁_pow, ← hX₂_pow, ← map_sub]
              exact toZMod_ne_zero_of_norm_eq_one hdx
            refine ⟨L_int, rfl, eq_div_of_mul_eq (mul_ne_zero (mul_ne_zero ht₁_ne ht₂_ne) hsum_zero) ?_⟩
            apply mul_left_cancel₀ hX_ne
            have hpoly : (t1bar⁻¹ ^ 2 - t2bar⁻¹ ^ 2) * (t1bar ^ 2 + t1bar * t2bar + t2bar ^ 2) =
                (t1bar⁻¹ ^ 3 - t2bar⁻¹ ^ 3) * (t1bar * t2bar * (t1bar + t2bar)) := by
              field_simp [ht₁_ne, ht₂_ne]; ring
            calc (t1bar⁻¹ ^ 2 - t2bar⁻¹ ^ 2) * (L_int.toZMod * (t1bar * t2bar * (t1bar + t2bar)))
                = ((t1bar⁻¹ ^ 2 - t2bar⁻¹ ^ 2) * L_int.toZMod) * (t1bar * t2bar * (t1bar + t2bar)) := by ring
              _ = (t1bar⁻¹ ^ 3 - t2bar⁻¹ ^ 3) * (t1bar * t2bar * (t1bar + t2bar)) := by rw [hrel_zmod]
              _ = (t1bar⁻¹ ^ 2 - t2bar⁻¹ ^ 2) * (t1bar ^ 2 + t1bar * t2bar + t2bar ^ 2) := hpoly.symm
          · have hdx_lt : ‖x₁ - x₂‖ < 1 := lt_of_le_of_ne (PadicInt.norm_le_one (X₁ - X₂)) hdx
            have hX_eq : X₁.toZMod = X₂.toZMod :=
              sub_eq_zero.mp (by rw [← map_sub, toZMod_eq_zero_iff_norm_lt_one]; exact hdx_lt)
            have hY_eq : Y₁.toZMod = Y₂.toZMod := by
              have hsqY : Y₁.toZMod ^ 2 = Y₂.toZMod ^ 2 := by rw [hrel₁, hrel₂, hX_eq]
              rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsqY with h | h
              · exact h
              · exfalso; apply hsum_zero
                have ht₁' : t1bar = X₁.toZMod / Y₁.toZMod := by rw [← hxy₁]; field_simp [hY₁_ne]
                have ht₂' : t2bar = X₂.toZMod / Y₂.toZMod := by rw [← hxy₂]; field_simp [hY₂_ne]
                rw [ht₁', ht₂', hX_eq, h]; field_simp [hY₂_ne]; ring
            have ht_eq : t1bar = t2bar := by
              have ht₁' : t1bar = X₁.toZMod / Y₁.toZMod := by rw [← hxy₁]; field_simp [hY₁_ne]
              have ht₂' : t2bar = X₂.toZMod / Y₂.toZMod := by rw [← hxy₂]; field_simp [hY₂_ne]
              rw [ht₁', ht₂', hX_eq, hY_eq]
            have hysum : ‖y₁ + y₂‖ = 1 := by
              have hne : (Y₁ + Y₂).toZMod ≠ 0 := by
                rw [map_add, hY_eq, ← two_mul]; exact mul_ne_zero htwo_zmod hY₂_ne
              by_contra hne1
              exact hne ((toZMod_eq_zero_iff_norm_lt_one (Y₁ + Y₂)).mpr
                (lt_of_le_of_ne (PadicInt.norm_le_one (Y₁ + Y₂)) hne1))
            have hL_eq : L = (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + (E.a : ℚ_[p]) * d ^ 2) / (y₁ + y₂) := by
              have hdiff : (y₁ - y₂) * (y₁ + y₂) =
                  (x₁ - x₂) * (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + (E.a : ℚ_[p]) * d ^ 2) := by
                linear_combination twistCurve_eq_iff h₁ - twistCurve_eq_iff h₂
              have hL_slope : L = (y₁ - y₂) / (x₁ - x₂) := WeierstrassCurve.Affine.slope_of_X_ne hx_eq
              have hysum_ne : y₁ + y₂ ≠ 0 := fun h ↦ by simp [h] at hysum
              rw [hL_slope]
              field_simp [sub_ne_zero.mpr hx_eq, hysum_ne]
              linear_combination hdiff
            have hL_norm : ‖L‖ ≤ 1 := by
              rw [hL_eq, norm_div, hysum, div_one]
              exact norm_add_le_one (norm_add_le_one (norm_add_le_one (by rw [norm_pow, hx₁, one_pow])
                (by rw [norm_mul, hx₁, hx₂, mul_one])) (by rw [norm_pow, hx₂, one_pow]))
                (padic_norm_mul_le_one (padic_norm_intCast_le_one E.a)
                  (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg d) hdlt.le))
            let L_int : ℤ_[p] := ⟨L, hL_norm⟩
            refine ⟨L_int, rfl, htan_zmod L_int ht_eq ?_⟩
            have hL_rel : (Y₁ + Y₂) * L_int = X₁ ^ 2 + X₁ * X₂ + X₂ ^ 2 + (E.a : ℤ_[p]) * d_int ^ 2 := by
              ext
              have hdiff : (y₁ - y₂) * (y₁ + y₂) =
                  (x₁ - x₂) * (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + (E.a : ℚ_[p]) * d ^ 2) := by
                linear_combination twistCurve_eq_iff h₁ - twistCurve_eq_iff h₂
              change (y₁ + y₂) * L = x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + (E.a : ℚ_[p]) * d ^ 2
              have hL_slope : L = (y₁ - y₂) / (x₁ - x₂) := WeierstrassCurve.Affine.slope_of_X_ne hx_eq
              rw [hL_slope]
              field_simp [sub_ne_zero.mpr hx_eq]
              linear_combination hdiff
            have hz := congrArg PadicInt.toZMod hL_rel
            simp only [map_mul, map_add, map_pow, map_intCast, hd_ker, ne_eq,
              OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero,
              ← hX_eq, ← hY_eq] at hz
            linear_combination hz
      obtain ⟨L_int, hL_coe, hL_zmod⟩ := hL_data
      let X₃ : ℤ_[p] := L_int ^ 2 - X₁ - X₂
      let Y₃ : ℤ_[p] := L_int * (X₁ - X₃) - Y₁
      have hX₃_val : (X₃ : ℚ_[p]) = x₃ := by
        change (L_int : ℚ_[p]) ^ 2 - x₁ - x₂ = x₃; rw [hL_coe, hx₃_eq]
      have hY₃_val : (Y₃ : ℚ_[p]) = y₃ := by
        change (L_int : ℚ_[p]) * (x₁ - (X₃ : ℚ_[p])) - y₁ = y₃; rw [hL_coe, hX₃_val, hy₃_eq]
      have hX₃_zmod : X₃.toZMod = (t1bar + t2bar)⁻¹ ^ 2 := by
        simp only [X₃, map_sub, map_pow, hL_zmod, hX₁_pow, hX₂_pow]
        field_simp [ht₁_ne, ht₂_ne, hsum_zero]; ring
      have hY₃_zmod : Y₃.toZMod = (t1bar + t2bar)⁻¹ ^ 3 := by
        simp only [Y₃, map_sub, map_mul, hL_zmod, hX₁_pow, hX₃_zmod, hY₁_pow]
        field_simp [ht₁_ne, ht₂_ne, hsum_zero]; ring
      have hx₃_norm : ‖x₃‖ = 1 := by
        rw [← hX₃_val]; by_contra hne
        have hlt : ‖(X₃ : ℚ_[p])‖ < 1 := lt_of_le_of_ne (PadicInt.norm_le_one X₃) hne
        have h0 : X₃.toZMod = 0 := (toZMod_eq_zero_iff_norm_lt_one X₃).mpr hlt
        rw [hX₃_zmod] at h0; exact pow_ne_zero 2 (inv_ne_zero hsum_zero) h0
      refine ⟨Or.inr (by simp [hx₃_norm.symm.le]), ?_⟩
      rw [cuspCoordRed_some_of_le hdlt h₃ hx₃_norm.symm.le]
      let t₃ : ℤ_[p] := cuspParam hdlt h₃ hx₃_norm.symm.le
      have ht₃_rel : t₃ * Y₃ = X₃ := by
        ext
        have ⟨_, hy₃1⟩ := curve_norm_sub_eq_of_unit hdlt h₃ hx₃_norm
        rw [PadicInt.coe_mul, hX₃_val, hY₃_val]
        exact div_mul_cancel₀ _ (fun h ↦ by simp [h] at hy₃1)
      have ht₃_zmod := congrArg PadicInt.toZMod ht₃_rel
      rw [map_mul, hX₃_zmod, hY₃_zmod] at ht₃_zmod
      calc t₃.toZMod = t₃.toZMod * (t1bar + t2bar)⁻¹ ^ 3 * (t1bar + t2bar) ^ 3 := by
            field_simp [hsum_zero]
        _ = (t1bar + t2bar)⁻¹ ^ 2 * (t1bar + t2bar) ^ 3 := by rw [ht₃_zmod]
        _ = t1bar + t2bar := by field_simp [hsum_zero]

private lemma isGoodRamifiedPoint_add_pair (hd : d ≠ 0) (hdlt : ‖d‖ < 1)
    {P Q : (E.twistCurve d).toAffine.Point}
    (hP : IsGoodRamifiedPoint P) (hQ : IsGoodRamifiedPoint Q) :
    IsGoodRamifiedPoint (P + Q) ∧
    cuspCoordRed hdlt (P + Q) = cuspCoordRed hdlt P + cuspCoordRed hdlt Q := by
  let W_d : WeierstrassCurve ℤ_[p] := E.twistCurve ⟨d, hdlt.le⟩
  have hW_eq : ((W_d) ⁄ ℚ_[p]) = E.twistCurve d := twistCurve_baseChange_padicInt_eq E ⟨d, hdlt.le⟩
  have : (W_d ⁄ ℚ_[p]).IsElliptic := hW_eq ▸ E.isElliptic_twist_of_charZero hd
  cases P with
  | zero =>
    rw [show (Point.zero : (E.twistCurve d).toAffine.Point) = 0 from rfl, zero_add]
    exact ⟨hQ, by rw [cuspCoordRed_zero, zero_add]⟩
  | some x₁ y₁ h₁ =>
    cases Q with
    | zero =>
      rw [show (Point.zero : (E.twistCurve d).toAffine.Point) = 0 from rfl, add_zero]
      exact ⟨hP, by rw [cuspCoordRed_zero, add_zero]⟩
    | some x₂ y₂ h₂ =>
      have hx₁ : 1 ≤ ‖x₁‖ := by simpa using hP.resolve_left (by simp)
      have hx₂ : 1 ≤ ‖x₂‖ := by simpa using hQ.resolve_left (by simp)
      rcases eq_or_lt_of_le hx₁ with hx₁_eq | hx₁_gt
      · rcases eq_or_lt_of_le hx₂ with hx₂_eq | hx₂_gt
        · exact isGoodRamifiedPoint_add_units hp2 hdlt h₁ h₂ hx₁_eq.symm hx₂_eq.symm
        · rw [add_comm (Point.some x₁ y₁ h₁), add_comm (cuspCoordRed hdlt (Point.some x₁ y₁ h₁))]
          exact isGoodRamifiedPoint_add_ker_of_unit hp2 hdlt h₂ h₁ hx₂_gt hx₁_eq.symm
      · rcases eq_or_lt_of_le hx₂ with hx₂_eq | hx₂_gt
        · exact isGoodRamifiedPoint_add_ker_of_unit hp2 hdlt h₁ h₂ hx₁_gt hx₂_eq.symm
        · let e := pointAddEquivOfEq hW_eq.symm
          have hsum_mem := (formalGroupLevel W_d 1 Nat.one_pos).add_mem
            (mem_formalGroupLevel_one_of_one_lt_x hdlt W_d hW_eq h₁ hx₁_gt)
            (mem_formalGroupLevel_one_of_one_lt_x hdlt W_d hW_eq h₂ hx₂_gt)
          rw [← map_add, mem_formalGroupLevel_iff] at hsum_mem
          have hP₁_red : cuspCoordRed hdlt (Point.some x₁ y₁ h₁) = 0 := by
            rw [cuspCoordRed_some_of_le hdlt h₁ hx₁, cuspParam_toZMod_eq_zero_iff]
            exact hx₁_gt
          have hP₂_red : cuspCoordRed hdlt (Point.some x₂ y₂ h₂) = 0 := by
            rw [cuspCoordRed_some_of_le hdlt h₂ hx₂, cuspParam_toZMod_eq_zero_iff]
            exact hx₂_gt
          rcases hsum_mem with h0 | ⟨x₃, y₃, h₃', hsum_eq, hx₃_gt, _⟩
          · have h0' : Point.some x₁ y₁ h₁ + Point.some x₂ y₂ h₂ = 0 :=
              e.injective (by simpa [e] using h0)
            rw [h0', cuspCoordRed_zero, hP₁_red, hP₂_red, add_zero]
            exact ⟨Or.inl rfl, rfl⟩
          · have h₃ : (E.twistCurve d).toAffine.Nonsingular x₃ y₃ := hW_eq ▸ h₃'
            have hsum_eq' : Point.some x₁ y₁ h₁ + Point.some x₂ y₂ h₂ = Point.some x₃ y₃ h₃ :=
              e.injective (hsum_eq.trans (pointAddEquivOfEq_some hW_eq.symm x₃ y₃ h₃).symm)
            rw [hsum_eq', cuspCoordRed_some_of_le hdlt h₃ hx₃_gt.le,
              (cuspParam_toZMod_eq_zero_iff hdlt h₃ hx₃_gt.le).mpr hx₃_gt, hP₁_red, hP₂_red, add_zero]
            exact ⟨Or.inr (by simp [hx₃_gt.le]), rfl⟩

end RamifiedCuspAdd

/-- The ramified good-reduction subgroup `E_d⁰(ℚ_p)` for an odd prime `p`.
When `d ≠ 0` and `‖d‖ < 1` (in particular when `d.valuation = 1`), its carrier is
`{P | P = 0 ∨ 1 ≤ ‖P.xCoord‖}` = `{P | P = 0 ∨ (P.xCoord ≠ 0 ∧ P.xCoord.valuation ≤ 0)}`. -/
noncomputable def ramifiedGoodSubgroup (E : EllipticModelℤ) {p : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (d : ℚ_[p]) : AddSubgroup (E.twistCurve d).toAffine.Point :=
  if h : d ≠ 0 ∧ ‖d‖ < 1 then
    { carrier := {P | IsGoodRamifiedPoint P}
      zero_mem' := Or.inl rfl
      add_mem' := fun {P Q} hP hQ ↦ (isGoodRamifiedPoint_add_pair hp2 h.1 h.2 hP hQ).1
      neg_mem' := by
        intro P hP
        cases P with
        | zero => change IsGoodRamifiedPoint (-0); rw [neg_zero]; exact Or.inl rfl
        | some x y hns =>
          have hns_neg : (E.twistCurve d).toAffine.Nonsingular x (-y) := by
            simpa [EllipticModelℤ.twistCurve, WeierstrassCurve.Affine.negY] using
              (nonsingular_neg (W' := (E.twistCurve d).toAffine) x y).mpr hns
          have hneg : -(Point.some x y hns : (E.twistCurve d).toAffine.Point) = Point.some x (-y) hns_neg := by
            rw [Point.neg_some]; congr 1; simp [EllipticModelℤ.twistCurve, WeierstrassCurve.Affine.negY]
          change IsGoodRamifiedPoint (-(Point.some x y hns : (E.twistCurve d).toAffine.Point))
          rw [hneg]; right; simpa using hP.resolve_left (by simp) }
  else ⊥

section RamifiedGoodMem

variable {E : EllipticModelℤ} {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {d : ℚ_[p]}
  (hd : d ≠ 0) (hdv : d.valuation = 1)
include hd hdv

lemma mem_ramifiedGoodSubgroup_iff_norm (P : (E.twistCurve d).toAffine.Point) :
    P ∈ ramifiedGoodSubgroup E hp2 d ↔ P = 0 ∨ 1 ≤ ‖P.xCoord‖ := by
  have hlt : ‖d‖ < 1 := padic_norm_lt_one_of_valuation_eq_one hd hdv
  simp [ramifiedGoodSubgroup, hd, hlt, IsGoodRamifiedPoint]

lemma mem_ramifiedGoodSubgroup_iff (P : (E.twistCurve d).toAffine.Point) :
    P ∈ ramifiedGoodSubgroup E hp2 d ↔ P = 0 ∨ (P.xCoord ≠ 0 ∧ P.xCoord.valuation ≤ 0) := by
  rw [mem_ramifiedGoodSubgroup_iff_norm hp2 hd hdv, padic_one_le_norm_iff]

end RamifiedGoodMem

section RamifiedGoodBase

variable (E : EllipticModelℤ) {p : ℕ} [Fact p.Prime]

lemma isOpen_formalGroupLevel_mapped {d : ℚ_[p]} (W_d : WeierstrassCurve ℤ_[p])
    (hW_eq : ((W_d) ⁄ ℚ_[p]) = E.twistCurve d) [(W_d ⁄ ℚ_[p]).IsElliptic] (k : ℕ) (hk : 0 < k) :
    IsOpen (AddSubgroup.map (pointAddEquivOfEq hW_eq).toAddMonoidHom (formalGroupLevel W_d k hk) :
      Set (E.twistCurve d).toAffine.Point) := by
  have heq : (AddSubgroup.map (pointAddEquivOfEq hW_eq).toAddMonoidHom (formalGroupLevel W_d k hk) :
      Set (E.twistCurve d).toAffine.Point) =
      ⇑(pointContinuousAddEquivOfEq hW_eq) '' (formalGroupLevel W_d k hk : Set _) := by
    ext P; simp [pointContinuousAddEquivOfEq]
  rw [heq]
  exact (pointContinuousAddEquivOfEq hW_eq).toHomeomorph.isOpenMap _ (isOpen_formalGroupLevel W_d k hk)

section RamifiedGoodOdd

variable (hp2 : p ≠ 2) {d : ℚ_[p]} (hd : d ≠ 0) (hdv : d.valuation = 1)
include hd hdv

lemma formalGroupLevel_one_le_ramifiedGoodSubgroup
    (W_d : WeierstrassCurve ℤ_[p]) (hW_eq : ((W_d) ⁄ ℚ_[p]) = E.twistCurve d)
    [(W_d ⁄ ℚ_[p]).IsElliptic] :
    AddSubgroup.map (pointAddEquivOfEq hW_eq).toAddMonoidHom (formalGroupLevel W_d 1 Nat.one_pos) ≤
      ramifiedGoodSubgroup E hp2 d := by
  rintro P ⟨Q, hQ, rfl⟩
  rw [mem_ramifiedGoodSubgroup_iff_norm hp2 hd hdv]
  rcases (mem_formalGroupLevel_iff W_d 1 Nat.one_pos Q).mp hQ with rfl | ⟨x, y, hns, rfl, hx, _⟩
  · exact Or.inl (pointAddEquivOfEq_zero hW_eq)
  · right
    change 1 ≤ ‖((pointAddEquivOfEq hW_eq).toAddMonoidHom (.some x y hns)).xCoord‖
    rw [AddEquiv.coe_toAddMonoidHom, pointAddEquivOfEq_xCoord]
    simpa using hx.le

lemma isOpen_ramifiedGoodSubgroup :
    IsOpen (ramifiedGoodSubgroup E hp2 d : Set (E.twistCurve d).toAffine.Point) := by
  have hd_le : ‖d‖ ≤ 1 := padic_norm_le_one_of_valuation_eq_one hd hdv
  let W_d : WeierstrassCurve ℤ_[p] := E.twistCurve ⟨d, hd_le⟩
  have hW_eq : ((W_d) ⁄ ℚ_[p]) = E.twistCurve d := twistCurve_baseChange_padicInt_eq E ⟨d, hd_le⟩
  have : (W_d ⁄ ℚ_[p]).IsElliptic := hW_eq ▸ E.isElliptic_twist_of_charZero hd
  exact isOpen_of_le_isOpen_addSubgroup
    (formalGroupLevel_one_le_ramifiedGoodSubgroup E hp2 hd hdv W_d hW_eq)
    (isOpen_formalGroupLevel_mapped E W_d hW_eq 1 Nat.one_pos)

lemma isClosed_ramifiedGoodSubgroup :
    IsClosed (ramifiedGoodSubgroup E hp2 d : Set (E.twistCurve d).toAffine.Point) :=
  isClosed_of_isOpen_addSubgroup (isOpen_ramifiedGoodSubgroup E hp2 hd hdv)

lemma isCompact_ramifiedGoodSubgroup :
    IsCompact (ramifiedGoodSubgroup E hp2 d : Set (E.twistCurve d).toAffine.Point) := by
  have : (E.twistCurve d).IsElliptic := E.isElliptic_twist_of_charZero hd
  exact (isClosed_ramifiedGoodSubgroup E hp2 hd hdv).isCompact

private noncomputable def ramifiedRedHom :
    ramifiedGoodSubgroup E hp2 d →+ ZMod p :=
  have hdlt : ‖d‖ < 1 := padic_norm_lt_one_of_valuation_eq_one hd hdv
  { toFun := fun P ↦ cuspCoordRed hdlt P.1
    map_zero' := cuspCoordRed_zero hdlt
    map_add' := fun P Q ↦ (isGoodRamifiedPoint_add_pair hp2 hd hdlt
      ((mem_ramifiedGoodSubgroup_iff_norm hp2 hd hdv P.1).mp P.2)
      ((mem_ramifiedGoodSubgroup_iff_norm hp2 hd hdv Q.1).mp Q.2)).2 }

private lemma nsmul_prime_mem_formalGroupLevel_one
    (W_d : WeierstrassCurve ℤ_[p]) (hW_eq : ((W_d) ⁄ ℚ_[p]) = E.twistCurve d)
    [(W_d ⁄ ℚ_[p]).IsElliptic]
    {P : (E.twistCurve d).toAffine.Point} (hP : P ∈ ramifiedGoodSubgroup E hp2 d) :
    pointAddEquivOfEq hW_eq.symm (p • P) ∈ formalGroupLevel W_d 1 Nat.one_pos := by
  have hdlt : ‖d‖ < 1 := padic_norm_lt_one_of_valuation_eq_one hd hdv
  have hred0 : ramifiedRedHom E hp2 hd hdv (p • (⟨P, hP⟩ : ramifiedGoodSubgroup E hp2 d)) = 0 := by
    rw [map_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  have hpP := (mem_ramifiedGoodSubgroup_iff_norm hp2 hd hdv (p • P)).mp
    ((ramifiedGoodSubgroup E hp2 d).nsmul_mem hP p)
  rcases hpP with h0 | hx
  · rw [h0, pointAddEquivOfEq_zero]; exact (formalGroupLevel W_d 1 Nat.one_pos).zero_mem
  · cases hQ : p • P with
    | zero =>
      change pointAddEquivOfEq hW_eq.symm 0 ∈ _
      rw [pointAddEquivOfEq_zero]
      exact (formalGroupLevel W_d 1 Nat.one_pos).zero_mem
    | some x y hns =>
      rw [hQ] at hx
      have hx1 : 1 ≤ ‖x‖ := by simpa using hx
      have hcusp0 : (cuspParam hdlt hns hx1).toZMod = 0 := by
        have hred0' : cuspCoordRed hdlt (Point.some x y hns) = 0 := by simpa [ramifiedRedHom, hQ] using hred0
        simpa [cuspCoordRed_some_of_le hdlt hns hx1] using hred0'
      exact mem_formalGroupLevel_one_of_one_lt_x hdlt W_d hW_eq hns
        ((cuspParam_toZMod_eq_zero_iff hdlt hns hx1).mp hcusp0)

end RamifiedGoodOdd

end RamifiedGoodBase

/-- **Lemma 2.2**: For an odd prime `p`, `E.HasGoodReductionAt p`, `d ≠ 0` with
`d.valuation = 1`, and ANY point `P : (E.twistCurve d).toAffine.Point`, `2 • P ∈ E_d⁰(ℚ_p)`. -/
theorem twice_mem_ramifiedGoodSubgroup (E : EllipticModelℤ) {p : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (hgood : E.HasGoodReductionAt p) {d : ℚ_[p]} (hd : d ≠ 0)
    (hdv : d.valuation = 1) (P : (E.twistCurve d).toAffine.Point) :
    (2 : ℕ) • P ∈ ramifiedGoodSubgroup E hp2 d := by
  by_cases hP : P ∈ ramifiedGoodSubgroup E hp2 d
  · exact (ramifiedGoodSubgroup E hp2 d).nsmul_mem hP 2
  rw [mem_ramifiedGoodSubgroup_iff_norm hp2 hd hdv] at hP ⊢
  push Not at hP
  rcases hP with ⟨hP0, hXlt⟩
  cases hQ : P with
  | zero => exact absurd hQ hP0
  | some X Y hns =>
    rw [hQ, Point.xCoord_some] at hXlt
    by_cases hY : Y = 0
    · left; subst hY
      rw [two_nsmul, Point.some_add_self_eq_zero_iff hns]
      simp [EllipticModelℤ.twistCurve, WeierstrassCurve.Affine.polynomialY, Polynomial.evalEval]
    have hd_norm : ‖d‖ = (p : ℝ) ^ (-1 : ℤ) := padic_norm_eq_inv_of_valuation_eq_one hd hdv
    have hX_le_d : ‖X‖ ≤ ‖d‖ := hd_norm ▸ (padic_norm_lt_one_iff_le_inv X).mp hXlt
    let X₁ : ℚ_[p] := X / d
    have hX₁_norm : ‖X₁‖ ≤ 1 := by
      dsimp [X₁]; rw [norm_div]; exact (div_le_one (norm_pos_iff.mpr hd)).mpr hX_le_d
    have hcurve := twistCurve_eq_iff hns
    let f₀ : ℚ_[p] := X₁ ^ 3 + (E.a : ℚ_[p]) * X₁ + (E.b : ℚ_[p])
    let f₀' : ℚ_[p] := 3 * X₁ ^ 2 + (E.a : ℚ_[p])
    have hf₀_rel : Y ^ 2 = d ^ 3 * f₀ := by dsimp [f₀, X₁]; field_simp [hd]; linear_combination hcurve
    have hf₀_ne : f₀ ≠ 0 := fun h ↦ hY (sq_eq_zero_iff.mp (by rw [h, mul_zero] at hf₀_rel; exact hf₀_rel))
    have hf₀_int : ‖f₀‖ ≤ 1 := norm_add_le_one (norm_add_le_one (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hX₁_norm)
      (padic_norm_mul_le_one (padic_norm_intCast_le_one E.a) hX₁_norm)) (padic_norm_intCast_le_one E.b)
    have hf₀_val_nonneg : 0 ≤ f₀.valuation := by
      have hp1 : (1 : ℝ) < p := Nat.one_lt_cast.mpr (Fact.out : p.Prime).one_lt
      rw [Padic.norm_eq_zpow_neg_valuation hf₀_ne, ← zpow_zero (p : ℝ), zpow_le_zpow_iff_right₀ hp1] at hf₀_int
      omega
    have hval_rel : 2 * Y.valuation = 3 * d.valuation + f₀.valuation := by
      have h1 : (Y ^ 2).valuation = 2 * Y.valuation := by rw [Padic.valuation_pow]; ring
      have h2 : (d ^ 3 * f₀).valuation = 3 * d.valuation + f₀.valuation := by
        rw [Padic.valuation_mul (pow_ne_zero 3 hd) hf₀_ne, Padic.valuation_pow]; ring
      rw [← h1, hf₀_rel, h2]
    have hf₀_le_d : ‖f₀‖ ≤ ‖d‖ :=
      hd_norm ▸ (padic_norm_le_zpow_iff_le_valuation hf₀_ne 1).mpr (by omega)
    have hf₀_lt_one : ‖f₀‖ < 1 := lt_of_le_of_lt hf₀_le_d (padic_norm_lt_one_of_valuation_eq_one hd hdv)
    have hdisc_ndvd : ¬ ((p : ℤ) ∣ 4 * E.a ^ 3 + 27 * E.b ^ 2) := fun h ↦
      hgood.2 (dvd_mul_of_dvd_right h (-16) : (p : ℤ) ∣ -16 * (4 * E.a ^ 3 + 27 * E.b ^ 2))
    have hdisc_norm : ‖((4 * E.a ^ 3 + 27 * E.b ^ 2 : ℤ) : ℚ_[p])‖ = 1 :=
      padic_norm_intCast_eq_one_of_not_dvd hdisc_ndvd
    have hbez : (4 * (E.a : ℚ_[p]) ^ 2 + 6 * (E.a : ℚ_[p]) * X₁ ^ 2 - 9 * (E.b : ℚ_[p]) * X₁) * f₀' -
        9 * (2 * (E.a : ℚ_[p]) * X₁ - 3 * (E.b : ℚ_[p])) * f₀ =
        ((4 * E.a ^ 3 + 27 * E.b ^ 2 : ℤ) : ℚ_[p]) := by
      dsimp [f₀, f₀']; push_cast; ring
    have hA_le : ‖4 * (E.a : ℚ_[p]) ^ 2 + 6 * (E.a : ℚ_[p]) * X₁ ^ 2 - 9 * (E.b : ℚ_[p]) * X₁‖ ≤ 1 := by
      rw [sub_eq_add_neg]
      refine norm_add_le_one (norm_add_le_one
        (padic_norm_mul_le_one (by simpa using padic_norm_intCast_le_one (p := p) 4)
          (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (padic_norm_intCast_le_one E.a)))
        (padic_norm_mul_le_one (padic_norm_mul_le_one (by simpa using padic_norm_intCast_le_one (p := p) 6)
          (padic_norm_intCast_le_one E.a)) (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hX₁_norm)))
        (by rw [norm_neg]; exact padic_norm_mul_le_one (padic_norm_mul_le_one
          (by simpa using padic_norm_intCast_le_one (p := p) 9) (padic_norm_intCast_le_one E.b)) hX₁_norm)
    have hB_le : ‖9 * (2 * (E.a : ℚ_[p]) * X₁ - 3 * (E.b : ℚ_[p])) * f₀‖ < 1 := by
      have h2 : ‖2 * (E.a : ℚ_[p]) * X₁ - 3 * (E.b : ℚ_[p])‖ ≤ 1 := by
        have h2aX : ‖2 * (E.a : ℚ_[p]) * X₁‖ ≤ 1 :=
          padic_norm_mul_le_one
            (padic_norm_mul_le_one (by simpa using padic_norm_intCast_le_one (p := p) 2)
              (padic_norm_intCast_le_one E.a))
            hX₁_norm
        have h3b : ‖-(3 * (E.b : ℚ_[p]))‖ ≤ 1 := by
          rw [norm_neg]
          exact padic_norm_mul_le_one (by simpa using padic_norm_intCast_le_one (p := p) 3)
            (padic_norm_intCast_le_one E.b)
        rw [sub_eq_add_neg]
        exact norm_add_le_one h2aX h3b
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg f₀)
        (padic_norm_mul_le_one (by simpa using padic_norm_intCast_le_one (p := p) 9) h2)).trans_lt hf₀_lt_one
    have hAf₀'_norm : ‖(4 * (E.a : ℚ_[p]) ^ 2 + 6 * (E.a : ℚ_[p]) * X₁ ^ 2 - 9 * (E.b : ℚ_[p]) * X₁) * f₀'‖ = 1 := by
      have hsub_eq : (4 * (E.a : ℚ_[p]) ^ 2 + 6 * (E.a : ℚ_[p]) * X₁ ^ 2 - 9 * (E.b : ℚ_[p]) * X₁) * f₀' =
          ((4 * E.a ^ 3 + 27 * E.b ^ 2 : ℤ) : ℚ_[p]) +
            9 * (2 * (E.a : ℚ_[p]) * X₁ - 3 * (E.b : ℚ_[p])) * f₀ := by linear_combination hbez
      rw [hsub_eq, norm_add_eq_left_of_lt (hdisc_norm.symm ▸ hB_le), hdisc_norm]
    have hf₀'_le : ‖f₀'‖ ≤ 1 := norm_add_le_one (padic_norm_mul_le_one
      (by simpa using padic_norm_intCast_le_one (p := p) 3) (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hX₁_norm))
      (padic_norm_intCast_le_one E.a)
    have hf₀'_norm : ‖f₀'‖ = 1 := by
      rw [norm_mul] at hAf₀'_norm
      nlinarith [norm_nonneg f₀', norm_nonneg (4 * (E.a : ℚ_[p]) ^ 2 + 6 * (E.a : ℚ_[p]) * X₁ ^ 2 - 9 * (E.b : ℚ_[p]) * X₁)]
    have htwo_norm : ‖(2 : ℚ_[p])‖ = 1 :=
      padicInt_isUnit_iff_norm_eq_one (2 : ℤ_[p]) |>.mp (padicInt_isUnit_two hp2)
    have hy_neg : ¬ (X = X ∧ Y = (E.twistCurve d).toAffine.negY X Y) := by
      rintro ⟨_, hy⟩
      simp only [EllipticModelℤ.twistCurve, WeierstrassCurve.Affine.negY, zero_mul, sub_zero] at hy
      exact hY ((mul_eq_zero.mp (by linear_combination hy : (2 : ℚ_[p]) * Y = 0)).resolve_left (by norm_num))
    set L := (E.twistCurve d).toAffine.slope X X Y Y
    set X₂ := (E.twistCurve d).toAffine.addX X X L
    set Y₂ := (E.twistCurve d).toAffine.addY X X Y L
    obtain ⟨h₂, hadd⟩ : ∃ h₂, (2 : ℕ) • Point.some X Y hns = Point.some X₂ Y₂ h₂ :=
      ⟨_, by dsimp only [X₂, Y₂, L]; rw [two_smul]; exact WeierstrassCurve.Affine.Point.add_some hy_neg⟩
    rw [hadd]
    right
    simp only [Point.xCoord_some]
    have hL_eq : L = (3 * X ^ 2 + (E.a : ℚ_[p]) * d ^ 2) / (2 * Y) := by
      rw [show L = (E.twistCurve d).toAffine.slope X X Y Y from rfl,
        WeierstrassCurve.Affine.slope_of_Y_ne rfl (fun hy ↦ hy_neg ⟨rfl, hy⟩)]
      simp [EllipticModelℤ.twistCurve]; ring
    have hX₂_id : X₂ = d * (f₀' ^ 2 - 8 * X₁ * f₀) / (4 * f₀) := by
      have hx2_eq : X₂ = L ^ 2 - 2 * X := by
        simp [X₂, WeierstrassCurve.Affine.addX, EllipticModelℤ.twistCurve]; ring
      have h1 : 3 * X ^ 2 + (E.a : ℚ_[p]) * d ^ 2 = d ^ 2 * f₀' := by dsimp [f₀', X₁]; field_simp [hd]
      have h2 : X = d * X₁ := by dsimp [X₁]; rw [mul_div_cancel₀ _ hd]
      rw [hx2_eq, hL_eq, h1]
      conv_lhs => rhs; rw [h2]
      rw [show (d ^ 2 * f₀' / (2 * Y)) ^ 2 = d ^ 4 * f₀' ^ 2 / (4 * Y ^ 2) by ring, hf₀_rel]
      field_simp [hd, hf₀_ne]; ring
    have hfour_norm : ‖(4 : ℚ_[p])‖ = 1 := by
      rw [show (4 : ℚ_[p]) = 2 ^ 2 by norm_num, norm_pow, htwo_norm, one_pow]
    have hnum_lt : ‖8 * X₁ * f₀‖ < 1 := by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg f₀) (padic_norm_mul_le_one
        (by simpa using padic_norm_intCast_le_one (p := p) 8) hX₁_norm)).trans_lt hf₀_lt_one
    have hnum_norm : ‖f₀' ^ 2 - 8 * X₁ * f₀‖ = 1 := by
      have hf2 : ‖f₀' ^ 2‖ = 1 := by rw [norm_pow, hf₀'_norm, one_pow]
      rw [sub_eq_add_neg, norm_add_eq_left_of_lt (by simpa [hf2] using hnum_lt), hf2]
    rw [hX₂_id, norm_div, norm_mul, norm_mul, hnum_norm, hfour_norm, mul_one, one_mul]
    exact (one_le_div (norm_pos_iff.mpr hf₀_ne)).mpr hf₀_le_d

end RamifiedGoodSubgroup

/-! ### Section 2: `ramifiedGoodSubgroup ≃ₜ+ ℤ_[p]` for `p ≥ 5` (good reduction) and `p = 3` (`cmCurve`) -/

section RamifiedEquiv

/-- Abstract recognition theorem for `ℤ_[p]`: if a compact T2 topological abelian group `G`
has an open subgroup `U ≃ₜ+ ℤ_[p]`, no nonzero `p`-torsion, `p • G ⊆ U`, and `U ≠ G`,
then `G ≃ₜ+ ℤ_[p]`. -/
noncomputable def continuousAddEquivPadicIntOfOpenSubgroupNsmulMem
    {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [CompactSpace G] {p : ℕ} [Fact p.Prime]
    (U : AddSubgroup G) (_hU : IsOpen (U : Set G)) (e : U ≃ₜ+ ℤ_[p])
    (hp_mem : ∀ x : G, p • x ∈ U) (h_nontriv : ∃ Q : G, Q ∉ U)
    (h_tors : ∀ x : G, p • x = 0 → x = 0) :
    G ≃ₜ+ ℤ_[p] := by
  let Q : G := h_nontriv.choose
  have hQ : Q ∉ U := h_nontriv.choose_spec
  let c : ℤ_[p] := e ⟨p • Q, hp_mem Q⟩
  have hc_ndvd : ¬ ((p : ℤ_[p]) ∣ c) := by
    rintro ⟨z, hz⟩
    let u : U := e.symm z
    have hpu : (⟨p • (u : G), hp_mem u⟩ : U) = p • u := rfl
    have he_eq : e ⟨p • (u : G), hp_mem u⟩ = c := by
      rw [hpu, map_nsmul, nsmul_eq_mul, e.apply_symm_apply, hz]
    have hpuQ : p • (u : G) = p • Q := congrArg Subtype.val (e.injective he_eq)
    have hQu : Q = (u : G) := sub_eq_zero.mp (h_tors _ (by rw [smul_sub, hpuQ, sub_self]))
    exact hQ (hQu ▸ u.2)
  have hc_unit : IsUnit c := (padicInt_isUnit_iff_not_prime_dvd c).mpr hc_ndvd
  let φ : G →+ ℤ_[p] :=
    { toFun := fun x ↦ e ⟨p • x, hp_mem x⟩
      map_zero' := by
        have h0 : (⟨p • (0 : G), hp_mem 0⟩ : U) = 0 := by ext; simp
        rw [h0, map_zero]
      map_add' := fun x y ↦ by
        have hadd : (⟨p • (x + y), hp_mem (x + y)⟩ : U) = ⟨p • x, hp_mem x⟩ + ⟨p • y, hp_mem y⟩ := by
          ext; simp [smul_add]
        rw [hadd, map_add] }
  let ψ : G →+ ℤ_[p] := (mulUnitContinuousAddEquiv hc_unit).symm.toAddEquiv.toAddMonoidHom.comp φ
  have hcont_ψ : Continuous ψ :=
    (mulUnitContinuousAddEquiv hc_unit).symm.continuous.comp
      (e.continuous.comp ((continuous_nsmul p).subtype_mk hp_mem))
  have hinj_ψ : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hφ0 : φ x = 0 := (mulUnitContinuousAddEquiv hc_unit).symm.injective (by simpa [ψ] using hx)
    exact h_tors x (congrArg Subtype.val (e.injective (hφ0.trans (map_zero e).symm)))
  have hψQ : ψ Q = 1 := hc_unit.val_inv_mul
  have hψ_sub : ∀ u : U, ψ (u : G) = (p : ℤ_[p]) * ((↑(hc_unit.unit⁻¹) : ℤ_[p]) * e u) := fun u ↦ by
    have hpu : (⟨p • (u : G), hp_mem u⟩ : U) = p • u := rfl
    have hφu : φ (u : G) = (p : ℤ_[p]) * e u := by
      change e ⟨p • (u : G), hp_mem u⟩ = _; rw [hpu, map_nsmul, nsmul_eq_mul]
    change (↑(hc_unit.unit⁻¹) : ℤ_[p]) * φ (u : G) = _; rw [hφu]; ring
  have hsurj_ψ : Function.Surjective ψ := fun z ↦ by
    let r : ℕ := z.toZMod.val
    have hdvd : (p : ℤ_[p]) ∣ (z - (r : ℤ_[p])) :=
      PadicInt.not_isUnit_iff_dvd.mp (fun h ↦ (padicInt_toZMod_eq_zero_iff _).mp
        (by rw [map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]) h)
    obtain ⟨w, hw⟩ := hdvd
    let u : U := e.symm (c * w)
    refine ⟨r • Q + (u : G), ?_⟩
    rw [map_add, map_nsmul, hψQ, nsmul_eq_mul, mul_one, hψ_sub u]
    have heu : (↑(hc_unit.unit⁻¹) : ℤ_[p]) * e u = w := by
      dsimp [u]; rw [e.apply_symm_apply, ← mul_assoc, hc_unit.val_inv_mul, one_mul]
    rw [heu, ← hw]; ring
  let equiv_add : G ≃+ ℤ_[p] := AddEquiv.ofBijective ψ ⟨hinj_ψ, hsurj_ψ⟩
  have hcont_eq : Continuous equiv_add := hcont_ψ
  exact
    { toAddEquiv := equiv_add
      continuous_toFun := hcont_eq
      continuous_invFun := hcont_eq.homeoOfEquivCompactToT2.symm.continuous }

section QuadraticTorsionFree

private lemma sq_sub_C_irreducible_of_valuation_eq_one {p : ℕ} [Fact p.Prime]
    {d : ℚ_[p]} (hd : d ≠ 0) (hdv : d.valuation = 1) :
    Irreducible (Polynomial.X ^ 2 - Polynomial.C d : Polynomial ℚ_[p]) := by
  have hdeg : (Polynomial.X ^ 2 - Polynomial.C d : Polynomial ℚ_[p]).natDegree = 2 := by
    compute_degree!
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot (by simp [hdeg]) fun r hr ↦ ?_
  have hr2 : r ^ 2 = d := by simpa [sub_eq_zero] using hr
  have hr0 : r ≠ 0 := fun h ↦ hd (by simpa [h] using hr2.symm)
  have hv : (r ^ 2).valuation = 2 * r.valuation := by rw [Padic.valuation_pow]; ring
  rw [hr2, hdv] at hv
  omega

private lemma exact_weierstrass_vieta_identity {K : Type*} [Field K] (a b : K)
    {x₁ y₁ x₂ y₂ x₃ y₃ L ν α β : K}
    (hx₃ : x₃ = L ^ 2 - x₁ - x₂)
    (hy₁ : y₁ = L * x₁ + ν) (hy₂ : y₂ = L * x₂ + ν) (hy₃ : y₃ = L * (x₁ - x₃) - y₁)
    (h_e2 : x₁ * x₂ + x₁ * x₃ + x₂ * x₃ = a - 2 * L * ν)
    (h_e3 : x₁ * x₂ * x₃ = ν ^ 2 - b)
    (hy₁_ne : y₁ ≠ 0) (hy₂_ne : y₂ ≠ 0) (hy₃_ne : y₃ ≠ 0)
    (hβ_ne : β ≠ 0) (hL_eq : L = α / β) (hν_eq : ν = -1 / β)
    (_hden_ne : 1 + a * α ^ 2 + b * α ^ 3 ≠ 0) :
    let z₁ := -x₁ / y₁
    let z₂ := -x₂ / y₂
    let z₃ := -x₃ / y₃
    let w₃ := -1 / y₃
    (z₁ + z₂ - z₃ = -(2 * a * α * β + 3 * b * α ^ 2 * β) / (1 + a * α ^ 2 + b * α ^ 3)) ∧
      (w₃ = α * z₃ - β) := by
  have hy₃_line : -y₃ = L * x₃ + ν := by linear_combination -hy₃ + hy₁
  have hden1_ne : L * x₁ + ν ≠ 0 := hy₁ ▸ hy₁_ne
  have hden2_ne : L * x₂ + ν ≠ 0 := hy₂ ▸ hy₂_ne
  have hden3_ne : L * x₃ + ν ≠ 0 := hy₃_line.symm ▸ neg_ne_zero.mpr hy₃_ne
  constructor
  · have hz₃ : -(-x₃ / y₃) = -x₃ / (L * x₃ + ν) := by rw [← hy₃_line]; ring
    rw [sub_eq_add_neg, hy₁, hy₂, hz₃, div_add_div _ _ hden1_ne hden2_ne,
      div_add_div _ _ (mul_ne_zero hden1_ne hden2_ne) hden3_ne]
    have he1 : x₁ + x₂ + x₃ = L ^ 2 := by linear_combination hx₃
    have hnum_eval : -(x₁ * (L * x₂ + ν) * (L * x₃ + ν) + x₂ * (L * x₁ + ν) * (L * x₃ + ν) +
        x₃ * (L * x₁ + ν) * (L * x₂ + ν)) = -(2 * a * L * ν - 3 * b * L ^ 2) := by
      have hsym : x₁ * (L * x₂ + ν) * (L * x₃ + ν) + x₂ * (L * x₁ + ν) * (L * x₃ + ν) +
          x₃ * (L * x₁ + ν) * (L * x₂ + ν) =
          3 * L ^ 2 * (x₁ * x₂ * x₃) + 2 * L * ν * (x₁ * x₂ + x₁ * x₃ + x₂ * x₃) +
          ν ^ 2 * (x₁ + x₂ + x₃) := by ring
      rw [hsym, he1, h_e2, h_e3]; ring
    have hden_eval : (L * x₁ + ν) * (L * x₂ + ν) * (L * x₃ + ν) = ν ^ 3 + a * L ^ 2 * ν - b * L ^ 3 := by
      have hsym : (L * x₁ + ν) * (L * x₂ + ν) * (L * x₃ + ν) =
          L ^ 3 * (x₁ * x₂ * x₃) + L ^ 2 * ν * (x₁ * x₂ + x₁ * x₃ + x₂ * x₃) +
          L * ν ^ 2 * (x₁ + x₂ + x₃) + ν ^ 3 := by ring
      rw [hsym, he1, h_e2, h_e3]; ring
    rw [show (-x₁ * (L * x₂ + ν) + (L * x₁ + ν) * -x₂) * (L * x₃ + ν) +
        (L * x₁ + ν) * (L * x₂ + ν) * -x₃ =
        -(x₁ * (L * x₂ + ν) * (L * x₃ + ν) + x₂ * (L * x₁ + ν) * (L * x₃ + ν) +
          x₃ * (L * x₁ + ν) * (L * x₂ + ν)) by ring, hnum_eval, hden_eval, hL_eq, hν_eq]
    have hden' : (-1 / β) ^ 3 + a * (α / β) ^ 2 * (-1 / β) - b * (α / β) ^ 3 =
        -(1 + a * α ^ 2 + b * α ^ 3) / β ^ 3 := by field_simp [hβ_ne]; ring
    rw [hden']
    field_simp [hβ_ne, _hden_ne]; ring
  · have hden3' : -1 + α * x₃ ≠ 0 := fun h0 ↦ hden3_ne <| by
      rw [hL_eq, hν_eq, show (α / β) * x₃ + (-1 / β) = (-1 + α * x₃) / β by ring, h0, zero_div]
    rw [show -1 / y₃ = 1 / (L * x₃ + ν) by rw [← hy₃_line]; ring,
      show -x₃ / y₃ = x₃ / (L * x₃ + ν) by rw [← hy₃_line]; ring,
      hL_eq, hν_eq, show (α / β) * x₃ + (-1 / β) = (-1 + α * x₃) / β by ring]
    field_simp [hβ_ne, hden3']; ring

private lemma quadraticExt_formalGroup_torsion_absurd
    {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (E : EllipticModelℤ)
    {K : Type*} [Field K] (sqNormK : K → ℝ)
    (hsqK_nonneg : ∀ x, 0 ≤ sqNormK x)
    (hsqK_zero : sqNormK 0 = 0)
    (hsqK_neg : ∀ x, sqNormK (-x) = sqNormK x)
    (hsqK_add : ∀ x y, sqNormK (x + y) ≤ max (sqNormK x) (sqNormK y))
    (hsqK_mul : ∀ x y, sqNormK (x * y) = sqNormK x * sqNormK y)
    (hsqK_pow : ∀ x (n : ℕ), sqNormK (x ^ n) = sqNormK x ^ n)
    (hsqK_div : ∀ x y, y ≠ 0 → sqNormK (x / y) = sqNormK x / sqNormK y)
    (hsqK_add_eq_left : ∀ x y, sqNormK y < sqNormK x → sqNormK (x + y) = sqNormK x)
    (hsqK_sub : ∀ x y, sqNormK (x - y) ≤ max (sqNormK x) (sqNormK y))
    (hsqK_int : ∀ n : ℤ, sqNormK (n : K) ≤ 1)
    (hsqK_nat_unit : ∀ n : ℕ, 1 ≤ n → n < p → sqNormK (n : K) = 1)
    (hsqK_two : sqNormK (2 : K) = 1)
    (x₁K y₁K : K) (hns₁ : (E.toWeierstrassCurve K).toAffine.Nonsingular x₁K y₁K)
    (hz1_bd : sqNormK (-x₁K / y₁K) = (p : ℝ) ^ (-1 : ℤ))
    (hw1_bd : sqNormK (-1 / y₁K) = (p : ℝ) ^ (-3 : ℤ))
    (hz_p_bd : sqNormK ((p : K) * (-x₁K / y₁K)) = (p : ℝ) ^ (-3 : ℤ))
    (hpQ₁ : p • (Point.some x₁K y₁K hns₁ : (E.toWeierstrassCurve K).toAffine.Point) = 0) :
    False := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hp_gt : (1 : ℝ) < p := Nat.one_lt_cast.mpr (Fact.out : p.Prime).one_lt
  have hp_pow_lt : ∀ m n : ℤ, m < n → (p : ℝ) ^ m < (p : ℝ) ^ n :=
    fun _ _ hmn ↦ (zpow_lt_zpow_iff_right₀ hp_gt).mpr hmn
  have h₂_K : (2 : K) ≠ 0 := by
    intro h0
    have := hsqK_two
    rw [h0, hsqK_zero] at this
    norm_num at this
  let Q₁ : (E.toWeierstrassCurve K).toAffine.Point := Point.some x₁K y₁K hns₁
  have hQ₁_ne : Q₁ ≠ 0 := by simp [Q₁]
  have haddOrd : addOrderOf Q₁ = p := by
    have hdvd : addOrderOf Q₁ ∣ p := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hpQ₁
    rcases (Fact.out : p.Prime).eq_one_or_self_of_dvd _ hdvd with h1 | hp
    · exact False.elim (hQ₁_ne (by simpa [h1] using addOrderOf_nsmul_eq_zero Q₁))
    · exact hp
  have hk_ne0 : ∀ k : ℕ, 1 ≤ k → k ≤ p - 1 → k • Q₁ ≠ 0 := by
    intro k hk1 hkp hk0
    have hpk := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hk0
    rw [haddOrd] at hpk
    have := Nat.le_of_dvd hk1 hpk
    omega
  have hk_coords : ∀ k : ℕ, 1 ≤ k → k ≤ p - 1 →
      ∃ x y : K, ∃ h : (E.toWeierstrassCurve K).toAffine.Nonsingular x y,
        k • Q₁ = Point.some x y h ∧ y ≠ 0 := by
    intro k hk1 hkp
    cases hpt : k • Q₁ with
    | zero => exact False.elim (hk_ne0 k hk1 hkp hpt)
    | some x y h =>
      refine ⟨x, y, h, rfl, ?_⟩
      intro hy0
      subst hy0
      have h2k0 : (2 * k) • Q₁ = 0 := by
        rw [mul_comm 2 k, mul_nsmul, hpt, two_smul]
        have hneg : Point.some x 0 h = -Point.some x 0 h := by
          rw [Point.neg_some]
          congr 1
          simp [EllipticModelℤ.toWeierstrassCurve, WeierstrassCurve.Affine.negY]
        conv_lhs =>
          rhs
          rw [hneg]
        exact add_neg_cancel _
      have hpk2 := addOrderOf_dvd_iff_nsmul_eq_zero.mpr h2k0
      rw [haddOrd] at hpk2
      rcases (Fact.out : p.Prime).dvd_mul.mp hpk2 with h2 | hk
      · have : p = 2 :=
          (Nat.dvd_prime Nat.prime_two).mp h2 |>.resolve_left (Fact.out : p.Prime).ne_one
        exact hp2 this
      · have := Nat.le_of_dvd hk1 hk
        omega
  let xk : ℕ → K :=
    fun k ↦ if h : 1 ≤ k ∧ k ≤ p - 1 then (hk_coords k h.1 h.2).choose else 0
  let yk : ℕ → K :=
    fun k ↦ if h : 1 ≤ k ∧ k ≤ p - 1 then (hk_coords k h.1 h.2).choose_spec.choose else 0
  have hk_spec : ∀ (k : ℕ) (hk1 : 1 ≤ k) (hkp : k ≤ p - 1),
      ∃ h : (E.toWeierstrassCurve K).toAffine.Nonsingular (xk k) (yk k),
        k • Q₁ = Point.some (xk k) (yk k) h ∧ yk k ≠ 0 := by
    intro k hk1 hkp
    have hk : 1 ≤ k ∧ k ≤ p - 1 := ⟨hk1, hkp⟩
    simp only [xk, yk, hk]
    exact (hk_coords k hk1 hkp).choose_spec.choose_spec
  have hpm1_ge1 : 1 ≤ p - 1 := by
    have := (Fact.out : p.Prime).two_le
    omega
  obtain ⟨hns_1, h1_pt, hy1_ne⟩ := hk_spec 1 le_rfl hpm1_ge1
  have hk1_eq_Q : Point.some (xk 1) (yk 1) hns_1 = Point.some x₁K y₁K hns₁ := by
    rw [← h1_pt, one_nsmul]
  have hxk1 : xk 1 = x₁K := by
    simpa using congrArg Point.xCoord hk1_eq_Q
  have hyk1 : yk 1 = y₁K := by
    simpa using congrArg (fun P : (E.toWeierstrassCurve K).toAffine.Point ↦
      match P with | .zero => 0 | .some _ y _ => y) hk1_eq_Q
  let zk : ℕ → K := fun k ↦ -(xk k) / yk k
  let wk : ℕ → K := fun k ↦ -1 / yk k
  let aK : K := (E.a : K)
  let bK : K := (E.b : K)
  have hcurve_k : ∀ k, 1 ≤ k → k ≤ p - 1 → yk k ^ 2 = xk k ^ 3 + aK * xk k + bK := by
    intro k hk1 hkp
    obtain ⟨hnsk, _, _⟩ := hk_spec k hk1 hkp
    have hl := hnsk.left
    simp only [EllipticModelℤ.toWeierstrassCurve, WeierstrassCurve.Affine.equation_iff] at hl
    linear_combination hl
  have hzw_eq : ∀ k, 1 ≤ k → k ≤ p - 1 →
      wk k = zk k ^ 3 + aK * zk k * wk k ^ 2 + bK * wk k ^ 3 := by
    intro k hk1 hkp
    obtain ⟨_, _, hyk0⟩ := hk_spec k hk1 hkp
    have hc := hcurve_k k hk1 hkp
    dsimp [zk, wk]
    field_simp [hyk0]
    linear_combination -hc
  have hsq_z1 : sqNormK (zk 1) = (p : ℝ) ^ (-1 : ℤ) := by
    dsimp [zk]
    rw [hxk1, hyk1]
    exact hz1_bd
  have hsq_w1 : sqNormK (wk 1) = (p : ℝ) ^ (-3 : ℤ) := by
    dsimp [wk]
    rw [hyk1]
    exact hw1_bd
  have hsq_aK : sqNormK aK ≤ 1 := by simpa [aK] using hsqK_int E.a
  have hsq_bK : sqNormK bK ≤ 1 := by simpa [bK] using hsqK_int E.b
  have hsq_le_mul_one : ∀ u v : K, sqNormK u ≤ 1 → sqNormK (u * v) ≤ sqNormK v := by
    intro u v hu
    rw [hsqK_mul]
    exact mul_le_of_le_one_left (hsqK_nonneg v) hu
  have hind : ∀ k : ℕ, 1 ≤ k → k ≤ p - 1 →
      sqNormK (zk k - (k : K) * zk 1) ≤ (p : ℝ) ^ (-5 : ℤ) ∧
      sqNormK (wk k) ≤ (p : ℝ) ^ (-3 : ℤ) := by
    intro k hk1 hkp
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases hk0 : k = 0
      · subst hk0
        simp only [Nat.zero_add, Nat.cast_one, one_mul, sub_self, hsqK_zero]
        exact ⟨(zpow_pos hp_pos _).le, le_of_eq hsq_w1⟩
      · have hk1' : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
        have hkp' : k ≤ p - 1 := by omega
        obtain ⟨ih_z, ih_w⟩ := ih hk1' hkp'
        obtain ⟨hnsk1, hk_pt, hyk_ne⟩ := hk_spec k hk1' hkp'
        obtain ⟨hns_next, hk_next_pt, hy_next_ne⟩ := hk_spec (k + 1) (by omega) hkp
        have hsum_pts : Point.some (xk 1) (yk 1) hns_1 + Point.some (xk k) (yk k) hnsk1 =
            Point.some (xk (k + 1)) (yk (k + 1)) hns_next := by
          rw [← h1_pt, ← hk_pt, ← hk_next_pt, one_nsmul]
          rw [add_comm, ← succ_nsmul Q₁ k]
        have hy_neg :
            ¬ (xk 1 = xk k ∧ yk 1 = (E.toWeierstrassCurve K).toAffine.negY (xk k) (yk k)) := by
          rintro ⟨hx_eq, hy_eq⟩
          have hneg_eq : Point.some (xk 1) (yk 1) hns_1 = -Point.some (xk k) (yk k) hnsk1 := by
            rw [Point.neg_some]
            congr 1
          rw [hneg_eq, neg_add_cancel] at hsum_pts
          simp at hsum_pts
        set L := (E.toWeierstrassCurve K).toAffine.slope (xk 1) (xk k) (yk 1) (yk k)
        set x₃' := (E.toWeierstrassCurve K).toAffine.addX (xk 1) (xk k) L
        set y₃' := (E.toWeierstrassCurve K).toAffine.addY (xk 1) (xk k) (yk 1) L
        obtain ⟨h₃', hadd'⟩ : ∃ h₃',
            Point.some (xk 1) (yk 1) hns_1 + Point.some (xk k) (yk k) hnsk1 =
              Point.some x₃' y₃' h₃' := ⟨_, Point.add_some hy_neg⟩
        have hpt_next :
            Point.some (xk (k + 1)) (yk (k + 1)) hns_next = Point.some x₃' y₃' h₃' :=
          hsum_pts.symm.trans hadd'
        have hx_next_eq : xk (k + 1) = L ^ 2 - xk 1 - xk k := by
          have : xk (k + 1) = x₃' := by
            simpa using congrArg Point.xCoord hpt_next
          rw [this]
          simp [x₃', WeierstrassCurve.Affine.addX, EllipticModelℤ.toWeierstrassCurve]
        have hy_next_eq : yk (k + 1) = L * (xk 1 - xk (k + 1)) - yk 1 := by
          have : yk (k + 1) = y₃' := by
            simpa using congrArg (fun P : (E.toWeierstrassCurve K).toAffine.Point ↦
              match P with | .zero => 0 | .some _ y _ => y) hpt_next
          have hx_eq' : xk (k + 1) = x₃' := by
            simpa using congrArg Point.xCoord hpt_next
          have hx₃'_eq : x₃' = L ^ 2 - xk 1 - xk k := by
            simp [x₃', WeierstrassCurve.Affine.addX, EllipticModelℤ.toWeierstrassCurve]
          rw [this, hx_eq', hx₃'_eq]
          dsimp [y₃']
          simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
            WeierstrassCurve.Affine.negY, WeierstrassCurve.Affine.addX,
            EllipticModelℤ.toWeierstrassCurve]
          ring
        have hstep_from_vieta : ∀ α β : K, β ≠ 0 →
            sqNormK α ≤ (p : ℝ) ^ (-2 : ℤ) → sqNormK β ≤ (p : ℝ) ^ (-3 : ℤ) →
            L = α / β → (yk 1 - L * xk 1 = -1 / β) →
            (xk 1 * xk k + xk 1 * xk (k + 1) + xk k * xk (k + 1) =
              aK - 2 * L * (yk 1 - L * xk 1)) →
            (xk 1 * xk k * xk (k + 1) = (yk 1 - L * xk 1) ^ 2 - bK) →
            sqNormK (zk (k + 1) - ((k + 1 : ℕ) : K) * zk 1) ≤ (p : ℝ) ^ (-5 : ℤ) ∧
            sqNormK (wk (k + 1)) ≤ (p : ℝ) ^ (-3 : ℤ) := by
          intro α β hβ_ne hα_bd hβ_bd hL_eq hν_eq he2 he3
          set ν := yk 1 - L * xk 1
          have hy1_line : yk 1 = L * xk 1 + ν := by
            dsimp [ν]
            ring
          have hyk_line : yk k = L * xk k + ν := by
            by_cases hxeq : xk 1 = xk k
            · have hsq : yk k ^ 2 = yk 1 ^ 2 := by
                rw [hcurve_k k hk1' hkp', hcurve_k 1 le_rfl hpm1_ge1, hxeq]
              rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hy_eq | hy_eq
              · rw [hy_eq, ← hxeq]
                exact hy1_line
              · exfalso
                apply hy_neg
                refine ⟨hxeq, ?_⟩
                simp [EllipticModelℤ.toWeierstrassCurve, WeierstrassCurve.Affine.negY]
                linear_combination hy_eq
            · have hL0 : L = (yk 1 - yk k) / (xk 1 - xk k) :=
                WeierstrassCurve.Affine.slope_of_X_ne hxeq
              dsimp [ν]
              rw [hL0]
              field_simp [sub_ne_zero.mpr hxeq]
              ring
          have hα2 : sqNormK (α ^ 2) ≤ (p : ℝ) ^ (-4 : ℤ) := by
            rw [hsqK_pow]
            calc sqNormK α ^ 2
                ≤ ((p : ℝ) ^ (-2 : ℤ)) ^ 2 := pow_le_pow_left₀ (hsqK_nonneg _) hα_bd 2
            _ = (p : ℝ) ^ (-4 : ℤ) := by
              rw [← zpow_natCast ((p : ℝ) ^ (-2 : ℤ)) 2, ← zpow_mul,
                show (-2 : ℤ) * (2 : ℕ) = -4 by norm_num]
          have hα3 : sqNormK (α ^ 3) ≤ (p : ℝ) ^ (-6 : ℤ) := by
            rw [hsqK_pow]
            calc sqNormK α ^ 3
                ≤ ((p : ℝ) ^ (-2 : ℤ)) ^ 3 := pow_le_pow_left₀ (hsqK_nonneg _) hα_bd 3
            _ = (p : ℝ) ^ (-6 : ℤ) := by
              rw [← zpow_natCast ((p : ℝ) ^ (-2 : ℤ)) 3, ← zpow_mul,
                show (-2 : ℤ) * (3 : ℕ) = -6 by norm_num]
          have hrest_lt1 : sqNormK (aK * α ^ 2 + bK * α ^ 3) < 1 := by
            have h1 : sqNormK (aK * α ^ 2) ≤ (p : ℝ) ^ (-4 : ℤ) :=
              (hsq_le_mul_one aK (α ^ 2) hsq_aK).trans hα2
            have h2 : sqNormK (bK * α ^ 3) ≤ (p : ℝ) ^ (-6 : ℤ) :=
              (hsq_le_mul_one bK (α ^ 3) hsq_bK).trans hα3
            calc sqNormK (aK * α ^ 2 + bK * α ^ 3)
                ≤ max (sqNormK (aK * α ^ 2)) (sqNormK (bK * α ^ 3)) := hsqK_add _ _
            _ ≤ max ((p : ℝ) ^ (-4 : ℤ)) ((p : ℝ) ^ (-6 : ℤ)) := max_le_max h1 h2
            _ = (p : ℝ) ^ (-4 : ℤ) := max_eq_left (le_of_lt (hp_pow_lt (-6) (-4) (by norm_num)))
            _ < (p : ℝ) ^ (0 : ℤ) := hp_pow_lt (-4) 0 (by norm_num)
            _ = 1 := zpow_zero _
          have hden_sq : sqNormK (1 + aK * α ^ 2 + bK * α ^ 3) = 1 := by
            have h1_sq : sqNormK (1 : K) = 1 := by
              have := hsqK_nat_unit 1 le_rfl (Fact.out : p.Prime).one_lt
              simpa using this
            rw [add_assoc, hsqK_add_eq_left 1 (aK * α ^ 2 + bK * α ^ 3)
              (h1_sq.symm ▸ hrest_lt1), h1_sq]
          have hden_ne : 1 + aK * α ^ 2 + bK * α ^ 3 ≠ 0 := by
            intro h0
            rw [h0, hsqK_zero] at hden_sq
            norm_num at hden_sq
          obtain ⟨hz_id, hw_id⟩ := exact_weierstrass_vieta_identity aK bK hx_next_eq
            hy1_line hyk_line hy_next_eq he2 he3 hy1_ne hyk_ne hy_next_ne
            hβ_ne hL_eq hν_eq hden_ne
          have hdiff_bd : sqNormK (zk 1 + zk k - zk (k + 1)) ≤ (p : ℝ) ^ (-5 : ℤ) := by
            change sqNormK (-xk 1 / yk 1 + -xk k / yk k - -xk (k + 1) / yk (k + 1)) ≤
              (p : ℝ) ^ (-5 : ℤ)
            rw [hz_id, hsqK_div _ _ hden_ne, hden_sq, div_one, hsqK_neg]
            have hnum1 : sqNormK (2 * aK * α * β) ≤ (p : ℝ) ^ (-5 : ℤ) := by
              have h2a : sqNormK (2 * aK) ≤ 1 := by
                rw [hsqK_mul, hsqK_two, one_mul]
                exact hsq_aK
              rw [show (2 : K) * aK * α * β = (2 * aK) * (α * β) by ring]
              refine (hsq_le_mul_one (2 * aK) (α * β) h2a).trans ?_
              rw [hsqK_mul]
              calc sqNormK α * sqNormK β
                  ≤ (p : ℝ) ^ (-2 : ℤ) * (p : ℝ) ^ (-3 : ℤ) :=
                    mul_le_mul hα_bd hβ_bd (hsqK_nonneg β) (zpow_nonneg (le_of_lt hp_pos) _)
              _ = (p : ℝ) ^ (-5 : ℤ) := by
                rw [← zpow_add₀ (ne_of_gt hp_pos)]
                congr 1
            have hnum2 : sqNormK (3 * bK * α ^ 2 * β) ≤ (p : ℝ) ^ (-5 : ℤ) := by
              have h3b : sqNormK ((3 : K) * bK) ≤ 1 := by
                have h3_bd : sqNormK ((3 : ℤ) : K) ≤ 1 := hsqK_int 3
                exact (hsq_le_mul_one _ _ (by simpa using h3_bd)).trans hsq_bK
              rw [show (3 : K) * bK * α ^ 2 * β = (3 * bK) * (α ^ 2 * β) by ring]
              refine (hsq_le_mul_one (3 * bK) (α ^ 2 * β) h3b).trans ?_
              rw [hsqK_mul]
              calc sqNormK (α ^ 2) * sqNormK β
                  ≤ (p : ℝ) ^ (-4 : ℤ) * (p : ℝ) ^ (-3 : ℤ) :=
                    mul_le_mul hα2 hβ_bd (hsqK_nonneg β) (zpow_nonneg (le_of_lt hp_pos) _)
              _ = (p : ℝ) ^ (-7 : ℤ) := by
                rw [← zpow_add₀ (ne_of_gt hp_pos)]
                congr 1
              _ ≤ (p : ℝ) ^ (-5 : ℤ) := le_of_lt (hp_pow_lt (-7) (-5) (by norm_num))
            exact (hsqK_add _ _).trans (max_le hnum1 hnum2)
          have hz_next_bd :
              sqNormK (zk (k + 1) - ((k + 1 : ℕ) : K) * zk 1) ≤ (p : ℝ) ^ (-5 : ℤ) := by
            have hsplit : zk (k + 1) - ((k + 1 : ℕ) : K) * zk 1 =
                (zk k - (k : K) * zk 1) - (zk 1 + zk k - zk (k + 1)) := by
              push_cast
              ring
            rw [hsplit]
            exact (hsqK_sub _ _).trans (max_le ih_z hdiff_bd)
          have hzk_next_bd : sqNormK (zk (k + 1)) ≤ (p : ℝ) ^ (-1 : ℤ) := by
            have hsplit : zk (k + 1) =
                ((k + 1 : ℕ) : K) * zk 1 + (zk (k + 1) - ((k + 1 : ℕ) : K) * zk 1) := by ring
            have hk1z : sqNormK (((k + 1 : ℕ) : K) * zk 1) ≤ (p : ℝ) ^ (-1 : ℤ) := by
              have hnat : sqNormK (((k + 1 : ℕ) : K)) ≤ 1 := by
                simpa using hsqK_int (k + 1 : ℤ)
              exact (hsq_le_mul_one _ _ hnat).trans (le_of_eq hsq_z1)
            have h5le1 : (p : ℝ) ^ (-5 : ℤ) ≤ (p : ℝ) ^ (-1 : ℤ) :=
              le_of_lt (hp_pow_lt (-5) (-1) (by norm_num))
            rw [hsplit]
            exact (hsqK_add _ _).trans (max_le hk1z (hz_next_bd.trans h5le1))
          have hwk_next_bd : sqNormK (wk (k + 1)) ≤ (p : ℝ) ^ (-3 : ℤ) := by
            change sqNormK (-1 / yk (k + 1)) ≤ (p : ℝ) ^ (-3 : ℤ)
            rw [hw_id]
            have hαz : sqNormK (α * (-xk (k + 1) / yk (k + 1))) ≤ (p : ℝ) ^ (-3 : ℤ) := by
              change sqNormK (α * zk (k + 1)) ≤ (p : ℝ) ^ (-3 : ℤ)
              rw [hsqK_mul]
              calc sqNormK α * sqNormK (zk (k + 1))
                  ≤ (p : ℝ) ^ (-2 : ℤ) * (p : ℝ) ^ (-1 : ℤ) :=
                    mul_le_mul hα_bd hzk_next_bd (hsqK_nonneg _) (zpow_nonneg (le_of_lt hp_pos) _)
              _ = (p : ℝ) ^ (-3 : ℤ) := by
                rw [← zpow_add₀ (ne_of_gt hp_pos)]
                congr 1
            exact (hsqK_sub _ _).trans (max_le hαz hβ_bd)
          exact ⟨hz_next_bd, hwk_next_bd⟩
        by_cases hx_eq : xk 1 = xk k
        · have hy_eq : yk k = yk 1 := by
            have hsq : yk k ^ 2 = yk 1 ^ 2 := by
              rw [hcurve_k k hk1' hkp', hcurve_k 1 le_rfl hpm1_ge1, hx_eq]
            rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
            · exact h
            · exfalso
              apply hy_neg
              refine ⟨hx_eq, ?_⟩
              simp [EllipticModelℤ.toWeierstrassCurve, WeierstrassCurve.Affine.negY]
              linear_combination h
          have hk_eq1 : k = 1 := by
            by_contra hk_ne1
            have hk2 : 2 ≤ k := by omega
            have hpt_eq : Point.some (xk k) (yk k) hnsk1 = Point.some (xk 1) (yk 1) hns_1 := by
              simp [hx_eq, hy_eq]
            have hk_eq_Q : k • Q₁ = Q₁ := by rw [hk_pt, hpt_eq, ← h1_pt, one_nsmul]
            have hsub0 : (k - 1) • Q₁ = 0 := by
              have hadd' : (k - 1) • Q₁ + Q₁ = k • Q₁ := by
                calc (k - 1) • Q₁ + Q₁
                    = (k - 1 + 1) • Q₁ := (succ_nsmul Q₁ (k - 1)).symm
                _ = k • Q₁ := by
                  congr 1
                  omega
              rw [hk_eq_Q] at hadd'
              have hsub := congrArg (· - Q₁) hadd'
              simpa using hsub
            exact hk_ne0 (k - 1) (by omega) (by omega) hsub0
          subst hk_eq1
          have hL_eq_tan : L = (3 * xk 1 ^ 2 + aK) / (2 * yk 1) := by
            have hne : yk 1 ≠ (E.toWeierstrassCurve K).toAffine.negY (xk 1) (yk 1) :=
              fun hy ↦ hy_neg ⟨rfl, hy⟩
            rw [show L = (E.toWeierstrassCurve K).toAffine.slope
                (xk 1) (xk 1) (yk 1) (yk 1) from rfl,
              WeierstrassCurve.Affine.slope_of_Y_ne rfl hne]
            simp [EllipticModelℤ.toWeierstrassCurve, aK]
            ring
          let tden := 1 - 2 * aK * zk 1 * wk 1 - 3 * bK * wk 1 ^ 2
          have htden_sq : sqNormK tden = 1 := by
            have h2azw : sqNormK (2 * aK * zk 1 * wk 1) ≤ (p : ℝ) ^ (-4 : ℤ) := by
              have h2a : sqNormK (2 * aK) ≤ 1 := by
                rw [hsqK_mul, hsqK_two, one_mul]
                exact hsq_aK
              rw [show 2 * aK * zk 1 * wk 1 = (2 * aK) * (zk 1 * wk 1) by ring]
              refine (hsq_le_mul_one _ _ h2a).trans ?_
              rw [hsqK_mul, hsq_z1, hsq_w1, ← zpow_add₀ (ne_of_gt hp_pos),
                show (-1 : ℤ) + (-3 : ℤ) = -4 by norm_num]
            have h3bw2 : sqNormK (3 * bK * wk 1 ^ 2) ≤ (p : ℝ) ^ (-6 : ℤ) := by
              have h3b : sqNormK ((3 : K) * bK) ≤ 1 :=
                (hsq_le_mul_one _ _ (by simpa using hsqK_int 3)).trans hsq_bK
              rw [show (3 : K) * bK * wk 1 ^ 2 = ((3 : K) * bK) * wk 1 ^ 2 by ring]
              refine (hsq_le_mul_one _ _ h3b).trans ?_
              rw [hsqK_pow, hsq_w1, ← zpow_natCast ((p : ℝ) ^ (-3 : ℤ)) 2, ← zpow_mul,
                show (-3 : ℤ) * (2 : ℕ) = -6 by norm_num]
            have hrest_lt1 : sqNormK (-2 * aK * zk 1 * wk 1 - 3 * bK * wk 1 ^ 2) < 1 := by
              have h1 : sqNormK (-2 * aK * zk 1 * wk 1) ≤ (p : ℝ) ^ (-4 : ℤ) := by
                rw [show (-2 : K) * aK * zk 1 * wk 1 = -(2 * aK * zk 1 * wk 1) by ring, hsqK_neg]
                exact h2azw
              have h2 : sqNormK (3 * bK * wk 1 ^ 2) ≤ (p : ℝ) ^ (-6 : ℤ) := h3bw2
              calc sqNormK (-2 * aK * zk 1 * wk 1 - 3 * bK * wk 1 ^ 2)
                  ≤ max (sqNormK (-2 * aK * zk 1 * wk 1))
                      (sqNormK (3 * bK * wk 1 ^ 2)) := hsqK_sub _ _
              _ ≤ max ((p : ℝ) ^ (-4 : ℤ)) ((p : ℝ) ^ (-6 : ℤ)) := max_le_max h1 h2
              _ = (p : ℝ) ^ (-4 : ℤ) :=
                max_eq_left (le_of_lt (hp_pow_lt (-6) (-4) (by norm_num)))
              _ < (p : ℝ) ^ (0 : ℤ) := hp_pow_lt (-4) 0 (by norm_num)
              _ = 1 := zpow_zero _
            have h1_sq : sqNormK (1 : K) = 1 := by
              simpa using hsqK_nat_unit 1 le_rfl (Fact.out : p.Prime).one_lt
            have htd_eq : tden = 1 + (-2 * aK * zk 1 * wk 1 - 3 * bK * wk 1 ^ 2) := by
              dsimp [tden]
              ring
            rw [htd_eq, hsqK_add_eq_left 1 _ (h1_sq.symm ▸ hrest_lt1), h1_sq]
          have htden_ne : tden ≠ 0 := fun h ↦ by
            rw [h, hsqK_zero] at htden_sq
            norm_num at htden_sq
          let α := (3 * zk 1 ^ 2 + aK * wk 1 ^ 2) / tden
          let β := wk 1 - α * zk 1
          have hα_bd : sqNormK α ≤ (p : ℝ) ^ (-2 : ℤ) := by
            dsimp [α]
            rw [hsqK_div _ _ htden_ne, htden_sq, div_one]
            have h1 : sqNormK (3 * zk 1 ^ 2) ≤ (p : ℝ) ^ (-2 : ℤ) := by
              refine (hsq_le_mul_one 3 (zk 1 ^ 2) (by simpa using hsqK_int 3)).trans ?_
              rw [hsqK_pow, hsq_z1, ← zpow_natCast ((p : ℝ) ^ (-1 : ℤ)) 2, ← zpow_mul,
                show (-1 : ℤ) * (2 : ℕ) = -2 by norm_num]
            have h2 : sqNormK (aK * wk 1 ^ 2) ≤ (p : ℝ) ^ (-2 : ℤ) := by
              refine (hsq_le_mul_one aK (wk 1 ^ 2) hsq_aK).trans ?_
              rw [hsqK_pow, hsq_w1, ← zpow_natCast ((p : ℝ) ^ (-3 : ℤ)) 2, ← zpow_mul,
                show (-3 : ℤ) * (2 : ℕ) = -6 by norm_num]
              exact le_of_lt (hp_pow_lt (-6) (-2) (by norm_num))
            exact (hsqK_add _ _).trans (max_le h1 h2)
          have hβ_eq : β = -2 * wk 1 / tden := by
            have hzw1 := hzw_eq 1 le_rfl hpm1_ge1
            dsimp [β, α]
            field_simp [htden_ne]
            dsimp [tden]
            linear_combination 3 * hzw1
          have hβ_ne : β ≠ 0 := by
            rw [hβ_eq]
            apply div_ne_zero _ htden_ne
            apply mul_ne_zero (neg_ne_zero.mpr h₂_K)
            dsimp [wk]
            exact div_ne_zero (by norm_num) hy1_ne
          have hβ_bd : sqNormK β ≤ (p : ℝ) ^ (-3 : ℤ) := by
            rw [hβ_eq, hsqK_div _ _ htden_ne, htden_sq, div_one,
              show (-2 : K) * wk 1 = -(2 * wk 1) by ring, hsqK_neg, hsqK_mul, hsqK_two,
              one_mul, hsq_w1]
          have hL_rel : L = α / β := by
            rw [hL_eq_tan, hβ_eq]
            dsimp [α]
            field_simp [htden_ne]
            dsimp [wk, zk]
            field_simp [h₂_K, hy1_ne]
          have hν_rel : yk 1 - L * xk 1 = -1 / β := by
            have hc1 := hcurve_k 1 le_rfl hpm1_ge1
            rw [hL_eq_tan, hβ_eq]
            field_simp [htden_ne]
            dsimp [tden, zk, wk]
            field_simp [h₂_K, hy1_ne]
            linear_combination 3 * hc1
          have he2 : xk 1 * xk 1 + xk 1 * xk (1 + 1) + xk 1 * xk (1 + 1) =
              aK - 2 * L * (yk 1 - L * xk 1) := by
            rw [hx_next_eq, hL_eq_tan]
            field_simp [h₂_K, hy1_ne]
            ring
          have he3 : xk 1 * xk 1 * xk (1 + 1) = (yk 1 - L * xk 1) ^ 2 - bK := by
            have hc1 := hcurve_k 1 le_rfl hpm1_ge1
            rw [hx_next_eq, hL_eq_tan]
            field_simp [h₂_K, hy1_ne]
            linear_combination -4 * yk 1 ^ 2 * hc1
          exact hstep_from_vieta α β hβ_ne hα_bd hβ_bd
            hL_rel hν_rel he2 he3
        · have hk_ne1 : k ≠ 1 := fun h ↦ hx_eq (by rw [h])
          have hk2 : 2 ≤ k := by omega
          have hzk_ne_z1 : zk k ≠ zk 1 := by
            intro hz_eq
            have hdiff_eq : zk k - (k : K) * zk 1 = -(((k - 1 : ℕ) : K) * zk 1) := by
              rw [hz_eq, Nat.cast_sub hk1', Nat.cast_one]
              ring
            have hsq_rhs : sqNormK (-(((k - 1 : ℕ) : K) * zk 1)) = (p : ℝ) ^ (-1 : ℤ) := by
              rw [hsqK_neg, hsqK_mul, hsqK_nat_unit (k - 1) (by omega) (by omega), one_mul, hsq_z1]
            rw [hdiff_eq, hsq_rhs] at ih_z
            exact not_lt_of_ge ih_z (hp_pow_lt (-5) (-1) (by norm_num))
          let sden := 1 - aK * zk 1 * (wk k + wk 1) - bK * (wk k ^ 2 + wk k * wk 1 + wk 1 ^ 2)
          have hzk_bd : sqNormK (zk k) = (p : ℝ) ^ (-1 : ℤ) := by
            have hsplit : zk k = (k : K) * zk 1 + (zk k - (k : K) * zk 1) := by ring
            have hkz1 : sqNormK ((k : K) * zk 1) = (p : ℝ) ^ (-1 : ℤ) := by
              rw [hsqK_mul, hsqK_nat_unit k hk1' (by omega), one_mul, hsq_z1]
            have hlt_pow : sqNormK (zk k - (k : K) * zk 1) < sqNormK ((k : K) * zk 1) := by
              rw [hkz1]
              exact lt_of_le_of_lt ih_z (hp_pow_lt (-5) (-1) (by norm_num))
            rw [hsplit, hsqK_add_eq_left ((k : K) * zk 1) _ hlt_pow, hkz1]
          have hsden_sq : sqNormK sden = 1 := by
            have hwsum : sqNormK (wk k + wk 1) ≤ (p : ℝ) ^ (-3 : ℤ) :=
              (hsqK_add _ _).trans (max_le ih_w (le_of_eq hsq_w1))
            have h1 : sqNormK (aK * zk 1 * (wk k + wk 1)) ≤ (p : ℝ) ^ (-4 : ℤ) := by
              rw [show aK * zk 1 * (wk k + wk 1) = aK * (zk 1 * (wk k + wk 1)) by ring]
              refine (hsq_le_mul_one _ _ hsq_aK).trans ?_
              rw [hsqK_mul, hsq_z1]
              calc (p : ℝ) ^ (-1 : ℤ) * sqNormK (wk k + wk 1)
                  ≤ (p : ℝ) ^ (-1 : ℤ) * (p : ℝ) ^ (-3 : ℤ) :=
                    mul_le_mul_of_nonneg_left hwsum (zpow_nonneg (le_of_lt hp_pos) _)
              _ = (p : ℝ) ^ (-4 : ℤ) := by
                rw [← zpow_add₀ (ne_of_gt hp_pos)]
                congr 1
            have h2 :
                sqNormK (bK * (wk k ^ 2 + wk k * wk 1 + wk 1 ^ 2)) ≤ (p : ℝ) ^ (-6 : ℤ) := by
              refine (hsq_le_mul_one _ _ hsq_bK).trans ?_
              have hww1 : sqNormK (wk k ^ 2) ≤ (p : ℝ) ^ (-6 : ℤ) := by
                rw [hsqK_pow]
                calc sqNormK (wk k) ^ 2
                    ≤ ((p : ℝ) ^ (-3 : ℤ)) ^ 2 := pow_le_pow_left₀ (hsqK_nonneg _) ih_w 2
                _ = (p : ℝ) ^ (-6 : ℤ) := by
                  rw [← zpow_natCast ((p : ℝ) ^ (-3 : ℤ)) 2, ← zpow_mul,
                    show (-3 : ℤ) * (2 : ℕ) = -6 by norm_num]
              have hww2 : sqNormK (wk k * wk 1) ≤ (p : ℝ) ^ (-6 : ℤ) := by
                rw [hsqK_mul, hsq_w1]
                calc sqNormK (wk k) * (p : ℝ) ^ (-3 : ℤ)
                    ≤ (p : ℝ) ^ (-3 : ℤ) * (p : ℝ) ^ (-3 : ℤ) :=
                      mul_le_mul_of_nonneg_right ih_w (zpow_nonneg (le_of_lt hp_pos) _)
                _ = (p : ℝ) ^ (-6 : ℤ) := by
                  rw [← zpow_add₀ (ne_of_gt hp_pos)]
                  congr 1
              have hww3 : sqNormK (wk 1 ^ 2) ≤ (p : ℝ) ^ (-6 : ℤ) := by
                rw [hsqK_pow, hsq_w1, ← zpow_natCast ((p : ℝ) ^ (-3 : ℤ)) 2, ← zpow_mul,
                  show (-3 : ℤ) * (2 : ℕ) = -6 by norm_num]
              exact (hsqK_add _ _).trans (max_le ((hsqK_add _ _).trans (max_le hww1 hww2)) hww3)
            have hrest_lt1 :
                sqNormK (-(aK * zk 1 * (wk k + wk 1)) -
                  bK * (wk k ^ 2 + wk k * wk 1 + wk 1 ^ 2)) < 1 := by
              calc sqNormK (-(aK * zk 1 * (wk k + wk 1)) -
                      bK * (wk k ^ 2 + wk k * wk 1 + wk 1 ^ 2))
                  ≤ max (sqNormK (-(aK * zk 1 * (wk k + wk 1))))
                      (sqNormK (bK * (wk k ^ 2 + wk k * wk 1 + wk 1 ^ 2))) := hsqK_sub _ _
              _ ≤ max ((p : ℝ) ^ (-4 : ℤ)) ((p : ℝ) ^ (-6 : ℤ)) := by
                rw [hsqK_neg]
                exact max_le_max h1 h2
              _ = (p : ℝ) ^ (-4 : ℤ) :=
                max_eq_left (le_of_lt (hp_pow_lt (-6) (-4) (by norm_num)))
              _ < (p : ℝ) ^ (0 : ℤ) := hp_pow_lt (-4) 0 (by norm_num)
              _ = 1 := zpow_zero _
            have h1_sq : sqNormK (1 : K) = 1 := by
              simpa using hsqK_nat_unit 1 le_rfl (Fact.out : p.Prime).one_lt
            have hsd_eq :
                sden = 1 + (-(aK * zk 1 * (wk k + wk 1)) -
                  bK * (wk k ^ 2 + wk k * wk 1 + wk 1 ^ 2)) := by
              dsimp [sden]
              ring
            rw [hsd_eq, hsqK_add_eq_left 1 _ (h1_sq.symm ▸ hrest_lt1), h1_sq]
          have hsden_ne : sden ≠ 0 := fun h ↦ by
            rw [h, hsqK_zero] at hsden_sq
            norm_num at hsden_sq
          let α := (zk k ^ 2 + zk k * zk 1 + zk 1 ^ 2 + aK * wk k ^ 2) / sden
          let β := wk 1 - α * zk 1
          have hα_bd : sqNormK α ≤ (p : ℝ) ^ (-2 : ℤ) := by
            dsimp [α]
            rw [hsqK_div _ _ hsden_ne, hsden_sq, div_one]
            have h1 : sqNormK (zk k ^ 2) ≤ (p : ℝ) ^ (-2 : ℤ) := by
              rw [hsqK_pow, hzk_bd, ← zpow_natCast ((p : ℝ) ^ (-1 : ℤ)) 2, ← zpow_mul,
                show (-1 : ℤ) * (2 : ℕ) = -2 by norm_num]
            have h2 : sqNormK (zk k * zk 1) ≤ (p : ℝ) ^ (-2 : ℤ) := by
              rw [hsqK_mul, hzk_bd, hsq_z1, ← zpow_add₀ (ne_of_gt hp_pos),
                show (-1 : ℤ) + (-1 : ℤ) = -2 by norm_num]
            have h3 : sqNormK (zk 1 ^ 2) ≤ (p : ℝ) ^ (-2 : ℤ) := by
              rw [hsqK_pow, hsq_z1, ← zpow_natCast ((p : ℝ) ^ (-1 : ℤ)) 2, ← zpow_mul,
                show (-1 : ℤ) * (2 : ℕ) = -2 by norm_num]
            have h4 : sqNormK (aK * wk k ^ 2) ≤ (p : ℝ) ^ (-2 : ℤ) := by
              refine (hsq_le_mul_one _ _ hsq_aK).trans ?_
              rw [hsqK_pow]
              calc sqNormK (wk k) ^ 2
                  ≤ ((p : ℝ) ^ (-3 : ℤ)) ^ 2 := pow_le_pow_left₀ (hsqK_nonneg _) ih_w 2
              _ = (p : ℝ) ^ (-6 : ℤ) := by
                rw [← zpow_natCast ((p : ℝ) ^ (-3 : ℤ)) 2, ← zpow_mul,
                  show (-3 : ℤ) * (2 : ℕ) = -6 by norm_num]
              _ ≤ (p : ℝ) ^ (-2 : ℤ) := le_of_lt (hp_pow_lt (-6) (-2) (by norm_num))
            exact (hsqK_add _ _).trans
              (max_le ((hsqK_add _ _).trans (max_le ((hsqK_add _ _).trans (max_le h1 h2)) h3)) h4)
          have hα_slope : α * (zk k - zk 1) = wk k - wk 1 := by
            have hzw1 := hzw_eq 1 le_rfl hpm1_ge1
            have hzwk := hzw_eq k hk1' hkp'
            dsimp [α]
            rw [div_mul_eq_mul_div, div_eq_iff hsden_ne]
            dsimp [sden]
            linear_combination hzw1 - hzwk
          have hwk_line : wk k = α * zk k + β := by
            dsimp [β]
            linear_combination -hα_slope
          have hβ_ne : β ≠ 0 := by
            intro hβ0
            have h1' : wk 1 = α * zk 1 := by
              dsimp [β] at hβ0
              linear_combination hβ0
            have h2' : wk k = α * zk k := by linear_combination hwk_line + hβ0
            have hx1_eq : 1 = α * xk 1 := by
              dsimp [wk, zk] at h1'
              field_simp [hy1_ne] at h1'
              linear_combination -h1'
            have hxk_eq : 1 = α * xk k := by
              dsimp [wk, zk] at h2'
              field_simp [hyk_ne] at h2'
              linear_combination -h2'
            have hα_ne : α ≠ 0 := fun h ↦ by simp [h] at hx1_eq
            exact hx_eq (mul_left_cancel₀ hα_ne (hx1_eq.symm.trans hxk_eq))
          have hβ_bd : sqNormK β ≤ (p : ℝ) ^ (-3 : ℤ) := by
            dsimp [β]
            have hαz : sqNormK (α * zk 1) ≤ (p : ℝ) ^ (-3 : ℤ) := by
              rw [hsqK_mul, hsq_z1]
              calc sqNormK α * (p : ℝ) ^ (-1 : ℤ)
                  ≤ (p : ℝ) ^ (-2 : ℤ) * (p : ℝ) ^ (-1 : ℤ) :=
                    mul_le_mul_of_nonneg_right hα_bd (zpow_nonneg (le_of_lt hp_pos) _)
              _ = (p : ℝ) ^ (-3 : ℤ) := by
                rw [← zpow_add₀ (ne_of_gt hp_pos)]
                congr 1
            exact (hsqK_sub _ _).trans (max_le hsq_w1.le hαz)
          have hL0 : L = (yk 1 - yk k) / (xk 1 - xk k) :=
            WeierstrassCurve.Affine.slope_of_X_ne hx_eq
          have hL_rel : L = α / β := by
            rw [hL0]
            have hβy1 : β * yk 1 = α * xk 1 - 1 := by
              have hw1 : wk 1 = α * zk 1 + β := by
                dsimp [β]
                ring
              dsimp [wk, zk] at hw1
              field_simp [hy1_ne] at hw1
              linear_combination -hw1
            have hβyk : β * yk k = α * xk k - 1 := by
              dsimp [wk, zk] at hwk_line
              field_simp [hyk_ne] at hwk_line
              linear_combination -hwk_line
            field_simp [sub_ne_zero.mpr hx_eq, hβ_ne]
            linear_combination hβy1 - hβyk
          have hν_rel : yk 1 - L * xk 1 = -1 / β := by
            rw [hL_rel]
            have hβy1 : β * yk 1 = α * xk 1 - 1 := by
              have hw1 : wk 1 = α * zk 1 + β := by
                dsimp [β]
                ring
              dsimp [wk, zk] at hw1
              field_simp [hy1_ne] at hw1
              linear_combination -hw1
            field_simp [hβ_ne]
            linear_combination hβy1
          have hP1_line : (xk 1 ^ 3 + aK * xk 1 + bK) - (L * xk 1 + (yk 1 - L * xk 1)) ^ 2 = 0 := by
            have hc := hcurve_k 1 le_rfl hpm1_ge1
            have hy1l : yk 1 = L * xk 1 + (yk 1 - L * xk 1) := by ring
            rw [← hy1l]
            linear_combination -hc
          have hPk_line : (xk k ^ 3 + aK * xk k + bK) - (L * xk k + (yk 1 - L * xk 1)) ^ 2 = 0 := by
            have hc := hcurve_k k hk1' hkp'
            have hykl : yk k = L * xk k + (yk 1 - L * xk 1) := by
              rw [hL0]
              field_simp [sub_ne_zero.mpr hx_eq]
              ring
            rw [← hykl]
            linear_combination -hc
          have he2 : xk 1 * xk k + xk 1 * xk (k + 1) + xk k * xk (k + 1) =
              aK - 2 * L * (yk 1 - L * xk 1) := by
            have hdiff : (xk 1 - xk k) * (xk 1 ^ 2 + xk 1 * xk k + xk k ^ 2 -
                L ^ 2 * (xk 1 + xk k) + (aK - 2 * L * (yk 1 - L * xk 1))) = 0 := by
              linear_combination hP1_line - hPk_line
            have hfac0 := (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hx_eq)
            rw [hx_next_eq]
            linear_combination -hfac0
          have he3 : xk 1 * xk k * xk (k + 1) = (yk 1 - L * xk 1) ^ 2 - bK := by
            have hdiff : (xk 1 - xk k) * (((yk 1 - L * xk 1) ^ 2 - bK) -
                xk 1 * xk k * (L ^ 2 - xk 1 - xk k)) = 0 := by
              linear_combination xk k * hP1_line - xk 1 * hPk_line
            have hfac0 := (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hx_eq)
            rw [hx_next_eq]
            linear_combination -hfac0
          exact hstep_from_vieta α β hβ_ne hα_bd hβ_bd
            hL_rel hν_rel he2 he3
  have hpm1_mem := hind (p - 1) hpm1_ge1 le_rfl
  have hpm1_neg : (p - 1) • Q₁ = -Q₁ := by
    apply eq_neg_of_add_eq_zero_left
    calc (p - 1) • Q₁ + Q₁ = (p - 1 + 1) • Q₁ := (succ_nsmul Q₁ (p - 1)).symm
    _ = p • Q₁ := by
      congr 1
      omega
    _ = 0 := hpQ₁
  obtain ⟨hns_pm1, hpm1_pt, _⟩ := hk_spec (p - 1) hpm1_ge1 le_rfl
  have hpt_neg : Point.some (xk (p - 1)) (yk (p - 1)) hns_pm1 =
      Point.some (xk 1) ((E.toWeierstrassCurve K).toAffine.negY (xk 1) (yk 1))
        ((nonsingular_neg (W' := (E.toWeierstrassCurve K).toAffine) (xk 1) (yk 1)).mpr hns_1) := by
    rw [← hpm1_pt, hpm1_neg]
    conv_lhs => rw [← one_nsmul Q₁, h1_pt, Point.neg_some]
  have hx_pm1 : xk (p - 1) = xk 1 := by
    simpa using congrArg Point.xCoord hpt_neg
  have hy_pm1 : yk (p - 1) = -(yk 1) := by
    have hy := congrArg (fun P : (E.toWeierstrassCurve K).toAffine.Point ↦
      match P with | .zero => (0 : K) | .some _ y _ => y) hpt_neg
    simpa [EllipticModelℤ.toWeierstrassCurve, WeierstrassCurve.Affine.negY] using hy
  have hz_pm1 : zk (p - 1) = -(zk 1) := by
    dsimp [zk]
    rw [hx_pm1, hy_pm1]
    ring
  have hpm1_cast : ((p - 1 : ℕ) : K) = (p : K) - 1 := by
    rw [Nat.cast_sub (Fact.out : p.Prime).one_lt.le, Nat.cast_one]
  have hdiff_pm1 : zk (p - 1) - ((p - 1 : ℕ) : K) * zk 1 = -(p : K) * zk 1 := by
    rw [hz_pm1, hpm1_cast]
    ring
  have hsq_final : sqNormK (zk (p - 1) - ((p - 1 : ℕ) : K) * zk 1) = (p : ℝ) ^ (-3 : ℤ) := by
    rw [hdiff_pm1, show -(p : K) * zk 1 = -((p : K) * zk 1) by ring, hsqK_neg]
    dsimp [zk]
    rw [hxk1, hyk1]
    exact hz_p_bd
  have hle := hpm1_mem.1
  rw [hsq_final] at hle
  exact not_lt_of_ge hle (hp_pow_lt (-5) (-3) (by norm_num))

end QuadraticTorsionFree

section RamifiedTorsionAndEquiv

variable (E : EllipticModelℤ) {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)

private lemma hensel_ramifiedGood_unit_point {d : ℚ_[p]} (hd : d ≠ 0) (hdv : d.valuation = 1)
    (W_d : WeierstrassCurve ℤ_[p]) (hW_eq : ((W_d) ⁄ ℚ_[p]) = E.twistCurve d)
    [(W_d ⁄ ℚ_[p]).IsElliptic] :
    ∃ Q : (E.twistCurve d).toAffine.Point,
      Q ∈ ramifiedGoodSubgroup E hp2 d ∧
      pointAddEquivOfEq hW_eq.symm Q ∉ formalGroupLevel W_d 1 Nat.one_pos := by
  have hd_le : ‖d‖ ≤ 1 := padic_norm_le_one_of_valuation_eq_one hd hdv
  have hdlt : ‖d‖ < 1 := padic_norm_lt_one_of_valuation_eq_one hd hdv
  let d_int : ℤ_[p] := ⟨d, hd_le⟩
  let c_int : ℤ_[p] := 1 + (E.a : ℤ_[p]) * d_int ^ 2 + (E.b : ℤ_[p]) * d_int ^ 3
  let F : Polynomial ℤ_[p] := Polynomial.X ^ 2 - Polynomial.C c_int
  have htwo_norm : ‖((2 : ℤ_[p]) : ℚ_[p])‖ = 1 :=
    padicInt_isUnit_iff_norm_eq_one (2 : ℤ_[p]) |>.mp (padicInt_isUnit_two hp2)
  have hderiv : (Polynomial.aeval (1 : ℤ_[p])) (Polynomial.derivative F) = (2 : ℤ_[p]) := by
    simp [F]; norm_num
  have heval_lt : ‖(Polynomial.aeval (1 : ℤ_[p])) F‖ <
      ‖(Polynomial.aeval (1 : ℤ_[p])) (Polynomial.derivative F)‖ ^ 2 := by
    change ‖((Polynomial.aeval (1 : ℤ_[p])) F : ℚ_[p])‖ <
      ‖((Polynomial.aeval (1 : ℤ_[p])) (Polynomial.derivative F) : ℚ_[p])‖ ^ 2
    rw [hderiv, htwo_norm, one_pow, show (Polynomial.aeval (1 : ℤ_[p])) F =
      -((E.a : ℤ_[p]) * d_int ^ 2 + (E.b : ℤ_[p]) * d_int ^ 3) by simp [F, c_int]; ring]
    push_cast; rw [norm_neg]
    exact norm_add_lt
      (by rw [norm_mul, norm_pow]; exact (mul_le_of_le_one_left (pow_nonneg (norm_nonneg d) 2)
        (padic_norm_intCast_le_one E.a)).trans_lt (pow_lt_one₀ (norm_nonneg d) hdlt (by norm_num)))
      (by rw [norm_mul, norm_pow]; exact (mul_le_of_le_one_left (pow_nonneg (norm_nonneg d) 3)
        (padic_norm_intCast_le_one E.b)).trans_lt (pow_lt_one₀ (norm_nonneg d) hdlt (by norm_num)))
  obtain ⟨Y₀, hY₀_root, hY₀_near, _⟩ := hensels_lemma heval_lt
  have hY₀_sq : Y₀ ^ 2 = c_int := sub_eq_zero.mp (by simpa [F] using hY₀_root)
  have hY₀_norm : ‖(Y₀ : ℚ_[p])‖ = 1 := by
    rw [hderiv] at hY₀_near
    have hdiff_lt : ‖(Y₀ : ℚ_[p]) - 1‖ < 1 := by
      change ‖((Y₀ - 1 : ℤ_[p]) : ℚ_[p])‖ < ‖((2 : ℤ_[p]) : ℚ_[p])‖ at hY₀_near
      rwa [htwo_norm] at hY₀_near
    rw [show (Y₀ : ℚ_[p]) = 1 + ((Y₀ : ℚ_[p]) - 1) by ring,
      norm_add_eq_left_of_lt (by simpa using hdiff_lt), norm_one]
  have hY₀_ne : (Y₀ : ℚ_[p]) ≠ 0 := fun h ↦ by simp [h] at hY₀_norm
  have hns : (E.twistCurve d).toAffine.Nonsingular 1 (Y₀ : ℚ_[p]) := by
    refine ⟨?_, Or.inr ?_⟩
    · simp only [EllipticModelℤ.twistCurve, WeierstrassCurve.Affine.equation_iff]
      have hcoe := congrArg (algebraMap ℤ_[p] ℚ_[p]) hY₀_sq
      simp only [c_int, map_pow, map_add, map_one, map_mul, map_intCast] at hcoe
      change (Y₀ : ℚ_[p]) ^ 2 = 1 + (E.a : ℚ_[p]) * d ^ 2 + (E.b : ℚ_[p]) * d ^ 3 at hcoe
      linear_combination hcoe
    · simp only [EllipticModelℤ.twistCurve, WeierstrassCurve.Affine.polynomialY, Polynomial.evalEval]
      simpa using mul_ne_zero (by norm_num : (2 : ℚ_[p]) ≠ 0) hY₀_ne
  let Q : (E.twistCurve d).toAffine.Point := .some 1 (Y₀ : ℚ_[p]) hns
  refine ⟨Q, (mem_ramifiedGoodSubgroup_iff_norm hp2 hd hdv Q).mpr (Or.inr (by simp [Q])), fun hmem ↦ ?_⟩
  rcases (mem_formalGroupLevel_iff W_d 1 Nat.one_pos _).mp hmem with h0 | ⟨x, y, hnsW, heq, hxgt, _⟩
  · have h0' : Q = 0 := (pointAddEquivOfEq hW_eq.symm).injective (by simp [h0])
    simp [Q] at h0'
  · have hnsQ : (E.twistCurve d).toAffine.Nonsingular x y := hW_eq ▸ hnsW
    have heq' : Q = .some x y hnsQ :=
      (pointAddEquivOfEq hW_eq.symm).injective (heq.trans (pointAddEquivOfEq_some hW_eq.symm x y hnsQ).symm)
    have hx1 : (1 : ℚ_[p]) = x := by simpa [Q] using congrArg Point.xCoord heq'
    rw [← hx1, norm_one] at hxgt
    exact lt_irrefl 1 hxgt

private lemma ramifiedGoodSubgroup_p_torsion_eq_zero {d : ℚ_[p]} (hd : d ≠ 0) (hdv : d.valuation = 1)
    {P : (E.twistCurve d).toAffine.Point} (hP : P ∈ ramifiedGoodSubgroup E hp2 d)
    (hpP : p • P = 0) : P = 0 := by
  by_contra hP_ne
  have hd_le : ‖d‖ ≤ 1 := padic_norm_le_one_of_valuation_eq_one hd hdv
  have hdlt : ‖d‖ < 1 := padic_norm_lt_one_of_valuation_eq_one hd hdv
  have hd_norm : ‖d‖ = (p : ℝ) ^ (-1 : ℤ) := padic_norm_eq_inv_of_valuation_eq_one hd hdv
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hp_gt : (1 : ℝ) < p := Nat.one_lt_cast.mpr (Fact.out : p.Prime).one_lt
  let W_d : WeierstrassCurve ℤ_[p] := E.twistCurve ⟨d, hd_le⟩
  have hW_eq : ((W_d) ⁄ ℚ_[p]) = E.twistCurve d :=
    twistCurve_baseChange_padicInt_eq E ⟨d, hd_le⟩
  have : (W_d ⁄ ℚ_[p]).IsElliptic := hW_eq ▸ E.isElliptic_twist_of_charZero hd
  have hP_not_fg :
      pointAddEquivOfEq hW_eq.symm P ∉ formalGroupLevel W_d 1 Nat.one_pos := by
    intro hmem
    have hk_gt : 1 < (p - 1) * 1 := by
      have := (Fact.out : p.Prime).two_le
      omega
    let efg := formalGroupLevelContinuousAddEquivPadicInt W_d 1 hk_gt
    have hptors :
        p • (⟨pointAddEquivOfEq hW_eq.symm P, hmem⟩ :
          formalGroupLevel W_d 1 Nat.one_pos) = 0 := by
      ext
      simp only [AddSubmonoidClass.coe_nsmul, ZeroMemClass.coe_zero]
      rw [← map_nsmul, hpP, pointAddEquivOfEq_zero]
    have he0 : efg ⟨pointAddEquivOfEq hW_eq.symm P, hmem⟩ = 0 := by
      have : p • efg ⟨pointAddEquivOfEq hW_eq.symm P, hmem⟩ = 0 := by
        rw [← map_nsmul, hptors, map_zero]
      rw [nsmul_eq_mul] at this
      exact (mul_eq_zero.mp this).resolve_left
        (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
    have hmem0 :
        (⟨pointAddEquivOfEq hW_eq.symm P, hmem⟩ :
          formalGroupLevel W_d 1 Nat.one_pos) = 0 :=
      efg.injective (by simpa using he0)
    have hP0 : pointAddEquivOfEq hW_eq.symm P = 0 := congrArg Subtype.val hmem0
    exact hP_ne ((pointAddEquivOfEq hW_eq.symm).injective (by simpa using hP0))
  cases hQ_eq : P with
  | zero => exact hP_ne hQ_eq
  | some X Y hns =>
    rw [hQ_eq] at hP hP_not_fg hpP
    rw [mem_ramifiedGoodSubgroup_iff_norm hp2 hd hdv] at hP
    have hX_ge : 1 ≤ ‖X‖ := by simpa using hP.resolve_left (by simp)
    have hX_eq1 : ‖X‖ = 1 := by
      by_contra hne
      have hX_gt : 1 < ‖X‖ := lt_of_le_of_ne hX_ge (Ne.symm hne)
      apply hP_not_fg
      rw [mem_formalGroupLevel_iff]
      have hnsW : (W_d ⁄ ℚ_[p]).toAffine.Nonsingular X Y := by
        rw [hW_eq]
        exact hns
      right
      refine ⟨X, Y, hnsW, pointAddEquivOfEq_some _ _ _ _, hX_gt, ?_⟩
      have hy₂ := norm_y_sq_eq_norm_x_cube_of_one_le hdlt hns hX_ge
      have hx_ne : X ≠ 0 := by
        intro h
        rw [h, norm_zero] at hX_ge
        linarith
      have hy_ne : Y ≠ 0 := by
        intro h
        have hy2 := hy₂.2
        rw [h, norm_zero] at hy2
        linarith
      have hdiv_lt : ‖-X / Y‖ < 1 := by
        rw [norm_div, norm_neg]
        have hsq : (‖X‖ / ‖Y‖) ^ 2 < 1 := by
          rw [div_pow, hy₂.1]
          have hxpos : 0 < ‖X‖ := lt_trans zero_lt_one hX_gt
          have : ‖X‖ ^ 2 < ‖X‖ ^ 3 := by nlinarith [sq_pos_of_pos hxpos]
          exact (div_lt_one (pow_pos hxpos 3)).mpr this
        nlinarith [div_nonneg (norm_nonneg X) (norm_nonneg Y)]
      rw [padic_norm_lt_one_iff_le_inv] at hdiv_lt
      exact (padic_norm_le_zpow_iff_le_valuation
        (div_ne_zero (neg_ne_zero.mpr hx_ne) hy_ne) 1).mp hdiv_lt
    have ⟨_, hY_eq1⟩ := curve_norm_sub_eq_of_unit hdlt hns hX_eq1
    have hY_ne : Y ≠ 0 := by
      intro h
      rw [h, norm_zero] at hY_eq1
      norm_num at hY_eq1
    let f : Polynomial ℚ_[p] := Polynomial.X ^ 2 - Polynomial.C d
    have hf_irr : Irreducible f := sq_sub_C_irreducible_of_valuation_eq_one hd hdv
    have : Fact (Irreducible f) := ⟨hf_irr⟩
    let K := AdjoinRoot f
    let π : K := AdjoinRoot.root f
    have hπ_sq : π ^ 2 = algebraMap ℚ_[p] K d := by
      have hr := AdjoinRoot.eval₂_root f
      dsimp [f] at hr
      rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C] at hr
      exact sub_eq_zero.mp hr
    have hπ_ne : π ≠ 0 := by
      intro h0
      rw [h0, zero_pow (by norm_num)] at hπ_sq
      exact hd ((algebraMap ℚ_[p] K).injective (by simpa using hπ_sq.symm))
    have hf_ne0 : f ≠ 0 := Polynomial.X_pow_sub_C_ne_zero (n := 2) (by norm_num) d
    let pb := AdjoinRoot.powerBasis hf_ne0
    have hpdim : pb.dim = 2 := by
      dsimp [pb]
      rw [AdjoinRoot.powerBasis_dim]
      dsimp [f]
      compute_degree!
    let b : Module.Basis (Fin 2) ℚ_[p] K := pb.basis.reindex (finCongr hpdim)
    have hb0 : b 0 = 1 := by
      simp [b, pb, PowerBasis.coe_basis]
    have hb1 : b 1 = π := by
      simp [b, pb, PowerBasis.coe_basis, AdjoinRoot.powerBasis_gen, π]
    let c₀ : K → ℚ_[p] := fun x ↦ b.repr x 0
    let c₁ : K → ℚ_[p] := fun x ↦ b.repr x 1
    have hrepr :
        ∀ x : K, x = algebraMap ℚ_[p] K (c₀ x) + algebraMap ℚ_[p] K (c₁ x) * π := by
      intro x
      have hsum := b.sum_repr x
      rw [Fin.sum_univ_two, hb0, hb1] at hsum
      calc x = c₀ x • (1 : K) + c₁ x • π := hsum.symm
      _ = algebraMap ℚ_[p] K (c₀ x) + algebraMap ℚ_[p] K (c₁ x) * π := by
        simp [Algebra.smul_def]
    have hc_unique : ∀ (u v : ℚ_[p]),
        c₀ (algebraMap ℚ_[p] K u + algebraMap ℚ_[p] K v * π) = u ∧
        c₁ (algebraMap ℚ_[p] K u + algebraMap ℚ_[p] K v * π) = v := by
      intro u v
      have hlin : algebraMap ℚ_[p] K u + algebraMap ℚ_[p] K v * π = u • b 0 + v • b 1 := by
        rw [hb0, hb1, Algebra.smul_def, Algebra.smul_def, mul_one]
      rw [hlin]
      constructor
      · change b.repr (u • b 0 + v • b 1) 0 = u
        simp [map_add, map_smul, b.repr_self]
      · change b.repr (u • b 0 + v • b 1) 1 = v
        simp [map_add, map_smul, b.repr_self]
    let sqNormK : K → ℝ := fun x ↦ max (‖c₀ x‖ ^ 2) (‖d‖ * ‖c₁ x‖ ^ 2)
    have hsqK_nonneg : ∀ x, 0 ≤ sqNormK x := fun x ↦
      le_max_of_le_left (sq_nonneg _)
    have hsqK_zero : sqNormK 0 = 0 := by simp [sqNormK, c₀, c₁]
    have hsqK_eq_zero : ∀ x, sqNormK x = 0 ↔ x = 0 := by
      intro x
      constructor
      · intro hx
        have h1 : ‖c₀ x‖ ^ 2 ≤ 0 := (le_max_left _ _).trans_eq hx
        have h2 : ‖d‖ * ‖c₁ x‖ ^ 2 ≤ 0 := (le_max_right _ _).trans_eq hx
        have hc0 : c₀ x = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h1 (sq_nonneg _)))
        have hc1 : c₁ x = 0 := by
          have hdpos : 0 < ‖d‖ := norm_pos_iff.mpr hd
          have hsq0 : ‖c₁ x‖ ^ 2 ≤ 0 :=
            (mul_le_mul_iff_right₀ hdpos).mp (by simpa using h2)
          exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _)))
        rw [hrepr x, hc0, hc1]
        simp
      · rintro rfl
        exact hsqK_zero
    have hsqK_neg : ∀ x, sqNormK (-x) = sqNormK x := by
      intro x
      simp [sqNormK, c₀, c₁]
    have hsqK_add : ∀ x y, sqNormK (x + y) ≤ max (sqNormK x) (sqNormK y) := by
      intro x y
      have hc0_add : c₀ (x + y) = c₀ x + c₀ y := by simp [c₀]
      have hc1_add : c₁ (x + y) = c₁ x + c₁ y := by simp [c₁]
      dsimp [sqNormK]
      rw [hc0_add, hc1_add]
      have h0 : ‖c₀ x + c₀ y‖ ^ 2 ≤ max (‖c₀ x‖ ^ 2) (‖c₀ y‖ ^ 2) := by
        have hle := IsUltrametricDist.norm_add_le_max (c₀ x) (c₀ y)
        rcases le_max_iff.mp hle with h | h
        · exact le_max_of_le_left (pow_le_pow_left₀ (norm_nonneg _) h 2)
        · exact le_max_of_le_right (pow_le_pow_left₀ (norm_nonneg _) h 2)
      have h1 :
          ‖d‖ * ‖c₁ x + c₁ y‖ ^ 2 ≤
            max (‖d‖ * ‖c₁ x‖ ^ 2) (‖d‖ * ‖c₁ y‖ ^ 2) := by
        have hle := IsUltrametricDist.norm_add_le_max (c₁ x) (c₁ y)
        rcases le_max_iff.mp hle with h | h
        · exact le_max_of_le_left
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h 2) (norm_nonneg d))
        · exact le_max_of_le_right
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h 2) (norm_nonneg d))
      refine max_le ?_ ?_
      · exact h0.trans (max_le
          ((le_max_left _ _).trans (le_max_left _ _))
          ((le_max_left _ _).trans (le_max_right _ _)))
      · exact h1.trans (max_le
          ((le_max_right _ _).trans (le_max_left _ _))
          ((le_max_right _ _).trans (le_max_right _ _)))
    have hparity :
        ∀ (u v : ℚ_[p]), ‖u‖ ^ 2 = ‖d‖ * ‖v‖ ^ 2 → u = 0 ∧ v = 0 := by
      intro u v heq
      by_cases hu : u = 0
      · subst hu
        simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at heq
        have hdpos : 0 < ‖d‖ := norm_pos_iff.mpr hd
        have : ‖v‖ ^ 2 = 0 := (mul_eq_zero.mp heq.symm).resolve_left (ne_of_gt hdpos)
        exact ⟨rfl, norm_eq_zero.mp (sq_eq_zero_iff.mp this)⟩
      · by_cases hv : v = 0
        · subst hv
          simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero,
            not_false_eq_true, zero_pow, mul_zero] at heq
          exact False.elim (hu (norm_eq_zero.mp (sq_eq_zero_iff.mp heq)))
        · exfalso
          rw [Padic.norm_eq_zpow_neg_valuation hu,
            Padic.norm_eq_zpow_neg_valuation hv, hd_norm] at heq
          have hpow2 : ∀ m : ℤ, ((p : ℝ) ^ m) ^ 2 = (p : ℝ) ^ (2 * m) := by
            intro m
            rw [← zpow_natCast ((p : ℝ) ^ m) 2, ← zpow_mul]
            congr 1
            ring
          rw [hpow2, hpow2, ← zpow_add₀ (by linarith)] at heq
          have hinj := (zpow_right_strictMono₀ hp_gt).injective heq
          omega
    have hsqK_mul : ∀ x y, sqNormK (x * y) = sqNormK x * sqNormK y := by
      intro x y
      by_cases hx0 : x = 0
      · subst hx0
        simp [hsqK_zero]
      · by_cases hy0 : y = 0
        · subst hy0
          simp [hsqK_zero]
        · have hxy_form : x * y = algebraMap ℚ_[p] K (c₀ x * c₀ y + d * (c₁ x * c₁ y)) +
              algebraMap ℚ_[p] K (c₀ x * c₁ y + c₁ x * c₀ y) * π := by
            conv_lhs => rw [hrepr x, hrepr y]
            have h1 : (algebraMap ℚ_[p] K (c₀ x) + algebraMap ℚ_[p] K (c₁ x) * π) *
                (algebraMap ℚ_[p] K (c₀ y) + algebraMap ℚ_[p] K (c₁ y) * π) =
                algebraMap ℚ_[p] K (c₀ x * c₀ y) +
                  algebraMap ℚ_[p] K (c₁ x * c₁ y) * π ^ 2 +
                  algebraMap ℚ_[p] K (c₀ x * c₁ y + c₁ x * c₀ y) * π := by
              simp only [map_mul, map_add]
              ring
            rw [h1, hπ_sq, ← map_mul, ← map_add]
            simp only [map_mul, map_add]
            ring
          have hcxy :=
            hc_unique (c₀ x * c₀ y + d * (c₁ x * c₁ y)) (c₀ x * c₁ y + c₁ x * c₀ y)
          have hc0_mul : c₀ (x * y) = c₀ x * c₀ y + d * (c₁ x * c₁ y) := by
            rw [hxy_form]
            exact hcxy.1
          have hc1_mul : c₁ (x * y) = c₀ x * c₁ y + c₁ x * c₀ y := by
            rw [hxy_form]
            exact hcxy.2
          have hcx0_ne : ‖c₀ x‖ ^ 2 ≠ ‖d‖ * ‖c₁ x‖ ^ 2 := by
            intro h
            have hp0 := hparity (c₀ x) (c₁ x) h
            exact hx0 ((hsqK_eq_zero x).mp (by simp [sqNormK, hp0.1, hp0.2]))
          have hcy0_ne : ‖c₀ y‖ ^ 2 ≠ ‖d‖ * ‖c₁ y‖ ^ 2 := by
            intro h
            have hp0 := hparity (c₀ y) (c₁ y) h
            exact hy0 ((hsqK_eq_zero y).mp (by simp [sqNormK, hp0.1, hp0.2]))
          have hdpos : 0 < ‖d‖ := norm_pos_iff.mpr hd
          have hsq_lt_norm :
              ∀ {u v : ℚ_[p]}, ‖u‖ ^ 2 < ‖v‖ ^ 2 → ‖u‖ < ‖v‖ :=
            fun {u v} h ↦ lt_of_pow_lt_pow_left₀ 2 (norm_nonneg v) h
          dsimp [sqNormK]
          rw [hc0_mul, hc1_mul]
          rcases lt_or_gt_of_ne hcx0_ne with hx_lt | hx_gt
          · have hA_pos : 0 < ‖d‖ * ‖c₁ x‖ ^ 2 := lt_of_le_of_lt (sq_nonneg _) hx_lt
            have hmax_x :
                max (‖c₀ x‖ ^ 2) (‖d‖ * ‖c₁ x‖ ^ 2) = ‖d‖ * ‖c₁ x‖ ^ 2 :=
              max_eq_right_of_lt hx_lt
            rcases lt_or_gt_of_ne hcy0_ne with hy_lt | hy_gt
            · have hB_pos : 0 < ‖d‖ * ‖c₁ y‖ ^ 2 := lt_of_le_of_lt (sq_nonneg _) hy_lt
              have hmax_y :
                  max (‖c₀ y‖ ^ 2) (‖d‖ * ‖c₁ y‖ ^ 2) =
                    ‖d‖ * ‖c₁ y‖ ^ 2 :=
                max_eq_right_of_lt hy_lt
              have hc0_eq :
                  ‖c₀ x * c₀ y + d * (c₁ x * c₁ y)‖ ^ 2 =
                    (‖d‖ * ‖c₁ x‖ ^ 2) * (‖d‖ * ‖c₁ y‖ ^ 2) := by
                have hsq : ‖c₀ x * c₀ y‖ ^ 2 < ‖d * (c₁ x * c₁ y)‖ ^ 2 := by
                  rw [norm_mul, mul_pow, norm_mul, norm_mul, mul_pow, mul_pow]
                  calc ‖c₀ x‖ ^ 2 * ‖c₀ y‖ ^ 2
                      ≤ (‖d‖ * ‖c₁ x‖ ^ 2) * ‖c₀ y‖ ^ 2 :=
                        mul_le_mul_of_nonneg_right (le_of_lt hx_lt) (sq_nonneg _)
                  _ < (‖d‖ * ‖c₁ x‖ ^ 2) * (‖d‖ * ‖c₁ y‖ ^ 2) :=
                        mul_lt_mul_of_pos_left hy_lt hA_pos
                  _ = ‖d‖ ^ 2 * (‖c₁ x‖ ^ 2 * ‖c₁ y‖ ^ 2) := by ring
                have hlt := hsq_lt_norm hsq
                rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (ne_of_lt hlt),
                  max_eq_right_of_lt hlt, norm_mul, norm_mul, mul_pow, mul_pow]
                ring
              have hc1_lt :
                  ‖d‖ * ‖c₀ x * c₁ y + c₁ x * c₀ y‖ ^ 2 <
                    (‖d‖ * ‖c₁ x‖ ^ 2) * (‖d‖ * ‖c₁ y‖ ^ 2) := by
                have hle := IsUltrametricDist.norm_add_le_max (c₀ x * c₁ y) (c₁ x * c₀ y)
                rcases le_max_iff.mp hle with h | h
                · calc ‖d‖ * ‖c₀ x * c₁ y + c₁ x * c₀ y‖ ^ 2
                      ≤ ‖d‖ * ‖c₀ x * c₁ y‖ ^ 2 :=
                        mul_le_mul_of_nonneg_left
                          (pow_le_pow_left₀ (norm_nonneg _) h 2) (norm_nonneg d)
                  _ = ‖c₀ x‖ ^ 2 * (‖d‖ * ‖c₁ y‖ ^ 2) := by
                        rw [norm_mul, mul_pow]
                        ring
                  _ < (‖d‖ * ‖c₁ x‖ ^ 2) * (‖d‖ * ‖c₁ y‖ ^ 2) :=
                        mul_lt_mul_of_pos_right hx_lt hB_pos
                · calc ‖d‖ * ‖c₀ x * c₁ y + c₁ x * c₀ y‖ ^ 2
                      ≤ ‖d‖ * ‖c₁ x * c₀ y‖ ^ 2 :=
                        mul_le_mul_of_nonneg_left
                          (pow_le_pow_left₀ (norm_nonneg _) h 2) (norm_nonneg d)
                  _ = (‖d‖ * ‖c₁ x‖ ^ 2) * ‖c₀ y‖ ^ 2 := by
                        rw [norm_mul, mul_pow]
                        ring
                  _ < (‖d‖ * ‖c₁ x‖ ^ 2) * (‖d‖ * ‖c₁ y‖ ^ 2) :=
                        mul_lt_mul_of_pos_left hy_lt hA_pos
              rw [hmax_x, hmax_y, hc0_eq, max_eq_left_of_lt (hc0_eq ▸ hc1_lt)]
            · have hb_pos : 0 < ‖c₀ y‖ ^ 2 :=
                lt_of_le_of_lt (mul_nonneg (norm_nonneg d) (sq_nonneg _)) hy_gt
              have hmax_y :
                  max (‖c₀ y‖ ^ 2) (‖d‖ * ‖c₁ y‖ ^ 2) = ‖c₀ y‖ ^ 2 :=
                max_eq_left_of_lt hy_gt
              have hc1_eq :
                  ‖d‖ * ‖c₀ x * c₁ y + c₁ x * c₀ y‖ ^ 2 =
                    (‖d‖ * ‖c₁ x‖ ^ 2) * ‖c₀ y‖ ^ 2 := by
                have hmul :
                    ‖d‖ * ‖c₀ x * c₁ y‖ ^ 2 < ‖d‖ * ‖c₁ x * c₀ y‖ ^ 2 := by
                  rw [norm_mul, mul_pow, norm_mul, mul_pow]
                  calc ‖d‖ * (‖c₀ x‖ ^ 2 * ‖c₁ y‖ ^ 2)
                      = ‖c₀ x‖ ^ 2 * (‖d‖ * ‖c₁ y‖ ^ 2) := by ring
                  _ ≤ (‖d‖ * ‖c₁ x‖ ^ 2) * (‖d‖ * ‖c₁ y‖ ^ 2) :=
                        mul_le_mul_of_nonneg_right (le_of_lt hx_lt)
                          (mul_nonneg (norm_nonneg d) (sq_nonneg _))
                  _ < (‖d‖ * ‖c₁ x‖ ^ 2) * ‖c₀ y‖ ^ 2 :=
                        mul_lt_mul_of_pos_left hy_gt hA_pos
                  _ = ‖d‖ * (‖c₁ x‖ ^ 2 * ‖c₀ y‖ ^ 2) := by ring
                have hlt := hsq_lt_norm ((mul_lt_mul_iff_right₀ hdpos).mp hmul)
                rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (ne_of_lt hlt),
                  max_eq_right_of_lt hlt, norm_mul, mul_pow]
                ring
              have hc0_lt :
                  ‖c₀ x * c₀ y + d * (c₁ x * c₁ y)‖ ^ 2 <
                    (‖d‖ * ‖c₁ x‖ ^ 2) * ‖c₀ y‖ ^ 2 := by
                have hle :=
                  IsUltrametricDist.norm_add_le_max (c₀ x * c₀ y) (d * (c₁ x * c₁ y))
                rcases le_max_iff.mp hle with h | h
                · calc ‖c₀ x * c₀ y + d * (c₁ x * c₁ y)‖ ^ 2
                      ≤ ‖c₀ x * c₀ y‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
                  _ = ‖c₀ x‖ ^ 2 * ‖c₀ y‖ ^ 2 := by rw [norm_mul, mul_pow]
                  _ < (‖d‖ * ‖c₁ x‖ ^ 2) * ‖c₀ y‖ ^ 2 :=
                        mul_lt_mul_of_pos_right hx_lt hb_pos
                · calc ‖c₀ x * c₀ y + d * (c₁ x * c₁ y)‖ ^ 2
                      ≤ ‖d * (c₁ x * c₁ y)‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
                  _ = (‖d‖ * ‖c₁ x‖ ^ 2) * (‖d‖ * ‖c₁ y‖ ^ 2) := by
                        rw [norm_mul, norm_mul, mul_pow, mul_pow]
                        ring
                  _ < (‖d‖ * ‖c₁ x‖ ^ 2) * ‖c₀ y‖ ^ 2 :=
                        mul_lt_mul_of_pos_left hy_gt hA_pos
              rw [hmax_x, hmax_y, hc1_eq, max_eq_right_of_lt (hc1_eq ▸ hc0_lt)]
          · have ha_pos : 0 < ‖c₀ x‖ ^ 2 :=
              lt_of_le_of_lt (mul_nonneg (norm_nonneg d) (sq_nonneg _)) hx_gt
            have hmax_x :
                max (‖c₀ x‖ ^ 2) (‖d‖ * ‖c₁ x‖ ^ 2) = ‖c₀ x‖ ^ 2 :=
              max_eq_left_of_lt hx_gt
            rcases lt_or_gt_of_ne hcy0_ne with hy_lt | hy_gt
            · have hB_pos : 0 < ‖d‖ * ‖c₁ y‖ ^ 2 := lt_of_le_of_lt (sq_nonneg _) hy_lt
              have hmax_y :
                  max (‖c₀ y‖ ^ 2) (‖d‖ * ‖c₁ y‖ ^ 2) =
                    ‖d‖ * ‖c₁ y‖ ^ 2 :=
                max_eq_right_of_lt hy_lt
              have hc1_eq :
                  ‖d‖ * ‖c₀ x * c₁ y + c₁ x * c₀ y‖ ^ 2 =
                    ‖c₀ x‖ ^ 2 * (‖d‖ * ‖c₁ y‖ ^ 2) := by
                have hmul :
                    ‖d‖ * ‖c₁ x * c₀ y‖ ^ 2 < ‖d‖ * ‖c₀ x * c₁ y‖ ^ 2 := by
                  rw [norm_mul, mul_pow, norm_mul, mul_pow]
                  calc ‖d‖ * (‖c₁ x‖ ^ 2 * ‖c₀ y‖ ^ 2)
                      = (‖d‖ * ‖c₁ x‖ ^ 2) * ‖c₀ y‖ ^ 2 := by ring
                  _ ≤ (‖d‖ * ‖c₁ x‖ ^ 2) * (‖d‖ * ‖c₁ y‖ ^ 2) :=
                        mul_le_mul_of_nonneg_left (le_of_lt hy_lt)
                          (mul_nonneg (norm_nonneg d) (sq_nonneg _))
                  _ < ‖c₀ x‖ ^ 2 * (‖d‖ * ‖c₁ y‖ ^ 2) :=
                        mul_lt_mul_of_pos_right hx_gt hB_pos
                  _ = ‖d‖ * (‖c₀ x‖ ^ 2 * ‖c₁ y‖ ^ 2) := by ring
                have hlt := hsq_lt_norm ((mul_lt_mul_iff_right₀ hdpos).mp hmul)
                rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (ne_of_gt hlt),
                  max_eq_left_of_lt hlt, norm_mul, mul_pow]
                ring
              have hc0_lt :
                  ‖c₀ x * c₀ y + d * (c₁ x * c₁ y)‖ ^ 2 <
                    ‖c₀ x‖ ^ 2 * (‖d‖ * ‖c₁ y‖ ^ 2) := by
                have hle :=
                  IsUltrametricDist.norm_add_le_max (c₀ x * c₀ y) (d * (c₁ x * c₁ y))
                rcases le_max_iff.mp hle with h | h
                · calc ‖c₀ x * c₀ y + d * (c₁ x * c₁ y)‖ ^ 2
                      ≤ ‖c₀ x * c₀ y‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
                  _ = ‖c₀ x‖ ^ 2 * ‖c₀ y‖ ^ 2 := by rw [norm_mul, mul_pow]
                  _ < ‖c₀ x‖ ^ 2 * (‖d‖ * ‖c₁ y‖ ^ 2) :=
                        mul_lt_mul_of_pos_left hy_lt ha_pos
                · calc ‖c₀ x * c₀ y + d * (c₁ x * c₁ y)‖ ^ 2
                      ≤ ‖d * (c₁ x * c₁ y)‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
                  _ = (‖d‖ * ‖c₁ x‖ ^ 2) * (‖d‖ * ‖c₁ y‖ ^ 2) := by
                        rw [norm_mul, norm_mul, mul_pow, mul_pow]
                        ring
                  _ < ‖c₀ x‖ ^ 2 * (‖d‖ * ‖c₁ y‖ ^ 2) :=
                        mul_lt_mul_of_pos_right hx_gt hB_pos
              rw [hmax_x, hmax_y, hc1_eq, max_eq_right_of_lt (hc1_eq ▸ hc0_lt)]
            · have hb_pos : 0 < ‖c₀ y‖ ^ 2 :=
                lt_of_le_of_lt (mul_nonneg (norm_nonneg d) (sq_nonneg _)) hy_gt
              have hmax_y :
                  max (‖c₀ y‖ ^ 2) (‖d‖ * ‖c₁ y‖ ^ 2) = ‖c₀ y‖ ^ 2 :=
                max_eq_left_of_lt hy_gt
              have hc0_eq :
                  ‖c₀ x * c₀ y + d * (c₁ x * c₁ y)‖ ^ 2 =
                    ‖c₀ x‖ ^ 2 * ‖c₀ y‖ ^ 2 := by
                have hsq : ‖d * (c₁ x * c₁ y)‖ ^ 2 < ‖c₀ x * c₀ y‖ ^ 2 := by
                  rw [norm_mul, norm_mul, mul_pow, mul_pow, norm_mul, mul_pow]
                  calc ‖d‖ ^ 2 * (‖c₁ x‖ ^ 2 * ‖c₁ y‖ ^ 2)
                      = (‖d‖ * ‖c₁ x‖ ^ 2) * (‖d‖ * ‖c₁ y‖ ^ 2) := by ring
                  _ ≤ ‖c₀ x‖ ^ 2 * (‖d‖ * ‖c₁ y‖ ^ 2) :=
                        mul_le_mul_of_nonneg_right (le_of_lt hx_gt)
                          (mul_nonneg (norm_nonneg d) (sq_nonneg _))
                  _ < ‖c₀ x‖ ^ 2 * ‖c₀ y‖ ^ 2 := mul_lt_mul_of_pos_left hy_gt ha_pos
                have hlt := hsq_lt_norm hsq
                rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (ne_of_gt hlt),
                  max_eq_left_of_lt hlt, norm_mul, mul_pow]
              have hc1_lt :
                  ‖d‖ * ‖c₀ x * c₁ y + c₁ x * c₀ y‖ ^ 2 <
                    ‖c₀ x‖ ^ 2 * ‖c₀ y‖ ^ 2 := by
                have hle := IsUltrametricDist.norm_add_le_max (c₀ x * c₁ y) (c₁ x * c₀ y)
                rcases le_max_iff.mp hle with h | h
                · calc ‖d‖ * ‖c₀ x * c₁ y + c₁ x * c₀ y‖ ^ 2
                      ≤ ‖d‖ * ‖c₀ x * c₁ y‖ ^ 2 :=
                        mul_le_mul_of_nonneg_left
                          (pow_le_pow_left₀ (norm_nonneg _) h 2) (norm_nonneg d)
                  _ = ‖c₀ x‖ ^ 2 * (‖d‖ * ‖c₁ y‖ ^ 2) := by
                        rw [norm_mul, mul_pow]
                        ring
                  _ < ‖c₀ x‖ ^ 2 * ‖c₀ y‖ ^ 2 := mul_lt_mul_of_pos_left hy_gt ha_pos
                · calc ‖d‖ * ‖c₀ x * c₁ y + c₁ x * c₀ y‖ ^ 2
                      ≤ ‖d‖ * ‖c₁ x * c₀ y‖ ^ 2 :=
                        mul_le_mul_of_nonneg_left
                          (pow_le_pow_left₀ (norm_nonneg _) h 2) (norm_nonneg d)
                  _ = (‖d‖ * ‖c₁ x‖ ^ 2) * ‖c₀ y‖ ^ 2 := by
                        rw [norm_mul, mul_pow]
                        ring
                  _ < ‖c₀ x‖ ^ 2 * ‖c₀ y‖ ^ 2 := mul_lt_mul_of_pos_right hx_gt hb_pos
              rw [hmax_x, hmax_y, hc0_eq, max_eq_left_of_lt (hc0_eq ▸ hc1_lt)]
    have hsqK_pow : ∀ (x : K) (n : ℕ), sqNormK (x ^ n) = sqNormK x ^ n := by
      intro x n
      induction n with
      | zero =>
        have h1 : sqNormK (1 : K) = 1 := by
          have hc := hc_unique 1 0
          simp only [map_one, map_zero, zero_mul, add_zero] at hc
          dsimp [sqNormK]
          rw [hc.1, hc.2]
          norm_num
        simp [h1]
      | succ k ih => rw [pow_succ, hsqK_mul, ih, pow_succ]
    have hsqK_div : ∀ x y, y ≠ 0 → sqNormK (x / y) = sqNormK x / sqNormK y := by
      intro x y hy0
      have hsqy : sqNormK y ≠ 0 := fun h ↦ hy0 ((hsqK_eq_zero y).mp h)
      have hmul : sqNormK (x / y) * sqNormK y = sqNormK x := by
        rw [← hsqK_mul, div_mul_cancel₀ _ hy0]
      exact (eq_div_iff hsqy).mpr hmul
    have hsqK_add_eq_left : ∀ x y, sqNormK y < sqNormK x → sqNormK (x + y) = sqNormK x := by
      intro x y hlt
      apply le_antisymm
      · exact (hsqK_add x y).trans (max_le le_rfl (le_of_lt hlt))
      · have hle := hsqK_add (x + y) (-y)
        have hxy : x + y + -y = x := by ring
        rw [hxy, hsqK_neg] at hle
        exact (le_max_iff.mp hle).resolve_right (not_le_of_gt hlt)
    have hsqK_sub : ∀ x y, sqNormK (x - y) ≤ max (sqNormK x) (sqNormK y) := by
      intro x y
      rw [sub_eq_add_neg, ← hsqK_neg y]
      exact hsqK_add x (-y)
    have hsqK_alg : ∀ u : ℚ_[p], sqNormK (algebraMap ℚ_[p] K u) = ‖u‖ ^ 2 := by
      intro u
      have hc := hc_unique u 0
      simp only [map_zero, zero_mul, add_zero] at hc
      dsimp [sqNormK]
      rw [hc.1, hc.2, norm_zero, zero_pow (by norm_num), mul_zero, max_eq_left (sq_nonneg _)]
    have hsqK_π : sqNormK π = (p : ℝ) ^ (-1 : ℤ) := by
      have hc := hc_unique 0 1
      simp only [map_zero, map_one, one_mul, zero_add] at hc
      dsimp [sqNormK]
      rw [hc.1, hc.2, norm_zero, zero_pow (by norm_num), norm_one, one_pow, mul_one,
        max_eq_right (norm_nonneg d), hd_norm]
    have hsqK_int : ∀ n : ℤ, sqNormK (n : K) ≤ 1 := by
      intro n
      have : (n : K) = algebraMap ℚ_[p] K (n : ℚ_[p]) := by simp
      rw [this, hsqK_alg]
      exact pow_le_one₀ (norm_nonneg _) (padic_norm_intCast_le_one (p := p) n)
    have hsqK_nat_unit : ∀ n : ℕ, 1 ≤ n → n < p → sqNormK (n : K) = 1 := by
      intro n hn1 hnp
      have : (n : K) = algebraMap ℚ_[p] K (n : ℚ_[p]) := by simp
      rw [this, hsqK_alg]
      have hndvd : ¬ (p ∣ n) := by
        intro h
        have := Nat.le_of_dvd hn1 h
        omega
      rw [padic_norm_ofNat_eq_one_of_not_dvd hndvd, one_pow]
    have hp_gt2 : 2 < p := Nat.lt_of_le_of_ne (Fact.out : p.Prime).two_le hp2.symm
    have hsqK_two : sqNormK (2 : K) = 1 := by
      simpa using hsqK_nat_unit 2 (by norm_num) hp_gt2
    have h_self_eq : ((E.twistCurve d) ⁄ ℚ_[p]) = E.twistCurve d := by
      ext <;> simp [EllipticModelℤ.twistCurve]
    have h_bc_eq : ((E.twistCurve d) ⁄ K) = E.twistCurve (algebraMap ℚ_[p] K d) :=
      twistCurve_baseChange_field_eq E ℚ_[p] K d
    have hπ_d : algebraMap ℚ_[p] K d = π ^ 2 * 1 := by rw [mul_one, hπ_sq]
    have hE_twist1 : E.twistCurve (1 : K) = E.toWeierstrassCurve K := by
      ext <;> simp [EllipticModelℤ.twistCurve, EllipticModelℤ.toWeierstrassCurve]
    let φ₁ : (E.twistCurve d).toAffine.Point →+
        (E.twistCurve (algebraMap ℚ_[p] K d)).toAffine.Point :=
      (pointAddEquivOfEq h_bc_eq).toAddMonoidHom.comp
        ((Point.baseChange ℚ_[p] K).comp (pointAddEquivOfEq h_self_eq.symm).toAddMonoidHom)
    let φ₂ : (E.twistCurve (algebraMap ℚ_[p] K d)).toAffine.Point →+
        (E.toWeierstrassCurve K).toAffine.Point :=
      (pointAddEquivOfEq hE_twist1).toAddMonoidHom.comp
        (twistPointAddEquiv E one_ne_zero hπ_d hπ_ne).symm.toAddMonoidHom
    let Φ : (E.twistCurve d).toAffine.Point →+ (E.toWeierstrassCurve K).toAffine.Point :=
      φ₂.comp φ₁
    have hφ₁_some : ∀ {x y : ℚ_[p]} (h : (E.twistCurve d).toAffine.Nonsingular x y),
        ∃ h', φ₁ (.some x y h) =
          .some (algebraMap ℚ_[p] K x) (algebraMap ℚ_[p] K y) h' := by
      intro x y h
      have h0 := pointAddEquivOfEq_some h_self_eq.symm x y h
      obtain ⟨h1', h1⟩ : ∃ h1',
          (Point.baseChange ℚ_[p] K) ((pointAddEquivOfEq h_self_eq.symm) (.some x y h)) =
            .some (algebraMap ℚ_[p] K x) (algebraMap ℚ_[p] K y) h1' := by
        rw [h0]
        exact ⟨_, Point.map_some (W' := (E.twistCurve d).toAffine)
          (Algebra.ofId ℚ_[p] K) (h_self_eq.symm ▸ h)⟩
      refine ⟨h_bc_eq ▸ h1', ?_⟩
      change (pointAddEquivOfEq h_bc_eq)
        ((Point.baseChange ℚ_[p] K) ((pointAddEquivOfEq h_self_eq.symm) (.some x y h))) = _
      rw [h1, pointAddEquivOfEq_some]
    have h₂_K : (2 : K) ≠ 0 := by
      have h0 : sqNormK (2 : K) ≠ 0 := by
        rw [hsqK_two]
        norm_num
      exact fun h ↦ h0 (by rw [h, hsqK_zero])
    let x₁K : K := algebraMap ℚ_[p] K X / π ^ 2
    let y₁K : K := algebraMap ℚ_[p] K Y / π ^ 3
    have hΦ_Q : ∃ hns₁ : (E.toWeierstrassCurve K).toAffine.Nonsingular x₁K y₁K,
        Φ (.some X Y hns) = .some x₁K y₁K hns₁ := by
      obtain ⟨h1, hφ1⟩ := hφ₁_some hns
      have ha : (E.twistCurve (1 : K)).toAffine.Equation x₁K y₁K := by
        have h1l := h1.left
        simp only [EllipticModelℤ.twistCurve, WeierstrassCurve.Affine.equation_iff,
          one_pow, mul_one, zero_mul, add_zero] at h1l ⊢
        dsimp [x₁K, y₁K]
        field_simp [hπ_ne]
        have hπ4 : π ^ 4 = (π ^ 2) ^ 2 := by ring
        have hπ6 : π ^ 6 = (π ^ 2) ^ 3 := by ring
        rw [hπ4, hπ6, hπ_sq]
        linear_combination h1l
      have hY_alg : algebraMap ℚ_[p] K Y ≠ 0 := by
        rw [← map_zero (algebraMap ℚ_[p] K)]
        exact (RingHom.injective (algebraMap ℚ_[p] K)).ne hY_ne
      have hy₁_ne : y₁K ≠ 0 := div_ne_zero hY_alg (pow_ne_zero 3 hπ_ne)
      have h_tw1 : (E.twistCurve (1 : K)).toAffine.Nonsingular x₁K y₁K := by
        refine ⟨ha, Or.inr ?_⟩
        simp only [EllipticModelℤ.twistCurve,
          WeierstrassCurve.Affine.polynomialY, Polynomial.evalEval]
        have : (2 : K) * y₁K ≠ 0 := mul_ne_zero h₂_K hy₁_ne
        simpa using this
      have hsymm_eq : (twistPointAddEquiv E one_ne_zero hπ_d hπ_ne).symm
          (.some (algebraMap ℚ_[p] K X) (algebraMap ℚ_[p] K Y) h1) =
            .some x₁K y₁K h_tw1 := by
        apply (twistPointAddEquiv E one_ne_zero hπ_d hπ_ne).injective
        obtain ⟨_, htw⟩ := twistPointAddEquiv_some E one_ne_zero hπ_d hπ_ne h_tw1
        rw [(twistPointAddEquiv E one_ne_zero hπ_d hπ_ne).apply_symm_apply, htw]
        congr 1
        · exact (mul_div_cancel₀ _ (pow_ne_zero 2 hπ_ne)).symm
        · exact (mul_div_cancel₀ _ (pow_ne_zero 3 hπ_ne)).symm
      refine ⟨hE_twist1 ▸ h_tw1, ?_⟩
      change (pointAddEquivOfEq hE_twist1)
        ((twistPointAddEquiv E one_ne_zero hπ_d hπ_ne).symm (φ₁ (.some X Y hns))) = _
      rw [hφ1, hsymm_eq, pointAddEquivOfEq_some]
    obtain ⟨hns₁, hQ₁_eq⟩ := hΦ_Q
    have hpQ₁ :
        p • (Point.some x₁K y₁K hns₁ : (E.toWeierstrassCurve K).toAffine.Point) = 0 := by
      rw [← hQ₁_eq, ← map_nsmul, hpP, map_zero]
    have hY_alg : algebraMap ℚ_[p] K Y ≠ 0 := by
      rw [← map_zero (algebraMap ℚ_[p] K)]
      exact (RingHom.injective (algebraMap ℚ_[p] K)).ne hY_ne
    have hz1_form : -x₁K / y₁K = algebraMap ℚ_[p] K (-X / Y) * π := by
      dsimp [x₁K, y₁K]
      rw [map_div₀, map_neg]
      field_simp [hπ_ne, hY_alg]
    have hw1_form : -1 / y₁K = algebraMap ℚ_[p] K (-1 / Y) * π ^ 3 := by
      dsimp [y₁K]
      rw [map_div₀, map_neg, map_one]
      field_simp [hπ_ne, hY_alg]
    have hz1_bd : sqNormK (-x₁K / y₁K) = (p : ℝ) ^ (-1 : ℤ) := by
      rw [hz1_form, hsqK_mul, hsqK_alg, norm_div, norm_neg, hX_eq1, hY_eq1, div_one, one_pow,
        one_mul, hsqK_π]
    have hw1_bd : sqNormK (-1 / y₁K) = (p : ℝ) ^ (-3 : ℤ) := by
      rw [hw1_form, hsqK_mul, hsqK_alg, hsqK_pow, norm_div, norm_neg, norm_one, hY_eq1, div_one,
        one_pow, one_mul, hsqK_π, ← zpow_natCast ((p : ℝ) ^ (-1 : ℤ)) 3, ← zpow_mul,
        show (-1 : ℤ) * (3 : ℕ) = -3 by norm_num]
    have hp_alg : (p : K) = algebraMap ℚ_[p] K (p : ℚ_[p]) :=
      (map_natCast (algebraMap ℚ_[p] K) p).symm
    have hz_p_bd : sqNormK ((p : K) * (-x₁K / y₁K)) = (p : ℝ) ^ (-3 : ℤ) := by
      rw [hsqK_mul, hp_alg, hsqK_alg, padic_norm_natCast_eq_inv,
        ← zpow_neg_one, ← zpow_natCast ((p : ℝ) ^ (-1 : ℤ)) 2, ← zpow_mul, hz1_bd,
        ← zpow_add₀ (ne_of_gt hp_pos),
        show (-1 : ℤ) * (2 : ℕ) + (-1 : ℤ) = -3 by norm_num]
    exact quadraticExt_formalGroup_torsion_absurd hp2 E
      sqNormK hsqK_nonneg hsqK_zero hsqK_neg hsqK_add
      hsqK_mul hsqK_pow hsqK_div hsqK_add_eq_left hsqK_sub
      hsqK_int hsqK_nat_unit hsqK_two
      x₁K y₁K hns₁ hz1_bd hw1_bd hz_p_bd hpQ₁

/-- For `p ≥ 5` with `E.HasGoodReductionAt p`, or `p = 3` and `E = cmCurve`, when `d.valuation = 1`,
`ramifiedGoodSubgroup E hp2 d ≃ₜ+ ℤ_[p]`. -/
noncomputable def ramifiedGoodSubgroupEquivPadicInt
    (d : ℚ_[p]) (hd : d ≠ 0) (hdv : d.valuation = 1)
    (_hE : (5 ≤ p ∧ E.HasGoodReductionAt p) ∨ (p = 3 ∧ E = cmCurve)) :
    ramifiedGoodSubgroup E hp2 d ≃ₜ+ ℤ_[p] := by
  have hd_le : ‖d‖ ≤ 1 := padic_norm_le_one_of_valuation_eq_one hd hdv
  let W_d : WeierstrassCurve ℤ_[p] := E.twistCurve ⟨d, hd_le⟩
  have hW_eq : ((W_d) ⁄ ℚ_[p]) = E.twistCurve d := twistCurve_baseChange_padicInt_eq E ⟨d, hd_le⟩
  have : (W_d ⁄ ℚ_[p]).IsElliptic := hW_eq ▸ E.isElliptic_twist_of_charZero hd
  let U : AddSubgroup (ramifiedGoodSubgroup E hp2 d) :=
    (AddSubgroup.map (pointAddEquivOfEq hW_eq).toAddMonoidHom (formalGroupLevel W_d 1 Nat.one_pos)).comap
      (ramifiedGoodSubgroup E hp2 d).subtype
  have hU_open : IsOpen (U : Set (ramifiedGoodSubgroup E hp2 d)) :=
    (isOpen_formalGroupLevel_mapped E W_d hW_eq 1 Nat.one_pos).preimage continuous_subtype_val
  have hk_gt : 1 < (p - 1) * 1 := by have := (Fact.out : p.Prime).two_le; omega
  let e_map : formalGroupLevel W_d 1 Nat.one_pos ≃ₜ+ U :=
    { toFun := fun Q ↦ ⟨⟨pointAddEquivOfEq hW_eq Q.1,
          formalGroupLevel_one_le_ramifiedGoodSubgroup E hp2 hd hdv W_d hW_eq ⟨Q.1, Q.2, rfl⟩⟩, ⟨Q.1, Q.2, rfl⟩⟩
      invFun := fun R ↦ ⟨pointAddEquivOfEq hW_eq.symm R.1.1, by
        rcases R.2 with ⟨Q, hQ, hQR⟩
        rwa [show pointAddEquivOfEq hW_eq.symm R.1.1 = Q by
          apply (pointAddEquivOfEq hW_eq).injective; rw [pointAddEquivOfEq_apply_symm]; exact hQR.symm]⟩
      left_inv := fun Q ↦ by ext1; exact pointAddEquivOfEq_apply_symm hW_eq.symm hW_eq Q.1
      right_inv := fun R ↦ by ext1; ext1; exact pointAddEquivOfEq_apply_symm hW_eq hW_eq.symm R.1.1
      map_add' := fun Q₁ Q₂ ↦ by ext1; ext1; exact map_add (pointAddEquivOfEq hW_eq) Q₁.1 Q₂.1
      continuous_toFun := Continuous.subtype_mk
        (Continuous.subtype_mk ((pointContinuousAddEquivOfEq hW_eq).continuous.comp continuous_subtype_val) _) _
      continuous_invFun := Continuous.subtype_mk ((pointContinuousAddEquivOfEq hW_eq.symm).continuous.comp
        (continuous_subtype_val.comp continuous_subtype_val)) (fun R ↦ by
          rcases R.2 with ⟨Q, hQ, hQR⟩
          change pointAddEquivOfEq hW_eq.symm R.1.1 ∈ formalGroupLevel W_d 1 Nat.one_pos
          rwa [show pointAddEquivOfEq hW_eq.symm R.1.1 = Q by
            apply (pointAddEquivOfEq hW_eq).injective; rw [pointAddEquivOfEq_apply_symm]; exact hQR.symm]) }
  have : (E.twistCurve d).IsElliptic := E.isElliptic_twist_of_charZero hd
  have : CompactSpace (ramifiedGoodSubgroup E hp2 d) :=
    isCompact_iff_compactSpace.mp (isCompact_ramifiedGoodSubgroup E hp2 hd hdv)
  refine continuousAddEquivPadicIntOfOpenSubgroupNsmulMem U hU_open
    (e_map.symm.trans (formalGroupLevelContinuousAddEquivPadicInt W_d 1 hk_gt)) ?_ ?_ ?_
  · intro x
    exact ⟨pointAddEquivOfEq hW_eq.symm (p • x.1),
      nsmul_prime_mem_formalGroupLevel_one E hp2 hd hdv W_d hW_eq x.2,
      pointAddEquivOfEq_apply_symm hW_eq hW_eq.symm (p • x.1)⟩
  · obtain ⟨Q, hQ_mem, hQ_not⟩ := hensel_ramifiedGood_unit_point E hp2 hd hdv W_d hW_eq
    refine ⟨⟨Q, hQ_mem⟩, fun ⟨R, hR, hRQ⟩ ↦ hQ_not ?_⟩
    rwa [show pointAddEquivOfEq hW_eq.symm Q = R by
      apply (pointAddEquivOfEq hW_eq).injective; rw [pointAddEquivOfEq_apply_symm]; exact hRQ.symm]
  · exact fun x hx ↦ Subtype.ext (ramifiedGoodSubgroup_p_torsion_eq_zero E hp2 hd hdv x.2 (congrArg Subtype.val hx))

end RamifiedTorsionAndEquiv

end RamifiedEquiv

/-! ### Section 3: Lemma 2.3 -/

private lemma hasGoodReductionAt_cmCurve_of_ne_two {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    cmCurve.HasGoodReductionAt p := by
  refine ⟨Fact.out, fun hdvd ↦ ?_⟩
  have h64 : (p : ℤ) ∣ 64 := by simpa [cmCurve, EllipticModelℤ.discr] using hdvd
  have hp_dvd_pow : p ∣ 2 ^ 6 := Int.natCast_dvd_natCast.mp (by simpa using h64)
  exact hp2 ((Nat.dvd_prime Nat.prime_two).mp
    ((Fact.out : p.Prime).dvd_of_dvd_pow hp_dvd_pow) |>.resolve_left (Fact.out : p.Prime).ne_one)

section Lemma23AndQ2

variable (E : EllipticModelℤ) {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (d : ℚ_[p])

/-- Multiplication by `2` as a topological group automorphism of `ramifiedGoodSubgroup E hp2 d`
whenever `ramifiedGoodSubgroup E hp2 d ≃ₜ+ ℤ_[p]`. -/
noncomputable def mulTwoEquivRamifiedGoodSubgroup (e₀ : ramifiedGoodSubgroup E hp2 d ≃ₜ+ ℤ_[p]) :
    ramifiedGoodSubgroup E hp2 d ≃ₜ+ ramifiedGoodSubgroup E hp2 d :=
  e₀.trans ((mulUnitContinuousAddEquiv (padicInt_isUnit_two hp2)).trans e₀.symm)

lemma mulTwoEquivRamifiedGoodSubgroup_apply (e₀ : ramifiedGoodSubgroup E hp2 d ≃ₜ+ ℤ_[p])
    (P : ramifiedGoodSubgroup E hp2 d) :
    mulTwoEquivRamifiedGoodSubgroup E hp2 d e₀ P = (2 : ℕ) • P := by
  apply e₀.injective
  simp [mulTwoEquivRamifiedGoodSubgroup, mulUnitContinuousAddEquiv, two_smul, two_mul]

section Lemma23Split

variable (hd : d ≠ 0) (e₀ : ramifiedGoodSubgroup E hp2 d ≃ₜ+ ℤ_[p])
  (h2mem : ∀ P : (E.twistCurve d).toAffine.Point, (2 : ℕ) • P ∈ ramifiedGoodSubgroup E hp2 d)
include hp2 hd e₀ h2mem

/-- **Lemma 2.3** (abstract form): if `e₀ : ramifiedGoodSubgroup E hp2 d ≃ₜ+ ℤ_[p]` and
`2 • P ∈ ramifiedGoodSubgroup E hp2 d` for all `P`, then multiplication by `2` is an automorphism
of `ramifiedGoodSubgroup` and `E_d(ℚ_p) ≃ₜ+ ramifiedGoodSubgroup E hp2 d × E_d(ℚ_p)[2]`. -/
noncomputable def lemma_2_3_split :
    (E.twistCurve d).toAffine.Point ≃ₜ+
      ramifiedGoodSubgroup E hp2 d × torsionSubgroup (E.twistCurve d) 2 := by
  have : (E.twistCurve d).IsElliptic := E.isElliptic_twist_of_charZero hd
  have : CompactSpace (ramifiedGoodSubgroup E hp2 d) := compactSpace_of_continuousAddEquiv e₀
  have hT_closed : IsClosed (torsionSubgroup (E.twistCurve d) 2 : Set (E.twistCurve d).toAffine.Point) :=
    isClosed_singleton.preimage (continuous_nsmul 2)
  have : CompactSpace (torsionSubgroup (E.twistCurve d) 2) :=
    isCompact_iff_compactSpace.mp hT_closed.isCompact
  let mul2 := mulTwoEquivRamifiedGoodSubgroup E hp2 d e₀
  let splitHom : ramifiedGoodSubgroup E hp2 d × torsionSubgroup (E.twistCurve d) 2 →+
      (E.twistCurve d).toAffine.Point :=
    { toFun := fun ⟨R, T⟩ ↦ (R : (E.twistCurve d).toAffine.Point) + T
      map_zero' := by simp
      map_add' := fun ⟨_, _⟩ ⟨_, _⟩ ↦ by simp; abel }
  have hcont_split : Continuous splitHom :=
    (continuous_subtype_val.comp continuous_fst).add (continuous_subtype_val.comp continuous_snd)
  have hinj : Function.Injective splitHom := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨R, T⟩ hRT
    have hRT0 : (R : (E.twistCurve d).toAffine.Point) + T = 0 := hRT
    have h2R0 : (2 : ℕ) • R = 0 := Subtype.ext <| by
      have hT2 : (2 : ℕ) • (T : (E.twistCurve d).toAffine.Point) = 0 := T.2
      change (2 : ℕ) • (R : (E.twistCurve d).toAffine.Point) = 0
      have hsum : (2 : ℕ) • (R : (E.twistCurve d).toAffine.Point) =
          (2 : ℕ) • ((R : (E.twistCurve d).toAffine.Point) + T) := by rw [nsmul_add, hT2, add_zero]
      rw [hsum, hRT0, nsmul_zero]
    have hR0 : R = 0 := mul2.injective <|
      (mulTwoEquivRamifiedGoodSubgroup_apply E hp2 d e₀ R).trans (h2R0.trans (map_zero mul2).symm)
    have hT0 : T = 0 := Subtype.ext (by simpa [hR0] using hRT0)
    exact Prod.ext hR0 hT0
  have hsurj : Function.Surjective splitHom := fun P ↦ by
    let R := mul2.symm ⟨(2 : ℕ) • P, h2mem P⟩
    have h2R : (2 : ℕ) • (R : (E.twistCurve d).toAffine.Point) = (2 : ℕ) • P := by
      have hsub := mulTwoEquivRamifiedGoodSubgroup_apply E hp2 d e₀ R
      rw [show mulTwoEquivRamifiedGoodSubgroup E hp2 d e₀ R = mul2 R from rfl, mul2.apply_symm_apply] at hsub
      exact (congrArg Subtype.val hsub).symm
    let T : torsionSubgroup (E.twistCurve d) 2 := ⟨P - R, by
      change (2 : ℕ) • (P - (R : (E.twistCurve d).toAffine.Point)) = 0
      rw [nsmul_sub, h2R, sub_self]⟩
    exact ⟨(R, T), by change (R : (E.twistCurve d).toAffine.Point) + (P - R) = P; abel⟩
  let equiv_add := AddEquiv.ofBijective splitHom ⟨hinj, hsurj⟩
  have hcont_eq : Continuous equiv_add := hcont_split
  exact
    ({ toAddEquiv := equiv_add
       continuous_toFun := hcont_eq
       continuous_invFun := hcont_eq.homeoOfEquivCompactToT2.symm.continuous } :
      ramifiedGoodSubgroup E hp2 d × torsionSubgroup (E.twistCurve d) 2 ≃ₜ+
        (E.twistCurve d).toAffine.Point).symm

private lemma lemma_2_3_split_eq (P : (E.twistCurve d).toAffine.Point) :
    P = ((lemma_2_3_split E hp2 d hd e₀ h2mem P).1 : (E.twistCurve d).toAffine.Point) +
      (lemma_2_3_split E hp2 d hd e₀ h2mem P).2 :=
  ((lemma_2_3_split E hp2 d hd e₀ h2mem).symm_apply_apply P).symm

/-- **Lemma 2.3** (identification with `ℤ_[p] × E_d(ℚ_p)[2]`): -/
noncomputable def lemma_2_3_of_equiv :
    (E.twistCurve d).toAffine.Point ≃ₜ+ ℤ_[p] × torsionSubgroup (E.twistCurve d) 2 :=
  (lemma_2_3_split E hp2 d hd e₀ h2mem).trans (prodContinuousAddEquiv e₀ (ContinuousAddEquiv.refl _))

end Lemma23Split

include hp2 in
/-- **Lemma 2.3** for `p ≥ 5` with `E.HasGoodReductionAt p`, or `p = 3` and `E = cmCurve`. -/
noncomputable def lemma_2_3 (hd : d ≠ 0) (hdv : d.valuation = 1)
    (hE : (5 ≤ p ∧ E.HasGoodReductionAt p) ∨ (p = 3 ∧ E = cmCurve)) :
    (E.twistCurve d).toAffine.Point ≃ₜ+ ℤ_[p] × torsionSubgroup (E.twistCurve d) 2 :=
  have hgood : E.HasGoodReductionAt p := by
    rcases hE with ⟨_, h⟩ | ⟨_, rfl⟩
    · exact h
    · exact hasGoodReductionAt_cmCurve_of_ne_two hp2
  lemma_2_3_of_equiv E hp2 d hd (ramifiedGoodSubgroupEquivPadicInt E hp2 d hd hdv hE)
    (twice_mem_ramifiedGoodSubgroup E hp2 hgood hd hdv)

end Lemma23AndQ2

/-! ### Section 3b: `p = 2` structure of `cmCurve` twists -/

section Q2CM

private lemma norm_two_q2 : ‖(2 : ℚ_[2])‖ = (2 : ℝ) ^ (-1 : ℤ) := by
  rw [show (2 : ℚ_[2]) = ((2 : ℕ) : ℚ_[2]) by norm_cast, padic_norm_natCast_eq_inv]; norm_num

private lemma norm_four_q2 : ‖(4 : ℚ_[2])‖ = (2 : ℝ) ^ (-2 : ℤ) := by
  rw [show (4 : ℚ_[2]) = (2 : ℚ_[2]) ^ 2 by norm_num, norm_pow, norm_two_q2]; norm_num

private lemma norm_eq_two_zpow_q2 {x : ℚ_[2]} (hx : x ≠ 0) :
    ‖x‖ = (2 : ℝ) ^ (-x.valuation) := by
  rw [Padic.norm_eq_zpow_neg_valuation hx, show ((2 : ℕ) : ℝ) = (2 : ℝ) by norm_num]

private lemma padicInt_q2_unit_sq_sub_one_norm_le (u : ℤ_[2]) (hu : IsUnit u) :
    ‖((u ^ 2 - 1 : ℤ_[2]) : ℚ_[2])‖ ≤ (2 : ℝ) ^ (-3 : ℤ) := by
  have hzmod1 : ∀ z : ℤ_[2], IsUnit z → z.toZMod = 1 := fun z hz ↦ by
    have hne : z.toZMod ≠ 0 := by rw [ne_eq, padicInt_toZMod_eq_zero_iff]; exact not_not.mpr hz
    have hlt := ZMod.val_lt z.toZMod
    rcases (by omega : z.toZMod.val = 0 ∨ z.toZMod.val = 1) with h0 | h1
    · exact absurd (by rw [← ZMod.natCast_zmod_val z.toZMod, h0, Nat.cast_zero]) hne
    · rw [← ZMod.natCast_zmod_val z.toZMod, h1, Nat.cast_one]
  have hdvd2 : ∀ z : ℤ_[2], z.toZMod = 0 → (2 : ℤ_[2]) ∣ z := fun z hz ↦
    PadicInt.not_isUnit_iff_dvd.mp ((padicInt_toZMod_eq_zero_iff z).mp hz)
  obtain ⟨w, hw⟩ := hdvd2 (u - 1) (by rw [map_sub, map_one, hzmod1 u hu, sub_self])
  have h2dvd_ww1 : (2 : ℤ_[2]) ∣ w * (w + 1) := by
    by_cases hw_unit : IsUnit w
    · exact dvd_mul_of_dvd_right (hdvd2 (w + 1) (by rw [map_add, map_one, hzmod1 w hw_unit]; decide)) w
    · exact dvd_mul_of_dvd_left (hdvd2 w ((padicInt_toZMod_eq_zero_iff w).mpr hw_unit)) (w + 1)
  obtain ⟨t, ht⟩ := h2dvd_ww1
  have h8dvd : ((2 : ℤ_[2]) ^ 3) ∣ u ^ 2 - 1 :=
    ⟨t, by rw [show u = 1 + 2 * w by linear_combination hw]; linear_combination 4 * ht⟩
  simpa using (padicInt_dvd_iff_norm_le 3 (u ^ 2 - 1)).mp h8dvd

private lemma not_isSquare_neg_one_q2 : ¬ IsSquare (-1 : ℚ_[2]) := by
  rintro ⟨x, hx⟩
  have hsq : x ^ 2 = -1 := by simpa [sq] using hx.symm
  have hx_norm : ‖x‖ = 1 := by
    have h1 : ‖x‖ ^ 2 = 1 := by rw [← norm_pow, hsq, norm_neg, norm_one]
    nlinarith [norm_nonneg x]
  let u : ℤ_[2] := ⟨x, hx_norm.le⟩
  have hle := padicInt_q2_unit_sq_sub_one_norm_le u ((padicInt_isUnit_iff_norm_eq_one u).mpr hx_norm)
  have hval : ((u ^ 2 - 1 : ℤ_[2]) : ℚ_[2]) = -2 := by push_cast; change x ^ 2 - 1 = -2; rw [hsq]; norm_num
  rw [hval, norm_neg, norm_two_q2] at hle; norm_num at hle

private lemma not_isSquare_two_q2 : ¬ IsSquare (2 : ℚ_[2]) := by
  rintro ⟨x, hx⟩
  have hval := congrArg Padic.valuation (by simpa [sq] using hx.symm : x ^ 2 = 2)
  rw [Padic.valuation_pow x 2, show (2 : ℚ_[2]).valuation = 1 from by
    rw [show (2 : ℚ_[2]) = ((2 : ℕ) : ℚ_[2]) by norm_cast, Padic.valuation_p]] at hval
  omega

private lemma isSquare_div_of_isSquare {K : Type*} [Field K] {a b : K} (hb : b ≠ 0)
    (ha : IsSquare a) (hb_sq : IsSquare b) : IsSquare (a / b) := by
  rcases ha with ⟨x, rfl⟩; rcases hb_sq with ⟨y, rfl⟩
  exact ⟨x / y, by field_simp [show y ≠ 0 from fun hy0 ↦ hb (by simp [hy0])]⟩

private lemma cmCurve_y_sq_norm_eq_x_cube_norm {d₀ : ℤ_[2]} {x y : ℚ_[2]}
    (hns : (cmCurve.twistCurve (d₀ : ℚ_[2])).toAffine.Nonsingular x y) (hx : 1 < ‖x‖) :
    ‖y ^ 2‖ = ‖x ^ 3‖ ∧ y ≠ 0 := by
  have hx_ne : x ≠ 0 := fun h ↦ by rw [h, norm_zero] at hx; linarith
  have hcurve : y ^ 2 = x ^ 3 - (d₀ : ℚ_[2]) ^ 2 * x := by
    have h := twistCurve_eq_iff hns
    simpa [cmCurve, sub_eq_add_neg] using h
  have hdx_lt : ‖(d₀ : ℚ_[2]) ^ 2 * x‖ < ‖x ^ 3‖ := by
    rw [norm_mul, norm_pow, norm_pow]
    have hd2 : ‖(d₀ : ℚ_[2])‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) (PadicInt.norm_le_one d₀)
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx_ne
    calc ‖(d₀ : ℚ_[2])‖ ^ 2 * ‖x‖ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right hd2 hx_pos.le
      _ < ‖x‖ * ‖x‖ ^ 2 := by rw [one_mul]; exact lt_mul_of_one_lt_right hx_pos (one_lt_pow₀ hx (by norm_num))
      _ = ‖x‖ ^ 3 := by ring
  have hy2 : ‖y ^ 2‖ = ‖x ^ 3‖ := by
    rw [hcurve, sub_eq_add_neg, norm_add_eq_left_of_lt (by simpa [norm_neg] using hdx_lt)]
  refine ⟨hy2, fun hy0 ↦ ?_⟩
  rw [hy0, zero_pow (by norm_num), norm_zero, norm_pow] at hy2
  exact hx_ne (norm_eq_zero.mp ((pow_eq_zero_iff (by norm_num : 3 ≠ 0)).mp hy2.symm))

private lemma cmCurve_norm_x_not_mem_Ioo {d₀ : ℤ_[2]} {x y : ℚ_[2]}
    (hns : (cmCurve.twistCurve (d₀ : ℚ_[2])).toAffine.Nonsingular x y)
    (h1 : 1 < ‖x‖) (h4 : ‖x‖ < 4) : False := by
  have hx_ne : x ≠ 0 := fun h ↦ by rw [h, norm_zero] at h1; linarith
  have h2_gt : (1 : ℝ) < 2 := by norm_num
  have hx_val : x.valuation = -1 := by
    have hv1 : (0 : ℤ) < -x.valuation := by
      rw [← zpow_lt_zpow_iff_right₀ h2_gt, ← norm_eq_two_zpow_q2 hx_ne, zpow_zero]; exact h1
    have hv2 : -x.valuation < 2 := by
      rw [← zpow_lt_zpow_iff_right₀ h2_gt, ← norm_eq_two_zpow_q2 hx_ne]
      exact h4.trans_le (by norm_num)
    omega
  obtain ⟨hy2, hy_ne⟩ := cmCurve_y_sq_norm_eq_x_cube_norm hns h1
  rw [norm_pow, norm_pow, norm_eq_two_zpow_q2 hy_ne, norm_eq_two_zpow_q2 hx_ne, hx_val,
    ← zpow_natCast _ 2, ← zpow_mul, ← zpow_natCast _ 3, ← zpow_mul] at hy2
  have hinj := (zpow_right_strictMono₀ h2_gt).injective hy2
  omega

private lemma cmCurve_double_point_xCoord {d₀ : ℤ_[2]} {x y : ℚ_[2]}
    (hns : (cmCurve.twistCurve (d₀ : ℚ_[2])).toAffine.Nonsingular x y) (hy0 : y ≠ 0) :
    ((2 : ℕ) • (Point.some x y hns : (cmCurve.twistCurve (d₀ : ℚ_[2])).toAffine.Point)).xCoord =
      (x ^ 2 + (d₀ : ℚ_[2]) ^ 2) ^ 2 / (4 * y ^ 2) := by
  have hy_neg : ¬ (x = x ∧ y = (cmCurve.twistCurve (d₀ : ℚ_[2])).toAffine.negY x y) := by
    rintro ⟨_, hy⟩
    simp only [cmCurve, EllipticModelℤ.twistCurve, WeierstrassCurve.Affine.negY, zero_mul, sub_zero] at hy
    exact hy0 ((mul_eq_zero.mp (by linear_combination hy : (2 : ℚ_[2]) * y = 0)).resolve_left (by norm_num))
  rw [two_smul, Point.add_some hy_neg, Point.xCoord_some]
  exact cmCurve_double_xCoord hns hy0 hy_neg

private lemma cmCurve_mem_formalGroupLevel_two_of_xNorm {d₀ : ℤ_[2]}
    [((cmCurve.twistCurve d₀) ⁄ ℚ_[2]).IsElliptic]
    {P : ((cmCurve.twistCurve d₀) ⁄ ℚ_[2]).toAffine.Point}
    (hP : P = 0 ∨ (4 : ℝ) < ‖P.xCoord‖) :
    P ∈ formalGroupLevel (cmCurve.twistCurve d₀) 2 (by norm_num) := by
  have hW_eq : ((cmCurve.twistCurve d₀) ⁄ ℚ_[2]) = cmCurve.twistCurve (d₀ : ℚ_[2]) :=
    twistCurve_baseChange_padicInt_eq cmCurve d₀
  rcases hP with rfl | hx_gt
  · exact (formalGroupLevel (cmCurve.twistCurve d₀) 2 (by norm_num)).zero_mem
  cases hP_eq : P with
  | zero => exact (formalGroupLevel (cmCurve.twistCurve d₀) 2 (by norm_num)).zero_mem
  | some x y hns =>
    rw [hP_eq, Point.xCoord_some] at hx_gt
    have h1lt : (1 : ℝ) < ‖x‖ := lt_trans (by norm_num) hx_gt
    have hx_ne : x ≠ 0 := fun h ↦ by rw [h, norm_zero] at h1lt; linarith
    have h2_gt : (1 : ℝ) < 2 := by norm_num
    have hx_val_le : x.valuation ≤ -3 := by
      have hlt : (2 : ℝ) ^ (2 : ℤ) < (2 : ℝ) ^ (-x.valuation) := by
        rw [← norm_eq_two_zpow_q2 hx_ne]; norm_num; exact hx_gt
      have := (zpow_lt_zpow_iff_right₀ h2_gt).mp hlt; omega
    obtain ⟨hy2_norm, hy_ne⟩ := cmCurve_y_sq_norm_eq_x_cube_norm (hW_eq ▸ hns) h1lt
    have hval_rel : 2 * y.valuation = 3 * x.valuation := by
      rw [norm_pow, norm_pow, norm_eq_two_zpow_q2 hx_ne, norm_eq_two_zpow_q2 hy_ne,
        ← zpow_natCast _ 2, ← zpow_mul, ← zpow_natCast _ 3, ← zpow_mul] at hy2_norm
      have hinj := (zpow_right_strictMono₀ h2_gt).injective hy2_norm; simp at hinj; linarith
    have hz_ne : -x / y ≠ 0 := div_ne_zero (neg_ne_zero.mpr hx_ne) hy_ne
    have hz_val : (-x / y).valuation = x.valuation - y.valuation := by
      have hnorm : ‖-x / y‖ = ‖x‖ / ‖y‖ := by rw [norm_div, norm_neg]
      rw [norm_eq_two_zpow_q2 hz_ne, norm_eq_two_zpow_q2 hx_ne, norm_eq_two_zpow_q2 hy_ne,
        ← zpow_sub₀ (by norm_num)] at hnorm
      linarith [(zpow_right_strictMono₀ h2_gt).injective hnorm]
    exact (mem_formalGroupLevel_iff _ _ _ _).mpr
      (Or.inr ⟨x, y, hns, rfl, h1lt, by rw [hz_val]; omega⟩)

private lemma cmCurve_twice_mem_formalGroupLevel_two {d₀ : ℤ_[2]} (hd₀ : d₀ ≠ 0)
    (hval : (d₀ : ℚ_[2]).valuation = 0 ∨ (d₀ : ℚ_[2]).valuation = 1)
    [((cmCurve.twistCurve d₀) ⁄ ℚ_[2]).IsElliptic]
    (P : ((cmCurve.twistCurve d₀) ⁄ ℚ_[2]).toAffine.Point) :
    (4 : ℕ) • P ∈ formalGroupLevel (cmCurve.twistCurve d₀) 2 (by norm_num) := by
  have hW_eq : ((cmCurve.twistCurve d₀) ⁄ ℚ_[2]) = cmCurve.twistCurve (d₀ : ℚ_[2]) :=
    twistCurve_baseChange_padicInt_eq cmCurve d₀
  let eW := pointAddEquivOfEq hW_eq
  have hd₀_q : (d₀ : ℚ_[2]) ≠ 0 := by simpa using hd₀
  have hd_norm : ‖(d₀ : ℚ_[2])‖ = 1 ∨ ‖(d₀ : ℚ_[2])‖ = (2 : ℝ) ^ (-1 : ℤ) := by
    rcases hval with hv | hv <;> [left; right] <;> simp [norm_eq_two_zpow_q2 hd₀_q, hv]
  have hd_ge_half : (2 : ℝ) ^ (-1 : ℤ) ≤ ‖(d₀ : ℚ_[2])‖ := by
    rcases hd_norm with h | h <;> linarith [show (2 : ℝ) ^ (-1 : ℤ) ≤ 1 by norm_num]
  have hd_le_one : ‖(d₀ : ℚ_[2])‖ ≤ 1 := PadicInt.norm_le_one d₀
  have hstep_double : ∀ Q : ((cmCurve.twistCurve d₀) ⁄ ℚ_[2]).toAffine.Point,
      Q = 0 ∨ 4 ≤ ‖Q.xCoord‖ → (2 : ℕ) • Q ∈ formalGroupLevel (cmCurve.twistCurve d₀) 2 (by norm_num) := by
    intro Q hQ
    rcases hQ with rfl | h4le
    · rw [nsmul_zero]; exact (formalGroupLevel (cmCurve.twistCurve d₀) 2 (by norm_num)).zero_mem
    rcases eq_or_lt_of_le h4le with hx4 | h4lt
    · cases hQ_eq : Q with
      | zero =>
        change (2 : ℕ) • (0 : _) ∈ _
        rw [nsmul_zero]
        exact (formalGroupLevel (cmCurve.twistCurve d₀) 2 (by norm_num)).zero_mem
      | some x y hns =>
        rw [hQ_eq, Point.xCoord_some] at hx4
        have hns' : (cmCurve.twistCurve (d₀ : ℚ_[2])).toAffine.Nonsingular x y := hW_eq ▸ hns
        obtain ⟨hy2_norm, hy_ne⟩ := cmCurve_y_sq_norm_eq_x_cube_norm hns' (by linarith : (1 : ℝ) < ‖x‖)
        have hd_lt_x2 : ‖(d₀ : ℚ_[2]) ^ 2‖ < ‖x ^ 2‖ := by
          rw [norm_pow, norm_pow, ← hx4]; calc ‖(d₀ : ℚ_[2])‖ ^ 2 ≤ 1 ^ 2 := by gcongr
            _ < 4 ^ 2 := by norm_num
        have hnum_norm : ‖x ^ 2 + (d₀ : ℚ_[2]) ^ 2‖ = 16 := by
          rw [norm_add_eq_left_of_lt hd_lt_x2, norm_pow, ← hx4]; norm_num
        have hx2_eq := cmCurve_double_point_xCoord hns' hy_ne
        have h2Q_eq : ((2 : ℕ) • Q).xCoord =
            ((2 : ℕ) • (Point.some x y hns' : (cmCurve.twistCurve (d₀ : ℚ_[2])).toAffine.Point)).xCoord := by
          rw [hQ_eq, ← pointAddEquivOfEq_xCoord hW_eq ((2 : ℕ) • Point.some x y hns), map_nsmul,
            pointAddEquivOfEq_some]
        refine cmCurve_mem_formalGroupLevel_two_of_xNorm (Or.inr ?_)
        rw [← hQ_eq, h2Q_eq, hx2_eq, norm_div, norm_pow, hnum_norm, norm_mul, norm_four_q2, hy2_norm, norm_pow, ← hx4]
        norm_num
    · exact (formalGroupLevel (cmCurve.twistCurve d₀) 2 (by norm_num)).nsmul_mem
        (cmCurve_mem_formalGroupLevel_two_of_xNorm (Or.inr h4lt)) 2
  rw [show (4 : ℕ) • P = (2 : ℕ) • ((2 : ℕ) • P) by rw [← mul_nsmul]]
  apply hstep_double
  cases hP : P with
  | zero => left; exact nsmul_zero 2
  | some x y hns =>
    by_cases h4le : 4 ≤ ‖x‖
    · have h2P := hstep_double P (Or.inr (by rw [hP, Point.xCoord_some]; exact h4le))
      rcases (mem_formalGroupLevel_iff _ _ _ _).mp h2P with h0 | ⟨x₂, y₂, hns₂, h2eq, h1lt, _⟩
      · left; rw [← hP, h0]
      · right; rw [← hP, h2eq, Point.xCoord_some]
        by_contra hlt4
        exact cmCurve_norm_x_not_mem_Ioo (by rw [← hW_eq]; exact hns₂) h1lt (lt_of_not_ge hlt4)
    · have hx_le1 : ‖x‖ ≤ 1 := by
        by_contra h1; exact cmCurve_norm_x_not_mem_Ioo (hW_eq ▸ hns) (lt_of_not_ge h1) (lt_of_not_ge h4le)
      have hns' : (cmCurve.twistCurve (d₀ : ℚ_[2])).toAffine.Nonsingular x y := hW_eq ▸ hns
      by_cases hy0 : y = 0
      · subst hy0; left
        apply eW.injective
        rw [map_nsmul, map_zero, show eW (Point.some x 0 hns) = Point.some x 0 hns' from pointAddEquivOfEq_some ..,
          two_nsmul, Point.some_add_self_eq_zero_iff hns']
        simp [cmCurve, EllipticModelℤ.twistCurve, WeierstrassCurve.Affine.polynomialY, Polynomial.evalEval]
      · right
        have h2P_coord : ((2 : ℕ) • Point.some x y hns).xCoord =
            (x ^ 2 + (d₀ : ℚ_[2]) ^ 2) ^ 2 / (4 * y ^ 2) := by
          rw [← pointAddEquivOfEq_xCoord hW_eq, map_nsmul, pointAddEquivOfEq_some]
          exact cmCurve_double_point_xCoord hns' hy0
        rw [h2P_coord, norm_div, norm_mul, norm_four_q2, norm_pow, norm_pow]
        have hcurve : y ^ 2 = x * (x ^ 2 - (d₀ : ℚ_[2]) ^ 2) := by
          have hh := twistCurve_eq_iff hns'; simp only [cmCurve] at hh; linear_combination hh
        have hy2_pos : 0 < ‖y‖ ^ 2 := by rw [← norm_pow]; exact norm_pos_iff.mpr (pow_ne_zero 2 hy0)
        have hy2_le : ‖y‖ ^ 2 ≤ ‖x ^ 2 + (d₀ : ℚ_[2]) ^ 2‖ ^ 2 := by
          rw [← norm_pow, hcurve, norm_mul]
          rcases lt_trichotomy ‖x‖ ‖(d₀ : ℚ_[2])‖ with hlt | heq | hgt
          · have hx2_lt : ‖x ^ 2‖ < ‖(d₀ : ℚ_[2]) ^ 2‖ := by
              rw [norm_pow, norm_pow]; exact pow_lt_pow_left₀ hlt (norm_nonneg _) (by norm_num)
            rw [sub_eq_add_neg, add_comm (x ^ 2), norm_add_eq_left_of_lt (by simpa [norm_neg] using hx2_lt),
              add_comm (x ^ 2), norm_add_eq_left_of_lt hx2_lt, norm_neg, norm_pow]
            have hx_le_d2 : ‖x‖ ≤ ‖(d₀ : ℚ_[2])‖ ^ 2 := by
              by_cases hx0 : x = 0
              · rw [hx0, norm_zero]; positivity
              · have hval_lt : (d₀ : ℚ_[2]).valuation < x.valuation := by
                  rw [norm_eq_two_zpow_q2 hx0, norm_eq_two_zpow_q2 hd₀_q,
                    zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)] at hlt; omega
                rw [norm_eq_two_zpow_q2 hx0, norm_eq_two_zpow_q2 hd₀_q,
                  ← zpow_natCast _ 2, ← zpow_mul, zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)]
                rcases hval with hv | hv <;> omega
            calc ‖x‖ * ‖(d₀ : ℚ_[2])‖ ^ 2 ≤ ‖(d₀ : ℚ_[2])‖ ^ 2 * ‖(d₀ : ℚ_[2])‖ ^ 2 :=
                  mul_le_mul_of_nonneg_right hx_le_d2 (sq_nonneg _)
              _ = (‖(d₀ : ℚ_[2])‖ ^ 2) ^ 2 := by ring
          · let u_q : ℚ_[2] := x / (d₀ : ℚ_[2])
            have hu_norm : ‖u_q‖ = 1 := by dsimp [u_q]; rw [norm_div, heq, div_self (norm_ne_zero_iff.mpr hd₀_q)]
            let u : ℤ_[2] := ⟨u_q, hu_norm.le⟩
            have hu2_sub : ‖u_q ^ 2 - 1‖ ≤ (2 : ℝ) ^ (-3 : ℤ) := by
              have h1 := padicInt_q2_unit_sq_sub_one_norm_le u ((padicInt_isUnit_iff_norm_eq_one u).mpr hu_norm)
              push_cast at h1; exact h1
            have hx_eq_du : x = (d₀ : ℚ_[2]) * u_q := (mul_div_cancel₀ _ hd₀_q).symm
            have hsum_u : ‖2 + (u_q ^ 2 - 1)‖ = (2 : ℝ) ^ (-1 : ℤ) := by
              have hlt_u : ‖u_q ^ 2 - 1‖ < ‖(2 : ℚ_[2])‖ := hu2_sub.trans_lt (by rw [norm_two_q2]; norm_num)
              rw [norm_add_eq_left_of_lt hlt_u, norm_two_q2]
            rw [show x ^ 2 - (d₀ : ℚ_[2]) ^ 2 = (d₀ : ℚ_[2]) ^ 2 * (u_q ^ 2 - 1) by rw [hx_eq_du]; ring,
              show x ^ 2 + (d₀ : ℚ_[2]) ^ 2 = (d₀ : ℚ_[2]) ^ 2 * (2 + (u_q ^ 2 - 1)) by rw [hx_eq_du]; ring,
              norm_mul, norm_mul, norm_pow, hsum_u, heq]
            calc ‖(d₀ : ℚ_[2])‖ * (‖(d₀ : ℚ_[2])‖ ^ 2 * ‖u_q ^ 2 - 1‖)
                = ‖(d₀ : ℚ_[2])‖ ^ 3 * ‖u_q ^ 2 - 1‖ := by ring
              _ ≤ ‖(d₀ : ℚ_[2])‖ ^ 3 * ((2 : ℝ) ^ (-1 : ℤ) * (2 : ℝ) ^ (-2 : ℤ)) :=
                  mul_le_mul_of_nonneg_left (hu2_sub.trans_eq (by norm_num)) (pow_nonneg (norm_nonneg _) 3)
              _ ≤ ‖(d₀ : ℚ_[2])‖ ^ 3 * (‖(d₀ : ℚ_[2])‖ * (2 : ℝ) ^ (-2 : ℤ)) := by gcongr
              _ = (‖(d₀ : ℚ_[2])‖ ^ 2 * (2 : ℝ) ^ (-1 : ℤ)) ^ 2 := by ring
          · have hd2_lt : ‖(d₀ : ℚ_[2]) ^ 2‖ < ‖x ^ 2‖ := by
              rw [norm_pow, norm_pow]; exact pow_lt_pow_left₀ hgt (norm_nonneg _) (by norm_num)
            rw [sub_eq_add_neg, norm_add_eq_left_of_lt (by simpa [norm_neg] using hd2_lt),
              norm_add_eq_left_of_lt hd2_lt, norm_pow]
            have hx1 : ‖x‖ = 1 := by
              rcases hd_norm with h | h
              · linarith
              · by_contra hx_ne1
                have hx_lt1 : ‖x‖ < 1 := lt_of_le_of_ne hx_le1 hx_ne1
                have hx_ne : x ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hgt; linarith [norm_nonneg (d₀ : ℚ_[2])]
                rw [norm_eq_two_zpow_q2 hx_ne] at hgt hx_lt1
                rw [h] at hgt
                have hv0 := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp
                  (hx_lt1.trans_eq (zpow_zero (2 : ℝ)).symm)
                have hv1 := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hgt
                omega
            rw [hx1]; norm_num
        rw [le_div_iff₀ (mul_pos (by norm_num) hy2_pos)]
        calc (4 : ℝ) * ((2 : ℝ) ^ (-2 : ℤ) * ‖y‖ ^ 2) = ‖y‖ ^ 2 := by ring_nf
          _ ≤ ‖x ^ 2 + (d₀ : ℚ_[2]) ^ 2‖ ^ 2 := hy2_le

section Q2CMStructure

variable (d : ℚ_[2]) (hd : d ≠ 0)
include hd

/-- Every `4`-torsion point of `(cmCurve.twistCurve d)(ℚ_2)` is already a `2`-torsion point,
for every `d : ℚ_[2]` with `d ≠ 0`. -/
lemma cmCurve_q2_no_four_torsion :
    ∀ T : (cmCurve.twistCurve d).toAffine.Point, (4 : ℕ) • T = 0 → (2 : ℕ) • T = 0 := by
  intro T h4T
  have h2_q2 : (2 : ℚ_[2]) ≠ 0 := by norm_num
  have h2_S : (2 : ℕ) • ((2 : ℕ) • T) = 0 := by rwa [← mul_nsmul, show (2 : ℕ) * 2 = 4 by norm_num]
  rcases (cmCurve_twist_twoTorsion_iff h2_q2 hd ((2 : ℕ) • T)).mp h2_S with h0 | h0 | h0 | h0
  · exact h0
  · exfalso
    obtain ⟨hns0, h0'⟩ : ∃ hns : (cmCurve.twistCurve d).toAffine.Nonsingular 0 0,
        (2 : ℕ) • T = Point.some 0 0 hns := ⟨_, h0⟩
    obtain ⟨_, h_nd, h_d⟩ := (two_descent_cmCurve h2_q2 hd hns0).mp ⟨T, h0'⟩
    exact not_isSquare_neg_one_q2 (neg_div_self hd ▸
      isSquare_div_of_isSquare hd (by simpa using h_nd) (by simpa using h_d))
  · exfalso
    obtain ⟨hnsd, h0'⟩ : ∃ hns : (cmCurve.twistCurve d).toAffine.Nonsingular d 0,
        (2 : ℕ) • T = Point.some d 0 hns := ⟨_, h0⟩
    obtain ⟨h_d, _, h_2d⟩ := (two_descent_cmCurve h2_q2 hd hnsd).mp ⟨T, h0'⟩
    exact not_isSquare_two_q2 ((show (2 : ℚ_[2]) = (d + d) / d by field_simp [hd]; ring) ▸
      isSquare_div_of_isSquare hd h_2d h_d)
  · exfalso
    obtain ⟨hnsnd, h0'⟩ : ∃ hns : (cmCurve.twistCurve d).toAffine.Nonsingular (-d) 0,
        (2 : ℕ) • T = Point.some (-d) 0 hns := ⟨_, h0⟩
    obtain ⟨h_nd, h_n2d, _⟩ := (two_descent_cmCurve h2_q2 hd hnsnd).mp ⟨T, h0'⟩
    have hnd : -d ≠ 0 := neg_ne_zero.mpr hd
    exact not_isSquare_two_q2 ((show (2 : ℚ_[2]) = (-d - d) / (-d) by field_simp [hnd]; ring) ▸
      isSquare_div_of_isSquare hnd h_n2d h_nd)

/-- For ANY `d : ℚ_[2]` with `d ≠ 0`, there exists `N : ℕ` such that `(2 ^ N) • P ∈ e2Q2 d hd`
for all `P : (cmCurve.twistCurve d).toAffine.Point`. -/
lemma cmCurve_powTwo_mem_e2Q2 :
    ∃ N : ℕ, ∀ P : (cmCurve.twistCurve d).toAffine.Point, (2 ^ N) • P ∈ e2Q2 d hd := by
  have : (cmCurve.twistCurve d).IsElliptic := cmCurve.isElliptic_twist_of_charZero hd
  let m : ℤ := -(d.valuation / 2)
  let u₀ : ℚ_[2] := (2 : ℚ_[2]) ^ (-m)
  let d₀_q : ℚ_[2] := (2 : ℚ_[2]) ^ (2 * m) * d
  have hu₀ : u₀ ≠ 0 := zpow_ne_zero _ (by norm_num)
  have hd₀_ne : d₀_q ≠ 0 := mul_ne_zero (zpow_ne_zero _ (by norm_num)) hd
  have hd₀_val : d₀_q.valuation = 0 ∨ d₀_q.valuation = 1 := by
    have hnorm : ‖d₀_q‖ = (2 : ℝ) ^ (-(d.valuation % 2)) := by
      dsimp [d₀_q, m]
      rw [norm_mul, norm_zpow, norm_two_q2, norm_eq_two_zpow_q2 hd, ← zpow_mul, ← zpow_add₀ (by norm_num)]
      congr 1; omega
    rw [norm_eq_two_zpow_q2 hd₀_ne] at hnorm
    have := (zpow_right_strictMono₀ (by norm_num : (1 : ℝ) < 2)).injective hnorm
    omega
  have hd₀_le : ‖d₀_q‖ ≤ 1 := by
    rw [norm_eq_two_zpow_q2 hd₀_ne]; rcases hd₀_val with h | h <;> rw [h] <;> norm_num
  let d₀ : ℤ_[2] := ⟨d₀_q, hd₀_le⟩
  have hd₀_int_ne : d₀ ≠ 0 := fun h0 ↦ hd₀_ne (congrArg Subtype.val h0)
  let W₀ := cmCurve.twistCurve d₀
  have hW₀_eq : (W₀ ⁄ ℚ_[2]) = cmCurve.twistCurve d₀_q := twistCurve_baseChange_padicInt_eq cmCurve d₀
  have : (W₀ ⁄ ℚ_[2]).IsElliptic := hW₀_eq ▸ cmCurve.isElliptic_twist_of_charZero hd₀_ne
  have hd_eq : d = u₀ ^ 2 * d₀_q := by
    dsimp [u₀, d₀_q]
    rw [← mul_assoc, ← zpow_natCast _ 2, ← zpow_mul, ← zpow_add₀ (by norm_num),
      show (-m) * (2 : ℕ) + 2 * m = 0 by ring, zpow_zero, one_mul]
  let φ : ((W₀ ⁄ ℚ_[2]).toAffine.Point) ≃ₜ+ (cmCurve.twistCurve d).toAffine.Point :=
    (pointContinuousAddEquivOfEq hW₀_eq).trans (twistPointContinuousAddEquiv cmCurve hd₀_ne hd_eq hu₀)
  let U₀ := formalGroupLevel W₀ 2 (by norm_num)
  let e₀ : U₀ ≃ₜ+ ℤ_[2] := formalGroupLevelContinuousAddEquivPadicInt W₀ 2 (by norm_num)
  let f : ℤ_[2] → (cmCurve.twistCurve d).toAffine.Point := fun z ↦ φ (e₀.symm z).1
  have hf_cont : Continuous f := φ.continuous.comp (continuous_subtype_val.comp e₀.symm.continuous)
  have h0_mem : (0 : ℤ_[2]) ∈ f ⁻¹' (e2Q2 d hd : Set (cmCurve.twistCurve d).toAffine.Point) := by
    simp [f, (e2Q2 d hd).zero_mem]
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp ((isOpen_e2Q2 d hd).preimage hf_cont) 0 h0_mem
  obtain ⟨k, hk⟩ : ∃ k : ℕ, ((2 : ℝ)⁻¹ ^ k) < r := exists_pow_lt_of_lt_one hr_pos (by norm_num)
  refine ⟨k + 2, fun P ↦ ?_⟩
  let w : ℤ_[2] := e₀ ⟨(4 : ℕ) • φ.symm P, cmCurve_twice_mem_formalGroupLevel_two hd₀_int_ne hd₀_val (φ.symm P)⟩
  have hpow_in_ball : (2 ^ k : ℕ) • w ∈ Metric.ball (0 : ℤ_[2]) r := by
    rw [Metric.mem_ball, dist_zero_right]
    change ‖(((2 ^ k : ℕ) • w : ℤ_[2]) : ℚ_[2])‖ < r
    rw [nsmul_eq_mul, PadicInt.coe_mul, norm_mul,
      show (((2 ^ k : ℕ) : ℤ_[2]) : ℚ_[2]) = (2 : ℚ_[2]) ^ k by push_cast; rfl, norm_pow, norm_two_q2]
    calc ((2 : ℝ) ^ (-1 : ℤ)) ^ k * ‖(w : ℚ_[2])‖
        ≤ (2 : ℝ)⁻¹ ^ k * 1 := by
          rw [show (2 : ℝ) ^ (-1 : ℤ) = (2 : ℝ)⁻¹ by norm_num]
          exact mul_le_mul_of_nonneg_left (PadicInt.norm_le_one w) (pow_nonneg (by norm_num) _)
      _ < r := by simpa using hk
  have htarget : f ((2 ^ k : ℕ) • w) = (2 ^ (k + 2) : ℕ) • P := by
    dsimp [f, w]; rw [map_nsmul, e₀.symm_apply_apply]
    change φ ((2 ^ k : ℕ) • ((4 : ℕ) • φ.symm P)) = (2 ^ (k + 2) : ℕ) • P
    rw [map_nsmul, map_nsmul, φ.apply_symm_apply, ← mul_nsmul, pow_add,
      show (2 ^ 2 : ℕ) = 4 by norm_num, mul_comm 4 (2 ^ k)]
  exact htarget ▸ hr_sub hpow_in_ball

/-- Every torsion point of `(cmCurve.twistCurve d)(ℚ_2)` has order dividing `2`. -/
lemma cmCurve_q2_isOfFinAddOrder_iff (P : (cmCurve.twistCurve d).toAffine.Point) :
    IsOfFinAddOrder P ↔ P ∈ torsionSubgroup (cmCurve.twistCurve d) 2 := by
  constructor
  · intro hfin
    obtain ⟨m, hm_pos, hmP⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hfin
    obtain ⟨N, hN⟩ := cmCurve_powTwo_mem_e2Q2 d hd
    let e₂ := formalGroupE2Q2 d hd
    have h2NP_zero : (2 ^ N : ℕ) • P = 0 := by
      have hz0 : (m : ℕ) • e₂ ⟨(2 ^ N : ℕ) • P, hN P⟩ = 0 := by
        rw [← map_nsmul, show (m : ℕ) • (⟨(2 ^ N : ℕ) • P, hN P⟩ : e2Q2 d hd) = 0 by
          ext1; change (m : ℕ) • ((2 ^ N : ℕ) • P) = 0
          rw [← mul_nsmul, mul_comm, mul_nsmul, hmP, smul_zero], map_zero]
      have hz_val := congrArg (fun z : ℤ_[2] ↦ (z : ℚ_[2])) hz0
      simp only [nsmul_eq_mul, PadicInt.coe_mul, PadicInt.coe_natCast, PadicInt.coe_zero, mul_eq_zero] at hz_val
      have hz_int : e₂ ⟨(2 ^ N : ℕ) • P, hN P⟩ = 0 :=
        Subtype.ext (hz_val.resolve_left (Nat.cast_ne_zero.mpr hm_pos.ne'))
      exact congrArg Subtype.val (e₂.injective (hz_int.trans (map_zero e₂).symm))
    have hreduce : ∀ k : ℕ, (2 ^ (k + 1) : ℕ) • P = 0 → (2 : ℕ) • P = 0 := fun k ↦ by
      induction k with
      | zero => exact id
      | succ k ih =>
        intro hk
        apply ih
        rw [show (2 ^ (k + 1) : ℕ) • P = (2 : ℕ) • ((2 ^ k : ℕ) • P) by
          rw [← mul_nsmul, pow_succ', mul_comm]]
        apply cmCurve_q2_no_four_torsion d hd
        rwa [show (4 : ℕ) • ((2 ^ k : ℕ) • P) = (2 ^ (k + 1 + 1) : ℕ) • P by rw [← mul_nsmul]; congr 1; ring]
    cases N with
    | zero =>
      have h1P : P = 0 := by simpa using h2NP_zero
      change (2 : ℕ) • P = 0
      rw [h1P, nsmul_zero]
    | succ N' => exact hreduce N' h2NP_zero
  · exact fun h2P ↦ isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨2, by norm_num, h2P⟩

private lemma cmCurve_q2_split_exists :
    ∃ (Z U : AddSubgroup (cmCurve.twistCurve d).toAffine.Point)
      (P₀ : (cmCurve.twistCurve d).toAffine.Point)
      (_ : P₀ ∈ Z) (_ : U ≤ Z)
      (_ : IsClosed (Z : Set (cmCurve.twistCurve d).toAffine.Point))
      (_ : IsOpen (U : Set (cmCurve.twistCurve d).toAffine.Point))
      (_ : Nonempty (U ≃ₜ+ ℤ_[2]))
      (_ : (AddSubgroup.zmultiples P₀).topologicalClosure = Z)
      (_ : Z ⊔ torsionSubgroup (cmCurve.twistCurve d) 2 = ⊤),
      Nonempty ((cmCurve.twistCurve d).toAffine.Point ≃ₜ+
        ℤ_[2] × torsionSubgroup (cmCurve.twistCurve d) 2) := by
  have : (cmCurve.twistCurve d).IsElliptic := cmCurve.isElliptic_twist_of_charZero hd
  obtain ⟨N, hN⟩ := cmCurve_powTwo_mem_e2Q2 d hd
  have e₂ : e2Q2 d hd ≃ₜ+ ℤ_[2] := formalGroupE2Q2 d hd
  let φ : (cmCurve.twistCurve d).toAffine.Point →+ ℤ_[2] :=
    { toFun := fun P ↦ e₂ ⟨(2 ^ N : ℕ) • P, hN P⟩
      map_zero' := by simp
      map_add' := fun P Q ↦ by rw [← map_add]; congr 1; ext1; simp [nsmul_add] }
  have hφ_cont : Continuous φ := e₂.continuous.comp (Continuous.subtype_mk (continuous_nsmul (2 ^ N)) _)
  have hφ_range_closed : IsClosed (φ.range : Set ℤ_[2]) := (isCompact_range hφ_cont).isClosed
  have hφ_range_ne : φ.range ≠ ⊥ := by
    let Q₁ : (cmCurve.twistCurve d).toAffine.Point := (e₂.symm 1).1
    have hφ_Q₁ : φ Q₁ = (2 ^ N : ℤ_[2]) := by
      dsimp [φ]
      rw [show (⟨(2 ^ N : ℕ) • Q₁, hN Q₁⟩ : e2Q2 d hd) = (2 ^ N : ℕ) • (e₂.symm 1) from rfl,
        map_nsmul, e₂.apply_symm_apply, nsmul_eq_mul, mul_one]; norm_cast
    intro hbot
    have hmem : (2 ^ N : ℤ_[2]) ∈ (⊥ : AddSubgroup ℤ_[2]) := hbot ▸ hφ_Q₁ ▸ ⟨Q₁, rfl⟩
    rw [AddSubgroup.mem_bot] at hmem
    exact pow_ne_zero N (by norm_num : (2 : ℤ_[2]) ≠ 0) hmem
  obtain ⟨k, hk_eq⟩ := padicInt_closed_addSubgroup_eq_pow φ.range hφ_range_closed hφ_range_ne
  have hrange_eq : φ.range = padicIntPowSubgroup 2 k := by ext z; exact Set.ext_iff.mp hk_eq z
  have e_pow : ℤ_[2] ≃ₜ+ padicIntPowSubgroup 2 k := mulPowContinuousAddEquiv (p := 2) k
  have hmem_range : ∀ P, φ P ∈ padicIntPowSubgroup 2 k := fun P ↦ hrange_eq ▸ ⟨P, rfl⟩
  let ψ : (cmCurve.twistCurve d).toAffine.Point →+ ℤ_[2] :=
    { toFun := fun P ↦ e_pow.symm ⟨φ P, hmem_range P⟩
      map_zero' := by simp
      map_add' := fun P Q ↦ by rw [← map_add]; congr 1; ext1; exact map_add φ P Q }
  have hψ_cont : Continuous ψ := e_pow.symm.continuous.comp (Continuous.subtype_mk hφ_cont _)
  have hψ_surj : Function.Surjective ψ := fun w ↦ by
    have hmem_φ : (e_pow w).1 ∈ φ.range := by rw [hrange_eq]; exact (e_pow w).2
    obtain ⟨P, hP⟩ := hmem_φ
    exact ⟨P, e_pow.injective (by change e_pow (e_pow.symm ⟨φ P, _⟩) = e_pow w; rw [e_pow.apply_symm_apply]; exact Subtype.ext hP)⟩
  have hψ_ker : ∀ P, ψ P = 0 ↔ P ∈ torsionSubgroup (cmCurve.twistCurve d) 2 := fun P ↦ by
    constructor
    · intro h0
      have hφ0 : φ P = 0 := by simpa [ψ] using congrArg (fun x ↦ (e_pow x).1) h0
      have h2NP : (2 ^ N : ℕ) • P = 0 := congrArg Subtype.val (e₂.injective (hφ0.trans (map_zero e₂).symm))
      exact (cmCurve_q2_isOfFinAddOrder_iff d hd P).mp (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨2 ^ N, pow_pos (by norm_num) N, h2NP⟩)
    · intro h2P
      have h2NP : (2 ^ N : ℕ) • P = 0 := by
        cases N with
        | zero =>
          have hP_mem : P ∈ e2Q2 d hd := by simpa using hN P
          have he2_2P : (2 : ℕ) • e₂ ⟨P, hP_mem⟩ = 0 := by
            rw [← map_nsmul, show (2 : ℕ) • (⟨P, hP_mem⟩ : e2Q2 d hd) = 0 from Subtype.ext h2P, map_zero]
          have hval := congrArg (fun z : ℤ_[2] ↦ (z : ℚ_[2])) he2_2P
          simp only [nsmul_eq_mul, Nat.cast_ofNat, PadicInt.coe_mul, PadicInt.coe_zero, mul_eq_zero] at hval
          have hP0 : (⟨P, hP_mem⟩ : e2Q2 d hd) = 0 :=
            e₂.injective (by rw [map_zero]; exact Subtype.ext (hval.resolve_left (by norm_num)))
          simpa using congrArg Subtype.val hP0
        | succ N' =>
          rw [show (2 ^ (N' + 1) : ℕ) • P = (2 ^ N' : ℕ) • ((2 : ℕ) • P) by rw [← mul_nsmul]; ring_nf,
            show (2 : ℕ) • P = 0 from h2P, nsmul_zero]
      apply e_pow.injective; rw [map_zero]; ext1
      simpa [ψ, φ] using show e₂ ⟨(2 ^ N : ℕ) • P, hN P⟩ = 0 by
        rw [show (⟨(2 ^ N : ℕ) • P, hN P⟩ : e2Q2 d hd) = 0 from Subtype.ext h2NP, map_zero]
  obtain ⟨P₀, hP₀_eq⟩ := hψ_surj 1
  let Z : AddSubgroup (cmCurve.twistCurve d).toAffine.Point := (AddSubgroup.zmultiples P₀).topologicalClosure
  have hP₀_Z : P₀ ∈ Z := AddSubgroup.le_topologicalClosure _ (AddSubgroup.mem_zmultiples P₀)
  have hZ_closed : IsClosed (Z : Set (cmCurve.twistCurve d).toAffine.Point) :=
    AddSubgroup.isClosed_topologicalClosure (AddSubgroup.zmultiples P₀)
  have : CompactSpace Z := isCompact_iff_compactSpace.mp hZ_closed.isCompact
  let ψZ : Z →+ ℤ_[2] := ψ.comp Z.subtype
  have hψZ_cont : Continuous ψZ := hψ_cont.comp continuous_subtype_val
  have hψZ_surj : Function.Surjective ψZ := fun y ↦ by
    have hdense_Z : Dense (Set.range (fun n : ℤ ↦ n • (1 : ℤ_[2]))) :=
      (dense_range_zsmul_padicInt_iff (1 : ℤ_[2])).mpr isUnit_one
    have hsub_range : Set.range (fun n : ℤ ↦ n • (1 : ℤ_[2])) ⊆ ψZ '' Set.univ := by
      rintro _ ⟨n, rfl⟩
      refine ⟨⟨n • P₀, AddSubgroup.le_topologicalClosure _ (AddSubgroup.mem_zmultiples_iff.mpr ⟨n, rfl⟩)⟩,
        Set.mem_univ _, by change ψ (n • P₀) = _; rw [map_zsmul, hP₀_eq]⟩
    have huniv : Set.univ ⊆ ψZ '' Set.univ :=
      hdense_Z.closure_eq ▸ closure_minimal hsub_range (isCompact_univ.image hψZ_cont).isClosed
    obtain ⟨x, _, rfl⟩ := huniv (Set.mem_univ y); exact ⟨x, rfl⟩
  have hψZ_inj : Function.Injective ψZ := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨T, hTZ⟩ hψT
    have hT_U : ∀ j : ℕ, ∃ R : e2Q2 d hd, e₂ R ∈ padicIntPowSubgroup 2 j ∧ R.1 = T := fun j ↦ by
      let Uj_set : Set (cmCurve.twistCurve d).toAffine.Point :=
        (fun z : ℤ_[2] ↦ (e₂.symm z).1) '' (padicIntPowSubgroup 2 j : Set ℤ_[2])
      have hUj_closed : IsClosed Uj_set :=
        ((isClosed_of_isOpen_addSubgroup (isOpen_padicInt_pow_dvd (p := 2) j)).isCompact.image
          (continuous_subtype_val.comp e₂.symm.continuous)).isClosed
      let Wj : Set (cmCurve.twistCurve d).toAffine.Point := ψ ⁻¹' (padicIntPowSubgroup 2 (N + j) : Set ℤ_[2])
      have hWj_open : IsOpen Wj := (isOpen_padicInt_pow_dvd (p := 2) (N + j)).preimage hψ_cont
      have hT_Wj : T ∈ Wj := by
        change ψ T ∈ padicIntPowSubgroup 2 (N + j)
        rw [show ψ T = ψZ ⟨T, hTZ⟩ from rfl, hψT]; exact (padicIntPowSubgroup 2 (N + j)).zero_mem
      have hT_cl : T ∈ closure ((AddSubgroup.zmultiples P₀ : Set _) ∩ Wj) := mem_closure_iff.mpr fun O hO hTO ↦ by
        obtain ⟨x, ⟨hxO, hxW⟩, hxM⟩ := mem_closure_iff.mp hTZ (O ∩ Wj) (hO.inter hWj_open) ⟨hTO, hT_Wj⟩
        exact ⟨x, hxO, hxM, hxW⟩
      have hsub_Uj : (AddSubgroup.zmultiples P₀ : Set _) ∩ Wj ⊆ Uj_set := by
        rintro _ ⟨⟨n, rfl⟩, hxW⟩
        change ψ (n • P₀) ∈ padicIntPowSubgroup 2 (N + j) at hxW
        rw [map_zsmul, hP₀_eq, zsmul_eq_mul, mul_one] at hxW
        obtain ⟨m, rfl⟩ := (PadicInt.pow_p_dvd_int_iff (N + j) n).mp hxW
        let R₀ : e2Q2 d hd := m • ⟨(2 ^ N : ℕ) • P₀, hN P₀⟩
        let R : e2Q2 d hd := (2 ^ j : ℕ) • R₀
        have heR : e₂ R ∈ padicIntPowSubgroup 2 j := by
          rw [show R = (2 ^ j : ℕ) • R₀ from rfl, map_nsmul, nsmul_eq_mul]
          exact ⟨e₂ R₀, by push_cast; ring⟩
        have hm_eq : ((2 : ℤ) ^ (N + j) * m) • P₀ = (2 ^ j : ℕ) • (m • ((2 ^ N : ℕ) • P₀)) := by
          simp_rw [← natCast_zsmul (G := (cmCurve.twistCurve d).toAffine.Point), ← mul_zsmul]
          congr 1; push_cast; ring
        exact ⟨e₂ R, heR, by dsimp only; rw [e₂.symm_apply_apply]; exact hm_eq.symm⟩
      rcases closure_minimal hsub_Uj hUj_closed hT_cl with ⟨z, hz, hzx⟩
      exact ⟨e₂.symm z, by simpa using hz, hzx⟩
    obtain ⟨R₀, _, hR₀⟩ := hT_U 0
    have hz0 : e₂ R₀ = 0 := by
      by_contra hne
      have hle := (padicInt_dvd_iff_norm_le ((e₂ R₀).valuation + 1) (e₂ R₀)).mp (by
        obtain ⟨Rj, hRj_mem, hRj_eq⟩ := hT_U ((e₂ R₀).valuation + 1)
        exact (Subtype.ext (hRj_eq.trans hR₀.symm) : Rj = R₀) ▸ hRj_mem)
      rw [padicInt_norm_eq_zpow_neg_valuation hne, show ((2 : ℕ) : ℝ) = (2 : ℝ) by norm_num,
        zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)] at hle
      omega
    apply Subtype.ext; change T = 0
    rw [← hR₀, show R₀ = 0 from e₂.injective (hz0.trans (map_zero e₂).symm)]; rfl
  let ψZ_equiv := AddEquiv.ofBijective ψZ ⟨hψZ_inj, hψZ_surj⟩
  have hcont_ψZ : Continuous ψZ_equiv := hψZ_cont
  have eZ : Z ≃ₜ+ ℤ_[2] :=
    { toAddEquiv := ψZ_equiv
      continuous_toFun := hcont_ψZ
      continuous_invFun := hcont_ψZ.homeoOfEquivCompactToT2.symm.continuous }
  have hT_closed : IsClosed (torsionSubgroup (cmCurve.twistCurve d) 2 :
      Set (cmCurve.twistCurve d).toAffine.Point) := isClosed_singleton.preimage (continuous_nsmul 2)
  have : CompactSpace (torsionSubgroup (cmCurve.twistCurve d) 2) :=
    isCompact_iff_compactSpace.mp hT_closed.isCompact
  let splitHom : Z × torsionSubgroup (cmCurve.twistCurve d) 2 →+ (cmCurve.twistCurve d).toAffine.Point :=
    { toFun := fun ⟨R, T⟩ ↦ (R : (cmCurve.twistCurve d).toAffine.Point) + T
      map_zero' := by simp
      map_add' := fun ⟨_, _⟩ ⟨_, _⟩ ↦ by simp; abel }
  have hcont_split : Continuous splitHom :=
    (continuous_subtype_val.comp continuous_fst).add (continuous_subtype_val.comp continuous_snd)
  have hinj : Function.Injective splitHom := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨R, T⟩ hRT
    have hRT0 : (R : (cmCurve.twistCurve d).toAffine.Point) + T = 0 := hRT
    have hR0 : R = 0 := hψZ_inj (((hψ_ker R.1).mpr
      (eq_neg_of_add_eq_zero_left hRT0 ▸ (torsionSubgroup (cmCurve.twistCurve d) 2).neg_mem T.2)).trans
      (map_zero ψZ).symm)
    exact Prod.ext hR0 (Subtype.ext (by simpa [hR0] using hRT0))
  have hsurj : Function.Surjective splitHom := fun P ↦ by
    obtain ⟨R, hR⟩ := hψZ_surj (ψ P)
    exact ⟨(R, ⟨P - R, by rw [← hψ_ker, map_sub, show ψ R.1 = ψZ R from rfl, hR, sub_self]⟩),
      by change (R : (cmCurve.twistCurve d).toAffine.Point) + (P - R) = P; abel⟩
  let equiv_add := AddEquiv.ofBijective splitHom ⟨hinj, hsurj⟩
  have hcont_eq : Continuous equiv_add := hcont_split
  obtain ⟨eSplit, heSplit_symm⟩ :
      ∃ e : (cmCurve.twistCurve d).toAffine.Point ≃ₜ+ Z × torsionSubgroup (cmCurve.twistCurve d) 2,
        ∀ (R : Z) (T : torsionSubgroup (cmCurve.twistCurve d) 2),
          e.symm (R, T) = (R : (cmCurve.twistCurve d).toAffine.Point) + T :=
    ⟨({ toAddEquiv := equiv_add
        continuous_toFun := hcont_eq
        continuous_invFun := hcont_eq.homeoOfEquivCompactToT2.symm.continuous } :
      Z × torsionSubgroup (cmCurve.twistCurve d) 2 ≃ₜ+ (cmCurve.twistCurve d).toAffine.Point).symm,
      fun _ _ ↦ rfl⟩
  have hZ_open : IsOpen (Z : Set (cmCurve.twistCurve d).toAffine.Point) := by
    let f : torsionSubgroup (cmCurve.twistCurve d) 2 →
        ({none, some 0, some d, some (-d)} : Finset (Option ℚ_[2])) := fun T ↦
      ⟨match T.1 with | .zero => none | .some x _ _ => some x, by
        rcases (cmCurve_twist_twoTorsion_iff (by norm_num) hd T.1).mp T.2 with h | h | h | h <;> simp [h]⟩
    have hf_inj : Function.Injective f := fun T₁ T₂ hT ↦ Subtype.ext <| by
      have h12 := congrArg Subtype.val hT
      rcases h1 : T₁.1 with _ | ⟨x₁, y₁, h₁⟩ <;> rcases h2 : T₂.1 with _ | ⟨x₂, y₂, h₂⟩ <;>
        simp [f, h1, h2] at h12
      · rfl
      · obtain rfl : x₁ = x₂ := h12
        obtain rfl : y₁ = 0 := twoTorsion_some_eq (by norm_num) cmCurve d h₁ (h1 ▸ T₁.2)
        obtain rfl : y₂ = 0 := twoTorsion_some_eq (by norm_num) cmCurve d h₂ (h2 ▸ T₂.2)
        rfl
    have : Finite (torsionSubgroup (cmCurve.twistCurve d) 2) := Finite.of_injective f hf_inj
    have hT_zero_open : IsOpen ({(0 : torsionSubgroup (cmCurve.twistCurve d) 2)} :
        Set (torsionSubgroup (cmCurve.twistCurve d) 2)) :=
      isClosed_compl_iff.mp (Set.Finite.isClosed (Set.finite_univ.subset (Set.subset_univ _)))
    have hZ_pre : (Z : Set (cmCurve.twistCurve d).toAffine.Point) =
        (fun P ↦ (eSplit P).2) ⁻¹' {(0 : torsionSubgroup (cmCurve.twistCurve d) 2)} := by
      ext P; constructor
      · intro hP
        have h_eq : eSplit P = (⟨P, hP⟩, 0) :=
          eSplit.symm.injective (by rw [eSplit.symm_apply_apply, heSplit_symm, ZeroMemClass.coe_zero, add_zero])
        simp [h_eq]
      · intro hP
        have hP_val : P = ((eSplit P).1 : (cmCurve.twistCurve d).toAffine.Point) + (eSplit P).2 := by
          rw [← heSplit_symm, Prod.mk.eta, eSplit.symm_apply_apply]
        rw [Set.mem_preimage, Set.mem_singleton_iff] at hP
        rw [hP, ZeroMemClass.coe_zero, add_zero] at hP_val
        exact hP_val ▸ (eSplit P).1.2
    rw [hZ_pre]; exact hT_zero_open.preimage (continuous_snd.comp eSplit.continuous)
  let U : AddSubgroup (cmCurve.twistCurve d).toAffine.Point := Z ⊓ e2Q2 d hd
  have hUZ : U ≤ Z := inf_le_left
  have hU_open : IsOpen (U : Set (cmCurve.twistCurve d).toAffine.Point) := hZ_open.inter (isOpen_e2Q2 d hd)
  let H : AddSubgroup ℤ_[2] := AddSubgroup.map eZ.toAddMonoidHom (U.comap Z.subtype)
  have hH_open : IsOpen (H : Set ℤ_[2]) := by
    have hpre : (H : Set ℤ_[2]) = eZ.symm ⁻¹' (U.comap Z.subtype : Set Z) := by
      ext z
      exact ⟨fun ⟨x, hx, hxz⟩ ↦ by
          change eZ.symm z ∈ (U.comap Z.subtype : Set Z)
          rw [← hxz]; change eZ.symm (eZ x) ∈ _; rw [eZ.symm_apply_apply]; exact hx,
        fun hz ↦ ⟨eZ.symm z, hz, eZ.apply_symm_apply z⟩⟩
    rw [hpre]; exact (hU_open.preimage continuous_subtype_val).preimage eZ.symm.continuous
  have hH_ne : H ≠ ⊥ := fun hbot ↦ by
    let Q := (2 ^ N : ℕ) • P₀
    have hQ_Z : Q ∈ Z := Z.nsmul_mem hP₀_Z (2 ^ N)
    have hmem : eZ ⟨Q, hQ_Z⟩ ∈ (⊥ : AddSubgroup ℤ_[2]) := hbot ▸ ⟨⟨Q, hQ_Z⟩, ⟨hQ_Z, hN P₀⟩, rfl⟩
    have hQ0 : Q = 0 := congrArg Subtype.val (eZ.injective ((AddSubgroup.mem_bot.mp hmem).trans (map_zero eZ).symm))
    have hψQ : ψ Q = ((2 ^ N : ℕ) : ℤ_[2]) := by dsimp [Q]; rw [map_nsmul, hP₀_eq, nsmul_eq_mul, mul_one]
    rw [hQ0, map_zero] at hψQ
    exact pow_ne_zero N (by norm_num : (2 : ℤ_[2]) ≠ 0) (by simpa using hψQ.symm)
  obtain ⟨m, hm⟩ := padicInt_closed_addSubgroup_eq_pow H (isClosed_of_isOpen_addSubgroup hH_open) hH_ne
  have hH_eq_pow : H = padicIntPowSubgroup 2 m := by ext z; exact Set.ext_iff.mp hm z
  have : CompactSpace U := isCompact_iff_compactSpace.mp (isClosed_of_isOpen_addSubgroup hU_open).isCompact
  let φU : U →+ padicIntPowSubgroup 2 m :=
    { toFun := fun x ↦ ⟨eZ ⟨x.1, hUZ x.2⟩, hH_eq_pow ▸ ⟨⟨x.1, hUZ x.2⟩, x.2, rfl⟩⟩
      map_zero' := Subtype.ext (map_zero eZ)
      map_add' := fun x y ↦ Subtype.ext (map_add eZ ⟨x.1, hUZ x.2⟩ ⟨y.1, hUZ y.2⟩) }
  have hφU_cont : Continuous φU :=
    Continuous.subtype_mk (eZ.continuous.comp (Continuous.subtype_mk continuous_subtype_val _)) _
  have hφU_inj : Function.Injective φU := fun x y h ↦
    Subtype.ext (congrArg (fun z : Z ↦ (z : (cmCurve.twistCurve d).toAffine.Point))
      (eZ.injective (congrArg Subtype.val h)))
  have hφU_surj : Function.Surjective φU := fun y ↦ by
    have hyH : y.1 ∈ H := by rw [hH_eq_pow]; exact y.2
    obtain ⟨x, hx, hxy⟩ := hyH
    exact ⟨⟨x.1, hx⟩, Subtype.ext hxy⟩
  let e_φU := AddEquiv.ofBijective φU ⟨hφU_inj, hφU_surj⟩
  have hφU_cont' : Continuous e_φU := hφU_cont
  have eU_pow : U ≃ₜ+ padicIntPowSubgroup 2 m :=
    { toAddEquiv := e_φU
      continuous_toFun := hφU_cont'
      continuous_invFun := hφU_cont'.homeoOfEquivCompactToT2.symm.continuous }
  have hspan : Z ⊔ torsionSubgroup (cmCurve.twistCurve d) 2 = ⊤ := eq_top_iff.mpr fun P _ ↦ by
    obtain ⟨R, hR⟩ := hψZ_surj (ψ P)
    have hT : P - R ∈ torsionSubgroup (cmCurve.twistCurve d) 2 := by
      rw [← hψ_ker, map_sub, show ψ R.1 = ψZ R from rfl, hR, sub_self]
    rw [show P = (R : (cmCurve.twistCurve d).toAffine.Point) + (P - R) by abel]
    exact AddSubgroup.add_mem _ (AddSubgroup.mem_sup_left R.2) (AddSubgroup.mem_sup_right hT)
  exact ⟨Z, U, P₀, hP₀_Z, hUZ, hZ_closed, hU_open, ⟨eU_pow.trans (mulPowContinuousAddEquiv (p := 2) m).symm⟩,
    rfl, hspan, ⟨eSplit.trans (prodContinuousAddEquiv eZ (ContinuousAddEquiv.refl _))⟩⟩

/-- Structure of `(cmCurve.twistCurve d)(ℚ_2)` for ANY `d : ℚ_[2]` with `d ≠ 0`:
`(cmCurve.twistCurve d).toAffine.Point ≃ₜ+ ℤ_[2] × (cmCurve.twistCurve d).toAffine.Point[2]`. -/
noncomputable def cmCurveQ2Structure :
    (cmCurve.twistCurve d).toAffine.Point ≃ₜ+ ℤ_[2] × torsionSubgroup (cmCurve.twistCurve d) 2 :=
  Classical.choice (by obtain ⟨_, _, _, _, _, _, _, _, _, _, h⟩ := cmCurve_q2_split_exists d hd; exact h)

end Q2CMStructure

end Q2CM

/-! ### Section 4: Lemma 2.4 (Approximation by rational twists) -/

section Lemma24

lemma homeomorph_dense_image {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (S : Set X) : Dense (e '' S) ↔ Dense S := by
  constructor
  · intro h y
    have hy := h (e y)
    rw [← e.image_closure] at hy
    obtain ⟨x, hx, hxy⟩ := hy
    exact e.injective hxy ▸ hx
  · intro h y
    rw [← e.apply_symm_apply y, ← e.image_closure]
    exact ⟨e.symm y, h (e.symm y), rfl⟩

private lemma twist_baseChange_some (E : EllipticModelℤ) {p : ℕ} [Fact p.Prime]
    {d : ℚ_[p]} {D : ℚ} (hD : (D : ℚ_[p]) ≠ 0) {u : ℚ_[p]} (hu : u ≠ 0)
    (hd_eq : d = u ^ 2 * (D : ℚ_[p])) {x y : ℚ}
    (hns : (E.twistCurve D).toAffine.Nonsingular x y) :
    ∃ hns' : (E.twistCurve d).toAffine.Nonsingular (u ^ 2 * (x : ℚ_[p])) (u ^ 3 * (y : ℚ_[p])),
      twistPointContinuousAddEquiv E hD hd_eq hu
        (pointContinuousAddEquivOfEq (twistCurve_baseChange_field_eq E ℚ ℚ_[p] D)
          (Point.baseChange ℚ ℚ_[p] (Point.some x y hns))) =
        Point.some (u ^ 2 * (x : ℚ_[p])) (u ^ 3 * (y : ℚ_[p])) hns' := by
  have h_base := twistCurve_baseChange_field_eq E ℚ ℚ_[p] D
  obtain ⟨h1', h1⟩ : ∃ h1', (Point.baseChange ℚ ℚ_[p] (W' := (E.twistCurve D).toAffine)) (.some x y hns) =
      Point.some (algebraMap ℚ ℚ_[p] x) (algebraMap ℚ ℚ_[p] y) h1' :=
    ⟨_, Point.map_some (W' := (E.twistCurve D).toAffine) (Algebra.ofId ℚ ℚ_[p]) hns⟩
  have h1_ns : (E.twistCurve (D : ℚ_[p])).toAffine.Nonsingular (x : ℚ_[p]) (y : ℚ_[p]) :=
    h_base ▸ by simpa [eq_ratCast] using h1'
  have h1_tw : pointContinuousAddEquivOfEq h_base (Point.baseChange ℚ ℚ_[p] (.some x y hns)) =
      Point.some (x : ℚ_[p]) (y : ℚ_[p]) h1_ns := by
    change (pointAddEquivOfEq h_base) (Point.baseChange ℚ ℚ_[p] (.some x y hns)) = _
    rw [h1, pointAddEquivOfEq_some]; simp [eq_ratCast]
  obtain ⟨h2', h2⟩ := twistPointAddEquiv_some E hD hd_eq hu h1_ns
  exact ⟨h2', by
    rw [h1_tw, show (twistPointContinuousAddEquiv E hD hd_eq hu : _ → _) =
      twistPointAddEquiv E hD hd_eq hu from rfl, h2]⟩

section Lemma24Main

variable (E : EllipticModelℤ) {p : ℕ} [Fact p.Prime] {d : ℚ_[p]} (hd : d ≠ 0)
  (Z U : AddSubgroup (E.twistCurve d).toAffine.Point)
  (hUZ : U ≤ Z) (hZ_closed : IsClosed (Z : Set (E.twistCurve d).toAffine.Point))
  (hU_open : IsOpen (U : Set (E.twistCurve d).toAffine.Point))
  (eU : U ≃ₜ+ ℤ_[p]) {P₀ : (E.twistCurve d).toAffine.Point} (hP₀ : P₀ ∈ Z)
  (hgen : (AddSubgroup.zmultiples P₀).topologicalClosure = Z)
include hd hUZ hZ_closed hU_open eU hP₀ hgen

/-- **Lemma 2.4**: Given closed and open subgroups `U ≤ Z ⊆ E_d(ℚ_p)` with `eU : U ≃ₜ+ ℤ_[p]`
and a topological generator `P₀ ∈ Z` (`(zmultiples P₀).topologicalClosure = Z`), there exist
`D ∈ ℚˣ`, `u ∈ ℚ_pˣ` with `d = u² D`, and `Q₀ ∈ E_D(ℚ)` whose image in `E_d(ℚ_p)` also
topologically generates `Z`. -/
theorem lemma_2_4 :
    ∃ (D : ℚ) (hD : D ≠ 0) (u : ℚ_[p]) (hu : u ≠ 0) (hd_eq : d = u ^ 2 * (D : ℚ_[p]))
      (Q₀ : (E.twistCurve D).toAffine.Point),
      (AddSubgroup.zmultiples (twistPointContinuousAddEquiv E (by exact_mod_cast hD) hd_eq hu
        (pointContinuousAddEquivOfEq (twistCurve_baseChange_field_eq E ℚ ℚ_[p] D)
          (Point.baseChange ℚ ℚ_[p] Q₀)))).topologicalClosure = Z := by
  have : (E.twistCurve d).IsElliptic := E.isElliptic_twist_of_charZero hd
  have hZ_inf : (Z : Set (E.twistCurve d).toAffine.Point).Infinite := by
    have : Infinite ℤ_[p] := Infinite.of_injective (Nat.cast : ℕ → ℤ_[p]) Nat.cast_injective
    have : Infinite U := (Equiv.infinite_iff eU.toEquiv).mpr inferInstance
    exact (Set.infinite_coe_iff.mp inferInstance).mono (fun _ hx ↦ hUZ hx)
  have h2P₀_ne : (2 : ℕ) • P₀ ≠ 0 := by
    intro h2
    have hsub : (AddSubgroup.zmultiples P₀ : Set (E.twistCurve d).toAffine.Point) ⊆ {0, P₀} := by
      rintro _ ⟨n, rfl⟩
      have heven : ∀ k : ℤ, (2 * k) • P₀ = 0 := fun k ↦ by
        rw [mul_comm 2 k, mul_zsmul, show (2 : ℤ) • P₀ = (2 : ℕ) • P₀ from rfl, h2, zsmul_zero]
      rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · left; rw [← two_mul]; exact heven k
      · right; change (2 * k + 1) • P₀ ∈ ({P₀} : Set _); rw [add_zsmul, one_zsmul, heven k, zero_add]; rfl
    have hfin := (Set.Finite.insert 0 (Set.finite_singleton P₀)).subset hsub
    exact hZ_inf (by
      rw [← hgen]
      change (closure (AddSubgroup.zmultiples P₀ : Set (E.twistCurve d).toAffine.Point)).Finite
      rw [hfin.isClosed.closure_eq]
      exact hfin)
  cases hP₀_eq : P₀ with
  | zero => exact absurd (by rw [hP₀_eq]; exact nsmul_zero 2) h2P₀_ne
  | some X₀ Y₀ hns₀ =>
    have hY₀_ne : Y₀ ≠ 0 := fun hY0 ↦ h2P₀_ne <| by
      rw [hP₀_eq, two_nsmul, Point.some_add_self_eq_zero_iff hns₀]
      simp [EllipticModelℤ.twistCurve, WeierstrassCurve.Affine.polynomialY, Polynomial.evalEval, hY0]
    let O : Set (E.twistCurve d).toAffine.Point := {P | P - P₀ ∈ smulPrimeSubgroup p U}
    have hO_open : IsOpen O :=
      (isClopen_smulPrimeSubgroup U hU_open eU).isOpen.preimage (continuous_id.sub continuous_const)
    have hP₀_O : P₀ ∈ O := by change P₀ - P₀ ∈ smulPrimeSubgroup p U; simp [(smulPrimeSubgroup p U).zero_mem]
    obtain ⟨V, hV_open, hV_pre⟩ := isOpen_induced_iff.mp hO_open
    let f_proj : ℚ_[p] × ℚ_[p] → Projectivization ℚ_[p] (Fin 3 → ℚ_[p]) := fun q ↦
      Projectivization.mk ℚ_[p] ![q.1, q.2, 1] (fun h ↦ by simpa using congrFun h 2)
    have hf_vec_cont : Continuous (fun q : ℚ_[p] × ℚ_[p] ↦ (![q.1, q.2, 1] : Fin 3 → ℚ_[p])) :=
      continuous_pi fun i ↦ by fin_cases i <;> [exact continuous_fst; exact continuous_snd; exact continuous_const]
    have hX₀Y₀_mem : (X₀, Y₀) ∈ f_proj ⁻¹' V := by
      have hfp : f_proj (X₀, Y₀) = pointToProj (E.twistCurve d) P₀ := by rw [hP₀_eq]; rfl
      change f_proj (X₀, Y₀) ∈ V; rw [hfp, ← Set.mem_preimage, hV_pre]; exact hP₀_O
    have hf_proj_cont : Continuous f_proj := Projectivization.continuous_mk hf_vec_cont _
    obtain ⟨δ₁, hδ₁_pos, hball_δ₁⟩ := Metric.isOpen_iff.mp (hV_open.preimage hf_proj_cont)
      (X₀, Y₀) hX₀Y₀_mem
    let x₀ : ℚ_[p] := X₀ / d
    let y₀ : ℚ_[p] := Y₀ / d ^ 2
    have hy₀_ne : y₀ ≠ 0 := div_ne_zero hY₀_ne (pow_ne_zero 2 hd)
    have hd_rel : (x₀ ^ 3 + (E.a : ℚ_[p]) * x₀ + (E.b : ℚ_[p])) / y₀ ^ 2 = d := by
      have hcurve := twistCurve_eq_iff hns₀
      dsimp [x₀, y₀]
      rw [show ((X₀ / d) ^ 3 + (E.a : ℚ_[p]) * (X₀ / d) + (E.b : ℚ_[p])) / (Y₀ / d ^ 2) ^ 2 =
          d * ((X₀ ^ 3 + (E.a : ℚ_[p]) * d ^ 2 * X₀ + (E.b : ℚ_[p]) * d ^ 3) / Y₀ ^ 2) by
        field_simp [hd, hY₀_ne], ← hcurve, div_self (pow_ne_zero 2 hY₀_ne), mul_one]
    let gD : ℚ_[p] × ℚ_[p] → ℚ_[p] := fun q ↦ (q.1 ^ 3 + (E.a : ℚ_[p]) * q.1 + (E.b : ℚ_[p])) / q.2 ^ 2
    have hgD_cont : ContinuousAt gD (x₀, y₀) :=
      (((continuousAt_fst.pow 3).add (continuousAt_const.mul continuousAt_fst)).add continuousAt_const).div
        (continuousAt_snd.pow 2) (pow_ne_zero 2 hy₀_ne)
    have hgr_cont : ContinuousAt (fun q ↦ d / gD q) (x₀, y₀) :=
      continuousAt_const.div hgD_cont (show gD (x₀, y₀) ≠ 0 by rw [show gD (x₀, y₀) = d from hd_rel]; exact hd)
    have h2_norm_pos : (0 : ℝ) < ‖(2 : ℚ_[p])‖ := norm_pos_iff.mpr (by norm_num)
    let ε_u : ℝ := δ₁ / (2 * (‖d‖ ^ 2 + 1) * (‖y₀‖ + 1))
    let ε_y : ℝ := δ₁ / (2 * (‖d‖ ^ 2 + 1))
    have hε_u_pos : 0 < ε_u := by positivity
    have hε_y_pos : 0 < ε_y := by positivity
    have hev1 : ∀ᶠ q : ℚ_[p] × ℚ_[p] in nhds (x₀, y₀), q.2 ≠ 0 :=
      (isOpen_ne.preimage continuous_snd).mem_nhds hy₀_ne
    have hgD0 : gD (x₀, y₀) = d := hd_rel
    have hev2 : ∀ᶠ q : ℚ_[p] × ℚ_[p] in nhds (x₀, y₀), gD q ≠ 0 :=
      hgD_cont.tendsto.eventually (isOpen_ne.mem_nhds (hgD0 ▸ hd))
    have hgr0 : d / gD (x₀, y₀) = 1 := by rw [hgD0, div_self hd]
    have hev3 : ∀ᶠ q : ℚ_[p] × ℚ_[p] in nhds (x₀, y₀),
        d / gD q ∈ Metric.ball (1 : ℚ_[p]) (min (‖(2 : ℚ_[p])‖ ^ 2) (‖(2 : ℚ_[p])‖ * ε_u)) :=
      hgr_cont.tendsto.eventually (Metric.isOpen_ball.mem_nhds
        (by rw [hgr0]; exact Metric.mem_ball_self (lt_min (sq_pos_of_pos h2_norm_pos) (mul_pos h2_norm_pos hε_u_pos))))
    have hev4 : ∀ᶠ q : ℚ_[p] × ℚ_[p] in nhds (x₀, y₀), d * q.1 ∈ Metric.ball X₀ δ₁ :=
      (continuousAt_const.mul continuousAt_fst).tendsto.eventually (Metric.isOpen_ball.mem_nhds
        (by
          change d * x₀ ∈ Metric.ball X₀ δ₁
          rw [show d * x₀ = X₀ by dsimp [x₀]; exact mul_div_cancel₀ _ hd]
          exact Metric.mem_ball_self hδ₁_pos))
    have hev5 : ∀ᶠ q : ℚ_[p] × ℚ_[p] in nhds (x₀, y₀), q.2 ∈ Metric.ball y₀ ε_y :=
      continuousAt_snd.eventually (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε_y_pos))
    have hev_all := hev1.and (hev2.and (hev3.and (hev4.and hev5)))
    obtain ⟨t, ht_sub, ht_open, ht_mem⟩ := mem_nhds_iff.mp hev_all
    obtain ⟨⟨x_r, y_r⟩, hxy_in⟩ :=
      ((Padic.denseRange_ratCast p).prodMap (Padic.denseRange_ratCast p)).exists_mem_open ht_open ⟨(x₀, y₀), ht_mem⟩
    obtain ⟨hy_q_ne, hgD_q_ne, hratio_lt, hdx_lt, hdy_lt⟩ := ht_sub hxy_in
    have hy_r_ne : y_r ≠ 0 := fun h0 ↦ hy_q_ne (by simp [h0])
    let D : ℚ := (x_r ^ 3 + (E.a : ℚ) * x_r + (E.b : ℚ)) / y_r ^ 2
    have hD_cast : (D : ℚ_[p]) = gD ((x_r : ℚ_[p]), (y_r : ℚ_[p])) := by dsimp [D, gD]; push_cast; rfl
    have hD_p_ne : (D : ℚ_[p]) ≠ 0 := hD_cast ▸ hgD_q_ne
    have hD_ne : D ≠ 0 := fun h0 ↦ hD_p_ne (by simp [h0])
    have hratio_le1 : ‖d / (D : ℚ_[p])‖ ≤ 1 := by
      have h1 : ‖d / (D : ℚ_[p]) - 1‖ < ‖(2 : ℚ_[p])‖ ^ 2 :=
        hD_cast ▸ (lt_of_lt_of_le hratio_lt (min_le_left _ _))
      have hlt1 : ‖d / (D : ℚ_[p]) - 1‖ < 1 :=
        lt_of_lt_of_le h1 (pow_le_one₀ (norm_nonneg _) (by simpa using padic_norm_intCast_le_one (p := p) 2))
      rw [show d / (D : ℚ_[p]) = 1 + (d / (D : ℚ_[p]) - 1) by ring]
      exact norm_add_le_one (by norm_num) hlt1.le
    let r_int : ℤ_[p] := ⟨d / (D : ℚ_[p]), hratio_le1⟩
    let F_hensel : Polynomial ℤ_[p] := Polynomial.X ^ 2 - Polynomial.C r_int
    have hderiv : Polynomial.aeval (1 : ℤ_[p]) (Polynomial.derivative F_hensel) = (2 : ℤ_[p]) := by
      simp [F_hensel]; norm_num
    have hhensel_cond : ‖Polynomial.aeval (1 : ℤ_[p]) F_hensel‖ <
        ‖Polynomial.aeval (1 : ℤ_[p]) (Polynomial.derivative F_hensel)‖ ^ 2 := by
      change ‖((Polynomial.aeval (1 : ℤ_[p]) F_hensel : ℤ_[p]) : ℚ_[p])‖ <
        ‖((Polynomial.aeval (1 : ℤ_[p]) (Polynomial.derivative F_hensel) : ℤ_[p]) : ℚ_[p])‖ ^ 2
      rw [show Polynomial.aeval (1 : ℤ_[p]) F_hensel = 1 - r_int by simp [F_hensel], hderiv]
      have hsub_val : ((1 - r_int : ℤ_[p]) : ℚ_[p]) = -(d / (D : ℚ_[p]) - 1) := by
        push_cast; change 1 - d / (D : ℚ_[p]) = -(d / (D : ℚ_[p]) - 1); ring
      rw [hsub_val, norm_neg, show ((2 : ℤ_[p]) : ℚ_[p]) = (2 : ℚ_[p]) by rfl]
      exact hD_cast ▸ (lt_of_lt_of_le hratio_lt (min_le_left _ _))
    obtain ⟨u_int, hu_root, hu_near, _⟩ := hensels_lemma hhensel_cond
    let u : ℚ_[p] := (u_int : ℚ_[p])
    have hu_sq : u ^ 2 = d / (D : ℚ_[p]) := by
      have hr0 := congrArg (fun z : ℤ_[p] ↦ (z : ℚ_[p])) hu_root
      simpa [F_hensel, sub_eq_zero] using hr0
    have hd_eq : d = u ^ 2 * (D : ℚ_[p]) := by rw [hu_sq, div_mul_cancel₀ _ hD_p_ne]
    have hu_ne : u ≠ 0 := fun h0 ↦ hd (by rw [hd_eq, h0]; ring)
    have hu_sub_lt_2 : ‖u - 1‖ < ‖(2 : ℚ_[p])‖ := by
      change ‖((u_int - 1 : ℤ_[p]) : ℚ_[p])‖ <
        ‖((Polynomial.eval 1 (Polynomial.derivative F_hensel) : ℤ_[p]) : ℚ_[p])‖ at hu_near
      rwa [show ((Polynomial.eval 1 (Polynomial.derivative F_hensel) : ℤ_[p]) : ℚ_[p]) = (2 : ℚ_[p]) by
        simp [F_hensel]; norm_num] at hu_near
    have hu_norm_eq1 : ‖u‖ = 1 := by
      have hlt1 : ‖u - 1‖ < ‖(1 : ℚ_[p])‖ := by
        simpa using lt_of_lt_of_le hu_sub_lt_2 (by simpa using padic_norm_intCast_le_one (p := p) 2)
      rw [show u = 1 + (u - 1) by ring, norm_add_eq_left_of_lt hlt1, norm_one]
    have hu_plus_1_norm : ‖u + 1‖ = ‖(2 : ℚ_[p])‖ := by
      rw [show u + 1 = 2 + (u - 1) by ring, norm_add_eq_left_of_lt hu_sub_lt_2]
    have hu_sub_lt_eps : ‖u - 1‖ < ε_u := by
      have hprod : ‖u - 1‖ * ‖(2 : ℚ_[p])‖ = ‖d / (D : ℚ_[p]) - 1‖ := by
        rw [← hu_plus_1_norm, ← norm_mul, show (u - 1) * (u + 1) = u ^ 2 - 1 by ring, hu_sq]
      have hlt_mul : ‖u - 1‖ * ‖(2 : ℚ_[p])‖ < ‖(2 : ℚ_[p])‖ * ε_u :=
        hprod ▸ hD_cast ▸ (lt_of_lt_of_le hratio_lt (min_le_right _ _))
      exact lt_of_mul_lt_mul_right (by linarith) h2_norm_pos.le
    have hQ₀_ns : (E.twistCurve D).toAffine.Nonsingular (D * x_r) (D ^ 2 * y_r) := by
      refine ⟨?_, Or.inr ?_⟩
      · simp only [EllipticModelℤ.twistCurve, WeierstrassCurve.Affine.equation_iff]
        have hD_def : D * y_r ^ 2 = x_r ^ 3 + (E.a : ℚ) * x_r + (E.b : ℚ) := by dsimp [D]; field_simp [hy_r_ne]
        rw [show (D ^ 2 * y_r) ^ 2 = D ^ 3 * (D * y_r ^ 2) by ring, hD_def]; ring
      · simp only [EllipticModelℤ.twistCurve, WeierstrassCurve.Affine.polynomialY, Polynomial.evalEval]
        simpa using mul_ne_zero (by norm_num : (2 : ℚ) ≠ 0) (mul_ne_zero (pow_ne_zero 2 hD_ne) hy_r_ne)
    let Q₀ : (E.twistCurve D).toAffine.Point := Point.some (D * x_r) (D ^ 2 * y_r) hQ₀_ns
    obtain ⟨hns_i, hP_img_eq⟩ := twist_baseChange_some E hD_p_ne hu_ne hd_eq hQ₀_ns
    let P_img := twistPointContinuousAddEquiv E hD_p_ne hd_eq hu_ne
      (pointContinuousAddEquivOfEq (twistCurve_baseChange_field_eq E ℚ ℚ_[p] D) (Point.baseChange ℚ ℚ_[p] Q₀))
    let X_img : ℚ_[p] := d * (x_r : ℚ_[p])
    let Y_img : ℚ_[p] := d ^ 2 * (y_r : ℚ_[p]) / u
    have hX_img_eq : X_img = u ^ 2 * ((D * x_r : ℚ) : ℚ_[p]) := by dsimp [X_img]; push_cast; rw [hd_eq]; ring
    have hY_img_eq : Y_img = u ^ 3 * ((D ^ 2 * y_r : ℚ) : ℚ_[p]) := by
      dsimp [Y_img]; push_cast; rw [hd_eq]; field_simp [hu_ne]
    have hP_img_coords : P_img = Point.some X_img Y_img (hX_img_eq ▸ hY_img_eq ▸ hns_i) := by
      refine hP_img_eq.trans ?_; congr 1 <;> [exact hX_img_eq.symm; exact hY_img_eq.symm]
    have hY_img_dist : ‖Y_img - Y₀‖ < δ₁ := by
      have hy0_eq : Y₀ = d ^ 2 * y₀ := (mul_div_cancel₀ _ (pow_ne_zero 2 hd)).symm
      rw [show Y_img - Y₀ = d ^ 2 * (((y_r : ℚ_[p]) - y₀) - y₀ * (u - 1)) / u by
        dsimp [Y_img]; rw [hy0_eq]; field_simp [hu_ne]; ring, norm_div, hu_norm_eq1, div_one, norm_mul, norm_pow]
      have hdy_norm : ‖(y_r : ℚ_[p]) - y₀‖ < ε_y := by
        simpa [dist_eq_norm] using Metric.mem_ball.mp hdy_lt
      have hterm1 : ‖d‖ ^ 2 * ‖(y_r : ℚ_[p]) - y₀‖ < δ₁ := by
        calc ‖d‖ ^ 2 * ‖(y_r : ℚ_[p]) - y₀‖ ≤ (‖d‖ ^ 2 + 1) * ‖(y_r : ℚ_[p]) - y₀‖ := by gcongr; linarith
          _ < (‖d‖ ^ 2 + 1) * ε_y := by gcongr
          _ = δ₁ / 2 := by dsimp [ε_y]; field_simp
          _ < δ₁ := by linarith
      have hterm2 : ‖d‖ ^ 2 * ‖y₀ * (u - 1)‖ < δ₁ := by
        rw [norm_mul]
        calc ‖d‖ ^ 2 * (‖y₀‖ * ‖u - 1‖) ≤ (‖d‖ ^ 2 + 1) * ((‖y₀‖ + 1) * ‖u - 1‖) := by gcongr <;> linarith
          _ < (‖d‖ ^ 2 + 1) * ((‖y₀‖ + 1) * ε_u) := by gcongr
          _ = δ₁ / 2 := by dsimp [ε_u]; field_simp
          _ < δ₁ := by linarith
      have htri : ‖(y_r : ℚ_[p]) - y₀ - y₀ * (u - 1)‖ ≤ max ‖(y_r : ℚ_[p]) - y₀‖ ‖y₀ * (u - 1)‖ := by
        rw [sub_eq_add_neg, ← norm_neg (y₀ * (u - 1))]; exact IsUltrametricDist.norm_add_le_max _ _
      rcases le_max_iff.mp htri with h | h <;> exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left h (sq_nonneg _)) (by assumption)
    have hX_img_dist : dist X_img X₀ < δ₁ := by simpa [X_img] using Metric.mem_ball.mp hdx_lt
    have hY_img_dist' : dist Y_img Y₀ < δ₁ := (dist_eq_norm Y_img Y₀).trans_lt hY_img_dist
    have hxy_ball : (X_img, Y_img) ∈ Metric.ball (X₀, Y₀) δ₁ := by
      rw [Metric.mem_ball, Prod.dist_eq]
      exact max_lt hX_img_dist hY_img_dist'
    have hP_img_O : P_img ∈ O := by
      have hV : f_proj (X_img, Y_img) ∈ V := hball_δ₁ hxy_ball
      have hpt : pointToProj (E.twistCurve d) P_img = f_proj (X_img, Y_img) := by rw [hP_img_coords]; rfl
      rw [← hV_pre, Set.mem_preimage, hpt]; exact hV
    have hP_img_Z : P_img ∈ Z := by
      rcases hP_img_O with ⟨g, hg, hpg⟩
      change (p : ℤ) • g = P_img - P₀ at hpg
      rw [← sub_add_cancel P_img P₀]
      exact Z.add_mem (hUZ (hpg ▸ U.zsmul_mem hg (p : ℤ))) hP₀
    have hdense := dense_zmultiples_of_mem_add_smulPrime hUZ hZ_closed hU_open eU hP₀ hP_img_Z hgen hP_img_O
    refine ⟨D, hD_ne, u, hu_ne, hd_eq, Q₀, ?_⟩
    convert hdense

/-- Density criterion from Lemma 2.4: if in addition to `(Z, U, eU, P₀)`, the subgroup `Z`
together with the image of `(E.twistCurve D)(ℚ)` generates all of `E_d(ℚ_p)` (for every rational
approximation `d = u² D`), then `IsPadicDenseTwist E p D` for the chosen `D`. -/
theorem lemma_2_4_dense
    (hspan : ∀ (D : ℚ) (hD : D ≠ 0) (u : ℚ_[p]) (hu : u ≠ 0) (hd_eq : d = u ^ 2 * (D : ℚ_[p])),
      Z ⊔ AddSubgroup.map
        ((twistPointContinuousAddEquiv E (by exact_mod_cast hD) hd_eq hu).toAddMonoidHom.comp
          ((pointContinuousAddEquivOfEq (twistCurve_baseChange_field_eq E ℚ ℚ_[p] D)).toAddMonoidHom.comp
            (Point.baseChange ℚ ℚ_[p]))) ⊤ = ⊤) :
    ∃ D : ℚ, D ≠ 0 ∧ IsSquare (d / (D : ℚ_[p])) ∧ IsPadicDenseTwist E p D := by
  have : (E.twistCurve d).IsElliptic := E.isElliptic_twist_of_charZero hd
  obtain ⟨D, hD, u, hu, hd_eq, Q₀, hQ₀_gen⟩ :=
    lemma_2_4 E hd Z U hUZ hZ_closed hU_open eU hP₀ hgen
  have hD_p : (D : ℚ_[p]) ≠ 0 := by exact_mod_cast hD
  refine ⟨D, hD, ⟨u, by rw [hd_eq, mul_div_cancel_right₀ _ hD_p, sq]⟩, ?_⟩
  let φ_eq := pointContinuousAddEquivOfEq (twistCurve_baseChange_field_eq E ℚ ℚ_[p] D)
  let φ_tw := twistPointContinuousAddEquiv E hD_p hd_eq hu
  let e_total := φ_eq.trans φ_tw
  have : ((E.twistCurve D) ⁄ ℚ_[p]).IsElliptic :=
    (twistCurve_baseChange_field_eq E ℚ ℚ_[p] D) ▸ E.isElliptic_twist_of_charZero hD_p
  let φHom : (E.twistCurve D).toAffine.Point →+ (E.twistCurve d).toAffine.Point :=
    φ_tw.toAddMonoidHom.comp (φ_eq.toAddMonoidHom.comp
      (Point.baseChange ℚ ℚ_[p] (W' := (E.twistCurve D).toAffine)))
  let H := (φHom.range).topologicalClosure
  have hH_closed := AddSubgroup.isClosed_topologicalClosure φHom.range
  have hZ_le_H : Z ≤ H := by
    rw [← hQ₀_gen]
    refine AddSubgroup.topologicalClosure_minimal _ ?_ hH_closed
    rintro _ ⟨n, rfl⟩
    exact AddSubgroup.le_topologicalClosure _ ⟨n • Q₀, map_zsmul φHom n Q₀⟩
  have hH_top : H = ⊤ := eq_top_iff.mpr <| (hspan D hD u hu hd_eq) ▸ sup_le hZ_le_H (by
    rintro _ ⟨Q, _, rfl⟩; exact AddSubgroup.le_topologicalClosure _ ⟨Q, rfl⟩)
  have hdense_img : Dense (e_total '' Set.range (Point.baseChange ℚ ℚ_[p] (W' := (E.twistCurve D).toAffine))) := by
    rw [show e_total '' Set.range (Point.baseChange ℚ ℚ_[p] (W' := (E.twistCurve D).toAffine)) =
        (φHom.range : Set (E.twistCurve d).toAffine.Point) by
      ext P; exact ⟨by rintro ⟨_, ⟨Q, rfl⟩, rfl⟩; exact ⟨Q, rfl⟩, by rintro ⟨Q, rfl⟩; exact ⟨_, ⟨Q, rfl⟩, rfl⟩⟩,
      dense_iff_closure_eq]
    change (H : Set (E.twistCurve d).toAffine.Point) = Set.univ; rw [hH_top]; rfl
  exact (homeomorph_dense_image e_total.toHomeomorph _).mp hdense_img

end Lemma24Main

end Lemma24

/-! ### Section 5: Proposition 2.5 -/

section Prop25

private lemma dense_zmultiples_in_subgroup {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    {p : ℕ} [Fact p.Prime] {E₀ : AddSubgroup G}
    (e₀ : E₀ ≃ₜ+ ℤ_[p]) {Q : E₀} (hu : IsUnit (e₀ Q)) {K : AddSubgroup G}
    (hK_closed : IsClosed (K : Set G)) (hQK : (Q : G) ∈ K) :
    E₀ ≤ K := by
  have hdense := (dense_range_zsmul_padicInt_iff (e₀ Q)).mpr hu
  have hcl_sub : closure (e₀.symm '' Set.range (fun n : ℤ ↦ n • e₀ Q)) = Set.univ :=
    ((homeomorph_dense_image e₀.symm.toHomeomorph _).mpr hdense).closure_eq
  have himg_sub : (fun z : E₀ ↦ (z : G)) '' (e₀.symm '' Set.range (fun n : ℤ ↦ n • e₀ Q)) ⊆ K := by
    rintro _ ⟨_, ⟨_, ⟨n, rfl⟩, rfl⟩, rfl⟩
    dsimp only
    rw [map_zsmul e₀.symm, e₀.symm_apply_apply, AddSubgroup.coe_zsmul]
    exact K.zsmul_mem hQK n
  intro R hR
  have hcl_val : (⟨R, hR⟩ : E₀) ∈ closure (e₀.symm '' Set.range (fun n : ℤ ↦ n • e₀ Q)) := by
    rw [hcl_sub]; trivial
  exact closure_minimal himg_sub hK_closed (image_closure_subset_closure_image continuous_subtype_val
    (Set.mem_image_of_mem _ hcl_val))

/-- **Proposition 2.5 (rational `2`-torsion case, zero external axioms)**:
If `E` has a nontrivial rational `2`-torsion point over `ℚ` and either `5 ≤ p` with good reduction
or `E = cmCurve` (for ALL primes `p`, including `p = 2, 3, 5, 7`), then every `d` with `v_p(d) = 1`
is square-equivalent to a `ℚ`-rational twist `D` in which `E_D(ℚ)` is dense in `E_D(ℚ_p)`. -/
theorem prop_2_5_of_twoTorsion (E : EllipticModelℤ) {p : ℕ} [Fact p.Prime]
    (h2T : ∃ T : (E.toWeierstrassCurve ℚ).toAffine.Point, T ≠ 0 ∧ (2 : ℕ) • T = 0)
    (hcond : (5 ≤ p ∧ E.HasGoodReductionAt p) ∨ E = cmCurve)
    (d : ℚ_[p]) (hd : d ≠ 0) (hdv : d.valuation = 1) :
    ∃ D : ℚ, D ≠ 0 ∧ IsSquare (d / (D : ℚ_[p])) ∧ IsPadicDenseTwist E p D := by
  by_cases hp2 : p = 2
  · subst hp2
    have hE_cm : E = cmCurve := hcond.resolve_left (by omega)
    subst hE_cm
    obtain ⟨Z, U, P₀, hP₀, hUZ, hZ_closed, hU_open, ⟨eU⟩, hgen, hspan, _⟩ :=
      cmCurve_q2_split_exists d hd
    refine lemma_2_4_dense cmCurve hd Z U hUZ hZ_closed hU_open eU hP₀ hgen ?_
    intro D hD u hu hd_eq
    rw [eq_top_iff, ← hspan]
    refine sup_le le_sup_left ?_
    rintro T hT
    refine AddSubgroup.mem_sup_right ?_
    have hD2 : (D : ℚ_[2]) ≠ 0 := by exact_mod_cast hD
    let φHom := (twistPointContinuousAddEquiv cmCurve hD2 hd_eq hu).toAddMonoidHom.comp
      ((pointContinuousAddEquivOfEq (twistCurve_baseChange_field_eq cmCurve ℚ ℚ_[2] D)).toAddMonoidHom.comp
        (Point.baseChange ℚ ℚ_[2] (W' := (cmCurve.twistCurve D).toAffine)))
    rcases (cmCurve_twist_twoTorsion_iff (by norm_num) hd T).mp hT with rfl | hT0 | hTd | hTnd
    · exact ⟨0, trivial, map_zero φHom⟩
    · have hns_Q : (cmCurve.twistCurve D).toAffine.Nonsingular (0 : ℚ) 0 :=
        ⟨by simp [cmCurve, EllipticModelℤ.twistCurve, WeierstrassCurve.Affine.equation_iff],
          Or.inl (by simp [cmCurve, EllipticModelℤ.twistCurve, WeierstrassCurve.Affine.polynomialX,
            Polynomial.evalEval, hD])⟩
      obtain ⟨_, himg⟩ := twist_baseChange_some cmCurve hD2 hu hd_eq hns_Q
      exact ⟨Point.some 0 0 hns_Q, trivial, himg.trans (by simp [hT0])⟩
    · have hns_Q : (cmCurve.twistCurve D).toAffine.Nonsingular D 0 :=
        ⟨by simp [cmCurve, EllipticModelℤ.twistCurve, WeierstrassCurve.Affine.equation_iff]; ring,
          Or.inl (by
            simp [cmCurve, EllipticModelℤ.twistCurve, WeierstrassCurve.Affine.polynomialX,
              Polynomial.evalEval]
            exact fun h0 ↦ mul_ne_zero (by norm_num : (2 : ℚ) ≠ 0) (pow_ne_zero 2 hD)
              (by linear_combination -h0))⟩
      obtain ⟨_, himg⟩ := twist_baseChange_some cmCurve hD2 hu hd_eq hns_Q
      refine ⟨Point.some D 0 hns_Q, trivial, himg.trans ?_⟩
      rw [hTd]; congr 1
      · exact hd_eq.symm
      · ring
    · have hns_Q : (cmCurve.twistCurve D).toAffine.Nonsingular (-D) 0 :=
        ⟨by simp [cmCurve, EllipticModelℤ.twistCurve, WeierstrassCurve.Affine.equation_iff]; ring,
          Or.inl (by
            simp [cmCurve, EllipticModelℤ.twistCurve, WeierstrassCurve.Affine.polynomialX,
              Polynomial.evalEval]
            exact fun h0 ↦ mul_ne_zero (by norm_num : (2 : ℚ) ≠ 0) (pow_ne_zero 2 hD)
              (by linear_combination -h0))⟩
      obtain ⟨_, himg⟩ := twist_baseChange_some cmCurve hD2 hu hd_eq hns_Q
      refine ⟨Point.some (-D) 0 hns_Q, trivial, himg.trans ?_⟩
      rw [hTnd]; congr 1
      · rw [hd_eq]; push_cast; ring
      · ring
  · have hE_cond : (5 ≤ p ∧ E.HasGoodReductionAt p) ∨ (p = 3 ∧ E = cmCurve) := by
      rcases hcond with h5 | rfl
      · exact Or.inl h5
      · by_cases hp5 : 5 ≤ p
        · exact Or.inl ⟨hp5, hasGoodReductionAt_cmCurve_of_ne_two hp2⟩
        · have hp_ge3 : 3 ≤ p := by have := (Fact.out : p.Prime).two_le; omega
          have hp4 : p ≠ 4 := fun h ↦ by subst h; exact Nat.not_prime_mul (a := 2) (b := 2) (by decide) (by decide) Fact.out
          exact Or.inr ⟨by omega, rfl⟩
    have hgood : E.HasGoodReductionAt p := by
      rcases hE_cond with ⟨_, h⟩ | ⟨_, rfl⟩
      · exact h
      · exact hasGoodReductionAt_cmCurve_of_ne_two hp2
    have e₀ := ramifiedGoodSubgroupEquivPadicInt E hp2 d hd hdv hE_cond
    have h2mem := twice_mem_ramifiedGoodSubgroup E hp2 hgood hd hdv
    let eSplit := lemma_2_3_split E hp2 d hd e₀ h2mem
    let E₀ := ramifiedGoodSubgroup E hp2 d
    have hE₀_closed := isClosed_ramifiedGoodSubgroup E hp2 hd hdv
    have hE₀_open := isOpen_ramifiedGoodSubgroup E hp2 hd hdv
    obtain ⟨T_Q, hT_Q_ne, h2T_Q⟩ := h2T
    cases hT_eq : T_Q with
    | zero => exact absurd hT_eq hT_Q_ne
    | some x_T y_T hns_T =>
      have hy_T : y_T = 0 := by
        rw [hT_eq, two_nsmul, Point.some_add_self_eq_zero_iff hns_T] at h2T_Q
        simp only [EllipticModelℤ.toWeierstrassCurve, WeierstrassCurve.Affine.evalEval_polynomialY,
          zero_mul, add_zero] at h2T_Q
        exact (mul_eq_zero.mp h2T_Q).resolve_left (by norm_num)
      subst hy_T
      have hx_T_eq : x_T ^ 3 + (E.a : ℚ) * x_T + (E.b : ℚ) = 0 := by
        have h := hns_T.left
        simp [EllipticModelℤ.toWeierstrassCurve, WeierstrassCurve.Affine.equation_iff] at h
        linear_combination -h
      have hx_T_ns : 3 * x_T ^ 2 + (E.a : ℚ) ≠ 0 := by
        rcases hns_T.right with hx | hy
        · simp [EllipticModelℤ.toWeierstrassCurve, WeierstrassCurve.Affine.polynomialX, Polynomial.evalEval] at hx
          intro h0; apply hx; linear_combination -h0
        · simp [EllipticModelℤ.toWeierstrassCurve, WeierstrassCurve.Affine.polynomialY] at hy
      have hTd_ns : (E.twistCurve d).toAffine.Nonsingular (d * (x_T : ℚ_[p])) 0 := by
        refine ⟨?_, Or.inl ?_⟩
        · simp [EllipticModelℤ.twistCurve, WeierstrassCurve.Affine.equation_iff]
          have h_q : (x_T : ℚ_[p]) ^ 3 + (E.a : ℚ_[p]) * (x_T : ℚ_[p]) + (E.b : ℚ_[p]) = 0 := by exact_mod_cast hx_T_eq
          linear_combination -d ^ 3 * h_q
        · simp [EllipticModelℤ.twistCurve, WeierstrassCurve.Affine.polynomialX, Polynomial.evalEval]
          have hns_p : 3 * (x_T : ℚ_[p]) ^ 2 + (E.a : ℚ_[p]) ≠ 0 := by exact_mod_cast hx_T_ns
          intro h0; exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 hd)) hns_p (by linear_combination h0)
      let T_d : (E.twistCurve d).toAffine.Point := Point.some (d * (x_T : ℚ_[p])) 0 hTd_ns
      have hTd_ne : T_d ≠ 0 := by simp [T_d]
      have hTd_2 : T_d ∈ torsionSubgroup (E.twistCurve d) 2 := by
        change (2 : ℕ) • T_d = 0
        rw [two_nsmul, Point.some_add_self_eq_zero_iff hTd_ns]
        simp [EllipticModelℤ.twistCurve, WeierstrassCurve.Affine.evalEval_polynomialY]
      have hTd_in_rat : ∀ (D : ℚ) (hD : D ≠ 0) (u : ℚ_[p]) (hu : u ≠ 0)
          (hd_eq : d = u ^ 2 * (D : ℚ_[p])),
          T_d ∈ AddSubgroup.map
            ((twistPointContinuousAddEquiv E (by exact_mod_cast hD) hd_eq hu).toAddMonoidHom.comp
              ((pointContinuousAddEquivOfEq (twistCurve_baseChange_field_eq E ℚ ℚ_[p] D)).toAddMonoidHom.comp
                (Point.baseChange ℚ ℚ_[p] (W' := (E.twistCurve D).toAffine)))) ⊤ := by
        intro D hD u hu hd_eq
        have hD_p : (D : ℚ_[p]) ≠ 0 := by exact_mod_cast hD
        have hTD_ns : (E.twistCurve D).toAffine.Nonsingular (D * x_T) 0 := by
          refine ⟨?_, Or.inl ?_⟩
          · simp [EllipticModelℤ.twistCurve, WeierstrassCurve.Affine.equation_iff]; linear_combination -D ^ 3 * hx_T_eq
          · simp [EllipticModelℤ.twistCurve, WeierstrassCurve.Affine.polynomialX, Polynomial.evalEval]
            intro h0; exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 hD)) hx_T_ns (by linear_combination h0)
        obtain ⟨_, himg⟩ := twist_baseChange_some E hD_p hu hd_eq hTD_ns
        refine ⟨Point.some (D * x_T) 0 hTD_ns, trivial, himg.trans ?_⟩
        dsimp [T_d]; congr 1
        · rw [hd_eq]; push_cast; ring
        · ring
      let P₀ : (E.twistCurve d).toAffine.Point := (e₀.symm 1).1
      have hP₀_E₀ : P₀ ∈ E₀ := (e₀.symm 1).2
      have hP₀_gen : (AddSubgroup.zmultiples P₀).topologicalClosure = E₀ :=
        le_antisymm (AddSubgroup.topologicalClosure_minimal _ (AddSubgroup.zmultiples_le.mpr hP₀_E₀) hE₀_closed)
          (dense_zmultiples_in_subgroup e₀ (by simp [isUnit_one]) (AddSubgroup.isClosed_topologicalClosure _)
            (AddSubgroup.le_topologicalClosure _ (AddSubgroup.mem_zmultiples P₀)))
      by_cases honly : ∀ T ∈ torsionSubgroup (E.twistCurve d) 2, T = 0 ∨ T = T_d
      · refine lemma_2_4_dense E hd E₀ E₀ le_rfl hE₀_closed hE₀_open e₀ hP₀_E₀ hP₀_gen ?_
        intro D hD u hu hd_eq
        rw [eq_top_iff]
        intro P _
        rw [lemma_2_3_split_eq E hp2 d hd e₀ h2mem P]
        refine AddSubgroup.add_mem _ (AddSubgroup.mem_sup_left (eSplit P).1.2) ?_
        rcases honly (eSplit P).2.1 (eSplit P).2.2 with h0 | hTd_eq
        · rw [h0]; exact AddSubgroup.zero_mem _
        · rw [hTd_eq]; exact AddSubgroup.mem_sup_right (hTd_in_rat D hD u hu hd_eq)
      · push Not at honly
        obtain ⟨T₁, hT₁_2, hT₁_ne0, hT₁_ne_Td⟩ := honly
        let P₁ : (E.twistCurve d).toAffine.Point := P₀ + T₁
        let Z : AddSubgroup (E.twistCurve d).toAffine.Point := E₀ ⊔ AddSubgroup.zmultiples T₁
        have hE₀Z : E₀ ≤ Z := le_sup_left
        have hZ_open := isOpen_of_le_isOpen_addSubgroup hE₀Z hE₀_open
        have hZ_closed := isClosed_of_isOpen_addSubgroup hZ_open
        have hP₁_Z : P₁ ∈ Z := AddSubgroup.add_mem Z (hE₀Z hP₀_E₀)
          (AddSubgroup.mem_sup_right (AddSubgroup.mem_zmultiples T₁))
        have hP₁_gen : (AddSubgroup.zmultiples P₁).topologicalClosure = Z := by
          let K := (AddSubgroup.zmultiples P₁).topologicalClosure
          have hK_closed := AddSubgroup.isClosed_topologicalClosure (AddSubgroup.zmultiples P₁)
          have h2P₁ : (2 : ℤ) • P₁ = (2 : ℤ) • P₀ := by
            dsimp [P₁]; rw [zsmul_add, show (2 : ℤ) • T₁ = (2 : ℕ) • T₁ from rfl, hT₁_2, add_zero]
          have h2P₀_mem_K : (2 : ℤ) • P₀ ∈ K :=
            h2P₁ ▸ AddSubgroup.le_topologicalClosure _ (AddSubgroup.mem_zmultiples_iff.mpr ⟨2, rfl⟩)
          have hE₀_le_K : E₀ ≤ K := dense_zmultiples_in_subgroup e₀ (Q := ⟨(2 : ℤ) • P₀, E₀.zsmul_mem hP₀_E₀ 2⟩)
            (by rw [show (⟨(2 : ℤ) • P₀, E₀.zsmul_mem hP₀_E₀ 2⟩ : E₀) = (2 : ℤ) • e₀.symm 1 from rfl,
                  map_zsmul, e₀.apply_symm_apply, show (2 : ℤ) • (1 : ℤ_[p]) = (2 : ℤ_[p]) by norm_num]
                exact padicInt_isUnit_two hp2) hK_closed h2P₀_mem_K
          have hT₁_K : T₁ ∈ K := by
            rw [show T₁ = P₁ - P₀ by dsimp [P₁]; abel]
            exact K.sub_mem (AddSubgroup.le_topologicalClosure _ (AddSubgroup.mem_zmultiples P₁)) (hE₀_le_K hP₀_E₀)
          exact le_antisymm (AddSubgroup.topologicalClosure_minimal _ (AddSubgroup.zmultiples_le.mpr hP₁_Z) hZ_closed)
            (sup_le hE₀_le_K (AddSubgroup.zmultiples_le.mpr hT₁_K))
        refine lemma_2_4_dense E hd Z E₀ hE₀Z hZ_closed hE₀_open e₀ hP₁_Z hP₁_gen ?_
        intro D hD u hu hd_eq
        rw [eq_top_iff]
        intro P _
        rw [lemma_2_3_split_eq E hp2 d hd e₀ h2mem P]
        refine AddSubgroup.add_mem _ (AddSubgroup.mem_sup_left (hE₀Z (eSplit P).1.2)) ?_
        have htwo_q : (2 : ℚ_[p]) ≠ 0 := by norm_num
        rcases twoTorsion_card_le_four htwo_q E d hT₁_2 hTd_2 (eSplit P).2.2 hT₁_ne0 hTd_ne hT₁_ne_Td with
          h0 | h1 | h2 | h12
        · rw [h0]; exact AddSubgroup.zero_mem _
        · rw [h1]; exact AddSubgroup.mem_sup_left (AddSubgroup.mem_sup_right (AddSubgroup.mem_zmultiples T₁))
        · rw [h2]; exact AddSubgroup.mem_sup_right (hTd_in_rat D hD u hu hd_eq)
        · rw [h12]
          exact AddSubgroup.add_mem _
            (AddSubgroup.mem_sup_left (AddSubgroup.mem_sup_right (AddSubgroup.mem_zmultiples T₁)))
            (AddSubgroup.mem_sup_right (hTd_in_rat D hD u hu hd_eq))

end Prop25

/-! ### Section 6: Lemma 2.6 (Good-reduction unramified splitting) -/

section Lemma26

lemma twistCurve_discr_eq {R : Type*} [CommRing R] (E : EllipticModelℤ) (u : R) :
    (E.twistCurve u).Δ = (E.discr : R) * u ^ 6 := by
  simp only [EllipticModelℤ.twistCurve, EllipticModelℤ.discr, WeierstrassCurve.Δ,
    WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  push_cast; ring

section PadicUnitHelpers

variable {p : ℕ} [Fact p.Prime] (d : ℚ_[p]) (hd : d ≠ 0) (hdv : d.valuation = 0)
include hd hdv

/-- View a `p`-adic unit `d : ℚ_[p]` (`d ≠ 0`, `d.valuation = 0`) in `ℤ_[p]`. -/
noncomputable def padicUnitInt : ℤ_[p] :=
  ⟨d, by change ‖d‖ ≤ 1; rw [Padic.norm_eq_zpow_neg_valuation hd, hdv, neg_zero, zpow_zero]⟩

/-- Reduction modulo `p` of a `p`-adic unit `d : ℚ_[p]` (`d ≠ 0`, `d.valuation = 0`). -/
noncomputable def padicUnitToZMod : ZMod p :=
  PadicInt.toZMod (padicUnitInt d hd hdv)

private lemma padicUnitToZMod_ne_zero : padicUnitToZMod d hd hdv ≠ 0 := by
  have hnorm1 : ‖((padicUnitInt d hd hdv : ℤ_[p]) : ℚ_[p])‖ = 1 := by
    change ‖d‖ = 1; rw [Padic.norm_eq_zpow_neg_valuation hd, hdv, neg_zero, zpow_zero]
  exact toZMod_ne_zero_of_norm_eq_one hnorm1

end PadicUnitHelpers

private lemma finite_zmod_point {p : ℕ} [Fact p.Prime] (W : WeierstrassCurve (ZMod p)) :
    Finite W.toAffine.Point := by
  let f : W.toAffine.Point → Option (ZMod p × ZMod p) := fun P ↦
    match P with | .zero => none | .some x y _ => some (x, y)
  exact Finite.of_injective f fun P Q h ↦ by
    rcases P with _ | ⟨x₁, y₁, h₁⟩ <;> rcases Q with _ | ⟨x₂, y₂, h₂⟩ <;> simp [f] at h ⊢
    simp [h]

lemma twistCurve_padicUnitInt_isElliptic (E : EllipticModelℤ) {p : ℕ} [Fact p.Prime]
    (hgood : E.HasGoodReductionAt p) (d : ℚ_[p]) (hd : d ≠ 0) (hdv : d.valuation = 0) :
    ((E.twistCurve (padicUnitInt d hd hdv)).map PadicInt.toZMod).IsElliptic := by
  rw [twistCurve_map_toZMod_eq]
  refine WeierstrassCurve.IsElliptic.mk (isUnit_iff_ne_zero.mpr ?_)
  rw [twistCurve_discr_eq]
  exact mul_ne_zero (by rw [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]; exact hgood.2)
    (pow_ne_zero 6 (padicUnitToZMod_ne_zero d hd hdv))

section Lemma26Main

variable (E : EllipticModelℤ) {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hgood : E.HasGoodReductionAt p)
  (d : ℚ_[p]) (hd : d ≠ 0) (hdv : d.valuation = 0)
  (hNp : ¬ (p ∣ Nat.card (E.twistCurve (padicUnitToZMod d hd hdv)).toAffine.Point))
include hp2 hNp

/-- **Lemma 2.6** (splitting with `kerReductionPadic`): for odd `p`, `E.HasGoodReductionAt p`,
`d ≠ 0`, `d.valuation = 0`, if `p ∤ |E_{d̄}(𝔽_p)|`, then
`E_d(ℚ_p) ≃ₜ+ E_d¹(ℚ_p) × E_{d̄}(𝔽_p)`. -/
noncomputable def lemma_2_6_ker :
    (E.twistCurve d).toAffine.Point ≃ₜ+
      @kerReductionPadic p _ (E.twistCurve (padicUnitInt d hd hdv))
        (twistCurve_padicUnitInt_isElliptic E hgood d hd hdv) ×
        (E.twistCurve (padicUnitToZMod d hd hdv)).toAffine.Point := by
  let d_int : ℤ_[p] := padicUnitInt d hd hdv
  let W_d : WeierstrassCurve ℤ_[p] := E.twistCurve d_int
  have hW_eq : (W_d ⁄ ℚ_[p]) = E.twistCurve d := twistCurve_baseChange_padicInt_eq E d_int
  have hW_red : (W_d.map PadicInt.toZMod) = E.twistCurve (padicUnitToZMod d hd hdv) :=
    twistCurve_map_toZMod_eq E d_int
  have : (W_d ⁄ ℚ_[p]).IsElliptic := hW_eq ▸ E.isElliptic_twist_of_charZero hd
  have : (W_d.map PadicInt.toZMod).IsElliptic := twistCurve_padicUnitInt_isElliptic E hgood d hd hdv
  let G := (E.twistCurve (padicUnitToZMod d hd hdv)).toAffine.Point
  have : Finite G := finite_zmod_point _
  let N : ℕ := Nat.card G
  have hN_unit : IsUnit (N : ℤ_[p]) := padicInt_isUnit_natCast_of_not_dvd hNp
  let e_fg : kerReductionPadic W_d ≃ₜ+ ℤ_[p] := formalGroupAddEquivPadic hp2 W_d
  let mulN : kerReductionPadic W_d ≃ₜ+ kerReductionPadic W_d :=
    e_fg.trans ((mulUnitContinuousAddEquiv hN_unit).trans e_fg.symm)
  have hmulN_apply : ∀ R : kerReductionPadic W_d, mulN R = N • R := fun R ↦ e_fg.injective <| by
    simp [mulN, mulUnitContinuousAddEquiv, nsmul_eq_mul]
  let e_red : (W_d.map PadicInt.toZMod).toAffine.Point ≃ₜ+ G :=
    { toAddEquiv := pointAddEquivOfEqDec _ _ hW_red
      continuous_toFun := continuous_of_discreteTopology
      continuous_invFun := continuous_of_discreteTopology }
  let redHom : (W_d ⁄ ℚ_[p]).toAffine.Point →+ G := e_red.toAddMonoidHom.comp (padicReductionHom W_d)
  have hredHom_cont : Continuous redHom := e_red.continuous.comp (continuous_padicReductionHom W_d)
  have hredHom_surj : Function.Surjective redHom := e_red.surjective.comp (padicReductionHom_surjective W_d)
  have hredHom_ker : ∀ P, redHom P = 0 ↔ P ∈ kerReductionPadic W_d := fun P ↦ by
    change e_red (padicReductionHom W_d P) = 0 ↔ padicReductionHom W_d P = 0
    exact e_red.toAddEquiv.map_eq_zero_iff
  have hNmem : ∀ P : (W_d ⁄ ℚ_[p]).toAffine.Point, N • P ∈ kerReductionPadic W_d := fun P ↦ by
    rw [← hredHom_ker, map_nsmul]
    obtain ⟨m, hm⟩ := addOrderOf_dvd_natCard (redHom P)
    dsimp [N]
    rw [hm, mul_nsmul, addOrderOf_nsmul_eq_zero, nsmul_zero]
  let proj : (W_d ⁄ ℚ_[p]).toAffine.Point →+ kerReductionPadic W_d × G :=
    { toFun := fun P ↦ (mulN.symm ⟨N • P, hNmem P⟩, redHom P)
      map_zero' := by simp
      map_add' := fun P Q ↦ by
        ext1
        · change mulN.symm ⟨N • (P + Q), hNmem (P + Q)⟩ = mulN.symm ⟨N • P, hNmem P⟩ + mulN.symm ⟨N • Q, hNmem Q⟩
          rw [← map_add]; congr 1; ext1; simp [nsmul_add]
        · exact map_add redHom P Q }
  have hcont_proj : Continuous proj :=
    (mulN.symm.continuous.comp (Continuous.subtype_mk (continuous_nsmul N) _)).prodMk hredHom_cont
  have hinj : Function.Injective proj := by
    rw [injective_iff_map_eq_zero]
    intro P hP
    have h1 : mulN.symm ⟨N • P, hNmem P⟩ = 0 := congrArg Prod.fst hP
    have hP_ker : P ∈ kerReductionPadic W_d := (hredHom_ker P).mp (congrArg Prod.snd hP)
    have hNP : N • (⟨P, hP_ker⟩ : kerReductionPadic W_d) = 0 := by
      have h1' := congrArg mulN h1
      rw [mulN.apply_symm_apply, map_zero] at h1'
      exact Subtype.ext (congrArg Subtype.val h1')
    have hP0 : (⟨P, hP_ker⟩ : kerReductionPadic W_d) = 0 :=
      mulN.injective (by rw [hmulN_apply, hNP, map_zero])
    exact congrArg Subtype.val hP0
  have hsurj : Function.Surjective proj := by
    rintro ⟨R, g⟩
    obtain ⟨Q, hQ⟩ := hredHom_surj g
    let Q' : kerReductionPadic W_d := mulN.symm ⟨N • Q, hNmem Q⟩
    have hNQ' : N • (Q' : (W_d ⁄ ℚ_[p]).toAffine.Point) = N • Q := by
      have := hmulN_apply Q'
      rw [show mulN Q' = ⟨N • Q, hNmem Q⟩ from mulN.apply_symm_apply _] at this
      exact (congrArg Subtype.val this).symm
    let P : (W_d ⁄ ℚ_[p]).toAffine.Point := (R : (W_d ⁄ ℚ_[p]).toAffine.Point) + (Q - Q')
    refine ⟨P, ?_⟩
    ext1
    · apply mulN.injective
      change mulN (mulN.symm ⟨N • P, hNmem P⟩) = mulN R
      rw [mulN.apply_symm_apply, hmulN_apply]
      ext1; change N • ((R : (W_d ⁄ ℚ_[p]).toAffine.Point) + (Q - Q')) = _
      rw [nsmul_add, nsmul_sub, hNQ', sub_self, add_zero, AddSubgroup.coe_nsmul]
    · change redHom ((R : (W_d ⁄ ℚ_[p]).toAffine.Point) + (Q - Q')) = g
      rw [map_add, map_sub, (hredHom_ker R.1).mpr R.2, (hredHom_ker Q'.1).mpr Q'.2, hQ, sub_zero, zero_add]
  let equiv_add := AddEquiv.ofBijective proj ⟨hinj, hsurj⟩
  have hcont_proj' : Continuous equiv_add := hcont_proj
  have : CompactSpace (kerReductionPadic W_d) := isCompact_iff_compactSpace.mp (isCompact_kerReductionPadic W_d)
  let e_W : (W_d ⁄ ℚ_[p]).toAffine.Point ≃ₜ+ kerReductionPadic W_d × G :=
    { toAddEquiv := equiv_add
      continuous_toFun := hcont_proj'
      continuous_invFun := hcont_proj'.homeoOfEquivCompactToT2.symm.continuous }
  exact (pointContinuousAddEquivOfEq hW_eq.symm).trans e_W

/-- **Lemma 2.6**: under the hypotheses of `lemma_2_6_ker`,
`E_d(ℚ_p) ≃ₜ+ ℤ_[p] × E_{d̄}(𝔽_p)`. -/
noncomputable def lemma_2_6 :
    (E.twistCurve d).toAffine.Point ≃ₜ+
      ℤ_[p] × (E.twistCurve (padicUnitToZMod d hd hdv)).toAffine.Point :=
  have : ((E.twistCurve (padicUnitInt d hd hdv)).map PadicInt.toZMod).IsElliptic :=
    twistCurve_padicUnitInt_isElliptic E hgood d hd hdv
  (lemma_2_6_ker E hp2 hgood d hd hdv hNp).trans
    (prodContinuousAddEquiv (formalGroupAddEquivPadic hp2 (E.twistCurve (padicUnitInt d hd hdv)))
      (ContinuousAddEquiv.refl _))

end Lemma26Main

end Lemma26

end Kummer
