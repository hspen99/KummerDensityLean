/-
Copyright (c) 2026 Kummer Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Kummer.External
public import Mathlib.AlgebraicGeometry.EllipticCurve.Projective.Point
public import Mathlib.AlgebraicGeometry.EllipticCurve.Reduction
public import Mathlib.Analysis.Normed.Field.Ultra
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Analysis.Normed.Group.Ultra
public import Mathlib.NumberTheory.Padics.Hensel
public import Mathlib.NumberTheory.Padics.PadicVal.Defs
public import Mathlib.NumberTheory.Padics.ProperSpace
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.NumberTheory.Padics.ValuativeRel
public import Mathlib.RingTheory.FormalGroup.Basic
public import Mathlib.Topology.Algebra.Group.Units
public import Mathlib.Topology.Algebra.MvPolynomial
public import Mathlib.Topology.Algebra.Nonarchimedean.AdicTopology
public import Mathlib.Topology.Algebra.Projectivization
public import Mathlib.Topology.Algebra.Ring.Compact
public import Mathlib.Topology.Instances.ZMod
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Formula.Chord
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.InvariantDifferential
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.MapEquiv
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.VariableChange
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.ValuationIntegrality
public import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Add.Assoc
public import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Add.Unit
public import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.AdicPoint
public import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Point.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Point.Hom
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.ComplexMultiplication
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Differential
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.VariableChange
import TauCeti.NumberTheory.Padics.PadicIntegers
import TauCeti.RingTheory.FormalGroup.Exponential.Padic
public import TauCeti.RingTheory.FormalGroup.Logarithm.Basic
import TauCeti.RingTheory.FormalGroup.Logarithm.Convergence
public import TauCeti.RingTheory.MvPowerSeries.Derivative
public import TauCeti.RingTheory.MvPowerSeries.Equiv
public import TauCeti.RingTheory.MvPowerSeries.Evaluation
public import TauCeti.RingTheory.PowerSeries.Evaluation
public import TauCeti.RingTheory.PowerSeries.Log
public import TauCeti.RingTheory.PowerSeries.Substitution
public import TauCeti.Topology.Algebra.Nonarchimedean.AdicTopology.Basic
public import TauCeti.Topology.Algebra.Nonarchimedean.LinearTopology

/-!
# `p`-adic elliptic curves, formal groups, twists, and CM dichotomy

This file establishes foundational infrastructure for `ℚ_[p]`-points of elliptic curves:
1. Topological properties of `W.toAffine.Point` under `instTopologicalSpacePadicPoint`
   (`pointToProj_injective`, `T2Space`, `CompactSpace`, `TotallyDisconnectedSpace`,
   `IsTopologicalAddGroup`, affine chart homeomorphism, and explicit valuation
   neighborhoods of `0`).
2. Quadratic twist isomorphisms `(X, Y) ↦ (u^2 * X, u^3 * Y)` algebraically (`≃+`) and
   topologically (`≃ₜ+` over `ℚ_[p]`), and preservation of `IsPadicDenseTwist`.
3. The reduction homomorphism `red_p : (W ⁄ ℚ_[p]).toAffine.Point →+ (W.map toZMod).toAffine.Point`,
   openness and compactness of `E¹(ℚ_p) = ker red_p`, the topological group isomorphism
   `E¹(ℚ_p) ≃ₜ+ ℤ_[p]` for odd primes `p` (and generator iff `v_p(-x/y) = 1`), the level-2
   formal group `E²(ℚ_2) ≃ₜ+ ℤ_[2]` on `cmCurve.twistCurve d` at `p = 2` (with generator
   criterion `v_2(-x/y) = 2`), and the open-neighborhood coset generator helper for Lemma 2.4.
4. `nonCM_imp_ab_ne_zero : E.IsNonCM → E.a ≠ 0 ∧ E.b ≠ 0`.
-/

@[expose] public section

open Filter Topology IsLocalRing
open scoped LinearAlgebra.Projectivization WeierstrassCurve Classical

namespace Kummer

/-! ## Section 0: Analytic & Topological Helpers on `ℤ_[p]`, `ℚ_[p]`, and `ℙ²(ℚ_[p])` -/

section PadicHelpers

private lemma norm_add_lt_of_lt {α : Type*} [SeminormedAddCommGroup α] [IsUltrametricDist α]
    {a b : α} {c : ℝ} (ha : ‖a‖ < c) (hb : ‖b‖ < c) : ‖a + b‖ < c :=
  (IsUltrametricDist.norm_add_le_max a b).trans_lt (max_lt ha hb)

private lemma norm_sub_lt_of_lt {α : Type*} [SeminormedAddCommGroup α] [IsUltrametricDist α]
    {a b : α} {c : ℝ} (ha : ‖a‖ < c) (hb : ‖b‖ < c) : ‖a - b‖ < c := by
  rw [sub_eq_add_neg]
  exact norm_add_lt_of_lt ha (by rw [norm_neg]; exact hb)

private lemma norm_add_le_max {α : Type*} [SeminormedAddCommGroup α] [IsUltrametricDist α]
    {a b : α} : ‖a + b‖ ≤ max ‖a‖ ‖b‖ :=
  IsUltrametricDist.norm_add_le_max a b

lemma norm_sub_le_max {α : Type*} [SeminormedAddCommGroup α] [IsUltrametricDist α]
    {a b : α} : ‖a - b‖ ≤ max ‖a‖ ‖b‖ := by
  rw [sub_eq_add_neg]
  exact (IsUltrametricDist.norm_add_le_max a (-b)).trans_eq (by rw [norm_neg])

private lemma norm_add_eq_left_of_lt {α : Type*} [SeminormedAddCommGroup α] [IsUltrametricDist α]
    {a b : α} (h : ‖b‖ < ‖a‖) : ‖a + b‖ = ‖a‖ :=
  (IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h.ne').trans (max_eq_left h.le)

private lemma norm_sub_eq_left_of_lt {α : Type*} [SeminormedAddCommGroup α] [IsUltrametricDist α]
    {a b : α} (h : ‖b‖ < ‖a‖) : ‖a - b‖ = ‖a‖ := by
  rw [sub_eq_add_neg]
  exact norm_add_eq_left_of_lt (by rw [norm_neg]; exact h)

private lemma proj_mk_congr {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
    {v w : V} (hv : v ≠ 0) (hw : w ≠ 0) (h : v = w) :
    Projectivization.mk K v hv = Projectivization.mk K w hw := by
  subst h; rfl

/-- `ℙ ℚ_[p] (Fin n → ℚ_[p])` is Hausdorff. -/
instance instT2SpaceProjPadic {p n : ℕ} [Fact p.Prime] :
    T2Space (ℙ ℚ_[p] (Fin n → ℚ_[p])) := by
  rw [t2Space_iff_of_isOpenQuotientMap Projectivization.isOpenQuotientMap_mk']
  have heq : {q : {v : Fin n → ℚ_[p] // v ≠ 0} × {v : Fin n → ℚ_[p] // v ≠ 0} |
      Projectivization.mk' ℚ_[p] q.1 = Projectivization.mk' ℚ_[p] q.2} =
      ⋂ i : Fin n, ⋂ j : Fin n,
        {q : {v : Fin n → ℚ_[p] // v ≠ 0} × {v : Fin n → ℚ_[p] // v ≠ 0} |
          q.1.1 i * q.2.1 j = q.1.1 j * q.2.1 i} := by
    ext ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Projectivization.mk'_eq_mk,
      Projectivization.mk_eq_mk_iff]
    constructor
    · rintro ⟨c, hc⟩ i j
      have hi : (c : ℚ_[p]) * v i = u i := by simpa [Units.smul_def] using congrFun hc i
      have hj : (c : ℚ_[p]) * v j = u j := by simpa [Units.smul_def] using congrFun hc j
      rw [← hi, ← hj]; ring
    · intro hcross
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv
      let c : ℚ_[p] := u i₀ / v i₀
      have hc_eq : ∀ j, c * v j = u j := fun j ↦ by
        dsimp only [c]; rw [div_mul_eq_mul_div, div_eq_iff hi₀]; exact hcross i₀ j
      have hc0 : c ≠ 0 := fun hc ↦ by
        obtain ⟨j, hj⟩ := Function.ne_iff.mp hu
        exact hj (by simpa [hc] using (hc_eq j).symm)
      exact ⟨Units.mk0 c hc0, by ext j; simpa [Units.smul_def] using hc_eq j⟩
  rw [heq]
  exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_eq
    (((continuous_apply i).comp continuous_subtype_val |>.comp continuous_fst).mul
      ((continuous_apply j).comp continuous_subtype_val |>.comp continuous_snd))
    (((continuous_apply j).comp continuous_subtype_val |>.comp continuous_fst).mul
      ((continuous_apply i).comp continuous_subtype_val |>.comp continuous_snd))

/-- Unimodular vectors in `(ℤ_[p])³` (at least one coordinate of norm `1`). -/
private abbrev UnimodularPadic3 (p : ℕ) [Fact p.Prime] : Type _ :=
  {v : Fin 3 → ℤ_[p] // ∃ i : Fin 3, ‖v i‖ = 1}

private instance instCompactSpaceUnimodularPadic3 {p : ℕ} [Fact p.Prime] :
    CompactSpace (UnimodularPadic3 p) := by
  refine isCompact_iff_compactSpace.mp (?_ : IsCompact {v : Fin 3 → ℤ_[p] | ∃ i : Fin 3, ‖v i‖ = 1})
  rw [show {v : Fin 3 → ℤ_[p] | ∃ i : Fin 3, ‖v i‖ = 1} =
      ⋃ i : Fin 3, (fun v : Fin 3 → ℤ_[p] ↦ ‖v i‖) ⁻¹' {1} from by ext v; simp]
  exact (isClosed_iUnion_of_finite fun i ↦ isClosed_singleton.preimage (continuous_apply i).norm).isCompact

private lemma unimodular_coe_ne_zero {p : ℕ} [Fact p.Prime] (v : UnimodularPadic3 p) :
    (fun i ↦ (v.1 i : ℚ_[p])) ≠ 0 := by
  obtain ⟨i, hi⟩ := v.2
  intro h
  have hi0 : (v.1 i : ℚ_[p]) = 0 := congrFun h i
  have h1 : ‖(v.1 i : ℚ_[p])‖ = 1 := by simpa using hi
  rw [hi0, norm_zero] at h1; norm_num at h1

private noncomputable def unimodularToProj {p : ℕ} [Fact p.Prime] (v : UnimodularPadic3 p) :
    ℙ ℚ_[p] (Fin 3 → ℚ_[p]) :=
  Projectivization.mk ℚ_[p] (fun i ↦ (v.1 i : ℚ_[p])) (unimodular_coe_ne_zero v)

private lemma continuous_unimodularToProj {p : ℕ} [Fact p.Prime] :
    Continuous (unimodularToProj (p := p)) :=
  Projectivization.continuous_mk (α := UnimodularPadic3 p)
    (continuous_pi fun i ↦ continuous_subtype_val.comp ((continuous_apply i).comp continuous_subtype_val))
    unimodular_coe_ne_zero

private lemma exists_unimodular_of_ne_zero {p : ℕ} [Fact p.Prime] {w : Fin 3 → ℚ_[p]}
    (hw : w ≠ 0) :
    ∃ v : UnimodularPadic3 p, unimodularToProj v = Projectivization.mk ℚ_[p] w hw := by
  obtain ⟨i₀, _, hi₀⟩ := Finset.univ.exists_max_image (fun i : Fin 3 ↦ ‖w i‖) Finset.univ_nonempty
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hw
  have hpos : 0 < ‖w i₀‖ := (norm_pos_iff.mpr hk).trans_le (hi₀ k (Finset.mem_univ k))
  have hw0 : w i₀ ≠ 0 := norm_pos_iff.mp hpos
  let c : ℚ_[p] := (w i₀)⁻¹
  have hle1 : ∀ j : Fin 3, ‖c * w j‖ ≤ 1 := fun j ↦ by
    rw [norm_mul, norm_inv]; simpa [c, div_eq_inv_mul] using (div_le_one hpos).mpr (hi₀ j (Finset.mem_univ j))
  let v₀ : Fin 3 → ℤ_[p] := fun j ↦ ⟨c * w j, hle1 j⟩
  refine ⟨⟨v₀, ⟨i₀, by change ‖c * w i₀‖ = 1; simp [c, inv_mul_cancel₀ hw0]⟩⟩, ?_⟩
  rw [unimodularToProj, Projectivization.mk_eq_mk_iff]
  exact ⟨Units.mk0 c (inv_ne_zero hw0), by ext j; simp [v₀, Units.smul_def]⟩

private lemma surjective_unimodularToProj {p : ℕ} [Fact p.Prime] :
    Function.Surjective (unimodularToProj (p := p)) := fun L ↦ by
  induction L using Projectivization.ind with | h _ hw => exact exists_unimodular_of_ne_zero hw

private lemma isQuotientMap_unimodularToProj {p : ℕ} [Fact p.Prime] :
    Topology.IsQuotientMap (unimodularToProj (p := p)) :=
  continuous_unimodularToProj.isClosedMap.isQuotientMap continuous_unimodularToProj surjective_unimodularToProj

/-- `ℙ ℚ_[p] (Fin 3 → ℚ_[p])` is compact. -/
instance instCompactSpaceProjPadic3 {p : ℕ} [Fact p.Prime] :
    CompactSpace (ℙ ℚ_[p] (Fin 3 → ℚ_[p])) :=
  surjective_unimodularToProj.compactSpace continuous_unimodularToProj

private lemma unimodular_unit_of_proj_eq {p : ℕ} [Fact p.Prime]
    {v w : UnimodularPadic3 p} (hw : unimodularToProj w = unimodularToProj v) :
    ∃ d : ℤ_[p]ˣ, ∀ i : Fin 3, (d : ℤ_[p]) * v.1 i = w.1 i := by
  obtain ⟨d, hd⟩ := (Projectivization.mk_eq_mk_iff ℚ_[p] _ _ _ _).mp hw
  have hpi : ∀ i, (d : ℚ_[p]) * (v.1 i : ℚ_[p]) = (w.1 i : ℚ_[p]) := fun i ↦ by
    simpa [Pi.smul_apply, Units.smul_def, smul_eq_mul] using congrFun hd i
  have hle : ‖(d : ℚ_[p])‖ ≤ 1 := by
    obtain ⟨i₀, hi₀⟩ := v.2
    have hv1 : ‖(v.1 i₀ : ℚ_[p])‖ = 1 := by simpa using hi₀
    have hw1 : ‖(d : ℚ_[p]) * (v.1 i₀ : ℚ_[p])‖ ≤ 1 := hpi i₀ ▸ (w.1 i₀).2
    simpa [norm_mul, hv1] using hw1
  have hge : 1 ≤ ‖(d : ℚ_[p])‖ := by
    obtain ⟨j₀, hj₀⟩ := w.2
    have hdj : ‖(d : ℚ_[p])‖ * ‖(v.1 j₀ : ℚ_[p])‖ = 1 := by
      rw [← norm_mul, hpi j₀]; simpa using hj₀
    have hvj : ‖(v.1 j₀ : ℚ_[p])‖ ≤ 1 := (v.1 j₀).2
    nlinarith [norm_nonneg (d : ℚ_[p]), norm_nonneg (v.1 j₀ : ℚ_[p]), hvj]
  let dZ : ℤ_[p]ˣ := (PadicInt.isUnit_iff (z := Padic.lift (d : ℚ_[p]) hle).mpr
    (by rw [PadicInt.norm_def, PadicInt.coe_lift]; exact le_antisymm hle hge)).unit
  exact ⟨dZ, fun i ↦ PadicInt.coe_inj.mp (by simpa [dZ] using hpi i)⟩

/-- `ℙ ℚ_[p] (Fin 3 → ℚ_[p])` is totally disconnected. -/
instance instTotallyDisconnectedSpaceProjPadic3 {p : ℕ} [Fact p.Prime] :
    TotallyDisconnectedSpace (ℙ ℚ_[p] (Fin 3 → ℚ_[p])) := by
  suffices TotallySeparatedSpace (ℙ ℚ_[p] (Fin 3 → ℚ_[p])) from inferInstance
  refine ⟨fun L₁ _ L₂ _ hne ↦ ?_⟩
  obtain ⟨v₁, rfl⟩ := surjective_unimodularToProj L₁; obtain ⟨v₂, rfl⟩ := surjective_unimodularToProj L₂
  have hnot : ¬ ∀ n : ℕ, ∃ u : ℤ_[p]ˣ, ∀ i : Fin 3,
      ‖((u : ℤ_[p]) * v₁.1 i - v₂.1 i : ℤ_[p])‖ ≤ (p : ℝ) ^ (-(n : ℤ)) := fun hall ↦ by
    let S : ℕ → Set ℤ_[p]ˣ := fun n ↦
      {u : ℤ_[p]ˣ | ∀ i : Fin 3, ‖((u : ℤ_[p]) * v₁.1 i - v₂.1 i : ℤ_[p])‖ ≤ (p : ℝ) ^ (-(n : ℤ))}
    have hclosed : ∀ n, IsClosed (S n) := fun n ↦ by
      simpa [S, Set.ofPred_forall] using isClosed_iInter fun i ↦ isClosed_le
        ((((Units.continuous_val (M := ℤ_[p])).mul continuous_const).sub continuous_const).norm) continuous_const
    obtain ⟨u, hu⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed S
      (fun _ u hu i ↦ (hu i).trans <| zpow_le_zpow_right₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le) (by lia))
      hall (hclosed 0).isCompact hclosed
    apply hne; rw [unimodularToProj, unimodularToProj, Projectivization.mk_eq_mk_iff]
    have hpow_lim : Tendsto (fun n : ℕ ↦ (p : ℝ) ^ (-(n : ℤ))) atTop (𝓝 0) := by
      simpa [zpow_neg, zpow_natCast, inv_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one
        (by positivity) (inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt : (1 : ℝ) < p))
    have hzero : ∀ i : Fin 3, (u : ℤ_[p]) * v₁.1 i = v₂.1 i := fun i ↦ sub_eq_zero.mp <| norm_eq_zero.mp <|
      le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds hpow_lim fun n ↦ by simpa using Set.mem_iInter.mp hu n i) (norm_nonneg _)
    exact ⟨Units.mk0 (((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) (by simp), by
      ext i; simpa [Units.smul_def] using congrArg (fun x : ℤ_[p] ↦ (x : ℚ_[p]))
        (show ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * v₂.1 i = v₁.1 i by
          rw [← hzero i, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul])⟩
  push Not at hnot; obtain ⟨n, hn⟩ := hnot; let m := n + 1
  have : NeZero (p ^ m) := ⟨(pow_pos (Fact.out : p.Prime).pos m).ne'⟩
  have htoZModPow_cont : Continuous (PadicInt.toZModPow m : ℤ_[p] → ZMod (p ^ m)) := continuous_def.mpr fun S _ ↦ by
    rw [show (PadicInt.toZModPow m : ℤ_[p] → ZMod (p ^ m)) ⁻¹' S =
        ⋃ x ∈ (PadicInt.toZModPow m ⁻¹' S), Metric.closedBall x ((p : ℝ) ^ (-(m : ℤ))) from by
      ext y; simp only [Set.mem_preimage, Set.mem_iUnion, Metric.mem_closedBall, dist_eq_norm]
      refine ⟨fun hy ↦ ⟨y, hy, by simp⟩, fun ⟨x, hx, hyx⟩ ↦ ?_⟩
      have hmem : PadicInt.toZModPow m (y - x) = 0 := by
        rw [← RingHom.mem_ker, PadicInt.ker_toZModPow m]; exact (PadicInt.norm_le_pow_iff_mem_span_pow (y - x) m).mp hyx
      rw [map_sub, sub_eq_zero] at hmem; simpa [hmem] using hx]
    exact isOpen_iUnion fun x ↦ isOpen_iUnion fun _ ↦ IsUltrametricDist.isOpen_closedBall x
      (zpow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero))
  let φ : UnimodularPadic3 p → Fin 3 → ZMod (p ^ m) := fun v i ↦ PadicInt.toZModPow m (v.1 i)
  have hφ_cont : Continuous φ := continuous_pi fun i ↦ htoZModPow_cont.comp ((continuous_apply i).comp continuous_subtype_val)
  let A : Set (ℙ ℚ_[p] (Fin 3 → ℚ_[p])) :=
    {L | ∃ v : UnimodularPadic3 p, unimodularToProj v = L ∧ ∃ c : ℤ_[p]ˣ, φ v = (fun i ↦ PadicInt.toZModPow m (c : ℤ_[p]) * φ v₁ i)}
  have hpre : unimodularToProj ⁻¹' A = ⋃ c : ZMod (p ^ m), ⋃ (_ : IsUnit c), φ ⁻¹' {fun i ↦ c * φ v₁ i} := by
    ext v; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_singleton_iff, A]
    refine ⟨fun ⟨w, hw, c, hwc⟩ ↦ ?_, fun ⟨c, hc, hvc⟩ ↦ ?_⟩
    · obtain ⟨dZ, hvw⟩ := unimodular_unit_of_proj_eq hw
      refine ⟨PadicInt.toZModPow m (((dZ⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * (c : ℤ_[p])), ((dZ⁻¹ * c).isUnit).map _, by
        ext i; dsimp only [φ]
        rw [show v.1 i = ((dZ⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * w.1 i by
          rw [← hvw i, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]]
        have hwi := congrFun hwc i; dsimp only [φ] at hwi; rw [map_mul, hwi, map_mul]; ring⟩
    · let u_int : ℤ := (c.val : ℤ); have hu_int : (u_int : ZMod (p ^ m)) = c := by simp [u_int]
      have hcop : ¬ ((p : ℤ) ∣ u_int) := fun ⟨k, hk⟩ ↦ by
        have hunit_p : IsUnit (p : ZMod (p ^ m)) := isUnit_of_dvd_unit ⟨(k : ZMod (p ^ m)), by
          rw [← hu_int, hk, Int.cast_mul, Int.cast_natCast]⟩ hc
        have hdvd1 : p ^ m ∣ 1 := by
          rw [← ZMod.natCast_eq_zero_iff, Nat.cast_one]
          exact (isUnit_zero_iff.mp (by simpa [← Nat.cast_pow, ZMod.natCast_self] using hunit_p.pow m)).symm
        exact absurd (Nat.le_of_dvd one_pos hdvd1) (not_le_of_gt (one_lt_pow₀ (Fact.out : p.Prime).one_lt (by omega)))
      have hu_unit : IsUnit (u_int : ℤ_[p]) := PadicInt.isUnit_iff.mpr <| (PadicInt.norm_le_one _).antisymm <|
        not_lt.mp fun h ↦ hcop ((PadicInt.norm_int_lt_one_iff_dvd u_int).mp h)
      exact ⟨v, rfl, hu_unit.unit, by rw [hvc]; ext i; simp [hu_int]⟩
  have hclopen_pre : IsClopen (unimodularToProj ⁻¹' A) := by
    rw [hpre]; exact isClopen_iUnion_of_finite fun c ↦ isClopen_iUnion_of_finite fun _ ↦
      (isClopen_discrete {fun i ↦ c * φ v₁ i}).preimage hφ_cont
  have hclopen : IsClopen A := ⟨isQuotientMap_unimodularToProj.isClosed_preimage.mp hclopen_pre.isClosed,
    isQuotientMap_unimodularToProj.isOpen_preimage.mp hclopen_pre.isOpen⟩
  refine ⟨A, Aᶜ, hclopen.isOpen, hclopen.isClosed.isOpen_compl, ⟨v₁, rfl, 1, by ext i; simp [φ]⟩,
    ?_, (Set.union_compl_self A).symm.subset, disjoint_compl_right⟩
  rintro ⟨w, hw, c, hwc⟩; obtain ⟨dZ, hdw⟩ := unimodular_unit_of_proj_eq hw; obtain ⟨i, hi⟩ := hn (dZ⁻¹ * c)
  have hmod : PadicInt.toZModPow m (((dZ⁻¹ * c : ℤ_[p]ˣ) : ℤ_[p]) * v₁.1 i - v₂.1 i) = 0 := by
    have hi' := congrFun hwc i; dsimp only [φ] at hi'
    rw [map_sub, map_mul, sub_eq_zero, show v₂.1 i = ((dZ⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * w.1 i by
      rw [← hdw i, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul],
      map_mul, Units.val_mul, map_mul, hi']; ring
  have hmem : ((dZ⁻¹ * c : ℤ_[p]ˣ) : ℤ_[p]) * v₁.1 i - v₂.1 i ∈ Ideal.span {((p : ℤ_[p]) ^ m)} := by
    rwa [← PadicInt.ker_toZModPow m]
  exact hi.not_ge (((PadicInt.norm_le_pow_iff_mem_span_pow _ _).mpr hmem).trans
    (zpow_le_zpow_right₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le) (by lia)))

/-- `ℤ_[p]` has unique division by positive integers. -/
instance instHasUniqueDivPadicInt (p : ℕ) [Fact p.Prime] : HasUniqueDiv ℤ_[p] :=
  HasUniqueDiv.of_isTorsionFree ℤ ℤ_[p]

/-- Every power of the maximal ideal of `ℤ_[p]` equals the span of `p ^ k`, which consists
precisely of elements with `‖x‖ ≤ p ^ (-k)`. -/
theorem mem_maximalIdeal_pow_iff_norm_coe_le (p : ℕ) [Fact p.Prime] (k : ℕ) (x : ℤ_[p]) :
    x ∈ maximalIdeal ℤ_[p] ^ k ↔ ‖(x : ℚ_[p])‖ ≤ (p : ℝ) ^ (-(k : ℤ)) := by
  rw [_root_.PadicInt.maximalIdeal_eq_span_p, Ideal.span_singleton_pow,
    ← PadicInt.norm_le_pow_iff_mem_span_pow, PadicInt.norm_def]

/-- The topology on `ℤ_[p]` is the `(maximalIdeal ℤ_[p])`-adic topology. -/
theorem isAdic_maximalIdeal_padicInt (p : ℕ) [hp : Fact p.Prime] :
    IsAdic (maximalIdeal ℤ_[p]) := by
  rw [isAdic_iff]
  refine ⟨fun n ↦ ?_, fun s hs ↦ ?_⟩
  · have heq : ((maximalIdeal ℤ_[p] ^ n : Ideal ℤ_[p]) : Set ℤ_[p]) =
        Metric.closedBall (0 : ℤ_[p]) ((p : ℝ) ^ (-(n : ℤ))) := by
      ext x; rw [SetLike.mem_coe, mem_maximalIdeal_pow_iff_norm_coe_le, Metric.mem_closedBall,
        dist_zero_right, PadicInt.norm_def]
    rw [heq]; exact IsUltrametricDist.isOpen_closedBall 0 (zpow_ne_zero _ (by exact_mod_cast hp.out.ne_zero))
  · obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hs
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε
      (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt : (1 : ℝ) < p))
    refine ⟨n, fun x hx ↦ hball ?_⟩
    rw [Metric.mem_ball, dist_zero_right, PadicInt.norm_def]
    exact ((mem_maximalIdeal_pow_iff_norm_coe_le p n x).mp hx).trans_lt
      (by simpa [zpow_neg, zpow_natCast, inv_pow] using hn)

instance instIsLinearTopologyPadicInt (p : ℕ) [Fact p.Prime] : IsLinearTopology ℤ_[p] ℤ_[p] :=
  (isAdic_maximalIdeal_padicInt p).isLinearTopology

/-- Every positive power of the maximal ideal of `ℤ_[p]` is adic. -/
theorem isAdic_maximalIdeal_pow (p : ℕ) [Fact p.Prime] {k : ℕ} (hk : 0 < k) :
    IsAdic (maximalIdeal ℤ_[p] ^ k) :=
  is_ideal_adic_pow (isAdic_maximalIdeal_padicInt p) hk

/-- `x ∈ maximalIdeal ℤ_[p] ^ k` implies `‖(x : ℚ_[p])‖ ≤ p^(-k)`. -/
theorem norm_coe_le_of_mem_maximalIdeal_pow {p k : ℕ} [Fact p.Prime] {x : ℤ_[p]}
    (hx : x ∈ maximalIdeal ℤ_[p] ^ k) : ‖(x : ℚ_[p])‖ ≤ (p : ℝ) ^ (-(k : ℤ)) :=
  (mem_maximalIdeal_pow_iff_norm_coe_le p k x).mp hx

/-- For a nonzero natural number `n`, `‖(n : ℚ_[p])‖ = p ^ (-padicValNat p n)`. -/
theorem padic_norm_natCast_eq_zpow {p : ℕ} [Fact p.Prime] {n : ℕ} (hn : n ≠ 0) :
    ‖(n : ℚ_[p])‖ = (p : ℝ) ^ (-(padicValNat p n : ℤ)) :=
  Padic.norm_natCast_eq_zpow hn

/-- For nonzero `x : ℚ_[p]` and `m : ℤ`, `‖x‖ ≤ p^(-m)` iff `m ≤ x.valuation`. -/
theorem padic_norm_le_zpow_iff_le_valuation {p : ℕ} [Fact p.Prime] {x : ℚ_[p]} (hx : x ≠ 0)
    (m : ℤ) : ‖x‖ ≤ (p : ℝ) ^ (-m) ↔ m ≤ x.valuation := by
  rw [Padic.norm_eq_zpow_neg_valuation hx,
    zpow_le_zpow_iff_right₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)]
  lia

/-- For nonzero `x : ℚ_[p]` and `m : ℤ`, `‖x‖ = p^(-m)` iff `x.valuation = m`. -/
theorem padic_norm_eq_zpow_iff_valuation_eq {p : ℕ} [Fact p.Prime] {x : ℚ_[p]} (hx : x ≠ 0)
    (m : ℤ) : ‖x‖ = (p : ℝ) ^ (-m) ↔ x.valuation = m := by
  rw [Padic.norm_eq_zpow_neg_valuation hx,
    zpow_right_inj₀ (by exact_mod_cast (Fact.out : p.Prime).pos)
      (by exact_mod_cast (Fact.out : p.Prime).ne_one)]
  lia

/-- For `x : ℚ_[p]`, `Padic.mulValuation x ≤ 1 ↔ ‖x‖ ≤ 1`. -/
theorem mulValuation_le_one_iff_norm_le_one {p : ℕ} [Fact p.Prime] (x : ℚ_[p]) :
    Padic.mulValuation x ≤ 1 ↔ ‖x‖ ≤ 1 := by
  rw [← not_lt, ← not_lt, ← map_one (Padic.mulValuation (p := p)),
    ← (norm_one : ‖(1 : ℚ_[p])‖ = 1), Padic.norm_lt_norm_iff_mulValuation_lt]

/-- For `x : ℚ_[p]`, `1 < Padic.mulValuation x ↔ 1 < ‖x‖`. -/
theorem one_lt_mulValuation_iff_one_lt_norm {p : ℕ} [Fact p.Prime] (x : ℚ_[p]) :
    1 < Padic.mulValuation x ↔ 1 < ‖x‖ := by
  rw [← map_one (Padic.mulValuation (p := p)), ← (norm_one : ‖(1 : ℚ_[p])‖ = 1),
    Padic.norm_lt_norm_iff_mulValuation_lt]

/-- An integral curve `W : WeierstrassCurve ℤ_[p]` induces an integral model of `W ⁄ ℚ_[p]` over
`(Padic.mulValuation (p := p)).valuationSubring`. -/
instance instIsIntegralMulValuation {p : ℕ} [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) :
    WeierstrassCurve.IsIntegral (Padic.mulValuation (p := p)).valuationSubring
      (W ⁄ ℚ_[p]).toAffine := by
  let f : ℤ_[p] →+* (Padic.mulValuation (p := p)).valuationSubring :=
    { toFun := fun z ↦ ⟨(z : ℚ_[p]), (mulValuation_le_one_iff_norm_le_one _).mpr z.2⟩
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  refine ⟨W.map f, by ext <;> rfl⟩

/-- In `ℚ_[p]`, a summable series whose terms all have norm `≤ C` has sum of norm `≤ C`. -/
theorem norm_tsum_le_of_forall_norm_le {p : ℕ} [Fact p.Prime] {g : ℕ → ℚ_[p]}
    (hg : Summable g) {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ n, ‖g n‖ ≤ C) :
    ‖∑' n, g n‖ ≤ C := by
  have htend : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, g n) atTop (𝓝 (∑' n, g n)) :=
    hg.hasSum.tendsto_sum_nat
  have hfin : ∀ N : ℕ, ∑ n ∈ Finset.range N, g n ∈ Metric.closedBall (0 : ℚ_[p]) C := fun N ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hC fun n _ ↦ hbound n
  simpa [Metric.mem_closedBall, dist_zero_right] using
    Metric.isClosed_closedBall.mem_of_tendsto htend (Eventually.of_forall hfin)

/-- Every power of the maximal ideal of `ℤ_[p]` is clopen in `ℤ_[p]`. -/
theorem isClopen_maximalIdeal_pow {p : ℕ} [Fact p.Prime] (k : ℕ) :
    IsClopen ((maximalIdeal ℤ_[p] ^ k : Ideal ℤ_[p]) : Set ℤ_[p]) := by
  have hopen : IsOpen ((maximalIdeal ℤ_[p] ^ k : Ideal ℤ_[p]).toAddSubgroup : Set ℤ_[p]) := by
    rw [show ((maximalIdeal ℤ_[p] ^ k : Ideal ℤ_[p]).toAddSubgroup : Set ℤ_[p]) =
        Metric.closedBall (0 : ℤ_[p]) ((p : ℝ) ^ (-(k : ℤ))) from by
      ext x; change x ∈ maximalIdeal ℤ_[p] ^ k ↔ _
      rw [mem_maximalIdeal_pow_iff_norm_coe_le, Metric.mem_closedBall, dist_zero_right, PadicInt.norm_def]]
    exact IsUltrametricDist.isOpen_closedBall 0 (zpow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero))
  exact ⟨AddSubgroup.isClosed_of_isOpen _ hopen, hopen⟩

/-- An element `z : ℤ_[p]` topologically generates `ℤ_[p]` iff `z` is a unit. -/
theorem dense_range_zsmul_padicInt_iff {p : ℕ} [Fact p.Prime] (z : ℤ_[p]) :
    Dense (Set.range (fun n : ℤ ↦ n • z)) ↔ IsUnit z := by
  constructor
  · intro hd; by_contra hnu
    have hsub : Set.range (fun n : ℤ ↦ n • z) ⊆ (maximalIdeal ℤ_[p] : Set ℤ_[p]) := by
      rintro _ ⟨n, rfl⟩; dsimp only; rw [zsmul_eq_mul]
      exact (maximalIdeal ℤ_[p]).mul_mem_left (n : ℤ_[p]) ((IsLocalRing.mem_maximalIdeal (R := ℤ_[p]) z).mpr hnu)
    have hcl : IsClosed (maximalIdeal ℤ_[p] : Set ℤ_[p]) := by
      simpa using (isClopen_maximalIdeal_pow (p := p) 1).isClosed
    exact (maximalIdeal.isMaximal ℤ_[p]).ne_top ((Ideal.eq_top_iff_one _).mpr (hcl.closure_subset_iff.mpr hsub (hd 1)))
  · intro hz
    let hu : Homeomorph ℤ_[p] ℤ_[p] :=
      { toFun := fun x ↦ z * x
        invFun := fun x ↦ ((hz.unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * x
        left_inv := fun x ↦ by simp [← mul_assoc]
        right_inv := fun x ↦ by simp [← mul_assoc]
        continuous_toFun := continuous_const_mul _
        continuous_invFun := continuous_const_mul _ }
    have himg : Set.range (fun n : ℤ ↦ n • z) = hu '' Set.range ((↑) : ℤ → ℤ_[p]) := by
      ext y; simp [hu, zsmul_eq_mul, mul_comm]
    intro x
    rw [himg, ← hu.image_closure, PadicInt.denseRange_intCast.closure_eq, Set.image_univ, hu.surjective.range_eq]
    trivial

private lemma dense_range_zsmul_equiv_iff {A B : Type*} [AddGroup A] [AddGroup B]
    [TopologicalSpace A] [TopologicalSpace B] (e : A ≃ₜ+ B) (P : A) :
    Dense (Set.range (fun n : ℤ ↦ n • P)) ↔ Dense (Set.range (fun n : ℤ ↦ n • e P)) := by
  let H := e.toHomeomorph
  have himg : Set.range (fun n : ℤ ↦ n • e P) = H '' Set.range (fun n : ℤ ↦ n • P) := by
    ext y; constructor
    · rintro ⟨n, rfl⟩; exact ⟨n • P, ⟨n, rfl⟩, map_zsmul e n P⟩
    · rintro ⟨Q, ⟨n, rfl⟩, rfl⟩; exact ⟨n, (map_zsmul e n P).symm⟩
  rw [himg]
  constructor <;> intro h x
  · rw [← H.image_closure, h.closure_eq, Set.image_univ, H.surjective.range_eq]; trivial
  · exact H.injective.mem_set_image.mp (by rw [H.image_closure, h.closure_eq]; trivial)

end PadicHelpers

/-! ## Section 1: Topology of `W.toAffine.Point` over `ℚ_[p]` -/

section PointTopology

variable {p : ℕ} [Fact p.Prime]

/-- `pointToProj W` is injective. -/
theorem pointToProj_injective (W : WeierstrassCurve ℚ_[p]) :
    Function.Injective (pointToProj W) := by
  intro P Q hPQ
  cases P with
  | zero =>
    cases Q with
    | zero => rfl
    | some x y h =>
      exfalso
      obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff ℚ_[p] _ _ _ _).mp hPQ
      have h2 := congrFun hc 2
      simp [Units.smul_def] at h2
  | some x₁ y₁ h₁ =>
    cases Q with
    | zero =>
      exfalso
      obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff ℚ_[p] _ _ _ _).mp hPQ
      have h2 := congrFun hc 2
      simp at h2
    | some x₂ y₂ h₂ =>
      obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff ℚ_[p] _ _ _ _).mp hPQ
      have h2 := congrFun hc 2
      have hc1 : (c : ℚ_[p]) = 1 := by simpa [Units.smul_def] using h2
      have h0 : x₂ = x₁ := by simpa [Units.smul_def, hc1] using congrFun hc 0
      have h1 : y₂ = y₁ := by simpa [Units.smul_def, hc1] using congrFun hc 1
      simp [h0, h1]

/-- `pointToProj W` is a topological embedding. -/
theorem isEmbedding_pointToProj (W : WeierstrassCurve ℚ_[p]) :
    Topology.IsEmbedding (pointToProj W) :=
  (pointToProj_injective W).isEmbedding_induced

@[continuity, fun_prop]
theorem continuous_pointToProj (W : WeierstrassCurve ℚ_[p]) : Continuous (pointToProj W) :=
  (isEmbedding_pointToProj W).continuous

/-- `W.toAffine.Point` is Hausdorff. -/
theorem t2Space_padicPoint (W : WeierstrassCurve ℚ_[p]) : T2Space W.toAffine.Point :=
  (isEmbedding_pointToProj W).t2Space

instance instT2SpacePadicPoint (W : WeierstrassCurve ℚ_[p]) : T2Space W.toAffine.Point :=
  t2Space_padicPoint W

/-- `W.toAffine.Point` is totally disconnected. -/
theorem totallyDisconnectedSpace_padicPoint (W : WeierstrassCurve ℚ_[p]) :
    TotallyDisconnectedSpace W.toAffine.Point :=
  ⟨(isEmbedding_pointToProj W).isTotallyDisconnected
    (isTotallyDisconnected_of_totallyDisconnectedSpace _)⟩

instance instTotallyDisconnectedSpacePadicPoint (W : WeierstrassCurve ℚ_[p]) :
    TotallyDisconnectedSpace W.toAffine.Point :=
  totallyDisconnectedSpace_padicPoint W

/-- For an elliptic curve `W : WeierstrassCurve ℚ_[p]`, the image of `pointToProj W` is closed
in `ℙ²(ℚ_[p])`. -/
theorem isClosed_range_pointToProj (W : WeierstrassCurve ℚ_[p]) [W.IsElliptic] :
    IsClosed (Set.range (pointToProj W)) := by
  rw [← isQuotientMap_unimodularToProj.isClosed_preimage]
  have hpre : unimodularToProj ⁻¹' Set.range (pointToProj W) =
      {v : UnimodularPadic3 p | W.toProjective.Equation (fun i ↦ (v.1 i : ℚ_[p]))} := by
    ext v; simp only [Set.mem_preimage, Set.mem_range, Set.mem_ofPred_eq, unimodularToProj]
    refine ⟨fun ⟨P, hP⟩ ↦ ?_, fun heq ↦ ?_⟩
    · dsimp only [pointToProj] at hP
      cases P with
      | zero =>
        obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff ℚ_[p] _ _ _ _).mp hP
        exact (WeierstrassCurve.Projective.equation_smul _ c.isUnit).mp
          (by rw [← Units.smul_def, funext fun i ↦ congrFun hc i]; exact WeierstrassCurve.Projective.equation_zero)
      | some x y h =>
        obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff ℚ_[p] _ _ _ _).mp hP
        exact (WeierstrassCurve.Projective.equation_smul _ c.isUnit).mp
          (by rw [← Units.smul_def, funext fun i ↦ congrFun hc i]; exact (WeierstrassCurve.Projective.equation_some x y).mpr h.left)
    · by_cases hz : ((v.1 2 : ℤ_[p]) : ℚ_[p]) = 0
      · have hx0 : ((v.1 0 : ℤ_[p]) : ℚ_[p]) = 0 := WeierstrassCurve.Projective.X_eq_zero_of_Z_eq_zero heq hz
        have hy0 : ((v.1 1 : ℤ_[p]) : ℚ_[p]) ≠ 0 := fun hy ↦
          unimodular_coe_ne_zero v (by ext i; fin_cases i <;> simp [hx0, hy, hz])
        refine ⟨0, ?_⟩
        dsimp only [pointToProj]; rw [eq_comm, Projectivization.mk_eq_mk_iff]
        exact ⟨Units.mk0 ((v.1 1 : ℤ_[p]) : ℚ_[p]) hy0, by ext i; fin_cases i <;> simp [Units.smul_def, hx0, hz]⟩
      · have hns := WeierstrassCurve.Affine.equation_iff_nonsingular.mp
          ((WeierstrassCurve.Projective.equation_of_Z_ne_zero hz).mp heq)
        refine ⟨.some _ _ hns, ?_⟩
        dsimp only [pointToProj]; rw [eq_comm, Projectivization.mk_eq_mk_iff]
        exact ⟨Units.mk0 ((v.1 2 : ℤ_[p]) : ℚ_[p]) hz, by ext i; fin_cases i <;> simp [Units.smul_def, mul_div_cancel₀ _ hz]⟩
  rw [hpre]
  exact isClosed_eq ((MvPolynomial.continuous_eval W.toProjective.polynomial).comp
    (continuous_pi fun i ↦ continuous_subtype_val.comp ((continuous_apply i).comp continuous_subtype_val))) continuous_const

/-- `pointToProj W` is a closed embedding when `W.IsElliptic`. -/
theorem isClosedEmbedding_pointToProj (W : WeierstrassCurve ℚ_[p]) [W.IsElliptic] :
    Topology.IsClosedEmbedding (pointToProj W) :=
  ⟨isEmbedding_pointToProj W, isClosed_range_pointToProj W⟩

/-- For an elliptic curve `W : WeierstrassCurve ℚ_[p]`, `W.toAffine.Point` is compact. -/
theorem compactSpace_padicPoint (W : WeierstrassCurve ℚ_[p]) [W.IsElliptic] :
    CompactSpace W.toAffine.Point :=
  (isClosedEmbedding_pointToProj W).compactSpace

instance instCompactSpacePadicPoint (W : WeierstrassCurve ℚ_[p]) [W.IsElliptic] :
    CompactSpace W.toAffine.Point :=
  compactSpace_padicPoint W

/-- Negation on `W.toAffine.Point` is continuous. -/
theorem continuous_padicPoint_neg (W : WeierstrassCurve ℚ_[p]) :
    Continuous (fun P : W.toAffine.Point ↦ -P) := by
  rw [(isEmbedding_pointToProj W).continuous_iff]
  let f : (Fin 3 → ℚ_[p]) →ₗ[ℚ_[p]] (Fin 3 → ℚ_[p]) :=
    { toFun := fun v ↦ ![v 0, -v 1 - W.a₁ * v 0 - W.a₃ * v 2, v 2]
      map_add' := fun v w ↦ by ext i; (fin_cases i <;> simp); ring
      map_smul' := fun c v ↦ by ext i; (fin_cases i <;> simp); ring }
  have hf_inj : Function.Injective f := fun v w hvw ↦ by
    have h0 : v 0 = w 0 := by simpa [f] using congrFun hvw 0
    have h2 : v 2 = w 2 := by simpa [f] using congrFun hvw 2
    have h1_raw : -v 1 - W.a₁ * v 0 - W.a₃ * v 2 = -w 1 - W.a₁ * w 0 - W.a₃ * w 2 := by
      simpa [f] using congrFun hvw 1
    have h1 : v 1 = w 1 := by linear_combination -h1_raw - W.a₁ * h0 - W.a₃ * h2
    ext i; fin_cases i <;> assumption
  have hcomp : pointToProj W ∘ (fun P : W.toAffine.Point ↦ -P) =
      Projectivization.map f hf_inj ∘ pointToProj W := by
    ext P : 1
    cases P with
    | zero =>
      have hneg0 : (-WeierstrassCurve.Affine.Point.zero : W.toAffine.Point) = .zero := neg_zero
      dsimp only [Function.comp_apply]
      rw [hneg0]; dsimp only [pointToProj, Projectivization.map_mk]
      rw [Projectivization.mk_eq_mk_iff]
      refine ⟨Units.mk0 (-1 : ℚ_[p]) (by norm_num), ?_⟩
      ext i; fin_cases i <;> simp [f, Units.smul_def]
    | some x y h =>
      simp only [Function.comp_apply, WeierstrassCurve.Affine.Point.neg_some, pointToProj,
        Projectivization.map_mk]
      exact proj_mk_congr _ _ (by ext i; fin_cases i <;> simp [f, WeierstrassCurve.Affine.negY])
  rw [hcomp]
  have hf_cont : Continuous f := continuous_pi fun i ↦ by
    fin_cases i
    · exact continuous_apply 0
    · exact ((continuous_apply 1).neg.sub (continuous_const.mul (continuous_apply 0))).sub
        (continuous_const.mul (continuous_apply 2))
    · exact continuous_apply 2
  exact (Projectivization.continuous_map hf_inj hf_cont).comp (continuous_pointToProj W)

instance instContinuousNegPadicPoint (W : WeierstrassCurve ℚ_[p]) :
    ContinuousNeg W.toAffine.Point :=
  ⟨continuous_padicPoint_neg W⟩

/-! ### Standard Affine Charts & Explicit Valuation Neighborhoods of `0` -/

private lemma isOpen_proj_rep_ne_zero (i : Fin 3) :
    IsOpen {L : ℙ ℚ_[p] (Fin 3 → ℚ_[p]) | L.rep i ≠ 0} := by
  rw [← Projectivization.isOpenQuotientMap_mk'.isQuotientMap.isOpen_preimage]
  have hpre : Projectivization.mk' ℚ_[p] ⁻¹' {L : ℙ ℚ_[p] (Fin 3 → ℚ_[p]) | L.rep i ≠ 0} =
      {v : {v : Fin 3 → ℚ_[p] // v ≠ 0} | v.1 i ≠ 0} := by
    ext v
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Projectivization.mk'_eq_mk]
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff ℚ_[p] _ _ _ v.2).mp
      (Projectivization.mk_rep (Projectivization.mk ℚ_[p] v.1 v.2))
    have hci := congrFun hc i
    simp only [Units.smul_def, Pi.smul_apply, smul_eq_mul] at hci
    rw [← hci]; simp [c.ne_zero]
  rw [hpre]
  exact isOpen_ne_fun ((continuous_apply i).comp continuous_subtype_val) continuous_const

private noncomputable def projDehomog (i j k : Fin 3) :
    {L : ℙ ℚ_[p] (Fin 3 → ℚ_[p]) | L.rep i ≠ 0} → ℚ_[p] × ℚ_[p] :=
  fun L ↦ (L.1.rep j / L.1.rep i, L.1.rep k / L.1.rep i)

private lemma mem_proj_rep_ne_zero_mk {i : Fin 3} (v : Fin 3 → ℚ_[p]) (hv : v ≠ 0) (hvi : v i ≠ 0) :
    Projectivization.mk ℚ_[p] v hv ∈ {L : ℙ ℚ_[p] (Fin 3 → ℚ_[p]) | L.rep i ≠ 0} := by
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff ℚ_[p] _ _ _ hv).mp
    (Projectivization.mk_rep (Projectivization.mk ℚ_[p] v hv))
  have hci := congrFun hc i; simp only [Units.smul_def, Pi.smul_apply, smul_eq_mul] at hci
  change _ ≠ 0; rw [← hci]; exact mul_ne_zero c.ne_zero hvi

private lemma projDehomog_mk {i j k : Fin 3} (v : Fin 3 → ℚ_[p]) (hv : v ≠ 0) (hvi : v i ≠ 0) :
    projDehomog i j k ⟨Projectivization.mk ℚ_[p] v hv,
      mem_proj_rep_ne_zero_mk v hv hvi⟩ = (v j / v i, v k / v i) := by
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff ℚ_[p] _ _ _ hv).mp
    (Projectivization.mk_rep (Projectivization.mk ℚ_[p] v hv))
  have hi := congrFun hc i; have hj := congrFun hc j; have hk := congrFun hc k
  simp only [Units.smul_def, Pi.smul_apply, smul_eq_mul] at hi hj hk
  dsimp only [projDehomog]; rw [← hi, ← hj, ← hk]
  ext <;> field_simp [c.ne_zero, hvi]

private lemma continuous_projDehomog (i j k : Fin 3) :
    Continuous (projDehomog (p := p) i j k) := by
  rw [continuous_def]
  intro B hB
  let U : Set {v : Fin 3 → ℚ_[p] // v ≠ 0} := {v | v.1 i ≠ 0 ∧ (v.1 j / v.1 i, v.1 k / v.1 i) ∈ B}
  have hU_open : IsOpen U := by
    have h1 : IsOpen {v : {v : Fin 3 → ℚ_[p] // v ≠ 0} | v.1 i ≠ 0} :=
      isOpen_ne_fun ((continuous_apply i).comp continuous_subtype_val) continuous_const
    have hcont : ContinuousOn (fun v : {v : Fin 3 → ℚ_[p] // v ≠ 0} ↦ (v.1 j / v.1 i, v.1 k / v.1 i))
        {v | v.1 i ≠ 0} :=
      (((continuous_apply j).comp continuous_subtype_val).continuousOn.div
        ((continuous_apply i).comp continuous_subtype_val).continuousOn
        fun (v : {v : Fin 3 → ℚ_[p] // v ≠ 0}) hv ↦ hv).prodMk
        (((continuous_apply k).comp continuous_subtype_val).continuousOn.div
          ((continuous_apply i).comp continuous_subtype_val).continuousOn
          fun (v : {v : Fin 3 → ℚ_[p] // v ≠ 0}) hv ↦ hv)
    exact hcont.isOpen_inter_preimage h1 hB
  have himg : Subtype.val '' (projDehomog (p := p) i j k ⁻¹' B) = Projectivization.mk' ℚ_[p] '' U := by
    ext L; constructor
    · rintro ⟨⟨L, hL⟩, hLB, rfl⟩
      refine ⟨⟨L.rep, L.rep_ne_zero⟩, ⟨hL, by simpa [projDehomog] using hLB⟩, Projectivization.mk_rep L⟩
    · rintro ⟨⟨v, hv⟩, ⟨hvi, hvB⟩, rfl⟩
      refine ⟨⟨_, mem_proj_rep_ne_zero_mk v hv hvi⟩, ?_, rfl⟩
      rw [Set.mem_preimage]
      simpa [Projectivization.mk'_eq_mk, projDehomog_mk (p := p) v hv hvi] using hvB
  exact Topology.IsEmbedding.subtypeVal.isOpen_iff.mpr
    ⟨_, Projectivization.isOpenQuotientMap_mk'.isOpenMap _ hU_open,
      by rw [← himg, Set.preimage_image_eq _ Subtype.val_injective]⟩

/-- The affine part `W(ℚ_p) \ {0}` is open in `W(ℚ_p)`. -/
theorem isOpen_ne_zero_padicPoint (W : WeierstrassCurve ℚ_[p]) :
    IsOpen {P : W.toAffine.Point | P ≠ 0} :=
  isOpen_compl_singleton

/-- `WeierstrassCurve.Affine.Point.some` is continuous on the nonsingular locus. -/
theorem continuous_affineSome (W : WeierstrassCurve ℚ_[p]) :
    Continuous (fun q : {q : ℚ_[p] × ℚ_[p] // W.toAffine.Nonsingular q.1 q.2} ↦
      (WeierstrassCurve.Affine.Point.some q.1.1 q.1.2 q.2 : W.toAffine.Point)) := by
  rw [(isEmbedding_pointToProj W).continuous_iff]
  simpa only [Function.comp_def, pointToProj] using
    Projectivization.continuous_mk (K := ℚ_[p])
      (continuous_pi fun i ↦ by
        fin_cases i
        · exact continuous_fst.comp continuous_subtype_val
        · exact continuous_snd.comp continuous_subtype_val
        · exact continuous_const)
      (fun q ↦ Kummer.vec_xy1_ne_zero q.1.1 q.1.2)

lemma nonsingular_xCoord_yCoord {W : WeierstrassCurve ℚ_[p]}
    {P : W.toAffine.Point} (hP : P ≠ 0) :
    W.toAffine.Nonsingular P.xCoord P.yCoord := by
  obtain ⟨x, y, h, rfl⟩ := WeierstrassCurve.Affine.Point.exists_eq_some_of_ne_zero hP
  simpa using h

/-- The affine chart `(x, y) ↦ Point.some x y h` gives a homeomorphism onto `{P | P ≠ 0}`. -/
noncomputable def affineChartHomeomorph (W : WeierstrassCurve ℚ_[p]) :
    {q : ℚ_[p] × ℚ_[p] // W.toAffine.Nonsingular q.1 q.2} ≃ₜ {P : W.toAffine.Point | P ≠ 0} :=
  { toFun := fun q ↦ ⟨.some q.1.1 q.1.2 q.2, fun h ↦ by cases h⟩
    invFun := fun P ↦ ⟨(P.1.xCoord, P.1.yCoord), nonsingular_xCoord_yCoord P.2⟩
    left_inv := fun q ↦ by ext <;> simp
    right_inv := fun P ↦ by
      ext; obtain ⟨x, y, h, hP⟩ := WeierstrassCurve.Affine.Point.exists_eq_some_of_ne_zero P.2; simp [hP]
    continuous_toFun := (continuous_affineSome W).subtype_mk _
    continuous_invFun := by
      refine Continuous.subtype_mk ?_ _
      let map₂ : {P : W.toAffine.Point | P ≠ 0} → {L : ℙ ℚ_[p] (Fin 3 → ℚ_[p]) | L.rep 2 ≠ 0} :=
        fun P ↦ ⟨pointToProj W P.1, by
          obtain ⟨x, y, h, hP⟩ := WeierstrassCurve.Affine.Point.exists_eq_some_of_ne_zero P.2
          rw [hP, pointToProj]; exact mem_proj_rep_ne_zero_mk ![x, y, 1] (Kummer.vec_xy1_ne_zero x y) one_ne_zero⟩
      have heq : (fun P : {P : W.toAffine.Point | P ≠ 0} ↦ (P.1.xCoord, P.1.yCoord)) =
          (projDehomog (p := p) 2 0 1) ∘ map₂ := by
        ext P <;>
        · obtain ⟨x, y, h, hP⟩ := WeierstrassCurve.Affine.Point.exists_eq_some_of_ne_zero P.2
          have hp := projDehomog_mk (p := p) (i := 2) (j := 0) (k := 1) ![x, y, 1]
            (Kummer.vec_xy1_ne_zero x y) one_ne_zero
          first | simpa [map₂, hP, pointToProj] using (congrArg Prod.fst hp).symm
                | simpa [map₂, hP, pointToProj] using (congrArg Prod.snd hp).symm
      rw [heq]
      exact (continuous_projDehomog 2 0 1).comp ((continuous_pointToProj W |>.comp continuous_subtype_val).subtype_mk _) }

/-- `xCoord` is continuous on `{P : W.toAffine.Point | P ≠ 0}`. -/
theorem continuousOn_xCoord_ne_zero (W : WeierstrassCurve ℚ_[p]) :
    ContinuousOn WeierstrassCurve.Affine.Point.xCoord {P : W.toAffine.Point | P ≠ 0} := by
  rw [continuousOn_iff_continuous_domRestrict]
  have h : {P : W.toAffine.Point | P ≠ 0}.domRestrict WeierstrassCurve.Affine.Point.xCoord =
      fun P ↦ ((affineChartHomeomorph W).symm P).1.1 := by
    ext P; obtain ⟨x, y, h, hP⟩ := WeierstrassCurve.Affine.Point.exists_eq_some_of_ne_zero P.2
    simp [affineChartHomeomorph, hP]
  rw [h]
  exact continuous_fst.comp (continuous_subtype_val.comp (affineChartHomeomorph W).symm.continuous)

/-- `yCoord` is continuous on `{P : W.toAffine.Point | P ≠ 0}`. -/
theorem continuousOn_yCoord_ne_zero (W : WeierstrassCurve ℚ_[p]) :
    ContinuousOn WeierstrassCurve.Affine.Point.yCoord {P : W.toAffine.Point | P ≠ 0} := by
  rw [continuousOn_iff_continuous_domRestrict]
  have h : {P : W.toAffine.Point | P ≠ 0}.domRestrict WeierstrassCurve.Affine.Point.yCoord =
      fun P ↦ ((affineChartHomeomorph W).symm P).1.2 := by
    ext P; obtain ⟨x, y, h, hP⟩ := WeierstrassCurve.Affine.Point.exists_eq_some_of_ne_zero P.2
    simp [affineChartHomeomorph, hP]
  rw [h]
  exact continuous_snd.comp (continuous_subtype_val.comp (affineChartHomeomorph W).symm.continuous)

/-- Explicit chart neighborhood basis of `0` on any `W : WeierstrassCurve ℚ_[p]`:
a set `S` is a neighborhood of `0` iff it contains `{0} ∪ {(x, y) | y ≠ 0 ∧ ‖x / y‖ ≤ p^(-n) ∧ ‖y⁻¹‖ ≤ p^(-n)}`
for some `n : ℕ`. -/
theorem mem_nhds_zero_padicPoint_iff (W : WeierstrassCurve ℚ_[p]) (S : Set W.toAffine.Point) :
    S ∈ 𝓝 (0 : W.toAffine.Point) ↔ ∃ n : ℕ,
      {P : W.toAffine.Point | P = 0 ∨ ∃ x y h, P = .some x y h ∧ y ≠ 0 ∧
        ‖x / y‖ ≤ (p : ℝ) ^ (-(n : ℤ)) ∧ ‖y⁻¹‖ ≤ (p : ℝ) ^ (-(n : ℤ))} ⊆ S := by
  let O₁ : Set (ℙ ℚ_[p] (Fin 3 → ℚ_[p])) := {L | L.rep 1 ≠ 0}
  have hO₁ : IsOpen O₁ := isOpen_proj_rep_ne_zero 1
  have h0_mem : pointToProj W 0 ∈ O₁ := mem_proj_rep_ne_zero_mk ![0, 1, 0] (Kummer.vec_010_ne_zero ℚ_[p]) one_ne_zero
  constructor
  · intro hS
    rw [(isEmbedding_pointToProj W).isInducing.nhds_eq_comap, Filter.mem_comap] at hS
    obtain ⟨T, hT, hTS⟩ := hS
    let chart : ℚ_[p] × ℚ_[p] → ℙ ℚ_[p] (Fin 3 → ℚ_[p]) := fun uw ↦
      Projectivization.mk ℚ_[p] ![uw.1, 1, uw.2] (fun h ↦ by have := congrFun h 1; simp at this)
    have hchart_cont : Continuous chart := Projectivization.continuous_mk
      (continuous_pi fun i ↦ by fin_cases i <;> [exact continuous_fst; exact continuous_const; exact continuous_snd]) _
    have hpre_uw : chart ⁻¹' T ∈ 𝓝 ((0 : ℚ_[p]), (0 : ℚ_[p])) :=
      hchart_cont.continuousAt.preimage_mem_nhds (by simpa [chart, pointToProj] using hT)
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hpre_uw
    obtain ⟨U₁, hU₁, U₂, hU₂, hU₁₂⟩ := hpre_uw
    obtain ⟨ε₁, hε₁, hB₁⟩ := Metric.mem_nhds_iff.mp hU₁
    obtain ⟨ε₂, hε₂, hB₂⟩ := Metric.mem_nhds_iff.mp hU₂
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (lt_min hε₁ hε₂)
      (inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt : (1 : ℝ) < p))
    refine ⟨n, fun P hP ↦ hTS ?_⟩
    rcases hP with rfl | ⟨x, y, h, rfl, hy, hxy, hyinv⟩
    · have h00 : ((0 : ℚ_[p]), (0 : ℚ_[p])) ∈ chart ⁻¹' T :=
        hU₁₂ ⟨hB₁ (Metric.mem_ball_self hε₁), hB₂ (Metric.mem_ball_self hε₂)⟩
      simpa [chart, pointToProj] using h00
    · have hpow : (p : ℝ) ^ (-(n : ℤ)) < min ε₁ ε₂ := by simpa [zpow_neg, zpow_natCast, ← inv_pow] using hn
      have hmem_uw : (x / y, y⁻¹) ∈ chart ⁻¹' T := hU₁₂ ⟨
        hB₁ (by rw [Metric.mem_ball, dist_zero_right]; exact hxy.trans_lt (hpow.trans_le (min_le_left _ _))),
        hB₂ (by rw [Metric.mem_ball, dist_zero_right]; exact hyinv.trans_lt (hpow.trans_le (min_le_right _ _)))⟩
      have hmk_eq : chart (x / y, y⁻¹) = pointToProj W (.some x y h) := by
        dsimp only [chart, pointToProj]; rw [eq_comm, Projectivization.mk_eq_mk_iff]
        exact ⟨Units.mk0 y hy, by ext i; fin_cases i <;> simp [Units.smul_def, mul_div_cancel₀ _ hy, mul_inv_cancel₀ hy]⟩
      simpa [hmk_eq] using hmem_uw
  · rintro ⟨n, hn⟩
    let U : Set O₁ := projDehomog (p := p) 1 0 2 ⁻¹'
      {uw : ℚ_[p] × ℚ_[p] | ‖uw.1‖ ≤ (p : ℝ) ^ (-(n : ℤ)) ∧ ‖uw.2‖ ≤ (p : ℝ) ^ (-(n : ℤ))}
    have hball : IsOpen {z : ℚ_[p] | ‖z‖ ≤ (p : ℝ) ^ (-(n : ℤ))} := by
      rw [show {z : ℚ_[p] | ‖z‖ ≤ (p : ℝ) ^ (-(n : ℤ))} = Metric.closedBall 0 ((p : ℝ) ^ (-(n : ℤ))) from by ext; simp [dist_zero_right]]
      exact IsUltrametricDist.isOpen_closedBall _ (zpow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero))
    have hU_open : IsOpen U := (continuous_projDehomog 1 0 2).isOpen_preimage _ ((hball.preimage continuous_fst).inter (hball.preimage continuous_snd))
    have hp0 := projDehomog_mk (p := p) (i := 1) (j := 0) (k := 2) ![0, 1, 0] (Kummer.vec_010_ne_zero ℚ_[p]) one_ne_zero
    have hU_mem : (⟨pointToProj W 0, h0_mem⟩ : O₁) ∈ U := by
      rw [Set.mem_preimage, show projDehomog (p := p) 1 0 2 ⟨pointToProj W 0, h0_mem⟩ = (0, 0) from by
        simpa [pointToProj] using hp0]
      exact ⟨by rw [norm_zero]; positivity, by rw [norm_zero]; positivity⟩
    refine Filter.mem_of_superset ((continuous_pointToProj W).continuousAt.preimage_mem_nhds
      ((hO₁.isOpenMap_subtype_val U hU_open).mem_nhds ⟨⟨pointToProj W 0, h0_mem⟩, hU_mem, rfl⟩)) ?_
    rintro P ⟨⟨L, hL⟩, hLU, hLP⟩; apply hn
    cases P with
    | zero => exact Or.inl rfl
    | some x y h =>
      right; dsimp only [pointToProj] at hLP
      obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff ℚ_[p] _ _ _ _).mp ((Projectivization.mk_rep L).trans hLP)
      have hc1 := congrFun hc 1; simp only [Units.smul_def, Pi.smul_apply, smul_eq_mul] at hc1
      have hy : y ≠ 0 := fun hy0 ↦ by subst hy0; simp at hc1; exact hL hc1.symm
      have hLU' : projDehomog (p := p) 1 0 2 ⟨L, hL⟩ = (x / y, y⁻¹) := by
        rw [show (⟨L, hL⟩ : O₁) = ⟨Projectivization.mk ℚ_[p] ![x, y, 1] (Kummer.vec_xy1_ne_zero x y),
            by simpa [← hLP] using hL⟩ from Subtype.ext hLP]
        simpa [one_div] using projDehomog_mk (p := p) (i := 1) (j := 0) (k := 2) ![x, y, 1] (Kummer.vec_xy1_ne_zero x y) hy
      rw [Set.mem_preimage] at hLU; change projDehomog (p := p) 1 0 2 ⟨L, hL⟩ ∈ _ at hLU; rw [hLU'] at hLU
      exact ⟨x, y, h, rfl, hy, hLU.1, hLU.2⟩

/-- On an integral curve `W : WeierstrassCurve ℤ_[p]`, `S ∈ 𝓝 0` iff it contains
`{P = 0 ∨ (1 < ‖x‖ ∧ n ≤ (-x / y).valuation)}` for some `n ≥ 1`. -/
theorem mem_nhds_zero_integral_iff (W : WeierstrassCurve ℤ_[p])
    (S : Set (W ⁄ ℚ_[p]).toAffine.Point) :
    S ∈ 𝓝 (0 : (W ⁄ ℚ_[p]).toAffine.Point) ↔ ∃ n : ℕ, 0 < n ∧
      {P : (W ⁄ ℚ_[p]).toAffine.Point | P = 0 ∨ ∃ x y h, P = .some x y h ∧
        1 < ‖x‖ ∧ (n : ℤ) ≤ (-x / y).valuation} ⊆ S := by
  rw [mem_nhds_zero_padicPoint_iff]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n + 1, Nat.succ_pos n, fun P hP ↦ hn ?_⟩
    rcases hP with rfl | ⟨x, y, h, rfl, hx1, hval⟩
    · exact Or.inl rfl
    · right
      have hvx : 1 < Padic.mulValuation x := (one_lt_mulValuation_iff_one_lt_norm x).mpr hx1
      have hvxy : Padic.mulValuation x < Padic.mulValuation y :=
        WeierstrassCurve.Affine.valuation_x_lt_valuation_y (Padic.mulValuation (p := p)) h.left hvx
      have hxlt : ‖x‖ < ‖y‖ := Padic.norm_lt_norm_iff_mulValuation_lt.mpr hvxy
      have hy1 : 1 < ‖y‖ := hx1.trans hxlt
      have hy0 : y ≠ 0 := norm_pos_iff.mp (one_pos.trans hy1)
      have hx0 : x ≠ 0 := norm_pos_iff.mp (one_pos.trans hx1)
      have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
      have hle_n : ‖x / y‖ ≤ (p : ℝ) ^ (-(n : ℤ)) := by
        rw [← norm_neg (x / y), ← neg_div]
        exact ((padic_norm_le_zpow_iff_le_valuation (div_ne_zero (neg_ne_zero.mpr hx0) hy0) _).mpr hval).trans
          (zpow_le_zpow_right₀ hp1 (by lia))
      have hyinv : ‖y⁻¹‖ ≤ (p : ℝ) ^ (-(n : ℤ)) := le_trans (by
        rw [norm_div, norm_inv, ← one_div]; exact div_le_div_of_nonneg_right hx1.le (norm_nonneg y)) hle_n
      exact ⟨x, y, h, rfl, hy0, hle_n, hyinv⟩
  · rintro ⟨n, hn, hS⟩
    refine ⟨n, fun P hP ↦ hS ?_⟩
    rcases hP with rfl | ⟨x, y, h, rfl, hy0, hxy, hyinv⟩
    · exact Or.inl rfl
    · right
      have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
      have hy1 : 1 < ‖y‖ := by
        have hp_gt1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
        have hle : ‖y⁻¹‖ ≤ (p : ℝ)⁻¹ := hyinv.trans (by simpa using zpow_le_zpow_right₀ hp1 (by lia : -(n : ℤ) ≤ -1))
        rw [norm_inv] at hle
        linarith [(inv_le_inv₀ (norm_pos_iff.mpr hy0) (by linarith)).mp hle]
      have hx1 : 1 < ‖x‖ := by
        by_contra hle; push Not at hle
        have hy_le := (mulValuation_le_one_iff_norm_le_one y).mp
          (WeierstrassCurve.Affine.valuation_y_le_one_of_valuation_x_le_one (Padic.mulValuation (p := p)) h.left
            ((mulValuation_le_one_iff_norm_le_one x).mpr hle))
        linarith
      have hx0 : x ≠ 0 := norm_pos_iff.mp (one_pos.trans hx1)
      exact ⟨x, y, h, rfl, hx1, (padic_norm_le_zpow_iff_le_valuation (div_ne_zero (neg_ne_zero.mpr hx0) hy0) _).mp
        (by simpa [neg_div] using hxy)⟩

/-! ### Continuity of Addition on `W.toAffine.Point` over `ℚ_[p]` -/

/-- Helper: `g : W₁.toAffine.Point → W₂.toAffine.Point` scaling `(X, Y) ↦ (c₂ * X, c₃ * Y)` and
`0 ↦ 0` is continuous over `ℚ_[p]`. -/
lemma continuous_of_diag_scale {p : ℕ} [Fact p.Prime]
    {W₁ W₂ : WeierstrassCurve ℚ_[p]} (g : W₁.toAffine.Point → W₂.toAffine.Point)
    (c₂ c₃ : ℚ_[p]) (hc₂ : c₂ ≠ 0) (hc₃ : c₃ ≠ 0) (hg0 : g 0 = 0)
    (hgsome : ∀ {X Y : ℚ_[p]} (h : W₁.toAffine.Nonsingular X Y),
      ∃ h', g (.some X Y h) = .some (c₂ * X) (c₃ * Y) h') :
    Continuous g := by
  rw [(isEmbedding_pointToProj W₂).continuous_iff]
  let f : (Fin 3 → ℚ_[p]) →ₗ[ℚ_[p]] (Fin 3 → ℚ_[p]) :=
    { toFun := fun v ↦ ![c₂ * v 0, c₃ * v 1, v 2]
      map_add' := fun v w ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun k v ↦ by ext i; fin_cases i <;> simp <;> ring }
  have hf_inj : Function.Injective f := fun v w hvw ↦ by
    ext i; fin_cases i
    · exact mul_left_cancel₀ hc₂ (by simpa [f] using congrFun hvw 0)
    · exact mul_left_cancel₀ hc₃ (by simpa [f] using congrFun hvw 1)
    · exact congrFun hvw 2
  have hcomp : pointToProj W₂ ∘ g = Projectivization.map f hf_inj ∘ pointToProj W₁ := by
    ext P : 1
    cases P with
    | zero =>
      change pointToProj W₂ (g 0) = Projectivization.map f hf_inj (pointToProj W₁ 0)
      rw [hg0]; dsimp only [pointToProj]
      rw [Projectivization.map_mk, eq_comm, Projectivization.mk_eq_mk_iff]
      exact ⟨Units.mk0 c₃ hc₃, by ext i; fin_cases i <;> simp [f, Units.smul_def]⟩
    | some X Y h =>
      obtain ⟨h', hh'⟩ := hgsome h
      simp only [Function.comp_apply, hh', pointToProj, Projectivization.map_mk]
      exact proj_mk_congr _ _ (by ext i; fin_cases i <;> simp [f])
  rw [hcomp]
  exact (Projectivization.continuous_map hf_inj (continuous_pi fun i ↦ by
    fin_cases i; exacts [continuous_const.mul (continuous_apply 0),
      continuous_const.mul (continuous_apply 1), continuous_apply 2])).comp (continuous_pointToProj W₁)

/-- A diagonal scaling change of variables `C = ⟨u, 0, 0, 0⟩` induces a topological group
isomorphism `(C • W).toAffine.Point ≃ₜ+ W.toAffine.Point`. -/
private noncomputable def variableChangeScaleHomeo (W : WeierstrassCurve ℚ_[p]) (u : ℚ_[p]ˣ) :
    ((WeierstrassCurve.VariableChange.mk u 0 0 0) • W).toAffine.Point ≃ₜ+ W.toAffine.Point :=
  let C : WeierstrassCurve.VariableChange ℚ_[p] := ⟨u, 0, 0, 0⟩
  let e : (C • W).toAffine.Point ≃+ W.toAffine.Point :=
    WeierstrassCurve.Affine.Point.addEquivVariableChange W C
  have he_some : ∀ {X Y : ℚ_[p]} (h : (C • W).toAffine.Nonsingular X Y),
      ∃ h', e (.some X Y h) = .some ((u : ℚ_[p]) ^ 2 * X) ((u : ℚ_[p]) ^ 3 * Y) h' := fun {X Y} h ↦ by
    have hne0 : e (.some X Y h) ≠ 0 := by
      simp only [e, WeierstrassCurve.Affine.Point.coe_addEquivVariableChange,
        WeierstrassCurve.Affine.Point.equivVariableChange_some]
      intro h0; cases h0
    obtain ⟨X', Y', h', hP⟩ := WeierstrassCurve.Affine.Point.exists_eq_some_of_ne_zero hne0
    simp only [e, WeierstrassCurve.Affine.Point.coe_addEquivVariableChange,
      WeierstrassCurve.Affine.Point.equivVariableChange_some, C, mul_zero, add_zero, zero_mul,
      WeierstrassCurve.Affine.Point.some.injEq] at hP
    rw [← hP.1, ← hP.2] at h'
    exact ⟨h', by simp only [e, WeierstrassCurve.Affine.Point.coe_addEquivVariableChange,
      WeierstrassCurve.Affine.Point.equivVariableChange_some, C, mul_zero, add_zero, zero_mul]⟩
  have he_symm_some : ∀ {X Y : ℚ_[p]} (h : W.toAffine.Nonsingular X Y),
      ∃ h', e.symm (.some X Y h) = .some (((u⁻¹ : ℚ_[p]ˣ) : ℚ_[p]) ^ 2 * X)
        (((u⁻¹ : ℚ_[p]ˣ) : ℚ_[p]) ^ 3 * Y) h' := fun {X Y} h ↦ by
    have hne0 : e.symm (.some X Y h) ≠ 0 := fun h0 ↦ by have := congrArg e h0; simp at this
    obtain ⟨X', Y', h', hP⟩ := WeierstrassCurve.Affine.Point.exists_eq_some_of_ne_zero hne0
    have heP : e (e.symm (.some X Y h)) = .some X Y h := e.apply_symm_apply _
    obtain ⟨_, he_eq⟩ := he_some h'; rw [hP, he_eq] at heP
    have hXY : (u : ℚ_[p]) ^ 2 * X' = X ∧ (u : ℚ_[p]) ^ 3 * Y' = Y := by simpa using heP
    have hX' : X' = ((u⁻¹ : ℚ_[p]ˣ) : ℚ_[p]) ^ 2 * X := mul_left_cancel₀ (pow_ne_zero 2 u.ne_zero)
      (by rw [hXY.1, ← mul_assoc, ← mul_pow]; simp)
    have hY' : Y' = ((u⁻¹ : ℚ_[p]ˣ) : ℚ_[p]) ^ 3 * Y := mul_left_cancel₀ (pow_ne_zero 3 u.ne_zero)
      (by rw [hXY.2, ← mul_assoc, ← mul_pow]; simp)
    subst hX' hY'; exact ⟨h', hP⟩
  { toAddEquiv := e
    continuous_toFun := continuous_of_diag_scale e ((u : ℚ_[p]) ^ 2) ((u : ℚ_[p]) ^ 3)
      (pow_ne_zero 2 u.ne_zero) (pow_ne_zero 3 u.ne_zero) (map_zero e) (fun h ↦ he_some h)
    continuous_invFun := continuous_of_diag_scale e.symm (((u⁻¹ : ℚ_[p]ˣ) : ℚ_[p]) ^ 2)
      (((u⁻¹ : ℚ_[p]ˣ) : ℚ_[p]) ^ 3) (pow_ne_zero 2 (u⁻¹).ne_zero) (pow_ne_zero 3 (u⁻¹).ne_zero)
      (map_zero e.symm) (fun h ↦ he_symm_some h) }

private lemma continuousAt_add_of_slope_open (W : WeierstrassCurve ℚ_[p])
    (x₁ y₁ x₂ y₂ : ℚ_[p]) (h₁ : W.toAffine.Nonsingular x₁ y₁) (h₂ : W.toAffine.Nonsingular x₂ y₂)
    (U : Set (ℚ_[p] × ℚ_[p] × ℚ_[p] × ℚ_[p])) (hU_open : IsOpen U) (hU_mem : (x₁, y₁, x₂, y₂) ∈ U)
    (hU_ne : ∀ a b c d, (a, b, c, d) ∈ U → ¬ (a = c ∧ b = W.toAffine.negY c d))
    (lfn : ℚ_[p] × ℚ_[p] × ℚ_[p] × ℚ_[p] → ℚ_[p]) (hlfn_cont : ContinuousOn lfn U)
    (hlfn_eq : ∀ a b c d, (a, b, c, d) ∈ U → W.toAffine.Equation a b →
      W.toAffine.Equation c d → lfn (a, b, c, d) = W.toAffine.slope a c b d) :
    ContinuousAt (fun pq : W.toAffine.Point × W.toAffine.Point ↦ pq.1 + pq.2)
      (.some x₁ y₁ h₁, .some x₂ y₂ h₂) := by
  let S₀ : Set (W.toAffine.Point × W.toAffine.Point) := {P | P ≠ 0} ×ˢ {Q | Q ≠ 0}
  have hS₀_open : IsOpen S₀ := (isOpen_ne_zero_padicPoint W).prod (isOpen_ne_zero_padicPoint W)
  let coords : W.toAffine.Point × W.toAffine.Point → ℚ_[p] × ℚ_[p] × ℚ_[p] × ℚ_[p] :=
    fun pq ↦ (pq.1.xCoord, pq.1.yCoord, pq.2.xCoord, pq.2.yCoord)
  have hcoords_cont : ContinuousOn coords S₀ :=
    ((continuousOn_xCoord_ne_zero W).comp continuousOn_fst (fun pq (hpq : pq ∈ S₀) ↦ hpq.1)).prodMk
      (((continuousOn_yCoord_ne_zero W).comp continuousOn_fst (fun pq (hpq : pq ∈ S₀) ↦ hpq.1)).prodMk
        (((continuousOn_xCoord_ne_zero W).comp continuousOn_snd (fun pq (hpq : pq ∈ S₀) ↦ hpq.2)).prodMk
          ((continuousOn_yCoord_ne_zero W).comp continuousOn_snd (fun pq (hpq : pq ∈ S₀) ↦ hpq.2))))
  let V : Set (W.toAffine.Point × W.toAffine.Point) := S₀ ∩ coords ⁻¹' U
  have hV_open : IsOpen V := hcoords_cont.isOpen_inter_preimage hS₀_open hU_open
  let fx : ℚ_[p] × ℚ_[p] × ℚ_[p] × ℚ_[p] → ℚ_[p] := fun t ↦ W.toAffine.addX t.1 t.2.2.1 (lfn t)
  let fy : ℚ_[p] × ℚ_[p] × ℚ_[p] × ℚ_[p] → ℚ_[p] := fun t ↦ W.toAffine.addY t.1 t.2.2.1 t.2.1 (lfn t)
  have hfx_cont : ContinuousOn fx U := by
    simp only [fx, WeierstrassCurve.Affine.addX]
    exact (((hlfn_cont.pow 2).add (continuousOn_const.mul hlfn_cont)).sub continuousOn_const |>.sub
      continuous_fst.continuousOn).sub ((continuous_fst.comp continuous_snd).comp continuous_snd).continuousOn
  have hfy_cont : ContinuousOn fy U := by
    simp only [fy, WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY]
    exact ((((hlfn_cont.mul (hfx_cont.sub continuous_fst.continuousOn)).add
      (continuous_fst.comp continuous_snd).continuousOn).neg).sub (continuousOn_const.mul hfx_cont)).sub
      continuousOn_const
  have hV_ns : ∀ pq ∈ V, W.toAffine.Nonsingular (fx (coords pq)) (fy (coords pq)) := by
    rintro ⟨P, Q⟩ ⟨⟨hP0, hQ0⟩, hU⟩
    obtain ⟨a, b, ha, rfl⟩ := WeierstrassCurve.Affine.Point.exists_eq_some_of_ne_zero hP0
    obtain ⟨c, d, hc, rfl⟩ := WeierstrassCurve.Affine.Point.exists_eq_some_of_ne_zero hQ0
    have hU' : (a, b, c, d) ∈ U := by simpa [coords] using hU
    simpa [coords, fx, fy, hlfn_eq a b c d hU' ha.left hc.left] using
      WeierstrassCurve.Affine.nonsingular_add ha hc (hU_ne a b c d hU')
  let g : V → W.toAffine.Point := fun pq ↦ .some (fx (coords pq.1)) (fy (coords pq.1)) (hV_ns pq.1 pq.2)
  have hg_cont : Continuous g :=
    Continuous.comp (f := fun pq : V ↦
        (⟨(fx (coords pq.1), fy (coords pq.1)), hV_ns pq.1 pq.2⟩ :
          {q : ℚ_[p] × ℚ_[p] // W.toAffine.Nonsingular q.1 q.2}))
      (continuous_affineSome W)
      (((hfx_cont.comp (hcoords_cont.mono Set.inter_subset_left) fun pq (hpq : pq ∈ V) ↦ hpq.2).domRestrict.prodMk
        (hfy_cont.comp (hcoords_cont.mono Set.inter_subset_left) fun pq (hpq : pq ∈ V) ↦ hpq.2).domRestrict).subtype_mk
        (fun pq ↦ hV_ns pq.1 pq.2))
  have hg_eq : V.domRestrict (fun pq : W.toAffine.Point × W.toAffine.Point ↦ pq.1 + pq.2) = g := by
    ext ⟨⟨P, Q⟩, ⟨⟨hP0, hQ0⟩, hU⟩⟩
    obtain ⟨a, b, ha, rfl⟩ := WeierstrassCurve.Affine.Point.exists_eq_some_of_ne_zero hP0
    obtain ⟨c, d, hc, rfl⟩ := WeierstrassCurve.Affine.Point.exists_eq_some_of_ne_zero hQ0
    have hU' : (a, b, c, d) ∈ U := by simpa [coords] using hU
    rw [Set.domRestrict_apply, WeierstrassCurve.Affine.Point.add_some (hU_ne a b c d hU')]
    simp only [g, coords, fx, fy, hlfn_eq a b c d hU' ha.left hc.left,
      WeierstrassCurve.Affine.Point.xCoord_some, WeierstrassCurve.Affine.Point.yCoord_some]
  exact (continuousOn_iff_continuous_domRestrict.mpr (hg_eq ▸ hg_cont)).continuousAt
    (hV_open.mem_nhds ⟨⟨by simp, by simp⟩, by simpa [coords] using hU_mem⟩)

private lemma continuousAt_add_of_X_ne (W : WeierstrassCurve ℚ_[p])
    {x₁ y₁ x₂ y₂ : ℚ_[p]} (h₁ : W.toAffine.Nonsingular x₁ y₁) (h₂ : W.toAffine.Nonsingular x₂ y₂)
    (hx : x₁ ≠ x₂) :
    ContinuousAt (fun pq : W.toAffine.Point × W.toAffine.Point ↦ pq.1 + pq.2)
      (.some x₁ y₁ h₁, .some x₂ y₂ h₂) :=
  continuousAt_add_of_slope_open W x₁ y₁ x₂ y₂ h₁ h₂ {t | t.1 ≠ t.2.2.1}
    (isOpen_ne_fun continuous_fst ((continuous_fst.comp continuous_snd).comp continuous_snd))
    hx (fun _ _ _ _ hab h ↦ hab h.1) (fun t ↦ (t.2.1 - t.2.2.2) / (t.1 - t.2.2.1))
    (((continuous_fst.comp continuous_snd).sub
      ((continuous_snd.comp continuous_snd).comp continuous_snd)).continuousOn.div
      (continuous_fst.sub ((continuous_fst.comp continuous_snd).comp continuous_snd)).continuousOn
      fun _ ht ↦ sub_ne_zero.mpr ht)
    (fun _ _ _ _ hab _ _ ↦ (WeierstrassCurve.Affine.slope_of_X_ne hab).symm)

private lemma continuousAt_add_of_Y_ne_negY (W : WeierstrassCurve ℚ_[p])
    {x₁ y₁ x₂ y₂ : ℚ_[p]} (h₁ : W.toAffine.Nonsingular x₁ y₁) (h₂ : W.toAffine.Nonsingular x₂ y₂)
    (hy : y₁ ≠ W.toAffine.negY x₂ y₂) :
    ContinuousAt (fun pq : W.toAffine.Point × W.toAffine.Point ↦ pq.1 + pq.2)
      (.some x₁ y₁ h₁, .some x₂ y₂ h₂) := by
  let U : Set (ℚ_[p] × ℚ_[p] × ℚ_[p] × ℚ_[p]) := {t | t.2.1 ≠ W.toAffine.negY t.2.2.1 t.2.2.2}
  have hnegY : Continuous (fun t : ℚ_[p] × ℚ_[p] × ℚ_[p] × ℚ_[p] ↦ W.toAffine.negY t.2.2.1 t.2.2.2) := by
    simp only [WeierstrassCurve.Affine.negY]
    exact (((continuous_snd.comp continuous_snd).comp continuous_snd).neg.sub
      (continuous_const.mul ((continuous_fst.comp continuous_snd).comp continuous_snd))).sub continuous_const
  refine continuousAt_add_of_slope_open W x₁ y₁ x₂ y₂ h₁ h₂ U
    (isOpen_ne_fun (continuous_fst.comp continuous_snd) hnegY) hy (fun _ _ _ _ hab h ↦ hab h.2)
    (fun t ↦ (t.1 ^ 2 + t.1 * t.2.2.1 + t.2.2.1 ^ 2 + W.a₂ * (t.1 + t.2.2.1) + W.a₄ -
      W.a₁ * t.2.1) / (t.2.1 - W.toAffine.negY t.2.2.1 t.2.2.2))
    (ContinuousOn.div (by fun_prop) ((continuous_fst.comp continuous_snd).sub hnegY).continuousOn
      fun _ ht ↦ sub_ne_zero.mpr ht) ?_
  intro a b c d hab ha hb; dsimp only
  by_cases hac : a = c
  · subst hac; have hbd := (WeierstrassCurve.Affine.Y_eq_of_X_eq ha hb rfl).resolve_right hab
    subst hbd; rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hab]; congr 1; ring
  · rw [WeierstrassCurve.Affine.slope_of_X_ne hac, eq_comm, div_eq_div_iff (sub_ne_zero.mpr hac) (sub_ne_zero.mpr hab)]
    have hY := (WeierstrassCurve.Affine.Y_sub_Y_mul_Y_sub_negY_eq ha hb).symm
    change (a - c) * (a ^ 2 + a * c + c ^ 2 + W.a₂ * (a + c) + W.a₄ - W.a₁ * b) =
      (b - d) * (b - W.toAffine.negY c d) at hY
    rw [mul_comm (a - c)] at hY; exact hY.symm

private lemma norm_y_sq_eq_x_cube_of_integral (W : WeierstrassCurve ℤ_[p])
    {x y : ℚ_[p]} (heq : (W ⁄ ℚ_[p]).toAffine.Equation x y) (hx1 : 1 < ‖x‖) :
    ‖y‖ ^ 2 = ‖x‖ ^ 3 ∧ ‖x‖ < ‖y‖ := by
  have hx0 : x ≠ 0 := norm_pos_iff.mp (one_pos.trans hx1)
  have hxlt : ‖x‖ < ‖y‖ := Padic.norm_lt_norm_iff_mulValuation_lt.mpr
    (WeierstrassCurve.Affine.valuation_x_lt_valuation_y (Padic.mulValuation (p := p)) heq
      ((one_lt_mulValuation_iff_one_lt_norm x).mpr hx1))
  have hy0 : y ≠ 0 := fun h0 ↦ by simp [h0] at hxlt; linarith [norm_nonneg x]
  have hy1 : 1 < ‖y‖ := hx1.trans hxlt
  let a₁ : ℚ_[p] := algebraMap ℤ_[p] ℚ_[p] W.a₁
  let a₂ : ℚ_[p] := algebraMap ℤ_[p] ℚ_[p] W.a₂
  let a₃ : ℚ_[p] := algebraMap ℤ_[p] ℚ_[p] W.a₃
  let a₄ : ℚ_[p] := algebraMap ℤ_[p] ℚ_[p] W.a₄
  let a₆ : ℚ_[p] := algebraMap ℤ_[p] ℚ_[p] W.a₆
  have ha₁ : ‖a₁‖ ≤ 1 := W.a₁.2
  have ha₂ : ‖a₂‖ ≤ 1 := W.a₂.2
  have ha₃ : ‖a₃‖ ≤ 1 := W.a₃.2
  have ha₄ : ‖a₄‖ ≤ 1 := W.a₄.2
  have ha₆ : ‖a₆‖ ≤ 1 := W.a₆.2
  rw [WeierstrassCurve.Affine.equation_iff] at heq
  simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂,
    WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆] at heq
  have hlhs_lt : ‖a₁ * x * y + a₃ * y‖ < ‖y ^ 2‖ := by
    rw [norm_pow]
    refine norm_add_lt_of_lt ?_ ?_
    · rw [norm_mul, norm_mul]
      calc ‖a₁‖ * ‖x‖ * ‖y‖ ≤ 1 * ‖x‖ * ‖y‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha₁ (norm_nonneg _)) (norm_nonneg _)
        _ = ‖x‖ * ‖y‖ := by ring
        _ < ‖y‖ * ‖y‖ := mul_lt_mul_of_pos_right hxlt (norm_pos_iff.mpr hy0)
        _ = ‖y‖ ^ 2 := (sq ‖y‖).symm
    · rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) ha₃).trans_lt
        (by rw [sq]; exact lt_mul_left (norm_pos_iff.mpr hy0) hy1)
  have hrhs_lt : ‖a₂ * x ^ 2 + (a₄ * x + a₆)‖ < ‖x ^ 3‖ := by
    rw [norm_pow]
    refine norm_add_lt_of_lt ?_ (norm_add_lt_of_lt ?_ (ha₆.trans_lt (one_lt_pow₀ hx1 (by decide))))
    · rw [norm_mul, norm_pow]; exact (mul_le_of_le_one_left (by positivity) ha₂).trans_lt
        (by rw [show ‖x‖ ^ 3 = ‖x‖ ^ 2 * ‖x‖ from by ring]; exact lt_mul_of_one_lt_right (by positivity) hx1)
    · rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) ha₄).trans_lt
        (by rw [show ‖x‖ ^ 3 = ‖x‖ * ‖x‖ ^ 2 from by ring]
            exact lt_mul_of_one_lt_right (norm_pos_iff.mpr hx0) (one_lt_pow₀ hx1 (by decide)))
  have heq' : y ^ 2 + (a₁ * x * y + a₃ * y) = x ^ 3 + (a₂ * x ^ 2 + (a₄ * x + a₆)) := by linear_combination heq
  have hlhs_eq : ‖y ^ 2 + (a₁ * x * y + a₃ * y)‖ = ‖y‖ ^ 2 := by
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlhs_lt.ne', max_eq_left hlhs_lt.le, norm_pow]
  have hrhs_eq : ‖x ^ 3 + (a₂ * x ^ 2 + (a₄ * x + a₆))‖ = ‖x‖ ^ 3 := by
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hrhs_lt.ne', max_eq_left hrhs_lt.le, norm_pow]
  exact ⟨by rw [← hlhs_eq, ← hrhs_eq, heq'], hxlt⟩

private lemma norm_y_le_one_of_integral (W : WeierstrassCurve ℤ_[p])
    {x y : ℚ_[p]} (heq : (W ⁄ ℚ_[p]).toAffine.Equation x y) (hx : ‖x‖ ≤ 1) : ‖y‖ ≤ 1 :=
  (mulValuation_le_one_iff_norm_le_one y).mp
    (WeierstrassCurve.Affine.valuation_y_le_one_of_valuation_x_le_one (Padic.mulValuation (p := p)) heq
      ((mulValuation_le_one_iff_norm_le_one x).mpr hx))

private lemma mem_nhds_zero_of_norm_x_large (W : WeierstrassCurve ℤ_[p]) (n : ℕ)
    {x y : ℚ_[p]} (h : (W ⁄ ℚ_[p]).toAffine.Nonsingular x y)
    (hx : max 2 ((p : ℝ) ^ (2 * n)) ≤ ‖x‖) :
    y ≠ 0 ∧ ‖x / y‖ ≤ (p : ℝ) ^ (-(n : ℤ)) ∧ ‖y⁻¹‖ ≤ (p : ℝ) ^ (-(n : ℤ)) := by
  have hx1 : 1 < ‖x‖ := lt_of_lt_of_le (by norm_num) (le_trans (le_max_left _ _) hx)
  obtain ⟨hysq, hxlt⟩ := norm_y_sq_eq_x_cube_of_integral W h.left hx1
  have hy0 : y ≠ 0 := norm_pos_iff.mp (one_pos.trans (hx1.trans hxlt))
  have hxy_sq : ‖x / y‖ ^ 2 ≤ ((p : ℝ) ^ (-(n : ℤ))) ^ 2 := by
    rw [norm_div, div_pow, hysq]
    have hx_pos : 0 < ‖x‖ := one_pos.trans hx1
    have hp_pos : (0 : ℝ) < (p : ℝ) ^ (2 * n) := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) (2 * n)
    calc ‖x‖ ^ 2 / ‖x‖ ^ 3 = ‖x‖⁻¹ := by field_simp [hx_pos.ne']
      _ ≤ ((p : ℝ) ^ (2 * n))⁻¹ := inv_anti₀ hp_pos (le_trans (le_max_right _ _) hx)
      _ = ((p : ℝ) ^ (-(n : ℤ))) ^ 2 := by rw [zpow_neg, zpow_natCast, inv_pow, ← pow_mul, mul_comm n 2]
  have hxy : ‖x / y‖ ≤ (p : ℝ) ^ (-(n : ℤ)) := by
    nlinarith [norm_nonneg (x / y), show (0 : ℝ) ≤ (p : ℝ) ^ (-(n : ℤ)) by positivity]
  exact ⟨hy0, hxy, le_trans (by rw [norm_div, norm_inv, ← one_div]; exact div_le_div_of_nonneg_right hx1.le (norm_nonneg y)) hxy⟩

private lemma norm_x_ge_of_val_le (W : WeierstrassCurve ℤ_[p]) {x y : ℚ_[p]}
    (heq : (W ⁄ ℚ_[p]).toAffine.Equation x y) (hx1 : 1 < ‖x‖) {k : ℕ}
    (hv : (k : ℤ) ≤ (-x / y).valuation) :
    (p : ℝ) ^ (2 * k) ≤ ‖x‖ := by
  obtain ⟨hy_sq, _⟩ := norm_y_sq_eq_x_cube_of_integral W heq hx1
  have hx0 : x ≠ 0 := norm_pos_iff.mp (one_pos.trans hx1)
  have hy0 : y ≠ 0 := fun h0 ↦ by
    rw [h0, norm_zero] at hy_sq
    linarith [pow_pos (one_pos.trans hx1) 3]
  have hle := (padic_norm_le_zpow_iff_le_valuation (div_ne_zero (neg_ne_zero.mpr hx0) hy0) _).mpr hv
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hle 2
  rw [norm_div, norm_neg, div_pow, hy_sq, show ‖x‖ ^ 3 = ‖x‖ ^ 2 * ‖x‖ from by ring,
    div_mul_eq_div_div, div_self (pow_ne_zero 2 (norm_pos_iff.mpr hx0).ne'), one_div,
    zpow_neg, zpow_natCast, inv_pow, ← pow_mul, mul_comm k 2] at hsq
  exact (inv_le_inv₀ (norm_pos_iff.mpr hx0)
    (pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) (2 * k))).mp hsq

private lemma exists_pos_p_pow_two_mul_ge (p : ℕ) [Fact p.Prime] (T : ℝ) :
    ∃ k : ℕ, 0 < k ∧ T ≤ (p : ℝ) ^ (2 * k) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt T (one_lt_pow₀ hp1 two_ne_zero)
  refine ⟨k + 1, Nat.succ_pos k, le_trans hk.le ?_⟩
  calc ((p : ℝ) ^ 2) ^ k = (p : ℝ) ^ (2 * k) := by rw [← pow_mul]
    _ ≤ (p : ℝ) ^ (2 * (k + 1)) := pow_le_pow_right₀ hp1.le (by omega)

private lemma mem_nhds_some_norm_lt (W : WeierstrassCurve ℚ_[p])
    {x₀ y₀ : ℚ_[p]} (h₀ : W.toAffine.Nonsingular x₀ y₀) {rx ry : ℝ} (hrx : 0 < rx) (hry : 0 < ry) :
    {P : W.toAffine.Point | ∃ a b ha, P = .some a b ha ∧ ‖a - x₀‖ < rx ∧ ‖b - y₀‖ < ry} ∈
      𝓝 (.some x₀ y₀ h₀ : W.toAffine.Point) := by
  let U : Set {P : W.toAffine.Point | P ≠ 0} := {P | ‖P.1.xCoord - x₀‖ < rx ∧ ‖P.1.yCoord - y₀‖ < ry}
  have hU : IsOpen U :=
    (isOpen_lt ((continuousOn_xCoord_ne_zero W).domRestrict.sub continuous_const).norm
      continuous_const).inter
      (isOpen_lt ((continuousOn_yCoord_ne_zero W).domRestrict.sub continuous_const).norm
        continuous_const)
  refine Filter.mem_of_superset (((isOpen_ne_zero_padicPoint W).isOpenMap_subtype_val _ hU).mem_nhds
    ⟨⟨.some x₀ y₀ h₀, by simp⟩, ⟨by simp [hrx], by simp [hry]⟩, rfl⟩) ?_
  rintro P ⟨⟨P, hP0⟩, hPU, rfl⟩
  obtain ⟨a, b, ha, rfl⟩ := WeierstrassCurve.Affine.Point.exists_eq_some_of_ne_zero hP0
  exact ⟨a, b, ha, rfl, by simpa using hPU.1, by simpa using hPU.2⟩

private lemma continuousAt_add_of_add_eq_zero_integral (W : WeierstrassCurve ℤ_[p])
    {x₀ y₀ : ℚ_[p]} (h₀ : (W ⁄ ℚ_[p]).toAffine.Nonsingular x₀ y₀) :
    ContinuousAt (fun pq : (W ⁄ ℚ_[p]).toAffine.Point × (W ⁄ ℚ_[p]).toAffine.Point ↦ pq.1 + pq.2)
      (.some x₀ y₀ h₀, -(.some x₀ y₀ h₀)) := by
  let Wq := (W ⁄ ℚ_[p]).toAffine
  have ha1 : ‖Wq.a₁‖ ≤ 1 := W.a₁.2; have ha2 : ‖Wq.a₂‖ ≤ 1 := W.a₂.2
  have hQ₀_ns : Wq.Nonsingular x₀ (Wq.negY x₀ y₀) := (WeierstrassCurve.Affine.nonsingular_neg ..).mpr h₀
  rw [ContinuousAt, _root_.add_neg_cancel]
  change Tendsto (fun pq : Wq.Point × Wq.Point ↦ pq.1 + pq.2) (𝓝 (.some x₀ y₀ h₀, -(.some x₀ y₀ h₀))) (𝓝 0)
  rw [WeierstrassCurve.Affine.Point.neg_some h₀]
  intro S hS; rw [mem_nhds_zero_padicPoint_iff] at hS; rw [Filter.mem_map]; obtain ⟨n, hnS⟩ := hS
  let B : ℝ := max (‖x₀‖ + 1) (max (‖y₀‖ + 1) (‖Wq.negY x₀ y₀‖ + 1))
  let M : ℝ := max 2 ((p : ℝ) ^ (2 * n)); let Λ : ℝ := max M (max 2 (B + 2))
  have hΛ1 : 1 ≤ Λ := le_trans (by norm_num) (le_trans (le_max_left _ _) (le_max_right _ _))
  have hΛ_pos : 0 < Λ := lt_of_lt_of_le zero_lt_one hΛ1
  have hB1 : 1 ≤ B := by linarith [le_max_left (‖x₀‖ + 1) (max (‖y₀‖ + 1) (‖Wq.negY x₀ y₀‖ + 1)), norm_nonneg x₀]
  have hnorm_le_B : ∀ {u : ℚ_[p]}, ‖u - x₀‖ < 1 → ‖u‖ ≤ B := fun {u} hu ↦ by
    have := IsUltrametricDist.norm_add_le_max (u - x₀) x₀; rw [sub_add_cancel] at this
    exact this.trans (max_le (hu.le.trans hB1) (by linarith [le_max_left (‖x₀‖ + 1) (max (‖y₀‖ + 1) (‖Wq.negY x₀ y₀‖ + 1))]))
  have hadd_large : ∀ {x₁ x₂ l : ℚ_[p]}, ‖x₁‖ ≤ B → ‖x₂‖ ≤ B → Λ ≤ ‖l‖ → M ≤ ‖Wq.addX x₁ x₂ l‖ := fun {x₁ x₂ l} hx₁ hx₂ hl ↦ by
    have hlB : B + 2 ≤ ‖l‖ := (le_trans (le_max_right _ _) (le_max_right _ _)).trans hl
    have hl2 : 2 ≤ ‖l‖ := (le_trans (le_max_left _ _) (le_max_right _ _)).trans hl
    have hlt : ‖Wq.a₁ * l - Wq.a₂ - x₁ - x₂‖ < ‖l ^ 2‖ := by
      rw [norm_pow]
      exact norm_sub_lt_of_lt (norm_sub_lt_of_lt (norm_sub_lt_of_lt
        (by rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) ha1).trans_lt (by nlinarith))
        (ha2.trans_lt (by nlinarith))) (hx₁.trans_lt (by nlinarith))) (hx₂.trans_lt (by nlinarith))
    rw [show Wq.addX x₁ x₂ l = l ^ 2 + (Wq.a₁ * l - Wq.a₂ - x₁ - x₂) by simp only [WeierstrassCurve.Affine.addX]; ring,
      IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne', max_eq_left hlt.le, norm_pow]
    exact (le_max_left M _).trans (le_trans (le_self_pow₀ hΛ1 two_ne_zero) (pow_le_pow_left₀ hΛ_pos.le hl 2))
  have hnhds : ∀ {δ : ℝ}, 0 < δ → ({pq : Wq.Point × Wq.Point | ∃ a b ha c d hc,
      pq.1 = .some a b ha ∧ pq.2 = .some c d hc ∧ ‖a - x₀‖ < δ ∧ ‖c - x₀‖ < δ ∧
      ‖b - y₀‖ < δ ∧ ‖d - Wq.negY x₀ y₀‖ < δ}) ∈ 𝓝 (.some x₀ y₀ h₀, .some x₀ (Wq.negY x₀ y₀) hQ₀_ns) := fun hδ ↦ by
    rw [nhds_prod_eq]
    refine Filter.mem_of_superset (Filter.prod_mem_prod (mem_nhds_some_norm_lt (W ⁄ ℚ_[p]) h₀ hδ hδ)
      (mem_nhds_some_norm_lt (W ⁄ ℚ_[p]) hQ₀_ns hδ hδ)) ?_
    rintro ⟨P, Q⟩ ⟨⟨a, b, ha, rfl, ha0, hb0⟩, ⟨c, d, hc, rfl, hc0, hd0⟩⟩; exact ⟨a, b, ha, c, d, hc, rfl, rfl, ha0, hc0, hb0, hd0⟩
  by_cases hy_diff : y₀ ≠ Wq.negY x₀ y₀
  · let gap : ℝ := ‖y₀ - Wq.negY x₀ y₀‖; have hgap : 0 < gap := norm_pos_iff.mpr (sub_ne_zero.mpr hy_diff)
    refine Filter.mem_of_superset (hnhds (lt_min one_pos (lt_min (half_pos hgap) (div_pos hgap (mul_pos two_pos hΛ_pos))))) ?_
    rintro ⟨P, Q⟩ ⟨a, b, ha, c, d, hc, rfl, rfl, ha0, hc0, hb0, hd0⟩; apply hnS; dsimp only
    by_cases hsum0 : (.some a b ha : Wq.Point) + .some c d hc = 0
    · exact Or.inl hsum0
    · have hdiff_lt : ‖(b - y₀) - (d - Wq.negY x₀ y₀)‖ < gap := by
        refine norm_sub_le_max.trans_lt (max_lt ?_ ?_) <;>
          exact lt_of_lt_of_le (by assumption) ((min_le_right _ _).trans ((min_le_left _ _).trans (half_le_self hgap.le)))
      have hbd_eq_gap : ‖b - d‖ = gap := by
        rw [show b - d = (y₀ - Wq.negY x₀ y₀) + ((b - y₀) - (d - Wq.negY x₀ y₀)) from by ring,
          IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hdiff_lt.ne', max_eq_left hdiff_lt.le]
      have hac : a ≠ c := fun h ↦ by
        subst h; rcases WeierstrassCurve.Affine.Y_eq_of_X_eq ha.1 hc.1 rfl with rfl | hneg
        · exact hgap.ne' (by simpa using hbd_eq_gap.symm)
        · exact hsum0 (WeierstrassCurve.Affine.Point.add_of_Y_eq rfl hneg)
      have hne_pair : ¬(a = c ∧ b = Wq.negY c d) := fun h ↦ hac h.1
      rw [WeierstrassCurve.Affine.Point.add_some hne_pair]
      have hl_ge : Λ ≤ ‖Wq.slope a c b d‖ := by
        rw [WeierstrassCurve.Affine.slope_of_X_ne hac, norm_div, hbd_eq_gap, le_div_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hac))]
        have hac_norm : ‖a - c‖ ≤ gap / (2 * Λ) := by
          have := norm_sub_le_max (a := a - x₀) (b := c - x₀); rw [show (a - x₀) - (c - x₀) = a - c from by ring] at this
          exact this.trans (max_le (ha0.le.trans ((min_le_right _ _).trans (min_le_right _ _)))
            (hc0.le.trans ((min_le_right _ _).trans (min_le_right _ _))))
        calc Λ * ‖a - c‖ ≤ Λ * (gap / (2 * Λ)) := mul_le_mul_of_nonneg_left hac_norm hΛ_pos.le
          _ = gap / 2 := by field_simp [hΛ_pos.ne']
          _ ≤ gap := half_le_self hgap.le
      obtain ⟨hy30, hx3y3, hy3inv⟩ := mem_nhds_zero_of_norm_x_large W n
        (WeierstrassCurve.Affine.nonsingular_add ha hc hne_pair)
        (hadd_large (hnorm_le_B (ha0.trans_le (min_le_left _ _))) (hnorm_le_B (hc0.trans_le (min_le_left _ _))) hl_ge)
      exact Or.inr ⟨_, _, _, rfl, hy30, hx3y3, hy3inv⟩
  · push Not at hy_diff
    have hpy0 : Wq.polynomialY.evalEval x₀ y₀ = 0 := by
      rw [WeierstrassCurve.Affine.evalEval_polynomialY]
      have : y₀ = -y₀ - Wq.a₁ * x₀ - Wq.a₃ := by simpa [WeierstrassCurve.Affine.negY] using hy_diff
      linear_combination this
    let num₀ : ℚ_[p] := 3 * x₀ ^ 2 + 2 * Wq.a₂ * x₀ + Wq.a₄ - Wq.a₁ * y₀
    have hnum₀_ne : num₀ ≠ 0 := fun h0 ↦ (h₀.2).resolve_right (not_not.mpr hpy0)
      (by rw [WeierstrassCurve.Affine.evalEval_polynomialX]; linear_combination -h0)
    let gap : ℝ := ‖num₀‖; have hgap : 0 < gap := norm_pos_iff.mpr hnum₀_ne
    let numFn : ℚ_[p] × ℚ_[p] × ℚ_[p] → ℚ_[p] := fun t ↦ t.1 ^ 2 + t.1 * t.2.2 + t.2.2 ^ 2 + Wq.a₂ * (t.1 + t.2.2) + Wq.a₄ - Wq.a₁ * t.2.1
    have hnum_at : numFn (x₀, y₀, x₀) = num₀ := by simp [numFn, num₀]; ring
    obtain ⟨εn, hεn, hεn_ball⟩ := Metric.continuousAt_iff.mp (by dsimp only [numFn]; fun_prop : ContinuousAt numFn (x₀, y₀, x₀)) gap hgap
    refine Filter.mem_of_superset (hnhds (lt_min one_pos (lt_min hεn (div_pos hgap (mul_pos (by norm_num : (0 : ℝ) < 4) hΛ_pos))))) ?_
    rintro ⟨P, Q⟩ ⟨a, b, ha, c, d, hc, rfl, rfl, ha0, hc0, hb0, hd0⟩; apply hnS; dsimp only
    by_cases hsum0 : (.some a b ha : Wq.Point) + .some c d hc = 0
    · exact Or.inl hsum0
    · have hnum_lt : ‖numFn (a, b, c) - num₀‖ < gap := by
        rw [← hnum_at, ← dist_eq_norm]; refine hεn_ball ?_
        simp only [dist_eq_norm, Prod.norm_def, Prod.fst_sub, Prod.snd_sub, max_lt_iff]
        exact ⟨ha0.trans_le ((min_le_right _ _).trans (min_le_left _ _)),
          hb0.trans_le ((min_le_right _ _).trans (min_le_left _ _)), hc0.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
      have hnum_eq : ‖numFn (a, b, c)‖ = gap := by
        rw [show numFn (a, b, c) = num₀ + (numFn (a, b, c) - num₀) from by ring,
          IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hnum_lt.ne', max_eq_left hnum_lt.le]
      have hden_ne : b - Wq.negY c d ≠ 0 := fun h0 ↦ by
        have hchord := WeierstrassCurve.Affine.Y_sub_Y_mul_Y_sub_negY_eq ha.1 hc.1; rw [h0, mul_zero] at hchord
        exact hsum0 (WeierstrassCurve.Affine.Point.add_of_Y_eq
          (sub_eq_zero.mp (mul_eq_zero.mp hchord.symm |>.resolve_right (norm_pos_iff.mp (hnum_eq.symm ▸ hgap)))) (sub_eq_zero.mp h0))
      have hden_lt : ‖b - Wq.negY c d‖ < gap / Λ := by
        have hδ_le : min 1 (min εn (gap / (4 * Λ))) ≤ gap / (4 * Λ) := (min_le_right _ _).trans (min_le_right _ _)
        have h3 : ‖Wq.a₁ * (c - x₀)‖ < gap / (4 * Λ) := by rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) ha1).trans_lt (hc0.trans_le hδ_le)
        rw [show b - Wq.negY c d = (b - y₀) + (d - Wq.negY x₀ y₀) + Wq.a₁ * (c - x₀) from by simp only [WeierstrassCurve.Affine.negY]; ring]
        exact ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((IsUltrametricDist.norm_add_le_max _ _).trans
          (max_le (hb0.le.trans hδ_le) (hd0.le.trans hδ_le))) h3.le)).trans_lt (div_lt_div_of_pos_left hgap (by positivity) (by linarith))
      have hne_pair : ¬(a = c ∧ b = Wq.negY c d) := fun h ↦ hden_ne (sub_eq_zero.mpr h.2)
      rw [WeierstrassCurve.Affine.Point.add_some hne_pair]
      have hsl_eq : Wq.slope a c b d = numFn (a, b, c) / (b - Wq.negY c d) := by
        by_cases hac : a = c
        · subst hac; have hbd := (WeierstrassCurve.Affine.Y_eq_of_X_eq ha.1 hc.1 rfl).resolve_right (sub_ne_zero.mp hden_ne)
          subst hbd; rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl (sub_ne_zero.mp hden_ne)]; congr 1; simp [numFn]; ring
        · rw [WeierstrassCurve.Affine.slope_of_X_ne hac, div_eq_div_iff (sub_ne_zero.mpr hac) hden_ne]
          simpa [numFn, mul_comm] using WeierstrassCurve.Affine.Y_sub_Y_mul_Y_sub_negY_eq ha.1 hc.1
      have hl_ge : Λ ≤ ‖Wq.slope a c b d‖ := by
        rw [hsl_eq, norm_div, hnum_eq, le_div_iff₀ (norm_pos_iff.mpr hden_ne)]
        calc Λ * ‖b - Wq.negY c d‖ ≤ Λ * (gap / Λ) := mul_le_mul_of_nonneg_left hden_lt.le hΛ_pos.le
          _ = gap := by field_simp [hΛ_pos.ne']
      obtain ⟨hy30, hx3y3, hy3inv⟩ := mem_nhds_zero_of_norm_x_large W n
        (WeierstrassCurve.Affine.nonsingular_add ha hc hne_pair)
        (hadd_large (hnorm_le_B (ha0.trans_le (min_le_left _ _))) (hnorm_le_B (hc0.trans_le (min_le_left _ _))) hl_ge)
      exact Or.inr ⟨_, _, _, rfl, hy30, hx3y3, hy3inv⟩

private lemma norm_sub_add_lt_of_integral (W : WeierstrassCurve ℤ_[p])
    {ε B : ℝ} (hε : 0 < ε) (hB1 : 1 ≤ B)
    {c d a b : ℚ_[p]}
    (ha : (W ⁄ ℚ_[p]).toAffine.Nonsingular a b)
    (hc_lt : ‖c‖ ≤ B) (hd_lt : ‖d‖ ≤ B)
    (ha1_norm : 1 < ‖a‖) (hb_sq : ‖b‖ ^ 2 = ‖a‖ ^ 3) (hba_lt : ‖a‖ < ‖b‖)
    (ha_ge : max (2 * B) (4 * (60 * B ^ 4) ^ 2 / ε ^ 2 + 1) ≤ ‖a‖) :
    let Wq := (W ⁄ ℚ_[p]).toAffine
    ‖Wq.addX a c (Wq.slope a c b d) - c‖ < ε / 2 ∧
      ‖Wq.addY a c b (Wq.slope a c b d) - d‖ < ε / 2 := by
  let Wq := (W ⁄ ℚ_[p]).toAffine
  let C : ℝ := 60 * B ^ 4
  have ha1 : ‖Wq.a₁‖ ≤ 1 := W.a₁.2
  have ha2 : ‖Wq.a₂‖ ≤ 1 := W.a₂.2
  have ha3 : ‖Wq.a₃‖ ≤ 1 := W.a₃.2
  have ha4 : ‖Wq.a₄‖ ≤ 1 := W.a₄.2
  have ha6 : ‖Wq.a₆‖ ≤ 1 := W.a₆.2
  have ha0 : a ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at ha1_norm
    linarith
  have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha0
  have hca_lt : ‖c‖ < ‖a‖ :=
    hc_lt.trans_lt (by linarith [le_max_left (2 * B) (4 * C ^ 2 / ε ^ 2 + 1), ha_ge])
  have hac_ne : a ≠ c := fun h ↦ hca_lt.ne' (by simp [h])
  have hac_norm : ‖a - c‖ = ‖a‖ := by
    rw [sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by simp [hca_lt.ne']),
      max_eq_left (by simp [hca_lt.le])]
  let x₃ := Wq.addX a c (Wq.slope a c b d)
  let y₃ := Wq.addY a c b (Wq.slope a c b d)
  let K₁ : ℚ_[p] := -(2 * d + Wq.a₁ * c + Wq.a₃)
  let K₂ : ℚ_[p] := 2 * Wq.a₂ * c + 3 * c ^ 2 + Wq.a₄ - Wq.a₁ * d
  let K₃ : ℚ_[p] := d ^ 2 + Wq.a₁ * c * d - Wq.a₂ * c ^ 2 - 2 * c ^ 3 + Wq.a₆
  have hK₁ : ‖K₁‖ ≤ 4 * B := by
    dsimp only [K₁]
    rw [norm_neg]
    have h2_le : ‖(2 : ℚ_[p])‖ ≤ 1 := by
      simpa using IsUltrametricDist.norm_natCast_le_one ℚ_[p] 2
    have h2d : ‖2 * d‖ ≤ 4 * B :=
      (norm_mul _ _).trans_le ((mul_le_of_le_one_left (norm_nonneg _) h2_le).trans (by linarith))
    have ha1c : ‖Wq.a₁ * c‖ ≤ 4 * B :=
      (norm_mul _ _).trans_le ((mul_le_of_le_one_left (norm_nonneg _) ha1).trans (by linarith))
    refine (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le h2d ha1c))
        (ha3.trans (by linarith)))
  have hK₂ : ‖K₂‖ ≤ 7 * B ^ 2 := by
    dsimp only [K₂]
    have h2_le : ‖(2 : ℚ_[p])‖ ≤ 1 := by
      simpa using IsUltrametricDist.norm_natCast_le_one ℚ_[p] 2
    have h3_le : ‖(3 : ℚ_[p])‖ ≤ 1 := by
      simpa using IsUltrametricDist.norm_natCast_le_one ℚ_[p] 3
    have h2a : ‖2 * Wq.a₂ * c‖ ≤ B := by
      rw [norm_mul, norm_mul]
      calc ‖(2 : ℚ_[p])‖ * ‖Wq.a₂‖ * ‖c‖ ≤ 1 * 1 * B :=
            mul_le_mul (mul_le_mul h2_le ha2 (norm_nonneg _) zero_le_one)
              hc_lt (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 * 1)
        _ = B := by ring
    have h2a2 : ‖2 * Wq.a₂ * c‖ ≤ B ^ 2 := h2a.trans (by nlinarith [hB1])
    have h3c : ‖3 * c ^ 2‖ ≤ B ^ 2 := by
      rw [norm_mul, norm_pow]
      calc ‖(3 : ℚ_[p])‖ * ‖c‖ ^ 2 ≤ 1 * B ^ 2 :=
            mul_le_mul h3_le (pow_le_pow_left₀ (norm_nonneg _) hc_lt 2)
              (by positivity) zero_le_one
        _ = B ^ 2 := one_mul _
    have h1d : ‖Wq.a₁ * d‖ ≤ B :=
      (norm_mul _ _).trans_le ((mul_le_of_le_one_left (norm_nonneg _) ha1).trans hd_lt)
    have h23 : ‖2 * Wq.a₂ * c + 3 * c ^ 2‖ ≤ 7 * B ^ 2 :=
      (IsUltrametricDist.norm_add_le_max _ _).trans
        ((max_le h2a2 h3c).trans (by nlinarith [hB1]))
    refine norm_sub_le_max.trans (max_le ((IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le h23 (ha4.trans (by nlinarith [hB1])))) (h1d.trans (by nlinarith [hB1])))
  have hK₃ : ‖K₃‖ ≤ B ^ 3 := by
    dsimp only [K₃]
    have ht1 : ‖d ^ 2‖ ≤ B ^ 3 := by
      rw [norm_pow]
      exact (pow_le_pow_left₀ (norm_nonneg _) hd_lt 2).trans (by nlinarith only [hB1])
    have ht2 : ‖Wq.a₁ * c * d‖ ≤ B ^ 3 := by
      rw [norm_mul, norm_mul]
      have h1c : ‖Wq.a₁‖ * ‖c‖ ≤ B :=
        (mul_le_of_le_one_left (norm_nonneg _) ha1).trans hc_lt
      have h1cd : ‖Wq.a₁‖ * ‖c‖ * ‖d‖ ≤ B * B :=
        mul_le_mul h1c hd_lt (norm_nonneg _) (by positivity)
      exact h1cd.trans (by nlinarith only [hB1])
    have ht3 : ‖Wq.a₂ * c ^ 2‖ ≤ B ^ 3 := by
      rw [norm_mul, norm_pow]
      exact (mul_le_of_le_one_left (by positivity) ha2).trans
        ((pow_le_pow_left₀ (norm_nonneg _) hc_lt 2).trans (by nlinarith only [hB1]))
    have ht4 : ‖2 * c ^ 3‖ ≤ B ^ 3 := by
      rw [norm_mul, norm_pow]
      exact (mul_le_of_le_one_left (by positivity)
        (by simpa using IsUltrametricDist.norm_natCast_le_one ℚ_[p] 2)).trans
        (pow_le_pow_left₀ (norm_nonneg _) hc_lt 3)
    have ht5 : ‖Wq.a₆‖ ≤ B ^ 3 := ha6.trans (one_le_pow₀ hB1)
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (norm_sub_le_max.trans
      (max_le (norm_sub_le_max.trans (max_le ((IsUltrametricDist.norm_add_le_max _ _).trans
        (max_le ht1 ht2)) ht3)) ht4)) ht5)
  have h1_B3 : 1 ≤ B ^ 3 := one_le_pow₀ hB1
  have hB_B3 : B ≤ B ^ 3 := le_self_pow₀ hB1 (by decide)
  have hB2_B3 : B ^ 2 ≤ B ^ 3 := by
    calc B ^ 2 = B ^ 2 * 1 := (mul_one _).symm
      _ ≤ B ^ 2 * B := mul_le_mul_of_nonneg_left hB1 (sq_nonneg _)
      _ = B ^ 3 := by ring
  have hB3_B4 : B ^ 3 ≤ B ^ 4 := by
    calc B ^ 3 = B ^ 3 * 1 := (mul_one _).symm
      _ ≤ B ^ 3 * B := mul_le_mul_of_nonneg_left hB1 (by positivity)
      _ = B ^ 4 := by ring
  have h1_B4 : 1 ≤ B ^ 4 := one_le_pow₀ hB1
  have hx3_diff : (x₃ - c) * (a - c) ^ 2 = K₁ * b + K₂ * a + K₃ := by
    have ha_eq := (WeierstrassCurve.Affine.equation_iff _ _).mp ha.1
    have hsl := WeierstrassCurve.Affine.slope_of_X_ne hac_ne (W := Wq) (y₁ := b) (y₂ := d)
    dsimp only [x₃, WeierstrassCurve.Affine.addX, K₁, K₂, K₃]
    rw [hsl]
    have hsub0 : a - c ≠ 0 := sub_ne_zero.mpr hac_ne
    field_simp [hsub0]
    linear_combination ha_eq
  have hbb : 1 ≤ ‖b‖ := (ha1_norm.trans hba_lt).le
  have hP₃_norm : ‖(x₃ - c) * (a - c) ^ 2‖ ≤ (10 * B ^ 3) * ‖b‖ := by
    rw [hx3_diff]
    have p1 : ‖K₁ * b‖ ≤ (10 * B ^ 3) * ‖b‖ := by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right
        (hK₁.trans (by linarith only [hB_B3, h1_B3])) (norm_nonneg _)
    have p2 : ‖K₂ * a‖ ≤ (10 * B ^ 3) * ‖b‖ := by
      rw [norm_mul]
      exact (mul_le_mul hK₂ hba_lt.le (norm_nonneg _) (by positivity)).trans
        (mul_le_mul_of_nonneg_right (by linarith only [hB2_B3, h1_B3]) (norm_nonneg _))
    have p3 : ‖K₃‖ ≤ (10 * B ^ 3) * ‖b‖ := by
      have h1 : B ^ 3 ≤ 10 * B ^ 3 := by linarith only [h1_B3]
      have h2 : 10 * B ^ 3 ≤ (10 * B ^ 3) * ‖b‖ := le_mul_of_one_le_right (by positivity) hbb
      exact hK₃.trans (h1.trans h2)
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le p1 p2)) p3)
  have h_a_bound : 4 * C ^ 2 / ε ^ 2 < ‖a‖ := by
    have := (le_max_right (2 * B) (4 * C ^ 2 / ε ^ 2 + 1)).trans ha_ge
    linarith
  have hx3_lt : ‖x₃ - c‖ < ε / 2 := by
    have hx3_sq : ‖x₃ - c‖ ^ 2 ≤ C ^ 2 / ‖a‖ := by
      have hle : ‖x₃ - c‖ ≤ C * ‖b‖ / ‖a‖ ^ 2 := by
        rw [← hac_norm, ← norm_pow,
          le_div_iff₀ (norm_pos_iff.mpr (pow_ne_zero 2 (sub_ne_zero.mpr hac_ne))), ← norm_mul]
        have h10_C : 10 * B ^ 3 ≤ C := by
          dsimp [C]
          linarith only [hB3_B4, h1_B4]
        exact hP₃_norm.trans (mul_le_mul_of_nonneg_right h10_C (norm_nonneg _))
      have hle_sq := pow_le_pow_left₀ (norm_nonneg _) hle 2
      refine hle_sq.trans_eq ?_
      rw [div_pow, mul_pow, hb_sq]
      field_simp [ha_pos.ne']
    have h_eps : C ^ 2 / ‖a‖ < (ε / 2) ^ 2 := by
      rw [div_lt_iff₀ ha_pos]
      have h_mul : (ε / 2) ^ 2 * (4 * C ^ 2 / ε ^ 2) < (ε / 2) ^ 2 * ‖a‖ :=
        mul_lt_mul_of_pos_left h_a_bound (sq_pos_of_pos (half_pos hε))
      have h_id : (ε / 2) ^ 2 * (4 * C ^ 2 / ε ^ 2) = C ^ 2 := by
        field_simp [hε.ne']
        ring
      linarith only [h_mul, h_id]
    exact (sq_lt_sq₀ (norm_nonneg _) (half_pos hε).le).mp (hx3_sq.trans_lt h_eps)
  have hy3_diff : (y₃ - d) * (a - c) ^ 3 =
      (-K₁) * (b ^ 2 - (a - c) ^ 3) - b * (K₂ * a + K₃) + d * ((x₃ - c) * (a - c) ^ 2) -
        Wq.a₁ * (a - c) * ((x₃ - c) * (a - c) ^ 2) := by
    have hsl := WeierstrassCurve.Affine.slope_of_X_ne hac_ne (W := Wq) (y₁ := b) (y₂ := d)
    dsimp only [y₃]
    rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY,
      WeierstrassCurve.Affine.negAddY]
    change (-(Wq.slope a c b d * (x₃ - a) + b) - Wq.a₁ * x₃ - Wq.a₃ - d) * (a - c) ^ 3 = _
    rw [hsl]
    have hsub0 : a - c ≠ 0 := sub_ne_zero.mpr hac_ne
    field_simp [hsub0]
    have hx3_d := hx3_diff
    dsimp only [K₁, K₂, K₃] at hx3_d ⊢
    linear_combination -b * hx3_d
  have hb2_sub : b ^ 2 - (a - c) ^ 3 =
      (Wq.a₂ + 3 * c) * a ^ 2 + (Wq.a₄ - 3 * c ^ 2) * a + (Wq.a₆ + c ^ 3) -
        Wq.a₁ * a * b - Wq.a₃ * b := by
    have ha_eq := (WeierstrassCurve.Affine.equation_iff _ _).mp ha.1
    linear_combination ha_eq
  have hb2_sub_norm : ‖b ^ 2 - (a - c) ^ 3‖ ≤ 10 * B ^ 3 * (‖a‖ * ‖b‖) := by
    rw [hb2_sub]
    have ha1b1 : 1 ≤ ‖a‖ * ‖b‖ := one_le_mul_of_one_le_of_one_le ha1_norm.le hbb
    have ha_le_ab : ‖a‖ ≤ ‖a‖ * ‖b‖ := le_mul_of_one_le_right ha_pos.le hbb
    have hb_le_ab : ‖b‖ ≤ ‖a‖ * ‖b‖ :=
      le_mul_of_one_le_left (norm_nonneg _) ha1_norm.le
    have ha2_le_ab : ‖a‖ ^ 2 ≤ ‖a‖ * ‖b‖ := by
      rw [sq]
      exact mul_le_mul_of_nonneg_left hba_lt.le ha_pos.le
    have h3_le : ‖(3 : ℚ_[p])‖ ≤ 1 := by
      simpa using IsUltrametricDist.norm_natCast_le_one ℚ_[p] 3
    have h1_B2 : 1 ≤ B ^ 2 := one_le_pow₀ hB1
    have hc1n : ‖Wq.a₂ + 3 * c‖ ≤ 3 * B := by
      refine (IsUltrametricDist.norm_add_le_max _ _).trans
        (max_le (ha2.trans (by linarith only [hB1])) ?_)
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) h3_le).trans
        (hc_lt.trans (by linarith only [hB1]))
    have hc2n : ‖Wq.a₄ - 3 * c ^ 2‖ ≤ 3 * B ^ 2 := by
      refine norm_sub_le_max.trans (max_le (ha4.trans (by linarith only [h1_B2])) ?_)
      calc ‖3 * c ^ 2‖ = ‖(3 : ℚ_[p])‖ * ‖c‖ ^ 2 := by rw [norm_mul, norm_pow]
        _ ≤ 1 * B ^ 2 :=
            mul_le_mul h3_le (pow_le_pow_left₀ (norm_nonneg _) hc_lt 2) (sq_nonneg _) zero_le_one
        _ ≤ 3 * B ^ 2 := by linarith only [h1_B2]
    have hc3n : ‖Wq.a₆ + c ^ 3‖ ≤ B ^ 3 := by
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (ha6.trans h1_B3) ?_)
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) hc_lt 3
    have hs1 : ‖(Wq.a₂ + 3 * c) * a ^ 2‖ ≤ 10 * B ^ 3 * (‖a‖ * ‖b‖) := by
      rw [norm_mul, norm_pow]
      exact (mul_le_mul hc1n ha2_le_ab (sq_nonneg _) (by positivity)).trans
        (mul_le_mul_of_nonneg_right (by linarith only [hB_B3, h1_B3])
          (mul_nonneg ha_pos.le (norm_nonneg _)))
    have hs2 : ‖(Wq.a₄ - 3 * c ^ 2) * a‖ ≤ 10 * B ^ 3 * (‖a‖ * ‖b‖) := by
      rw [norm_mul]
      exact (mul_le_mul hc2n ha_le_ab (norm_nonneg _) (by positivity)).trans
        (mul_le_mul_of_nonneg_right (by linarith only [hB2_B3, h1_B3])
          (mul_nonneg ha_pos.le (norm_nonneg _)))
    have hs3 : ‖Wq.a₆ + c ^ 3‖ ≤ 10 * B ^ 3 * (‖a‖ * ‖b‖) :=
      hc3n.trans ((by linarith only [h1_B3] : B ^ 3 ≤ 10 * B ^ 3).trans
        (le_mul_of_one_le_right (by positivity) ha1b1))
    have hs4 : ‖Wq.a₁ * a * b‖ ≤ 10 * B ^ 3 * (‖a‖ * ‖b‖) := by
      rw [norm_mul, norm_mul]
      exact (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left ha_pos.le ha1) (norm_nonneg _)).trans
        (le_mul_of_one_le_left (mul_nonneg ha_pos.le (norm_nonneg _)) (by linarith only [h1_B3]))
    have hs5 : ‖Wq.a₃ * b‖ ≤ 10 * B ^ 3 * (‖a‖ * ‖b‖) := by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) ha3).trans
        (hb_le_ab.trans
          (le_mul_of_one_le_left (mul_nonneg ha_pos.le (norm_nonneg _)) (by linarith only [h1_B3])))
    exact norm_sub_le_max.trans (max_le (norm_sub_le_max.trans (max_le
      ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le
        ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le hs1 hs2)) hs3)) hs4)) hs5)
  have hy3_num : ‖(y₃ - d) * (a - c) ^ 3‖ ≤ C * (‖a‖ * ‖b‖) := by
    rw [hy3_diff]
    have h_t1 : ‖(-K₁) * (b ^ 2 - (a - c) ^ 3)‖ ≤ (40 * B ^ 4) * (‖a‖ * ‖b‖) := by
      rw [norm_mul, norm_neg]
      exact (mul_le_mul hK₁ hb2_sub_norm (norm_nonneg _) (by positivity)).trans
        (le_of_eq (by ring))
    have h_t2 : ‖b * (K₂ * a + K₃)‖ ≤ (8 * B ^ 3) * (‖a‖ * ‖b‖) := by
      rw [norm_mul]
      have hKa : ‖K₂ * a + K₃‖ ≤ (8 * B ^ 3) * ‖a‖ := by
        refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
        · rw [norm_mul]
          exact (mul_le_mul_of_nonneg_right hK₂ ha_pos.le).trans
            (mul_le_mul_of_nonneg_right (by linarith only [hB2_B3, h1_B3]) ha_pos.le)
        · exact hK₃.trans (calc B ^ 3 ≤ 8 * B ^ 3 := by linarith only [h1_B3]
            _ ≤ 8 * B ^ 3 * ‖a‖ := le_mul_of_one_le_right (by positivity) ha1_norm.le)
      exact (mul_le_mul_of_nonneg_left hKa (norm_nonneg _)).trans (le_of_eq (by ring))
    have h_t3 : ‖d * ((x₃ - c) * (a - c) ^ 2)‖ ≤ (10 * B ^ 4) * (‖a‖ * ‖b‖) := by
      rw [norm_mul]
      calc ‖d‖ * ‖(x₃ - c) * (a - c) ^ 2‖ ≤ B * ((10 * B ^ 3) * ‖b‖) :=
            mul_le_mul hd_lt hP₃_norm (norm_nonneg _) (by positivity)
        _ = (10 * B ^ 4) * ‖b‖ := by ring
        _ ≤ (10 * B ^ 4) * (‖a‖ * ‖b‖) :=
            mul_le_mul_of_nonneg_left
              (le_mul_of_one_le_left (norm_nonneg _) ha1_norm.le) (by positivity)
    have h_t4 :
        ‖Wq.a₁ * (a - c) * ((x₃ - c) * (a - c) ^ 2)‖ ≤
          (10 * B ^ 3) * (‖a‖ * ‖b‖) := by
      rw [norm_mul, norm_mul, hac_norm]
      calc ‖Wq.a₁‖ * ‖a‖ * ‖(x₃ - c) * (a - c) ^ 2‖
          ≤ 1 * ‖a‖ * ((10 * B ^ 3) * ‖b‖) :=
            mul_le_mul (mul_le_mul_of_nonneg_right ha1 ha_pos.le)
              hP₃_norm (norm_nonneg _) (by positivity)
        _ = (10 * B ^ 3) * (‖a‖ * ‖b‖) := by ring
    have h40_C : 40 * B ^ 4 ≤ C := by
      dsimp [C]
      linarith only [h1_B4]
    have h8_C : 8 * B ^ 3 ≤ C := by
      dsimp [C]
      linarith only [hB3_B4, h1_B4]
    have h10_4_C : 10 * B ^ 4 ≤ C := by
      dsimp [C]
      linarith only [h1_B4]
    have h10_3_C : 10 * B ^ 3 ≤ C := by
      dsimp [C]
      linarith only [hB3_B4, h1_B4]
    have hC1 : (40 * B ^ 4) * (‖a‖ * ‖b‖) ≤ C * (‖a‖ * ‖b‖) :=
      mul_le_mul_of_nonneg_right h40_C (mul_nonneg ha_pos.le (norm_nonneg _))
    have hC2 : (8 * B ^ 3) * (‖a‖ * ‖b‖) ≤ C * (‖a‖ * ‖b‖) :=
      mul_le_mul_of_nonneg_right h8_C (mul_nonneg ha_pos.le (norm_nonneg _))
    have hC3 : (10 * B ^ 4) * (‖a‖ * ‖b‖) ≤ C * (‖a‖ * ‖b‖) :=
      mul_le_mul_of_nonneg_right h10_4_C (mul_nonneg ha_pos.le (norm_nonneg _))
    have hC4 : (10 * B ^ 3) * (‖a‖ * ‖b‖) ≤ C * (‖a‖ * ‖b‖) :=
      mul_le_mul_of_nonneg_right h10_3_C (mul_nonneg ha_pos.le (norm_nonneg _))
    exact norm_sub_le_max.trans (max_le ((IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (norm_sub_le_max.trans (max_le (h_t1.trans hC1) (h_t2.trans hC2)))
        (h_t3.trans hC3))) (h_t4.trans hC4))
  have hy3_lt : ‖y₃ - d‖ < ε / 2 := by
    have hy3_sq : ‖y₃ - d‖ ^ 2 ≤ C ^ 2 / ‖a‖ := by
      have hle : ‖y₃ - d‖ ≤ C * ‖b‖ / ‖a‖ ^ 2 := by
        rw [le_div_iff₀ (sq_pos_of_pos ha_pos)]
        have hy3_num' : ‖y₃ - d‖ * ‖a‖ ^ 3 ≤ C * (‖a‖ * ‖b‖) := by
          have hnorm_eq : ‖y₃ - d‖ * ‖a‖ ^ 3 = ‖(y₃ - d) * (a - c) ^ 3‖ := by
            rw [norm_mul, norm_pow, hac_norm]
          exact hnorm_eq.symm ▸ hy3_num
        have hdiv : ‖a‖ ^ 3 / ‖a‖ = ‖a‖ ^ 2 := by
          rw [pow_succ, mul_div_cancel_right₀ _ ha_pos.ne']
        calc ‖y₃ - d‖ * ‖a‖ ^ 2
            = (‖y₃ - d‖ * ‖a‖ ^ 3) / ‖a‖ := by rw [mul_div_assoc, hdiv]
          _ ≤ C * (‖a‖ * ‖b‖) / ‖a‖ := div_le_div_of_nonneg_right hy3_num' ha_pos.le
          _ = C * ‖b‖ := by
              rw [← mul_assoc, mul_comm C ‖a‖, mul_assoc, mul_div_cancel_left₀ _ ha_pos.ne']
      have hle_sq := pow_le_pow_left₀ (norm_nonneg _) hle 2
      refine hle_sq.trans_eq ?_
      rw [div_pow, mul_pow, hb_sq, ← pow_mul, show (2 * 2 : ℕ) = 1 + 3 by rfl, pow_add, pow_one,
        mul_div_mul_right _ _ (pow_ne_zero 3 ha_pos.ne')]
    have h_eps : C ^ 2 / ‖a‖ < (ε / 2) ^ 2 := by
      rw [div_lt_iff₀ ha_pos]
      have h_mul : (ε / 2) ^ 2 * (4 * C ^ 2 / ε ^ 2) < (ε / 2) ^ 2 * ‖a‖ :=
        mul_lt_mul_of_pos_left h_a_bound (sq_pos_of_pos (half_pos hε))
      have h_id : (ε / 2) ^ 2 * (4 * C ^ 2 / ε ^ 2) = C ^ 2 := by
        field_simp [hε.ne']
        ring
      linarith only [h_mul, h_id]
    exact (sq_lt_sq₀ (norm_nonneg _) (half_pos hε).le).mp (hy3_sq.trans_lt h_eps)
  exact ⟨hx3_lt, hy3_lt⟩

private lemma continuousAt_add_zero_left_integral (W : WeierstrassCurve ℤ_[p])
    {x₀ y₀ : ℚ_[p]} (h₀ : (W ⁄ ℚ_[p]).toAffine.Nonsingular x₀ y₀) :
    ContinuousAt (fun pq : (W ⁄ ℚ_[p]).toAffine.Point × (W ⁄ ℚ_[p]).toAffine.Point ↦ pq.1 + pq.2)
      (0, .some x₀ y₀ h₀) := by
  let Wq := (W ⁄ ℚ_[p]).toAffine
  rw [ContinuousAt, zero_add]
  intro S hS
  have hS_aff : {q : {q : ℚ_[p] × ℚ_[p] // Wq.Nonsingular q.1 q.2} | .some q.1.1 q.1.2 q.2 ∈ S} ∈
      𝓝 ⟨(x₀, y₀), h₀⟩ := (continuous_affineSome (W ⁄ ℚ_[p])).continuousAt.preimage_mem_nhds hS
  rw [nhds_subtype_eq_comap, Filter.mem_comap, nhds_prod_eq] at hS_aff
  obtain ⟨T, hT, hTS⟩ := hS_aff
  obtain ⟨U₁, hU₁, U₂, hU₂, hU₁₂⟩ := Filter.mem_prod_iff.mp hT
  obtain ⟨ε₁, hε₁, hB₁⟩ := Metric.mem_nhds_iff.mp hU₁
  obtain ⟨ε₂, hε₂, hB₂⟩ := Metric.mem_nhds_iff.mp hU₂
  let ε : ℝ := min 1 (min ε₁ ε₂)
  have hε : 0 < ε := lt_min one_pos (lt_min hε₁ hε₂)
  let B : ℝ := max 1 (max ‖x₀‖ ‖y₀‖) + 1
  have hB1 : 1 ≤ B := by linarith [le_max_left 1 (max ‖x₀‖ ‖y₀‖)]
  obtain ⟨k, hk_pos, hk_pow⟩ := exists_pos_p_pow_two_mul_ge p (max (2 * B) (4 * (60 * B ^ 4) ^ 2 / ε ^ 2 + 1))
  let V₁ : Set Wq.Point := {P | P = 0 ∨ ∃ x y h, P = .some x y h ∧ 1 < ‖x‖ ∧ (k : ℤ) ≤ (-x / y).valuation}
  have hV₁_nhds : V₁ ∈ 𝓝 (0 : Wq.Point) := (mem_nhds_zero_integral_iff W V₁).mpr ⟨k, hk_pos, Set.Subset.rfl⟩
  rw [Filter.mem_map, nhds_prod_eq]
  refine Filter.mem_of_superset (Filter.prod_mem_prod hV₁_nhds
    (mem_nhds_some_norm_lt (W ⁄ ℚ_[p]) h₀ (half_pos hε) (half_pos hε))) ?_
  rintro ⟨P, Q⟩ ⟨hPV₁, c, d, hc, rfl, hc0, hd0⟩
  change (P + .some c d hc : Wq.Point) ∈ S
  have hε1 : ε ≤ 1 := min_le_left 1 (min ε₁ ε₂)
  have hx₀B : ‖x₀‖ ≤ B := by linarith [(le_max_left ‖x₀‖ ‖y₀‖).trans (le_max_right 1 (max ‖x₀‖ ‖y₀‖))]
  have hy₀B : ‖y₀‖ ≤ B := by linarith [(le_max_right ‖x₀‖ ‖y₀‖).trans (le_max_right 1 (max ‖x₀‖ ‖y₀‖))]
  have hc_lt : ‖c‖ ≤ B := by
    have := IsUltrametricDist.norm_add_le_max (c - x₀) x₀; rw [sub_add_cancel] at this
    exact this.trans (max_le (hc0.le.trans (by linarith [hε1, hB1])) hx₀B)
  have hd_lt : ‖d‖ ≤ B := by
    have := IsUltrametricDist.norm_add_le_max (d - y₀) y₀; rw [sub_add_cancel] at this
    exact this.trans (max_le (hd0.le.trans (by linarith [hε1, hB1])) hy₀B)
  have hε1_lt : ε / 2 ≤ ε₁ := (half_lt_self hε).le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hε2_lt : ε / 2 ≤ ε₂ := (half_lt_self hε).le.trans ((min_le_right _ _).trans (min_le_right _ _))
  rcases hPV₁ with rfl | ⟨a, b, ha, rfl, ha1_norm, ha_val⟩
  · rw [zero_add]
    exact hTS (a := ⟨(c, d), hc⟩) (hU₁₂ ⟨hB₁ (Metric.mem_ball.mpr (by simpa [dist_eq_norm] using hc0.trans_le hε1_lt)),
      hB₂ (Metric.mem_ball.mpr (by simpa [dist_eq_norm] using hd0.trans_le hε2_lt))⟩)
  · obtain ⟨hb_sq, hba_lt⟩ := norm_y_sq_eq_x_cube_of_integral W ha.1 ha1_norm
    have ha_ge : max (2 * B) (4 * (60 * B ^ 4) ^ 2 / ε ^ 2 + 1) ≤ ‖a‖ :=
      hk_pow.trans (norm_x_ge_of_val_le W ha.1 ha1_norm ha_val)
    have hca_lt : ‖c‖ < ‖a‖ := hc_lt.trans_lt (by linarith [le_max_left (2 * B) (4 * (60 * B ^ 4) ^ 2 / ε ^ 2 + 1)])
    have hac_ne : a ≠ c := fun h ↦ hca_lt.ne' (by simp [h])
    have hne_pair : ¬(a = c ∧ b = Wq.negY c d) := fun h ↦ hac_ne h.1
    rw [WeierstrassCurve.Affine.Point.add_some hne_pair]
    obtain ⟨hx3_lt, hy3_lt⟩ := norm_sub_add_lt_of_integral W hε hB1 ha hc_lt hd_lt ha1_norm hb_sq hba_lt ha_ge
    refine hTS (a := ⟨(Wq.addX a c (Wq.slope a c b d), Wq.addY a c b (Wq.slope a c b d)),
      WeierstrassCurve.Affine.nonsingular_add ha hc hne_pair⟩)
      (hU₁₂ ⟨hB₁ (Metric.mem_ball.mpr ?_), hB₂ (Metric.mem_ball.mpr ?_)⟩)
    · rw [dist_eq_norm, show Wq.addX a c (Wq.slope a c b d) - x₀ = (Wq.addX a c (Wq.slope a c b d) - c) + (c - x₀) from by ring]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt ((max_lt hx3_lt hc0).trans_le hε1_lt)
    · rw [dist_eq_norm, show Wq.addY a c b (Wq.slope a c b d) - y₀ = (Wq.addY a c b (Wq.slope a c b d) - d) + (d - y₀) from by ring]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt ((max_lt hy3_lt hd0).trans_le hε2_lt)

private lemma norm_xCoord_add_ge_min_of_integral (W : WeierstrassCurve ℤ_[p])
    {x₁ y₁ x₂ y₂ x₃ y₃ : ℚ_[p]}
    (h₁ : (W ⁄ ℚ_[p]).toAffine.Equation x₁ y₁) (h₂ : (W ⁄ ℚ_[p]).toAffine.Equation x₂ y₂)
    (hx₁ : 1 < ‖x₁‖) (hx₂ : 1 < ‖x₂‖)
    (hne : ¬(x₁ = x₂ ∧ y₁ = (W ⁄ ℚ_[p]).toAffine.negY x₂ y₂))
    (hx₃_eq : x₃ = (W ⁄ ℚ_[p]).toAffine.addX x₁ x₂ ((W ⁄ ℚ_[p]).toAffine.slope x₁ x₂ y₁ y₂))
    (hy₃_eq : y₃ = (W ⁄ ℚ_[p]).toAffine.addY x₁ x₂ y₁ ((W ⁄ ℚ_[p]).toAffine.slope x₁ x₂ y₁ y₂))
    (h₃ : (W ⁄ ℚ_[p]).toAffine.Equation x₃ y₃) :
    min ‖x₁‖ ‖x₂‖ ≤ ‖x₃‖ := by
  by_contra! hlt
  let Wq := (W ⁄ ℚ_[p]).toAffine
  have hlt₁ : ‖x₃‖ < ‖x₁‖ := hlt.trans_le (min_le_left _ _)
  have hlt₂ : ‖x₃‖ < ‖x₂‖ := hlt.trans_le (min_le_right _ _)
  have hx13_ne : x₁ ≠ x₃ := fun h ↦ hlt₁.ne' (by simp [h])
  have hx23_ne : x₂ ≠ x₃ := fun h ↦ hlt₂.ne' (by simp [h])
  obtain ⟨hy₁_sq, hxy₁⟩ := norm_y_sq_eq_x_cube_of_integral W h₁ hx₁
  obtain ⟨hy₂_sq, hxy₂⟩ := norm_y_sq_eq_x_cube_of_integral W h₂ hx₂
  let l : ℚ_[p] := Wq.slope x₁ x₂ y₁ y₂
  let ν : ℚ_[p] := y₁ - l * x₁
  let y₃' : ℚ_[p] := Wq.negY x₃ y₃
  have h₃' : Wq.Equation x₃ y₃' := (WeierstrassCurve.Affine.equation_neg _ _).mpr h₃
  have hy3'_eq : y₃' = l * x₃ + ν := by
    dsimp only [y₃', l, ν, Wq]
    rw [hy₃_eq, hx₃_eq, WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY_negY,
      WeierstrassCurve.Affine.negAddY]; ring
  have hy2_eq : y₂ = l * x₂ + ν := by
    dsimp only [l, ν]
    by_cases h12 : x₁ = x₂
    · subst h12; rw [(WeierstrassCurve.Affine.Y_eq_of_X_eq h₁ h₂ rfl).resolve_right (fun h ↦ hne ⟨rfl, h⟩)]; ring
    · rw [WeierstrassCurve.Affine.slope_of_X_ne h12]; field_simp [sub_ne_zero.mpr h12]; ring
  have hy3'_lt : ∀ {x y : ℚ_[p]}, 1 < ‖x‖ → ‖y‖ ^ 2 = ‖x‖ ^ 3 → ‖x‖ < ‖y‖ → ‖x₃‖ < ‖x‖ → ‖y₃'‖ < ‖y‖ := by
    intro x y hx hy_sq hxy hlt_x
    by_cases hx3_le : ‖x₃‖ ≤ 1
    · exact (norm_y_le_one_of_integral W (by simpa [Wq] using h₃') hx3_le).trans_lt (hx.trans hxy)
    · obtain ⟨hy3'_sq, _⟩ := norm_y_sq_eq_x_cube_of_integral W (by simpa [Wq] using h₃') (not_le.mp hx3_le)
      exact (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        (by rw [hy3'_sq, hy_sq]; exact pow_lt_pow_left₀ hlt_x (norm_nonneg _) (by decide))
  have hy3'_lt₁ : ‖y₃'‖ < ‖y₁‖ := hy3'_lt hx₁ hy₁_sq hxy₁ hlt₁
  have hy3'_lt₂ : ‖y₃'‖ < ‖y₂‖ := hy3'_lt hx₂ hy₂_sq hxy₂ hlt₂
  have hl_eq₁ : l = (y₁ - y₃') / (x₁ - x₃) := by
    dsimp only [ν] at hy3'_eq; rw [eq_div_iff (sub_ne_zero.mpr hx13_ne)]; linear_combination hy3'_eq
  have hl_eq₂ : l = (y₂ - y₃') / (x₂ - x₃) := by
    rw [eq_div_iff (sub_ne_zero.mpr hx23_ne)]; linear_combination -hy2_eq + hy3'_eq
  have hl_norm₁ : ‖l‖ = ‖y₁‖ / ‖x₁‖ := by
    rw [hl_eq₁, norm_div, norm_sub_eq_left_of_lt hy3'_lt₁, norm_sub_eq_left_of_lt hlt₁]
  have hl_norm₂ : ‖l‖ = ‖y₂‖ / ‖x₂‖ := by
    rw [hl_eq₂, norm_div, norm_sub_eq_left_of_lt hy3'_lt₂, norm_sub_eq_left_of_lt hlt₂]
  have hx1_pos : 0 < ‖x₁‖ := one_pos.trans hx₁
  have hx2_pos : 0 < ‖x₂‖ := one_pos.trans hx₂
  have hl_sq₁ : ‖l‖ ^ 2 = ‖x₁‖ := by rw [hl_norm₁, div_pow, hy₁_sq]; field_simp [hx1_pos.ne']
  have hl_sq₂ : ‖l‖ ^ 2 = ‖x₂‖ := by rw [hl_norm₂, div_pow, hy₂_sq]; field_simp [hx2_pos.ne']
  have hx12_eq : ‖x₁‖ = ‖x₂‖ := hl_sq₁.symm.trans hl_sq₂
  have hvieta : x₁ * x₂ + x₁ * x₃ + x₂ * x₃ = Wq.a₄ - 2 * l * ν - Wq.a₁ * ν - Wq.a₃ * l := by
    have hsum_x : x₁ + x₂ + x₃ = l ^ 2 + Wq.a₁ * l - Wq.a₂ := by
      rw [hx₃_eq]; simp only [WeierstrassCurve.Affine.addX]; dsimp only [l, Wq]; ring
    by_cases h12 : x₁ = x₂
    · subst h12
      have hb := (WeierstrassCurve.Affine.Y_eq_of_X_eq h₁ h₂ rfl).resolve_right (fun h ↦ hne ⟨rfl, h⟩)
      have hsl_eq := WeierstrassCurve.Affine.slope_of_Y_ne (W := Wq) rfl (fun h ↦ hne ⟨rfl, hb ▸ h⟩)
      have hden0 : 2 * y₁ + Wq.a₁ * x₁ + Wq.a₃ ≠ 0 := fun h0 ↦ hne ⟨rfl, by
        rw [← hb, WeierstrassCurve.Affine.negY]; linear_combination h0⟩
      have hl_tan : l * (2 * y₁ + Wq.a₁ * x₁ + Wq.a₃) =
          3 * x₁ ^ 2 + 2 * Wq.a₂ * x₁ + Wq.a₄ - Wq.a₁ * y₁ := by
        dsimp only [l]; rw [← hb, hsl_eq, show y₁ - Wq.negY x₁ y₁ = 2 * y₁ + Wq.a₁ * x₁ + Wq.a₃ from by
          simp [WeierstrassCurve.Affine.negY]; ring, div_mul_cancel₀ _ hden0]
      have hν_eq : y₁ = l * x₁ + ν := by dsimp [ν]; ring
      linear_combination -(Wq.a₁ + 2 * l) * hν_eq + hl_tan + 2 * x₁ * hsum_x
    · have ha_eq := (WeierstrassCurve.Affine.equation_iff _ _).mp h₁
      have hc_eq := (WeierstrassCurve.Affine.equation_iff _ _).mp h₂
      have hν₁ : y₁ = l * x₁ + ν := by dsimp [ν]; ring
      have hdiff : (x₁ - x₂) * ((x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2) + (Wq.a₂ - Wq.a₁ * l - l ^ 2) * (x₁ + x₂) +
          (Wq.a₄ - 2 * l * ν - Wq.a₁ * ν - Wq.a₃ * l)) = 0 := by
        linear_combination -ha_eq + hc_eq + (y₁ + l * x₁ + ν + Wq.a₁ * x₁ + Wq.a₃) * hν₁ -
          (y₂ + l * x₂ + ν + Wq.a₁ * x₂ + Wq.a₃) * hy2_eq
      linear_combination -(mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr h12) + (x₁ + x₂) * hsum_x
  have hl1 : 1 < ‖l‖ := by nlinarith [norm_nonneg l, hl_sq₁.symm ▸ hx₁]
  have hν_eq : ν = y₃' - l * x₃ := by linear_combination -hy3'_eq
  have hl_y3'_lt : ‖l‖ * ‖y₃'‖ < ‖x₁‖ ^ 2 := by
    refine (sq_lt_sq₀ (by positivity) (by positivity)).mp ?_
    rw [mul_pow, hl_sq₁]
    by_cases hx3_le : ‖x₃‖ ≤ 1
    · have hy3'_le := norm_y_le_one_of_integral W (by simpa [Wq] using h₃') hx3_le
      calc ‖x₁‖ * ‖y₃'‖ ^ 2 ≤ ‖x₁‖ * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hy3'_le) hx1_pos.le
        _ < ‖x₁‖ ^ 4 := by simpa [← pow_succ'] using mul_lt_mul_of_pos_left (one_lt_pow₀ hx₁ (by decide : 3 ≠ 0)) hx1_pos
        _ = (‖x₁‖ ^ 2) ^ 2 := by ring
    · obtain ⟨hy3'_sq, _⟩ := norm_y_sq_eq_x_cube_of_integral W (by simpa [Wq] using h₃') (lt_of_not_ge hx3_le)
      rw [hy3'_sq]; calc ‖x₁‖ * ‖x₃‖ ^ 3 < ‖x₁‖ * ‖x₁‖ ^ 3 := mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hlt₁ (norm_nonneg _) (by decide)) hx1_pos
        _ = (‖x₁‖ ^ 2) ^ 2 := by ring
  have hlx3_lt : ‖l‖ * (‖l‖ * ‖x₃‖) < ‖x₁‖ ^ 2 := by
    rw [← mul_assoc, ← sq, hl_sq₁]; exact (mul_lt_mul_of_pos_left hlt₁ hx1_pos).trans_eq (sq _).symm
  have hν_lt : ‖ν‖ < ‖x₁‖ ^ 2 := by
    rw [hν_eq]; refine norm_sub_le_max.trans_lt (max_lt (hy3'_lt₁.trans ?_) ?_)
    · exact (sq_lt_sq₀ (norm_nonneg _) (sq_nonneg _)).mp (by rw [hy₁_sq]; nlinarith [pow_pos hx1_pos 3])
    · rw [norm_mul]; exact (mul_le_mul_of_nonneg_right (le_self_pow₀ hl1.le two_ne_zero) (norm_nonneg _)).trans_lt
        (by rw [hl_sq₁]; exact (mul_lt_mul_of_pos_left hlt₁ hx1_pos).trans_eq (sq _).symm)
  have h2lν : ‖2 * l * ν‖ < ‖x₁‖ ^ 2 := by
    rw [norm_mul, norm_mul]
    have h2l : ‖(2 : ℚ_[p])‖ * ‖l‖ ≤ ‖l‖ := mul_le_of_le_one_left (norm_nonneg _) (by simpa using IsUltrametricDist.norm_natCast_le_one ℚ_[p] 2)
    have hlν_lt : ‖l‖ * ‖ν‖ < ‖x₁‖ ^ 2 := by
      rw [hν_eq]; calc ‖l‖ * ‖y₃' - l * x₃‖ ≤ ‖l‖ * max ‖y₃'‖ ‖l * x₃‖ := mul_le_mul_of_nonneg_left norm_sub_le_max (norm_nonneg _)
        _ = max (‖l‖ * ‖y₃'‖) (‖l‖ * (‖l‖ * ‖x₃‖)) := by rw [mul_max_of_nonneg _ _ (norm_nonneg _), norm_mul]
        _ < ‖x₁‖ ^ 2 := max_lt hl_y3'_lt hlx3_lt
    exact (mul_le_mul_of_nonneg_right h2l (norm_nonneg _)).trans_lt hlν_lt
  have ha1ν : ‖Wq.a₁ * ν‖ < ‖x₁‖ ^ 2 := (norm_mul _ _).trans_lt ((mul_le_of_le_one_left (norm_nonneg _) W.a₁.2).trans_lt hν_lt)
  have ha3l : ‖Wq.a₃ * l‖ < ‖x₁‖ ^ 2 := (norm_mul _ _).trans_lt ((mul_le_of_le_one_left (norm_nonneg _) W.a₃.2).trans_lt
    ((lt_self_pow₀ hl1 one_lt_two).trans_eq hl_sq₁ |>.trans (lt_self_pow₀ hx₁ one_lt_two)))
  have ha4_lt : ‖Wq.a₄‖ < ‖x₁‖ ^ 2 := W.a₄.2.trans_lt (hx₁.trans (lt_self_pow₀ hx₁ one_lt_two))
  have hx13_lt : ‖x₁ * x₃‖ < ‖x₁‖ ^ 2 := by rw [norm_mul]; exact (mul_lt_mul_of_pos_left hlt₁ hx1_pos).trans_eq (sq _).symm
  have hx23_lt : ‖x₂ * x₃‖ < ‖x₁‖ ^ 2 := by rw [norm_mul, ← hx12_eq]; exact (mul_lt_mul_of_pos_left hlt₁ hx1_pos).trans_eq (sq _).symm
  have hcontr : ‖x₁ * x₂‖ < ‖x₁‖ ^ 2 := by
    rw [show x₁ * x₂ = (Wq.a₄ - 2 * l * ν - Wq.a₁ * ν - Wq.a₃ * l) - x₁ * x₃ - x₂ * x₃ from by linear_combination hvieta]
    exact norm_sub_lt_of_lt (norm_sub_lt_of_lt (norm_sub_lt_of_lt (norm_sub_lt_of_lt (norm_sub_lt_of_lt ha4_lt h2lν) ha1ν) ha3l) hx13_lt) hx23_lt
  rw [norm_mul, ← hx12_eq, ← sq] at hcontr; exact hcontr.false

private lemma continuousAt_add_zero_zero_integral (W : WeierstrassCurve ℤ_[p]) :
    ContinuousAt (fun pq : (W ⁄ ℚ_[p]).toAffine.Point × (W ⁄ ℚ_[p]).toAffine.Point ↦ pq.1 + pq.2) (0, 0) := by
  let Wq := (W ⁄ ℚ_[p]).toAffine
  rw [ContinuousAt, zero_add]; intro S hS
  obtain ⟨n, hnS⟩ := (mem_nhds_zero_padicPoint_iff Wq S).mp hS
  obtain ⟨k, hk_pos, hk_pow⟩ := exists_pos_p_pow_two_mul_ge p (max 2 ((p : ℝ) ^ (2 * n)))
  let V : Set Wq.Point := {P | P = 0 ∨ ∃ x y h, P = .some x y h ∧ 1 < ‖x‖ ∧ (k : ℤ) ≤ (-x / y).valuation}
  have hV : V ∈ 𝓝 (0 : Wq.Point) := (mem_nhds_zero_integral_iff W V).mpr ⟨k, hk_pos, Set.Subset.rfl⟩
  rw [Filter.mem_map, nhds_prod_eq]
  refine Filter.mem_of_superset (Filter.prod_mem_prod hV hV) ?_
  have hof : ∀ {x y : ℚ_[p]} (h : Wq.Nonsingular x y), max 2 ((p : ℝ) ^ (2 * n)) ≤ ‖x‖ →
      .some x y h = (0 : Wq.Point) ∨ ∃ (x' y' : ℚ_[p]) (h' : Wq.Nonsingular x' y'),
        (.some x y h : Wq.Point) = .some x' y' h' ∧ y' ≠ 0 ∧
          ‖x' / y'‖ ≤ (p : ℝ) ^ (-(n : ℤ)) ∧ ‖y'⁻¹‖ ≤ (p : ℝ) ^ (-(n : ℤ)) := fun h hx ↦
    let ⟨hy0, hxy, hyinv⟩ := mem_nhds_zero_of_norm_x_large W n h hx
    Or.inr ⟨_, _, _, rfl, hy0, hxy, hyinv⟩
  rintro ⟨P, Q⟩ ⟨hP, hQ⟩; apply hnS; dsimp only
  rcases hP with rfl | ⟨x₁, y₁, h₁, rfl, hx₁1, hv₁⟩ <;> rcases hQ with rfl | ⟨x₂, y₂, h₂, rfl, hx₂1, hv₂⟩
  · exact Or.inl rfl
  · rw [zero_add]; exact hof h₂ (hk_pow.trans (norm_x_ge_of_val_le W h₂.1 hx₂1 hv₂))
  · rw [add_zero]; exact hof h₁ (hk_pow.trans (norm_x_ge_of_val_le W h₁.1 hx₁1 hv₁))
  · by_cases hsum0 : (.some x₁ y₁ h₁ : Wq.Point) + .some x₂ y₂ h₂ = 0
    · exact Or.inl hsum0
    · have hne : ¬(x₁ = x₂ ∧ y₁ = Wq.negY x₂ y₂) := fun h ↦ hsum0 (WeierstrassCurve.Affine.Point.add_of_Y_eq h.1 h.2)
      have hx₃ := norm_xCoord_add_ge_min_of_integral W h₁.1 h₂.1 hx₁1 hx₂1 hne rfl rfl (WeierstrassCurve.Affine.nonsingular_add h₁ h₂ hne).1
      rw [WeierstrassCurve.Affine.Point.add_some hne]
      exact hof (WeierstrassCurve.Affine.nonsingular_add h₁ h₂ hne)
        ((le_min (hk_pow.trans (norm_x_ge_of_val_le W h₁.1 hx₁1 hv₁)) (hk_pow.trans (norm_x_ge_of_val_le W h₂.1 hx₂1 hv₂))).trans hx₃)

private lemma continuous_add_of_integral (W : WeierstrassCurve ℤ_[p]) :
    Continuous (fun PQ : (W ⁄ ℚ_[p]).toAffine.Point × (W ⁄ ℚ_[p]).toAffine.Point ↦ PQ.1 + PQ.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨P, Q⟩
  cases P with
  | zero =>
    cases Q with
    | zero => exact continuousAt_add_zero_zero_integral W
    | some _ _ h₂ => exact continuousAt_add_zero_left_integral W h₂
  | some x₁ y₁ h₁ =>
    have hswap : (fun pq : (W ⁄ ℚ_[p]).toAffine.Point × (W ⁄ ℚ_[p]).toAffine.Point ↦ pq.1 + pq.2) =
        (fun pq ↦ pq.1 + pq.2) ∘ Prod.swap := by ext pq; exact add_comm _ _
    cases Q with
    | zero =>
      rw [hswap]; exact ContinuousAt.comp (f := Prod.swap) (continuousAt_add_zero_left_integral W h₁)
        continuous_swap.continuousAt
    | some x₂ y₂ h₂ =>
      by_cases hx : x₁ ≠ x₂
      · exact continuousAt_add_of_X_ne (W ⁄ ℚ_[p]) h₁ h₂ hx
      · push Not at hx; subst hx
        by_cases hy : y₁ = (W ⁄ ℚ_[p]).toAffine.negY x₁ y₂
        · subst hy
          rw [← WeierstrassCurve.Affine.Point.neg_some h₂, hswap]
          exact ContinuousAt.comp (f := Prod.swap) (continuousAt_add_of_add_eq_zero_integral W h₂)
            continuous_swap.continuousAt
        · exact continuousAt_add_of_Y_ne_negY (W ⁄ ℚ_[p]) h₁ h₂ hy

/-- Addition on `W.toAffine.Point` is continuous. -/
theorem continuous_padicPoint_add (W : WeierstrassCurve ℚ_[p]) :
    Continuous (fun PQ : W.toAffine.Point × W.toAffine.Point ↦ PQ.1 + PQ.2) := by
  have hp_lt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  have hpow : ∀ (a : ℚ_[p]) (m : ℕ), 0 < m → ∃ N : ℕ, ‖(p : ℚ_[p]) ^ (m * N) * a‖ ≤ 1 := fun a m hm ↦ by
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (by positivity : (0 : ℝ) < (‖a‖ + 1)⁻¹) hp_lt
    refine ⟨N, ?_⟩
    rw [norm_mul, norm_pow, Padic.norm_p]
    calc (p : ℝ)⁻¹ ^ (m * N) * ‖a‖ ≤ (p : ℝ)⁻¹ ^ N * (‖a‖ + 1) :=
          mul_le_mul (pow_le_pow_of_le_one (by positivity) hp_lt.le (Nat.le_mul_of_pos_left N hm))
            (by linarith) (norm_nonneg _) (by positivity)
      _ ≤ (‖a‖ + 1)⁻¹ * (‖a‖ + 1) := mul_le_mul_of_nonneg_right hN.le (by positivity)
      _ = 1 := inv_mul_cancel₀ (by positivity)
  obtain ⟨N₁, hN₁⟩ := hpow W.a₁ 1 Nat.one_pos
  obtain ⟨N₂, hN₂⟩ := hpow W.a₂ 2 (by decide)
  obtain ⟨N₃, hN₃⟩ := hpow W.a₃ 3 (by decide)
  obtain ⟨N₄, hN₄⟩ := hpow W.a₄ 4 (by decide)
  obtain ⟨N₆, hN₆⟩ := hpow W.a₆ 6 (by decide)
  let N := max N₁ (max N₂ (max N₃ (max N₄ N₆)))
  let u : ℚ_[p]ˣ := (Units.mk0 (p : ℚ_[p]) (by exact_mod_cast (Fact.out : p.Prime).ne_zero))⁻¹ ^ N
  let C : WeierstrassCurve.VariableChange ℚ_[p] := ⟨u, 0, 0, 0⟩
  have hu_inv : ((u⁻¹ : ℚ_[p]ˣ) : ℚ_[p]) = (p : ℚ_[p]) ^ N := by simp [u]
  have hle_N : ∀ {m k : ℕ} {a : ℚ_[p]}, k ≤ N → ‖(p : ℚ_[p]) ^ (m * k) * a‖ ≤ 1 →
      ‖((p : ℚ_[p]) ^ N) ^ m * a‖ ≤ 1 := fun {m k a} hk hka ↦ by
    rw [norm_mul, norm_pow, Padic.norm_p] at hka
    rw [norm_mul, norm_pow, norm_pow, Padic.norm_p, ← pow_mul, mul_comm N m]
    exact (mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one (by positivity) hp_lt.le (Nat.mul_le_mul_left m hk)) (norm_nonneg _)).trans hka
  let W_int : WeierstrassCurve ℤ_[p] :=
    { a₁ := ⟨(C • W).a₁, by
        simpa [C, WeierstrassCurve.variableChange_def, hu_inv, pow_one] using
          hle_N (m := 1) (a := W.a₁) (le_max_left _ _) (by simpa using hN₁)⟩,
      a₂ := ⟨(C • W).a₂, by
        simpa [C, WeierstrassCurve.variableChange_def, hu_inv] using
          hle_N (m := 2) (a := W.a₂) ((le_max_left _ _).trans (le_max_right _ _)) hN₂⟩,
      a₃ := ⟨(C • W).a₃, by
        simpa [C, WeierstrassCurve.variableChange_def, hu_inv] using
          hle_N (m := 3) (a := W.a₃) (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)) hN₃⟩,
      a₄ := ⟨(C • W).a₄, by
        simpa [C, WeierstrassCurve.variableChange_def, hu_inv] using
          hle_N (m := 4) (a := W.a₄)
            ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)) hN₄⟩,
      a₆ := ⟨(C • W).a₆, by
        simpa [C, WeierstrassCurve.variableChange_def, hu_inv] using
          hle_N (m := 6) (a := W.a₆)
            ((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)) hN₆⟩ }
  have hW_eq : W_int ⁄ ℚ_[p] = C • W := by ext <;> rfl
  let e := variableChangeScaleHomeo W u
  have hcont_cw : Continuous (fun pq : (C • W).toAffine.Point × (C • W).toAffine.Point ↦ pq.1 + pq.2) := by
    have := continuous_add_of_integral W_int; revert this; rw [hW_eq]; exact id
  rw [show (fun PQ : W.toAffine.Point × W.toAffine.Point ↦ PQ.1 + PQ.2) =
      fun PQ ↦ e (e.symm PQ.1 + e.symm PQ.2) from by ext ⟨P, Q⟩; simp [map_add]]
  exact e.continuous.comp (hcont_cw.comp ((e.symm.continuous.comp continuous_fst).prodMk
    (e.symm.continuous.comp continuous_snd)))

instance instContinuousAddPadicPoint (W : WeierstrassCurve ℚ_[p]) :
    ContinuousAdd W.toAffine.Point :=
  ⟨continuous_padicPoint_add W⟩

instance instIsTopologicalAddGroupPadicPoint (W : WeierstrassCurve ℚ_[p]) :
    IsTopologicalAddGroup W.toAffine.Point where

end PointTopology

/-! ## Section 2: Quadratic Twist Isomorphisms -/

section QuadraticTwist

section Algebraic

variable {K : Type*} [Field K] (E : EllipticModelℤ)

/-- The change of variables `(u, 0, 0, 0)` carries `E.twistCurve d` to `E.twistCurve D`
when `d = u^2 * D`. -/
theorem variableChange_twistCurve_eq
    {D d u : K} (hd : d = u ^ 2 * D) (hu : u ≠ 0) :
    (WeierstrassCurve.VariableChange.mk (Units.mk0 u hu) 0 0 0) • E.twistCurve d =
      E.twistCurve D := by
  ext <;> simp [EllipticModelℤ.twistCurve, WeierstrassCurve.variableChange_def, hd] <;>
    ring_nf <;> simp [hu]

lemma point_addEquiv_cast_some {W₁ W₂ : WeierstrassCurve K}
    (hW : W₁ = W₂) {X Y : K} (h : W₁.toAffine.Nonsingular X Y) :
    AddEquiv.cast (M := fun V : WeierstrassCurve K ↦ V.toAffine.Point) hW (.some X Y h) =
      .some X Y (hW ▸ h) := by
  subst hW; rfl

variable [DecidableEq K]

/-- Algebraic quadratic twist isomorphism
`twistPointAddEquiv : (E.twistCurve D).toAffine.Point ≃+ (E.twistCurve d).toAffine.Point`,
mapping `(X, Y) ↦ (u^2 * X, u^3 * Y)` and `0 ↦ 0` when `d = u^2 * D`. -/
noncomputable def twistPointAddEquiv
    {D d u : K} (_hD : D ≠ 0) (hd : d = u ^ 2 * D) (hu : u ≠ 0) :
    (E.twistCurve D).toAffine.Point ≃+ (E.twistCurve d).toAffine.Point :=
  let C : WeierstrassCurve.VariableChange K := ⟨Units.mk0 u hu, 0, 0, 0⟩
  (AddEquiv.cast (M := fun V : WeierstrassCurve K ↦ V.toAffine.Point)
    (variableChange_twistCurve_eq E hd hu).symm).trans
    (WeierstrassCurve.Affine.Point.addEquivVariableChange (E.twistCurve d) C)

@[simp]
theorem twistPointAddEquiv_zero
    {D d u : K} (hD : D ≠ 0) (hd : d = u ^ 2 * D) (hu : u ≠ 0) :
    twistPointAddEquiv E hD hd hu 0 = 0 :=
  map_zero _

theorem twistPointAddEquiv_some
    {D d u : K} (hD : D ≠ 0) (hd : d = u ^ 2 * D) (hu : u ≠ 0)
    {X Y : K} (h : (E.twistCurve D).toAffine.Nonsingular X Y) :
    ∃ h' : (E.twistCurve d).toAffine.Nonsingular (u ^ 2 * X) (u ^ 3 * Y),
      twistPointAddEquiv E hD hd hu (.some X Y h) = .some (u ^ 2 * X) (u ^ 3 * Y) h' := by
  have h' : (E.twistCurve d).toAffine.Nonsingular (u ^ 2 * X) (u ^ 3 * Y) := by
    rw [WeierstrassCurve.Affine.nonsingular_iff] at h ⊢
    refine ⟨?_, ?_⟩
    · have heq := (WeierstrassCurve.Affine.equation_iff _ _).mp h.1
      rw [WeierstrassCurve.Affine.equation_iff]
      simp only [EllipticModelℤ.twistCurve, zero_mul, add_zero, hd] at heq ⊢
      linear_combination u ^ 6 * heq
    · simp only [EllipticModelℤ.twistCurve, zero_mul, mul_zero, add_zero, sub_zero, hd] at h ⊢
      rcases h.2 with hx | hy
      · left; exact fun h0 ↦ hx ((mul_eq_zero.mp (by linear_combination -h0 :
          u ^ 4 * (3 * X ^ 2 + (E.a : K) * D ^ 2) = 0)).resolve_left (pow_ne_zero 4 hu)).symm
      · right; exact fun h0 ↦ hy (by linear_combination (mul_eq_zero.mp (by linear_combination h0 :
          u ^ 3 * (2 * Y) = 0)).resolve_left (pow_ne_zero 3 hu))
  refine ⟨h', ?_⟩
  calc twistPointAddEquiv E hD hd hu (.some X Y h)
      = WeierstrassCurve.Affine.Point.addEquivVariableChange (E.twistCurve d)
          ⟨Units.mk0 u hu, 0, 0, 0⟩
          ((AddEquiv.cast (M := fun V : WeierstrassCurve K ↦ V.toAffine.Point)
            (variableChange_twistCurve_eq E hd hu).symm) (.some X Y h)) := rfl
    _ = WeierstrassCurve.Affine.Point.addEquivVariableChange (E.twistCurve d)
          ⟨Units.mk0 u hu, 0, 0, 0⟩
          (.some X Y ((variableChange_twistCurve_eq E hd hu).symm ▸ h)) :=
        congrArg _ (point_addEquiv_cast_some (variableChange_twistCurve_eq E hd hu).symm h)
    _ = .some (u ^ 2 * X) (u ^ 3 * Y) h' := by
        rw [WeierstrassCurve.Affine.Point.coe_addEquivVariableChange,
          WeierstrassCurve.Affine.Point.equivVariableChange_some]
        simp only [Units.val_mk0, zero_mul, mul_zero, add_zero]

@[simp]
theorem twistPointAddEquiv_symm_zero
    {D d u : K} (hD : D ≠ 0) (hd : d = u ^ 2 * D) (hu : u ≠ 0) :
    (twistPointAddEquiv E hD hd hu).symm 0 = 0 :=
  map_zero _

theorem twistPointAddEquiv_symm_some
    {D d u : K} (hD : D ≠ 0) (hd : d = u ^ 2 * D) (hu : u ≠ 0)
    {X Y : K} (h : (E.twistCurve d).toAffine.Nonsingular X Y) :
    ∃ h' : (E.twistCurve D).toAffine.Nonsingular ((u⁻¹) ^ 2 * X) ((u⁻¹) ^ 3 * Y),
      (twistPointAddEquiv E hD hd hu).symm (.some X Y h) =
        .some ((u⁻¹) ^ 2 * X) ((u⁻¹) ^ 3 * Y) h' := by
  have hd_ne : d ≠ 0 := hd ▸ mul_ne_zero (pow_ne_zero 2 hu) hD
  have hD_eq : D = (u⁻¹) ^ 2 * d := by rw [hd]; field_simp [hu]
  obtain ⟨h', _⟩ := twistPointAddEquiv_some E hd_ne hD_eq (inv_ne_zero hu) h
  refine ⟨h', (twistPointAddEquiv E hD hd hu).symm_apply_eq.mpr ?_⟩
  obtain ⟨h'', hh''⟩ := twistPointAddEquiv_some E hD hd hu h'
  rw [hh'']; congr 1 <;> field_simp [hu]

end Algebraic

/-- Over `ℚ_[p]`, `twistPointAddEquiv` is an isomorphism of topological abelian groups (`≃ₜ+`). -/
noncomputable def twistPointContinuousAddEquiv {p : ℕ} [Fact p.Prime] (E : EllipticModelℤ)
    {D d u : ℚ_[p]} (hD : D ≠ 0) (hd : d = u ^ 2 * D) (hu : u ≠ 0) :
    (E.twistCurve D).toAffine.Point ≃ₜ+ (E.twistCurve d).toAffine.Point where
  toAddEquiv := twistPointAddEquiv E hD hd hu
  continuous_toFun := continuous_of_diag_scale _ (u ^ 2) (u ^ 3)
    (pow_ne_zero 2 hu) (pow_ne_zero 3 hu) (twistPointAddEquiv_zero E hD hd hu)
    (fun h ↦ twistPointAddEquiv_some E hD hd hu h)
  continuous_invFun := continuous_of_diag_scale _ ((u⁻¹) ^ 2) ((u⁻¹) ^ 3)
    (pow_ne_zero 2 (inv_ne_zero hu)) (pow_ne_zero 3 (inv_ne_zero hu))
    (twistPointAddEquiv_symm_zero E hD hd hu)
    (fun h ↦ twistPointAddEquiv_symm_some E hD hd hu h)

@[simp]
theorem coe_twistPointContinuousAddEquiv {p : ℕ} [Fact p.Prime] (E : EllipticModelℤ)
    {D d u : ℚ_[p]} (hD : D ≠ 0) (hd : d = u ^ 2 * D) (hu : u ≠ 0) :
    ⇑(twistPointContinuousAddEquiv E hD hd hu) = twistPointAddEquiv E hD hd hu :=
  rfl

/-- Transport equivalence between `(E.twistCurve d) ⁄ L` and `E.twistCurve (algebraMap K L d)`. -/
noncomputable def twistCurveBaseChangeAddEquiv (E : EllipticModelℤ) (K L : Type*)
    [Field K] [Field L] [DecidableEq L] [Algebra K L] (d : K) :
    ((E.twistCurve d) ⁄ L).toAffine.Point ≃+ (E.twistCurve (algebraMap K L d)).toAffine.Point :=
  AddEquiv.cast (M := fun V : WeierstrassCurve L ↦ V.toAffine.Point)
    (E.twistCurve_baseChange K L d)

/-- `twistPointAddEquiv` commutes with `WeierstrassCurve.Affine.Point.baseChange`. -/
theorem baseChange_twistPointAddEquiv (E : EllipticModelℤ) (K L : Type*)
    [Field K] [DecidableEq K] [Field L] [DecidableEq L] [Algebra K L]
    {D d u : K} (hD : D ≠ 0) (hd : d = u ^ 2 * D) (hu : u ≠ 0)
    (P : (E.twistCurve D).toAffine.Point) :
    twistCurveBaseChangeAddEquiv E K L d
        (WeierstrassCurve.Affine.Point.baseChange (W' := E.twistCurve d) K L
          (twistPointAddEquiv E hD hd hu P)) =
      twistPointAddEquiv E ((map_ne_zero (algebraMap K L)).mpr hD)
        (by rw [hd, map_mul, map_pow]) ((map_ne_zero (algebraMap K L)).mpr hu)
        (twistCurveBaseChangeAddEquiv E K L D
          (WeierstrassCurve.Affine.Point.baseChange (W' := E.twistCurve D) K L P)) := by
  have hd_L : algebraMap K L d = algebraMap K L u ^ 2 * algebraMap K L D := by rw [hd, map_mul, map_pow]
  have hfD := (map_ne_zero (algebraMap K L)).mpr hD
  have hfu := (map_ne_zero (algebraMap K L)).mpr hu
  cases P with
  | zero =>
    have h1 : WeierstrassCurve.Affine.Point.baseChange (W' := E.twistCurve d) K L
        (twistPointAddEquiv E hD hd hu .zero) = 0 :=
      (congrArg (WeierstrassCurve.Affine.Point.baseChange (W' := E.twistCurve d) K L)
        (twistPointAddEquiv E hD hd hu).map_zero).trans (WeierstrassCurve.Affine.Point.map_zero _)
    have h2 : WeierstrassCurve.Affine.Point.baseChange (W' := E.twistCurve D) K L .zero = 0 :=
      WeierstrassCurve.Affine.Point.map_zero _
    exact ((congrArg (twistCurveBaseChangeAddEquiv E K L d) h1).trans
      (twistCurveBaseChangeAddEquiv E K L d).map_zero).trans
      ((congrArg (fun Q ↦ twistPointAddEquiv E hfD hd_L hfu
        (twistCurveBaseChangeAddEquiv E K L D Q)) h2).trans
        ((congrArg (twistPointAddEquiv E hfD hd_L hfu)
          (twistCurveBaseChangeAddEquiv E K L D).map_zero).trans
          (twistPointAddEquiv E hfD hd_L hfu).map_zero)).symm
  | some X Y h =>
    obtain ⟨h', hh'⟩ := twistPointAddEquiv_some E hD hd hu h
    have heq_l : twistCurveBaseChangeAddEquiv E K L d
        (WeierstrassCurve.Affine.Point.baseChange (W' := E.twistCurve d) K L (.some (u ^ 2 * X) (u ^ 3 * Y) h')) =
        .some (algebraMap K L u ^ 2 * algebraMap K L X) (algebraMap K L u ^ 3 * algebraMap K L Y) (by
          rw [← E.twistCurve_baseChange K L d]
          simpa [WeierstrassCurve.baseChange, map_mul, map_pow] using
            (WeierstrassCurve.Affine.map_nonsingular (E.twistCurve d).toAffine
              (algebraMap K L).injective _ _).mpr h') := by
      dsimp only [twistCurveBaseChangeAddEquiv, WeierstrassCurve.Affine.Point.baseChange,
        WeierstrassCurve.Affine.Point.map_some]
      refine (point_addEquiv_cast_some (E.twistCurve_baseChange K L d) _).trans ?_
      simp [map_mul, map_pow]
    have heq_r_pt : twistCurveBaseChangeAddEquiv E K L D
        (WeierstrassCurve.Affine.Point.baseChange (W' := E.twistCurve D) K L (.some X Y h)) =
        .some (algebraMap K L X) (algebraMap K L Y) (by
          rw [← E.twistCurve_baseChange K L D]
          simpa [WeierstrassCurve.baseChange] using
            (WeierstrassCurve.Affine.map_nonsingular (E.twistCurve D).toAffine
              (algebraMap K L).injective _ _).mpr h) := by
      dsimp only [twistCurveBaseChangeAddEquiv, WeierstrassCurve.Affine.Point.baseChange,
        WeierstrassCurve.Affine.Point.map_some]
      exact point_addEquiv_cast_some (E.twistCurve_baseChange K L D) _
    have hl := (congrArg (fun Q ↦ twistCurveBaseChangeAddEquiv E K L d
      (WeierstrassCurve.Affine.Point.baseChange (W' := E.twistCurve d) K L Q)) hh').trans heq_l
    have hr := congrArg (twistPointAddEquiv E hfD hd_L hfu) heq_r_pt
    exact hl.trans <| ((twistPointAddEquiv_some E hfD hd_L hfu _).choose_spec.symm ▸ rfl :
      _ = twistPointAddEquiv E hfD hd_L hfu (.some (algebraMap K L X) (algebraMap K L Y) _)).trans hr.symm

/-- Over `ℚ_[p]`, `twistCurveBaseChangeAddEquiv` between `((E.twistCurve D) ⁄ ℚ_[p])` and
`E.twistCurve (D : ℚ_[p])` is a homeomorphism. -/
noncomputable def twistCurveBaseChangeContinuousAddEquiv (E : EllipticModelℤ) {p : ℕ}
    [Fact p.Prime] (D : ℚ) :
    ((E.twistCurve D) ⁄ ℚ_[p]).toAffine.Point ≃ₜ+
      (E.twistCurve (D : ℚ_[p])).toAffine.Point where
  toAddEquiv := twistCurveBaseChangeAddEquiv E ℚ ℚ_[p] D
  continuous_toFun := by
    have h : ∀ {V₁ V₂ : WeierstrassCurve ℚ_[p]} (hW : V₁ = V₂),
        Continuous (AddEquiv.cast (M := fun V : WeierstrassCurve ℚ_[p] ↦ V.toAffine.Point) hW) :=
      fun hW ↦ by subst hW; exact continuous_id
    exact h (E.twistCurve_baseChange ℚ ℚ_[p] D)
  continuous_invFun := by
    have h : ∀ {V₁ V₂ : WeierstrassCurve ℚ_[p]} (hW : V₁ = V₂),
        Continuous (AddEquiv.cast (M := fun V : WeierstrassCurve ℚ_[p] ↦ V.toAffine.Point) hW).symm :=
      fun hW ↦ by subst hW; exact continuous_id
    exact h (E.twistCurve_baseChange ℚ ℚ_[p] D)

/-- If `d = u^2 * D` for `u ∈ ℚˣ`, then `IsPadicDenseTwist E p D ↔ IsPadicDenseTwist E p d`. -/
theorem isPadicDenseTwist_iff_of_eq_sq_mul (E : EllipticModelℤ) {p : ℕ} [Fact p.Prime]
    {D d u : ℚ} (hD : D ≠ 0) (hd : d = u ^ 2 * D) (hu : u ≠ 0) :
    IsPadicDenseTwist E p D ↔ IsPadicDenseTwist E p d := by
  let ψD := twistCurveBaseChangeContinuousAddEquiv E (p := p) D
  let ψd := twistCurveBaseChangeContinuousAddEquiv E (p := p) d
  have hD_p : (D : ℚ_[p]) ≠ 0 := by exact_mod_cast hD
  have hu_p : (u : ℚ_[p]) ≠ 0 := by exact_mod_cast hu
  have hd_p : (d : ℚ_[p]) = (u : ℚ_[p]) ^ 2 * (D : ℚ_[p]) := by exact_mod_cast hd
  let H : ((E.twistCurve D) ⁄ ℚ_[p]).toAffine.Point ≃ₜ ((E.twistCurve d) ⁄ ℚ_[p]).toAffine.Point :=
    ψD.toHomeomorph.trans ((twistPointContinuousAddEquiv E hD_p hd_p hu_p).toHomeomorph.trans ψd.symm.toHomeomorph)
  have hH : ∀ x, ψd (H x) = twistPointAddEquiv E hD_p hd_p hu_p (ψD x) := fun x ↦ by
    change ψd (ψd.symm (twistPointContinuousAddEquiv E hD_p hd_p hu_p (ψD x))) = _
    rw [ψd.apply_symm_apply, coe_twistPointContinuousAddEquiv]
  have hrange : H '' Set.range (WeierstrassCurve.Affine.Point.baseChange (W' := E.twistCurve D) ℚ ℚ_[p]) =
      Set.range (WeierstrassCurve.Affine.Point.baseChange (W' := E.twistCurve d) ℚ ℚ_[p]) := by
    ext Q; constructor
    · rintro ⟨_, ⟨P, rfl⟩, rfl⟩
      refine ⟨twistPointAddEquiv E hD hd hu P, ψd.injective ?_⟩
      rw [hH]
      exact baseChange_twistPointAddEquiv E ℚ ℚ_[p] hD hd hu P
    · rintro ⟨Q₀, rfl⟩
      refine ⟨_, ⟨(twistPointAddEquiv E hD hd hu).symm Q₀, rfl⟩, ψd.injective ?_⟩
      rw [hH]
      have hcomm := baseChange_twistPointAddEquiv E ℚ ℚ_[p] hD hd hu
        ((twistPointAddEquiv E hD hd hu).symm Q₀)
      rw [(twistPointAddEquiv E hD hd hu).apply_symm_apply Q₀] at hcomm
      exact hcomm.symm
  rw [IsPadicDenseTwist, IsPadicDenseTwist, ← hrange]
  constructor <;> intro hdense x
  · rw [← H.image_closure, hdense.closure_eq, Set.image_univ, H.surjective.range_eq]; trivial
  · exact H.injective.mem_set_image.mp (by rw [H.image_closure, hdense.closure_eq]; trivial)

end QuadraticTwist

/-! ## Section 3: Reduction Map, Formal Groups (`odd p` and `p = 2`), and Lemma 2.4 Helper -/

section ReductionAndFormalGroup

variable {p : ℕ} [hp : Fact p.Prime]

private lemma norm_coe_lt_one_iff_toZMod_eq_zero (x : ℤ_[p]) :
    ‖(x : ℚ_[p])‖ < 1 ↔ PadicInt.toZMod x = 0 := by
  rw [← PadicInt.norm_def, PadicInt.norm_lt_one_iff_dvd, ← Ideal.mem_span_singleton,
    ← _root_.PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod, RingHom.mem_ker]

private lemma toZMod_eq_iff_norm_sub_lt_one (x y : ℤ_[p]) :
    PadicInt.toZMod x = PadicInt.toZMod y ↔ ‖(x : ℚ_[p]) - (y : ℚ_[p])‖ < 1 := by
  rw [← sub_eq_zero, ← map_sub, ← norm_coe_lt_one_iff_toZMod_eq_zero]
  push_cast
  rfl

private lemma baseChange_equation_iff (W : WeierstrassCurve ℤ_[p]) (x y : ℤ_[p]) :
    (W ⁄ ℚ_[p]).toAffine.Equation (x : ℚ_[p]) (y : ℚ_[p]) ↔ W.toAffine.Equation x y :=
  WeierstrassCurve.Affine.map_equation W.toAffine (f := algebraMap ℤ_[p] ℚ_[p])
    Subtype.coe_injective x y

/-- Good reduction mod `p` (`[(W.map PadicInt.toZMod).IsElliptic]`) implies `(W ⁄ ℚ_[p]).IsElliptic`. -/
theorem isElliptic_padic_of_isElliptic_map_toZMod (W : WeierstrassCurve ℤ_[p])
    [hred : (W.map PadicInt.toZMod).IsElliptic] : (W ⁄ ℚ_[p]).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, WeierstrassCurve.map_Δ, isUnit_iff_ne_zero] at hred
  have hunit : IsUnit W.Δ := by
    by_contra hnu
    exact hred (by
      rw [← RingHom.mem_ker, PadicInt.ker_toZMod]
      exact (IsLocalRing.mem_maximalIdeal (R := ℤ_[p]) W.Δ).mpr hnu)
  rw [WeierstrassCurve.isElliptic_iff, WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
  exact hunit.map (algebraMap ℤ_[p] ℚ_[p])

/-! ### `p`-adic Formal Group Homomorphism & Filtration Subgroups `E^k(ℚ_p)` -/

private lemma norm_of_isUnit_padicInt {z : ℤ_[p]} (hz : IsUnit z) : ‖(z : ℚ_[p])‖ = 1 := by
  rw [← PadicInt.norm_def]; exact PadicInt.isUnit_iff.mp hz

lemma exists_aux_param_padic (W : WeierstrassCurve ℤ_[p])
    (J : Ideal ℤ_[p]) [Fact (IsAdic J)]
    (P : WeierstrassCurve.FormalGroupPoint W J) (hPneg : P ≠ -P) :
    ∃ U : WeierstrassCurve.FormalGroupPoint W J, U ≠ P ∧ U ≠ -P ∧ U ≠ -U := by
  have hP0 : P ≠ 0 := by rintro rfl; exact hPneg (by simp)
  have ht0 : P.val ≠ 0 := fun h ↦ hP0 (WeierstrassCurve.FormalGroupPoint.ext (by simpa using h))
  have ht0_q : (P.val : ℚ_[p]) ≠ 0 := by simpa [PadicInt.coe_eq_zero] using ht0
  have h2_pos : 0 < ‖(2 : ℚ_[p])‖ := norm_pos_iff.mpr (by norm_num)
  have ht_pos : 0 < ‖(P.val : ℚ_[p])‖ := norm_pos_iff.mpr ht0_q
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (lt_min one_pos (div_pos h2_pos ht_pos))
    (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt : (1 : ℝ) < p))
  let s : ℤ_[p] := (p : ℤ_[p]) ^ N * P.val
  have hsJ : s ∈ J := J.mul_mem_left _ P.property
  let U : WeierstrassCurve.FormalGroupPoint W J := ⟨s, hsJ⟩
  have hs_norm : ‖(s : ℚ_[p])‖ = (p : ℝ)⁻¹ ^ N * ‖(P.val : ℚ_[p])‖ := by
    rw [show (s : ℚ_[p]) = (p : ℚ_[p]) ^ N * (P.val : ℚ_[p]) from by push_cast [s]; rfl,
      norm_mul, norm_pow, Padic.norm_p]
  have hs_lt_t : ‖(s : ℚ_[p])‖ < ‖(P.val : ℚ_[p])‖ :=
    hs_norm ▸ mul_lt_of_lt_one_left ht_pos (hN.trans_le (min_le_left _ _))
  have hs_lt_2 : ‖(s : ℚ_[p])‖ < ‖(2 : ℚ_[p])‖ := by
    have hlt := mul_lt_mul_of_pos_right (hN.trans_le (min_le_right _ _)) ht_pos
    rw [div_mul_cancel₀ _ ht_pos.ne'] at hlt
    exact hs_norm ▸ hlt
  have hP_eval : PowerSeries.HasEval P.val := (Fact.out : IsAdic J).isTopologicallyNilpotent_of_mem P.property
  have hs_eval : PowerSeries.HasEval s := (Fact.out : IsAdic J).isTopologicallyNilpotent_of_mem hsJ
  have hs0 : s ≠ 0 := mul_ne_zero (pow_ne_zero N (by exact_mod_cast hp.out.ne_zero)) ht0
  refine ⟨U, fun h ↦ hs_lt_t.ne (by simpa [U] using congrArg (fun q ↦ ‖(q.val : ℚ_[p])‖) h),
    fun h ↦ ?_, fun h ↦ ?_⟩
  · have hval := congrArg (fun q ↦ ‖(q.val : ℚ_[p])‖) h
    simp only [U, WeierstrassCurve.FormalGroupPoint.coe_neg] at hval
    rw [W.formalInverseEval_eq hP_eval] at hval
    push_cast at hval
    rw [norm_neg, norm_mul, norm_of_isUnit_padicInt (W.isUnit_formalInverseDenomInvEval hP_eval), mul_one] at hval
    exact hs_lt_t.ne hval
  · have hfix : s = W.formalInverseEval s := congrArg WeierstrassCurve.FormalGroupPoint.val h
    have hmul := W.formalInverseEval_mul_formalInverseDenomEval hs_eval
    rw [← hfix, W.formalInverseDenomEval_eq hs_eval] at hmul
    have heq2 : (2 : ℤ_[p]) = W.a₁ * s + W.a₃ * W.formalWEval s := mul_left_cancel₀ hs0 (by linear_combination hmul)
    have heq2_q : (2 : ℚ_[p]) =
        (W.a₁ : ℚ_[p]) * (s : ℚ_[p]) + (W.a₃ : ℚ_[p]) * (W.formalWEval s : ℚ_[p]) := by
      simpa [map_ofNat] using congrArg (algebraMap ℤ_[p] ℚ_[p]) heq2
    have hw_norm : ‖(W.formalWEval s : ℚ_[p])‖ = ‖(s : ℚ_[p])‖ ^ 3 := by
      rw [W.formalWEval_eq_pow_mul_formalUEval hs_eval]; push_cast
      rw [norm_mul, norm_pow, norm_of_isUnit_padicInt (W.isUnit_formalUEval hs_eval), mul_one]
    have hw_le_s : ‖(W.formalWEval s : ℚ_[p])‖ ≤ ‖(s : ℚ_[p])‖ := by
      rw [hw_norm, pow_succ']; exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) s.2)
    have h2_le_s : ‖(2 : ℚ_[p])‖ ≤ ‖(s : ℚ_[p])‖ := by
      rw [heq2_q]
      exact norm_add_le_max.trans (max_le
        (by rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) W.a₁.2)
        (by rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) W.a₃.2).trans hw_le_s))
    exact hs_lt_2.not_ge h2_le_s

/-- Formal point homomorphism from `FormalGroupPoint W (maximalIdeal ℤ_[p] ^ k)` (`k ≥ 1`)
to `(W ⁄ ℚ_[p]).toAffine.Point`. -/
noncomputable def formalPointHomPadic (W : WeierstrassCurve ℤ_[p]) [(W ⁄ ℚ_[p]).IsElliptic]
    (k : ℕ) (hk : 0 < k) :
    haveI : Fact (IsAdic (maximalIdeal ℤ_[p] ^ k)) := ⟨isAdic_maximalIdeal_pow p hk⟩
    WeierstrassCurve.FormalGroupPoint W (maximalIdeal ℤ_[p] ^ k) →+
      (W ⁄ ℚ_[p]).toAffine.Point :=
  haveI : Fact (IsAdic (maximalIdeal ℤ_[p] ^ k)) := ⟨isAdic_maximalIdeal_pow p hk⟩
  W.formalPointHom (maximalIdeal ℤ_[p] ^ k) (exists_aux_param_padic W _)

private lemma formalPointHomPadic_apply (W : WeierstrassCurve ℤ_[p]) [(W ⁄ ℚ_[p]).IsElliptic]
    (k : ℕ) (hk : 0 < k)
    (P : WeierstrassCurve.FormalGroupPoint W (maximalIdeal ℤ_[p] ^ k)) :
    formalPointHomPadic W k hk P =
      W.formalPoint (K := ℚ_[p]) (isAdic_maximalIdeal_pow p hk) P.property := by
  have : Fact (IsAdic (maximalIdeal ℤ_[p] ^ k)) := ⟨isAdic_maximalIdeal_pow p hk⟩
  exact W.formalPointHom_apply (maximalIdeal ℤ_[p] ^ k) (exists_aux_param_padic W _) P

theorem formalPointHomPadic_injective (W : WeierstrassCurve ℤ_[p]) [(W ⁄ ℚ_[p]).IsElliptic]
    (k : ℕ) (hk : 0 < k) :
    Function.Injective (formalPointHomPadic W k hk) := by
  have : Fact (IsAdic (maximalIdeal ℤ_[p] ^ k)) := ⟨isAdic_maximalIdeal_pow p hk⟩
  exact W.formalPointHom_injective (maximalIdeal ℤ_[p] ^ k) (exists_aux_param_padic W _)

/-- The `k`-th formal group subgroup `E^k(ℚ_p)` (`k ≥ 1`) of `(W ⁄ ℚ_[p]).toAffine.Point`. -/
noncomputable def formalGroupLevel (W : WeierstrassCurve ℤ_[p]) [(W ⁄ ℚ_[p]).IsElliptic]
    (k : ℕ) (hk : 0 < k) : AddSubgroup (W ⁄ ℚ_[p]).toAffine.Point :=
  haveI : Fact (IsAdic (maximalIdeal ℤ_[p] ^ k)) := ⟨isAdic_maximalIdeal_pow p hk⟩
  (formalPointHomPadic W k hk).range

/-- Explicit valuation description of `formalGroupLevel W k hk`:
`P ∈ E^k(ℚ_p)` iff `P = 0` or `P = (x, y)` with `1 < ‖x‖` and `k ≤ (-x / y).valuation`. -/
theorem mem_formalGroupLevel_iff (W : WeierstrassCurve ℤ_[p]) [(W ⁄ ℚ_[p]).IsElliptic]
    (k : ℕ) (hk : 0 < k) (P : (W ⁄ ℚ_[p]).toAffine.Point) :
    P ∈ formalGroupLevel W k hk ↔
      P = 0 ∨ ∃ x y h, P = .some x y h ∧ 1 < ‖x‖ ∧ (k : ℤ) ≤ (-x / y).valuation := by
  have hI : IsAdic (maximalIdeal ℤ_[p] ^ k) := isAdic_maximalIdeal_pow p hk
  constructor
  · rintro ⟨⟨t, ht⟩, rfl⟩
    rw [formalPointHomPadic_apply W k hk ⟨t, ht⟩]
    rcases eq_or_ne t 0 with rfl | ht0
    · exact Or.inl (W.formalPoint_of_param_eq_zero hI ht rfl)
    · right
      have hne0 : W.formalPoint (K := ℚ_[p]) hI ht ≠ 0 := by rwa [Ne, W.formalPoint_eq_zero_iff]
      obtain ⟨x, y, h, hsome⟩ := WeierstrassCurve.Affine.Point.exists_eq_some_of_ne_zero hne0
      have ht0_q : (t : ℚ_[p]) ≠ 0 := by simpa [PadicInt.coe_eq_zero] using ht0
      refine ⟨x, y, h, hsome, ?_, ?_⟩
      · have hmul := W.xCoord_formalPoint_mul_eq_one (K := ℚ_[p]) hI ht ht0
        rw [hsome, WeierstrassCurve.Affine.Point.xCoord_some] at hmul
        have hnm := congrArg norm hmul
        have hu : ‖algebraMap ℤ_[p] ℚ_[p] (W.formalUEval t)‖ = 1 := by
          have := PadicInt.isUnit_iff.mp (W.isUnit_formalUEval (hI.isTopologicallyNilpotent_of_mem ht))
          rwa [PadicInt.norm_def] at this
        rw [norm_mul, norm_one, map_mul, map_pow, norm_mul, norm_pow, hu, mul_one] at hnm
        change ‖x‖ * ‖(t : ℚ_[p])‖ ^ 2 = 1 at hnm
        have ht_lt1 : ‖(t : ℚ_[p])‖ < 1 := (norm_coe_le_of_mem_maximalIdeal_pow ht).trans_lt
          (zpow_lt_one_of_neg₀ (by exact_mod_cast hp.out.one_lt) (by lia))
        have ht_pos : 0 < ‖(t : ℚ_[p])‖ ^ 2 := pow_pos (norm_pos_iff.mpr ht0_q) 2
        have hsq_lt1 : ‖(t : ℚ_[p])‖ ^ 2 < 1 := pow_lt_one₀ (norm_nonneg _) ht_lt1 two_ne_zero
        nlinarith [norm_nonneg x]
      · have hrec := W.neg_xCoord_div_yCoord_formalPoint (K := ℚ_[p]) hI ht
        rw [hsome, WeierstrassCurve.Affine.Point.xCoord_some,
          WeierstrassCurve.Affine.Point.yCoord_some] at hrec
        rw [hrec]
        exact (padic_norm_le_zpow_iff_le_valuation ht0_q k).mp (norm_coe_le_of_mem_maximalIdeal_pow ht)
  · rintro (rfl | ⟨x, y, h, rfl, hx1, hval⟩)
    · exact ⟨0, map_zero _⟩
    · have hxlt : ‖x‖ < ‖y‖ := (norm_y_sq_eq_x_cube_of_integral W h.left hx1).2
      have hx0 : x ≠ 0 := norm_pos_iff.mp (one_pos.trans hx1)
      have hy0 : y ≠ 0 := norm_pos_iff.mp (one_pos.trans (hx1.trans hxlt))
      have ht_norm : ‖-x / y‖ ≤ (p : ℝ) ^ (-(k : ℤ)) :=
        (padic_norm_le_zpow_iff_le_valuation (div_ne_zero (neg_ne_zero.mpr hx0) hy0) _).mpr hval
      have hp_le1 : (p : ℝ) ^ (-(k : ℤ)) ≤ 1 :=
        zpow_le_one_of_nonpos₀ (by exact_mod_cast hp.out.one_lt.le) (by lia)
      let t : ℤ_[p] := ⟨-x / y, ht_norm.trans hp_le1⟩
      have ht_mem : t ∈ maximalIdeal ℤ_[p] ^ k := (mem_maximalIdeal_pow_iff_norm_coe_le p k t).mpr ht_norm
      have hs_norm : ‖-y⁻¹‖ ≤ (p : ℝ) ^ (-(k : ℤ)) := le_trans (by
        rw [norm_neg, norm_div, norm_neg, norm_inv, ← one_div]
        exact div_le_div_of_nonneg_right hx1.le (norm_nonneg y)) ht_norm
      let s : ℤ_[p] := ⟨-y⁻¹, hs_norm.trans hp_le1⟩
      have hs_mem : s ∈ maximalIdeal ℤ_[p] ^ k := (mem_maximalIdeal_pow_iff_norm_coe_le p k s).mpr hs_norm
      refine ⟨⟨t, ht_mem⟩, ?_⟩
      rw [formalPointHomPadic_apply W k hk ⟨t, ht_mem⟩]
      exact W.formalPoint_eq_some (K := ℚ_[p]) hI ht_mem hs_mem h
        (div_mul_cancel₀ (-x) hy0) (by show (-y⁻¹) * y = -1; rw [neg_mul, inv_mul_cancel₀ hy0])

private lemma mem_levelOne_iff_norm (W : WeierstrassCurve ℤ_[p]) [(W ⁄ ℚ_[p]).IsElliptic]
    (P : (W ⁄ ℚ_[p]).toAffine.Point) :
    P ∈ formalGroupLevel W 1 Nat.one_pos ↔ P = 0 ∨ 1 < ‖P.xCoord‖ := by
  rw [mem_formalGroupLevel_iff]
  constructor
  · rintro (rfl | ⟨x, y, h, rfl, hx1, _⟩)
    · exact Or.inl rfl
    · exact Or.inr (by simpa using hx1)
  · rintro (rfl | hx1)
    · exact Or.inl rfl
    · have hP0 : P ≠ 0 := by rintro rfl; rw [WeierstrassCurve.Affine.Point.xCoord_zero, norm_zero] at hx1; linarith
      obtain ⟨x, y, h, rfl⟩ := WeierstrassCurve.Affine.Point.exists_eq_some_of_ne_zero hP0
      rw [WeierstrassCurve.Affine.Point.xCoord_some] at hx1
      have hxlt : ‖x‖ < ‖y‖ := (norm_y_sq_eq_x_cube_of_integral W h.left hx1).2
      have hx0 : x ≠ 0 := norm_pos_iff.mp (one_pos.trans hx1)
      have hy0 : y ≠ 0 := norm_pos_iff.mp (one_pos.trans (hx1.trans hxlt))
      have hxy0 : -x / y ≠ 0 := div_ne_zero (neg_ne_zero.mpr hx0) hy0
      have hlt1 : ‖-x / y‖ < 1 := by rw [norm_div, norm_neg]; exact (div_lt_one (norm_pos_iff.mpr hy0)).mpr hxlt
      have hle_p : ‖-x / y‖ ≤ (p : ℝ) ^ (-(1 : ℤ)) := by
        rw [Padic.norm_eq_zpow_neg_valuation hxy0] at hlt1 ⊢
        have hvpos : (0 : ℤ) < (-x / y).valuation := by
          by_contra hle
          linarith [one_le_zpow₀ (by exact_mod_cast hp.out.one_lt.le : (1 : ℝ) ≤ p) (by lia : 0 ≤ -(-x / y).valuation)]
        exact zpow_le_zpow_right₀ (by exact_mod_cast hp.out.one_lt.le) (by lia)
      exact Or.inr ⟨x, y, h, rfl, hx1, (padic_norm_le_zpow_iff_le_valuation hxy0 1).mp hle_p⟩

/-- For every `k ≥ 1`, `formalGroupLevel W k hk` is open, closed, and compact in `(W ⁄ ℚ_[p])(ℚ_p)`. -/
theorem isOpen_formalGroupLevel (W : WeierstrassCurve ℤ_[p]) [(W ⁄ ℚ_[p]).IsElliptic]
    (k : ℕ) (hk : 0 < k) :
    IsOpen (formalGroupLevel W k hk : Set (W ⁄ ℚ_[p]).toAffine.Point) := by
  refine AddSubgroup.isOpen_of_mem_nhds (g := 0) _ ?_
  rw [mem_nhds_zero_integral_iff]
  exact ⟨k, hk, fun P hP ↦ (mem_formalGroupLevel_iff W k hk P).mpr hP⟩

theorem isClosed_formalGroupLevel (W : WeierstrassCurve ℤ_[p]) [(W ⁄ ℚ_[p]).IsElliptic]
    (k : ℕ) (hk : 0 < k) :
    IsClosed (formalGroupLevel W k hk : Set (W ⁄ ℚ_[p]).toAffine.Point) :=
  AddSubgroup.isClosed_of_isOpen _ (isOpen_formalGroupLevel W k hk)

theorem isCompact_formalGroupLevel (W : WeierstrassCurve ℤ_[p]) [(W ⁄ ℚ_[p]).IsElliptic]
    (k : ℕ) (hk : 0 < k) :
    IsCompact (formalGroupLevel W k hk : Set (W ⁄ ℚ_[p]).toAffine.Point) :=
  (isClosed_formalGroupLevel W k hk).isCompact

instance instCompactSpaceFormalGroupLevel (W : WeierstrassCurve ℤ_[p]) [(W ⁄ ℚ_[p]).IsElliptic]
    (k : ℕ) (hk : 0 < k) : CompactSpace (formalGroupLevel W k hk) :=
  isCompact_iff_compactSpace.mp (isCompact_formalGroupLevel W k hk)

/-! ### Reduction Homomorphism Modulo `p` -/

lemma exists_integral_of_notMem_levelOne (W : WeierstrassCurve ℤ_[p])
    [(W ⁄ ℚ_[p]).IsElliptic] {P : (W ⁄ ℚ_[p]).toAffine.Point}
    (hP : P ∉ formalGroupLevel W 1 Nat.one_pos) :
    ∃ (x y : ℤ_[p]) (h : (W ⁄ ℚ_[p]).toAffine.Nonsingular (x : ℚ_[p]) (y : ℚ_[p])),
      P = .some (x : ℚ_[p]) (y : ℚ_[p]) h := by
  have hP0 : P ≠ 0 := by rintro rfl; exact hP (zero_mem _)
  obtain ⟨x, y, h, rfl⟩ := WeierstrassCurve.Affine.Point.exists_eq_some_of_ne_zero hP0
  have hx_le : ‖x‖ ≤ 1 := by
    by_contra! hx1; exact hP ((mem_levelOne_iff_norm W _).mpr (Or.inr (by simpa using hx1)))
  exact ⟨⟨x, hx_le⟩, ⟨y, norm_y_le_one_of_integral W h.left hx_le⟩, h, rfl⟩

lemma nonsingular_map_toZMod_of_integral (W : WeierstrassCurve ℤ_[p])
    [(W.map PadicInt.toZMod).IsElliptic] {x y : ℤ_[p]}
    (h : (W ⁄ ℚ_[p]).toAffine.Nonsingular (x : ℚ_[p]) (y : ℚ_[p])) :
    (W.map PadicInt.toZMod).toAffine.Nonsingular (PadicInt.toZMod x) (PadicInt.toZMod y) := by
  have heqZ := (baseChange_equation_iff W x y).mp h.left
  rw [WeierstrassCurve.Affine.equation_iff] at heqZ
  exact (WeierstrassCurve.Affine.equation_iff_nonsingular).mp (by
    rw [WeierstrassCurve.Affine.equation_iff]
    simpa [WeierstrassCurve.map] using congrArg PadicInt.toZMod heqZ)

/-- Reduction map `W(ℚ_p) → W̄(𝔽_p)` sending `E¹(ℚ_p)` to `0` and integral points modulo `p`. -/
noncomputable def padicReductionFun (W : WeierstrassCurve ℤ_[p])
    [(W.map PadicInt.toZMod).IsElliptic] (P : (W ⁄ ℚ_[p]).toAffine.Point) :
    (W.map PadicInt.toZMod).toAffine.Point :=
  haveI : (W ⁄ ℚ_[p]).IsElliptic := isElliptic_padic_of_isElliptic_map_toZMod W
  if hP : P ∈ formalGroupLevel W 1 Nat.one_pos then 0
  else
    let ex := exists_integral_of_notMem_levelOne W hP
    let x := ex.choose
    let y := ex.choose_spec.choose
    have h := ex.choose_spec.choose_spec.choose
    .some (PadicInt.toZMod x) (PadicInt.toZMod y) (nonsingular_map_toZMod_of_integral W h)

lemma padicReductionFun_of_mem {W : WeierstrassCurve ℤ_[p]}
    [(W.map PadicInt.toZMod).IsElliptic] {P : (W ⁄ ℚ_[p]).toAffine.Point}
    (hP : have : (W ⁄ ℚ_[p]).IsElliptic := isElliptic_padic_of_isElliptic_map_toZMod W
      P ∈ formalGroupLevel W 1 Nat.one_pos) :
    padicReductionFun W P = 0 := by
  have : (W ⁄ ℚ_[p]).IsElliptic := isElliptic_padic_of_isElliptic_map_toZMod W
  unfold padicReductionFun; dsimp only; exact dite_eq_left hP

lemma padicReductionFun_some_integral (W : WeierstrassCurve ℤ_[p])
    [(W.map PadicInt.toZMod).IsElliptic] (x y : ℤ_[p])
    (h : (W ⁄ ℚ_[p]).toAffine.Nonsingular (x : ℚ_[p]) (y : ℚ_[p])) :
    padicReductionFun W (.some (x : ℚ_[p]) (y : ℚ_[p]) h) =
      .some (PadicInt.toZMod x) (PadicInt.toZMod y) (nonsingular_map_toZMod_of_integral W h) := by
  have : (W ⁄ ℚ_[p]).IsElliptic := isElliptic_padic_of_isElliptic_map_toZMod W
  have hnot : (.some (x : ℚ_[p]) (y : ℚ_[p]) h : (W ⁄ ℚ_[p]).toAffine.Point) ∉
      formalGroupLevel W 1 Nat.one_pos := by
    rw [mem_levelOne_iff_norm]
    rintro (h0 | hx1)
    · cases h0
    · rw [WeierstrassCurve.Affine.Point.xCoord_some] at hx1; exact hx1.not_ge x.2
  rw [padicReductionFun, dite_eq_right hnot]
  have hspec := (exists_integral_of_notMem_levelOne W hnot).choose_spec.choose_spec.choose_spec
  have hx' : (exists_integral_of_notMem_levelOne W hnot).choose = x := Subtype.coe_injective
    (by simpa using congrArg WeierstrassCurve.Affine.Point.xCoord hspec.symm)
  have hy' : (exists_integral_of_notMem_levelOne W hnot).choose_spec.choose = y := Subtype.coe_injective
    (by simpa using congrArg WeierstrassCurve.Affine.Point.yCoord hspec.symm)
  have hsome : ∀ {a₁ a₂ : ZMod p} {h₁ h₂}, a₁ = x.toZMod → a₂ = y.toZMod →
      (WeierstrassCurve.Affine.Point.some a₁ a₂ h₁ : (W.map PadicInt.toZMod).toAffine.Point) =
        .some x.toZMod y.toZMod h₂ := by
    rintro _ _ _ _ rfl rfl; rfl
  exact hsome (congrArg PadicInt.toZMod hx') (congrArg PadicInt.toZMod hy')

private lemma norm_eq_one_of_toZMod_ne_zero {z : ℤ_[p]} (hz : PadicInt.toZMod z ≠ 0) :
    ‖(z : ℚ_[p])‖ = 1 :=
  le_antisymm z.2 (not_lt.mp fun h ↦ hz ((norm_coe_lt_one_iff_toZMod_eq_zero z).mp h))

private lemma addX_addY_sub_lt_one_of_one_lt_norm (W : WeierstrassCurve ℤ_[p])
    {x₁ y₁ : ℚ_[p]} (heq₁ : (W ⁄ ℚ_[p]).toAffine.Equation x₁ y₁) (hx₁ : 1 < ‖x₁‖)
    {x₂ y₂ : ℤ_[p]} :
    let ℓ := (y₁ - (y₂ : ℚ_[p])) / (x₁ - (x₂ : ℚ_[p]))
    ‖(W ⁄ ℚ_[p]).toAffine.addX x₁ (x₂ : ℚ_[p]) ℓ - (x₂ : ℚ_[p])‖ < 1 ∧
      ‖(W ⁄ ℚ_[p]).toAffine.addY x₁ (x₂ : ℚ_[p]) y₁ ℓ - (y₂ : ℚ_[p])‖ < 1 := by
  intro ℓ
  have hlt : ‖x₁‖ < ‖y₁‖ := Padic.norm_lt_norm_iff_mulValuation_lt.mpr
    (WeierstrassCurve.Affine.valuation_x_lt_valuation_y (Padic.mulValuation (p := p)) heq₁
      ((one_lt_mulValuation_iff_one_lt_norm x₁).mpr hx₁))
  have hysq : ‖y₁‖ ^ 2 = ‖x₁‖ ^ 3 := (norm_y_sq_eq_x_cube_of_integral W heq₁ hx₁).1
  have hx₁_pos : 0 < ‖x₁‖ := one_pos.trans hx₁
  have hD_norm : ‖x₁ - (x₂ : ℚ_[p])‖ = ‖x₁‖ :=
    norm_sub_eq_left_of_lt (x₂.2.trans_lt hx₁)
  have hD_ne : x₁ - (x₂ : ℚ_[p]) ≠ 0 := norm_pos_iff.mp (hD_norm ▸ hx₁_pos)
  have hy₁_lt_x₁sq : ‖y₁‖ < ‖x₁‖ ^ 2 := (sq_lt_sq₀ (norm_nonneg _) (sq_nonneg _)).mp (by
    rw [hysq]; nlinarith [sq_nonneg ‖x₁‖, pow_pos hx₁_pos 3])
  have h1_lt_x₁sq : 1 < ‖x₁‖ ^ 2 := one_lt_pow₀ hx₁ two_ne_zero
  have hx₁_lt_x₁sq : ‖x₁‖ < ‖x₁‖ ^ 2 := lt_self_pow₀ hx₁ one_lt_two
  have hx₁sq_lt_x₁cub : ‖x₁‖ ^ 2 < ‖x₁‖ ^ 3 := pow_lt_pow_right₀ hx₁ (by norm_num)
  have hy₁_lt_x₁cub : ‖y₁‖ < ‖x₁‖ ^ 3 := hy₁_lt_x₁sq.trans hx₁sq_lt_x₁cub
  have hx₁y₁_lt_x₁cub : ‖x₁‖ * ‖y₁‖ < ‖x₁‖ ^ 3 := by
    calc ‖x₁‖ * ‖y₁‖ < ‖x₁‖ * ‖x₁‖ ^ 2 := mul_lt_mul_of_pos_left hy₁_lt_x₁sq hx₁_pos
      _ = ‖x₁‖ ^ 3 := by ring
  let a₁ : ℚ_[p] := algebraMap ℤ_[p] ℚ_[p] W.a₁
  let a₂ : ℚ_[p] := algebraMap ℤ_[p] ℚ_[p] W.a₂
  let a₃ : ℚ_[p] := algebraMap ℤ_[p] ℚ_[p] W.a₃
  let a₄ : ℚ_[p] := algebraMap ℤ_[p] ℚ_[p] W.a₄
  let a₆ : ℚ_[p] := algebraMap ℤ_[p] ℚ_[p] W.a₆
  have hcoe_eq : ∀ z : ℤ_[p], (z : ℚ_[p]) = algebraMap ℤ_[p] ℚ_[p] z := fun _ ↦ rfl
  have h2_eq : algebraMap ℤ_[p] ℚ_[p] 2 = 2 := map_ofNat (algebraMap ℤ_[p] ℚ_[p]) 2
  have h3_eq : algebraMap ℤ_[p] ℚ_[p] 3 = 3 := map_ofNat (algebraMap ℤ_[p] ℚ_[p]) 3
  let x₂q : ℚ_[p] := x₂; let y₂q : ℚ_[p] := y₂
  have hweier : y₁ ^ 2 + a₁ * x₁ * y₁ + a₃ * y₁ =
      x₁ ^ 3 + a₂ * x₁ ^ 2 + a₄ * x₁ + a₆ := by
    rw [WeierstrassCurve.Affine.equation_iff] at heq₁
    simpa [a₁, a₂, a₃, a₄, a₆, WeierstrassCurve.baseChange, WeierstrassCurve.map] using heq₁
  let D : ℚ_[p] := x₁ - x₂q
  let L₂ℤ : ℤ_[p] := 2 * y₂ + W.a₁ * x₂ + W.a₃
  let s₁ : ℤ_[p] := -W.a₁ * y₂ + 2 * W.a₂ * x₂ + 3 * x₂ ^ 2 + W.a₄
  let s₀ : ℤ_[p] := y₂ ^ 2 + W.a₁ * x₂ * y₂ - W.a₂ * x₂ ^ 2 - 2 * x₂ ^ 3 + W.a₆
  let L₂ : ℚ_[p] := L₂ℤ
  let S : ℚ_[p] := (s₁ : ℚ_[p]) * x₁ + (s₀ : ℚ_[p])
  let N₂ : ℚ_[p] := -L₂ * y₁ + S
  have hN₂_eq : D ^ 2 * ((W ⁄ ℚ_[p]).toAffine.addX x₁ x₂q ℓ - x₂q) = N₂ := by
    have hD2 : D ^ 2 * ℓ ^ 2 = (y₁ - y₂q) ^ 2 := by dsimp [D, ℓ]; field_simp [hD_ne]; ring
    have hD1 : D ^ 2 * ℓ = D * (y₁ - y₂q) := by dsimp [D, ℓ]; field_simp [hD_ne]; ring
    simp only [WeierstrassCurve.Affine.addX]
    change D ^ 2 * (ℓ ^ 2 + a₁ * ℓ - a₂ - x₁ - x₂q - x₂q) = N₂
    calc D ^ 2 * (ℓ ^ 2 + a₁ * ℓ - a₂ - x₁ - x₂q - x₂q)
        = (y₁ - y₂q) ^ 2 + a₁ * D * (y₁ - y₂q) - (a₂ + x₁ + 2 * x₂q) * D ^ 2 := by
          linear_combination hD2 + a₁ * hD1
      _ = N₂ + (y₁ ^ 2 + a₁ * x₁ * y₁ + a₃ * y₁ - (x₁ ^ 3 + a₂ * x₁ ^ 2 + a₄ * x₁ + a₆)) := by
          dsimp [N₂, L₂, S, D, x₂q, y₂q, L₂ℤ, s₁, s₀]
          simp only [hcoe_eq]
          rw [h2_eq, h3_eq]
          dsimp only [a₁, a₂, a₃, a₄, a₆]; ring
      _ = N₂ := by rw [hweier, sub_self, add_zero]
  have hS_le : ‖S‖ ≤ ‖x₁‖ := norm_add_le_max.trans (max_le
    (by rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) s₁.2) (s₀.2.trans hx₁.le))
  have hN₂_le_y₁ : ‖N₂‖ ≤ ‖y₁‖ := norm_add_le_max.trans (max_le
    (by rw [norm_mul, norm_neg]; exact mul_le_of_le_one_left (norm_nonneg _) L₂ℤ.2)
    (hS_le.trans hlt.le))
  have hx₃_lt : ‖(W ⁄ ℚ_[p]).toAffine.addX x₁ x₂q ℓ - x₂q‖ < 1 := by
    have hmul : ‖x₁‖ ^ 2 * ‖(W ⁄ ℚ_[p]).toAffine.addX x₁ x₂q ℓ - x₂q‖ = ‖N₂‖ := by
      rw [← hD_norm, ← norm_pow, ← norm_mul, hN₂_eq]
    have hpos : (0 : ℝ) < ‖x₁‖ ^ 2 := pow_pos hx₁_pos 2
    exact lt_of_mul_lt_mul_left (by rw [hmul, mul_one]; exact hN₂_le_y₁.trans_lt hy₁_lt_x₁sq) hpos.le
  refine ⟨hx₃_lt, ?_⟩
  have hDℓ : D * ℓ = y₁ - y₂q := by dsimp [D, ℓ]; field_simp [hD_ne]; ring
  have hy₃_eq : (W ⁄ ℚ_[p]).toAffine.addY x₁ x₂q y₁ ℓ - y₂q =
      -L₂ - (ℓ + a₁) * ((W ⁄ ℚ_[p]).toAffine.addX x₁ x₂q ℓ - x₂q) := by
    have hline : (W ⁄ ℚ_[p]).toAffine.negAddY x₁ x₂q y₁ ℓ =
        ℓ * ((W ⁄ ℚ_[p]).toAffine.addX x₁ x₂q ℓ - x₂q) + y₂q := by
      rw [WeierstrassCurve.Affine.negAddY]; linear_combination -hDℓ
    rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY, hline]
    have ha1_eq : (W ⁄ ℚ_[p]).toAffine.a₁ = a₁ := rfl
    have ha2_eq : (W ⁄ ℚ_[p]).toAffine.a₂ = a₂ := rfl
    have ha3_eq : (W ⁄ ℚ_[p]).toAffine.a₃ = a₃ := rfl
    rw [WeierstrassCurve.Affine.addX, ha1_eq, ha2_eq, ha3_eq]
    dsimp [L₂, L₂ℤ, x₂q, y₂q]
    simp only [hcoe_eq]
    rw [h2_eq]
    dsimp only [a₁, a₃]; ring
  let c₃ : ℤ_[p] := W.a₃ + y₂; let c₂ : ℤ_[p] := W.a₂ + 3 * x₂
  let c₁ : ℤ_[p] := W.a₄ - 3 * x₂ ^ 2; let c₀ : ℤ_[p] := W.a₆ + x₂ ^ 3
  have hD3_eq : D ^ 3 * ((W ⁄ ℚ_[p]).toAffine.addY x₁ x₂q y₁ ℓ - y₂q) =
      ((-a₁ * (x₁ * y₁) - (c₃ : ℚ_[p]) * y₁ + (c₂ : ℚ_[p]) * x₁ ^ 2 +
        (c₁ : ℚ_[p]) * x₁ + (c₀ : ℚ_[p])) * L₂) - (y₁ - y₂q) * S - a₁ * D * N₂ := by
    calc D ^ 3 * ((W ⁄ ℚ_[p]).toAffine.addY x₁ x₂q y₁ ℓ - y₂q)
        = -D ^ 3 * L₂ - (D * ℓ + a₁ * D) * (D ^ 2 * ((W ⁄ ℚ_[p]).toAffine.addX x₁ x₂q ℓ - x₂q)) := by
          rw [hy₃_eq]; ring
      _ = -D ^ 3 * L₂ - ((y₁ - y₂q) + a₁ * D) * N₂ := by rw [hDℓ, hN₂_eq]
      _ = ((y₁ ^ 2 - x₁ ^ 3) + (3 * x₁ ^ 2 * x₂q - 3 * x₁ * x₂q ^ 2 + x₂q ^ 3 - y₂q * y₁)) * L₂ -
            (y₁ - y₂q) * S - a₁ * D * N₂ := by dsimp [D, N₂]; ring
      _ = _ := by
          have hy2x3 : y₁ ^ 2 - x₁ ^ 3 = -a₁ * x₁ * y₁ - a₃ * y₁ + a₂ * x₁ ^ 2 + a₄ * x₁ + a₆ := by
            linear_combination hweier
          rw [hy2x3]
          dsimp [c₃, c₂, c₁, c₀, x₂q, y₂q]
          simp only [hcoe_eq]
          rw [h3_eq]
          dsimp only [a₁, a₂, a₃, a₄, a₆]; ring
  have hcmul : ∀ (c : ℤ_[p]) {t : ℚ_[p]}, ‖t‖ < ‖x₁‖ ^ 3 → ‖(c : ℚ_[p]) * t‖ < ‖x₁‖ ^ 3 :=
    fun c {_} ht ↦ (by rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) c.2).trans_lt ht)
  have hD3_lt : ‖D ^ 3 * ((W ⁄ ℚ_[p]).toAffine.addY x₁ x₂q y₁ ℓ - y₂q)‖ < ‖x₁‖ ^ 3 := by
    have t12 : ‖(-a₁ * (x₁ * y₁) - (c₃ : ℚ_[p]) * y₁ + (c₂ : ℚ_[p]) * x₁ ^ 2 +
        (c₁ : ℚ_[p]) * x₁ + (c₀ : ℚ_[p])) * L₂‖ < ‖x₁‖ ^ 3 := by
      rw [norm_mul]
      refine (mul_le_of_le_one_right (norm_nonneg _) L₂ℤ.2).trans_lt ?_
      have bxy : ‖-a₁ * (x₁ * y₁)‖ < ‖x₁‖ ^ 3 := by
        rw [neg_mul, norm_neg, norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) W.a₁.2).trans_lt
          (by rw [norm_mul]; exact hx₁y₁_lt_x₁cub)
      have by1 : ‖(c₃ : ℚ_[p]) * y₁‖ < ‖x₁‖ ^ 3 := hcmul c₃ hy₁_lt_x₁cub
      have bx2 : ‖(c₂ : ℚ_[p]) * x₁ ^ 2‖ < ‖x₁‖ ^ 3 := hcmul c₂ (by simpa [norm_pow] using hx₁sq_lt_x₁cub)
      have bx1 : ‖(c₁ : ℚ_[p]) * x₁‖ < ‖x₁‖ ^ 3 := hcmul c₁ (hx₁_lt_x₁sq.trans hx₁sq_lt_x₁cub)
      have bx0 : ‖(c₀ : ℚ_[p])‖ < ‖x₁‖ ^ 3 := (c₀.2.trans_lt h1_lt_x₁sq).trans hx₁sq_lt_x₁cub
      exact norm_add_le_max.trans_lt (max_lt (norm_add_le_max.trans_lt (max_lt
        (norm_add_le_max.trans_lt (max_lt (norm_sub_le_max.trans_lt (max_lt bxy by1)) bx2))
        bx1)) bx0)
    have hy₁_sub_le : ‖y₁ - y₂q‖ ≤ ‖y₁‖ := (norm_sub_eq_left_of_lt (y₂.2.trans_lt (hx₁.trans hlt))).le
    have t3 : ‖(y₁ - y₂q) * S‖ < ‖x₁‖ ^ 3 := by
      rw [norm_mul]
      calc ‖y₁ - y₂q‖ * ‖S‖ ≤ ‖y₁‖ * ‖x₁‖ := mul_le_mul hy₁_sub_le hS_le (norm_nonneg _) (norm_nonneg _)
        _ < ‖x₁‖ ^ 3 := by rw [mul_comm]; exact hx₁y₁_lt_x₁cub
    have t4 : ‖a₁ * D * N₂‖ < ‖x₁‖ ^ 3 := by
      rw [norm_mul, norm_mul, hD_norm]
      calc ‖a₁‖ * ‖x₁‖ * ‖N₂‖ ≤ 1 * ‖x₁‖ * ‖y₁‖ :=
          mul_le_mul (mul_le_mul_of_nonneg_right W.a₁.2 (norm_nonneg _)) hN₂_le_y₁
            (norm_nonneg _) (by positivity)
        _ < ‖x₁‖ ^ 3 := by ring_nf at *; simpa [mul_comm] using hx₁y₁_lt_x₁cub
    rw [hD3_eq]
    exact norm_sub_le_max.trans_lt (max_lt (norm_sub_le_max.trans_lt (max_lt t12 t3)) t4)
  have hpos3 : (0 : ℝ) < ‖x₁‖ ^ 3 := pow_pos hx₁_pos 3
  rw [norm_mul, norm_pow, hD_norm] at hD3_lt
  rwa [← div_lt_one hpos3, mul_div_cancel_left₀ _ hpos3.ne'] at hD3_lt

private lemma one_lt_norm_addX_of_one_lt_norm_slope (W : WeierstrassCurve ℤ_[p])
    {x₁ x₂ : ℤ_[p]} {ℓ : ℚ_[p]} (hℓ : 1 < ‖ℓ‖) :
    1 < ‖(W ⁄ ℚ_[p]).toAffine.addX (x₁ : ℚ_[p]) (x₂ : ℚ_[p]) ℓ‖ := by
  have hℓa₁ : ‖ℓ + (W.a₁ : ℚ_[p])‖ = ‖ℓ‖ := norm_add_eq_left_of_lt (W.a₁.2.trans_lt hℓ)
  have hlead : ‖ℓ * (ℓ + (W.a₁ : ℚ_[p]))‖ = ‖ℓ‖ ^ 2 := by rw [norm_mul, hℓa₁, sq]
  have h1_lt_sq : 1 < ‖ℓ‖ ^ 2 := one_lt_pow₀ hℓ two_ne_zero
  have hrest : ‖(W.a₂ : ℚ_[p]) + (x₁ : ℚ_[p]) + (x₂ : ℚ_[p])‖ ≤ 1 :=
    norm_add_le_max.trans (max_le (norm_add_le_max.trans (max_le W.a₂.2 x₁.2)) x₂.2)
  have heq : (W ⁄ ℚ_[p]).toAffine.addX (x₁ : ℚ_[p]) (x₂ : ℚ_[p]) ℓ =
      ℓ * (ℓ + (W.a₁ : ℚ_[p])) - ((W.a₂ : ℚ_[p]) + (x₁ : ℚ_[p]) + (x₂ : ℚ_[p])) := by
    simp only [WeierstrassCurve.Affine.addX]
    change ℓ ^ 2 + (W.a₁ : ℚ_[p]) * ℓ - (W.a₂ : ℚ_[p]) - (x₁ : ℚ_[p]) - (x₂ : ℚ_[p]) = _
    ring
  rw [heq, norm_sub_eq_left_of_lt (hrest.trans_lt (hlead ▸ h1_lt_sq)), hlead]
  exact h1_lt_sq

private lemma padic_chord_eq (W : WeierstrassCurve ℤ_[p]) {x₁ y₁ x₂ y₂ : ℚ_[p]}
    (h₁ : (W ⁄ ℚ_[p]).toAffine.Equation x₁ y₁) (h₂ : (W ⁄ ℚ_[p]).toAffine.Equation x₂ y₂) :
    (y₁ - y₂) * (y₁ - (W ⁄ ℚ_[p]).toAffine.negY x₂ y₂) =
      (x₁ - x₂) * (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + (W.a₂ : ℚ_[p]) * (x₁ + x₂) +
        (W.a₄ : ℚ_[p]) - (W.a₁ : ℚ_[p]) * y₁) := by
  rw [WeierstrassCurve.Affine.equation_iff] at h₁ h₂
  have hcoe : ∀ z : ℤ_[p], algebraMap ℤ_[p] ℚ_[p] z = (z : ℚ_[p]) := fun _ ↦ rfl
  simp only [WeierstrassCurve.Affine.negY, WeierstrassCurve.baseChange, WeierstrassCurve.map, hcoe] at h₁ h₂ ⊢
  linear_combination h₁ - h₂

lemma padicReductionFun_add (W : WeierstrassCurve ℤ_[p])
    [(W.map PadicInt.toZMod).IsElliptic] (P Q : (W ⁄ ℚ_[p]).toAffine.Point) :
    padicReductionFun W (P + Q) = padicReductionFun W P + padicReductionFun W Q := by
  have : (W ⁄ ℚ_[p]).IsElliptic := isElliptic_padic_of_isElliptic_map_toZMod W
  let E₁ := formalGroupLevel W 1 Nat.one_pos
  have hsymm : ∀ (A B : (W ⁄ ℚ_[p]).toAffine.Point),
      A ∈ E₁ → B ∉ E₁ → padicReductionFun W (A + B) = padicReductionFun W B := by
    intro A B hA hB
    rcases eq_or_ne A 0 with rfl | hA0
    · simp
    · obtain ⟨x₁, y₁, h₁, rfl⟩ :=
        WeierstrassCurve.Affine.Point.exists_eq_some_of_ne_zero hA0
      have hx₁ : 1 < ‖x₁‖ := by
        have hm := (mem_levelOne_iff_norm W (.some x₁ y₁ h₁)).mp hA
        rcases hm with h0 | hx1
        · cases h0
        · simpa using hx1
      obtain ⟨x₂, y₂, h₂, rfl⟩ := exists_integral_of_notMem_levelOne W hB
      have hAB_not : (.some x₁ y₁ h₁ + .some (x₂ : ℚ_[p]) (y₂ : ℚ_[p]) h₂ :
          (W ⁄ ℚ_[p]).toAffine.Point) ∉ E₁ := fun hmem ↦ by
        have h1 := E₁.add_mem (E₁.neg_mem hA) hmem
        rw [neg_add_cancel_left] at h1
        exact hB h1
      have hx_ne : x₁ ≠ (x₂ : ℚ_[p]) := fun heq ↦ by
        have hx₂_le : ‖(x₂ : ℚ_[p])‖ ≤ 1 := x₂.2
        exact hx₁.not_ge (heq ▸ hx₂_le)
      have hxy : ¬(x₁ = (x₂ : ℚ_[p]) ∧
          y₁ = (W ⁄ ℚ_[p]).toAffine.negY (x₂ : ℚ_[p]) (y₂ : ℚ_[p])) :=
        fun h ↦ hx_ne h.1
      rw [WeierstrassCurve.Affine.Point.add_some hxy] at hAB_not ⊢
      have hℓ_eq : (W ⁄ ℚ_[p]).toAffine.slope x₁ (x₂ : ℚ_[p]) y₁ (y₂ : ℚ_[p]) =
          (y₁ - (y₂ : ℚ_[p])) / (x₁ - (x₂ : ℚ_[p])) := by
        simp [WeierstrassCurve.Affine.slope, hx_ne]
      have hx₃_le : ‖(W ⁄ ℚ_[p]).toAffine.addX x₁ (x₂ : ℚ_[p])
          ((W ⁄ ℚ_[p]).toAffine.slope
            x₁ (x₂ : ℚ_[p]) y₁ (y₂ : ℚ_[p]))‖ ≤ 1 := by
        by_contra! hx₃_gt
        exact hAB_not ((mem_levelOne_iff_norm W _).mpr (Or.inr (by simpa using hx₃_gt)))
      have hy₃_le : ‖(W ⁄ ℚ_[p]).toAffine.addY x₁ (x₂ : ℚ_[p]) y₁
          ((W ⁄ ℚ_[p]).toAffine.slope x₁ (x₂ : ℚ_[p]) y₁ (y₂ : ℚ_[p]))‖ ≤ 1 :=
        norm_y_le_one_of_integral W (WeierstrassCurve.Affine.nonsingular_add h₁ h₂ hxy).left
          hx₃_le
      let x₃ : ℤ_[p] := ⟨_, hx₃_le⟩
      let y₃ : ℤ_[p] := ⟨_, hy₃_le⟩
      change padicReductionFun W (.some (x₃ : ℚ_[p]) (y₃ : ℚ_[p]) _) =
        padicReductionFun W (.some (x₂ : ℚ_[p]) (y₂ : ℚ_[p]) h₂)
      rw [padicReductionFun_some_integral, padicReductionFun_some_integral]
      have hsub :=
        addX_addY_sub_lt_one_of_one_lt_norm W h₁.left hx₁ (x₂ := x₂) (y₂ := y₂)
      rw [← hℓ_eq] at hsub
      have hx_mod : PadicInt.toZMod x₃ = PadicInt.toZMod x₂ :=
        (toZMod_eq_iff_norm_sub_lt_one x₃ x₂).mpr hsub.1
      have hy_mod : PadicInt.toZMod y₃ = PadicInt.toZMod y₂ :=
        (toZMod_eq_iff_norm_sub_lt_one y₃ y₂).mpr hsub.2
      simp_rw [hx_mod, hy_mod]
  by_cases hP : P ∈ E₁ <;> by_cases hQ : Q ∈ E₁
  · rw [padicReductionFun_of_mem (E₁.add_mem hP hQ), padicReductionFun_of_mem hP,
      padicReductionFun_of_mem hQ, add_zero]
  · rw [padicReductionFun_of_mem hP, zero_add]
    exact hsymm P Q hP hQ
  · rw [add_comm P Q, padicReductionFun_of_mem hQ, add_zero]
    exact hsymm Q P hQ hP
  · obtain ⟨x₁, y₁, h₁, rfl⟩ := exists_integral_of_notMem_levelOne W hP
    obtain ⟨x₂, y₂, h₂, rfl⟩ := exists_integral_of_notMem_levelOne W hQ
    rw [padicReductionFun_some_integral, padicReductionFun_some_integral]
    let x₁' := PadicInt.toZMod x₁
    let y₁' := PadicInt.toZMod y₁
    let x₂' := PadicInt.toZMod x₂
    let y₂' := PadicInt.toZMod y₂
    have hns₁' : (W.map PadicInt.toZMod).toAffine.Nonsingular x₁' y₁' :=
      nonsingular_map_toZMod_of_integral W h₁
    have hns₂' : (W.map PadicInt.toZMod).toAffine.Nonsingular x₂' y₂' :=
      nonsingular_map_toZMod_of_integral W h₂
    by_cases hxy : (x₁ : ℚ_[p]) = (x₂ : ℚ_[p]) ∧
        (y₁ : ℚ_[p]) = (W ⁄ ℚ_[p]).toAffine.negY (x₂ : ℚ_[p]) (y₂ : ℚ_[p])
    · rw [WeierstrassCurve.Affine.Point.add_of_Y_eq hxy.1 hxy.2,
        padicReductionFun_of_mem (zero_mem _)]
      have hx_eq : x₁ = x₂ := Subtype.coe_injective hxy.1
      have hy_eq : y₁ = W.toAffine.negY x₂ y₂ := Subtype.coe_injective (by
        simpa [WeierstrassCurve.baseChange, WeierstrassCurve.map] using hxy.2)
      have hx' : x₁' = x₂' := congrArg PadicInt.toZMod hx_eq
      have hy' : y₁' = (W.map PadicInt.toZMod).toAffine.negY x₂' y₂' := by
        have := congrArg PadicInt.toZMod hy_eq
        simpa [x₁', y₁', x₂', y₂', WeierstrassCurve.map] using this
      exact (WeierstrassCurve.Affine.Point.add_of_Y_eq hx' hy').symm
    · rw [WeierstrassCurve.Affine.Point.add_some hxy]
      let ℓ : ℚ_[p] :=
        (W ⁄ ℚ_[p]).toAffine.slope
          (x₁ : ℚ_[p]) (x₂ : ℚ_[p]) (y₁ : ℚ_[p]) (y₂ : ℚ_[p])
      by_cases hred_inv :
          x₁' = x₂' ∧ y₁' = (W.map PadicInt.toZMod).toAffine.negY x₂' y₂'
      · rw [WeierstrassCurve.Affine.Point.add_of_Y_eq hred_inv.1 hred_inv.2]
        apply padicReductionFun_of_mem
        rw [mem_levelOne_iff_norm, WeierstrassCurve.Affine.Point.xCoord_some]
        right
        refine one_lt_norm_addX_of_one_lt_norm_slope W ?_
        have hy_mod_neg : PadicInt.toZMod (y₁ - W.toAffine.negY x₂ y₂) = 0 := by
          rw [map_sub]
          have : PadicInt.toZMod (W.toAffine.negY x₂ y₂) =
              (W.map PadicInt.toZMod).toAffine.negY x₂' y₂' := by
            simp [x₂', y₂', WeierstrassCurve.map]
          rw [this]
          exact sub_eq_zero.mpr hred_inv.2
        have hden_lt : ‖((y₁ - W.toAffine.negY x₂ y₂ : ℤ_[p]) : ℚ_[p])‖ < 1 :=
          (norm_coe_lt_one_iff_toZMod_eq_zero _).mpr hy_mod_neg
        by_cases hx_eq_q : (x₁ : ℚ_[p]) = (x₂ : ℚ_[p])
        · have hy_ne_q : (y₁ : ℚ_[p]) ≠
              (W ⁄ ℚ_[p]).toAffine.negY (x₂ : ℚ_[p]) (y₂ : ℚ_[p]) :=
            fun hy ↦ hxy ⟨hx_eq_q, hy⟩
          have hy_eq_q : (y₁ : ℚ_[p]) = (y₂ : ℚ_[p]) :=
            WeierstrassCurve.Affine.Y_eq_of_Y_ne h₁.left h₂.left hx_eq_q hy_ne_q
          have hx₁_eq : x₁ = x₂ := Subtype.coe_injective hx_eq_q
          have hy₁_eq : y₁ = y₂ := Subtype.coe_injective hy_eq_q
          let numℤ : ℤ_[p] := 3 * x₁ ^ 2 + 2 * W.a₂ * x₁ + W.a₄ - W.a₁ * y₁
          let denℤ : ℤ_[p] := y₁ - W.toAffine.negY x₁ y₁
          have hden_ne : (denℤ : ℚ_[p]) ≠ 0 := by
            intro h0
            apply hy_ne_q
            have h' : (y₁ : ℚ_[p]) -
                (W ⁄ ℚ_[p]).toAffine.negY (x₁ : ℚ_[p]) (y₁ : ℚ_[p]) = 0 := by
              simpa [denℤ, WeierstrassCurve.Affine.negY, WeierstrassCurve.baseChange,
                WeierstrassCurve.map] using h0
            rw [← hx₁_eq, ← hy₁_eq]
            exact sub_eq_zero.mp h'
          have hℓ_div : ℓ = (numℤ : ℚ_[p]) / (denℤ : ℚ_[p]) := by
            dsimp [ℓ]
            rw [WeierstrassCurve.Affine.slope_of_Y_ne hx_eq_q hy_ne_q]
            have hnum : (numℤ : ℚ_[p]) = 3 * (x₁ : ℚ_[p]) ^ 2 +
                2 * (W.a₂ : ℚ_[p]) * (x₁ : ℚ_[p]) +
                (W.a₄ : ℚ_[p]) - (W.a₁ : ℚ_[p]) * (y₁ : ℚ_[p]) := by
              push_cast [numℤ]
              norm_cast
            have hden : (denℤ : ℚ_[p]) = (y₁ : ℚ_[p]) - (-(y₁ : ℚ_[p]) -
                (W.a₁ : ℚ_[p]) * (x₁ : ℚ_[p]) - (W.a₃ : ℚ_[p])) := by
              dsimp only [denℤ, WeierstrassCurve.Affine.negY, WeierstrassCurve.toAffine]
              push_cast
              rfl
            rw [hnum, hden]
            rfl
          have hden_lt' : ‖(denℤ : ℚ_[p])‖ < 1 := by
            simpa [denℤ, hx₁_eq, hy₁_eq] using hden_lt
          have hnum_zmod : PadicInt.toZMod numℤ =
              -((W.map PadicInt.toZMod).toAffine.polynomialX.evalEval x₁' y₁') := by
            rw [WeierstrassCurve.Affine.evalEval_polynomialX]
            simp [numℤ, x₁', y₁', WeierstrassCurve.map, map_ofNat]
          have hpy_zmod :
              (W.map PadicInt.toZMod).toAffine.polynomialY.evalEval x₁' y₁' = 0 := by
            rw [WeierstrassCurve.Affine.evalEval_polynomialY]
            have hy₁₂ : y₁' = y₂' := congrArg PadicInt.toZMod hy₁_eq
            have h' : y₁' =
                -y₁' - (W.map PadicInt.toZMod).a₁ * x₁' - (W.map PadicInt.toZMod).a₃ := by
              conv_lhs => rw [hred_inv.2, ← hred_inv.1, ← hy₁₂]
              rfl
            linear_combination h'
          have hpx_ne : (W.map PadicInt.toZMod).toAffine.polynomialX.evalEval x₁' y₁' ≠ 0 :=
            (hns₁'.2).resolve_right (not_not.mpr hpy_zmod)
          have hnum_one : ‖(numℤ : ℚ_[p])‖ = 1 := by
            have hle : ‖(numℤ : ℚ_[p])‖ ≤ 1 := numℤ.2
            have hnlt : ¬‖(numℤ : ℚ_[p])‖ < 1 := by
              rw [norm_coe_lt_one_iff_toZMod_eq_zero, hnum_zmod, neg_eq_zero]
              exact hpx_ne
            exact le_antisymm hle (not_lt.mp hnlt)
          change 1 < ‖ℓ‖
          rw [hℓ_div, norm_div, hnum_one, one_div]
          exact one_lt_inv₀ (norm_pos_iff.mpr hden_ne) |>.mpr hden_lt'
        · change 1 < ‖ℓ‖
          dsimp [ℓ]
          rw [WeierstrassCurve.Affine.slope_of_X_ne hx_eq_q]
          have hdx_lt : ‖(x₁ : ℚ_[p]) - (x₂ : ℚ_[p])‖ < 1 :=
            (toZMod_eq_iff_norm_sub_lt_one x₁ x₂).mp hred_inv.1
          have hdx_pos : 0 < ‖(x₁ : ℚ_[p]) - (x₂ : ℚ_[p])‖ :=
            norm_pos_iff.mpr (sub_ne_zero.mpr hx_eq_q)
          by_cases hdy_lt : ‖(y₁ : ℚ_[p]) - (y₂ : ℚ_[p])‖ < 1
          · have hy'_eq : y₁' = y₂' := (toZMod_eq_iff_norm_sub_lt_one y₁ y₂).mpr hdy_lt
            let numℤ : ℤ_[p] :=
              x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + W.a₂ * (x₁ + x₂) + W.a₄ - W.a₁ * y₁
            let denℤ : ℤ_[p] := y₁ - W.toAffine.negY x₂ y₂
            have hnum_zmod : PadicInt.toZMod numℤ =
                -((W.map PadicInt.toZMod).toAffine.polynomialX.evalEval x₂' y₂') := by
              rw [WeierstrassCurve.Affine.evalEval_polynomialX]
              simp [numℤ, x₁', y₁', x₂', y₂', hred_inv.1, hy'_eq, WeierstrassCurve.map]
              ring
            have hpy_zmod :
                (W.map PadicInt.toZMod).toAffine.polynomialY.evalEval x₂' y₂' = 0 := by
              rw [WeierstrassCurve.Affine.evalEval_polynomialY]
              have h' : y₂' =
                  -y₂' - (W.map PadicInt.toZMod).a₁ * x₂' - (W.map PadicInt.toZMod).a₃ := by
                have h := hred_inv.2
                rw [hy'_eq, WeierstrassCurve.Affine.negY] at h
                exact h
              linear_combination h'
            have hpx_ne : (W.map PadicInt.toZMod).toAffine.polynomialX.evalEval x₂' y₂' ≠ 0 :=
              (hns₂'.2).resolve_right (not_not.mpr hpy_zmod)
            have hnum_one : ‖(numℤ : ℚ_[p])‖ = 1 := by
              have hle : ‖(numℤ : ℚ_[p])‖ ≤ 1 := numℤ.2
              have hnlt : ¬‖(numℤ : ℚ_[p])‖ < 1 := by
                rw [norm_coe_lt_one_iff_toZMod_eq_zero, hnum_zmod, neg_eq_zero]
                exact hpx_ne
              exact le_antisymm hle (not_lt.mp hnlt)
            have hnum_ne : (numℤ : ℚ_[p]) ≠ 0 := norm_pos_iff.mp (hnum_one ▸ one_pos)
            have hchord := padic_chord_eq W h₁.left h₂.left
            have hden_ne : (denℤ : ℚ_[p]) ≠ 0 := by
              intro h0
              have h0' : (y₁ : ℚ_[p]) -
                  (W ⁄ ℚ_[p]).toAffine.negY (x₂ : ℚ_[p]) (y₂ : ℚ_[p]) = 0 := by
                simpa [denℤ, WeierstrassCurve.baseChange, WeierstrassCurve.map] using h0
              rw [h0', mul_zero] at hchord
              rcases mul_eq_zero.mp hchord.symm with h | h
              · exact hx_eq_q (sub_eq_zero.mp h)
              · apply hnum_ne
                simpa [numℤ] using h
            have hℓ_eq2 :
                ((y₁ : ℚ_[p]) - (y₂ : ℚ_[p])) / ((x₁ : ℚ_[p]) - (x₂ : ℚ_[p])) =
                (numℤ : ℚ_[p]) / (denℤ : ℚ_[p]) := by
              rw [div_eq_div_iff (sub_ne_zero.mpr hx_eq_q) hden_ne]
              have hch' : ((y₁ : ℚ_[p]) - (y₂ : ℚ_[p])) *
                  ((y₁ : ℚ_[p]) - (-(y₂ : ℚ_[p]) -
                    (W.a₁ : ℚ_[p]) * (x₂ : ℚ_[p]) - (W.a₃ : ℚ_[p]))) =
                  ((x₁ : ℚ_[p]) - (x₂ : ℚ_[p])) *
                    ((x₁ : ℚ_[p]) ^ 2 + (x₁ : ℚ_[p]) * (x₂ : ℚ_[p]) +
                      (x₂ : ℚ_[p]) ^ 2 +
                      (W.a₂ : ℚ_[p]) * ((x₁ : ℚ_[p]) + (x₂ : ℚ_[p])) +
                      (W.a₄ : ℚ_[p]) -
                      (W.a₁ : ℚ_[p]) * (y₁ : ℚ_[p])) := hchord
              dsimp only [numℤ, denℤ, WeierstrassCurve.Affine.negY, WeierstrassCurve.toAffine]
              push_cast
              linear_combination hch'
            rw [hℓ_eq2, norm_div, hnum_one, one_div]
            exact (one_lt_inv₀ (norm_pos_iff.mpr hden_ne)).mpr hden_lt
          · have hdy_one : ‖(y₁ : ℚ_[p]) - (y₂ : ℚ_[p])‖ = 1 := by
              have hle : ‖(y₁ : ℚ_[p]) - (y₂ : ℚ_[p])‖ ≤ 1 := by
                simpa using (y₁ - y₂).2
              exact le_antisymm hle (not_lt.mp hdy_lt)
            rw [norm_div, hdy_one, one_div]
            exact (one_lt_inv₀ hdx_pos).mpr hdx_lt
      · -- Case `¬(x₁' = x₂' ∧ y₁' = negY x₂' y₂')`:
        -- prove `‖ℓ‖ ≤ 1` and `toZMod ℓ = slope'`.
        have hℓ_bound : ∃ ℓℤ : ℤ_[p], (ℓℤ : ℚ_[p]) = ℓ ∧
            PadicInt.toZMod ℓℤ =
              (W.map PadicInt.toZMod).toAffine.slope x₁' x₂' y₁' y₂' := by
          by_cases hx_mod : x₁' = x₂'
          · have hy_mod_ne : y₁' ≠ (W.map PadicInt.toZMod).toAffine.negY x₂' y₂' :=
              fun hy ↦ hred_inv ⟨hx_mod, hy⟩
            have hy_eq_mod : y₁' = y₂' :=
              WeierstrassCurve.Affine.Y_eq_of_Y_ne hns₁'.left hns₂'.left hx_mod hy_mod_ne
            let denℤ : ℤ_[p] := y₁ - W.toAffine.negY x₂ y₂
            let numℤ : ℤ_[p] :=
              x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + W.a₂ * (x₁ + x₂) + W.a₄ - W.a₁ * y₁
            have hden_zmod : PadicInt.toZMod denℤ =
                y₁' - (W.map PadicInt.toZMod).toAffine.negY x₂' y₂' := by
              simp [denℤ, x₂', y₁', y₂', WeierstrassCurve.map]
            have hden_zmod_ne : PadicInt.toZMod denℤ ≠ 0 := by
              rw [hden_zmod, sub_ne_zero]
              exact hy_mod_ne
            have hden_unit : IsUnit denℤ := by
              rw [PadicInt.isUnit_iff, PadicInt.norm_def]
              have hle : ‖(denℤ : ℚ_[p])‖ ≤ 1 := denℤ.2
              have hnlt : ¬‖(denℤ : ℚ_[p])‖ < 1 := by
                rw [norm_coe_lt_one_iff_toZMod_eq_zero]
                exact hden_zmod_ne
              exact le_antisymm hle (not_lt.mp hnlt)
            let ℓℤ : ℤ_[p] := numℤ * (hden_unit.unit⁻¹ : ℤ_[p]ˣ)
            refine ⟨ℓℤ, ?_, ?_⟩
            · have hden_ne : (denℤ : ℚ_[p]) ≠ 0 := by
                simpa [PadicInt.coe_eq_zero] using hden_unit.ne_zero
              have hℓℤ_mul : (ℓℤ : ℚ_[p]) * (denℤ : ℚ_[p]) = (numℤ : ℚ_[p]) := by
                have h1 : ℓℤ * denℤ = numℤ := by simp [ℓℤ, mul_assoc]
                simpa [PadicInt.coe_mul] using congrArg (fun z : ℤ_[p] ↦ (z : ℚ_[p])) h1
              have hℓ_mul : ℓ * (denℤ : ℚ_[p]) = (numℤ : ℚ_[p]) := by
                by_cases hx_eq_q : (x₁ : ℚ_[p]) = (x₂ : ℚ_[p])
                · have hy_ne_q : (y₁ : ℚ_[p]) ≠
                      (W ⁄ ℚ_[p]).toAffine.negY (x₂ : ℚ_[p]) (y₂ : ℚ_[p]) :=
                    fun hy ↦ hxy ⟨hx_eq_q, hy⟩
                  have hy_eq_q : (y₁ : ℚ_[p]) = (y₂ : ℚ_[p]) :=
                    WeierstrassCurve.Affine.Y_eq_of_Y_ne h₁.left h₂.left hx_eq_q hy_ne_q
                  dsimp [ℓ]
                  rw [WeierstrassCurve.Affine.slope_of_Y_ne hx_eq_q hy_ne_q]
                  have hden_eq : (denℤ : ℚ_[p]) = (y₁ : ℚ_[p]) -
                      (W ⁄ ℚ_[p]).toAffine.negY (x₁ : ℚ_[p]) (y₁ : ℚ_[p]) := by
                    push_cast [denℤ]
                    simp [hx_eq_q, hy_eq_q, WeierstrassCurve.baseChange, WeierstrassCurve.map]
                  have hnum_eq : (numℤ : ℚ_[p]) = 3 * (x₁ : ℚ_[p]) ^ 2 +
                      2 * (W ⁄ ℚ_[p]).a₂ * (x₁ : ℚ_[p]) +
                      (W ⁄ ℚ_[p]).a₄ - (W ⁄ ℚ_[p]).a₁ * (y₁ : ℚ_[p]) := by
                    push_cast [numℤ]
                    rw [hx_eq_q]
                    simp [WeierstrassCurve.baseChange, WeierstrassCurve.map]
                    ring
                  rw [← hden_eq, ← hnum_eq, div_mul_cancel₀ _ hden_ne]
                · dsimp [ℓ]
                  rw [WeierstrassCurve.Affine.slope_of_X_ne hx_eq_q, div_mul_eq_mul_div,
                    div_eq_iff (sub_ne_zero.mpr hx_eq_q)]
                  have hch := padic_chord_eq W h₁.left h₂.left
                  have hch' : ((y₁ : ℚ_[p]) - (y₂ : ℚ_[p])) *
                      ((y₁ : ℚ_[p]) - (-(y₂ : ℚ_[p]) -
                        (W.a₁ : ℚ_[p]) * (x₂ : ℚ_[p]) - (W.a₃ : ℚ_[p]))) =
                      ((x₁ : ℚ_[p]) - (x₂ : ℚ_[p])) *
                        ((x₁ : ℚ_[p]) ^ 2 + (x₁ : ℚ_[p]) * (x₂ : ℚ_[p]) +
                          (x₂ : ℚ_[p]) ^ 2 +
                          (W.a₂ : ℚ_[p]) * ((x₁ : ℚ_[p]) + (x₂ : ℚ_[p])) +
                          (W.a₄ : ℚ_[p]) -
                          (W.a₁ : ℚ_[p]) * (y₁ : ℚ_[p])) := hch
                  dsimp only [numℤ, denℤ, WeierstrassCurve.Affine.negY,
                    WeierstrassCurve.toAffine]
                  push_cast
                  linear_combination hch'
              exact mul_right_cancel₀ hden_ne (hℓℤ_mul.trans hℓ_mul.symm)
            · have hℓℤ_mul :
                  PadicInt.toZMod ℓℤ * PadicInt.toZMod denℤ = PadicInt.toZMod numℤ := by
                have h1 : ℓℤ * denℤ = numℤ := by simp [ℓℤ, mul_assoc]
                simpa [map_mul] using congrArg PadicInt.toZMod h1
              have hden_match : y₁' - (W.map PadicInt.toZMod).toAffine.negY x₁' y₁' =
                  y₁' - (W.map PadicInt.toZMod).toAffine.negY x₂' y₂' := by
                rw [hx_mod, hy_eq_mod]
              have hden_match_ne :
                  y₁' - (W.map PadicInt.toZMod).toAffine.negY x₁' y₁' ≠ 0 := by
                rw [hden_match, ← hden_zmod]
                exact hden_zmod_ne
              rw [WeierstrassCurve.Affine.slope_of_Y_ne hx_mod hy_mod_ne, eq_div_iff hden_match_ne]
              rw [hden_zmod] at hℓℤ_mul
              have hnum_zmod : PadicInt.toZMod numℤ = 3 * x₁' ^ 2 +
                  2 * (W.map PadicInt.toZMod).a₂ * x₁' + (W.map PadicInt.toZMod).a₄ -
                  (W.map PadicInt.toZMod).a₁ * y₁' := by
                simp [numℤ, x₁', x₂', y₁', ← hx_mod, WeierstrassCurve.map]
                ring
              rw [hden_match, ← hnum_zmod]
              exact hℓℤ_mul
          · have hx_ne_q : (x₁ : ℚ_[p]) ≠ (x₂ : ℚ_[p]) :=
              fun heq ↦ hx_mod (congrArg PadicInt.toZMod (Subtype.coe_injective heq))
            have hdx_one : ‖(x₁ : ℚ_[p]) - (x₂ : ℚ_[p])‖ = 1 := by
              have hle : ‖(x₁ : ℚ_[p]) - (x₂ : ℚ_[p])‖ ≤ 1 := by
                simpa using (x₁ - x₂).2
              have hnlt : ¬‖(x₁ : ℚ_[p]) - (x₂ : ℚ_[p])‖ < 1 := by
                rw [← toZMod_eq_iff_norm_sub_lt_one]
                exact hx_mod
              exact le_antisymm hle (not_lt.mp hnlt)
            have hℓ_le : ‖ℓ‖ ≤ 1 := by
              dsimp [ℓ]
              rw [WeierstrassCurve.Affine.slope_of_X_ne hx_ne_q, norm_div, hdx_one, div_one]
              simpa using (y₁ - y₂).2
            let ℓℤ : ℤ_[p] := ⟨ℓ, hℓ_le⟩
            refine ⟨ℓℤ, rfl, ?_⟩
            have hℓ_mul : ℓℤ * (x₁ - x₂) = y₁ - y₂ := by
              apply Subtype.coe_injective
              push_cast [ℓℤ]
              change ℓ * ((x₁ : ℚ_[p]) - (x₂ : ℚ_[p])) =
                (y₁ : ℚ_[p]) - (y₂ : ℚ_[p])
              simp only [ℓ, WeierstrassCurve.Affine.slope_of_X_ne hx_ne_q]
              exact div_mul_cancel₀ _ (sub_ne_zero.mpr hx_ne_q)
            have hm := congrArg PadicInt.toZMod hℓ_mul
            rw [map_mul, map_sub, map_sub] at hm
            rw [WeierstrassCurve.Affine.slope_of_X_ne hx_mod, eq_div_iff (sub_ne_zero.mpr hx_mod)]
            exact hm
        obtain ⟨ℓℤ, hℓ_coe, hℓ_zmod⟩ := hℓ_bound
        let x₃ℤ : ℤ_[p] := W.toAffine.addX x₁ x₂ ℓℤ
        let y₃ℤ : ℤ_[p] := W.toAffine.addY x₁ x₂ y₁ ℓℤ
        have hx₃_coe : (x₃ℤ : ℚ_[p]) =
            (W ⁄ ℚ_[p]).toAffine.addX (x₁ : ℚ_[p]) (x₂ : ℚ_[p]) ℓ := by
          push_cast [x₃ℤ, WeierstrassCurve.Affine.addX]
          simp [hℓ_coe, WeierstrassCurve.baseChange, WeierstrassCurve.map]
        have hy₃_coe : (y₃ℤ : ℚ_[p]) =
            (W ⁄ ℚ_[p]).toAffine.addY
              (x₁ : ℚ_[p]) (x₂ : ℚ_[p]) (y₁ : ℚ_[p]) ℓ := by
          push_cast [y₃ℤ, WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY,
            WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.addX]
          simp [hℓ_coe, WeierstrassCurve.baseChange, WeierstrassCurve.map]
        have hx₃_mod : PadicInt.toZMod x₃ℤ =
            (W.map PadicInt.toZMod).toAffine.addX x₁' x₂'
              ((W.map PadicInt.toZMod).toAffine.slope x₁' x₂' y₁' y₂') := by
          simp [x₃ℤ, WeierstrassCurve.Affine.addX, hℓ_zmod, x₁', x₂',
            WeierstrassCurve.map]
        have hy₃_mod : PadicInt.toZMod y₃ℤ =
            (W.map PadicInt.toZMod).toAffine.addY x₁' x₂' y₁'
              ((W.map PadicInt.toZMod).toAffine.slope x₁' x₂' y₁' y₂') := by
          simp [y₃ℤ, WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY,
            WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.addX, hℓ_zmod,
            x₁', x₂', y₁', WeierstrassCurve.map]
        have hns₃ :
            (W ⁄ ℚ_[p]).toAffine.Nonsingular (x₃ℤ : ℚ_[p]) (y₃ℤ : ℚ_[p]) := by
          rw [hx₃_coe, hy₃_coe]
          exact WeierstrassCurve.Affine.nonsingular_add h₁ h₂ hxy
        have hpt_eq : WeierstrassCurve.Affine.Point.some _ _
            (WeierstrassCurve.Affine.nonsingular_add h₁ h₂ hxy) =
            .some (x₃ℤ : ℚ_[p]) (y₃ℤ : ℚ_[p]) hns₃ := by
          congr 1 <;> [exact hx₃_coe.symm; exact hy₃_coe.symm]
        rw [hpt_eq, padicReductionFun_some_integral,
          WeierstrassCurve.Affine.Point.add_some hred_inv]
        have hsome : ∀ {x y x' y' : ZMod p}
            {hx : (W.map PadicInt.toZMod).toAffine.Nonsingular x y}
            {hx' : (W.map PadicInt.toZMod).toAffine.Nonsingular x' y'},
            x = x' → y = y' →
            (WeierstrassCurve.Affine.Point.some x y hx : (W.map PadicInt.toZMod).toAffine.Point) =
              .some x' y' hx' := by
          rintro x y x' y' hx hx' rfl rfl
          rfl
        exact hsome hx₃_mod hy₃_mod

/-- **Reduction modulo `p`** for a good-reduction curve `W : WeierstrassCurve ℤ_[p]`:
the group homomorphism `red_p : (W ⁄ ℚ_[p]).toAffine.Point →+ (W.map PadicInt.toZMod).toAffine.Point`. -/
noncomputable def padicReductionHom (W : WeierstrassCurve ℤ_[p])
    [(W.map PadicInt.toZMod).IsElliptic] :
    (W ⁄ ℚ_[p]).toAffine.Point →+ (W.map PadicInt.toZMod).toAffine.Point where
  toFun := padicReductionFun W
  map_zero' := by
    have : (W ⁄ ℚ_[p]).IsElliptic := isElliptic_padic_of_isElliptic_map_toZMod W
    exact padicReductionFun_of_mem (zero_mem _)
  map_add' := padicReductionFun_add W

private lemma hensel_lift_toZMod (F : Polynomial ℤ_[p]) {r₁ : ℤ_[p]}
    (hF : PadicInt.toZMod (F.aeval r₁) = 0)
    (hd : PadicInt.toZMod (F.derivative.aeval r₁) ≠ 0) :
    ∃ r : ℤ_[p], F.eval r = 0 ∧ PadicInt.toZMod r = PadicInt.toZMod r₁ := by
  have hderiv_norm : ‖F.derivative.aeval r₁‖ = 1 := by
    rw [PadicInt.norm_def]; exact norm_eq_one_of_toZMod_ne_zero hd
  have hnorm : ‖F.aeval r₁‖ < ‖F.derivative.aeval r₁‖ ^ 2 := by
    rw [hderiv_norm, one_pow, PadicInt.norm_def, norm_coe_lt_one_iff_toZMod_eq_zero]; exact hF
  obtain ⟨r, hrF, hr_dist, _⟩ := hensels_lemma hnorm
  refine ⟨r, hrF, (toZMod_eq_iff_norm_sub_lt_one r r₁).mpr ?_⟩
  rw [← PadicInt.coe_sub, ← PadicInt.norm_def]
  have hderiv_norm' : ‖Polynomial.eval r₁ F.derivative‖ = 1 := hderiv_norm
  simpa [hderiv_norm'] using hr_dist

/-- `padicReductionHom` is surjective (by Hensel's lemma on `ℤ_[p]`). -/
theorem padicReductionHom_surjective (W : WeierstrassCurve ℤ_[p])
    [(W.map PadicInt.toZMod).IsElliptic] :
    Function.Surjective (padicReductionHom W) := by
  have : (W ⁄ ℚ_[p]).IsElliptic := isElliptic_padic_of_isElliptic_map_toZMod W
  rintro (rfl | ⟨x₀, y₀, hns⟩)
  · exact ⟨0, map_zero _⟩
  · obtain ⟨x₁, hx₁⟩ := ZMod.ringHom_surjective PadicInt.toZMod x₀
    obtain ⟨y₁, hy₁⟩ := ZMod.ringHom_surjective PadicInt.toZMod y₀
    have hweier_mod : PadicInt.toZMod (y₁ ^ 2 + (W.a₁ * x₁ + W.a₃) * y₁ -
        (x₁ ^ 3 + W.a₂ * x₁ ^ 2 + W.a₄ * x₁ + W.a₆)) = 0 := by
      have heq₀ := (WeierstrassCurve.Affine.equation_iff _ _).mp hns.left
      simp only [WeierstrassCurve.map, map_sub, map_add, map_mul, map_pow, hx₁, hy₁] at heq₀ ⊢
      linear_combination heq₀
    have hlift : ∀ {x y : ℤ_[p]}, y ^ 2 + (W.a₁ * x + W.a₃) * y - (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆) = 0 →
        PadicInt.toZMod x = x₀ → PadicInt.toZMod y = y₀ →
        ∃ P, padicReductionHom W P = .some x₀ y₀ hns := fun {x y} heq hx hy ↦ by
      have hns_q : (W ⁄ ℚ_[p]).toAffine.Nonsingular (x : ℚ_[p]) (y : ℚ_[p]) :=
        WeierstrassCurve.Affine.equation_iff_nonsingular.mp ((baseChange_equation_iff W x y).mpr
          ((WeierstrassCurve.Affine.equation_iff _ _).mpr (by linear_combination heq)))
      refine ⟨.some (x : ℚ_[p]) (y : ℚ_[p]) hns_q, ?_⟩
      change padicReductionFun W (.some (x : ℚ_[p]) (y : ℚ_[p]) hns_q) = .some x₀ y₀ hns
      rw [padicReductionFun_some_integral]; simp_rw [hx, hy]
    rcases hns.2 with hpx | hpy
    · let F : Polynomial ℤ_[p] := Polynomial.X ^ 3 + Polynomial.C W.a₂ * Polynomial.X ^ 2 +
        Polynomial.C (W.a₄ - W.a₁ * y₁) * Polynomial.X + Polynomial.C (W.a₆ - y₁ ^ 2 - W.a₃ * y₁)
      have hF_mod : PadicInt.toZMod (F.aeval x₁) = 0 := by
        rw [show F.aeval x₁ = -(y₁ ^ 2 + (W.a₁ * x₁ + W.a₃) * y₁ - (x₁ ^ 3 + W.a₂ * x₁ ^ 2 + W.a₄ * x₁ + W.a₆)) by
          simp [F, Polynomial.aeval_def]; ring, map_neg, hweier_mod, neg_zero]
      have hd_ne : PadicInt.toZMod (F.derivative.aeval x₁) ≠ 0 := by
        rw [show PadicInt.toZMod (F.derivative.aeval x₁) = -(W.map PadicInt.toZMod).toAffine.polynomialX.evalEval x₀ y₀ by
          rw [WeierstrassCurve.Affine.evalEval_polynomialX]
          simp [F, Polynomial.aeval_def, Polynomial.derivative_pow, hx₁, hy₁, WeierstrassCurve.map, map_ofNat]; ring]
        exact neg_ne_zero.mpr hpx
      obtain ⟨x, hxF, hx_mod⟩ := hensel_lift_toZMod F hF_mod hd_ne
      have hxF' : x ^ 3 + W.a₂ * x ^ 2 + (W.a₄ - W.a₁ * y₁) * x + (W.a₆ - y₁ ^ 2 - W.a₃ * y₁) = 0 := by
        simpa [F] using hxF
      exact hlift (by linear_combination -hxF') (hx_mod.trans hx₁) hy₁
    · let F : Polynomial ℤ_[p] := Polynomial.X ^ 2 + Polynomial.C (W.a₁ * x₁ + W.a₃) * Polynomial.X -
        Polynomial.C (x₁ ^ 3 + W.a₂ * x₁ ^ 2 + W.a₄ * x₁ + W.a₆)
      have hF_mod : PadicInt.toZMod (F.aeval y₁) = 0 := by
        rw [show F.aeval y₁ = y₁ ^ 2 + (W.a₁ * x₁ + W.a₃) * y₁ - (x₁ ^ 3 + W.a₂ * x₁ ^ 2 + W.a₄ * x₁ + W.a₆) by
          simp [F, Polynomial.aeval_def]]
        exact hweier_mod
      have hd_ne : PadicInt.toZMod (F.derivative.aeval y₁) ≠ 0 := by
        rw [show PadicInt.toZMod (F.derivative.aeval y₁) = (W.map PadicInt.toZMod).toAffine.polynomialY.evalEval x₀ y₀ by
          rw [WeierstrassCurve.Affine.evalEval_polynomialY]
          simp [F, Polynomial.aeval_def, Polynomial.derivative_pow, hx₁, hy₁, WeierstrassCurve.map, map_ofNat]; ring]
        exact hpy
      obtain ⟨y, hyF, hy_mod⟩ := hensel_lift_toZMod F hF_mod hd_ne
      exact hlift (by simpa [F] using hyF) hx₁ (hy_mod.trans hy₁)

/-- The kernel of `padicReductionHom` consists of `0` and points with `1 < ‖xCoord‖`. -/
theorem padicReductionHom_eq_zero_iff (W : WeierstrassCurve ℤ_[p])
    [(W.map PadicInt.toZMod).IsElliptic] (P : (W ⁄ ℚ_[p]).toAffine.Point) :
    padicReductionHom W P = 0 ↔ P = 0 ∨ 1 < ‖P.xCoord‖ := by
  have : (W ⁄ ℚ_[p]).IsElliptic := isElliptic_padic_of_isElliptic_map_toZMod W
  rw [← mem_levelOne_iff_norm W P]
  change padicReductionFun W P = 0 ↔ _
  by_cases hP : P ∈ formalGroupLevel W 1 Nat.one_pos
  · simp [padicReductionFun_of_mem hP, hP]
  · simp only [hP, iff_false]
    obtain ⟨x, y, h, rfl⟩ := exists_integral_of_notMem_levelOne W hP
    rw [padicReductionFun_some_integral]
    simp

/-- The kernel of reduction `E¹(ℚ_p) = ker red_p` for an integral good-reduction curve `W`. -/
noncomputable def kerReductionPadic (W : WeierstrassCurve ℤ_[p])
    [(W.map PadicInt.toZMod).IsElliptic] : AddSubgroup (W ⁄ ℚ_[p]).toAffine.Point :=
  (padicReductionHom W).ker

@[simp]
theorem mem_kerReductionPadic_iff (W : WeierstrassCurve ℤ_[p])
    [(W.map PadicInt.toZMod).IsElliptic] (P : (W ⁄ ℚ_[p]).toAffine.Point) :
    P ∈ kerReductionPadic W ↔ P = 0 ∨ 1 < ‖P.xCoord‖ :=
  padicReductionHom_eq_zero_iff W P

/-- At level `k = 1` with good reduction, `formalGroupLevel W 1 = kerReductionPadic W`. -/
theorem formalGroupLevel_one_eq_kerReductionPadic (W : WeierstrassCurve ℤ_[p])
    [(W.map PadicInt.toZMod).IsElliptic] :
    have : (W ⁄ ℚ_[p]).IsElliptic := isElliptic_padic_of_isElliptic_map_toZMod W
    formalGroupLevel W 1 Nat.one_pos = kerReductionPadic W := by
  have : (W ⁄ ℚ_[p]).IsElliptic := isElliptic_padic_of_isElliptic_map_toZMod W
  ext P
  rw [mem_levelOne_iff_norm, mem_kerReductionPadic_iff]

/-- The kernel of reduction `E¹(ℚ_p)` is open in `(W ⁄ ℚ_[p])(ℚ_p)`. -/
theorem isOpen_kerReductionPadic (W : WeierstrassCurve ℤ_[p])
    [(W.map PadicInt.toZMod).IsElliptic] :
    IsOpen (kerReductionPadic W : Set (W ⁄ ℚ_[p]).toAffine.Point) := by
  have : (W ⁄ ℚ_[p]).IsElliptic := isElliptic_padic_of_isElliptic_map_toZMod W
  rw [← formalGroupLevel_one_eq_kerReductionPadic W]
  exact isOpen_formalGroupLevel W 1 Nat.one_pos

/-- The kernel of reduction `E¹(ℚ_p)` is closed in `(W ⁄ ℚ_[p])(ℚ_p)`. -/
theorem isClosed_kerReductionPadic (W : WeierstrassCurve ℤ_[p])
    [(W.map PadicInt.toZMod).IsElliptic] :
    IsClosed (kerReductionPadic W : Set (W ⁄ ℚ_[p]).toAffine.Point) :=
  AddSubgroup.isClosed_of_isOpen _ (isOpen_kerReductionPadic W)

/-- The kernel of reduction `E¹(ℚ_p)` is compact. -/
theorem isCompact_kerReductionPadic (W : WeierstrassCurve ℤ_[p])
    [(W.map PadicInt.toZMod).IsElliptic] :
    IsCompact (kerReductionPadic W : Set (W ⁄ ℚ_[p]).toAffine.Point) := by
  have : (W ⁄ ℚ_[p]).IsElliptic := isElliptic_padic_of_isElliptic_map_toZMod W
  exact (isClosed_kerReductionPadic W).isCompact

instance instCompactSpaceKerReductionPadic (W : WeierstrassCurve ℤ_[p])
    [(W.map PadicInt.toZMod).IsElliptic] : CompactSpace (kerReductionPadic W) :=
  isCompact_iff_compactSpace.mp (isCompact_kerReductionPadic W)

noncomputable instance instTopologicalSpaceZModPoint (W : WeierstrassCurve (ZMod p)) :
    TopologicalSpace W.toAffine.Point := ⊥

instance instDiscreteTopologyZModPoint (W : WeierstrassCurve (ZMod p)) :
    DiscreteTopology W.toAffine.Point := ⟨rfl⟩

/-- `padicReductionHom W` is continuous (in fact locally constant). -/
@[continuity, fun_prop]
theorem continuous_padicReductionHom (W : WeierstrassCurve ℤ_[p])
    [(W.map PadicInt.toZMod).IsElliptic] :
    Continuous (padicReductionHom W) := by
  rw [continuous_def]
  intro S _
  have heq : padicReductionHom W ⁻¹' S =
      ⋃ P ∈ padicReductionHom W ⁻¹' S,
        ((P + ·) '' (kerReductionPadic W : Set (W ⁄ ℚ_[p]).toAffine.Point)) := by
    ext Q
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_image, SetLike.mem_coe,
      mem_kerReductionPadic_iff]
    constructor
    · intro hQ
      refine ⟨Q, hQ, 0, ?_, add_zero Q⟩
      left; rfl
    · rintro ⟨P, hP, K, hK, rfl⟩
      have hK' : padicReductionHom W K = 0 := (mem_kerReductionPadic_iff W K).mpr hK
      simpa [map_add, hK'] using hP
  rw [heq]
  refine isOpen_iUnion fun P ↦ isOpen_iUnion fun _ ↦ ?_
  exact (Homeomorph.addLeft P).isOpenMap _ (isOpen_kerReductionPadic W)

/-! ### Formal Logarithm & Exponential Isomorphism on `I_k` when `1 < (p - 1) * k` -/

section FormalLogIso

private lemma padic_norm_algebraMap_le_one (a : ℤ_[p]) : ‖(algebraMap ℤ_[p] ℚ_[p] a)‖ ≤ 1 :=
  a.2

private lemma mul_padicValNat_le_sub_one {m : ℕ} (hm : 1 ≤ m) :
    (p - 1) * padicValNat p m ≤ m - 1 := by
  let v := padicValNat p m
  by_cases hv0 : v = 0
  · simp [v, hv0]
  · have hnp : p ^ v ≤ m :=
      Nat.le_of_dvd (by omega) (by rw [show v = padicValNat p m from rfl, Nat.padicValNat_def]; exact pow_multiplicity_dvd p m)
    have hbern : 1 + v * (p - 1) ≤ p ^ v := by
      have hp1 : 1 ≤ p := hp.out.one_le
      clear hv0 hnp
      induction v with
      | zero => simp
      | succ k ih =>
        calc 1 + (k + 1) * (p - 1) = (1 + k * (p - 1)) + (p - 1) := by ring
          _ ≤ p ^ k + (p - 1) := Nat.add_le_add_right ih _
          _ ≤ p ^ k + p ^ k * (p - 1) :=
            Nat.add_le_add_left (Nat.le_mul_of_pos_left (p - 1) (Nat.pow_pos hp.out.pos)) _
          _ = p ^ (k + 1) := by zify [hp1]; ring
    change (p - 1) * v ≤ m - 1
    rw [mul_comm] at hbern
    omega

/-- Invariant differential power series `ω(T) = F_X(0, T)⁻¹` over `ℤ_[p]`. -/
noncomputable def ωZ (W : WeierstrassCurve ℤ_[p]) : PowerSeries ℤ_[p] :=
  (WeierstrassCurve.formalGroup W).invariantDifferential

/-- Base change of the invariant differential series `ωZ W` to `PowerSeries ℚ_[p]`. -/
noncomputable def ωQ (W : WeierstrassCurve ℤ_[p]) : PowerSeries ℚ_[p] :=
  (ωZ W).map (algebraMap ℤ_[p] ℚ_[p])

/-- Formal group logarithm power series `log_W(T) ∈ ℚ_p⟦T⟧`. -/
noncomputable def evalLogSeries (W : WeierstrassCurve ℤ_[p]) : PowerSeries ℚ_[p] :=
  PowerSeries.mk fun n ↦ if n = 0 then 0 else PowerSeries.coeff (n - 1) (ωQ W) / (n : ℚ_[p])

private lemma evalLogSeries_eq_formalGroup_log (W : WeierstrassCurve ℤ_[p]) :
    evalLogSeries W = ((WeierstrassCurve.formalGroup W).map (algebraMap ℤ_[p] ℚ_[p])).log := by
  set F := (WeierstrassCurve.formalGroup W).map (algebraMap ℤ_[p] ℚ_[p])
  have hd : PowerSeries.derivative (evalLogSeries W) = PowerSeries.derivative F.log := by
    rw [FormalGroup.derivative_log, ← FormalGroup.map_invariantDifferential]
    ext n
    simp only [ωQ, ωZ, evalLogSeries, PowerSeries.coeff_derivative, PowerSeries.coeff_mk,
      Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    have hn : ((n + 1 : ℕ) : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    push_cast at hn ⊢
    rw [div_mul_cancel₀ _ hn]
  ext n
  cases n with
  | zero =>
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, FormalGroup.constantCoeff_log]
    simp [evalLogSeries]
  | succ n =>
    have hn : ((n + 1 : ℕ) : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    push_cast at hn
    have hcn := congrArg (PowerSeries.coeff n) hd
    simp only [PowerSeries.coeff_derivative] at hcn
    exact mul_right_cancel₀ hn hcn

@[simp]
lemma coeff_zero_evalLogSeries (W : WeierstrassCurve ℤ_[p]) :
    PowerSeries.coeff 0 (evalLogSeries W) = 0 := by
  simp [evalLogSeries]

@[simp]
lemma constantCoeff_evalLogSeries (W : WeierstrassCurve ℤ_[p]) :
    PowerSeries.constantCoeff (evalLogSeries W) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]; exact coeff_zero_evalLogSeries W

@[simp]
lemma coeff_one_evalLogSeries (W : WeierstrassCurve ℤ_[p]) :
    PowerSeries.coeff 1 (evalLogSeries W) = 1 := by
  rw [evalLogSeries_eq_formalGroup_log W, FormalGroup.coeff_one_log]

/-- Formal group exponential power series `exp_W(T) ∈ ℚ_p⟦T⟧` (reversion of `evalLogSeries W`). -/
noncomputable def evalExpSeries (W : WeierstrassCurve ℤ_[p]) : PowerSeries ℚ_[p] :=
  ((WeierstrassCurve.formalGroup W).map (algebraMap ℤ_[p] ℚ_[p])).exp

private lemma coeff_evalLogSeries_bound (W : WeierstrassCurve ℤ_[p]) {n : ℕ} (hn : n ≠ 0) :
    ‖PowerSeries.coeff n (evalLogSeries W)‖ ≤ (p : ℝ) ^ (padicValNat p n : ℤ) := by
  rw [evalLogSeries_eq_formalGroup_log W]
  refine (FormalGroup.norm_coeff_log_le_inv_norm_natCast _ _ padic_norm_algebraMap_le_one n).trans ?_
  rw [norm_inv, Padic.norm_natCast_eq_zpow hn, zpow_neg, inv_inv]

private lemma coeff_evalExpSeries_bound (W : WeierstrassCurve ℤ_[p]) (n : ℕ) :
    ‖PowerSeries.coeff n (evalExpSeries W)‖ ≤ (p : ℝ) ^ (padicValNat p n.factorial : ℤ) := by
  obtain ⟨a, ha⟩ := (WeierstrassCurve.formalGroup W).factorial_mul_coeff_exp_mem_range
    (algebraMap ℤ_[p] ℚ_[p]) n
  have hnorm : ‖((n.factorial : ℕ) : ℚ_[p]) * PowerSeries.coeff n (evalExpSeries W)‖ ≤ 1 := by
    rw [evalExpSeries, ← ha]; exact a.2
  rw [norm_mul, padic_norm_natCast_eq_zpow (Nat.factorial_ne_zero n)] at hnorm
  have hp_pos : (0 : ℝ) < (p : ℝ) ^ (-(padicValNat p n.factorial : ℤ)) :=
    zpow_pos (by exact_mod_cast hp.out.pos) _
  exact ((le_div_iff₀' hp_pos).mpr hnorm).trans_eq (by rw [one_div, zpow_neg, inv_inv])

private lemma coeff_rpow_of_zpow_bound {v n : ℕ} (hn : 1 ≤ n) (hv : (p - 1) * v ≤ n - 1)
    {c : ℝ} (hc : c ≤ (p : ℝ) ^ (v : ℤ)) :
    c ≤ (p : ℝ) ^ (((n : ℝ) - 1) / ((p : ℝ) - 1)) := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.out.one_lt.le
  have hpm1 : (0 : ℝ) < (p : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast hp.out.one_lt)
  refine hc.trans ?_
  rw [← Real.rpow_intCast, Int.cast_natCast]
  refine Real.rpow_le_rpow_of_exponent_le hp1 ((le_div_iff₀ hpm1).mpr ?_)
  have := (Nat.cast_le (α := ℝ)).mpr hv
  rw [Nat.cast_mul, Nat.cast_sub hp.out.one_le, Nat.cast_sub hn, Nat.cast_one] at this
  linarith

private lemma coeff_evalLogSeries_rpow_bound (W : WeierstrassCurve ℤ_[p]) {n : ℕ} (hn : 1 ≤ n) :
    ‖PowerSeries.coeff n (evalLogSeries W)‖ ≤ (p : ℝ) ^ (((n : ℝ) - 1) / ((p : ℝ) - 1)) :=
  coeff_rpow_of_zpow_bound hn (mul_padicValNat_le_sub_one hn) (coeff_evalLogSeries_bound W (by omega))

private lemma padicValNat_factorial_bound {m : ℕ} (hm : 1 ≤ m) :
    (p - 1) * padicValNat p m.factorial ≤ m - 1 := by
  rw [Nat.padicValNat_def, Nat.Prime.sub_one_mul_multiplicity_factorial hp.out]
  have hdig : 1 ≤ (p.digits m).sum := by
    by_contra h0
    have hzero : ∀ l : List ℕ, l.sum = 0 → ∀ d ∈ l, d = 0 := fun l ↦ by
      induction l with
      | nil => intro _ d hd; cases hd
      | cons a t ih =>
        simp only [List.sum_cons, Nat.add_eq_zero_iff, List.mem_cons]
        rintro ⟨ha, ht⟩ d (rfl | hd) <;> [exact ha; exact ih ht d hd]
    exact Nat.getLast_digit_ne_zero p (by omega : m ≠ 0)
      (hzero _ (by omega) _ (List.getLast_mem (Nat.digits_ne_nil_iff_ne_zero.mpr (by omega))))
  omega

private lemma coeff_evalExpSeries_rpow_bound (W : WeierstrassCurve ℤ_[p]) {n : ℕ} (hn : 1 ≤ n) :
    ‖PowerSeries.coeff n (evalExpSeries W)‖ ≤ (p : ℝ) ^ (((n : ℝ) - 1) / ((p : ℝ) - 1)) :=
  coeff_rpow_of_zpow_bound hn (padicValNat_factorial_bound hn) (coeff_evalExpSeries_bound W n)

/-- `p`-adic evaluation `∑' n, coeff n f * x ^ n` of `f : PowerSeries ℚ_[p]` at `x : ℚ_[p]`. -/
noncomputable def evalSeries (f : PowerSeries ℚ_[p]) (x : ℚ_[p]) : ℚ_[p] :=
  ∑' n : ℕ, PowerSeries.coeff n f * x ^ n

@[simp]
private lemma evalSeries_zero (f : PowerSeries ℚ_[p]) :
    evalSeries f 0 = PowerSeries.coeff 0 f := by
  simpa [evalSeries] using tsum_eq_single (f := fun n : ℕ ↦ PowerSeries.coeff n f * (0 : ℚ_[p]) ^ n)
    0 (fun n hn ↦ by simp [zero_pow hn])

private lemma evalSeries_add {f g : PowerSeries ℚ_[p]} {x : ℚ_[p]}
    (hf : Summable fun n ↦ PowerSeries.coeff n f * x ^ n)
    (hg : Summable fun n ↦ PowerSeries.coeff n g * x ^ n) :
    evalSeries (f + g) x = evalSeries f x + evalSeries g x := by
  simpa [evalSeries, map_add, add_mul] using hf.tsum_add hg

@[simp]
private lemma evalSeries_smul_X (c x : ℚ_[p]) :
    evalSeries (c • PowerSeries.X) x = c * x := by
  simp [evalSeries, PowerSeries.coeff_X]

private lemma summable_norm_evalLogSeries_mul_pow (W : WeierstrassCurve ℤ_[p]) {x : ℚ_[p]}
    (hx : ‖x‖ < 1) :
    Summable (fun n : ℕ ↦ ‖PowerSeries.coeff n (evalLogSeries W) * x ^ n‖) := by
  rw [evalLogSeries_eq_formalGroup_log W]
  simpa only [norm_mul, norm_pow] using
    FormalGroup.summable_norm_coeff_log_mul_pow _ _ padic_norm_algebraMap_le_one hx

private lemma summable_norm_evalExpSeries_mul_pow (W : WeierstrassCurve ℤ_[p]) {k : ℕ}
    (hk : 1 < (p - 1) * k) {u : ℚ_[p]} (hu : ‖u‖ ≤ (p : ℝ) ^ (-(k : ℤ))) :
    Summable (fun n : ℕ ↦ ‖PowerSeries.coeff n (evalExpSeries W) * u ^ n‖) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hpm1 : (0 : ℝ) < (p : ℝ) - 1 := sub_pos.mpr hp1
  have hu_lt : ‖u‖ < (p : ℝ) ^ (-((p : ℝ) - 1)⁻¹) := hu.trans_lt <| by
    rw [← Real.rpow_intCast, Int.cast_neg, Int.cast_natCast]
    refine Real.rpow_lt_rpow_of_exponent_lt hp1 (neg_lt_neg ((inv_lt_iff_one_lt_mul₀' hpm1).mpr ?_))
    have : (1 : ℝ) < ((p - 1 : ℕ) : ℝ) * (k : ℝ) := by exact_mod_cast hk
    rwa [Nat.cast_sub hp.out.one_le, Nat.cast_one] at this
  rw [evalExpSeries]
  simpa only [norm_mul, norm_pow] using
    FormalGroup.summable_norm_coeff_exp_mul_pow _ _ padic_norm_algebraMap_le_one hu_lt

private lemma coeff_pow_eq_zero_of_lt {R : Type*} [CommRing R] {g : PowerSeries R}
    (hg0 : PowerSeries.constantCoeff g = 0) :
    ∀ {n m : ℕ}, m < n → PowerSeries.coeff m (g ^ n) = 0
  | 0, _, hm => by omega
  | n + 1, m, hm => by
    rw [pow_succ, PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun ij hij ↦ ?_
    have hsum := Finset.mem_antidiagonal.mp hij
    rcases eq_or_ne ij.2 0 with h2 | h2
    · simp [h2, PowerSeries.coeff_zero_eq_constantCoeff_apply, hg0]
    · simp [coeff_pow_eq_zero_of_lt hg0 (by omega : ij.1 < n)]

private lemma coeff_pow_rpow_bound {g : PowerSeries ℚ_[p]}
    (hg0 : PowerSeries.constantCoeff g = 0)
    (hg : ∀ {k : ℕ}, 1 ≤ k → ‖PowerSeries.coeff k g‖ ≤ (p : ℝ) ^ (((k : ℝ) - 1) / ((p : ℝ) - 1))) :
    ∀ {n m : ℕ}, 1 ≤ n → n ≤ m →
      ‖PowerSeries.coeff m (g ^ n)‖ ≤ (p : ℝ) ^ (((m : ℝ) - (n : ℝ)) / ((p : ℝ) - 1))
  | 0, _, hn, _ => by omega
  | 1, m, _, hm => by simpa using hg hm
  | n + 2, m, _, hm => by
    rw [pow_succ, PowerSeries.coeff_mul]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun ij hij ↦ ?_
    have hsum := Finset.mem_antidiagonal.mp hij
    rw [norm_mul]
    rcases lt_or_ge ij.1 (n + 1) with h1 | h1
    · simp [coeff_pow_eq_zero_of_lt hg0 h1]; positivity
    · rcases eq_or_ne ij.2 0 with h2 | h2
      · simp [h2, PowerSeries.coeff_zero_eq_constantCoeff_apply, hg0]; positivity
      · refine (mul_le_mul (coeff_pow_rpow_bound hg0 hg (n := n + 1) (m := ij.1) (by omega) h1)
          (hg (Nat.pos_of_ne_zero h2)) (norm_nonneg _) (by positivity)).trans_eq ?_
        rw [← Real.rpow_add (by exact_mod_cast hp.out.pos)]
        congr 2
        have hsum_r : (ij.1 : ℝ) + (ij.2 : ℝ) = (m : ℝ) := by exact_mod_cast hsum
        push_cast; rw [← add_div, ← hsum_r]; ring

private lemma evalSeries_pow {g : PowerSeries ℚ_[p]} {x : ℚ_[p]}
    (hg_norm : Summable fun m : ℕ ↦ ‖PowerSeries.coeff m g * x ^ m‖) (n : ℕ) :
    Summable (fun m : ℕ ↦ ‖PowerSeries.coeff m (g ^ n) * x ^ m‖) ∧
      evalSeries (g ^ n) x = (evalSeries g x) ^ n := by
  induction n with
  | zero =>
    refine ⟨(summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun m ↦ ?_, ?_⟩
    · rcases eq_or_ne m 0 with rfl | hm <;> simp [PowerSeries.coeff_one, *]
    · simp [evalSeries, PowerSeries.coeff_one]
  | succ n ih =>
    let f₁ : ℕ → ℚ_[p] := fun k ↦ PowerSeries.coeff k (g ^ n) * x ^ k
    let f₂ : ℕ → ℚ_[p] := fun k ↦ PowerSeries.coeff k g * x ^ k
    have hconv : ∀ m : ℕ, PowerSeries.coeff m (g ^ (n + 1)) * x ^ m =
        ∑ k ∈ Finset.range (m + 1), f₁ k * f₂ (m - k) := fun m ↦ by
      rw [pow_succ, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b ↦ PowerSeries.coeff a (g ^ n) * PowerSeries.coeff b g), Finset.sum_mul]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      calc PowerSeries.coeff k (g ^ n) * PowerSeries.coeff (m - k) g * x ^ m
          = PowerSeries.coeff k (g ^ n) * PowerSeries.coeff (m - k) g * (x ^ k * x ^ (m - k)) := by
            rw [← pow_add, Nat.add_sub_cancel' hkm]
        _ = f₁ k * f₂ (m - k) := by dsimp [f₁, f₂]; ring
    refine ⟨by simp_rw [hconv]; exact summable_norm_sum_mul_range_of_summable_norm ih.1 hg_norm, ?_⟩
    conv_rhs => rw [pow_succ, ← ih.2]
    change ∑' m, PowerSeries.coeff m (g ^ (n + 1)) * x ^ m = (∑' k, f₁ k) * ∑' k, f₂ k
    rw [tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm ih.1 hg_norm]
    refine tsum_congr fun m ↦ hconv m

private lemma evalSeries_subst_of_summable_norm {f g : PowerSeries ℚ_[p]} {x : ℚ_[p]}
    (hg0 : PowerSeries.constantCoeff g = 0)
    (hg_norm : Summable fun m : ℕ ↦ ‖PowerSeries.coeff m g * x ^ m‖)
    (hfg : Summable fun d : ℕ × ℕ ↦ ‖PowerSeries.coeff d.1 f * PowerSeries.coeff d.2 (g ^ d.1) * x ^ d.2‖) :
    evalSeries f (evalSeries g x) = evalSeries (f.subst g) x := by
  let F : ℕ × ℕ → ℚ_[p] := fun d ↦ PowerSeries.coeff d.1 f * PowerSeries.coeff d.2 (g ^ d.1) * x ^ d.2
  have hF_sum : Summable F := hfg.of_norm
  have hlhs : evalSeries f (evalSeries g x) = ∑' d : ℕ × ℕ, F d := by
    rw [hF_sum.tsum_prod' fun n ↦ by
      simpa only [F, mul_assoc] using (evalSeries_pow hg_norm n).1.of_norm.mul_left (PowerSeries.coeff n f)]
    refine tsum_congr fun n ↦ ?_
    rw [← (evalSeries_pow hg_norm n).2]
    change PowerSeries.coeff n f * (∑' m : ℕ, PowerSeries.coeff m (g ^ n) * x ^ m) = ∑' m : ℕ, F (n, m)
    rw [← ((evalSeries_pow hg_norm n).1.of_norm).tsum_mul_left]
    exact tsum_congr fun m ↦ by dsimp [F]; ring
  have hswap : ∑' d : ℕ × ℕ, F d = ∑' m : ℕ, ∑' n : ℕ, F (n, m) := by
    rw [← Equiv.tsum_eq (Equiv.prodComm ℕ ℕ)]
    exact ((Equiv.prodComm ℕ ℕ).summable_iff.mpr hF_sum).tsum_prod' fun m ↦
      hF_sum.comp_injective fun _ _ h ↦ (Prod.mk.inj h).1
  rw [hlhs, hswap]
  refine tsum_congr fun m ↦ ?_
  have hg_sub : PowerSeries.HasSubst g := PowerSeries.HasSubst.of_constantCoeff_zero' hg0
  rw [PowerSeries.coeff_subst' hg_sub, finsum_eq_sum_of_support_subset _ (s := Finset.range (m + 1)) (fun n hn ↦ by
    simp only [Function.mem_support, ne_eq, Finset.coe_range, Set.mem_Iio] at hn ⊢
    by_contra hge
    simp [coeff_pow_eq_zero_of_lt hg0 (by omega : m < n)] at hn),
    tsum_eq_sum (s := Finset.range (m + 1)) fun n hn ↦ by
      simp only [Finset.mem_range, not_lt] at hn
      simp [F, coeff_pow_eq_zero_of_lt hg0 (by omega : m < n)]]
  simp [F, smul_eq_mul, Finset.sum_mul]

private lemma norm_evalSeries_sub_self_le {S : PowerSeries ℚ_[p]}
    (hS0 : PowerSeries.coeff 0 S = 0) (hS1 : PowerSeries.coeff 1 S = 1)
    {k : ℕ} (_hk : 1 < (p - 1) * k) {x : ℚ_[p]} (_hx : ‖x‖ ≤ (p : ℝ) ^ (-(k : ℤ)))
    (hsum : Summable fun n ↦ PowerSeries.coeff n S * x ^ n)
    (hterm : ∀ n : ℕ, ‖PowerSeries.coeff (n + 2) S * x ^ (n + 2)‖ ≤ (p : ℝ)⁻¹ * ‖x‖) :
    ‖evalSeries S x‖ = ‖x‖ := by
  rcases eq_or_ne x 0 with rfl | hx0
  · simp [hS0]
  · have hsub : ‖evalSeries S x - x‖ ≤ (p : ℝ)⁻¹ * ‖x‖ := by
      have hsplit := hsum.sum_add_tsum_nat_add 2
      rw [Finset.sum_range_succ, Finset.sum_range_one, hS0, hS1] at hsplit
      have htsum : evalSeries S x - x = ∑' n : ℕ, PowerSeries.coeff (n + 2) S * x ^ (n + 2) := by
        change (∑' n, PowerSeries.coeff n S * x ^ n) - x = _; linear_combination -hsplit
      rw [htsum]
      exact norm_tsum_le_of_forall_norm_le ((summable_nat_add_iff 2).mpr hsum) (by positivity) hterm
    have hlt : ‖evalSeries S x - x‖ < ‖x‖ :=
      hsub.trans_lt (mul_lt_of_lt_one_left (norm_pos_iff.mpr hx0)
        (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)))
    have heq : evalSeries S x = (evalSeries S x - x) + x := by ring
    rw [heq, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne, max_eq_right hlt.le]

private lemma norm_sub_self_step_le {k m v : ℕ} (hk : 1 < (p - 1) * k) (hm : 2 ≤ m)
    (hv : (p - 1) * v ≤ m - 1) {x c : ℝ} (_hc_nn : 0 ≤ c) (hc : c ≤ (p : ℝ) ^ (v : ℤ))
    (hx_nn : 0 ≤ x) (hx : x ≤ (p : ℝ) ^ (-(k : ℤ))) :
    c * x ^ m ≤ (p : ℝ)⁻¹ * x := by
  have hk_pos : 1 ≤ k := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hk
  have hv_ineq : (v : ℤ) - ((m : ℤ) - 1) * k ≤ -1 := by
    by_cases hv0 : v = 0
    · simp only [hv0, Nat.cast_zero, zero_sub]
      nlinarith [(by exact_mod_cast hm : (2 : ℤ) ≤ m), (by exact_mod_cast hk_pos : (1 : ℤ) ≤ k)]
    · have hvk : v + 1 ≤ (m - 1) * k := calc v + 1 ≤ 2 * v := by omega
        _ ≤ ((p - 1) * k) * v := Nat.mul_le_mul_right v hk
        _ = ((p - 1) * v) * k := by ring
        _ ≤ (m - 1) * k := Nat.mul_le_mul_right k hv
      zify [show 1 ≤ m by omega] at hvk; linarith only [hvk]
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hpow : x ^ (m - 1) ≤ (p : ℝ) ^ (-(((m : ℤ) - 1) * k)) :=
    (pow_le_pow_left₀ hx_nn hx (m - 1)).trans_eq <| by
      rw [← zpow_natCast, ← zpow_mul]; congr 1; push_cast [show 1 ≤ m by omega]; ring
  calc c * x ^ m = c * (x ^ (m - 1) * x) := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    _ = c * x ^ (m - 1) * x := (mul_assoc _ _ _).symm
    _ ≤ (p : ℝ) ^ (v : ℤ) * (p : ℝ) ^ (-(((m : ℤ) - 1) * k)) * x :=
        mul_le_mul_of_nonneg_right (mul_le_mul hc hpow (by positivity) (by positivity)) hx_nn
    _ = (p : ℝ) ^ ((v : ℤ) - ((m : ℤ) - 1) * k) * x := by
        rw [← zpow_add₀ (zero_lt_one.trans hp1).ne']; congr 1
    _ ≤ (p : ℝ) ^ (-1 : ℤ) * x :=
        mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ hp1.le hv_ineq) hx_nn
    _ = (p : ℝ)⁻¹ * x := by rw [zpow_neg_one]

lemma norm_evalLogSeries_eq (W : WeierstrassCurve ℤ_[p]) {k : ℕ}
    (hk : 1 < (p - 1) * k) {x : ℚ_[p]} (hx : ‖x‖ ≤ (p : ℝ) ^ (-(k : ℤ))) :
    ‖evalSeries (evalLogSeries W) x‖ = ‖x‖ := by
  have hk_pos : 0 < k := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hk
  have hx1 : ‖x‖ < 1 := hx.trans_lt (zpow_lt_one_of_neg₀ (by exact_mod_cast hp.out.one_lt) (by lia))
  exact norm_evalSeries_sub_self_le (coeff_zero_evalLogSeries W) (coeff_one_evalLogSeries W) hk hx
    (summable_norm_evalLogSeries_mul_pow W hx1).of_norm fun n ↦ by
      rw [norm_mul, norm_pow]
      exact norm_sub_self_step_le hk (by omega) (mul_padicValNat_le_sub_one (by omega))
        (norm_nonneg _) (coeff_evalLogSeries_bound W (by omega)) (norm_nonneg _) hx

lemma norm_evalExpSeries_eq (W : WeierstrassCurve ℤ_[p]) {k : ℕ}
    (hk : 1 < (p - 1) * k) {u : ℚ_[p]} (hu : ‖u‖ ≤ (p : ℝ) ^ (-(k : ℤ))) :
    ‖evalSeries (evalExpSeries W) u‖ = ‖u‖ :=
  norm_evalSeries_sub_self_le (by simp [evalExpSeries]) (by simp [evalExpSeries]) hk hu
    (summable_norm_evalExpSeries_mul_pow W hk hu).of_norm fun n ↦ by
      rw [norm_mul, norm_pow]
      exact norm_sub_self_step_le hk (by omega) (padicValNat_factorial_bound (by omega))
        (norm_nonneg _) (coeff_evalExpSeries_bound W (n + 2)) (norm_nonneg _) hu

private lemma summable_prod_of_le_maj {f : ℕ × ℕ → ℝ} (hf0 : ∀ d, 0 ≤ f d)
    (hm0 : ∀ n m, m < n → f (n, m) = 0) {g : ℕ → ℝ}
    (hfg : ∀ n m, n ≤ m → f (n, m) ≤ g m) (hg : Summable fun m ↦ ((m + 1 : ℕ) : ℝ) * g m) :
    Summable f := by
  rw [← (Equiv.prodComm ℕ ℕ).summable_iff, summable_prod_of_nonneg]
  · refine ⟨fun m ↦ (summable_nat_add_iff (m + 1)).mp <|
        (summable_zero (α := ℝ)).congr fun n ↦ (hm0 _ m (by omega)).symm,
      hg.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ hf0 _) fun m ↦ ?_⟩
    dsimp only [Function.comp_apply, Equiv.prodComm_apply, Prod.swap_prod_mk]
    rw [tsum_eq_sum (s := Finset.range (m + 1)) fun n hn ↦
      hm0 n m (by simp only [Finset.mem_range, not_lt] at hn; omega)]
    calc (∑ n ∈ Finset.range (m + 1), f (n, m))
        ≤ ∑ _ ∈ Finset.range (m + 1), g m :=
          Finset.sum_le_sum fun n hn ↦ hfg n m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))
      _ = ((m + 1 : ℕ) : ℝ) * g m := by simp [nsmul_eq_mul]
  · intro d; exact hf0 ((Equiv.prodComm ℕ ℕ) d)

private lemma summable_norm_comp_rpow {f g : PowerSeries ℚ_[p]} {k : ℕ}
    (hk : 1 < (p - 1) * k)
    (hf0 : PowerSeries.coeff 0 f = 0)
    (hf : ∀ {n : ℕ}, 1 ≤ n → ‖PowerSeries.coeff n f‖ ≤ (p : ℝ) ^ (((n : ℝ) - 1) / ((p : ℝ) - 1)))
    (hg0 : PowerSeries.constantCoeff g = 0)
    (hg : ∀ {m : ℕ}, 1 ≤ m → ‖PowerSeries.coeff m g‖ ≤ (p : ℝ) ^ (((m : ℝ) - 1) / ((p : ℝ) - 1)))
    {x : ℚ_[p]} (hx : ‖x‖ ≤ (p : ℝ) ^ (-(k : ℤ))) :
    Summable fun d : ℕ × ℕ ↦ ‖PowerSeries.coeff d.1 f * PowerSeries.coeff d.2 (g ^ d.1) * x ^ d.2‖ := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hpm1 : (0 : ℝ) < (p : ℝ) - 1 := sub_pos.mpr hp1
  let q : ℝ := (p : ℝ) ^ (((p : ℝ) - 1)⁻¹ - (k : ℝ))
  have hexp_neg : ((p : ℝ) - 1)⁻¹ - (k : ℝ) < 0 := by
    rw [sub_neg, inv_lt_iff_one_lt_mul₀' hpm1]
    have hkr : (1 : ℝ) < ((p - 1 : ℕ) : ℝ) * (k : ℝ) := by exact_mod_cast hk
    rwa [Nat.cast_sub hp.out.one_le, Nat.cast_one] at hkr
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg hp1 hexp_neg
  have hmaj_m : Summable fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) * q ^ m := by
    have hqn : ‖q‖ < 1 := by rwa [Real.norm_of_nonneg (by positivity)]
    simpa [pow_one, add_mul] using
      (summable_pow_mul_geometric_of_norm_lt_one 1 hqn).add (summable_geometric_of_lt_one (by positivity) hq1)
  refine summable_prod_of_le_maj (fun _ ↦ norm_nonneg _)
    (fun n m hm ↦ by simp [coeff_pow_eq_zero_of_lt hg0 hm]) (fun n m hle ↦ ?_) hmaj_m
  by_cases hn0 : n = 0
  · subst hn0; rw [hf0, zero_mul, zero_mul, norm_zero]; positivity
  · rw [norm_mul, norm_mul, norm_pow]
    have hxpow : ‖x‖ ^ m ≤ (p : ℝ) ^ (-((k : ℝ) * (m : ℝ))) :=
      (pow_le_pow_left₀ (norm_nonneg _) hx m).trans_eq <| by
        rw [← zpow_natCast, ← zpow_mul, ← Real.rpow_intCast]; congr 1; push_cast; ring
    calc ‖PowerSeries.coeff n f‖ * ‖PowerSeries.coeff m (g ^ n)‖ * ‖x‖ ^ m
        ≤ (p : ℝ) ^ (((n : ℝ) - 1) / ((p : ℝ) - 1)) * (p : ℝ) ^ (((m : ℝ) - (n : ℝ)) / ((p : ℝ) - 1)) *
            (p : ℝ) ^ (-((k : ℝ) * (m : ℝ))) :=
          mul_le_mul (mul_le_mul (hf (Nat.pos_of_ne_zero hn0))
            (coeff_pow_rpow_bound hg0 hg (Nat.pos_of_ne_zero hn0) hle) (norm_nonneg _) (by positivity))
            hxpow (by positivity) (by positivity)
      _ = (p : ℝ) ^ ((((m : ℝ) - 1) * ((p : ℝ) - 1)⁻¹) - (k : ℝ) * (m : ℝ)) := by
          rw [← Real.rpow_add (zero_lt_one.trans hp1), ← Real.rpow_add (zero_lt_one.trans hp1)]
          congr 1; ring
      _ ≤ (p : ℝ) ^ (((m : ℝ) * ((p : ℝ) - 1)⁻¹) - (k : ℝ) * (m : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hp1.le (by have : (0 : ℝ) ≤ ((p : ℝ) - 1)⁻¹ := (inv_pos.mpr hpm1).le; nlinarith)
      _ = q ^ m := by
          dsimp [q]; rw [← Real.rpow_natCast, ← Real.rpow_mul (zero_lt_one.trans hp1).le]; congr 1; ring

private lemma evalExpSeries_evalLogSeries (W : WeierstrassCurve ℤ_[p]) {k : ℕ}
    (hk : 1 < (p - 1) * k) {x : ℤ_[p]} (hx : x ∈ maximalIdeal ℤ_[p] ^ k) :
    evalSeries (evalExpSeries W) (evalSeries (evalLogSeries W) (x : ℚ_[p])) = x := by
  have hx_norm := norm_coe_le_of_mem_maximalIdeal_pow hx
  have hk_pos : 0 < k := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hk
  have hx_lt1 : ‖(x : ℚ_[p])‖ < 1 := hx_norm.trans_lt (zpow_lt_one_of_neg₀ (by exact_mod_cast hp.out.one_lt) (by lia))
  have hcomp := summable_norm_comp_rpow hk (by simp [evalExpSeries])
    (fun hm ↦ coeff_evalExpSeries_rpow_bound W hm) (constantCoeff_evalLogSeries W)
    (fun hm ↦ coeff_evalLogSeries_rpow_bound W hm) hx_norm
  rw [evalSeries_subst_of_summable_norm (constantCoeff_evalLogSeries W)
      (summable_norm_evalLogSeries_mul_pow W hx_lt1) hcomp,
    evalExpSeries, evalLogSeries_eq_formalGroup_log W, FormalGroup.subst_log_exp]
  simp [evalSeries, PowerSeries.coeff_X]

private lemma evalLogSeries_evalExpSeries (W : WeierstrassCurve ℤ_[p]) {k : ℕ}
    (hk : 1 < (p - 1) * k) {u : ℤ_[p]} (hu : u ∈ maximalIdeal ℤ_[p] ^ k) :
    evalSeries (evalLogSeries W) (evalSeries (evalExpSeries W) (u : ℚ_[p])) = u := by
  have hu_norm := norm_coe_le_of_mem_maximalIdeal_pow hu
  have hcomp := summable_norm_comp_rpow hk (coeff_zero_evalLogSeries W)
    (fun hm ↦ coeff_evalLogSeries_rpow_bound W hm) (by simp [evalExpSeries])
    (fun hm ↦ coeff_evalExpSeries_rpow_bound W hm) hu_norm
  rw [evalSeries_subst_of_summable_norm (by simp [evalExpSeries])
      (summable_norm_evalExpSeries_mul_pow W hk hu_norm) hcomp,
    evalLogSeries_eq_formalGroup_log W, evalExpSeries, FormalGroup.subst_exp_log]
  simp [evalSeries, PowerSeries.coeff_X]

private lemma evalLogSeries_formalAdd (W : WeierstrassCurve ℤ_[p]) :
    let Fℚ : MvPowerSeries (Unit ⊕ Unit) ℚ_[p] := MvPowerSeries.map (algebraMap ℤ_[p] ℚ_[p]) W.formalAdd
    PowerSeries.subst Fℚ (evalLogSeries W) =
      PowerSeries.subst (MvPowerSeries.X (Sum.inl ()) : MvPowerSeries (Unit ⊕ Unit) ℚ_[p]) (evalLogSeries W) +
        PowerSeries.subst (MvPowerSeries.X (Sum.inr ()) : MvPowerSeries (Unit ⊕ Unit) ℚ_[p]) (evalLogSeries W) := by
  intro Fℚ
  let f := algebraMap ℤ_[p] ℚ_[p]
  let FK := (WeierstrassCurve.formalGroup W).map f
  let e : Unit ⊕ Unit ≃ Fin 2 := TauCeti.unitSumUnitEquivFinTwo
  have hsub := congrArg (MvPowerSeries.rename e.symm) (FormalGroup.subst_toPowerSeries_log FK)
  have he_symm_0 : e.symm 0 = .inl () := TauCeti.unitSumUnitEquivFinTwo_symm_zero
  have he_symm_1 : e.symm 1 = .inr () := TauCeti.unitSumUnitEquivFinTwo_symm_one
  have hFK_sub : PowerSeries.HasSubst FK.toPowerSeries :=
    PowerSeries.HasSubst.of_constantCoeff_zero FK.zero_constantCoeff
  have hren_subst : ∀ {g : MvPowerSeries (Fin 2) ℚ_[p]} (hg : PowerSeries.HasSubst g)
      (s : PowerSeries ℚ_[p]),
      MvPowerSeries.rename e.symm (PowerSeries.subst g s) =
        PowerSeries.subst (MvPowerSeries.rename e.symm g) s := fun {g} hg s ↦ by
    have hXr : MvPowerSeries.HasSubst (MvPowerSeries.X ∘ e.symm : Fin 2 → MvPowerSeries (Unit ⊕ Unit) ℚ_[p]) :=
      MvPowerSeries.hasSubst_of_constantCoeff_zero fun _ ↦ by simp
    rw [MvPowerSeries.rename_eq_subst, PowerSeries.subst, MvPowerSeries.subst_comp_subst_apply hg.const hXr,
      PowerSeries.subst, MvPowerSeries.rename_eq_subst]
  have hren_F : MvPowerSeries.rename e.symm FK.toPowerSeries = Fℚ := by
    have hmap : FK.toPowerSeries = MvPowerSeries.map f (MvPowerSeries.rename e W.formalAdd) := by
      change MvPowerSeries.map f W.formalGroup.toPowerSeries = _
      rw [WeierstrassCurve.formalGroup_toPowerSeries]
    rw [hmap, MvPowerSeries.rename_map]
    congr 1
    rw [MvPowerSeries.rename_rename, MvPowerSeries.rename_eq_subst,
      show MvPowerSeries.X ∘ (e.symm ∘ e) = (MvPowerSeries.X : Unit ⊕ Unit → MvPowerSeries (Unit ⊕ Unit) ℤ_[p]) from
        funext fun s ↦ by simp, MvPowerSeries.subst_self]
    rfl
  rw [map_add, hren_subst hFK_sub, hren_subst (PowerSeries.HasSubst.X 0),
    hren_subst (PowerSeries.HasSubst.X 1), hren_F, ← evalLogSeries_eq_formalGroup_log W] at hsub
  simpa [MvPowerSeries.rename_X, he_symm_0, he_symm_1] using hsub

private lemma evalLogSeries_add (W : WeierstrassCurve ℤ_[p]) {k : ℕ}
    (hk : 0 < k) {P Q : WeierstrassCurve.FormalGroupPoint W (maximalIdeal ℤ_[p] ^ k)} :
    haveI : Fact (IsAdic (maximalIdeal ℤ_[p] ^ k)) := ⟨isAdic_maximalIdeal_pow p hk⟩
    evalSeries (evalLogSeries W) ((P + Q).val : ℚ_[p]) =
      evalSeries (evalLogSeries W) (P.val : ℚ_[p]) +
        evalSeries (evalLogSeries W) (Q.val : ℚ_[p]) := by
  have : Fact (IsAdic (maximalIdeal ℤ_[p] ^ k)) := ⟨isAdic_maximalIdeal_pow p hk⟩
  have hP : (P.val : ℤ_[p]) ∈ Ideal.span {(p : ℤ_[p])} ^ k := by
    rw [← _root_.PadicInt.maximalIdeal_eq_span_p]
    exact P.property
  have hQ : (Q.val : ℤ_[p]) ∈ Ideal.span {(p : ℤ_[p])} ^ k := by
    rw [← _root_.PadicInt.maximalIdeal_eq_span_p]
    exact Q.property
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hP hQ
  obtain ⟨u₁, hu₁⟩ := hP
  obtain ⟨u₂, hu₂⟩ := hQ
  let f := algebraMap ℤ_[p] ℚ_[p]
  let Fℚ : MvPowerSeries (Unit ⊕ Unit) ℚ_[p] := MvPowerSeries.map f W.formalAdd
  let sℤ : Unit ⊕ Unit → MvPowerSeries Unit ℤ_[p] :=
    Sum.elim (fun _ ↦ u₁ • (PowerSeries.X : MvPowerSeries Unit ℤ_[p]))
      (fun _ ↦ u₂ • (PowerSeries.X : MvPowerSeries Unit ℤ_[p]))
  let sQ : Unit ⊕ Unit → MvPowerSeries Unit ℚ_[p] :=
    Sum.elim (fun _ ↦ (u₁ : ℚ_[p]) • (PowerSeries.X : MvPowerSeries Unit ℚ_[p]))
      (fun _ ↦ (u₂ : ℚ_[p]) • (PowerSeries.X : MvPowerSeries Unit ℚ_[p]))
  have hsℤ : MvPowerSeries.HasSubst sℤ :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun i ↦ by
      rcases i with _ | _ <;> simp [sℤ, PowerSeries.X]
  have hsQ : MvPowerSeries.HasSubst sQ :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun i ↦ by
      rcases i with _ | _ <;> simp [sQ, PowerSeries.X]
  let hℤ : PowerSeries ℤ_[p] := MvPowerSeries.subst sℤ W.formalAdd
  let h : PowerSeries ℚ_[p] := MvPowerSeries.subst sQ Fℚ
  have hh_eq_map : h = hℤ.map f := by
    change MvPowerSeries.subst sQ (MvPowerSeries.map f W.formalAdd) =
      MvPowerSeries.map f (MvPowerSeries.subst sℤ W.formalAdd)
    rw [MvPowerSeries.map_subst hsℤ]
    congr 1
    funext i
    rcases i with ⟨⟩ | ⟨⟩
    · change (u₁ : ℚ_[p]) • (MvPowerSeries.X () : MvPowerSeries Unit ℚ_[p]) =
        MvPowerSeries.map f (u₁ • (MvPowerSeries.X () : MvPowerSeries Unit ℤ_[p]))
      rw [MvPowerSeries.smul_eq_C_mul, MvPowerSeries.smul_eq_C_mul, map_mul,
        MvPowerSeries.map_C, MvPowerSeries.map_X]
      rfl
    · change (u₂ : ℚ_[p]) • (MvPowerSeries.X () : MvPowerSeries Unit ℚ_[p]) =
        MvPowerSeries.map f (u₂ • (MvPowerSeries.X () : MvPowerSeries Unit ℤ_[p]))
      rw [MvPowerSeries.smul_eq_C_mul, MvPowerSeries.smul_eq_C_mul, map_mul,
        MvPowerSeries.map_C, MvPowerSeries.map_X]
      rfl
  have hh_c0 : PowerSeries.constantCoeff h = 0 := by
    have hℤ0 : PowerSeries.constantCoeff hℤ = 0 :=
      MvPowerSeries.constantCoeff_subst_eq_zero hsℤ
        (fun i ↦ by rcases i with _ | _ <;> simp [sℤ, PowerSeries.X])
        W.constantCoeff_formalAdd
    rw [hh_eq_map, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hℤ0, map_zero]
  let g₁ : PowerSeries ℚ_[p] := (evalLogSeries W).subst ((u₁ : ℚ_[p]) • PowerSeries.X)
  let g₂ : PowerSeries ℚ_[p] := (evalLogSeries W).subst ((u₂ : ℚ_[p]) • PowerSeries.X)
  have hsubst_eq : (evalLogSeries W).subst h = g₁ + g₂ := by
    have hid := congrArg (MvPowerSeries.subst sQ) (evalLogSeries_formalAdd W)
    have hF_c0 : MvPowerSeries.constantCoeff Fℚ = 0 := by
      rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPowerSeries.coeff_map,
        MvPowerSeries.coeff_zero_eq_constantCoeff_apply, W.constantCoeff_formalAdd, map_zero]
    have hF_sub : PowerSeries.HasSubst Fℚ := PowerSeries.HasSubst.of_constantCoeff_zero hF_c0
    have hX₁_sub : PowerSeries.HasSubst
        (MvPowerSeries.X (Sum.inl ()) : MvPowerSeries (Unit ⊕ Unit) ℚ_[p]) :=
      PowerSeries.HasSubst.X (Sum.inl ())
    have hX₂_sub : PowerSeries.HasSubst
        (MvPowerSeries.X (Sum.inr ()) : MvPowerSeries (Unit ⊕ Unit) ℚ_[p]) :=
      PowerSeries.HasSubst.X (Sum.inr ())
    rw [← MvPowerSeries.coe_substAlgHom hsQ, map_add, MvPowerSeries.coe_substAlgHom] at hid
    simp only [PowerSeries.subst] at hid
    rw [MvPowerSeries.subst_comp_subst_apply hF_sub.const hsQ,
      MvPowerSeries.subst_comp_subst_apply hX₁_sub.const hsQ,
      MvPowerSeries.subst_comp_subst_apply hX₂_sub.const hsQ] at hid
    simpa [PowerSeries.subst, h, g₁, g₂, sQ, MvPowerSeries.subst_X hsQ] using hid
  let pk : ℚ_[p] := (p : ℚ_[p]) ^ k
  have hpk_norm : ‖pk‖ < 1 := by
    have hnorm : ‖pk‖ = (p : ℝ) ^ (-(k : ℤ)) := by
      simp [pk, zpow_neg, zpow_natCast]
    rw [hnorm]
    exact zpow_lt_one_of_neg₀ (by exact_mod_cast hp.out.one_lt) (by lia)
  have hh_norm : Summable (fun m : ℕ ↦ ‖PowerSeries.coeff m h * pk ^ m‖) := by
    refine (summable_geometric_of_lt_one (norm_nonneg _) hpk_norm).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun m ↦ ?_
    rw [norm_mul, norm_pow]
    have hc1 : ‖PowerSeries.coeff m h‖ ≤ 1 := by
      rw [hh_eq_map, PowerSeries.coeff_map]
      exact padic_norm_algebraMap_le_one _
    exact mul_le_of_le_one_left (by positivity) hc1
  have hcomp_norm : Summable (fun d : ℕ × ℕ ↦
      ‖PowerSeries.coeff d.1 (evalLogSeries W) *
        PowerSeries.coeff d.2 (h ^ d.1) * pk ^ d.2‖) := by
    have hmaj_m :
        Summable (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) * ((m : ℝ) * ‖pk‖ ^ m)) := by
      have hpk_real_norm : ‖‖pk‖‖ < 1 := by
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        exact hpk_norm
      have h1 := summable_pow_mul_geometric_of_norm_lt_one 2 hpk_real_norm
      have h2 := summable_pow_mul_geometric_of_norm_lt_one 1 hpk_real_norm
      refine (h1.add h2).of_nonneg_of_le (fun _ ↦ by positivity) fun m ↦ ?_
      push_cast
      simp only [pow_one]
      ring_nf
      exact le_rfl
    have hmaj :
        Summable (fun d : ℕ × ℕ ↦
          if d.1 ≤ d.2 then (d.2 : ℝ) * ‖pk‖ ^ d.2 else 0) := by
      rw [← (Equiv.prodComm ℕ ℕ).summable_iff, summable_prod_of_nonneg]
      · refine ⟨?_, ?_⟩
        · intro m
          exact (summable_nat_add_iff (m + 1)).mp ((summable_zero (α := ℝ)).congr fun n ↦ by
            simp only [Function.comp_apply, Equiv.prodComm_apply, Prod.swap_prod_mk]
            exact (ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)).symm)
        · refine hmaj_m.of_nonneg_of_le (fun m ↦ tsum_nonneg fun n ↦ by
            simp only [Function.comp_apply, Equiv.prodComm_apply, Prod.swap_prod_mk]
            split_ifs <;> positivity) fun m ↦ ?_
          have hts : (∑' n : ℕ, ((fun d : ℕ × ℕ ↦
              if d.1 ≤ d.2 then (d.2 : ℝ) * ‖pk‖ ^ d.2 else 0) ∘
              Equiv.prodComm ℕ ℕ) (m, n)) =
              ∑ n ∈ Finset.range (m + 1), (m : ℝ) * ‖pk‖ ^ m := by
            simp only [Function.comp_apply, Equiv.prodComm_apply, Prod.swap_prod_mk]
            rw [tsum_eq_sum (s := Finset.range (m + 1)) (fun n hn ↦ by
              simp only [Finset.mem_range, not_lt] at hn
              exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega))]
            refine Finset.sum_congr rfl fun n hn ↦ ?_
            simp only [Finset.mem_range] at hn
            exact ite_eq_left_iff.mpr fun h ↦ absurd (by omega : n ≤ m) h
          rw [hts, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      · intro d
        change (0 : ℝ) ≤ _
        simp only [Function.comp_apply, Equiv.prodComm_apply]
        split_ifs <;> positivity
    have hh_pow_le : ∀ n m : ℕ, ‖PowerSeries.coeff m (h ^ n)‖ ≤ 1 := by
      intro n m
      have hℤ_eq : h ^ n = (hℤ ^ n).map f := by rw [hh_eq_map, map_pow]
      rw [hℤ_eq, PowerSeries.coeff_map]
      exact padic_norm_algebraMap_le_one _
    refine hmaj.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun ⟨n, m⟩ ↦ ?_
    by_cases hn0 : n = 0
    · subst hn0
      rw [coeff_zero_evalLogSeries, zero_mul, zero_mul, norm_zero]
      split_ifs <;> positivity
    · by_cases hle : n ≤ m
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hle h, norm_mul, norm_mul, norm_pow]
        have hlog_le : ‖PowerSeries.coeff n (evalLogSeries W)‖ ≤ (m : ℝ) := by
          refine (coeff_evalLogSeries_bound W hn0).trans ?_
          rw [zpow_natCast]
          have hpn : p ^ padicValNat p n ≤ n := by
            refine Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) ?_
            rw [Nat.padicValNat_def]
            exact pow_multiplicity_dvd p n
          exact_mod_cast hpn.trans hle
        calc ‖PowerSeries.coeff n (evalLogSeries W)‖ *
              ‖PowerSeries.coeff m (h ^ n)‖ * ‖pk‖ ^ m
            ≤ (m : ℝ) * 1 * ‖pk‖ ^ m :=
              mul_le_mul (mul_le_mul hlog_le (hh_pow_le n m) (norm_nonneg _) (by positivity))
                le_rfl (by positivity) (by positivity)
          _ = (m : ℝ) * ‖pk‖ ^ m := by ring
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hle]
        simp [coeff_pow_eq_zero_of_lt hh_c0 (by omega : m < n)]
  have heval := evalSeries_subst_of_summable_norm hh_c0 hh_norm hcomp_norm
  rw [hsubst_eq] at heval
  have hP_eq : (P.val : ℚ_[p]) = (u₁ : ℚ_[p]) * pk := by
    have := congrArg (fun a : ℤ_[p] ↦ (a : ℚ_[p])) hu₁
    push_cast at this
    rw [mul_comm] at this
    exact this
  have hQ_eq : (Q.val : ℚ_[p]) = (u₂ : ℚ_[p]) * pk := by
    have := congrArg (fun a : ℤ_[p] ↦ (a : ℚ_[p])) hu₂
    push_cast at this
    rw [mul_comm] at this
    exact this
  have hg₁_eq : g₁ = (evalLogSeries W).rescale (u₁ : ℚ_[p]) :=
    (PowerSeries.rescale_eq_subst _ _).symm
  have hg₂_eq : g₂ = (evalLogSeries W).rescale (u₂ : ℚ_[p]) :=
    (PowerSeries.rescale_eq_subst _ _).symm
  have hP_lt : ‖(P.val : ℚ_[p])‖ < 1 := by
    rw [hP_eq, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) u₁.2).trans_lt
      hpk_norm
  have hQ_lt : ‖(Q.val : ℚ_[p])‖ < 1 := by
    rw [hQ_eq, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) u₂.2).trans_lt
      hpk_norm
  have hg₁_sum : Summable (fun n ↦ PowerSeries.coeff n g₁ * pk ^ n) := by
    have : (fun n ↦ PowerSeries.coeff n g₁ * pk ^ n) =
        fun n ↦ PowerSeries.coeff n (evalLogSeries W) * (P.val : ℚ_[p]) ^ n := by
      ext n
      rw [hg₁_eq, PowerSeries.coeff_rescale, hP_eq, mul_pow]
      ring
    rw [this]
    exact (summable_norm_evalLogSeries_mul_pow W hP_lt).of_norm
  have hg₂_sum : Summable (fun n ↦ PowerSeries.coeff n g₂ * pk ^ n) := by
    have : (fun n ↦ PowerSeries.coeff n g₂ * pk ^ n) =
        fun n ↦ PowerSeries.coeff n (evalLogSeries W) * (Q.val : ℚ_[p]) ^ n := by
      ext n
      rw [hg₂_eq, PowerSeries.coeff_rescale, hQ_eq, mul_pow]
      ring
    rw [this]
    exact (summable_norm_evalLogSeries_mul_pow W hQ_lt).of_norm
  have hsum_add : evalSeries (g₁ + g₂) pk = evalSeries g₁ pk + evalSeries g₂ pk :=
    evalSeries_add hg₁_sum hg₂_sum
  have hg₁_eval : evalSeries g₁ pk = evalSeries (evalLogSeries W) (P.val : ℚ_[p]) := by
    simp only [evalSeries]
    refine tsum_congr fun n ↦ ?_
    rw [hg₁_eq, PowerSeries.coeff_rescale, hP_eq, mul_pow]
    ring
  have hg₂_eval : evalSeries g₂ pk = evalSeries (evalLogSeries W) (Q.val : ℚ_[p]) := by
    simp only [evalSeries]
    refine tsum_congr fun n ↦ ?_
    rw [hg₂_eq, PowerSeries.coeff_rescale, hQ_eq, mul_pow]
    ring
  have hadd_eval : evalSeries h pk = ((P + Q).val : ℚ_[p]) := by
    have hPQ_pair : MvPowerSeries.HasEval
        (Sum.elim (fun _ ↦ P.val) (fun _ ↦ Q.val) : Unit ⊕ Unit → ℤ_[p]) :=
      MvPowerSeries.hasEval_of_finite_of_isTopologicallyNilpotent <| by
        rintro (_ | _) <;> [exact P.hasEval; exact Q.hasEval]
    have hhasSum := MvPowerSeries.hasSum_eval₂
      (by simpa using continuous_id : Continuous (RingHom.id ℤ_[p])) hPQ_pair W.formalAdd
    have hf_cont : Continuous f := by
      change Continuous (fun x : ℤ_[p] ↦ (x : ℚ_[p]))
      exact PadicInt.isOpenEmbedding_coe.continuous
    have hmapSum := (hhasSum.map f hf_cont).tsum_eq
    have htsum_coe : ((P + Q).val : ℚ_[p]) =
        ∑' d : Unit ⊕ Unit →₀ ℕ, MvPowerSeries.coeff d Fℚ *
          ((P.val : ℚ_[p]) ^ d (.inl ()) * (Q.val : ℚ_[p]) ^ d (.inr ())) := by
      have hPQ_eval : ((P + Q).val : ℚ_[p]) = f (W.formalAddEval P.val Q.val) := rfl
      rw [hPQ_eval, WeierstrassCurve.formalAddEval_def, ← hmapSum]
      refine tsum_congr fun d ↦ ?_
      have huniv : d.support ⊆ ({.inl (), .inr ()} : Finset (Unit ⊕ Unit)) := fun s _ ↦ by
        rcases s with ⟨⟩ | ⟨⟩ <;> simp
      simp only [Function.comp_apply, RingHom.id_apply, map_mul]
      rw [Finsupp.prod_of_support_subset _ huniv _ (fun _ _ ↦ pow_zero _),
        Finset.prod_pair (by decide), map_mul, map_pow, map_pow]
      simp [Fℚ, f]
    have hs_1d : Summable (fun m : ℕ ↦ ‖pk‖ ^ m) :=
      summable_geometric_of_lt_one (norm_nonneg _) hpk_norm
    have hs_2d : Summable (fun ab : ℕ × ℕ ↦ ‖pk‖ ^ ab.1 * ‖pk‖ ^ ab.2) :=
      hs_1d.mul_of_nonneg hs_1d (fun _ ↦ by positivity) (fun _ ↦ by positivity)
    let sum2Equiv : (Unit ⊕ Unit →₀ ℕ) ≃ ℕ × ℕ :=
      { toFun := fun d ↦ (d (.inl ()), d (.inr ()))
        invFun := fun ab ↦ Finsupp.single (.inl ()) ab.1 + Finsupp.single (.inr ()) ab.2
        left_inv := fun d ↦ by
          ext s
          rcases s with ⟨⟩ | ⟨⟩ <;> simp
        right_inv := fun ab ↦ by simp }
    have hs_norm : Summable (fun d : Unit ⊕ Unit →₀ ℕ ↦
        ‖MvPowerSeries.coeff d Fℚ *
          ((P.val : ℚ_[p]) ^ d (.inl ()) * (Q.val : ℚ_[p]) ^ d (.inr ()))‖) := by
      refine sum2Equiv.symm.summable_iff.mp
        (hs_2d.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun ab ↦ ?_)
      have hc1 : ‖MvPowerSeries.coeff (sum2Equiv.symm ab) Fℚ‖ ≤ 1 := by
        dsimp only [Fℚ]
        rw [MvPowerSeries.coeff_map]
        exact padic_norm_algebraMap_le_one _
      have hP_le : ‖(P.val : ℚ_[p])‖ ≤ ‖pk‖ := by
        rw [hP_eq, norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) u₁.2
      have hQ_le : ‖(Q.val : ℚ_[p])‖ ≤ ‖pk‖ := by
        rw [hQ_eq, norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) u₂.2
      dsimp only [Function.comp_apply]
      rw [norm_mul, norm_mul, norm_pow, norm_pow]
      have h1 : (sum2Equiv.symm ab) (.inl ()) = ab.1 := by simp [sum2Equiv]
      have h2 : (sum2Equiv.symm ab) (.inr ()) = ab.2 := by simp [sum2Equiv]
      rw [h1, h2]
      calc ‖MvPowerSeries.coeff (sum2Equiv.symm ab) Fℚ‖ *
            (‖(P.val : ℚ_[p])‖ ^ ab.1 * ‖(Q.val : ℚ_[p])‖ ^ ab.2)
          ≤ 1 * (‖pk‖ ^ ab.1 * ‖pk‖ ^ ab.2) :=
            mul_le_mul hc1 (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hP_le _)
              (pow_le_pow_left₀ (norm_nonneg _) hQ_le _) (by positivity) (by positivity))
              (by positivity) zero_le_one
        _ = ‖pk‖ ^ ab.1 * ‖pk‖ ^ ab.2 := one_mul _
    have hs_val := hs_norm.of_norm
    rw [htsum_coe, ← (hs_val.hasSum.tsum_fiberwise
      (fun d : Unit ⊕ Unit →₀ ℕ ↦ d (.inl ()) + d (.inr ()))).tsum_eq]
    simp only [evalSeries]
    refine tsum_congr fun m ↦ ?_
    have hfin_set : {d : Unit ⊕ Unit →₀ ℕ | d (.inl ()) + d (.inr ()) = m}.Finite := by
      refine Set.finite_coe_iff.mp ?_
      exact Finite.of_injective
        (fun d : {d : Unit ⊕ Unit →₀ ℕ // d (.inl ()) + d (.inr ()) = m} ↦
          (⟨d.1 (.inl ()), Nat.lt_succ_of_le ((Nat.le_add_right _ _).trans_eq d.2)⟩,
           ⟨d.1 (.inr ()), Nat.lt_succ_of_le ((Nat.le_add_left _ _).trans_eq d.2)⟩) :
          _ → Fin (m + 1) × Fin (m + 1))
        fun a b hab ↦ by
          apply Subtype.ext
          ext s
          rcases s with ⟨⟩ | ⟨⟩
          · exact congrArg (fun x ↦ x.1.1) hab
          · exact congrArg (fun x ↦ x.2.1) hab
    have hterm : ∀ d : Unit ⊕ Unit →₀ ℕ,
        MvPowerSeries.coeff d Fℚ •
          MvPowerSeries.coeff (Finsupp.single () m) (d.prod fun s e ↦ sQ s ^ e) =
        if d (.inl ()) + d (.inr ()) = m then
          MvPowerSeries.coeff d Fℚ *
            ((u₁ : ℚ_[p]) ^ d (.inl ()) * (u₂ : ℚ_[p]) ^ d (.inr ()))
        else 0 := by
      intro d
      have hprod_d : (d.prod fun s e ↦ sQ s ^ e) =
          sQ (.inl ()) ^ d (.inl ()) * sQ (.inr ()) ^ d (.inr ()) := by
        have huniv : d.support ⊆ ({.inl (), .inr ()} : Finset (Unit ⊕ Unit)) := fun s _ ↦ by
          rcases s with ⟨⟩ | ⟨⟩ <;> simp
        rw [Finsupp.prod_of_support_subset _ huniv _ (fun _ _ ↦ pow_zero _)]
        rw [Finset.prod_pair (by decide)]
      rw [hprod_d]
      have hprod :
          (((u₁ : ℚ_[p]) • (PowerSeries.X : MvPowerSeries Unit ℚ_[p])) ^ d (.inl ()) *
            ((u₂ : ℚ_[p]) • (PowerSeries.X : MvPowerSeries Unit ℚ_[p])) ^ d (.inr ())) =
          ((u₁ : ℚ_[p]) ^ d (.inl ()) * (u₂ : ℚ_[p]) ^ d (.inr ())) •
            (PowerSeries.X : MvPowerSeries Unit ℚ_[p]) ^ (d (.inl ()) + d (.inr ())) := by
        rw [smul_pow, smul_pow, smul_mul_smul_comm, pow_add]
      simp only [sQ, Sum.elim_inl, Sum.elim_inr]
      rw [hprod, MvPowerSeries.coeff_smul, smul_eq_mul]
      change MvPowerSeries.coeff d Fℚ *
          (((u₁ : ℚ_[p]) ^ d (.inl ()) * (u₂ : ℚ_[p]) ^ d (.inr ())) *
            PowerSeries.coeff m (PowerSeries.X ^ (d (.inl ()) + d (.inr ())))) = _
      rw [PowerSeries.coeff_X_pow]
      by_cases hm : d (.inl ()) + d (.inr ()) = m
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hm.symm h,
          ite_eq_left_iff.mpr fun h ↦ absurd hm h, mul_one]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h.symm hm,
          ite_eq_right_iff.mpr fun h ↦ absurd h hm, mul_zero, mul_zero]
    have hsup : (Function.support fun d : Unit ⊕ Unit →₀ ℕ ↦
        if d (.inl ()) + d (.inr ()) = m then
          MvPowerSeries.coeff d Fℚ *
            ((u₁ : ℚ_[p]) ^ d (.inl ()) * (u₂ : ℚ_[p]) ^ d (.inr ()))
        else 0).Finite := by
      refine hfin_set.subset fun d hd ↦ ?_
      simp only [Function.mem_support, ne_eq, ite_eq_right_iff, not_forall] at hd
      exact hd.1
    have hcoeff_val : PowerSeries.coeff m h =
        ∑' d : {d : Unit ⊕ Unit →₀ ℕ // d (.inl ()) + d (.inr ()) = m},
          MvPowerSeries.coeff d.1 Fℚ *
            ((u₁ : ℚ_[p]) ^ d.1 (.inl ()) * (u₂ : ℚ_[p]) ^ d.1 (.inr ())) := by
      change MvPowerSeries.coeff (Finsupp.single () m) (MvPowerSeries.subst sQ Fℚ) = _
      rw [MvPowerSeries.coeff_subst hsQ]
      simp_rw [hterm]
      have htsum_fin : (∑' d : Unit ⊕ Unit →₀ ℕ,
          if d (.inl ()) + d (.inr ()) = m then
            MvPowerSeries.coeff d Fℚ *
              ((u₁ : ℚ_[p]) ^ d (.inl ()) * (u₂ : ℚ_[p]) ^ d (.inr ()))
          else 0) =
          finsum (fun d : Unit ⊕ Unit →₀ ℕ ↦
            if d (.inl ()) + d (.inr ()) = m then
              MvPowerSeries.coeff d Fℚ *
                ((u₁ : ℚ_[p]) ^ d (.inl ()) * (u₂ : ℚ_[p]) ^ d (.inr ()))
            else 0) := tsum_eq_finsum hsup
      rw [← htsum_fin]
      have hind : (fun d : Unit ⊕ Unit →₀ ℕ ↦ if d (.inl ()) + d (.inr ()) = m then
          MvPowerSeries.coeff d Fℚ *
            ((u₁ : ℚ_[p]) ^ d (.inl ()) * (u₂ : ℚ_[p]) ^ d (.inr ())) else 0) =
          {d : Unit ⊕ Unit →₀ ℕ | d (.inl ()) + d (.inr ()) = m}.indicator (fun d ↦
            MvPowerSeries.coeff d Fℚ *
              ((u₁ : ℚ_[p]) ^ d (.inl ()) * (u₂ : ℚ_[p]) ^ d (.inr ()))) := by
        ext d
        simp [Set.indicator]
      rw [hind, ← tsum_subtype {d : Unit ⊕ Unit →₀ ℕ | d (.inl ()) + d (.inr ()) = m}
        (fun d ↦ MvPowerSeries.coeff d Fℚ *
          ((u₁ : ℚ_[p]) ^ d (.inl ()) * (u₂ : ℚ_[p]) ^ d (.inr ())))]
      rfl
    have : Finite
        {d : Unit ⊕ Unit →₀ ℕ // d (.inl ()) + d (.inr ()) = m} := hfin_set.to_subtype
    rw [hcoeff_val, ← tsum_mul_right]
    refine tsum_congr fun d ↦ ?_
    have hd_m : d.1 (.inl ()) + d.1 (.inr ()) = m := d.2
    rw [hP_eq, hQ_eq, mul_pow, mul_pow]
    calc MvPowerSeries.coeff d.1 Fℚ *
          ((u₁ : ℚ_[p]) ^ d.1 (.inl ()) * (u₂ : ℚ_[p]) ^ d.1 (.inr ())) * pk ^ m
        = MvPowerSeries.coeff d.1 Fℚ *
            ((u₁ : ℚ_[p]) ^ d.1 (.inl ()) * (u₂ : ℚ_[p]) ^ d.1 (.inr ())) *
            (pk ^ d.1 (.inl ()) * pk ^ d.1 (.inr ())) := by
          rw [← pow_add, hd_m]
      _ = MvPowerSeries.coeff d.1 Fℚ *
            ((u₁ : ℚ_[p]) ^ d.1 (.inl ()) * pk ^ d.1 (.inl ()) *
              ((u₂ : ℚ_[p]) ^ d.1 (.inr ()) * pk ^ d.1 (.inr ()))) := by
          ring
  rw [← hadd_eval, heval, hsum_add, hg₁_eval, hg₂_eval]

/-- Formal logarithm isomorphism `FormalGroupPoint W (p^k) ≃+ (p^k ℤ_p)` for `1 < (p - 1) * k`. -/
noncomputable def formalLogAddEquiv (W : WeierstrassCurve ℤ_[p]) {k : ℕ}
    (hk : 1 < (p - 1) * k) :
    have hk_pos : 0 < k := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hk
    haveI : Fact (IsAdic (maximalIdeal ℤ_[p] ^ k)) := ⟨isAdic_maximalIdeal_pow p hk_pos⟩
    WeierstrassCurve.FormalGroupPoint W (maximalIdeal ℤ_[p] ^ k) ≃+
      (maximalIdeal ℤ_[p] ^ k : Ideal ℤ_[p]) :=
  have hk_pos : 0 < k := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hk
  haveI : Fact (IsAdic (maximalIdeal ℤ_[p] ^ k)) := ⟨isAdic_maximalIdeal_pow p hk_pos⟩
  let I_k : Ideal ℤ_[p] := maximalIdeal ℤ_[p] ^ k
  let toIk : ∀ {t : ℤ_[p]}, t ∈ I_k → ∀ {y : ℚ_[p]}, ‖y‖ = ‖(t : ℚ_[p])‖ → ℤ_[p] :=
    fun {t} ht {y} hy ↦ ⟨y, (hy ▸ norm_coe_le_of_mem_maximalIdeal_pow ht).trans (by
      have hp_le1 : (p : ℝ) ^ (-(k : ℤ)) ≤ 1 :=
        zpow_le_one_of_nonpos₀ (by exact_mod_cast hp.out.one_lt.le) (by lia)
      exact hp_le1)⟩
  { toFun := fun P ↦
      have hnorm := norm_evalLogSeries_eq W hk (norm_coe_le_of_mem_maximalIdeal_pow P.property)
      let z : ℤ_[p] := toIk P.property hnorm
      ⟨z, (mem_maximalIdeal_pow_iff_norm_coe_le p k z).mpr
        (by simpa [z, toIk, hnorm] using norm_coe_le_of_mem_maximalIdeal_pow P.property)⟩
    invFun := fun u ↦
      have hnorm := norm_evalExpSeries_eq W hk (norm_coe_le_of_mem_maximalIdeal_pow u.2)
      let z : ℤ_[p] := toIk u.2 hnorm
      ⟨z, (mem_maximalIdeal_pow_iff_norm_coe_le p k z).mpr
        (by simpa [z, toIk, hnorm] using norm_coe_le_of_mem_maximalIdeal_pow u.2)⟩
    left_inv := fun P ↦ by
      ext1; apply PadicInt.coe_inj.mp; exact evalExpSeries_evalLogSeries W hk P.property
    right_inv := fun u ↦ by
      ext1; apply PadicInt.coe_inj.mp; exact evalLogSeries_evalExpSeries W hk u.2
    map_add' := fun P Q ↦ by
      ext1; apply PadicInt.coe_inj.mp; exact evalLogSeries_add W hk_pos }

private lemma coe_formalLogAddEquiv (W : WeierstrassCurve ℤ_[p]) {k : ℕ}
    (hk : 1 < (p - 1) * k) :
    have hk_pos : 0 < k := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hk
    haveI : Fact (IsAdic (maximalIdeal ℤ_[p] ^ k)) := ⟨isAdic_maximalIdeal_pow p hk_pos⟩
    ∀ P : WeierstrassCurve.FormalGroupPoint W (maximalIdeal ℤ_[p] ^ k),
      ((formalLogAddEquiv W hk P : ℤ_[p]) : ℚ_[p]) = evalSeries (evalLogSeries W) (P.val : ℚ_[p]) :=
  fun _ ↦ by dsimp only [formalLogAddEquiv]; rfl

lemma mem_maximalIdeal_pow_dvd (p : ℕ) [Fact p.Prime] (k : ℕ) {z : ℤ_[p]}
    (hz : z ∈ maximalIdeal ℤ_[p] ^ k) : ∃ q : ℤ_[p], z = (p : ℤ_[p]) ^ k * q := by
  rw [_root_.PadicInt.maximalIdeal_eq_span_p, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton] at hz
  exact hz

/-- Multiplication-by-`p^k` additive equivalence `ℤ_[p] ≃+ (maximalIdeal ℤ_[p] ^ k)`. -/
noncomputable def scaleMaximalIdealPowEquiv (p : ℕ) [hp : Fact p.Prime] (k : ℕ) :
    ℤ_[p] ≃+ (maximalIdeal ℤ_[p] ^ k : Ideal ℤ_[p]) :=
  have hpk0 : (p : ℤ_[p]) ^ k ≠ 0 := pow_ne_zero k (by exact_mod_cast hp.out.ne_zero)
  { toFun := fun z ↦ ⟨(p : ℤ_[p]) ^ k * z, by
      rw [_root_.PadicInt.maximalIdeal_eq_span_p, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      exact ⟨z, rfl⟩⟩
    invFun := fun u ↦ Classical.choose (mem_maximalIdeal_pow_dvd p k u.2)
    left_inv := fun z ↦ by
      apply mul_left_cancel₀ hpk0
      exact (Classical.choose_spec (mem_maximalIdeal_pow_dvd p k (z := (p : ℤ_[p]) ^ k * z) (by
        rw [_root_.PadicInt.maximalIdeal_eq_span_p, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
        exact ⟨z, rfl⟩))).symm
    right_inv := fun u ↦ by
      ext1
      exact (Classical.choose_spec (mem_maximalIdeal_pow_dvd p k u.2)).symm
    map_add' := fun x y ↦ by
      ext1
      dsimp only [Submodule.coe_add]
      ring }

private lemma coe_scaleMaximalIdealPowEquiv_symm (p : ℕ) [Fact p.Prime] (k : ℕ)
    (u : (maximalIdeal ℤ_[p] ^ k : Ideal ℤ_[p])) :
    ((scaleMaximalIdealPowEquiv p k).symm u : ℚ_[p]) * (p : ℚ_[p]) ^ k = (u.1 : ℚ_[p]) := by
  have h : (p : ℤ_[p]) ^ k * (scaleMaximalIdealPowEquiv p k).symm u = u.1 :=
    congrArg Subtype.val ((scaleMaximalIdealPowEquiv p k).apply_symm_apply u)
  have hq := congrArg (fun a : ℤ_[p] ↦ (a : ℚ_[p])) h
  push_cast at hq
  rwa [mul_comm] at hq

/-- Additive equivalence between `FormalGroupPoint W (p^k)` and `formalGroupLevel W k hk`. -/
noncomputable def formalPointToLevelEquiv (W : WeierstrassCurve ℤ_[p])
    [(W ⁄ ℚ_[p]).IsElliptic] (k : ℕ) (hk : 0 < k) :
    haveI : Fact (IsAdic (maximalIdeal ℤ_[p] ^ k)) := ⟨isAdic_maximalIdeal_pow p hk⟩
    WeierstrassCurve.FormalGroupPoint W (maximalIdeal ℤ_[p] ^ k) ≃+ formalGroupLevel W k hk :=
  haveI : Fact (IsAdic (maximalIdeal ℤ_[p] ^ k)) := ⟨isAdic_maximalIdeal_pow p hk⟩
  ((formalPointHomPadic W k hk).ofInjective (formalPointHomPadic_injective W k hk)).trans
    (AddEquiv.refl _)

/-- For `1 < (p - 1) * k`, the `k`-th formal group subgroup `E^k(ℚ_p)` of an integral
elliptic curve `W : WeierstrassCurve ℤ_[p]` is topologically group-isomorphic to `ℤ_[p]`. -/
noncomputable def formalGroupLevelContinuousAddEquivPadicInt (W : WeierstrassCurve ℤ_[p])
    [(W ⁄ ℚ_[p]).IsElliptic] (k : ℕ) (hk : 1 < (p - 1) * k) :
    formalGroupLevel W k (Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hk) ≃ₜ+ ℤ_[p] :=
  have hk_pos : 0 < k := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hk
  haveI : Fact (IsAdic (maximalIdeal ℤ_[p] ^ k)) := ⟨isAdic_maximalIdeal_pow p hk_pos⟩
  let I_k : Ideal ℤ_[p] := maximalIdeal ℤ_[p] ^ k
  letI : TopologicalSpace (WeierstrassCurve.FormalGroupPoint W I_k) := TopologicalSpace.induced WeierstrassCurve.FormalGroupPoint.val inferInstance
  have hEmb_fgp : Topology.IsEmbedding (WeierstrassCurve.FormalGroupPoint.val : WeierstrassCurve.FormalGroupPoint W I_k → ℤ_[p]) :=
    ⟨⟨rfl⟩, fun _ _ h ↦ WeierstrassCurve.FormalGroupPoint.ext h⟩
  have hT2_fgp : T2Space (WeierstrassCurve.FormalGroupPoint W I_k) := hEmb_fgp.t2Space
  have hCompact_Ik : CompactSpace I_k := isCompact_iff_compactSpace.mp (isClopen_maximalIdeal_pow (p := p) k).isClosed.isCompact
  have hCompact_fgp : CompactSpace (WeierstrassCurve.FormalGroupPoint W I_k) :=
    Homeomorph.symm { toFun := fun P : WeierstrassCurve.FormalGroupPoint W I_k ↦ (⟨P.val, P.property⟩ : I_k)
                      invFun := fun x ↦ ⟨x.1, x.2⟩, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
                      continuous_toFun := hEmb_fgp.continuous.subtype_mk _, continuous_invFun := hEmb_fgp.continuous_iff.mpr continuous_subtype_val } |>.compactSpace
  have hcont_evalExp : Continuous (formalLogAddEquiv W hk).symm := by
    rw [(PadicInt.isOpenEmbedding_coe.toIsEmbedding.comp hEmb_fgp).continuous_iff (X := ↥I_k)]
    change Continuous (fun u : I_k ↦ ∑' n : ℕ, PowerSeries.coeff n (evalExpSeries W) * (u.1 : ℚ_[p]) ^ n)
    have hpk_le : ‖(p : ℚ_[p]) ^ k‖ ≤ (p : ℝ) ^ (-(k : ℤ)) := by simp [zpow_neg, zpow_natCast]
    refine continuous_tsum (fun n ↦ continuous_const.mul ((PadicInt.isOpenEmbedding_coe.continuous.comp continuous_subtype_val).pow n))
      (summable_norm_evalExpSeries_mul_pow W hk hpk_le) fun n u ↦ ?_
    rw [norm_mul, norm_pow, norm_mul, norm_pow, show ‖(p : ℚ_[p]) ^ k‖ = (p : ℝ) ^ (-(k : ℤ)) by simp [zpow_neg, zpow_natCast]]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (norm_coe_le_of_mem_maximalIdeal_pow u.2) n) (norm_nonneg _)
  let logContEquiv : WeierstrassCurve.FormalGroupPoint W I_k ≃ₜ+ I_k :=
    let h := (Continuous.homeoOfEquivCompactToT2 (f := (formalLogAddEquiv W hk).toEquiv.symm) hcont_evalExp).symm
    { toAddEquiv := formalLogAddEquiv W hk, continuous_toFun := h.continuous, continuous_invFun := h.symm.continuous }
  have hcont_fgpToLevel : Continuous (formalPointToLevelEquiv W k hk_pos) := by
    rw [continuous_induced_rng]
    change Continuous (fun P : WeierstrassCurve.FormalGroupPoint W I_k ↦ (formalPointHomPadic W k hk_pos P : (W ⁄ ℚ_[p]).toAffine.Point))
    rw [(isEmbedding_pointToProj (W ⁄ ℚ_[p])).continuous_iff]
    have hcomp : pointToProj (W ⁄ ℚ_[p]) ∘ (fun P : WeierstrassCurve.FormalGroupPoint W I_k ↦ formalPointHomPadic W k hk_pos P) =
        fun P ↦ Projectivization.mk ℚ_[p] ![-(P.val : ℚ_[p]), 1, -(W.formalWEval P.val : ℚ_[p])]
          (fun h ↦ by have := congrFun h 1; simp at this) := by
      ext P : 1; have hI : IsAdic I_k := isAdic_maximalIdeal_pow p hk_pos
      rw [Function.comp_apply, formalPointHomPadic_apply]
      rcases eq_or_ne P.val 0 with h0 | h0
      · rw [W.formalPoint_of_param_eq_zero hI P.property h0, pointToProj.eq_def]; dsimp only
        exact proj_mk_congr _ _ (by ext i; fin_cases i <;> simp [h0, W.formalWEval_zero])
      · obtain ⟨x, y, hns, hsome⟩ := WeierstrassCurve.Affine.Point.exists_eq_some_of_ne_zero
          (by rwa [Ne, W.formalPoint_eq_zero_iff] : W.formalPoint (K := ℚ_[p]) hI P.property ≠ 0)
        rw [hsome]; dsimp only [pointToProj]; rw [eq_comm, Projectivization.mk_eq_mk_iff]
        have hw0 : (W.formalWEval P.val : ℚ_[p]) ≠ 0 := W.algebraMap_formalWEval_ne_zero P.hasEval (by simpa [PadicInt.coe_eq_zero] using h0)
        refine ⟨Units.mk0 (-(W.formalWEval P.val : ℚ_[p])) (neg_ne_zero.mpr hw0), ?_⟩
        ext i; fin_cases i
        · have hx := W.xCoord_formalPoint (K := ℚ_[p]) hI P.property h0
          rw [hsome, WeierstrassCurve.Affine.Point.xCoord_some] at hx
          change -((W.formalWEval P.val : ℚ_[p])) * x = -(P.val : ℚ_[p]); rw [hx]
          change -((W.formalWEval P.val : ℚ_[p])) * ((P.val : ℚ_[p]) / (W.formalWEval P.val : ℚ_[p])) = -(P.val : ℚ_[p]); field_simp [hw0]
        · have hy := W.yCoord_formalPoint (K := ℚ_[p]) hI P.property h0
          rw [hsome, WeierstrassCurve.Affine.Point.yCoord_some] at hy
          change -((W.formalWEval P.val : ℚ_[p])) * y = 1; rw [hy]
          change -((W.formalWEval P.val : ℚ_[p])) * (-((W.formalWEval P.val : ℚ_[p]))⁻¹) = 1; field_simp [hw0]
        · simp [Units.smul_def]
    rw [hcomp]
    have hw_cont : Continuous (fun P : WeierstrassCurve.FormalGroupPoint W I_k ↦ (W.formalWEval P.val : ℚ_[p])) :=
      continuous_subtype_val.comp (by simp_rw [W.formalWEval_def]; exact PowerSeries.continuous_eval₂_of_continuous continuous_id hEmb_fgp.continuous (fun P ↦ P.hasEval) W.formalW)
    exact Projectivization.continuous_mk (continuous_pi fun i ↦ by
      fin_cases i; exacts [(continuous_subtype_val.comp hEmb_fgp.continuous).neg, continuous_const, hw_cont.neg]) _
  let fgpContEquiv : formalGroupLevel W k hk_pos ≃ₜ+ WeierstrassCurve.FormalGroupPoint W I_k :=
    let h := (Continuous.homeoOfEquivCompactToT2 (f := (formalPointToLevelEquiv W k hk_pos).toEquiv) hcont_fgpToLevel).symm
    { toAddEquiv := (formalPointToLevelEquiv W k hk_pos).symm, continuous_toFun := h.continuous, continuous_invFun := h.symm.continuous }
  let scaleHomeo := Continuous.homeoOfEquivCompactToT2 (f := (scaleMaximalIdealPowEquiv p k).toEquiv) ((continuous_const.mul continuous_id).subtype_mk _)
  (fgpContEquiv.trans logContEquiv).trans
    { toAddEquiv := (scaleMaximalIdealPowEquiv p k).symm, continuous_toFun := scaleHomeo.symm.continuous, continuous_invFun := scaleHomeo.continuous }

/-- **Topological generator criterion on `formalGroupLevel W k`** (`1 < (p - 1) * k`):
a point `P ∈ E^k(ℚ_p)` topologically generates `E^k(ℚ_p)` iff `P = .some x y h` with
`(-x / y : ℚ_[p]).valuation = k`. -/
theorem dense_range_zsmul_formalGroupLevel_iff (W : WeierstrassCurve ℤ_[p])
    [(W ⁄ ℚ_[p]).IsElliptic] (k : ℕ) (hk : 1 < (p - 1) * k)
    (P : formalGroupLevel W k (Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hk)) :
    Dense (Set.range (fun n : ℤ ↦ n • P)) ↔
      ∃ x y h, P.1 = .some x y h ∧ (-x / y : ℚ_[p]).valuation = (k : ℤ) := by
  have hk_pos : 0 < k := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hk
  let e := formalGroupLevelContinuousAddEquivPadicInt W k hk
  rw [dense_range_zsmul_equiv_iff e P, dense_range_zsmul_padicInt_iff]
  have hunit_iff : IsUnit (e P) ↔ ‖-(P.1.xCoord) / P.1.yCoord‖ = (p : ℝ) ^ (-(k : ℤ)) := by
    have hnorm_eP : ‖((e P : ℤ_[p]) : ℚ_[p])‖ * (p : ℝ) ^ (-(k : ℤ)) = ‖-(P.1.xCoord) / P.1.yCoord‖ := by
      have : Fact (IsAdic (maximalIdeal ℤ_[p] ^ k)) := ⟨isAdic_maximalIdeal_pow p hk_pos⟩
      obtain ⟨Q, hQ⟩ := P.2
      have hrec : -(P.1.xCoord) / P.1.yCoord = (Q.val : ℚ_[p]) := by
        rw [← hQ, formalPointHomPadic_apply]
        exact W.neg_xCoord_div_yCoord_formalPoint (K := ℚ_[p]) (isAdic_maximalIdeal_pow p hk_pos) Q.property
      have hfgp : (formalPointToLevelEquiv W k hk_pos).symm P = Q := formalPointHomPadic_injective W k hk_pos <|
        (congrArg Subtype.val ((formalPointToLevelEquiv W k hk_pos).apply_symm_apply P)).trans hQ.symm
      have he_eq : ((e P : ℤ_[p]) : ℚ_[p]) * (p : ℚ_[p]) ^ k = evalSeries (evalLogSeries W) (Q.val : ℚ_[p]) := by
        change ((scaleMaximalIdealPowEquiv p k).symm
          (formalLogAddEquiv W hk ((formalPointToLevelEquiv W k hk_pos).symm P)) : ℚ_[p]) * (p : ℚ_[p]) ^ k = _
        rw [hfgp, coe_scaleMaximalIdealPowEquiv_symm, coe_formalLogAddEquiv]
      rw [hrec]
      simpa [norm_mul, norm_pow, Padic.norm_p, inv_pow, ← zpow_natCast, ← zpow_neg,
        norm_evalLogSeries_eq W hk (norm_coe_le_of_mem_maximalIdeal_pow Q.property)] using congrArg norm he_eq
    rw [PadicInt.isUnit_iff, PadicInt.norm_def]
    have hpos : (0 : ℝ) < (p : ℝ) ^ (-(k : ℤ)) := zpow_pos (by exact_mod_cast hp.out.pos) _
    exact ⟨fun h1 ↦ by rw [h1, one_mul] at hnorm_eP; exact hnorm_eP.symm,
      fun hpk ↦ mul_right_cancel₀ hpos.ne' (hnorm_eP.trans (one_mul _).symm ▸ hpk ▸ rfl)⟩
  rw [hunit_iff]
  have hp_ne : (p : ℝ) ^ (-(k : ℤ)) ≠ 0 := (zpow_pos (by exact_mod_cast hp.out.pos) _).ne'
  constructor
  · intro hnorm
    have hP0 : P.1 ≠ 0 := fun h0 ↦ by
      rw [h0, WeierstrassCurve.Affine.Point.xCoord_zero, neg_zero, zero_div, norm_zero] at hnorm
      exact hp_ne hnorm.symm
    obtain ⟨x, y, h, hP⟩ := WeierstrassCurve.Affine.Point.exists_eq_some_of_ne_zero hP0
    rw [hP, WeierstrassCurve.Affine.Point.xCoord_some, WeierstrassCurve.Affine.Point.yCoord_some] at hnorm
    have hxy0 : -x / y ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hnorm; exact hp_ne hnorm.symm
    exact ⟨x, y, h, hP, (padic_norm_eq_zpow_iff_valuation_eq hxy0 k).mp hnorm⟩
  · rintro ⟨x, y, h, hP, hval⟩
    rw [hP, WeierstrassCurve.Affine.Point.xCoord_some, WeierstrassCurve.Affine.Point.yCoord_some]
    by_cases hxy0 : -x / y = 0
    · rw [hxy0, Padic.valuation_zero] at hval; omega
    · exact (padic_norm_eq_zpow_iff_valuation_eq hxy0 k).mpr hval

/-! ### Requested Specializations: Odd `p` (`E¹(ℚ_p) ≃ₜ+ ℤ_[p]`) and `p = 2` (`E²(ℚ_2) ≃ₜ+ ℤ_[2]`) -/

/-- **Main formal group isomorphism for odd primes `p`**: for `p ≠ 2` and integral
good-reduction `W : WeierstrassCurve ℤ_[p]`, `kerReductionPadic W ≃ₜ+ ℤ_[p]`. -/
noncomputable def formalGroupAddEquivPadic (hp2 : p ≠ 2) (W : WeierstrassCurve ℤ_[p])
    [(W.map PadicInt.toZMod).IsElliptic] :
    kerReductionPadic W ≃ₜ+ ℤ_[p] :=
  have : (W ⁄ ℚ_[p]).IsElliptic := isElliptic_padic_of_isElliptic_map_toZMod W
  have heq := formalGroupLevel_one_eq_kerReductionPadic W
  ({ toAddEquiv := AddEquiv.addSubgroupCongr heq.symm
     continuous_toFun := continuous_subtype_val.subtype_mk fun Q ↦ by rw [heq]; exact Q.2
     continuous_invFun := continuous_subtype_val.subtype_mk fun Q ↦ by rw [← heq]; exact Q.2 } :
      kerReductionPadic W ≃ₜ+ formalGroupLevel W 1 Nat.one_pos).trans
    (formalGroupLevelContinuousAddEquivPadicInt W 1 (by have := hp.out.two_le; omega))

/-- For an odd prime `p`, a point `P ∈ kerReductionPadic W` topologically generates
`kerReductionPadic W` iff `P = .some x y h` with `(-x / y : ℚ_[p]).valuation = 1`. -/
theorem dense_range_zsmul_kerReductionPadic_iff (hp2 : p ≠ 2) (W : WeierstrassCurve ℤ_[p])
    [(W.map PadicInt.toZMod).IsElliptic] (P : kerReductionPadic W) :
    Dense (Set.range (fun n : ℤ ↦ n • P)) ↔
      ∃ x y h, P.1 = .some x y h ∧ (-x / y : ℚ_[p]).valuation = 1 := by
  have : (W ⁄ ℚ_[p]).IsElliptic := isElliptic_padic_of_isElliptic_map_toZMod W
  have heq := formalGroupLevel_one_eq_kerReductionPadic W
  let e : kerReductionPadic W ≃ₜ+ formalGroupLevel W 1 Nat.one_pos :=
    { toAddEquiv := AddEquiv.addSubgroupCongr heq.symm
      continuous_toFun := continuous_subtype_val.subtype_mk fun Q ↦ by rw [heq]; exact Q.2
      continuous_invFun := continuous_subtype_val.subtype_mk fun Q ↦ by rw [← heq]; exact Q.2 }
  rw [dense_range_zsmul_equiv_iff e P, dense_range_zsmul_formalGroupLevel_iff W 1 (by have := hp.out.two_le; omega)]
  rfl

/-- Base change of an integral nonzero CM twist to `ℚ_[2]` is elliptic. -/
lemma isElliptic_cmTwist_of_ne_zero (d : ℤ_[2]) (hd : d ≠ 0) :
    ((cmCurve.twistCurve d) ⁄ ℚ_[2]).IsElliptic := by
  rw [cmCurve.twistCurve_baseChange]
  exact cmCurve.isElliptic_twist_of_charZero (by simpa [PadicInt.coe_eq_zero] using hd)

/-- At `p = 2` for an integral twist parameter `d : ℤ_[2]` (`hd : d ≠ 0`),
`E²(ℚ_2) := formalGroupLevel (cmCurve.twistCurve d) 2` consists of `0` and points `(x, y)`
with `1 < ‖x‖` and `2 ≤ (-x / y).valuation`, and is topologically isomorphic to `ℤ_[2]`. -/
noncomputable def e2Q2Integral (d : ℤ_[2]) (hd : d ≠ 0) :
    AddSubgroup ((cmCurve.twistCurve d) ⁄ ℚ_[2]).toAffine.Point :=
  haveI := isElliptic_cmTwist_of_ne_zero d hd
  formalGroupLevel (cmCurve.twistCurve d) 2 (by decide)

/-- Topological group isomorphism `E²_{d}(ℚ_2) ≃ₜ+ ℤ_2` for nonzero integral twist `d : ℤ_[2]`. -/
noncomputable def formalGroupE2Q2Integral (d : ℤ_[2]) (hd : d ≠ 0) :
    e2Q2Integral d hd ≃ₜ+ ℤ_[2] :=
  haveI := isElliptic_cmTwist_of_ne_zero d hd
  formalGroupLevelContinuousAddEquivPadicInt (cmCurve.twistCurve d) 2 (by decide)

/-- Scaling exponent `s : ℕ` so `(2 : ℚ_[2]) ^ (2 * s) * d ∈ ℤ_[2]`, equal to `0` when `‖d‖ ≤ 1`. -/
noncomputable def twistScaleExpQ2 (d : ℚ_[2]) : ℕ :=
  (-d.valuation).toNat

/-- Integrality norm bound for the scaled `p = 2` twist parameter. -/
lemma norm_twistScaledQ2_le_one {d : ℚ_[2]} (hd : d ≠ 0) :
    ‖((2 : ℚ_[2]) ^ twistScaleExpQ2 d) ^ 2 * d‖ ≤ 1 := by
  rw [norm_mul, norm_pow, norm_pow, show (2 : ℚ_[2]) = ((2 : ℕ) : ℚ_[2]) by norm_cast,
    Padic.norm_p, Padic.norm_eq_zpow_neg_valuation hd]
  push_cast
  rw [show ((2 : ℝ)⁻¹ ^ twistScaleExpQ2 d) ^ 2 * (2 : ℝ) ^ (-d.valuation) =
      (2 : ℝ) ^ (-(2 * (twistScaleExpQ2 d : ℤ) + d.valuation)) by
    rw [← pow_mul, ← zpow_natCast, inv_zpow, ← zpow_neg, ← zpow_add₀ (by norm_num)]; congr 1; push_cast; ring]
  exact zpow_le_one_of_nonpos₀ (by norm_num) (by dsimp [twistScaleExpQ2]; omega)

/-- Integrally scaled twist parameter `(2 ^ twistScaleExpQ2 d) ^ 2 * d` in `ℤ_[2]`. -/
noncomputable def twistScaledQ2 (d : ℚ_[2]) (hd : d ≠ 0) : ℤ_[2] :=
  ⟨((2 : ℚ_[2]) ^ twistScaleExpQ2 d) ^ 2 * d, norm_twistScaledQ2_le_one hd⟩

lemma twistScaledQ2_ne_zero (d : ℚ_[2]) (hd : d ≠ 0) : twistScaledQ2 d hd ≠ 0 := fun h0 ↦
  (mul_ne_zero (pow_ne_zero 2 (pow_ne_zero _ (by norm_num))) hd) (congrArg Subtype.val h0)

/-- Canonical isomorphism from the integrally scaled `p = 2` CM twist back to `cmCurve.twistCurve d`. -/
noncomputable def e2Q2Equiv (d : ℚ_[2]) (hd : d ≠ 0) :
    ((cmCurve.twistCurve (twistScaledQ2 d hd)) ⁄ ℚ_[2]).toAffine.Point ≃ₜ+
      (cmCurve.twistCurve d).toAffine.Point :=
  let u : ℚ_[2] := (2 : ℚ_[2]) ^ twistScaleExpQ2 d
  have heq_base : (cmCurve.twistCurve (twistScaledQ2 d hd)) ⁄ ℚ_[2] = cmCurve.twistCurve (u ^ 2 * d) := by
    rw [cmCurve.twistCurve_baseChange]; rfl
  ({ toAddEquiv := AddEquiv.cast (M := fun V : WeierstrassCurve ℚ_[2] ↦ V.toAffine.Point) heq_base
     continuous_toFun := by cases heq_base; exact continuous_id
     continuous_invFun := by cases heq_base; exact continuous_id } :
      ((cmCurve.twistCurve (twistScaledQ2 d hd)) ⁄ ℚ_[2]).toAffine.Point ≃ₜ+
        (cmCurve.twistCurve (u ^ 2 * d)).toAffine.Point).trans
    (twistPointContinuousAddEquiv cmCurve hd rfl (pow_ne_zero _ (by norm_num))).symm

/-- For ANY `d : ℚ_[2]` with `d ≠ 0`, the level-2 formal group subgroup `E²(ℚ_2)` of
`(cmCurve.twistCurve d).toAffine.Point` (equal to `{P = 0 ∨ (1 < ‖x‖ ∧ 2 ≤ v_2(-x/y))}` when
`‖d‖ ≤ 1`). It is open, compact, and topologically isomorphic to `ℤ_[2]`. -/
noncomputable def e2Q2 (d : ℚ_[2]) (hd : d ≠ 0) :
    AddSubgroup (cmCurve.twistCurve d).toAffine.Point :=
  (e2Q2Integral (twistScaledQ2 d hd) (twistScaledQ2_ne_zero d hd)).map
    (e2Q2Equiv d hd).toAddEquiv.toAddMonoidHom

theorem isOpen_e2Q2 (d : ℚ_[2]) (hd : d ≠ 0) :
    IsOpen (e2Q2 d hd : Set (cmCurve.twistCurve d).toAffine.Point) := by
  have := isElliptic_cmTwist_of_ne_zero (twistScaledQ2 d hd) (twistScaledQ2_ne_zero d hd)
  rw [show (e2Q2 d hd : Set (cmCurve.twistCurve d).toAffine.Point) = (e2Q2Equiv d hd).toHomeomorph ''
    (e2Q2Integral (twistScaledQ2 d hd) (twistScaledQ2_ne_zero d hd) : Set _) by ext P; simp [e2Q2]]
  exact (e2Q2Equiv d hd).toHomeomorph.isOpenMap _
    (isOpen_formalGroupLevel (cmCurve.twistCurve (twistScaledQ2 d hd)) 2 (by decide))

/-- Topological group isomorphism `E²_{d}(ℚ_2) ≃ₜ+ ℤ_2` for nonzero `d : ℚ_[2]`. -/
noncomputable def formalGroupE2Q2 (d : ℚ_[2]) (hd : d ≠ 0) :
    e2Q2 d hd ≃ₜ+ ℤ_[2] :=
  have hinv : ∀ P : e2Q2 d hd,
      (e2Q2Equiv d hd).symm P.1 ∈ e2Q2Integral (twistScaledQ2 d hd) (twistScaledQ2_ne_zero d hd) := fun P ↦ by
    obtain ⟨Q, hQ, hQP⟩ := AddSubgroup.mem_map.mp P.2
    rw [← hQP]; change (e2Q2Equiv d hd).symm (e2Q2Equiv d hd Q) ∈ _
    rw [(e2Q2Equiv d hd).symm_apply_apply]; exact hQ
  ({ toFun := fun Q ↦ ⟨e2Q2Equiv d hd Q.1, AddSubgroup.mem_map.mpr ⟨Q.1, Q.2, rfl⟩⟩
     invFun := fun P ↦ ⟨(e2Q2Equiv d hd).symm P.1, hinv P⟩
     left_inv := fun Q ↦ Subtype.ext ((e2Q2Equiv d hd).symm_apply_apply Q.1)
     right_inv := fun P ↦ Subtype.ext ((e2Q2Equiv d hd).apply_symm_apply P.1)
     map_add' := fun Q₁ Q₂ ↦ Subtype.ext (map_add (e2Q2Equiv d hd).toAddEquiv Q₁.1 Q₂.1)
     continuous_toFun := ((e2Q2Equiv d hd).continuous.comp continuous_subtype_val).subtype_mk _
     continuous_invFun := ((e2Q2Equiv d hd).symm.continuous.comp continuous_subtype_val).subtype_mk hinv } :
      e2Q2Integral (twistScaledQ2 d hd) (twistScaledQ2_ne_zero d hd) ≃ₜ+ e2Q2 d hd).symm.trans
    (formalGroupE2Q2Integral (twistScaledQ2 d hd) (twistScaledQ2_ne_zero d hd))

end FormalLogIso

/-! ### Compact Open Subgroup Generator Helper (Lemma 2.4) -/

section OpenSubgroupDensityHelper

/-- The subgroup `p • U` inside `G`, consisting of `{p • u | u ∈ U}`. -/
def smulPrimeSubgroup (p : ℕ) {G : Type*} [AddCommGroup G] (U : AddSubgroup G) :
    AddSubgroup G :=
  U.map { toFun := fun g : G ↦ (p : ℤ) • g, map_zero' := zsmul_zero _, map_add' := fun x y ↦ zsmul_add x y _ }

private lemma smulPrimeSubgroup_le {p : ℕ} {G : Type*} [AddCommGroup G] (U : AddSubgroup G) :
    smulPrimeSubgroup p U ≤ U := by rintro _ ⟨u, hu, rfl⟩; exact U.zsmul_mem hu (p : ℤ)

section SMulPrimeMembership
variable {p : ℕ} [Fact p.Prime] {G : Type*} [AddCommGroup G] [TopologicalSpace G]

private lemma mem_smulPrimeSubgroup_iff (U : AddSubgroup G) (e : U ≃ₜ+ ℤ_[p]) (x : U) :
    (x : G) ∈ smulPrimeSubgroup p U ↔ e x ∈ maximalIdeal ℤ_[p] := by
  simp only [smulPrimeSubgroup, AddSubgroup.mem_map, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [_root_.PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨u, hu, hu_eq⟩
    rw [show x = (p : ℤ) • ⟨u, hu⟩ from Subtype.ext hu_eq.symm, map_zsmul, zsmul_eq_mul, Int.cast_natCast]
    exact ⟨e ⟨u, hu⟩, rfl⟩
  · rintro ⟨z, hz⟩
    have hsub : (p : ℤ) • e.symm z = x := e.injective (by
      rw [map_zsmul, zsmul_eq_mul, Int.cast_natCast, e.apply_symm_apply, hz])
    exact ⟨(e.symm z).1, (e.symm z).2, congrArg Subtype.val hsub⟩

/-- Every element `q ∈ U \ pU` topologically generates `U`. -/
theorem dense_zmultiples_in_U_of_notMem_smulPrime
    (U : AddSubgroup G) (e : U ≃ₜ+ ℤ_[p]) {q : U}
    (hq : (q : G) ∉ smulPrimeSubgroup p U) :
    Dense (Set.range (fun n : ℤ ↦ n • q)) :=
  (dense_range_zsmul_equiv_iff e q).mpr ((dense_range_zsmul_padicInt_iff (e q)).mpr <| by_contra fun h ↦
    hq ((mem_smulPrimeSubgroup_iff U e q).mpr ((IsLocalRing.mem_maximalIdeal (R := ℤ_[p]) (e q)).mpr (mem_nonunits_iff.mpr h))))

section SMulPrimeClopen
variable [IsTopologicalAddGroup G]

/-- When `U` is open in `G` and `e : U ≃ₜ+ ℤ_[p]`, `p • U` is clopen in `G`. -/
theorem isClopen_smulPrimeSubgroup
    (U : AddSubgroup G) (hU_open : IsOpen (U : Set G)) (e : U ≃ₜ+ ℤ_[p]) :
    IsClopen (smulPrimeSubgroup p U : Set G) := by
  have hcl_U : IsClopen {x : U | (x : G) ∈ smulPrimeSubgroup p U} := by
    rw [show {x : U | (x : G) ∈ smulPrimeSubgroup p U} = e ⁻¹' ↑(maximalIdeal ℤ_[p] ^ 1) by
      ext x; rw [pow_one]; exact mem_smulPrimeSubgroup_iff U e x]
    exact (isClopen_maximalIdeal_pow (p := p) 1).preimage e.continuous
  have himg : (smulPrimeSubgroup p U : Set G) = Subtype.val '' {x : U | (x : G) ∈ smulPrimeSubgroup p U} := by
    ext g; simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.exists, SetLike.mem_coe, exists_and_right, exists_eq_right]
    exact ⟨fun hg ↦ ⟨smulPrimeSubgroup_le U hg, hg⟩, fun ⟨_, hg⟩ ↦ hg⟩
  rw [himg]
  exact ⟨(AddSubgroup.isClosed_of_isOpen U hU_open).isClosedEmbedding_subtypeVal.isClosedMap _ hcl_U.isClosed,
    hU_open.isOpenMap_subtype_val _ hcl_U.isOpen⟩

/-- **Compact open subgroup generator helper (Lemma 2.4)**:
Let `Z ≤ G` be a closed subgroup containing an open subgroup `U ≤ Z` with `e : U ≃ₜ+ ℤ_[p]`.
If `T ≤ Z` meets every coset of `p • U` in `Z`, then `T.topologicalClosure = Z`. -/
theorem topologicalClosure_eq_of_surjective_mod_smulPrime
    {Z U T : AddSubgroup G} (hUZ : U ≤ Z) (hTZ : T ≤ Z)
    (hZ_closed : IsClosed (Z : Set G)) (_hU_open : IsOpen (U : Set G)) (e : U ≃ₜ+ ℤ_[p])
    (hsurj : ∀ z ∈ Z, ∃ t ∈ T, z - t ∈ smulPrimeSubgroup p U) :
    T.topologicalClosure = Z := by
  let q₀ : U := e.symm 1
  have hq₀_not : (q₀ : G) ∉ smulPrimeSubgroup p U := by
    rw [mem_smulPrimeSubgroup_iff U e q₀, show e q₀ = 1 from e.apply_symm_apply 1]
    exact Ideal.one_notMem _
  obtain ⟨t, htT, hqt⟩ := hsurj q₀.1 (hUZ q₀.2)
  have htU : t ∈ U := by simpa using U.sub_mem q₀.2 (smulPrimeSubgroup_le U hqt)
  have ht_not : ((⟨t, htU⟩ : U) : G) ∉ smulPrimeSubgroup p U := fun ht_mem ↦
    hq₀_not (by simpa using (smulPrimeSubgroup p U).add_mem hqt ht_mem)
  have hU_le_clos : U ≤ T.topologicalClosure := fun u hu ↦ by
    have hmem_clos : (⟨u, hu⟩ : U) ∈ closure (Set.range (fun n : ℤ ↦ n • (⟨t, htU⟩ : U))) :=
      dense_zmultiples_in_U_of_notMem_smulPrime U e ht_not ⟨u, hu⟩
    have hval_mem := (image_closure_subset_closure_image continuous_subtype_val)
      ⟨⟨u, hu⟩, hmem_clos, rfl⟩
    refine closure_mono ?_ hval_mem
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    exact T.zsmul_mem htT n
  refine le_antisymm ?_ fun z hz ↦ ?_
  · rw [← SetLike.coe_subset_coe, AddSubgroup.topologicalClosure_coe]
    exact hZ_closed.closure_subset_iff.mpr hTZ
  · obtain ⟨t', ht'T, hzt'⟩ := hsurj z hz
    simpa using T.topologicalClosure.add_mem (hU_le_clos (smulPrimeSubgroup_le U hzt'))
      (T.le_topologicalClosure ht'T)

/-- **Coset perturbation helper (Lemma 2.4)**: if `S ⊆ Z` generates a dense subgroup of `Z`
and `S' ⊆ Z` contains a point in `s + pU` for every `s ∈ S`, then `S'` also generates a
dense subgroup of `Z`. -/
theorem topologicalClosure_closure_eq_of_mem_add_smulPrime
    {Z U : AddSubgroup G} (hUZ : U ≤ Z) (hZ_closed : IsClosed (Z : Set G))
    (hU_open : IsOpen (U : Set G)) (e : U ≃ₜ+ ℤ_[p])
    {S S' : Set G} (_hSZ : S ⊆ Z) (hS'Z : S' ⊆ Z)
    (hd : (AddSubgroup.closure S).topologicalClosure = Z)
    (hpert : ∀ s ∈ S, ∃ s' ∈ S', s' - s ∈ smulPrimeSubgroup p U) :
    (AddSubgroup.closure S').topologicalClosure = Z := by
  have hpU_clopen := isClopen_smulPrimeSubgroup U hU_open e
  let T := AddSubgroup.closure S'
  have hTZ : T ≤ Z := AddSubgroup.closure_le (K := Z) |>.mpr hS'Z
  refine topologicalClosure_eq_of_surjective_mod_smulPrime hUZ hTZ hZ_closed hU_open e fun z hz ↦ ?_
  have hnhds : {y : G | z - y ∈ smulPrimeSubgroup p U} ∈ 𝓝 z :=
    (hpU_clopen.isOpen.preimage (continuous_const.sub continuous_id)).mem_nhds (by simp)
  have hz_clos : z ∈ closure (AddSubgroup.closure S : Set G) := by
    rw [← AddSubgroup.topologicalClosure_coe, hd]; exact hz
  obtain ⟨w, hzw, hw⟩ := mem_closure_iff_nhds.mp hz_clos _ hnhds
  have hmod : ∀ x ∈ AddSubgroup.closure S, ∃ t ∈ T, t - x ∈ smulPrimeSubgroup p U := by
    intro x hx
    induction hx using AddSubgroup.closure_induction with
    | mem s hs => obtain ⟨s', hs'S', hdiff⟩ := hpert s hs; exact ⟨s', AddSubgroup.subset_closure hs'S', hdiff⟩
    | zero => exact ⟨0, T.zero_mem, by simp⟩
    | add x y _ _ hx' hy' =>
      obtain ⟨tx, htx, hdx⟩ := hx'; obtain ⟨ty, hty, hdy⟩ := hy'
      exact ⟨tx + ty, T.add_mem htx hty, by simpa [add_sub_add_comm] using (smulPrimeSubgroup p U).add_mem hdx hdy⟩
    | neg x _ hx' =>
      obtain ⟨tx, htx, hdx⟩ := hx'
      exact ⟨-tx, T.neg_mem htx, by simpa [sub_neg_eq_add, neg_add_eq_sub] using (smulPrimeSubgroup p U).neg_mem hdx⟩
  obtain ⟨t, htT, htw⟩ := hmod w hw
  exact ⟨t, htT, by simpa [sub_sub_sub_cancel_right] using (smulPrimeSubgroup p U).sub_mem hzw htw⟩

/-- Single-generator open-neighborhood density: if `P₀ ∈ Z` topologically generates `Z` and
`P ∈ P₀ + p • U`, then `P` also topologically generates `Z`. -/
theorem dense_zmultiples_of_mem_add_smulPrime
    {Z U : AddSubgroup G} (hUZ : U ≤ Z) (hZ_closed : IsClosed (Z : Set G))
    (hU_open : IsOpen (U : Set G)) (e : U ≃ₜ+ ℤ_[p])
    {P₀ P : G} (hP₀Z : P₀ ∈ Z) (hPZ : P ∈ Z)
    (hd : (AddSubgroup.zmultiples P₀).topologicalClosure = Z)
    (hpert : P - P₀ ∈ smulPrimeSubgroup p U) :
    (AddSubgroup.zmultiples P).topologicalClosure = Z := by
  have hS : (AddSubgroup.closure ({P₀} : Set G)).topologicalClosure = Z := by
    simpa [AddSubgroup.zmultiples_eq_closure] using hd
  have hS' := topologicalClosure_closure_eq_of_mem_add_smulPrime hUZ hZ_closed hU_open e
    (Set.singleton_subset_iff.mpr hP₀Z) (Set.singleton_subset_iff.mpr hPZ) hS
    (fun s hs ↦ ⟨P, rfl, by simpa [Set.mem_singleton_iff.mp hs] using hpert⟩)
  simpa [AddSubgroup.zmultiples_eq_closure] using hS'

end SMulPrimeClopen

end SMulPrimeMembership

end OpenSubgroupDensityHelper

end ReductionAndFormalGroup

/-! ## Section 4: Non-CM Curves Have `E.a ≠ 0 ∧ E.b ≠ 0` -/

section NonCM

/-- Any non-CM short-Weierstrass elliptic model `y² = x³ + ax + b` over `ℤ` has both
`E.a ≠ 0` and `E.b ≠ 0`. -/
theorem nonCM_imp_ab_ne_zero (E : EllipticModelℤ) (h : E.IsNonCM) :
    E.a ≠ 0 ∧ E.b ≠ 0 := by
  constructor
  · intro ha
    apply h
    let W := E.toWeierstrassCurve ℚ
    let L := SeparableClosure ℚ
    have : (W.baseChange L).IsElliptic := by
      simpa [W, EllipticModelℤ.toWeierstrassCurve_baseChange] using E.isElliptic_of_charZero (K := L)
    have : NeZero ((2 : ℕ) : L) := ⟨by norm_num⟩
    obtain ⟨s, hs⟩ := IsSepClosed.exists_pow_nat_eq (-3 : L) 2
    let ζ : L := (-1 + s) / 2
    have hζ_quad : ζ ^ 2 + ζ + 1 = 0 := by dsimp [ζ]; field_simp; linear_combination hs
    have hζ3 : ζ ^ 3 = 1 := sub_eq_zero.mp (by rw [show ζ ^ 3 - 1 = (ζ - 1) * (ζ ^ 2 + ζ + 1) by ring, hζ_quad, mul_zero])
    have hζ0 : ζ ≠ 0 := fun h0 ↦ by rw [h0, zero_pow (by decide)] at hζ3; exact zero_ne_one hζ3
    have hinv6 : (ζ⁻¹) ^ 6 = 1 := by rw [inv_pow, show ζ ^ 6 = (ζ ^ 3) ^ 2 by ring, hζ3, one_pow, inv_one]
    let C : WeierstrassCurve.VariableChange L := ⟨Units.mk0 ζ hζ0, 0, 0, 0⟩
    have hC : C • (W.baseChange L).toAffine = (W.baseChange L).toAffine := by
      ext <;> simp [C, W, EllipticModelℤ.toWeierstrassCurve, ha, WeierstrassCurve.variableChange_def, hinv6]
    let φ : W.GeometricEnd :=
      TauCeti.Isogeny.Hom.ofIsogeny (TauCeti.Isogeny.variableChangeIsogeny C hC)
    rw [WeierstrassCurve.hasGeometricCM_iff]
    refine ⟨φ, fun ⟨n, hn⟩ ↦ ?_⟩
    have hpb_φ : φ.pullbackDifferential
        (WeierstrassCurve.Affine.invariantDifferential (W.baseChange L).toAffine) =
        ζ • WeierstrassCurve.Affine.invariantDifferential (W.baseChange L).toAffine := by
      rw [TauCeti.Isogeny.Hom.pullbackDifferential_ofIsogeny,
        TauCeti.Isogeny.pullbackDifferential_variableChangeIsogeny_invariantDifferential]; rfl
    have hpb_n : ((n : W.GeometricEnd)).pullbackDifferential
        (WeierstrassCurve.Affine.invariantDifferential (W.baseChange L).toAffine) =
        (n : L) • WeierstrassCurve.Affine.invariantDifferential (W.baseChange L).toAffine := by
      rw [← zsmul_one, TauCeti.Isogeny.Hom.one_def,
        TauCeti.Isogeny.Hom.pullbackDifferential_zsmul_id_invariantDifferential, Int.cast_smul_eq_zsmul]
    have h_eq : ζ • WeierstrassCurve.Affine.invariantDifferential (W.baseChange L).toAffine =
        (n : L) • WeierstrassCurve.Affine.invariantDifferential (W.baseChange L).toAffine := by
      rw [← hpb_φ, ← hn, hpb_n]
    have hζn : ζ = (n : L) := smul_left_injective L
      (WeierstrassCurve.Affine.invariantDifferential_ne_zero _) h_eq
    have hquad_z : n ^ 2 + n + 1 = 0 := Int.cast_injective (α := L) <| by
      simpa [← hζn] using hζ_quad
    nlinarith
  · intro hb; apply h
    have : (E.toWeierstrassCurve ℚ).IsShortNF := ⟨rfl, rfl, rfl⟩
    exact (E.toWeierstrassCurve ℚ).hasGeometricCM_of_a₆_eq_zero (by simp [EllipticModelℤ.toWeierstrassCurve, hb])

end NonCM

end Kummer
