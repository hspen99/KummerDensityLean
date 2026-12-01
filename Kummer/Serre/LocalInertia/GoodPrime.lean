/-
Copyright (c) 2026 Kummer Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Kummer.Serre.LocalInertia.SupersingularInertia
public import Kummer.Serre.Dickson
public import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.OrdinaryReduction
public import TauCeti.NumberTheory.ClassFieldTheory.Local.ExplicitCyclotomicSymbol.ArtinMap
public import TauCeti.NumberTheory.ClassFieldTheory.Local.Unramified
public import TauCeti.NumberTheory.LocalField.Padic

import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.RingTheory.AdjoinRoot
import TauCeti.AlgebraicGeometry.EllipticCurve.IntegralModel
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.CenterFinTwo

/-!
# Local inertia dichotomy at primes of good reduction

Combines `ordinary_inertia_upper_triangular` (`FormalGroupTorsion.lean`) and
`supersingular_inertia_nonSplitCartan` (`SupersingularInertia.lean`) at primes of good reduction
of an `EllipticModelℤ`, together with the resulting exclusion lemmas for global Galois images in
Borel and Cartan normalizer subgroups (`Dickson.lean`).
-/

public section

noncomputable section

namespace Kummer.Serre

open WeierstrassCurve ValuativeRel IsLocalRing IsDedekindDomain
open scoped Classical Pointwise

section EllipticModelGoodPrime

/-- The `p`-adic local cyclotomic character restricts to a surjection `I_{ℚ_p} ↠ ℤ_pˣ`
via the local Artin map on `ℤ_pˣ`. -/
theorem surjective_localCyclotomicCharacter_on_inertia (p : ℕ) [Fact p.Prime] (u : ℤ_[p]ˣ) :
    ∃ σ ∈ TauCeti.inertiaSubgroup ℚ_[p], TauCeti.localCyclotomicCharacter p ℚ_[p] σ = u := by
  let x : ℚ_[p]ˣ := Units.map (algebraMap ℤ_[p] ℚ_[p]).toMonoidHom u⁻¹
  obtain ⟨σ, hσ⟩ := QuotientGroup.mk_surjective (TauCeti.ClassFieldTheory.artinMap ℚ_[p] x)
  refine ⟨σ, TauCeti.ClassFieldTheory.mem_inertiaSubgroup_of_mk_eq_artinMap ℚ_[p] x ?_ σ hσ, ?_⟩
  · exact TauCeti.Padic.valuation_eq_one_of_coe_eq (u := u⁻¹) rfl
  · rw [TauCeti.ClassFieldTheory.localCyclotomicCharacter_artinMap_padic p u⁻¹ σ hσ, inv_inv]

/-- If `E` has good reduction at `p` (`p ∤ E.discr`), then the minimal model of `E / ℚ_[p]` over
`𝒪[ℚ_[p]]` has good reduction. -/
theorem hasGoodReduction_minimal_baseChange_of_hasGoodReductionAt (E : EllipticModelℤ)
    {p : ℕ} [Fact p.Prime] (hgood : E.HasGoodReductionAt p) :
    (((E.toWeierstrassCurve ℚ).baseChange ℚ_[p]).minimal 𝒪[ℚ_[p]]).HasGoodReduction 𝒪[ℚ_[p]] := by
  rw [E.toWeierstrassCurve_baseChange ℚ ℚ_[p]]
  have : IsIntegral 𝒪[ℚ_[p]] (E.toWeierstrassCurve ℚ_[p]) :=
    ⟨E.toWeierstrassCurve 𝒪[ℚ_[p]], E.toWeierstrassCurve_baseChange 𝒪[ℚ_[p]] ℚ_[p]⟩
  have hI : integralModel 𝒪[ℚ_[p]] (E.toWeierstrassCurve ℚ_[p]) =
      E.toWeierstrassCurve 𝒪[ℚ_[p]] :=
    integralModel_eq_of_baseChange_eq (E.toWeierstrassCurve_baseChange 𝒪[ℚ_[p]] ℚ_[p])
  have hΔ : IsUnit (integralModel 𝒪[ℚ_[p]] (E.toWeierstrassCurve ℚ_[p])).Δ := by
    rw [hI, E.toWeierstrassCurve_Δ]
    exact _root_.Padic.isUnit_intCast_integerRing hgood.2
  exact ((hasGoodReduction_iff_isUnit_integralModel_Δ 𝒪[ℚ_[p]] _).mpr hΔ).hasGoodReduction_minimal

/-- At a good odd prime `p ≥ 3`, the local inertia representation `I_p → GL₂(𝔽_p)` is conjugate
either to the tame ordinary upper-triangular family `(χ_{cyc}, 1; 0, 1)` or to the full non-split
Cartan subgroup `nonSplitCartan p d hd`. -/
theorem good_inertia_dichotomy (E : EllipticModelℤ)
    (p : ℕ) [Fact p.Prime] (hp3 : 3 ≤ p) (hgood : E.HasGoodReductionAt p)
    (d : ZMod p) (hd : ¬ IsSquare d)
    (ι : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure ℚ_[p])
    (b : Module.Basis (Fin 2) (ZMod p)
      (AddSubgroup.torsionBy ((E.toWeierstrassCurve ℚ) ⁄ (AlgebraicClosure ℚ)).toAffine.Point (p : ℤ))) :
    (∃ g : GL (Fin 2) (ZMod p), ∀ σ ∈ TauCeti.inertiaSubgroup ℚ_[p],
      (g * localGalRepGL (E.toWeierstrassCurve ℚ) p b ι σ * g⁻¹).val 1 0 = 0 ∧
      (g * localGalRepGL (E.toWeierstrassCurve ℚ) p b ι σ * g⁻¹).val 1 1 = 1 ∧
      (g * localGalRepGL (E.toWeierstrassCurve ℚ) p b ι σ * g⁻¹).val 0 0 =
        PadicInt.toZMod (TauCeti.localCyclotomicCharacter p ℚ_[p] σ)) ∨
    (∃ g : GL (Fin 2) (ZMod p),
      (∀ σ ∈ TauCeti.inertiaSubgroup ℚ_[p],
        g * localGalRepGL (E.toWeierstrassCurve ℚ) p b ι σ * g⁻¹ ∈ nonSplitCartan p d hd) ∧
      (∀ M ∈ nonSplitCartan p d hd,
        ∃ σ ∈ TauCeti.inertiaSubgroup ℚ_[p],
          g * localGalRepGL (E.toWeierstrassCurve ℚ) p b ι σ * g⁻¹ = M)) := by
  have hmin := hasGoodReduction_minimal_baseChange_of_hasGoodReductionAt E hgood
  rcases hmin.hasGoodOrdinaryReduction_or_hasGoodSupersingularReduction p with hord | hss
  · exact Or.inl (ordinary_inertia_upper_triangular (E.toWeierstrassCurve ℚ) p ι hord b)
  · exact Or.inr (supersingular_inertia_nonSplitCartan (E.toWeierstrassCurve ℚ) p hp3 d hd ι hss b)

end EllipticModelGoodPrime

section PGLHelpers

private lemma zmod_units_lift_padicInt {p : ℕ} [Fact p.Prime] (a : (ZMod p)ˣ) :
    ∃ u : ℤ_[p]ˣ, PadicInt.toZMod (u : ℤ_[p]) = a.1 := by
  have h_ndvd : ¬ ((p : ℤ) ∣ (a.1.val : ℤ)) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp
  let u₀ : ℤ_[p] := (_root_.Padic.integerRingEquiv p) ((a.1.val : ℤ) : 𝒪[ℚ_[p]])
  have hu₀_unit : IsUnit u₀ :=
    (_root_.Padic.isUnit_intCast_integerRing h_ndvd).map (_root_.Padic.integerRingEquiv p).toRingHom
  exact ⟨hu₀_unit.unit, by simp [u₀]⟩

private lemma upperTriangular_pow_entries {R : Type*} [CommRing R]
    (M : GL (Fin 2) R) (h10 : (M : Matrix (Fin 2) (Fin 2) R) 1 0 = 0)
    (h11 : (M : Matrix (Fin 2) (Fin 2) R) 1 1 = 1) (n : ℕ) :
    ((M ^ n : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 0 0 = (M 0 0) ^ n ∧
    ((M ^ n : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 1 1 = 1 ∧
    ((M ^ n : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 1 0 = 0 ∧
    ((M ^ n : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 0 1 =
      (∑ i ∈ Finset.range n, (M 0 0) ^ i) * M 0 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rcases ih with ⟨ih00, ih11, ih10, ih01⟩
    rw [pow_succ, Units.val_mul]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, ih00, ih01, h10, mul_zero, add_zero, pow_succ]
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, ih10, ih11, h11, zero_mul, one_mul, zero_add]
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, ih10, ih11, h10, zero_mul, mul_zero, add_zero]
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, ih00, ih01, h11, Finset.sum_range_succ]
      ring

private lemma projGenLinGroup_mk_conj {R : Type*} [CommRing R] (g x : GL (Fin 2) R) :
    orderOf (Matrix.ProjGenLinGroup.mk (g * x * g⁻¹)) = orderOf (Matrix.ProjGenLinGroup.mk x) := by
  rw [map_mul, map_mul, map_inv]
  exact orderOf_injective (MulAut.conj (Matrix.ProjGenLinGroup.mk g)).toMonoidHom
    (MulAut.conj (Matrix.ProjGenLinGroup.mk g)).injective _

private lemma orderOf_proj_ordinary_elt {p : ℕ} [hp : Fact p.Prime] (_hp3 : 3 ≤ p)
    (M : GL (Fin 2) (ZMod p)) (h10 : (M : Matrix (Fin 2) (Fin 2) (ZMod p)) 1 0 = 0)
    (h11 : (M : Matrix (Fin 2) (Fin 2) (ZMod p)) 1 1 = 1)
    (a : (ZMod p)ˣ) (ha : ∀ b : (ZMod p)ˣ, b ∈ Subgroup.zpowers a)
    (h00 : (M : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 0 = a.1) :
    orderOf (Matrix.ProjGenLinGroup.mk M) = p - 1 := by
  have hord_a : orderOf a = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers ha, Nat.card_eq_fintype_card, ZMod.card_units]
  have ha_ne1 : a.1 ≠ 1 := fun h1 ↦ by
    have ha1 : a = 1 := Units.ext h1
    rw [ha1, orderOf_one] at hord_a
    omega
  have hpow_p1 : Matrix.ProjGenLinGroup.mk M ^ (p - 1) = 1 := by
    rw [← map_pow, Matrix.ProjGenLinGroup.mk_eq_one,
      Matrix.GeneralLinearGroup.mem_center_iff_entries]
    rcases upperTriangular_pow_entries M h10 h11 (p - 1) with ⟨hp00, hp11, hp10, hp01⟩
    have ha_p1 : a.1 ^ (p - 1) = 1 := congrArg Units.val (hord_a ▸ pow_orderOf_eq_one a)
    have hsum0 : ∑ i ∈ Finset.range (p - 1), M 0 0 ^ i = 0 := by
      apply mul_left_cancel₀ (sub_ne_zero.mpr ha_ne1)
      simp_rw [h00]
      rw [mul_zero, mul_geom_sum, ha_p1, sub_self]
    refine ⟨by rw [hp01, hsum0, zero_mul], hp10, by rw [hp00, hp11, h00, ha_p1]⟩
  refine (orderOf_eq_iff (Nat.sub_pos_of_lt hp.out.one_lt)).mpr ⟨hpow_p1, fun n hn hlt hpow_n ↦ ?_⟩
  rw [← map_pow, Matrix.ProjGenLinGroup.mk_eq_one,
    Matrix.GeneralLinearGroup.mem_center_iff_entries] at hpow_n
  rcases upperTriangular_pow_entries M h10 h11 n with ⟨hn00, hn11, _, _⟩
  have hdvd : p - 1 ∣ n := by
    rw [← hord_a, orderOf_dvd_iff_pow_eq_one]
    exact Units.ext (by
      simp only [Units.val_pow_eq_pow_val, Units.val_one]
      rw [← h00, ← hn00, hpow_n.2.2, hn11])
  exact Nat.not_dvd_of_pos_of_lt hlt hn hdvd

private lemma irreducible_X_sq_sub_C_zmod {p : ℕ} [Fact p.Prime]
    (d : ZMod p) (hd : ¬ IsSquare d) :
    Irreducible (Polynomial.X ^ 2 - Polynomial.C d : Polynomial (ZMod p)) := by
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot ?_ fun r hr ↦ hd ⟨r, ?_⟩
  · rw [Finset.mem_Icc, Polynomial.natDegree_X_pow_sub_C]
    norm_num
  · rw [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C, sub_eq_zero] at hr
    simpa [sq] using hr.symm

private lemma exists_nonSplitCartan_proj_order {p : ℕ} [hp : Fact p.Prime] (_hp3 : 3 ≤ p)
    (d : ZMod p) (hd : ¬ IsSquare d) :
    ∃ M ∈ nonSplitCartan p d hd, orderOf (Matrix.ProjGenLinGroup.mk M) = p + 1 := by
  let P : Polynomial (ZMod p) := Polynomial.X ^ 2 - Polynomial.C d
  have hP_irred : Irreducible P := irreducible_X_sq_sub_C_zmod d hd
  have : Fact (Irreducible P) := ⟨hP_irred⟩
  let K := AdjoinRoot P
  let δ : K := AdjoinRoot.root P
  have hP_deg : P.natDegree = 2 := by simp [P]
  have hP_ne : P ≠ 0 := hP_irred.ne_zero
  let pb : Module.Basis (Fin 2) (ZMod p) K :=
    (AdjoinRoot.powerBasis hP_ne).basis.reindex
      ((finCongr ((AdjoinRoot.powerBasis_dim hP_ne).trans hP_deg)).trans (Equiv.swap 0 1))
  have hcard_K : Nat.card K = p ^ 2 := by
    rw [Nat.card_congr (pb.repr.toEquiv.trans Finsupp.equivFunOnFinite),
      Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have hfinite_K : Finite K :=
    Nat.finite_of_card_ne_zero (by rw [hcard_K]; exact pow_ne_zero 2 hp.out.ne_zero)
  have hpb0 : pb 0 = δ := by
    rw [Module.Basis.coe_reindex, Function.comp_apply, PowerBasis.basis_eq_pow]
    simp [δ, AdjoinRoot.powerBasis_gen]
  have hpb1 : pb 1 = 1 := by
    rw [Module.Basis.coe_reindex, Function.comp_apply, PowerBasis.basis_eq_pow]
    simp
  have hδ_sq : δ ^ 2 = algebraMap (ZMod p) K d := by
    have h0 := AdjoinRoot.eval₂_root P
    simp only [P, Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X,
      Polynomial.eval₂_C] at h0
    exact sub_eq_zero.mp h0
  let φAlg : K →ₐ[ZMod p] Matrix (Fin 2) (Fin 2) (ZMod p) :=
    (LinearMap.toMatrixAlgEquiv pb).toAlgHom.comp (Algebra.lmul (ZMod p) K)
  let φ : K →+* Matrix (Fin 2) (Fin 2) (ZMod p) := φAlg.toRingHom
  have hφ_coords (x : K) :
      x = algebraMap (ZMod p) K (pb.repr x 1) + algebraMap (ZMod p) K (pb.repr x 0) * δ ∧
      φ x = !![pb.repr x 1, pb.repr x 0; d * pb.repr x 0, pb.repr x 1] := by
    have hsum := (pb.sum_repr x).symm
    rw [Fin.sum_univ_two, hpb0, hpb1, Algebra.smul_def, Algebra.smul_def, mul_one, add_comm] at hsum
    exact ⟨hsum, toMatrix_lmul_sq_eq pb (hpb0 ▸ hδ_sq) hpb1 x⟩
  have hrange_zmod (y : K) : y ^ (p - 1) = 1 ↔ ∃ a : (ZMod p)ˣ, y = algebraMap (ZMod p) K a.1 := by
    constructor
    · intro hy
      classical
      have := Fintype.ofFinite K
      let f : Polynomial K := Polynomial.X ^ (p - 1) - Polynomial.C 1
      have hf0' : Polynomial.X ^ (p - 1) - (1 : Polynomial K) ≠ 0 := by
        simpa [f] using Polynomial.X_pow_sub_C_ne_zero (Nat.sub_pos_of_lt hp.out.one_lt) (1 : K)
      let s : Finset K := (Finset.univ : Finset (ZMod p)ˣ).image (fun a ↦ algebraMap (ZMod p) K a.1)
      have hs_sub : s ⊆ f.roots.toFinset := fun z hz ↦ by
        obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hz
        have ha_p1 : (a.1 : ZMod p) ^ (p - 1) = 1 :=
          congrArg Units.val (ZMod.card_units p ▸ pow_card_eq_one (x := a))
        simp [f, hf0', ← map_pow, ha_p1]
      have hs_card : s.card = p - 1 := by
        rw [Finset.card_image_of_injective _
          (fun a b hab ↦ Units.ext ((algebraMap (ZMod p) K).injective hab)),
          Finset.card_univ, ZMod.card_units]
      have hdeg : f.natDegree ≤ p - 1 := by
        rw [Polynomial.natDegree_sub_C, Polynomial.natDegree_X_pow]
      have heq := Finset.eq_of_subset_of_card_le hs_sub
        (hs_card ▸ (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' f).trans hdeg))
      have hy_mem : y ∈ s := by rw [heq]; simp [f, hf0', hy]
      obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hy_mem
      exact ⟨a, ha.symm⟩
    · rintro ⟨a, rfl⟩
      have ha_p1 : (a.1 : ZMod p) ^ (p - 1) = 1 :=
        congrArg Units.val (ZMod.card_units p ▸ pow_card_eq_one (x := a))
      rw [← map_pow, ha_p1, map_one]
  obtain ⟨u, hu⟩ := IsCyclic.exists_generator (α := Kˣ)
  have hcard_Ku : Nat.card Kˣ = p ^ 2 - 1 := by
    have := Fintype.ofFinite K
    rw [Nat.card_eq_fintype_card, Fintype.card_units, ← Nat.card_eq_fintype_card, hcard_K]
  have hord_u : orderOf u = p ^ 2 - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hu, hcard_Ku]
  let M : GL (Fin 2) (ZMod p) := Units.map φ.toMonoidHom u
  refine ⟨M, ?_, ?_⟩
  · rw [mem_nonSplitCartan_iff]
    change (φ u.1) 0 0 = (φ u.1) 1 1 ∧ (φ u.1) 1 0 = d * (φ u.1) 0 1
    rw [(hφ_coords u.1).2]
    simp
  · have hp_fact : p ^ 2 - 1 = (p + 1) * (p - 1) := by
      zify [Nat.one_le_pow 2 p hp.out.pos, hp.out.one_lt.le]; ring
    have hM_pow_val (k : ℕ) :
        ((M ^ k : GL (Fin 2) (ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)) = φ ((u ^ k).1 : K) := by
      simp [M, ← map_pow]
    have hpow_p1 : Matrix.ProjGenLinGroup.mk M ^ (p + 1) = 1 := by
      rw [← map_pow, Matrix.ProjGenLinGroup.mk_eq_one,
        Matrix.GeneralLinearGroup.mem_center_iff_entries]
      have hu_p1 : ((u ^ (p + 1)).1 : K) ^ (p - 1) = 1 := by
        have h1 : (u ^ (p + 1)) ^ (p - 1) = 1 := by
          rw [← pow_mul, ← hp_fact, ← hord_u, pow_orderOf_eq_one]
        exact congrArg Units.val h1
      obtain ⟨a, ha⟩ := (hrange_zmod _).mp hu_p1
      have hM_pow : ((M ^ (p + 1) : GL (Fin 2) (ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)) =
          algebraMap (ZMod p) (Matrix (Fin 2) (Fin 2) (ZMod p)) a.1 := by
        rw [hM_pow_val (p + 1), ha]
        exact φAlg.commutes a.1
      rw [hM_pow]
      simp [Matrix.algebraMap_eq_diagonal]
    refine (orderOf_eq_iff (Nat.succ_pos p)).mpr ⟨hpow_p1, fun n hn hlt hpow_n ↦ ?_⟩
    rw [← map_pow, Matrix.ProjGenLinGroup.mk_eq_one,
      Matrix.GeneralLinearGroup.mem_center_iff_entries] at hpow_n
    rcases hφ_coords ((u ^ n).1 : K) with ⟨hcomp, hφun⟩
    have hb0 : pb.repr ((u ^ n).1 : K) 0 = 0 := by
      have h01 : (φ ((u ^ n).1 : K)) 0 1 = 0 := (hM_pow_val n) ▸ hpow_n.1
      rw [hφun] at h01
      simpa using h01
    have hua : ((u ^ n).1 : K) = algebraMap (ZMod p) K (pb.repr ((u ^ n).1 : K) 1) := by
      conv_lhs => rw [hcomp]
      rw [hb0, map_zero, zero_mul, add_zero]
    have ha0 : pb.repr ((u ^ n).1 : K) 1 ≠ 0 := fun h0 ↦
      (u ^ n).ne_zero (by rw [h0, map_zero] at hua; exact hua)
    have hu_pow : (u ^ n) ^ (p - 1) = 1 := Units.ext <| by
      change ((u ^ n).1 : K) ^ (p - 1) = 1
      exact (hrange_zmod _).mpr ⟨Units.mk0 _ ha0, hua⟩
    rw [← pow_mul] at hu_pow
    have hdvd : (p + 1) * (p - 1) ∣ n * (p - 1) := by
      rw [← hp_fact, ← hord_u]
      exact orderOf_dvd_iff_pow_eq_one.mpr hu_pow
    exact Nat.not_dvd_of_pos_of_lt hlt hn
      ((Nat.mul_dvd_mul_iff_right (Nat.sub_pos_of_lt hp.out.one_lt)).mp hdvd)

private lemma exists_proj_order_add_one_of_supersingular (E : EllipticModelℤ)
    {p : ℕ} [hp : Fact p.Prime] (hp3 : 3 ≤ p)
    (hss : (((E.toWeierstrassCurve ℚ).baseChange ℚ_[p]).minimal 𝒪[ℚ_[p]]).HasGoodSupersingularReduction
      𝒪[ℚ_[p]] p)
    (b : Module.Basis (Fin 2) (ZMod p)
      (AddSubgroup.torsionBy ((E.toWeierstrassCurve ℚ) ⁄ (AlgebraicClosure ℚ)).toAffine.Point (p : ℤ))) :
    ∃ x ∈ (galRepGL (E.toWeierstrassCurve ℚ) p b).range,
      orderOf (Matrix.ProjGenLinGroup.mk x) = p + 1 := by
  let ι : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure ℚ_[p] :=
    IsAlgClosed.lift (M := AlgebraicClosure ℚ_[p])
  obtain ⟨d, hd⟩ := exists_not_isSquare_zmod hp3
  obtain ⟨g₀, _, hsurj⟩ := supersingular_inertia_nonSplitCartan
    (E.toWeierstrassCurve ℚ) p hp3 d hd ι hss b
  obtain ⟨M, hM, hord⟩ := exists_nonSplitCartan_proj_order hp3 d hd
  obtain ⟨σ, _, hσM⟩ := hsurj M hM
  let x := localGalRepGL (E.toWeierstrassCurve ℚ) p b ι σ
  refine ⟨x, ⟨restrictAlgEquivFromLocal ι σ, rfl⟩, ?_⟩
  rw [← projGenLinGroup_mk_conj g₀ x, hσM, hord]

/-- At every good odd prime `p ≥ 3`, the projective mod-`p` image contains an element of order
`p - 1` (if ordinary) or `p + 1` (if supersingular). -/
theorem good_prime_exists_proj_order_p_sub_one_or_add_one (E : EllipticModelℤ)
    (p : ℕ) [hp : Fact p.Prime] (hp3 : 3 ≤ p) (hgood : E.HasGoodReductionAt p)
    (b : Module.Basis (Fin 2) (ZMod p)
      (AddSubgroup.torsionBy ((E.toWeierstrassCurve ℚ) ⁄ (AlgebraicClosure ℚ)).toAffine.Point (p : ℤ))) :
    ∃ x ∈ (galRepGL (E.toWeierstrassCurve ℚ) p b).range,
      orderOf (Matrix.ProjGenLinGroup.mk x) = p - 1 ∨
      orderOf (Matrix.ProjGenLinGroup.mk x) = p + 1 := by
  have hmin := hasGoodReduction_minimal_baseChange_of_hasGoodReductionAt E hgood
  rcases hmin.hasGoodOrdinaryReduction_or_hasGoodSupersingularReduction p with hord | hss
  · let ι : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure ℚ_[p] :=
      IsAlgClosed.lift (M := AlgebraicClosure ℚ_[p])
    obtain ⟨g, hg⟩ := ordinary_inertia_upper_triangular (E.toWeierstrassCurve ℚ) p ι hord b
    obtain ⟨a, ha⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
    obtain ⟨u, hu⟩ := zmod_units_lift_padicInt a
    obtain ⟨σ, hσ, hχ⟩ := surjective_localCyclotomicCharacter_on_inertia p u
    have ⟨h10, h11, h00⟩ := hg σ hσ
    let x := localGalRepGL (E.toWeierstrassCurve ℚ) p b ι σ
    refine ⟨x, ⟨restrictAlgEquivFromLocal ι σ, rfl⟩, Or.inl ?_⟩
    rw [← projGenLinGroup_mk_conj g x]
    exact orderOf_proj_ordinary_elt hp3 (g * x * g⁻¹) h10 h11 a ha (by rw [h00, hχ, hu])
  · obtain ⟨x, hx, hord⟩ := exists_proj_order_add_one_of_supersingular E hp3 hss b
    exact ⟨x, hx, Or.inr hord⟩

private lemma natCard_map_proj_mul_sub_one {p : ℕ} [Fact p.Prime]
    (H : Subgroup (GL (Fin 2) (ZMod p)))
    (hscalar : ∀ u : (ZMod p)ˣ, Matrix.GeneralLinearGroup.scalar (Fin 2) u ∈ H) :
    Nat.card (H.map Matrix.ProjGenLinGroup.mk) * (p - 1) = Nat.card H := by
  let f : H →* H.map Matrix.ProjGenLinGroup.mk := Matrix.ProjGenLinGroup.mk.subgroupMap H
  have hiso := QuotientGroup.quotientKerEquivOfSurjective f
    (MonoidHom.subgroupMap_surjective Matrix.ProjGenLinGroup.mk H)
  let φ_ker : (ZMod p)ˣ →* f.ker :=
    { toFun := fun u ↦ ⟨⟨Matrix.GeneralLinearGroup.scalar (Fin 2) u, hscalar u⟩,
        Subtype.ext (Matrix.ProjGenLinGroup.mk_scalar u)⟩
      map_one' := Subtype.ext (Subtype.ext (map_one _))
      map_mul' := fun a b ↦ Subtype.ext (Subtype.ext (map_mul _ a b)) }
  have hφ_bij : Function.Bijective φ_ker := by
    refine ⟨fun a b hab ↦ Units.ext (by simpa [φ_ker] using congrFun (congrFun (congrArg
      (fun x : f.ker ↦ (x.1.1 : Matrix (Fin 2) (Fin 2) (ZMod p))) hab) 0) 0), fun ⟨⟨g, _⟩, hker⟩ ↦ ?_⟩
    have hsc : g ∈ Subgroup.center (GL (Fin 2) (ZMod p)) :=
      Matrix.ProjGenLinGroup.mk_eq_one.mp (congrArg Subtype.val hker)
    rw [Matrix.GeneralLinearGroup.mem_center_iff_entries] at hsc
    refine ⟨Units.mk0 (g 0 0) (fun h0 ↦ g.det_ne_zero (by rw [Matrix.det_fin_two, h0, hsc.1]; ring)),
      Subtype.ext (Subtype.ext (Units.ext ?_))⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [φ_ker, hsc.1, hsc.2.1, hsc.2.2]
  have hker_card : Nat.card f.ker = p - 1 := by
    rw [← Nat.card_congr (Equiv.ofBijective φ_ker hφ_bij), Nat.card_eq_fintype_card, ZMod.card_units]
  rw [← hker_card, ← Nat.card_congr hiso.toEquiv,
    ← Subgroup.card_eq_card_quotient_mul_card_subgroup f.ker]

private lemma natCard_borel_pgl (p : ℕ) [Fact p.Prime] :
    Nat.card ((TauCeti.GL2Borel (ZMod p)).map Matrix.ProjGenLinGroup.mk) = p * (p - 1) := by
  have hmul := natCard_map_proj_mul_sub_one (TauCeti.GL2Borel (ZMod p))
    (TauCeti.GL2Borel.scalar_mem (ZMod p))
  rw [TauCeti.GL2Borel.card_eq, ZMod.card] at hmul
  exact Nat.eq_of_mul_eq_mul_right (Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt)
    (by rw [hmul]; ring)

private lemma natCard_splitCartanNormalizer_pgl_dvd (p : ℕ) [hp : Fact p.Prime] :
    Nat.card ((splitCartanNormalizer p).map Matrix.ProjGenLinGroup.mk) ∣ 2 * (p - 1) := by
  have hsp_card : Nat.card (splitCartan p) = (p - 1) ^ 2 := by
    let eqv : splitCartan p ≃ (ZMod p)ˣ × (ZMod p)ˣ :=
      { toFun := fun g ↦
          (Units.mk0 (g.1 0 0) (fun h0 ↦ g.1.det_ne_zero (by
            rw [Matrix.det_fin_two, h0, (mem_splitCartan_iff.mp g.2).1]; ring)),
           Units.mk0 (g.1 1 1) (fun h0 ↦ g.1.det_ne_zero (by
            rw [Matrix.det_fin_two, h0, (mem_splitCartan_iff.mp g.2).1]; ring)))
        invFun := fun (a, d) ↦
          ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero !![a.1, 0; 0, d.1]
            (by simp [a.ne_zero, d.ne_zero]), mem_splitCartan_iff.mpr ⟨by simp, by simp⟩⟩
        left_inv := fun ⟨g, hg⟩ ↦ by
          rw [mem_splitCartan_iff] at hg
          apply Subtype.ext; apply Units.ext; ext i j
          fin_cases i <;> fin_cases j <;> simp [hg.1, hg.2]
        right_inv := fun (a, d) ↦ by ext <;> simp }
    rw [Nat.card_congr eqv, Nat.card_prod, Nat.card_eq_fintype_card, ZMod.card_units, sq]
  let S_sp : Subgroup (splitCartanNormalizer p) :=
    (splitCartan p).subgroupOf (splitCartanNormalizer p)
  have hS_sp_card : Nat.card S_sp = (p - 1) ^ 2 := by
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe (splitCartan_le_normalizer p)).toEquiv,
      hsp_card]
  have hidx_le : S_sp.index ≤ 2 := by
    change Nat.card ((splitCartanNormalizer p) ⧸ S_sp) ≤ 2
    by_cases hne : ∃ x : splitCartanNormalizer p, x ∉ S_sp
    · obtain ⟨x₀, hx₀⟩ := hne
      have hsurj : Function.Surjective (fun b : Bool ↦
          if b then QuotientGroup.mk (s := S_sp) 1 else QuotientGroup.mk x₀) := by
        intro q
        obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
        by_cases hx : x ∈ S_sp
        · exact ⟨true, by simpa [QuotientGroup.eq] using inv_mem hx⟩
        · refine ⟨false, ?_⟩
          simp only [Bool.false_eq_true, ↓reduceIte, QuotientGroup.eq]
          change (x₀⁻¹.1 * x.1) ∈ splitCartan p
          exact mul_mem_splitCartan_of_notMem (inv_mem x₀.2)
            (fun h ↦ hx₀ (inv_mem_iff.mp h)) x.2 hx
      have := Fintype.ofFinite ((splitCartanNormalizer p) ⧸ S_sp)
      rw [Nat.card_eq_fintype_card]
      exact (Fintype.card_le_of_surjective _ hsurj).trans (by simp)
    · push Not at hne
      have htop : S_sp = ⊤ := eq_top_iff.mpr fun x _ ↦ hne x
      change S_sp.index ≤ 2
      rw [htop, Subgroup.index_top]
      decide
  have hidx_pos : 0 < S_sp.index := Nat.card_pos
  have hidx_dvd : S_sp.index ∣ 2 := by
    rcases (by omega : S_sp.index = 1 ∨ S_sp.index = 2) with h | h <;> simp [h]
  have hnorm_dvd : Nat.card (splitCartanNormalizer p) ∣ 2 * (p - 1) ^ 2 := by
    rw [← Subgroup.card_mul_index S_sp, hS_sp_card, mul_comm]
    exact Nat.mul_dvd_mul_right hidx_dvd ((p - 1) ^ 2)
  have hmul := natCard_map_proj_mul_sub_one (splitCartanNormalizer p)
    fun u ↦ splitCartan_le_normalizer p (mem_splitCartan_iff.mpr ⟨by simp, by simp⟩)
  rw [← hmul] at hnorm_dvd
  exact (Nat.mul_dvd_mul_iff_right (Nat.sub_pos_of_lt hp.out.one_lt)).mp
    (by simpa [sq, mul_assoc] using hnorm_dvd)

end PGLHelpers

section GoodPrimeExclusions

/-- If the mod-`p` Galois image (`p ≥ 3`) is conjugate into the Borel subgroup, `E` cannot have
supersingular reduction at `p`. -/
theorem good_prime_not_supersingular_of_le_borel (E : EllipticModelℤ)
    (p : ℕ) [hp : Fact p.Prime] (hp3 : 3 ≤ p)
    (b : Module.Basis (Fin 2) (ZMod p)
      (AddSubgroup.torsionBy ((E.toWeierstrassCurve ℚ) ⁄ (AlgebraicClosure ℚ)).toAffine.Point (p : ℤ)))
    (hborel : ∃ g : GL (Fin 2) (ZMod p),
      ∀ x ∈ (galRepGL (E.toWeierstrassCurve ℚ) p b).range,
        g * x * g⁻¹ ∈ TauCeti.GL2Borel (ZMod p)) :
    ¬ (((E.toWeierstrassCurve ℚ).baseChange ℚ_[p]).minimal 𝒪[ℚ_[p]]).HasGoodSupersingularReduction
      𝒪[ℚ_[p]] p := by
  intro hss
  obtain ⟨x, hx_mem, hord⟩ := exists_proj_order_add_one_of_supersingular E hp3 hss b
  obtain ⟨g, hg⟩ := hborel
  have hx_borel := Subgroup.mem_map_of_mem Matrix.ProjGenLinGroup.mk (hg x hx_mem)
  have hdvd : p + 1 ∣ p * (p - 1) := by
    rw [← hord, ← projGenLinGroup_mk_conj g x, ← natCard_borel_pgl p]
    exact Subgroup.orderOf_dvd_natCard _ hx_borel
  exact Nat.not_dvd_of_pos_of_lt (Nat.sub_pos_of_lt hp.out.one_lt) (by omega)
    ((by simp : Nat.Coprime (p + 1) p).dvd_of_dvd_mul_left hdvd)

/-- If the mod-`p` Galois image (`p ≥ 5`) is conjugate into the normalizer of a split Cartan
subgroup, `E` cannot have supersingular reduction at `p`. -/
theorem good_prime_not_supersingular_of_le_splitCartanNormalizer (E : EllipticModelℤ)
    (p : ℕ) [hp : Fact p.Prime] (hp5 : 5 ≤ p)
    (b : Module.Basis (Fin 2) (ZMod p)
      (AddSubgroup.torsionBy ((E.toWeierstrassCurve ℚ) ⁄ (AlgebraicClosure ℚ)).toAffine.Point (p : ℤ)))
    (hsplit : ∃ g : GL (Fin 2) (ZMod p),
      ∀ x ∈ (galRepGL (E.toWeierstrassCurve ℚ) p b).range,
        g * x * g⁻¹ ∈ splitCartanNormalizer p) :
    ¬ (((E.toWeierstrassCurve ℚ).baseChange ℚ_[p]).minimal 𝒪[ℚ_[p]]).HasGoodSupersingularReduction
      𝒪[ℚ_[p]] p := by
  intro hss
  obtain ⟨x, hx_mem, hord⟩ := exists_proj_order_add_one_of_supersingular E (by omega) hss b
  obtain ⟨g, hg⟩ := hsplit
  have hx_sp := Subgroup.mem_map_of_mem Matrix.ProjGenLinGroup.mk (hg x hx_mem)
  have hdvd : p + 1 ∣ 2 * (p - 1) := by
    rw [← hord, ← projGenLinGroup_mk_conj g x]
    exact (Subgroup.orderOf_dvd_natCard _ hx_sp).trans (natCard_splitCartanNormalizer_pgl_dvd p)
  have h4 : p + 1 ∣ 4 := by
    rw [show (4 : ℕ) = 2 * (p + 1) - 2 * (p - 1) by omega]
    exact Nat.dvd_sub (dvd_mul_left _ 2) hdvd
  exact Nat.not_dvd_of_pos_of_lt (by norm_num) (by omega) h4

/-- If the mod-`p` Galois image (`p ≥ 5`) is conjugate into the normalizer of a non-split Cartan
subgroup, `E` cannot have ordinary reduction at `p`. -/
theorem good_prime_not_ordinary_of_le_nonSplitCartanNormalizer (E : EllipticModelℤ)
    (p : ℕ) [hp : Fact p.Prime] (hp5 : 5 ≤ p)
    (d : ZMod p) (hd : ¬ IsSquare d)
    (b : Module.Basis (Fin 2) (ZMod p)
      (AddSubgroup.torsionBy ((E.toWeierstrassCurve ℚ) ⁄ (AlgebraicClosure ℚ)).toAffine.Point (p : ℤ)))
    (hnonsplit : ∃ g : GL (Fin 2) (ZMod p),
      ∀ x ∈ (galRepGL (E.toWeierstrassCurve ℚ) p b).range,
        g * x * g⁻¹ ∈ nonSplitCartanNormalizer p d hd) :
    ¬ (((E.toWeierstrassCurve ℚ).baseChange ℚ_[p]).minimal 𝒪[ℚ_[p]]).HasGoodOrdinaryReduction
      𝒪[ℚ_[p]] p := by
  intro hord
  let ι : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure ℚ_[p] :=
    IsAlgClosed.lift (M := AlgebraicClosure ℚ_[p])
  obtain ⟨g₀, hg₀⟩ := ordinary_inertia_upper_triangular (E.toWeierstrassCurve ℚ) p ι hord b
  obtain ⟨a, ha⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord_a : orderOf a = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers ha, Nat.card_eq_fintype_card, ZMod.card_units]
  have ha_ne1 : a.1 ≠ 1 := fun h1 ↦ by
    have ha1 : a = 1 := Units.ext h1
    rw [ha1, orderOf_one] at hord_a
    omega
  have ha_ne_neg1 : a.1 ≠ -1 := fun h1 ↦ by
    have hdvd : orderOf a ∣ 2 := orderOf_dvd_iff_pow_eq_one.mpr (Units.ext (by simp [sq, h1]))
    rw [hord_a] at hdvd
    have := Nat.le_of_dvd (by norm_num) hdvd
    omega
  obtain ⟨u, hu⟩ := zmod_units_lift_padicInt a
  obtain ⟨σ, hσ, hχ⟩ := surjective_localCyclotomicCharacter_on_inertia p u
  have ⟨h10, h11, h00⟩ := hg₀ σ hσ
  let x := localGalRepGL (E.toWeierstrassCurve ℚ) p b ι σ
  obtain ⟨g, hg⟩ := hnonsplit
  let M₀ := g₀ * x * g₀⁻¹
  let N := g * x * g⁻¹
  have hN_mem := hg x ⟨restrictAlgEquivFromLocal ι σ, rfl⟩
  have hM₀_trace : Matrix.trace (M₀ : Matrix (Fin 2) (Fin 2) (ZMod p)) = a.1 + 1 := by
    rw [Matrix.trace_fin_two]
    change M₀ 0 0 + M₀ 1 1 = a.1 + 1
    rw [h00, hχ, hu, h11]
  have hM₀_det : Matrix.det (M₀ : Matrix (Fin 2) (Fin 2) (ZMod p)) = a.1 := by
    rw [Matrix.det_fin_two]
    change M₀ 0 0 * M₀ 1 1 - M₀ 0 1 * M₀ 1 0 = a.1
    rw [h00, hχ, hu, h11, h10, mul_zero, sub_zero, mul_one]
  have hN_eq : N = (g * g₀⁻¹) * M₀ * (g * g₀⁻¹)⁻¹ := by
    simp only [M₀, N, mul_inv_rev, inv_inv]
    group
  have hN_trace : Matrix.trace (N : Matrix (Fin 2) (Fin 2) (ZMod p)) = a.1 + 1 := by
    rw [hN_eq, Units.val_mul, Units.val_mul, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
      ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul, hM₀_trace]
  have hN_det : Matrix.det (N : Matrix (Fin 2) (Fin 2) (ZMod p)) = a.1 := by
    rw [hN_eq, Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul, mul_right_comm,
      ← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one, one_mul,
      hM₀_det]
  have hN_in_nsc : N ∈ nonSplitCartan p d hd := by
    by_contra hnot
    exact (fun h0 ↦ ha_ne_neg1 (eq_neg_of_add_eq_zero_left h0))
      (hN_trace ▸ trace_eq_zero_of_mem_nonSplitCartanNormalizer_notMem hN_mem hnot)
  rw [mem_nonSplitCartan_iff] at hN_in_nsc
  have hα : 2 * N 0 0 = a.1 + 1 := by
    have ht := hN_trace
    rw [Matrix.trace_fin_two] at ht
    change N 0 0 + N 1 1 = a.1 + 1 at ht
    rw [← hN_in_nsc.1] at ht
    linear_combination ht
  have hdet_nsc : N 0 0 ^ 2 - d * N 0 1 ^ 2 = a.1 := by
    have hd_eq := hN_det
    rw [Matrix.det_fin_two] at hd_eq
    change N 0 0 * N 1 1 - N 0 1 * N 1 0 = a.1 at hd_eq
    rw [← hN_in_nsc.1, hN_in_nsc.2] at hd_eq
    linear_combination hd_eq
  have hsq_eq : d * (2 * N 0 1) ^ 2 = (a.1 - 1) ^ 2 := by
    linear_combination -4 * hdet_nsc + (2 * N 0 0 + a.1 + 1) * hα
  have hβ0 : 2 * N 0 1 ≠ 0 := fun h0 ↦ by
    rw [h0, sq, mul_zero, mul_zero] at hsq_eq
    exact sub_ne_zero.mpr ha_ne1 (sq_eq_zero_iff.mp hsq_eq.symm)
  exact hd ⟨(a.1 - 1) * (2 * N 0 1)⁻¹, by
    rw [← sq]
    apply mul_right_cancel₀ (pow_ne_zero 2 hβ0)
    rw [hsq_eq, mul_pow, inv_pow, mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hβ0), mul_one]⟩

theorem good_prime_ordinary_of_le_borel (E : EllipticModelℤ)
    (p : ℕ) [Fact p.Prime] (hp3 : 3 ≤ p) (hgood : E.HasGoodReductionAt p)
    (b : Module.Basis (Fin 2) (ZMod p)
      (AddSubgroup.torsionBy ((E.toWeierstrassCurve ℚ) ⁄ (AlgebraicClosure ℚ)).toAffine.Point (p : ℤ)))
    (hborel : ∃ g : GL (Fin 2) (ZMod p),
      ∀ x ∈ (galRepGL (E.toWeierstrassCurve ℚ) p b).range,
        g * x * g⁻¹ ∈ TauCeti.GL2Borel (ZMod p)) :
    (((E.toWeierstrassCurve ℚ).baseChange ℚ_[p]).minimal 𝒪[ℚ_[p]]).HasGoodOrdinaryReduction
      𝒪[ℚ_[p]] p :=
  ((hasGoodReduction_minimal_baseChange_of_hasGoodReductionAt E hgood).hasGoodOrdinaryReduction_iff_not_hasGoodSupersingularReduction).mpr
    (good_prime_not_supersingular_of_le_borel E p hp3 b hborel)

theorem good_prime_ordinary_of_le_splitCartanNormalizer (E : EllipticModelℤ)
    (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) (hgood : E.HasGoodReductionAt p)
    (b : Module.Basis (Fin 2) (ZMod p)
      (AddSubgroup.torsionBy ((E.toWeierstrassCurve ℚ) ⁄ (AlgebraicClosure ℚ)).toAffine.Point (p : ℤ)))
    (hsplit : ∃ g : GL (Fin 2) (ZMod p),
      ∀ x ∈ (galRepGL (E.toWeierstrassCurve ℚ) p b).range,
        g * x * g⁻¹ ∈ splitCartanNormalizer p) :
    (((E.toWeierstrassCurve ℚ).baseChange ℚ_[p]).minimal 𝒪[ℚ_[p]]).HasGoodOrdinaryReduction
      𝒪[ℚ_[p]] p :=
  ((hasGoodReduction_minimal_baseChange_of_hasGoodReductionAt E hgood).hasGoodOrdinaryReduction_iff_not_hasGoodSupersingularReduction).mpr
    (good_prime_not_supersingular_of_le_splitCartanNormalizer E p hp5 b hsplit)

theorem good_prime_supersingular_of_le_nonSplitCartanNormalizer (E : EllipticModelℤ)
    (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) (hgood : E.HasGoodReductionAt p)
    (d : ZMod p) (hd : ¬ IsSquare d)
    (b : Module.Basis (Fin 2) (ZMod p)
      (AddSubgroup.torsionBy ((E.toWeierstrassCurve ℚ) ⁄ (AlgebraicClosure ℚ)).toAffine.Point (p : ℤ)))
    (hnonsplit : ∃ g : GL (Fin 2) (ZMod p),
      ∀ x ∈ (galRepGL (E.toWeierstrassCurve ℚ) p b).range,
        g * x * g⁻¹ ∈ nonSplitCartanNormalizer p d hd) :
    (((E.toWeierstrassCurve ℚ).baseChange ℚ_[p]).minimal 𝒪[ℚ_[p]]).HasGoodSupersingularReduction
      𝒪[ℚ_[p]] p :=
  ((hasGoodReduction_minimal_baseChange_of_hasGoodReductionAt E hgood).hasGoodSupersingularReduction_iff_not_hasGoodOrdinaryReduction).mpr
    (good_prime_not_ordinary_of_le_nonSplitCartanNormalizer E p hp5 d hd b hnonsplit)

end GoodPrimeExclusions

end Kummer.Serre
