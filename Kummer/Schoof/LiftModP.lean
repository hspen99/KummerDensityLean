/-
Copyright (c) 2026 Kummer Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Kummer.External
public import Kummer.Schoof.ClassPolyBound
public import Kummer.Schoof.ModularPoly
public import Kummer.Schoof.VeluExplicit
public import Kummer.Schoof.ComplexEnd
public import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.DivisionField
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.TorsionReduction
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.GoodReduction
public import TauCeti.AlgebraicGeometry.EllipticCurve.IntegralModel
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.Basic
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.ResidueField
public import TauCeti.Analysis.SpecialFunctions.Elliptic.LatticeClassification
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Velu.Exhaustive
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.VariableChange
public import Mathlib.RingTheory.Norm.Defs

/-!
# Reduction Modulo `p` and CM Class Polynomial Lift for Schoof's Lower Bound

This module connects the complex-analytic modular relation `Φ_N(j(E), j(E/Φ)) = 0` from
`Kummer.Schoof.ComplexEnd` to finite fields `𝔽_p` via the `N`-division field of a lift to
characteristic zero, without constructing `p`-adic completions or Hensel lifts in the proof
interface:

1. `jNum`, `jDen`: exact integer numerator and positive natural denominator for `j(E)` and
   `j`-invariance of quadratic twists `twistCurve_j_eq`.
2. `evalModular_modularPolynomial_j_veluCurve_eq_zero_of_curve`: extends `evalModular`
   vanishing from `PeriodPair.weierstrassCurve` to arbitrary elliptic curves
   over `ℂ`.
3. `evalModular_modularPolynomial_j_veluCurve_mod_p_eq_zero`: lifts a cyclic `N`-isogeny over
   `𝔽_p̄` (`p ∤ N`) to `W_Q.divisionField N`, reduces at a height-one prime `v ∣ p` via
   `injOn_reductionHom_torsionBy`, matches Vélu's `v`- and `w`-sums integrally, and specializes
   the complex modular relation back to `𝔽_p̄`.
4. `exists_hilbertClassPoly_dvd_of_cyclic_isogeny_mod_p`: for non-square `N` (`p ∤ N`) and an
   endomorphism-induced cyclic `N`-isogeny on a twist `E_d` over `𝔽_p̄`, produces a CM
   discriminant `D ≤ 4 * N` and integral Hilbert class polynomial `H` with
   `ratClearedEval H (jNum E) (jDen E) ≠ 0` and `(p : ℤ) ∣ ratClearedEval H (jNum E) (jDen E)`.
-/

noncomputable section

public section

namespace Kummer.Schoof

open WeierstrassCurve TauCeti TauCeti.Isogeny IsDedekindDomain IsLocalRing
open scoped Polynomial WeierstrassCurve.Affine NumberField

/-! ## Section 1: Exact rational `j`-invariant (`jNum` / `jDen`) and quadratic twists -/

section RationalJ

variable (E : EllipticModelℤ)

/-- Positive natural denominator `|Δ(E)|` for the rational `j`-invariant `j(E) = c₄(E)³ / Δ(E)`. -/
def jDen : ℕ :=
  E.discr.natAbs

lemma jDen_pos : 0 < jDen E :=
  Int.natAbs_pos.mpr E.discr_ne_zero'

/-- Signed integer numerator for `j(E)` paired with `jDen E = |Δ(E)|`, so
`(jNum E : F) / (jDen E : F) = (E.toWeierstrassCurve F).j`. -/
def jNum : ℤ :=
  if 0 < E.discr then (E.toWeierstrassCurve ℤ).c₄ ^ 3 else -((E.toWeierstrassCurve ℤ).c₄ ^ 3)

lemma j_eq_jNum_div_jDen {F : Type*} [Field F] [(E.toWeierstrassCurve F).IsElliptic] :
    (E.toWeierstrassCurve F).j = (jNum E : F) / (jDen E : F) := by
  have hc4 : (E.toWeierstrassCurve F).c₄ = ((E.toWeierstrassCurve ℤ).c₄ : F) := by
    rw [← E.toWeierstrassCurve_map (Int.castRingHom F), WeierstrassCurve.map_c₄]; simp
  have hΔ' : ((E.toWeierstrassCurve F).Δ' : F) = (E.discr : F) := by
    rw [WeierstrassCurve.coe_Δ', E.toWeierstrassCurve_Δ]
  rw [WeierstrassCurve.j, Units.val_inv_eq_inv_val, hΔ', hc4, inv_mul_eq_div]
  dsimp [jNum, jDen]
  split_ifs with hpos
  · rw [show (E.discr.natAbs : F) = (E.discr : F) by
      rw [← Int.cast_natCast (R := F), Int.natAbs_of_nonneg hpos.le]]; push_cast; rfl
  · have hneg : E.discr < 0 := lt_of_le_of_ne (not_lt.mp hpos) E.discr_ne_zero'
    rw [show (E.discr.natAbs : F) = -(E.discr : F) by
      rw [← Int.cast_natCast (R := F), ← Int.natAbs_neg,
        Int.natAbs_of_nonneg (Int.neg_nonneg.mpr hneg.le), Int.cast_neg]]
    push_cast; rw [neg_div_neg_eq]

lemma twistCurve_j_eq {F : Type*} [Field F] {d : F} (hd : d ≠ 0)
    [(E.toWeierstrassCurve F).IsElliptic] [(E.twistCurve d).IsElliptic] :
    (E.twistCurve d).j = (E.toWeierstrassCurve F).j := by
  have hc4 : (E.twistCurve d).c₄ = d ^ 2 * (E.toWeierstrassCurve F).c₄ := by
    simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      EllipticModelℤ.twistCurve, EllipticModelℤ.toWeierstrassCurve]
    ring
  have hΔE : (E.toWeierstrassCurve F).Δ ≠ 0 := (E.toWeierstrassCurve F).isUnit_Δ.ne_zero
  have hΔtw : ((E.twistCurve d).Δ' : F) = d ^ 6 * (E.toWeierstrassCurve F).Δ := by
    rw [WeierstrassCurve.coe_Δ', E.twistCurve_Δ, E.toWeierstrassCurve_Δ]
  rw [WeierstrassCurve.j, WeierstrassCurve.j, Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val,
    hΔtw, WeierstrassCurve.coe_Δ', hc4]
  field_simp [hd, hΔE]

lemma not_dvd_jDen_of_hasGoodReductionAt {p : ℕ}
    (hp : E.HasGoodReductionAt p) : ¬ ((p : ℤ) ∣ (jDen E : ℤ)) := fun hdvd =>
  hp.2 (hdvd.trans (Int.natAbs_dvd.mpr dvd_rfl))

end RationalJ

/-! ## Section 2: Complex `evalModular` relation for arbitrary short Weierstrass curves -/

section ComplexModular

private lemma smul_toWeierstrass_eq_of_smul_eq {F : Type*} [Field F]
    {W₁ W₂ : Affine F} (C : VariableChange F) (h : C • W₁ = W₂) :
    C • (W₁ : WeierstrassCurve F) = (W₂ : WeierstrassCurve F) :=
  WeierstrassCurve.ext (congrArg (fun V : Affine F => V.a₁) h)
    (congrArg (fun V : Affine F => V.a₂) h) (congrArg (fun V : Affine F => V.a₃) h)
    (congrArg (fun V : Affine F => V.a₄) h) (congrArg (fun V : Affine F => V.a₆) h)

/-- Two equal elliptic curves have the same `j`-invariant (handling differing `IsElliptic`
instances). -/
lemma j_congr {F : Type*} [Field F] {W₁ W₂ : WeierstrassCurve F}
    [W₁.IsElliptic] [W₂.IsElliptic] (h : W₁ = W₂) : W₁.j = W₂.j := by
  subst h; rfl

private lemma evalModular_modularPolynomial_congr {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂]
    (h : N₁ = N₂) {F : Type*} [Field F] {x y : F} :
    evalModular (modularPolynomial N₁) x y = evalModular (modularPolynomial N₂) x y := by
  subst h; rfl

/-- `Φ_N(j(W), j(W/Φ)) = 0` holds for every elliptic curve `W` over `ℂ` and
every finite cyclic subgroup `Φ ≤ W(ℂ)`. -/
lemma evalModular_modularPolynomial_j_veluCurve_eq_zero_of_curve (W : WeierstrassCurve ℂ)
    [W.IsElliptic] (Φ : AddSubgroup (W.toAffine ⁄ ℂ).toAffine.Point)
    [Finite Φ] [IsAddCyclic Φ] (hN : 0 < Nat.card Φ) :
    evalModular (modularPolynomial (Nat.card Φ)) W.j (W.toAffine.veluCurve Φ).j = 0 := by
  classical
  obtain ⟨τ, C, hC⟩ := WeierstrassCurve.exists_variableChange_smul_weierstrassCurve_periodPair_eq W
  set Λ := τ.periodPair
  have hC_aff : C • Λ.weierstrassCurve.toAffine = W.toAffine := congrArg WeierstrassCurve.toAffine hC
  have hC_inv_aff : C⁻¹ • W.toAffine = Λ.weierstrassCurve.toAffine := by rw [← hC_aff, inv_smul_smul]
  let χ : Isogeny Λ.weierstrassCurve.toAffine W.toAffine := variableChangeIsogeny C hC_aff
  let χinv : Isogeny W.toAffine Λ.weierstrassCurve.toAffine := variableChangeIsogeny C⁻¹ hC_inv_aff
  let ψ : Isogeny Λ.weierstrassCurve.toAffine (W.toAffine.veluCurve Φ).toAffine :=
    (W.toAffine.veluIsogeny Φ).comp χ
  have hsep : ∀ {A B : Affine ℂ} (f : Isogeny A B),
      Algebra.IsSeparable f.fieldPullback.fieldRange A.FunctionField := fun {A _} f => by
    have := Algebra.IsAlgebraic.of_finite f.fieldPullback.fieldRange A.FunctionField
    exact Algebra.IsAlgebraic.isSeparable_of_perfectField
  have := hsep χ
  have := hsep χinv
  have := hsep ψ
  have hcomp_id : ∀ {A B : Affine ℂ} (D : VariableChange ℂ)
      (hAB : D • A = B) (hBA : D⁻¹ • B = A),
      (Hom.ofIsogeny (variableChangeIsogeny D⁻¹ hBA)).comp
        (Hom.ofIsogeny (variableChangeIsogeny D hAB)) = Hom.id A := fun {A _} D hAB hBA => by
    rw [Hom.ofIsogeny_comp_ofIsogeny, Hom.id_def]
    congr 1
    rw [variableChangeIsogeny_comp, ← variableChangeIsogeny_one (one_smul _ A)]
    congr 1; exact inv_mul_cancel D
  have hinv_comp := hcomp_id C hC_aff hC_inv_aff
  have hcomp_inv : (Hom.ofIsogeny χ).comp (Hom.ofIsogeny χinv) = Hom.id W.toAffine := by
    rw [Hom.ofIsogeny_comp_ofIsogeny, Hom.id_def]; congr 1
    dsimp [χ, χinv]
    rw [variableChangeIsogeny_comp, ← variableChangeIsogeny_one (one_smul _ W.toAffine)]
    congr 1; exact mul_inv_cancel C
  let ePts : Λ.weierstrassCurve.toAffine.Point ≃+ W.toAffine.Point :=
    { toFun := χ.toPointHom
      invFun := χinv.toPointHom
      left_inv := fun P => by
        rw [← Hom.pointMap_ofIsogeny_eq_toPointHom χinv, ← Hom.pointMap_ofIsogeny_eq_toPointHom χ,
          ← Hom.comp_pointMap, hinv_comp, Hom.id_pointMap]
      right_inv := fun P => by
        rw [← Hom.pointMap_ofIsogeny_eq_toPointHom χ, ← Hom.pointMap_ofIsogeny_eq_toPointHom χinv,
          ← Hom.comp_pointMap, hcomp_inv, Hom.id_pointMap]
      map_add' := fun P Q => map_add χ.toPointHom P Q }
  let baseΛ := Affine.Point.equivBaseChangeSelf Λ.weierstrassCurve.toAffine
  let baseW := Affine.Point.equivBaseChangeSelf W.toAffine
  have hker_mem : ∀ Q : (Λ.weierstrassCurve.toAffine ⁄ ℂ).toAffine.Point,
      Q ∈ ψ.ker ↔ baseW (ePts (baseΛ.symm Q)) ∈ Φ := fun Q => by
    conv_lhs => rw [← baseΛ.apply_symm_apply Q]
    rw [mem_ker_iff_toPointHom_eq_zero, ← Hom.pointMap_ofIsogeny_eq_toPointHom]
    dsimp [ψ]
    rw [← Hom.ofIsogeny_comp_ofIsogeny, Hom.comp_pointMap, Hom.pointMap_ofIsogeny_eq_toPointHom χ]
    change (Hom.ofIsogeny (W.toAffine.veluIsogeny Φ)).pointMap (ePts (baseΛ.symm Q)) = 0 ↔ _
    rw [Hom.pointMap_ofIsogeny_eq_toPointHom, ← mem_ker_iff_toPointHom_eq_zero,
      WeierstrassCurve.Affine.ker_veluIsogeny]
  let eKer : ψ.ker ≃+ Φ :=
    { toFun := fun Q => ⟨baseW (ePts (baseΛ.symm Q.1)), (hker_mem Q.1).mp Q.2⟩
      invFun := fun R => ⟨baseΛ (ePts.symm (baseW.symm R.1)), (hker_mem _).mpr (by simp)⟩
      left_inv := fun Q => Subtype.ext (by simp)
      right_inv := fun R => Subtype.ext (by simp)
      map_add' := fun Q₁ Q₂ => Subtype.ext (by simp [map_add]) }
  have : Finite ψ.ker := Finite.of_equiv Φ eKer.symm.toEquiv
  have : IsAddCyclic ψ.ker := eKer.symm.isAddCyclic.mp inferInstance
  have hcard : Nat.card ψ.ker = Nat.card Φ := Nat.card_congr eKer.toEquiv
  have hN_ψ : 0 < Nat.card ψ.ker := hcard ▸ hN
  have : NeZero (Nat.card Φ) := ⟨hN.ne'⟩
  have : NeZero (Nat.card ψ.ker) := ⟨hN_ψ.ne'⟩
  obtain ⟨C', ⟨hC', -⟩, -⟩ :=
    WeierstrassCurve.Affine.existsUnique_variableChangeIsogeny_comp_veluIsogeny_eq_of_isSeparable ψ
  have hV_j : (W.toAffine.veluCurve Φ).j = (Λ.weierstrassCurve.toAffine.veluCurve ψ.ker).j :=
    (j_congr (smul_toWeierstrass_eq_of_smul_eq C' hC').symm).trans (WeierstrassCurve.variableChange_j _ _)
  have hW_j : W.j = Λ.weierstrassCurve.j :=
    (j_congr hC.symm).trans (WeierstrassCurve.variableChange_j _ _)
  rw [hW_j, hV_j, ← evalModular_modularPolynomial_congr hcard]
  exact evalModular_modularPolynomial_j_veluCurve_eq_zero Λ ψ.ker hN_ψ

end ComplexModular

/-! ## Section 3: Reduction mod `p` of cyclic `N`-isogenies via division fields -/

section NumberFieldReduction

private lemma not_isUnit_natCast_ringOfIntegers {L : Type*} [Field L] [NumberField L]
    {p : ℕ} (hp : p.Prime) : ¬ IsUnit ((p : ℤ) : 𝓞 L) := by
  rintro ⟨u, hu⟩
  have hnm : Algebra.norm ℤ ((p : ℤ) : 𝓞 L) * Algebra.norm ℤ ((u⁻¹ : (𝓞 L)ˣ) : 𝓞 L) = 1 := by
    rw [← map_mul, ← hu, Units.mul_inv, map_one]
  rw [show ((p : ℤ) : 𝓞 L) = algebraMap ℤ (𝓞 L) p from rfl, Algebra.norm_algebraMap] at hnm
  exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp
    (dvd_trans (dvd_pow_self (p : ℤ) Module.finrank_pos.ne') ⟨_, hnm.symm⟩))

private lemma exists_heightOneSpectrum_above_prime (L : Type*) [Field L] [NumberField L]
    {p : ℕ} (hp : p.Prime) :
    ∃ v : HeightOneSpectrum (𝓞 L), ((p : ℕ) : 𝓞 L) ∈ v.asIdeal := by
  have hp_nu : ¬ IsUnit ((p : ℕ) : 𝓞 L) := by
    simpa only [Int.cast_natCast] using not_isUnit_natCast_ringOfIntegers (L := L) hp
  have hnotField : ¬ IsField (𝓞 L) := fun hF =>
    let ⟨q, hq⟩ := hF.mul_inv_cancel (by exact_mod_cast hp.ne_zero : ((p : ℕ) : 𝓞 L) ≠ 0)
    hp_nu (IsUnit.of_mul_eq_one q hq)
  obtain ⟨m, hm_max, hm_le⟩ :=
    Ideal.exists_le_maximal (Ideal.span {((p : ℕ) : 𝓞 L)})
      (by rwa [ne_eq, Ideal.span_singleton_eq_top])
  exact ⟨⟨m, hm_max.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hm_max hnotField⟩,
    hm_le (Ideal.subset_span (Set.mem_singleton _))⟩

private lemma not_mem_ideal_of_coprime {L : Type*} [Field L]
    (v : HeightOneSpectrum (𝓞 L)) {p a : ℕ} (hp : p.Prime)
    (hp_mem : ((p : ℕ) : 𝓞 L) ∈ v.asIdeal) (hpa : ¬ p ∣ a) :
    ((a : ℕ) : 𝓞 L) ∉ v.asIdeal := fun ha_mem => by
  have hbez : (1 : ℤ) = (p : ℤ) * Nat.gcdA p a + (a : ℤ) * Nat.gcdB p a := by
    have hcop := (hp.coprime_iff_not_dvd.mpr hpa).gcd_eq_one
    linarith [Nat.gcd_eq_gcd_ab p a, congrArg (Nat.cast : ℕ → ℤ) hcop]
  have h1 : (1 : 𝓞 L) ∈ v.asIdeal := by
    rw [← Int.cast_one (R := 𝓞 L), hbez]; push_cast
    exact v.asIdeal.add_mem (v.asIdeal.mul_mem_right _ (by exact_mod_cast hp_mem))
      (v.asIdeal.mul_mem_right _ (by exact_mod_cast ha_mem))
  exact v.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h1)

private lemma exists_residueField_ringHom (L : Type*) [Field L] [NumberField L]
    (v : HeightOneSpectrum (𝓞 L)) (p : ℕ) [Fact p.Prime] (hp_mem : ((p : ℕ) : 𝓞 L) ∈ v.asIdeal) :
    Nonempty (IsLocalRing.ResidueField (v.valuation L).valuationSubring →+*
      AlgebraicClosure (ZMod p)) := by
  have hp_prime : p.Prime := Fact.out
  let R_v := (v.valuation L).valuationSubring
  let κ_v := IsLocalRing.ResidueField R_v
  let _ : Algebra (𝓞 L) R_v :=
    ((algebraMap (𝓞 L) L).codRestrict R_v fun r =>
      (Valuation.mem_valuationSubring_iff _ _).mpr (v.valuation_le_one r)).toAlgebra
  have : IsScalarTower (𝓞 L) R_v L := .of_algebraMap_eq fun _ => rfl
  have hp_κ : (p : κ_v) = 0 := (v.natCast_residueField_valuationSubring_eq_zero_iff p).mpr hp_mem
  have : CharP κ_v p := ⟨fun n => ⟨fun hn => by
    rw [v.natCast_residueField_valuationSubring_eq_zero_iff] at hn
    by_contra hnp
    exact not_mem_ideal_of_coprime v hp_prime hp_mem hnp hn,
    by rintro ⟨m, rfl⟩; simp [hp_κ]⟩⟩
  let _ : Algebra (ZMod p) κ_v := (ZMod.castHom (dvd_refl p) κ_v).toAlgebra
  have : Module.Finite (ZMod p) κ_v := Module.Finite.of_finite
  have : Algebra.IsAlgebraic (ZMod p) κ_v := Algebra.IsAlgebraic.of_finite _ _
  exact ⟨(IsAlgClosed.lift : κ_v →ₐ[ZMod p] AlgebraicClosure (ZMod p)).toRingHom⟩

private lemma xCoord_cast {F : Type*} [Field F] [DecidableEq F] {W₁ W₂ : Affine F}
    (h : W₁ = W₂) (P : W₁.Point) :
    (AddEquiv.cast (M := fun V : Affine F => V.Point) h P).xCoord = P.xCoord := by
  subst h; rfl

private lemma veluVW_lift_of_addEquiv {R L k : Type*} [CommRing R] [Field L] [Field k]
    [DecidableEq L] [DecidableEq k] [Algebra R L] (π : R →+* k)
    (W_R : WeierstrassCurve R) (W_L : WeierstrassCurve L) (W_k : WeierstrassCurve k)
    (ha4_L : algebraMap R L W_R.a₄ = W_L.a₄) (ha6_L : algebraMap R L W_R.a₆ = W_L.a₆)
    (ha4_k : π W_R.a₄ = W_k.a₄) (ha6_k : π W_R.a₆ = W_k.a₆)
    (Φ : AddSubgroup (W_L.toAffine ⁄ L).toAffine.Point) [Fintype Φ]
    (Ψ : AddSubgroup (W_k.toAffine ⁄ k).toAffine.Point) [Fintype Ψ]
    (eΦ : Φ ≃+ Ψ)
    (xR : Φ → R)
    (hxL : ∀ P : Φ, (P.1 : (W_L.toAffine ⁄ L).toAffine.Point) ≠ 0 →
      algebraMap R L (xR P) = P.1.xCoord)
    (hxk : ∀ P : Φ, (P.1 : (W_L.toAffine ⁄ L).toAffine.Point) ≠ 0 →
      π (xR P) = (eΦ P).1.xCoord) :
    ∃ v_R w_R : R,
      algebraMap R L v_R = veluV W_L Φ ∧
      algebraMap R L w_R = veluW W_L Φ ∧
      π v_R = veluV W_k Ψ ∧
      π w_R = veluW W_k Ψ := by
  have heq0 : ∀ P : Φ, (P.1 : (W_L.toAffine ⁄ L).toAffine.Point) = 0 ↔ (eΦ P).1 = 0 := fun P =>
    ⟨fun h => by rw [show P = 0 from Subtype.ext h, map_zero, AddSubgroup.coe_zero],
      fun h => congrArg Subtype.val (eΦ.map_eq_zero_iff.mp (Subtype.ext h))⟩
  refine ⟨∑ P : Φ, if (P.1 : (W_L.toAffine ⁄ L).toAffine.Point) = 0 then 0 else
      3 * xR P ^ 2 + W_R.a₄,
    ∑ P : Φ, if (P.1 : (W_L.toAffine ⁄ L).toAffine.Point) = 0 then 0 else
      5 * xR P ^ 3 + 3 * W_R.a₄ * xR P + 2 * W_R.a₆,
    ?_, ?_, ?_, ?_⟩
  · rw [veluV_eq_sum_fintype, map_sum]
    refine Finset.sum_congr rfl fun P _ => ?_
    by_cases h0 : (P.1 : (W_L.toAffine ⁄ L).toAffine.Point) = 0
    · simp [h0]
    · simp only [ite_eq_right h0, map_add, map_mul, map_pow, map_ofNat, hxL P h0, ha4_L]
  · rw [veluW_eq_sum_fintype, map_sum]
    refine Finset.sum_congr rfl fun P _ => ?_
    by_cases h0 : (P.1 : (W_L.toAffine ⁄ L).toAffine.Point) = 0
    · simp [h0]
    · simp only [ite_eq_right h0, map_add, map_mul, map_pow, map_ofNat, hxL P h0, ha4_L, ha6_L]
  · rw [veluV_eq_sum_fintype, map_sum]
    refine Fintype.sum_equiv eΦ.toEquiv _ _ fun P => ?_
    by_cases h0 : (P.1 : (W_L.toAffine ⁄ L).toAffine.Point) = 0
    · simp [h0, (heq0 P).mp h0]
    · simp [h0, mt (heq0 P).mpr h0, hxk P h0, ha4_k, map_ofNat]
  · rw [veluW_eq_sum_fintype, map_sum]
    refine Fintype.sum_equiv eΦ.toEquiv _ _ fun P => ?_
    by_cases h0 : (P.1 : (W_L.toAffine ⁄ L).toAffine.Point) = 0
    · simp [h0, (heq0 P).mp h0]
    · simp [h0, mt (heq0 P).mpr h0, hxk P h0, ha4_k, ha6_k, map_ofNat]

private lemma natCard_torsionBy_congr_decidableEq {F : Type*} [Field F]
    {W₁ W₂ : WeierstrassCurve.Affine F} (hW : W₁ = W₂) (n : ℤ) {m : ℕ}
    {inst₁ inst₂ : DecidableEq F}
    (h : letI : DecidableEq F := inst₂; Nat.card (AddSubgroup.torsionBy W₂.Point n) = m) :
    letI : DecidableEq F := inst₁; Nat.card (AddSubgroup.torsionBy W₁.Point n) = m := by
  subst hW; cases Subsingleton.elim inst₁ inst₂; exact h

end NumberFieldReduction

section ModularLift

open scoped Classical

variable (W_int : WeierstrassCurve ℤ)

private theorem exists_numberField_full_torsion
    (hW_int_Δ_nz : W_int.Δ ≠ 0) (N : ℕ) [NeZero N] :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L),
      Nat.card (AddSubgroup.torsionBy
        ((W_int.map (Int.castRingHom L)).toAffine ⁄ L).toAffine.Point N) = N ^ 2 := by
  let W_Q : WeierstrassCurve ℚ := W_int.map (Int.castRingHom ℚ)
  have : W_Q.IsElliptic := by
    rw [WeierstrassCurve.isElliptic_iff, WeierstrassCurve.map_Δ, isUnit_iff_ne_zero, eq_intCast,
      Int.cast_ne_zero]
    exact hW_int_Δ_nz
  have : NumberField (W_Q.divisionField N) := ⟨⟩
  refine ⟨↥(W_Q.divisionField N), inferInstance, inferInstance, ?_⟩
  have hbase := W_Q.natCard_torsionBy_of_divisionField_le
    (hm := (by exact_mod_cast NeZero.ne N : (N : ℚ) ≠ 0)) (L := W_Q.divisionField N) le_rfl
  have hbc_LQ : ((W_int.map (Int.castRingHom ↥(W_Q.divisionField N))).toAffine ⁄
      ↥(W_Q.divisionField N)).toAffine = (W_Q ⁄ ↥(W_Q.divisionField N)).toAffine := by
    ext <;> simp [W_Q, eq_intCast]
  exact natCard_torsionBy_congr_decidableEq hbc_LQ (N : ℤ) hbase

/-- Core mod-`p` modular lift parameterized by an explicit number field `L` with full
`N`-torsion, avoiding typeclass unfolding through `divisionField`. -/
private theorem evalModular_modularPolynomial_j_veluCurve_mod_p_of_numberField
    [W_int.IsShortNF] (p : ℕ) [Fact p.Prime] (hp_discr : ¬ ((p : ℤ) ∣ W_int.Δ))
    [(W_int.map (Int.castRingHom (AlgebraicClosure (ZMod p)))).IsElliptic]
    (L : Type) [Field L] [NumberField L]
    (N : ℕ) [NeZero N] (hpN : ¬ p ∣ N)
    (hcard_L : Nat.card (AddSubgroup.torsionBy
      ((W_int.map (Int.castRingHom L)).toAffine ⁄ L).toAffine.Point N) = N ^ 2)
    (Ψ : AddSubgroup ((W_int.map (Int.castRingHom (AlgebraicClosure (ZMod p)))).toAffine ⁄
      (AlgebraicClosure (ZMod p))).toAffine.Point)
    [Finite Ψ] [IsAddCyclic Ψ] (hΨ_card : Nat.card Ψ = N) :
    let k := AlgebraicClosure (ZMod p)
    let W_k := W_int.map (Int.castRingHom k)
    evalModular (modularPolynomial N) W_k.j (W_k.toAffine.veluCurve Ψ).j = 0 := by
  let k := AlgebraicClosure (ZMod p)
  let W_k := W_int.map (Int.castRingHom k)
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hp_prime : p.Prime := Fact.out
  have hW_int_Δ_nz : W_int.Δ ≠ 0 := fun h0 => hp_discr (h0 ▸ dvd_zero _)
  let W_L : WeierstrassCurve L := W_int.map (Int.castRingHom L)
  have : W_L.IsShortNF := WeierstrassCurve.isShortNF_map W_int _
  have : W_L.IsElliptic := by
    rw [WeierstrassCurve.isElliptic_iff, WeierstrassCurve.map_Δ, isUnit_iff_ne_zero, eq_intCast,
      Int.cast_ne_zero]
    exact hW_int_Δ_nz
  obtain ⟨v, hp_mem⟩ := exists_heightOneSpectrum_above_prime L hp_prime
  let R_v := (v.valuation L).valuationSubring
  let κ_v := IsLocalRing.ResidueField R_v
  obtain ⟨ι_κ⟩ := exists_residueField_ringHom L v p hp_mem
  let π : R_v →+* k := ι_κ.comp (IsLocalRing.residue R_v)
  have hN_not_mem : ((N : ℕ) : 𝓞 L) ∉ v.asIdeal := not_mem_ideal_of_coprime v hp_prime hp_mem hpN
  let W_R : WeierstrassCurve R_v := W_int.map (Int.castRingHom R_v)
  have hW_R_bc : W_R.baseChange L = W_L := by
    ext <;> simp [W_R, W_L, WeierstrassCurve.baseChange, eq_intCast]
  have : WeierstrassCurve.IsIntegral R_v W_L.toAffine := ⟨W_R, hW_R_bc⟩
  have hint_eq : WeierstrassCurve.integralModel R_v W_L.toAffine = W_R :=
    WeierstrassCurve.integralModel_eq_of_baseChange_eq hW_R_bc
  have hW_R_Δ_res : IsLocalRing.residue R_v W_R.Δ ≠ 0 := fun h0 => by
    have h0' : ι_κ (IsLocalRing.residue R_v W_R.Δ) = 0 := by rw [h0, map_zero]
    rw [show W_R.Δ = ((W_int.Δ : ℤ) : R_v) by simp [W_R, eq_intCast]] at h0'
    have hZ : ((W_int.Δ : ℤ) : ZMod p) = 0 := (algebraMap (ZMod p) k).injective
      ((by simpa only [eq_intCast, map_intCast] using h0' :
        algebraMap (ZMod p) k ((W_int.Δ : ℤ) : ZMod p) = 0).trans (map_zero _).symm)
    exact hp_discr ((ZMod.intCast_zmod_eq_zero_iff_dvd W_int.Δ p).mp hZ)
  have : W_R.IsElliptic := by
    rw [WeierstrassCurve.isElliptic_iff, ← IsLocalRing.notMem_maximalIdeal]
    exact fun hmem => hW_R_Δ_res ((IsLocalRing.residue_eq_zero_iff _).mpr hmem)
  have : (WeierstrassCurve.integralModel R_v W_L.toAffine).IsElliptic := by rwa [hint_eq]
  let W_red := (WeierstrassCurve.integralModel R_v W_L.toAffine).map (IsLocalRing.residue R_v)
  have hW_red_eq : W_red = W_int.map (Int.castRingHom κ_v) := by
    dsimp [W_red]; rw [hint_eq]; ext <;> simp [W_R, eq_intCast]
  let _ : Algebra κ_v k := ι_κ.toAlgebra
  have hbc_k : (W_red.toAffine ⁄ k) = W_k.toAffine := by
    ext <;> simp [hW_red_eq, W_k, WeierstrassCurve.baseChange, eq_intCast]
  let θ_raw : W_L.toAffine.Point →+ W_k.toAffine.Point :=
    ((AddEquiv.cast (M := fun V : Affine k => V.Point) hbc_k).toAddMonoidHom.comp
      ((Affine.Point.baseChange κ_v k (W' := W_red.toAffine)).comp
        (Affine.Point.equivBaseChangeSelf W_red.toAffine).toAddMonoidHom)).comp
      (Affine.Point.reductionHom (v.valuation L) (W := W_L.toAffine))
  let θ : (W_L.toAffine ⁄ L).toAffine.Point →+ (W_k.toAffine ⁄ k).toAffine.Point :=
    ((Affine.Point.equivBaseChangeSelf W_k.toAffine).toAddMonoidHom.comp θ_raw).comp
      (Affine.Point.equivBaseChangeSelf W_L.toAffine).symm.toAddMonoidHom
  have hθ_inj : Set.InjOn θ (AddSubgroup.torsionBy (W_L.toAffine ⁄ L).toAffine.Point N) := by
    intro P hP Q hQ hPQ
    rw [SetLike.mem_coe] at hP hQ
    have htor : ∀ X ∈ AddSubgroup.torsionBy (W_L.toAffine ⁄ L).toAffine.Point (N : ℤ),
        (Affine.Point.equivBaseChangeSelf W_L.toAffine).symm X ∈
          AddSubgroup.torsionBy W_L.toAffine.Point N := fun X hX => by
      rw [AddSubgroup.torsionBy.nsmul_iff] at hX ⊢; rw [← map_nsmul, hX, map_zero]
    have hred_eq : Affine.Point.reductionHom (v.valuation L)
        ((Affine.Point.equivBaseChangeSelf W_L.toAffine).symm P) =
        Affine.Point.reductionHom (v.valuation L)
          ((Affine.Point.equivBaseChangeSelf W_L.toAffine).symm Q) := by
      dsimp [θ, θ_raw] at hPQ
      exact (Affine.Point.equivBaseChangeSelf W_red.toAffine).injective
        (Affine.Point.map_injective (W' := W_red.toAffine) (Algebra.ofId κ_v k)
          ((AddEquiv.cast (M := fun V : Affine k => V.Point) hbc_k).injective
            ((Affine.Point.equivBaseChangeSelf W_k.toAffine).injective hPQ)))
    exact (Affine.Point.equivBaseChangeSelf W_L.toAffine).symm.injective
      (Affine.Point.injOn_reductionHom_torsionBy (W := W_L.toAffine) v hN_not_mem
        (htor P hP) (htor Q hQ) hred_eq)
  have hNk_nz : ((N : ℤ) : k) ≠ 0 := fun h0 => by
    have hZ : (N : ZMod p) = 0 := (algebraMap (ZMod p) k).injective
      ((by simpa only [Int.cast_natCast, eq_intCast, map_natCast] using h0 :
        algebraMap (ZMod p) k (N : ZMod p) = 0).trans (map_zero _).symm)
    exact hpN ((ZMod.natCast_eq_zero_iff N p).mp hZ)
  have hcard_k : Nat.card (AddSubgroup.torsionBy (W_k.toAffine ⁄ k).toAffine.Point N) = N ^ 2 := by
    simpa only [Int.natAbs_natCast] using W_k.toAffine.natCard_torsionBy (n := (N : ℤ)) hNk_nz
  have : Finite (AddSubgroup.torsionBy (W_L.toAffine ⁄ L).toAffine.Point N) :=
    Nat.finite_of_card_ne_zero (by rw [hcard_L]; positivity)
  have : Finite (AddSubgroup.torsionBy (W_k.toAffine ⁄ k).toAffine.Point N) :=
    Nat.finite_of_card_ne_zero (by rw [hcard_k]; positivity)
  let _ : Fintype (AddSubgroup.torsionBy (W_L.toAffine ⁄ L).toAffine.Point N) := Fintype.ofFinite _
  let _ : Fintype (AddSubgroup.torsionBy (W_k.toAffine ⁄ k).toAffine.Point N) := Fintype.ofFinite _
  let θ_tor : AddSubgroup.torsionBy (W_L.toAffine ⁄ L).toAffine.Point N →+
      AddSubgroup.torsionBy (W_k.toAffine ⁄ k).toAffine.Point N :=
    { toFun := fun P => ⟨θ P.1, by
        rw [AddSubgroup.torsionBy.nsmul_iff, ← map_nsmul,
          AddSubgroup.torsionBy.nsmul_iff.mp P.2, map_zero]⟩
      map_zero' := Subtype.ext (map_zero θ)
      map_add' := fun P Q => Subtype.ext (map_add θ P.1 Q.1) }
  have hθ_tor_bij : Function.Bijective θ_tor :=
    (Fintype.bijective_iff_injective_and_card θ_tor).mpr
      ⟨fun P Q hPQ => Subtype.ext (hθ_inj P.2 Q.2 (congrArg Subtype.val hPQ)), by
        rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcard_L, hcard_k]⟩
  have hΨ_tor : ∀ Q ∈ Ψ, Q ∈ AddSubgroup.torsionBy (W_k.toAffine ⁄ k).toAffine.Point N := fun Q hQ => by
    rw [AddSubgroup.torsionBy.nsmul_iff, ← hΨ_card]
    exact congrArg Subtype.val (card_nsmul_eq_zero' (G := Ψ) (x := ⟨Q, hQ⟩))
  let Φ : AddSubgroup (W_L.toAffine ⁄ L).toAffine.Point :=
    Ψ.comap θ ⊓ AddSubgroup.torsionBy (W_L.toAffine ⁄ L).toAffine.Point N
  let eΦ_fun : Φ →+ Ψ :=
    { toFun := fun P => ⟨θ P.1, P.2.1⟩
      map_zero' := Subtype.ext (map_zero θ)
      map_add' := fun P Q => Subtype.ext (map_add θ P.1 Q.1) }
  let eΦ : Φ ≃+ Ψ := AddEquiv.ofBijective eΦ_fun
    ⟨fun P Q hPQ => Subtype.ext (hθ_inj P.2.2 Q.2.2 (congrArg Subtype.val hPQ)), fun Q => by
      obtain ⟨⟨P, hP_tor⟩, hP_eq⟩ := hθ_tor_bij.2 ⟨Q.1, hΨ_tor Q.1 Q.2⟩
      have hP_eq' : θ P = Q.1 := congrArg Subtype.val hP_eq
      exact ⟨⟨P, by change θ P ∈ Ψ; rw [hP_eq']; exact Q.2, hP_tor⟩, Subtype.ext hP_eq'⟩⟩
  have : Finite Φ := Finite.of_equiv Ψ eΦ.symm.toEquiv
  have : IsAddCyclic Φ := eΦ.symm.isAddCyclic.mp inferInstance
  have hΦ_card : Nat.card Φ = N := (Nat.card_congr eΦ.toEquiv).trans hΨ_card
  have hxCoord_mem_and_map : ∀ P ∈ Φ, (hP0 : P ≠ 0) →
      ∃ hmem : (P.xCoord ∈ R_v), π ⟨P.xCoord, hmem⟩ = (θ P).xCoord := by
    intro P hP hP0
    let P₀ := (Affine.Point.equivBaseChangeSelf W_L.toAffine).symm P
    have hP₀_ne : P₀ ≠ 0 := fun h0 =>
      hP0 ((Affine.Point.equivBaseChangeSelf W_L.toAffine).symm.injective (h0.trans (map_zero _).symm))
    have hNP₀ : N • P₀ = 0 := by
      dsimp [P₀]; rw [← map_nsmul, AddSubgroup.torsionBy.nsmul_iff.mp hP.2, map_zero]
    have hval := Affine.Point.valuation_xCoord_le_one_and_valuation_yCoord_le_one_of_nsmul_eq_zero
      (W := W_L.toAffine) v hN_not_mem hP₀_ne hNP₀
    have hxP₀ : P₀.xCoord = P.xCoord :=
      @Affine.Point.xCoord_equivBaseChangeSelf_symm L _ _ W_L.toAffine P
    have hmem_x : P.xCoord ∈ R_v := (Valuation.mem_valuationSubring_iff _ _).mpr (hxP₀ ▸ hval.1)
    refine ⟨hmem_x, ?_⟩
    rcases hP₀_def : P₀ with _ | ⟨x₀, y₀, hns₀⟩
    · exact absurd hP₀_def hP₀_ne
    · have hx₀_val : v.valuation L x₀ ≤ 1 := by
        rw [show x₀ = P₀.xCoord by rw [hP₀_def, Affine.Point.xCoord_some]]; exact hval.1
      have hns_red := (Affine.some_mem_nonsingularReduction_iff (v.valuation L) hns₀ hx₀_val).mp (by simp)
      have hred_some := Affine.Point.reductionHom_some_of_valuation_le_one (v.valuation L)
        hns₀ hx₀_val hns_red
      have hxR_eq : (⟨x₀, (Valuation.mem_valuationSubring_iff _ _).mpr hx₀_val⟩ : R_v) =
          ⟨P.xCoord, hmem_x⟩ := Subtype.ext (by
        change x₀ = P.xCoord
        rw [← hxP₀, hP₀_def, Affine.Point.xCoord_some])
      dsimp [θ, θ_raw]
      rw [Affine.Point.xCoord_equivBaseChangeSelf, xCoord_cast hbc_k, Affine.Point.xCoord_map,
        Affine.Point.xCoord_equivBaseChangeSelf,
        show (Affine.Point.equivBaseChangeSelf W_L.toAffine).symm P = P₀ from rfl,
        hP₀_def, hred_some, Affine.Point.xCoord_some, hxR_eq]
      rfl
  let _ : Fintype Φ := Fintype.ofFinite Φ
  let _ : Fintype Ψ := Fintype.ofFinite Ψ
  let xR : Φ → R_v := fun P =>
    if h0 : (P.1 : (W_L.toAffine ⁄ L).toAffine.Point) = 0 then 0
    else ⟨P.1.xCoord, (hxCoord_mem_and_map P.1 P.2 h0).choose⟩
  have ha4_L : algebraMap R_v L W_R.a₄ = W_L.a₄ := by
    rw [← WeierstrassCurve.map_a₄, ← WeierstrassCurve.baseChange, hW_R_bc]
  have ha6_L : algebraMap R_v L W_R.a₆ = W_L.a₆ := by
    rw [← WeierstrassCurve.map_a₆, ← WeierstrassCurve.baseChange, hW_R_bc]
  have ha4_k : π W_R.a₄ = W_k.a₄ := by simp [W_R, W_k]
  have ha6_k : π W_R.a₆ = W_k.a₆ := by simp [W_R, W_k]
  obtain ⟨v_R, w_R, hv_L, hw_L, hv_k, hw_k⟩ :=
    veluVW_lift_of_addEquiv π W_R W_L W_k ha4_L ha6_L ha4_k ha6_k Φ Ψ eΦ xR
      (fun P h0 => by dsimp [xR]; rw [dite_eq_right h0])
      (fun P h0 => by dsimp [xR]; rw [dite_eq_right h0]; exact (hxCoord_mem_and_map P.1 P.2 h0).choose_spec)
  let W'_R : WeierstrassCurve R_v := ⟨0, 0, 0, W_R.a₄ - 5 * v_R, W_R.a₆ - 7 * w_R⟩
  have hW'_L : W'_R.map (algebraMap R_v L) = W_L.toAffine.veluCurve Φ := by
    rw [veluCurve_eq_shortWeierstrass]
    ext <;> simp only [W'_R, WeierstrassCurve.map, map_zero, map_sub, map_mul, map_ofNat,
      hv_L, hw_L, ha4_L, ha6_L]
  have : W_k.IsShortNF := WeierstrassCurve.isShortNF_map W_int _
  have hW'_k : W'_R.map π = W_k.toAffine.veluCurve Ψ := by
    rw [veluCurve_eq_shortWeierstrass]
    ext <;> simp only [W'_R, WeierstrassCurve.map, map_zero, map_sub, map_mul, map_ofNat,
      hv_k, hw_k, ha4_k, ha6_k]
  have : (W_k.toAffine.veluCurve Ψ).IsElliptic := by
    change ((W_k.toAffine.veluCurve Ψ).toAffine).IsElliptic; infer_instance
  have hW'_res : IsLocalRing.residue R_v W'_R.Δ ≠ 0 := fun h0 => by
    have h0' : π W'_R.Δ = 0 := by dsimp [π]; rw [h0, map_zero]
    rw [← WeierstrassCurve.map_Δ, hW'_k] at h0'
    exact (W_k.toAffine.veluCurve Ψ).isUnit_Δ.ne_zero h0'
  have : W'_R.IsElliptic := by
    rw [WeierstrassCurve.isElliptic_iff, ← IsLocalRing.notMem_maximalIdeal]
    exact fun hmem => hW'_res ((IsLocalRing.residue_eq_zero_iff _).mpr hmem)
  let σ : L →+* ℂ := (IsAlgClosed.lift : L →ₐ[ℚ] ℂ).toRingHom
  let W_C := W_L.map σ
  have : W_C.IsElliptic := inferInstance
  let Φ_C : AddSubgroup (W_C.toAffine ⁄ ℂ).toAffine.Point := Φ.map (pointMapBaseChange W_L σ)
  let eΦ_C : Φ ≃+ Φ_C := Φ.equivMapOfInjective (pointMapBaseChange W_L σ) (pointMapBaseChange_injective W_L σ)
  have : Finite Φ_C := Finite.of_equiv Φ eΦ_C.toEquiv
  have : IsAddCyclic Φ_C := eΦ_C.isAddCyclic.mp inferInstance
  have hΦ_C_card : Nat.card Φ_C = N := (Nat.card_congr eΦ_C.symm.toEquiv).trans hΦ_card
  have hV_C_map : (W_L.toAffine.veluCurve Φ).map σ = W_C.toAffine.veluCurve Φ_C :=
    map_veluCurve_of_isShortNF σ W_L Φ Φ_C (fun Q' => by simp [Φ_C])
  have hev_C : evalModular (modularPolynomial N) W_C.j (W_C.toAffine.veluCurve Φ_C).j = 0 := by
    have : NeZero (Nat.card Φ_C) := ⟨(hΦ_C_card ▸ hN).ne'⟩
    rw [← evalModular_modularPolynomial_congr hΦ_C_card]
    exact evalModular_modularPolynomial_j_veluCurve_eq_zero_of_curve W_C Φ_C (hΦ_C_card ▸ hN)
  have hev_L : evalModular (modularPolynomial N) W_L.j (W_L.toAffine.veluCurve Φ).j = 0 :=
    σ.injective (by
      rw [evalModular_map, (WeierstrassCurve.map_j W_L σ).symm,
        ← WeierstrassCurve.map_j (W_L.toAffine.veluCurve Φ) σ, j_congr hV_C_map, hev_C, map_zero])
  have hev_R : evalModular (modularPolynomial N) W_R.j W'_R.j = 0 :=
    (FaithfulSMul.algebraMap_injective R_v L) (by
      rw [evalModular_map, ← WeierstrassCurve.map_j W_R,
        j_congr (show W_R.map (algebraMap R_v L) = W_L from hW_R_bc),
        ← WeierstrassCurve.map_j W'_R, j_congr hW'_L, hev_L, map_zero])
  have hj1_k : π W_R.j = W_k.j := by
    rw [← WeierstrassCurve.map_j]; exact j_congr (by ext <;> simp [W_R, W_k, eq_intCast])
  have hj2_k : π W'_R.j = (W_k.toAffine.veluCurve Ψ).j := by
    rw [← WeierstrassCurve.map_j]; exact j_congr hW'_k
  calc evalModular (modularPolynomial N) W_k.j (W_k.toAffine.veluCurve Ψ).j
      = π (evalModular (modularPolynomial N) W_R.j W'_R.j) := by
          rw [evalModular_map, hj1_k, hj2_k]
    _ = 0 := by rw [hev_R, map_zero]

/-- Lifting from `𝔽_p̄` to `L = ℚ(W[N])` shows that whenever `W_k` (`p ∤ Δ(W_int)`) admits a
finite cyclic subgroup `Ψ` of order `N` (`p ∤ N`), the modular polynomial `Φ_N` vanishes at
`(j(W_k), j(W_k / Ψ))`. -/
theorem evalModular_modularPolynomial_j_veluCurve_mod_p_eq_zero
    [W_int.IsShortNF] (p : ℕ) [Fact p.Prime] (hp_discr : ¬ ((p : ℤ) ∣ W_int.Δ))
    [(W_int.map (Int.castRingHom (AlgebraicClosure (ZMod p)))).IsElliptic]
    (N : ℕ) [NeZero N] (hpN : ¬ p ∣ N)
    (Ψ : AddSubgroup ((W_int.map (Int.castRingHom (AlgebraicClosure (ZMod p)))).toAffine ⁄
      (AlgebraicClosure (ZMod p))).toAffine.Point)
    [Finite Ψ] [IsAddCyclic Ψ] (hΨ_card : Nat.card Ψ = N) :
    let k := AlgebraicClosure (ZMod p)
    let W_k := W_int.map (Int.castRingHom k)
    evalModular (modularPolynomial N) W_k.j (W_k.toAffine.veluCurve Ψ).j = 0 := by
  have hW_int_Δ_nz : W_int.Δ ≠ 0 := fun h0 => hp_discr (h0 ▸ dvd_zero _)
  obtain ⟨L, _, _, hcard_L⟩ := exists_numberField_full_torsion W_int hW_int_Δ_nz N
  exact evalModular_modularPolynomial_j_veluCurve_mod_p_of_numberField W_int p hp_discr L N
    hpN hcard_L Ψ hΨ_card

end ModularLift

/-! ## Section 4: Diagonal modular polynomial descent and Hilbert class polynomials -/

section HilbertClassDescent

open scoped Classical

private lemma dvd_pow_of_forall_isRoot_of_splits {F : Type*} [Field F] [IsAlgClosed F]
    (P : F[X]) : ∀ (n : ℕ) (f : F[X]), f.natDegree = n → f.Monic →
      (∀ x : F, f.IsRoot x → P.IsRoot x) → f ∣ P ^ f.natDegree
  | 0, f, hdeg, hf_monic, _ => by rw [Polynomial.eq_one_of_monic_natDegree_zero hf_monic hdeg]; exact one_dvd _
  | n + 1, f, hdeg, hf_monic, hroots => by
    have hdeg_ne : f.degree ≠ 0 := fun h0 => by
      have : f.natDegree = 0 := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr h0.le; omega
    obtain ⟨a, ha⟩ := (IsAlgClosed.splits f).exists_eval_eq_zero hdeg_ne
    obtain ⟨q, hfq⟩ := Polynomial.dvd_iff_isRoot.mpr (ha : f.IsRoot a)
    have hP_dvd : Polynomial.X - Polynomial.C a ∣ P := Polynomial.dvd_iff_isRoot.mpr (hroots a ha)
    have hmonic_lin : (Polynomial.X - Polynomial.C a).Monic := Polynomial.monic_X_sub_C a
    have hq_monic : q.Monic := hmonic_lin.of_mul_monic_left (hfq ▸ hf_monic)
    have hq_deg : q.natDegree = n := by
      have := congrArg Polynomial.natDegree hfq
      rw [hdeg, Polynomial.natDegree_mul hmonic_lin.ne_zero hq_monic.ne_zero,
        Polynomial.natDegree_X_sub_C] at this
      omega
    have hq_dvd := dvd_pow_of_forall_isRoot_of_splits P n q hq_deg hq_monic fun x hx =>
      hroots x (by rw [hfq, Polynomial.IsRoot.def, Polynomial.eval_mul,
        Polynomial.IsRoot.def.mp hx, mul_zero])
    rw [hq_deg] at hq_dvd
    conv_lhs => rw [hfq]
    conv_rhs => rw [hdeg, pow_succ']
    exact mul_dvd_mul hP_dvd hq_dvd

/-- Given a non-CM elliptic curve `E/ℤ`, good reduction at prime `p`, a twist `E_d` over `𝔽_p`,
and a finite cyclic subgroup `Ψ ≤ E_d(𝔽_p̄)` of non-square order `N` (`p ∤ N`) such that
`j(E_d / Ψ) = j(E_d)`, there exists a discriminant `D ≤ 4 * N` and an integral Hilbert class
polynomial `H` whose cleared rational evaluation at `(jNum E, jDen E)` is nonzero and divisible
by `p`. -/
theorem exists_hilbertClassPoly_dvd_of_cyclic_isogeny_mod_p (E : EllipticModelℤ)
    (hNonCM : E.IsNonCM) (p : ℕ) [Fact p.Prime] (hp_good : E.HasGoodReductionAt p)
    (d : (ZMod p)ˣ) [(E.twistCurve (d : ZMod p)).IsElliptic]
    (N : ℕ) (hN_pos : 0 < N) (hpN : ¬ p ∣ N) (hN_ns : ¬ IsSquare N)
    (Ψ : AddSubgroup (((E.twistCurve (d : ZMod p)).baseChange
      (AlgebraicClosure (ZMod p))).toAffine ⁄ (AlgebraicClosure (ZMod p))).toAffine.Point)
    [Finite Ψ] [IsAddCyclic Ψ] (hΨ_card : Nat.card Ψ = N)
    (hΨ_j : ((((E.twistCurve (d : ZMod p)).baseChange
      (AlgebraicClosure (ZMod p))).toAffine.veluCurve Ψ).j) =
      ((E.twistCurve (d : ZMod p)).baseChange (AlgebraicClosure (ZMod p))).j) :
    ∃ D : ℕ, ∃ _ : NeZero D, D ≤ 4 * N ∧ ∃ H : ℤ[X],
      H.map (Int.castRingHom ℂ) = TauCeti.BinaryQuadraticForm.hilbertClassPolynomial D ∧
      ratClearedEval H (jNum E) (jDen E) ≠ 0 ∧
      (p : ℤ) ∣ ratClearedEval H (jNum E) (jDen E) := by
  classical
  have : NeZero N := ⟨hN_pos.ne'⟩
  let k := AlgebraicClosure (ZMod p)
  let d₀ : ℤ := ((d : ZMod p).val : ℤ)
  have hd₀_p : (d₀ : ZMod p) = (d : ZMod p) := by simp [d₀]
  have hd₀_ndvd : ¬ ((p : ℤ) ∣ d₀) := fun hdvd =>
    d.ne_zero (hd₀_p ▸ (ZMod.intCast_zmod_eq_zero_iff_dvd d₀ p).mpr hdvd)
  let W_int : WeierstrassCurve ℤ := E.twistCurve d₀
  have : W_int.IsShortNF := ⟨rfl, rfl, rfl⟩
  have hW_int_Δ : ¬ ((p : ℤ) ∣ W_int.Δ) := fun hdvd => by
    rw [show W_int.Δ = d₀ ^ 6 * E.discr from E.twistCurve_Δ d₀] at hdvd
    have hp_int_prime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp_good.1
    rcases hp_int_prime.dvd_or_dvd hdvd with hd6 | hE
    · exact hd₀_ndvd (hp_int_prime.dvd_of_dvd_pow hd6)
    · exact hp_good.2 hE
  have hWk_eq : W_int.map (Int.castRingHom k) = (E.twistCurve (d : ZMod p)).baseChange k := by
    have h1 : W_int.map (Int.castRingHom (ZMod p)) = E.twistCurve (d : ZMod p) := by
      simp [W_int, E.twistCurve_map, hd₀_p]
    rw [← h1, WeierstrassCurve.baseChange, WeierstrassCurve.map_map]; congr 1
  have : (W_int.map (Int.castRingHom k)).IsElliptic := by rw [hWk_eq]; infer_instance
  have : (E.toWeierstrassCurve (ZMod p)).IsElliptic := E.isElliptic_zmod hp_good
  have hbc_Ψ : ((W_int.map (Int.castRingHom k)).toAffine ⁄ k).toAffine =
      (((E.twistCurve (d : ZMod p)).baseChange k).toAffine ⁄ k).toAffine := by rw [hWk_eq]
  let hΨ_eq : ((W_int.map (Int.castRingHom k)).toAffine ⁄ k).toAffine.Point ≃+
      (((E.twistCurve (d : ZMod p)).baseChange k).toAffine ⁄ k).toAffine.Point :=
    AddEquiv.cast (M := fun V : Affine k => V.Point) hbc_Ψ
  let Ψ' : AddSubgroup ((W_int.map (Int.castRingHom k)).toAffine ⁄ k).toAffine.Point :=
    Ψ.comap hΨ_eq.toAddMonoidHom
  let eΨ' : Ψ' ≃+ Ψ :=
    { toFun := fun P => ⟨hΨ_eq P.1, P.2⟩
      invFun := fun Q => ⟨hΨ_eq.symm Q.1, by simp [Ψ']⟩
      left_inv := fun P => Subtype.ext (hΨ_eq.symm_apply_apply P.1)
      right_inv := fun Q => Subtype.ext (hΨ_eq.apply_symm_apply Q.1)
      map_add' := fun P Q => Subtype.ext (map_add hΨ_eq P.1 Q.1) }
  have : Finite Ψ' := Finite.of_equiv Ψ eΨ'.symm.toEquiv
  have : IsAddCyclic Ψ' := eΨ'.symm.isAddCyclic.mp inferInstance
  have hev_mod := evalModular_modularPolynomial_j_veluCurve_mod_p_eq_zero W_int p hW_int_Δ N
    hpN Ψ' ((Nat.card_congr eΨ'.toEquiv).trans hΨ_card)
  have hvelu_j_eq : ((W_int.map (Int.castRingHom k)).toAffine.veluCurve Ψ').j =
      ((E.twistCurve (d : ZMod p)).baseChange k).j := by
    have : (W_int.map (Int.castRingHom k)).IsShortNF := WeierstrassCurve.isShortNF_map W_int _
    have : ((E.twistCurve (d : ZMod p)).baseChange k).IsShortNF := by
      constructor <;> simp [WeierstrassCurve.baseChange, EllipticModelℤ.twistCurve]
    have ha4 : ((W_int.a₄ : ℤ) : k) = ((E.twistCurve (d : ZMod p)).baseChange k).a₄ := by
      simpa [WeierstrassCurve.map_a₄, eq_intCast] using congrArg WeierstrassCurve.a₄ hWk_eq
    have ha6 : ((W_int.a₆ : ℤ) : k) = ((E.twistCurve (d : ZMod p)).baseChange k).a₆ := by
      simpa [WeierstrassCurve.map_a₆, eq_intCast] using congrArg WeierstrassCurve.a₆ hWk_eq
    let _ : Fintype Ψ' := Fintype.ofFinite Ψ'
    let _ : Fintype Ψ := Fintype.ofFinite Ψ
    have hx : ∀ P : Ψ', P.1.xCoord = (eΨ' P).1.xCoord := fun P =>
      (xCoord_cast hbc_Ψ P.1).symm
    have h0 : ∀ P : Ψ', P.1 = 0 ↔ (eΨ' P).1 = 0 := fun P =>
      ⟨fun hp => by rw [show P = 0 from Subtype.ext hp, map_zero, AddSubgroup.coe_zero],
        fun hp => congrArg Subtype.val (eΨ'.map_eq_zero_iff.mp (Subtype.ext hp))⟩
    have hv_eq : veluV (W_int.map (Int.castRingHom k)) Ψ' =
        veluV ((E.twistCurve (d : ZMod p)).baseChange k) Ψ := by
      rw [veluV_eq_sum_fintype, veluV_eq_sum_fintype]
      refine Fintype.sum_equiv eΨ'.toEquiv _ _ fun P => ?_
      simp only [WeierstrassCurve.map_a₄, eq_intCast]; simp [h0 P, hx P, ha4]
    have hw_eq : veluW (W_int.map (Int.castRingHom k)) Ψ' =
        veluW ((E.twistCurve (d : ZMod p)).baseChange k) Ψ := by
      rw [veluW_eq_sum_fintype, veluW_eq_sum_fintype]
      refine Fintype.sum_equiv eΨ'.toEquiv _ _ fun P => ?_
      simp only [WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆, eq_intCast]
      simp [h0 P, hx P, ha4, ha6]
    have hV_eq : (W_int.map (Int.castRingHom k)).toAffine.veluCurve Ψ' =
        ((E.twistCurve (d : ZMod p)).baseChange k).toAffine.veluCurve Ψ := by
      rw [veluCurve_eq_shortWeierstrass, veluCurve_eq_shortWeierstrass,
        show (W_int.map (Int.castRingHom k)).a₄ = ((E.twistCurve (d : ZMod p)).baseChange k).a₄ by
          rw [hWk_eq],
        show (W_int.map (Int.castRingHom k)).a₆ = ((E.twistCurve (d : ZMod p)).baseChange k).a₆ by
          rw [hWk_eq], hv_eq, hw_eq]
    rw [j_congr hV_eq, hΨ_j]
  have hj_eq_ZMod : ((E.twistCurve (d : ZMod p)).baseChange k).j =
      algebraMap (ZMod p) k ((E.toWeierstrassCurve (ZMod p)).j) := by
    change ((E.twistCurve (d : ZMod p)).map (algebraMap (ZMod p) k)).j = _
    rw [WeierstrassCurve.map_j, twistCurve_j_eq E d.ne_zero]
  have hdiag_k : ((diagModularPolynomial N).map (Int.castRingHom k)).eval
      (algebraMap (ZMod p) k ((E.toWeierstrassCurve (ZMod p)).j)) = 0 := by
    rw [eval_diagModularPolynomial, ← hj_eq_ZMod]
    nth_rw 2 [← hvelu_j_eq]
    nth_rw 1 [← j_congr hWk_eq]
    exact hev_mod
  have hdiag_p : ((diagModularPolynomial N).map (Int.castRingHom (ZMod p))).eval
      ((jNum E : ZMod p) / (jDen E : ZMod p)) = 0 := (algebraMap (ZMod p) k).injective (by
    rw [← j_eq_jNum_div_jDen E, map_zero, ← hdiag_k, Polynomial.eval_map, Polynomial.eval_map,
      Polynomial.hom_eval₂]; rfl)
  obtain ⟨uF, huF⟩ := isUnit_leadingCoeff_diagModularPolynomial_of_not_isSquare hN_ns
  let F₁ : ℤ[X] := if uF = 1 then diagModularPolynomial N else -(diagModularPolynomial N)
  have hF₁_monic : F₁.Monic := by
    rcases Int.units_eq_one_or uF with rfl | rfl
    · simpa [F₁, Polynomial.Monic] using huF.symm
    · simp only [F₁, show ((-1 : ℤˣ) = 1) = False from by decide, ↓reduceIte]
      rw [Polynomial.Monic, Polynomial.leadingCoeff_neg, ← huF]; norm_num
  let S : Finset ℕ := (Finset.Icc 3 (4 * N)).filter (fun D => D % 4 = 0 ∨ D % 4 = 3)
  let H_fn : ℕ → ℤ[X] := fun D =>
    if hD : 0 < D then haveI : NeZero D := ⟨hD.ne'⟩; (exists_intPoly_hilbertClassPolynomial (n := D)).choose
    else 1
  have hH_spec : ∀ D ∈ S, ∀ [NeZero D], (H_fn D).map (Int.castRingHom ℂ) =
      TauCeti.BinaryQuadraticForm.hilbertClassPolynomial D := fun D hD _ => by
    have hD3 : 3 ≤ D := (Finset.mem_Icc.mp (Finset.mem_filter.mp hD).1).1
    dsimp only [H_fn]; split_ifs with hDpos
    · exact (exists_intPoly_hilbertClassPolynomial (n := D)).choose_spec.2
    · omega
  let P : ℤ[X] := ∏ D ∈ S, H_fn D
  have hroots_C : ∀ z : ℂ, (F₁.map (Int.castRingHom ℂ)).IsRoot z →
      (P.map (Int.castRingHom ℂ)).IsRoot z := fun z hz => by
    have hz_diag : ((diagModularPolynomial N).map (Int.castRingHom ℂ)).IsRoot z := by
      dsimp [F₁] at hz; split_ifs at hz
      · exact hz
      · simpa only [Polynomial.map_neg, Polynomial.IsRoot.def, Polynomial.eval_neg, neg_eq_zero] using hz
    obtain ⟨D, hD_nz, hD3, hD4N, hDmod4, hD_root⟩ :=
      exists_isRoot_hilbertClassPolynomial_of_isRoot_diagModularPolynomial hN_ns hz_diag
    have := hD_nz
    have hDS : D ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hD3, hD4N⟩, hDmod4⟩
    rw [Polynomial.IsRoot.def, Polynomial.map_prod, Polynomial.eval_prod]
    exact Finset.prod_eq_zero hDS (by rwa [hH_spec D hDS])
  have hdvd_C : F₁.map (Int.castRingHom ℂ) ∣ (P ^ F₁.natDegree).map (Int.castRingHom ℂ) := by
    rw [Polynomial.map_pow, ← Polynomial.natDegree_map_eq_of_injective Int.cast_injective
      (f := Int.castRingHom ℂ) (p := F₁)]
    exact dvd_pow_of_forall_isRoot_of_splits (P.map (Int.castRingHom ℂ))
      (F₁.map (Int.castRingHom ℂ)).natDegree (F₁.map (Int.castRingHom ℂ)) rfl
      (hF₁_monic.map _) hroots_C
  have hdvd_Z : F₁ ∣ P ^ F₁.natDegree := by
    rw [← Polynomial.modByMonic_eq_zero_iff_dvd hF₁_monic]
    apply Polynomial.map_injective (Int.castRingHom ℂ) Int.cast_injective
    rw [Polynomial.map_modByMonic _ hF₁_monic, Polynomial.map_zero,
      Polynomial.modByMonic_eq_zero_iff_dvd (hF₁_monic.map _)]
    exact hdvd_C
  have hF₁_p : (F₁.map (Int.castRingHom (ZMod p))).eval ((jNum E : ZMod p) / (jDen E : ZMod p)) = 0 := by
    dsimp [F₁]; split_ifs <;> simp [hdiag_p]
  have hP_p : (P.map (Int.castRingHom (ZMod p))).eval ((jNum E : ZMod p) / (jDen E : ZMod p)) = 0 := by
    obtain ⟨Q, hQ⟩ := hdvd_Z
    apply eq_zero_of_pow_eq_zero (n := F₁.natDegree)
    have hmap := congrArg (fun pPoly : ℤ[X] =>
      (pPoly.map (Int.castRingHom (ZMod p))).eval ((jNum E : ZMod p) / (jDen E : ZMod p))) hQ
    rwa [Polynomial.map_pow, Polynomial.map_mul, Polynomial.eval_pow, Polynomial.eval_mul,
      hF₁_p, zero_mul] at hmap
  rw [Polynomial.map_prod, Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hP_p
  obtain ⟨D, hDS, hD_eval⟩ := hP_p
  have hD3 : 3 ≤ D := (Finset.mem_Icc.mp (Finset.mem_filter.mp hDS).1).1
  have hD4N : D ≤ 4 * N := (Finset.mem_Icc.mp (Finset.mem_filter.mp hDS).1).2
  have : NeZero D := ⟨by omega⟩
  refine ⟨D, ‹NeZero D›, hD4N, H_fn D, hH_spec D hDS, ?_, ?_⟩
  · intro h0
    have hvC : ((jDen E : ℤ) : ℂ) ≠ 0 := by exact_mod_cast (jDen_pos E).ne'
    have hcleared := ratClearedEval_cast_field (H_fn D) (jNum E) hvC
    rw [h0, Int.cast_zero, eq_comm, mul_eq_zero] at hcleared
    have heval0 : ((H_fn D).map (Int.castRingHom ℂ)).eval ((jNum E : ℂ) / ((jDen E : ℤ) : ℂ)) = 0 :=
      hcleared.resolve_left (pow_ne_zero _ hvC)
    rw [hH_spec D hDS] at heval0
    have : (E.toWeierstrassCurve ℚ).IsElliptic := E.isElliptic_of_charZero
    have hjC : ((E.toWeierstrassCurve ℚ).j : ℂ) = (jNum E : ℂ) / (jDen E : ℂ) := by
      rw [j_eq_jNum_div_jDen E (F := ℚ)]; push_cast; rfl
    exact hilbertClassPolynomial_eval_ne_zero_of_isNonCM (E.toWeierstrassCurve ℚ) hNonCM (n := D)
      (by simpa [Polynomial.aeval_def, hjC] using heval0)
  · have hv_p : ((jDen E : ℤ) : ZMod p) ≠ 0 := fun h0 =>
      not_dvd_jDen_of_hasGoodReductionAt E hp_good
        ((ZMod.intCast_zmod_eq_zero_iff_dvd (jDen E : ℤ) p).mp h0)
    have hrat_p : (ratClearedEval (H_fn D) (jNum E) (jDen E) : ZMod p) = 0 := by
      rw [ratClearedEval_cast_field (H_fn D) (jNum E) hv_p]; push_cast; rw [hD_eval, mul_zero]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hrat_p

end HilbertClassDescent

end Kummer.Schoof
