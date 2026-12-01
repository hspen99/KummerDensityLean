/-
Copyright (c) 2026 Kummer Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Kummer.Preliminaries.PlaceCounts
public import Mathlib.Algebra.Polynomial.HasseDeriv
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.FieldTheory.SeparableClosure
public import Mathlib.FieldTheory.SeparableDegree
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.RingTheory.Discriminant
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.PowerSeries.Order
public import Mathlib.RingTheory.PowerSeries.Substitution
public import TauCeti.FieldTheory.Finite.Frobenius
public import TauCeti.FieldTheory.Finite.FrobeniusFixed
public import TauCeti.FieldTheory.FunctionField.ConstantField
public import TauCeti.FieldTheory.FunctionField.Different.Basic
public import TauCeti.FieldTheory.FunctionField.Different.Complementary
public import TauCeti.FieldTheory.FunctionField.Different.Divisor
public import TauCeti.FieldTheory.FunctionField.Different.Hurwitz
public import TauCeti.FieldTheory.FunctionField.Different.Tame
public import TauCeti.FieldTheory.FunctionField.Differential.Kaehler
public import TauCeti.FieldTheory.FunctionField.Divisor.Conorm
public import TauCeti.FieldTheory.FunctionField.Divisor.ConstantField
public import TauCeti.FieldTheory.FunctionField.Divisor.ProductFormula
public import TauCeti.FieldTheory.FunctionField.Divisor.RatFunc
public import TauCeti.FieldTheory.FunctionField.Frobenius
public import TauCeti.FieldTheory.FunctionField.GeometricDegree
public import TauCeti.FieldTheory.FunctionField.Place.Approximation
public import TauCeti.FieldTheory.FunctionField.Place.BoundedDegree
public import TauCeti.FieldTheory.FunctionField.Place.ConstantField
public import TauCeti.FieldTheory.FunctionField.Place.Degree
public import TauCeti.FieldTheory.FunctionField.Place.Equiv
public import TauCeti.FieldTheory.FunctionField.Place.Extension.Basic
public import TauCeti.FieldTheory.FunctionField.Place.Extension.Degree
public import TauCeti.FieldTheory.FunctionField.Place.Extension.Existence
public import TauCeti.FieldTheory.FunctionField.Place.Extension.Fibre
public import TauCeti.FieldTheory.FunctionField.Place.Extension.Fundamental
public import TauCeti.FieldTheory.FunctionField.Place.Extension.Galois
public import TauCeti.FieldTheory.FunctionField.Place.Extension.IntegralBasis.Basic
public import TauCeti.FieldTheory.FunctionField.Place.Extension.Splitting.Basic
public import TauCeti.FieldTheory.FunctionField.Place.Extension.Tower
public import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Basic
public import TauCeti.FieldTheory.FunctionField.Place.Zeros
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.Basic
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.Genus
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.RatFunc
public import TauCeti.FieldTheory.FunctionField.SeparablyGenerated
public import TauCeti.FieldTheory.Galois.FixedField
public import TauCeti.FieldTheory.IntermediateField.LinearDisjoint
public import TauCeti.FieldTheory.RatFunc.Automorphism
public import TauCeti.FieldTheory.RatFunc.Transcendental
public import TauCeti.RingTheory.Henselian.Basic
import Mathlib.FieldTheory.RatFunc.IntermediateField
import TauCeti.FieldTheory.FunctionField.ConstantExtension.Algebraic
import TauCeti.FieldTheory.FunctionField.ConstantExtension.Basic
import TauCeti.FieldTheory.FunctionField.ConstantExtension.Basis
import TauCeti.FieldTheory.FunctionField.ConstantExtension.Degree
import TauCeti.FieldTheory.FunctionField.ConstantExtension.Fibre
import TauCeti.FieldTheory.FunctionField.ConstantExtension.Genus.Basic
import TauCeti.FieldTheory.FunctionField.ConstantExtension.IntegralBasis
import TauCeti.FieldTheory.FunctionField.ConstantExtension.ResidueField
import TauCeti.FieldTheory.FunctionField.ConstantExtension.Unramified
import TauCeti.RingTheory.PowerSeries.Hensel
import TauCeti.RingTheory.PowerSeries.Trunc

/-!
# Bombieri–Stepanov bound for function fields over finite fields

We prove Bombieri's version of Stepanov's method for the Hasse–Weil bound along an arithmetic
subsequence of constant-field extensions `d₀ * r`, and assemble the pieces into
`Kummer.stepanov_bombieri_subseq_bound`:

1. `Kummer.exists_constantExtension` and
   `Kummer.zetaPlaceSum_eq_cardDegOnePlaces_constantExtension`: existence of constant extensions of
   arbitrary degree `n ≥ 1` and identification of `zetaPlaceSum Fq F n` with `cardDegOnePlaces` of
   the constant extension `F' / Kn`.
2. Stepanov's auxiliary-function upper bound for function fields with a separating element over
   sufficiently large finite fields, with constants governed uniformly by the base cover.
3. Stichtenoth's constant-field Galois twists (Lemma 5.2.2) to turn upper bounds on twists into
   both upper and lower bounds on `cardDegOnePlaces`, yielding `stepanov_bombieri_subseq_bound`.
-/

public section

namespace Kummer

open scoped IntermediateField Polynomial PowerSeries LaurentSeries WithZero BigOperators nonZeroDivisors

section ConstantExtensionCounts

private lemma finiteDimensional_of_finite (K L : Type*) [Field K] [Field L] [Finite L]
    [Algebra K L] : FiniteDimensional K L :=
  let _ := Fintype.ofFinite L
  Module.finite_def.mpr ⟨Finset.univ, by simp⟩

private lemma degree_eq_one_iff_restrict_degree_dvd_of_finite {k k' F F' : Type*}
    [Field k] [Finite k] [Field k'] [Finite k'] [Field F] [Field F']
    [Algebra k k'] [Algebra k F] [Algebra k F'] [Algebra k' F'] [Algebra F F']
    [IsScalarTower k k' F'] [IsScalarTower k F F']
    [Algebra.IsIntegral F F']
    (hF : TauCeti.IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (hcomp : TauCeti.constantCompositum F k' F' = ⊤) (P' : TauCeti.Place k' F') :
    P'.degree = 1 ↔ (P'.restrict k F).degree ∣ Module.finrank k k' := by
  have _ : PerfectField k := PerfectField.ofFinite
  have _ : FiniteDimensional k k' := finiteDimensional_of_finite k k'
  have _ : Algebra.IsSeparable k k' := inferInstance
  refine ⟨fun hP' ↦ ?_, fun hdvd ↦ ?_⟩
  · have hm := TauCeti.Place.finrank_mul_degree_eq_relativeDegree_mul_degree_restrict k F P'
    rw [hP', mul_one] at hm
    exact hm ▸ dvd_mul_left _ _
  · have _ := (P'.restrict k F).finiteDimensional_residueField hF
    rw [TauCeti.Place.degree_eq_finrank] at hdvd
    obtain ⟨φ⟩ := _root_.FiniteField.nonempty_algHom_of_finrank_dvd hdvd
    exact TauCeti.Place.degree_eq_one_of_constantCompositum_eq_top hF hex hcomp P' φ

private theorem exists_constantExtension.{u₁, u₂} (Fq : Type u₁) (F : Type u₂)
    [Field Fq] [Finite Fq] [Field F] [Algebra Fq F]
    (_hF : TauCeti.IsFunctionField Fq F) {n : ℕ} (hn : 1 ≤ n) :
    ∃ (Kn : Type u₂) (F' : Type u₂) (_ : Field Kn) (_ : Finite Kn) (_ : Algebra Fq Kn)
      (_ : Field F') (_ : Algebra Fq F') (_ : Algebra F F') (_ : Algebra Kn F')
      (_ : IsScalarTower Fq F F') (_ : IsScalarTower Fq Kn F'),
      Module.finrank Fq Kn = n ∧ TauCeti.constantCompositum F Kn F' = ⊤ := by
  classical
  let _ : Fintype Fq := Fintype.ofFinite Fq
  let Ω := AlgebraicClosure F
  set q : ℕ := Nat.card Fq
  have hq : 1 < q := Finite.one_lt_card
  have hqn : 1 < q ^ n := Nat.one_lt_pow (by omega) hq
  let Kn : IntermediateField Fq Ω :=
    { toSubalgebra := TauCeti.FiniteField.frobeniusFixedSubalgebra Fq Ω n
      inv_mem' := fun a ha ↦ by
        change a ∈ TauCeti.FiniteField.frobeniusFixedSubalgebra Fq Ω n at ha
        change a⁻¹ ∈ TauCeti.FiniteField.frobeniusFixedSubalgebra Fq Ω n
        rw [TauCeti.FiniteField.mem_frobeniusFixedSubalgebra] at ha ⊢
        rw [inv_pow, ha] }
  have : Finite Kn :=
    TauCeti.FiniteField.finite_frobeniusFixedSubalgebra (K := Fq) (A := Ω) (by omega)
  let g : Fq[X] := Polynomial.X ^ (q ^ n) - Polynomial.X
  have hg_sep : g.Separable := by
    obtain ⟨p, _, m, _, hcard⟩ := FiniteField.card' Fq
    have hdvd : p ∣ q ^ n := by
      dsimp [q]
      rw [Nat.card_eq_fintype_card, hcard, ← pow_mul]
      exact dvd_pow_self p (Nat.mul_pos m.pos (by omega)).ne'
    have hderiv : Polynomial.derivative g = -1 := by
      dsimp [g]
      rw [Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_X,
        (CharP.cast_eq_zero_iff Fq p _).mpr hdvd]
      simp
    exact ⟨0, -1, by simp [hderiv]⟩
  have hg_natDeg : g.natDegree = q ^ n := by
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt] <;> simp [hqn]
  have hg_ne : g ≠ 0 := ((Polynomial.monic_X_pow (q ^ n)).sub_of_left
    (by rw [Polynomial.degree_X, Polynomial.degree_X_pow]; exact_mod_cast hqn)).ne_zero
  have hroot_eq : (Kn : Set Ω) = g.rootSet Ω := by
    ext a
    change a ∈ TauCeti.FiniteField.frobeniusFixedSubalgebra Fq Ω n ↔ a ∈ g.rootSet Ω
    rw [TauCeti.FiniteField.mem_frobeniusFixedSubalgebra, Polynomial.mem_rootSet]
    refine ⟨fun h ↦ ⟨hg_ne, ?_⟩, fun ⟨_, h⟩ ↦ ?_⟩ <;>
      simpa [g, q, Nat.card_eq_fintype_card, sub_eq_zero] using h
  have hcard_Kn : Nat.card Kn = q ^ n := by
    let _ := g.rootSetFintype Ω
    have hcard_root := Polynomial.card_rootSet_eq_natDegree hg_sep
      (IsAlgClosed.splits (g.map (algebraMap Fq Ω)))
    have hcoe : Nat.card (Kn : Set Ω) = Nat.card (g.rootSet Ω) := by rw [hroot_eq]
    change Nat.card (Kn : Set Ω) = q ^ n
    rw [hcoe, Nat.card_eq_fintype_card]
    exact hcard_root.trans hg_natDeg
  have hdeg_Kn : Module.finrank Fq Kn = n := by
    have hpow := Module.natCard_eq_pow_finrank (K := Fq) (V := Kn)
    rw [hcard_Kn] at hpow
    exact Nat.pow_right_injective hq hpow.symm
  let F' : IntermediateField F Ω := IntermediateField.adjoin F (Kn : Set Ω)
  let iKn : Kn →+* F' :=
    { toFun := fun a ↦ ⟨a.1, IntermediateField.subset_adjoin F (Kn : Set Ω) a.2⟩
      map_one' := rfl, map_mul' := fun _ _ ↦ rfl, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  let _ : Algebra Kn F' := iKn.toAlgebra
  have : IsScalarTower Fq Kn F' := IsScalarTower.of_algebraMap_eq fun _ ↦ Subtype.ext rfl
  refine ⟨Kn, F', inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, hdeg_Kn, ?_⟩
  rw [eq_top_iff]
  suffices hsub : ∀ w (hw : w ∈ F'), (⟨w, hw⟩ : F') ∈ TauCeti.constantCompositum F Kn F' from
    fun ⟨w, hw⟩ _ ↦ hsub w hw
  intro w hw
  induction hw using IntermediateField.adjoin_induction with
  | mem x hx => exact TauCeti.algebraMap_mem_constantCompositum F Kn F' ⟨x, hx⟩
  | algebraMap r => exact IntermediateField.algebraMap_mem _ r
  | add _ _ _ _ iha ihb => exact add_mem iha ihb
  | mul _ _ _ _ iha ihb => exact mul_mem iha ihb
  | inv _ _ iha => exact inv_mem iha

private theorem zetaPlaceSum_eq_cardDegOnePlaces_constantExtension
    (Fq F Kn F' : Type*) [Field Fq] [Finite Fq] [Field F] [Algebra Fq F]
    [Field Kn] [Finite Kn] [Algebra Fq Kn] [Field F'] [Algebra Fq F']
    [Algebra F F'] [Algebra Kn F'] [IsScalarTower Fq F F'] [IsScalarTower Fq Kn F']
    (hF : TauCeti.IsFunctionField Fq F) (hex : IsIntegrallyClosedIn Fq F)
    {n : ℕ} (_hn : 1 ≤ n) (hdeg : Module.finrank Fq Kn = n)
    (hcomp : TauCeti.constantCompositum F Kn F' = ⊤) :
    cardDegOnePlaces Kn F' = zetaPlaceSum Fq F n := by
  classical
  have _ : FiniteDimensional Fq Kn := finiteDimensional_of_finite Fq Kn
  have _ : FiniteDimensional F F' :=
    TauCeti.finiteDimensional_of_constantCompositum_eq_top (k := Fq) hcomp
  have _ : Algebra.IsIntegral F F' := Algebra.IsIntegral.of_finite F F'
  have hF' : TauCeti.IsFunctionField Kn F' := hF.of_constantCompositum_eq_top hcomp
  let S₁ : Set (TauCeti.Place Kn F') := {P' | P'.degree = 1}
  have hS₁_fin : S₁.Finite := finite_setOf_degree_eq_one Kn F' hF'
  have hdeg_dvd : ∀ P' : TauCeti.Place Kn F',
      P'.degree = 1 ↔ (P'.restrict Fq F).degree ∣ n := fun P' ↦
    hdeg ▸ degree_eq_one_iff_restrict_degree_dvd_of_finite hF hex hcomp P'
  have hfin_deg (d : ℕ) : ({P : TauCeti.Place Fq F | P.degree = d}).Finite :=
    (TauCeti.Place.finite_setOf_degree_le hF d).subset fun _ hP ↦ hP.le
  let t : Finset (TauCeti.Place Fq F) := n.divisors.biUnion fun d ↦ (hfin_deg d).toFinset
  rw [cardDegOnePlaces_eq_ncard]
  change S₁.ncard = zetaPlaceSum Fq F n
  rw [← hS₁_fin.coe_toFinset, Set.ncard_coe_finset]
  have hmap : ∀ P' ∈ hS₁_fin.toFinset, P'.restrict Fq F ∈ t := fun P' hP' ↦ by
    rw [Set.Finite.mem_toFinset] at hP'
    have hpos := TauCeti.Place.one_le_degree_of_isFunctionField (P'.restrict Fq F) hF
    exact Finset.mem_biUnion.mpr ⟨(P'.restrict Fq F).degree,
      Nat.mem_divisors.mpr ⟨(hdeg_dvd P').mp hP', by omega⟩, by simp⟩
  rw [Finset.card_eq_sum_card_fiberwise hmap, Finset.sum_biUnion]
  · simp only [zetaPlaceSum]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hdvd : d ∣ n := (Nat.mem_divisors.mp hd).1
    have hfin_d := hfin_deg d
    have hcard_fib : ∀ P ∈ hfin_d.toFinset,
        (Finset.filter (fun P' ↦ P'.restrict Fq F = P) hS₁_fin.toFinset).card = d := by
      intro P hP
      have hP_deg : P.degree = d := hfin_d.mem_toFinset.mp hP
      have hfib_fin := TauCeti.Place.finite_setOf_restrict_eq_of_constantCompositum_eq_top
        hF hcomp P
      have hset_eq : (Finset.filter (fun P' ↦ P'.restrict Fq F = P) hS₁_fin.toFinset :
          Set (TauCeti.Place Kn F')) = {P' | P'.restrict Fq F = P} := by
        ext P'
        simp only [Finset.mem_coe, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
          S₁]
        exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨(hdeg_dvd P').mpr (by rw [h, hP_deg]; exact hdvd), h⟩⟩
      have hsum := TauCeti.Place.finsum_degree_restrict_eq_degree_of_constantCompositum_eq_top
        hF hex hcomp P
      rw [finsum_mem_eq_finite_toFinset_sum _ hfib_fin, hP_deg] at hsum
      have hsum_one : ∑ P' ∈ hfib_fin.toFinset, P'.degree = hfib_fin.toFinset.card := by
        calc ∑ P' ∈ hfib_fin.toFinset, P'.degree
            = ∑ _P' ∈ hfib_fin.toFinset, 1 := Finset.sum_congr rfl fun P' hP' ↦
                (hdeg_dvd P').mpr (by rw [hfib_fin.mem_toFinset.mp hP', hP_deg]; exact hdvd)
          _ = hfib_fin.toFinset.card := by simp
      rw [← Set.ncard_coe_finset, hset_eq, ← hfib_fin.coe_toFinset, Set.ncard_coe_finset,
        ← hsum_one, hsum]
    rw [Finset.sum_congr rfl hcard_fib, Finset.sum_const, smul_eq_mul, mul_comm]
    congr 1
    rw [← Set.ncard_coe_finset hfin_d.toFinset, hfin_d.coe_toFinset]
    exact (Nat.card_coe_set_eq {P : TauCeti.Place Fq F | P.degree = d}).symm
  · intro d₁ _ d₂ _ hne
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro P h1 h2
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at h1 h2
    exact hne (h1.symm.trans h2)

end ConstantExtensionCounts

section HasseDerivAndHensel

private theorem hasseShift_unique {K E R : Type*} [Field K] [Field E] [Algebra K E]
    {x : E} (hx : Transcendental K x) [Algebra.IsSeparable K⟮x⟯ E]
    [Field R] [Algebra K R] [Algebra E R]
    (f g : E →ₐ[K] PowerSeries R) (hx_eq : f x = g x)
    (hf_const : ∀ z : E, PowerSeries.constantCoeff (f z) = algebraMap E R z)
    (hg_const : ∀ z : E, PowerSeries.constantCoeff (g z) = algebraMap E R z) :
    f = g := by
  refine AlgHom.ext fun z ↦ ?_
  have hKx_eq : ∀ w : K⟮x⟯, f w.1 = g w.1 := fun w ↦ by
    have hcomp : f.comp (K⟮x⟯.val.comp (RatFunc.algEquivOfTranscendental x hx).toAlgHom) =
        g.comp (K⟮x⟯.val.comp (RatFunc.algEquivOfTranscendental x hx).toAlgHom) :=
      RatFunc.algHom_ext (by simpa [RatFunc.algEquivOfTranscendental_X] using hx_eq)
    simpa using AlgHom.congr_fun hcomp ((RatFunc.algEquivOfTranscendental x hx).symm w)
  let μ := minpoly K⟮x⟯ z
  let P : (PowerSeries R)[X] := μ.map (f.toRingHom.comp K⟮x⟯.val.toRingHom)
  have hP_monic : P.Monic := (minpoly.monic (Algebra.IsIntegral.isIntegral z)).map _
  have hP_map : P.map PowerSeries.constantCoeff =
      μ.map ((algebraMap E R).comp K⟮x⟯.val.toRingHom) := by
    rw [Polynomial.map_map]; congr 1; ext w; simp [hf_const]
  have hroot_red : (P.map PowerSeries.constantCoeff).IsRoot (algebraMap E R z) := by
    rw [Polynomial.IsRoot, hP_map, Polynomial.eval_map]
    have h1 := congrArg (algebraMap E R) (minpoly.aeval K⟮x⟯ z)
    rwa [map_zero, Polynomial.aeval_def, Polynomial.hom_eval₂] at h1
  have hderiv_red : (P.map PowerSeries.constantCoeff).derivative.eval (algebraMap E R z) ≠ 0 := by
    rw [hP_map, Polynomial.derivative_map, Polynomial.eval_map]
    intro h0
    apply (Algebra.IsSeparable.isSeparable K⟮x⟯ z).aeval_derivative_ne_zero (minpoly.aeval K⟮x⟯ z)
    apply (algebraMap E R).injective
    rwa [map_zero, Polynomial.aeval_def, Polynomial.hom_eval₂]
  have hf_root : P.IsRoot (f z) := by
    rw [Polynomial.IsRoot, Polynomial.eval_map]
    have hf0 := congrArg f.toRingHom (minpoly.aeval K⟮x⟯ z)
    rwa [map_zero, Polynomial.aeval_def, Polynomial.hom_eval₂] at hf0
  have hg_root : P.IsRoot (g z) := by
    rw [Polynomial.IsRoot, Polynomial.eval_map]
    have hg0 := congrArg g.toRingHom (minpoly.aeval K⟮x⟯ z)
    rw [map_zero, Polynomial.aeval_def, Polynomial.hom_eval₂] at hg0
    have hfg : g.toRingHom.comp K⟮x⟯.val.toRingHom = f.toRingHom.comp K⟮x⟯.val.toRingHom :=
      RingHom.ext fun w ↦ (hKx_eq w).symm
    change Polynomial.eval₂ (g.toRingHom.comp K⟮x⟯.val.toRingHom) (g z) μ = 0 at hg0
    rwa [hfg] at hg0
  exact (hP_monic.existsUnique_isRoot_constantCoeff_eq hroot_red hderiv_red.isUnit).unique
    ⟨hf_root, hf_const z⟩ ⟨hg_root, hg_const z⟩

section ExplicitKE

variable (K E : Type*) [Field K] [Field E] [Algebra K E]
  {x : E} (hx : Transcendental K x) [FiniteDimensional K⟮x⟯ E] [Algebra.IsSeparable K⟮x⟯ E]
include K hx

private theorem hasseShift_existsUnique :
    ∃! τ : E →ₐ[K] PowerSeries E,
      τ x = PowerSeries.C x + PowerSeries.X ∧ ∀ z : E, PowerSeries.constantCoeff (τ z) = z := by
  classical
  let constAlg : PowerSeries E →ₐ[K] E :=
    { toRingHom := PowerSeries.constantCoeff
      commutes' := fun c ↦ by simp [PowerSeries.algebraMap_apply] }
  let φ_poly : K[X] →ₐ[K] PowerSeries E := Polynomial.aeval (PowerSeries.C x + PowerSeries.X)
  have hconst_poly : ∀ p : K[X], PowerSeries.constantCoeff (φ_poly p) = Polynomial.aeval x p := by
    have hcomp : constAlg.comp φ_poly = Polynomial.aeval x :=
      Polynomial.algHom_ext (by simp [constAlg, φ_poly])
    exact AlgHom.congr_fun hcomp
  have hunit : ∀ y : (K[X])⁰, IsUnit (φ_poly y.1) := fun ⟨p, hp⟩ ↦ by
    rw [PowerSeries.isUnit_iff_constantCoeff, hconst_poly p]
    exact Ne.isUnit fun h0 ↦ hx ⟨p, mem_nonZeroDivisors_iff_ne_zero.mp hp, h0⟩
  let τ_rat_ring : RatFunc K →+* PowerSeries E := IsLocalization.lift hunit
  let τ_rat : RatFunc K →ₐ[K] PowerSeries E :=
    { toRingHom := τ_rat_ring
      commutes' := fun c ↦ by
        rw [IsScalarTower.algebraMap_apply K K[X] (RatFunc K)]
        change τ_rat_ring (algebraMap K[X] (RatFunc K) (Polynomial.C c)) = _
        rw [IsLocalization.lift_eq]; simp [φ_poly] }
  have hτ_rat_X : τ_rat RatFunc.X = PowerSeries.C x + PowerSeries.X := by
    change τ_rat_ring (algebraMap K[X] (RatFunc K) Polynomial.X) = _
    rw [IsLocalization.lift_eq]; simp [φ_poly]
  let τ₀ : K⟮x⟯ →ₐ[K] PowerSeries E :=
    τ_rat.comp (RatFunc.algEquivOfTranscendental x hx).symm.toAlgHom
  have hτ₀_X : τ₀ ⟨x, IntermediateField.mem_adjoin_simple_self K x⟩ =
      PowerSeries.C x + PowerSeries.X := by
    have hsym : (RatFunc.algEquivOfTranscendental x hx).symm
        ⟨x, IntermediateField.mem_adjoin_simple_self K x⟩ = RatFunc.X :=
      (AlgEquiv.symm_apply_eq _).mpr (Subtype.ext (RatFunc.algEquivOfTranscendental_X x hx).symm)
    change τ_rat ((RatFunc.algEquivOfTranscendental x hx).symm _) = _
    rw [hsym, hτ_rat_X]
  have hconst_τ₀ : ∀ z : K⟮x⟯, PowerSeries.constantCoeff (τ₀ z) = z.1 := by
    have hcomp : constAlg.comp τ_rat =
        K⟮x⟯.val.comp (RatFunc.algEquivOfTranscendental x hx).toAlgHom := by
      apply RatFunc.algHom_ext
      change PowerSeries.constantCoeff (τ_rat RatFunc.X) =
        ((RatFunc.algEquivOfTranscendental x hx RatFunc.X : K⟮x⟯) : E)
      rw [hτ_rat_X, RatFunc.algEquivOfTranscendental_X]; simp
    exact fun z ↦ by
      simpa [constAlg, τ₀] using AlgHom.congr_fun hcomp ((RatFunc.algEquivOfTranscendental x hx).symm z)
  obtain ⟨y, hy_gen⟩ := Field.exists_primitive_element K⟮x⟯ E
  have hy_int : IsIntegral K⟮x⟯ y := Algebra.IsIntegral.isIntegral y
  let μ := minpoly K⟮x⟯ y
  let P : (PowerSeries E)[X] := μ.map τ₀.toRingHom
  have hP_monic : P.Monic := (minpoly.monic hy_int).map _
  have hP_map : P.map PowerSeries.constantCoeff = μ.map K⟮x⟯.val.toRingHom := by
    rw [Polynomial.map_map]; congr 1; ext z; exact hconst_τ₀ z
  have hroot : (P.map PowerSeries.constantCoeff).IsRoot y := by
    rw [Polynomial.IsRoot, hP_map, Polynomial.eval_map]; exact minpoly.aeval K⟮x⟯ y
  have hderiv : (P.map PowerSeries.constantCoeff).derivative.eval y ≠ 0 := by
    rw [hP_map, Polynomial.derivative_map, Polynomial.eval_map]
    exact (Algebra.IsSeparable.isSeparable K⟮x⟯ y).aeval_derivative_ne_zero (minpoly.aeval K⟮x⟯ y)
  obtain ⟨y_shift, hy_root, hy_const⟩ :=
    (hP_monic.existsUnique_isRoot_constantCoeff_eq hroot hderiv.isUnit).exists
  have hy_eval₂ : μ.eval₂ τ₀.toRingHom y_shift = 0 := by
    rw [← Polynomial.eval_map]; exact hy_root
  let e : E ≃ₐ[K⟮x⟯] AdjoinRoot μ :=
    ((IntermediateField.adjoinRootEquivAdjoin K⟮x⟯ hy_int).trans
      ((IntermediateField.equivOfEq hy_gen).trans IntermediateField.topEquiv)).symm
  let τ : E →ₐ[K] PowerSeries E :=
    { toRingHom := (AdjoinRoot.lift τ₀.toRingHom y_shift hy_eval₂).comp e.toRingHom
      commutes' := fun c ↦ by
        change AdjoinRoot.lift τ₀.toRingHom y_shift hy_eval₂
          (e (algebraMap K⟮x⟯ E (algebraMap K K⟮x⟯ c))) = _
        rw [AlgEquiv.commutes]
        change AdjoinRoot.lift τ₀.toRingHom y_shift hy_eval₂
          (AdjoinRoot.of μ (algebraMap K K⟮x⟯ c)) = _
        rw [AdjoinRoot.lift_of]; exact τ₀.commutes c }
  have hτ_sub : ∀ z : K⟮x⟯, τ z.1 = τ₀ z := fun z ↦ by
    change AdjoinRoot.lift τ₀.toRingHom y_shift hy_eval₂ (e (algebraMap K⟮x⟯ E z)) = _
    rw [AlgEquiv.commutes]
    change AdjoinRoot.lift τ₀.toRingHom y_shift hy_eval₂ (AdjoinRoot.of μ z) = _
    rw [AdjoinRoot.lift_of]; rfl
  have hτ_y : τ y = y_shift := by
    have hey : e y = AdjoinRoot.root μ := by
      dsimp only [e]; rw [AlgEquiv.symm_apply_eq]
      change y = ↑(IntermediateField.adjoinRootEquivAdjoin K⟮x⟯ hy_int (AdjoinRoot.root μ))
      rw [IntermediateField.adjoinRootEquivAdjoin_apply_root]; rfl
    change AdjoinRoot.lift τ₀.toRingHom y_shift hy_eval₂ (e y) = _
    rw [hey, AdjoinRoot.lift_root]
  have hτ_const : ∀ z : E, PowerSeries.constantCoeff (τ z) = z := fun z ↦ by
    let eqF : IntermediateField K⟮x⟯ E :=
      { carrier := {w : E | PowerSeries.constantCoeff (τ w) = w}
        add_mem' := fun {a b} ha hb ↦ by simp only [Set.mem_ofPred_eq] at ha hb ⊢; rw [map_add, map_add, ha, hb]
        zero_mem' := by simp
        mul_mem' := fun {a b} ha hb ↦ by simp only [Set.mem_ofPred_eq] at ha hb ⊢; rw [map_mul, map_mul, ha, hb]
        one_mem' := by simp
        algebraMap_mem' := fun w ↦ by change PowerSeries.constantCoeff (τ w.1) = w.1; rw [hτ_sub w, hconst_τ₀ w]
        inv_mem' := fun {w} hw ↦ by
          simp only [Set.mem_ofPred_eq] at hw ⊢
          rcases eq_or_ne w 0 with rfl | hw0
          · simp
          · have h1 : PowerSeries.constantCoeff (τ w⁻¹) * PowerSeries.constantCoeff (τ w) = 1 := by
              rw [← map_mul, ← map_mul, inv_mul_cancel₀ hw0, map_one, map_one]
            rw [hw] at h1; exact eq_inv_of_mul_eq_one_left h1 }
    have hle : (K⟮x⟯)⟮y⟯ ≤ eqF := IntermediateField.adjoin_le_iff.mpr fun w hw ↦ by
      rw [Set.mem_singleton_iff.mp hw]
      change PowerSeries.constantCoeff (τ y) = y
      rw [hτ_y, hy_const]
    rw [hy_gen] at hle; exact hle IntermediateField.mem_top
  have hτ_x : τ x = PowerSeries.C x + PowerSeries.X := by
    calc τ x = τ (⟨x, IntermediateField.mem_adjoin_simple_self K x⟩ : K⟮x⟯).1 := rfl
      _ = τ₀ ⟨x, IntermediateField.mem_adjoin_simple_self K x⟩ := hτ_sub _
      _ = PowerSeries.C x + PowerSeries.X := hτ₀_X
  refine ⟨τ, ⟨hτ_x, hτ_const⟩, fun g ⟨hg_x, hg_const⟩ ↦ ?_⟩
  exact hasseShift_unique hx g τ (hg_x.trans hτ_x.symm)
    (fun w ↦ by rw [hg_const w]; rfl) (fun w ↦ by rw [hτ_const w]; rfl)

private noncomputable def hasseShift : E →ₐ[K] PowerSeries E :=
  Classical.choose (hasseShift_existsUnique K E hx).exists

private noncomputable def hasseDerivFF (k : ℕ) (z : E) : E :=
  PowerSeries.coeff k (hasseShift K E hx z)

end ExplicitKE

section ImplicitKE

variable {K E : Type*} [Field K] [Field E] [Algebra K E]
  {x : E} (hx : Transcendental K x) [FiniteDimensional K⟮x⟯ E] [Algebra.IsSeparable K⟮x⟯ E]

@[simp]
private theorem hasseShift_x :
    hasseShift K E hx x = PowerSeries.C x + PowerSeries.X :=
  (Classical.choose_spec (hasseShift_existsUnique K E hx).exists).1

@[simp]
private theorem constantCoeff_hasseShift (z : E) :
    PowerSeries.constantCoeff (hasseShift K E hx z) = z :=
  (Classical.choose_spec (hasseShift_existsUnique K E hx).exists).2 z

@[simp]
private theorem hasseDerivFF_zero (z : E) : hasseDerivFF K E hx 0 z = z := by
  simp [hasseDerivFF, PowerSeries.coeff_zero_eq_constantCoeff]

private theorem hasseDerivFF_add (k : ℕ) (a b : E) :
    hasseDerivFF K E hx k (a + b) = hasseDerivFF K E hx k a + hasseDerivFF K E hx k b := by
  simp [hasseDerivFF]

private theorem hasseDerivFF_smul (k : ℕ) (c : K) (a : E) :
    hasseDerivFF K E hx k (c • a) = c • hasseDerivFF K E hx k a := by
  rw [hasseDerivFF, Algebra.smul_def, map_mul, AlgHom.commutes, PowerSeries.algebraMap_apply,
    PowerSeries.coeff_C_mul, ← Algebra.smul_def, ← hasseDerivFF]

private theorem hasseDerivFF_mul (k : ℕ) (a b : E) :
    hasseDerivFF K E hx k (a * b) =
      ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal k,
        hasseDerivFF K E hx ij.1 a * hasseDerivFF K E hx ij.2 b := by
  simp [hasseDerivFF, PowerSeries.coeff_mul]

private theorem hasseDerivFF_sub_pow (k m : ℕ) (a : K) :
    hasseDerivFF K E hx k ((x - algebraMap K E a) ^ m) =
      if k ≤ m then (Nat.choose m k : E) * (x - algebraMap K E a) ^ (m - k) else 0 := by
  have hshift : hasseShift K E hx (x - algebraMap K E a) =
      PowerSeries.X + PowerSeries.C (x - algebraMap K E a) := by
    rw [map_sub, hasseShift_x, AlgHom.commutes, PowerSeries.algebraMap_apply]
    ext j; simp only [map_sub, map_add, PowerSeries.coeff_C, PowerSeries.coeff_X]; split_ifs <;> ring
  rw [hasseDerivFF, map_pow, hshift, add_pow, map_sum]
  have hterm : ∀ j ∈ Finset.range (m + 1),
      PowerSeries.coeff k (PowerSeries.X ^ j * (PowerSeries.C (x - algebraMap K E a)) ^ (m - j) *
        (Nat.choose m j : PowerSeries E)) =
      if j = k then (Nat.choose m k : E) * (x - algebraMap K E a) ^ (m - k) else 0 := by
    intro j _
    have hrew : PowerSeries.X ^ j * (PowerSeries.C (x - algebraMap K E a)) ^ (m - j) *
          (Nat.choose m j : PowerSeries E) =
        PowerSeries.C ((Nat.choose m j : E) * (x - algebraMap K E a) ^ (m - j)) *
          PowerSeries.X ^ j := by
      rw [← map_natCast (PowerSeries.C (R := E)), map_mul, map_pow]; ring
    rw [hrew, PowerSeries.coeff_C_mul_X_pow]
    by_cases h : k = j
    · subst h; simp
    · simp [h, Ne.symm h]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  simp only [Finset.mem_range, Nat.lt_succ_iff]

private theorem hasseDerivFF_aeval_poly (k : ℕ) (p : K[X]) :
    hasseDerivFF K E hx k (Polynomial.aeval x p) = Polynomial.aeval x (Polynomial.hasseDeriv k p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hasseDerivFF_add, hp, hq]
  | monomial n c =>
      rw [Polynomial.aeval_monomial, Polynomial.hasseDeriv_monomial, Polynomial.aeval_monomial,
        ← Algebra.smul_def, hasseDerivFF_smul, show hasseDerivFF K E hx k (x ^ n) =
          if k ≤ n then (Nat.choose n k : E) * x ^ (n - k) else 0 by
            simpa using hasseDerivFF_sub_pow hx k n 0]
      by_cases hkn : k ≤ n
      · simp [hkn, Algebra.smul_def]; ring
      · simp [hkn, Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hkn)]

private theorem hasseDerivFF_pow_char_pow_mul
    {p : ℕ} [Fact p.Prime] [CharP E p] (n k : ℕ) (hk : k < p ^ n) (u v : E) :
    hasseDerivFF K E hx k (u ^ (p ^ n) * v) = u ^ (p ^ n) * hasseDerivFF K E hx k v := by
  have : CharP (PowerSeries E) p :=
    charP_of_injective_algebraMap (algebraMap E (PowerSeries E)).injective p
  let f := hasseShift K E hx u
  obtain ⟨h, hh⟩ := PowerSeries.X_dvd_iff.mpr (by simp [f] :
    PowerSeries.constantCoeff (f - PowerSeries.C u) = 0)
  have hf_pow : f ^ (p ^ n) =
      PowerSeries.C (u ^ (p ^ n)) + PowerSeries.X ^ (p ^ n) * h ^ (p ^ n) := by
    rw [eq_add_of_sub_eq' hh, add_pow_char_pow, ← map_pow, mul_pow]
  have htrunc : PowerSeries.trunc (k + 1) (f ^ (p ^ n)) =
      PowerSeries.trunc (k + 1) (PowerSeries.C (u ^ (p ^ n))) := by
    rw [PowerSeries.trunc_eq_trunc_iff]
    intro j hj
    rw [hf_pow, map_add, PowerSeries.coeff_mul]
    have hzero : ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal j,
        PowerSeries.coeff ab.1 (PowerSeries.X ^ p ^ n) * PowerSeries.coeff ab.2 (h ^ p ^ n) = 0 :=
      Finset.sum_eq_zero fun ab hab ↦ by
        have := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
        rw [PowerSeries.coeff_X_pow, ite_eq_right (by omega), zero_mul]
    rw [hzero, add_zero]
  have hmul := PowerSeries.trunc_mul_eq_of_trunc_eq htrunc
    (rfl : PowerSeries.trunc (k + 1) (hasseShift K E hx v) = _)
  have hc := PowerSeries.coeff_eq_of_trunc_eq hmul (Nat.lt_succ_self k)
  rw [hasseDerivFF, map_mul, map_pow]
  change PowerSeries.coeff k (f ^ (p ^ n) * hasseShift K E hx v) = _
  rw [hc, PowerSeries.coeff_C_mul]; rfl

end ImplicitKE

private theorem hasseShift_map_eq {K E M : Type*} [Field K] [Field E] [Algebra K E]
    [Field M] [Algebra K M] (ι : E →ₐ[K] M)
    {x : E} (hx : Transcendental K x) [FiniteDimensional K⟮x⟯ E] [Algebra.IsSeparable K⟮x⟯ E]
    (hx' : Transcendental K (ι x)) [FiniteDimensional K⟮ι x⟯ M] [Algebra.IsSeparable K⟮ι x⟯ M]
    (z : E) :
    (hasseShift K E hx z).map ι.toRingHom = hasseShift K M hx' (ι z) := by
  let _ : Algebra E M := ι.toRingHom.toAlgebra
  have _ : IsScalarTower K E M := IsScalarTower.of_algebraMap_eq fun c ↦ (ι.commutes c).symm
  exact AlgHom.congr_fun (hasseShift_unique hx
    ((PowerSeries.mapAlgHom ι).comp (hasseShift K E hx)) ((hasseShift K M hx').comp ι)
    (by change PowerSeries.map ι.toRingHom (hasseShift K E hx x) = hasseShift K M hx' (ι x)
        rw [hasseShift_x, hasseShift_x, map_add, PowerSeries.map_C, PowerSeries.map_X]; rfl)
    (fun w ↦ by
      change PowerSeries.constantCoeff (PowerSeries.map ι.toRingHom (hasseShift K E hx w)) = ι w
      rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map,
        PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_hasseShift]; rfl)
    (fun w ↦ by simp; rfl)) z

private theorem map_hasseDerivFF {K E M : Type*} [Field K] [Field E] [Algebra K E]
    [Field M] [Algebra K M] (ι : E →ₐ[K] M)
    {x : E} (hx : Transcendental K x) [FiniteDimensional K⟮x⟯ E] [Algebra.IsSeparable K⟮x⟯ E]
    (hx' : Transcendental K (ι x)) [FiniteDimensional K⟮ι x⟯ M] [Algebra.IsSeparable K⟮ι x⟯ M]
    (k : ℕ) (z : E) :
    ι (hasseDerivFF K E hx k z) = hasseDerivFF K M hx' k (ι z) := by
  rw [hasseDerivFF, hasseDerivFF, ← hasseShift_map_eq ι hx hx' z]
  change ι.toRingHom (PowerSeries.coeff k (hasseShift K E hx z)) =
    PowerSeries.coeff k ((hasseShift K E hx z).map ι.toRingHom)
  rw [PowerSeries.coeff_map]

private theorem hasseDerivFF_pow_card_mul {K E : Type*} [Field K] [Finite K] [Field E] [Algebra K E]
    {x : E} (hx : Transcendental K x) [FiniteDimensional K⟮x⟯ E] [Algebra.IsSeparable K⟮x⟯ E]
    (k : ℕ) (hk : k < Nat.card K) (u v : E) :
    hasseDerivFF K E hx k (u ^ (Nat.card K) * v) =
      u ^ (Nat.card K) * hasseDerivFF K E hx k v := by
  let _ : Fintype K := Fintype.ofFinite K
  obtain ⟨p, _, n, hp, hcard⟩ := FiniteField.card' K
  have : Fact p.Prime := ⟨hp⟩
  have : CharP E p := charP_of_injective_algebraMap (algebraMap K E).injective p
  rw [Nat.card_eq_fintype_card, hcard] at hk ⊢
  exact hasseDerivFF_pow_char_pow_mul hx (n : ℕ) k hk u v

end HasseDerivAndHensel

section HasseBounds

private theorem place_valuation_sum_le {k F ι : Type*} [Field k] [Field F] [Algebra k F]
    (P : TauCeti.Place k F) (s : Finset ι) (f : ι → F) {c : WithZero (Multiplicative ℤ)}
    (hf : ∀ i ∈ s, P.valuation (f i) ≤ c) :
    P.valuation (∑ i ∈ s, f i) ≤ c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (P.valuation.map_add _ _).trans
        (max_le (hf a (Finset.mem_insert_self a s))
          (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

private theorem place_valuation_natCast_le_one {k F : Type*} [Field k] [Field F] [Algebra k F]
    (P : TauCeti.Place k F) (n : ℕ) : P.valuation (n : F) ≤ 1 := by
  rw [show (n : F) = algebraMap k F (n : k) by simp]
  exact P.mem_integers_iff.mp (P.algebraMap_mem_integers (n : k))

private theorem neg_le_ord_of_valuation_le_exp {k F : Type*} [Field k] [Field F] [Algebra k F]
    (P : TauCeti.Place k F) {z : F} (hz : z ≠ 0) {n : ℤ}
    (h : P.valuation z ≤ WithZero.exp n) : -n ≤ P.ord z := by
  rw [P.valuation_eq_exp_neg_ord hz, WithZero.exp_le_exp] at h; omega

private theorem valuation_le_exp_of_neg_le_ord {k F : Type*} [Field k] [Field F] [Algebra k F]
    (P : TauCeti.Place k F) {z : F} (hz : z ≠ 0) {n : ℤ} (h : -n ≤ P.ord z) :
    P.valuation z ≤ WithZero.exp n := by
  rw [P.valuation_eq_exp_neg_ord hz, WithZero.exp_le_exp]; omega

private instance ratFunc_finiteDimensional_adjoin_X (k : Type*) [Field k] :
    FiniteDimensional k⟮(RatFunc.X : RatFunc k)⟯ (RatFunc k) := by
  rw [RatFunc.adjoin_X]
  exact Module.Finite.of_surjective (Algebra.linearMap _ _) fun z ↦ ⟨⟨z, trivial⟩, rfl⟩

private instance ratFunc_isSeparable_adjoin_X (k : Type*) [Field k] :
    Algebra.IsSeparable k⟮(RatFunc.X : RatFunc k)⟯ (RatFunc k) := by
  rw [RatFunc.adjoin_X]
  exact Algebra.IsSeparable.of_equiv_equiv
    (IntermediateField.topEquiv (F := k) (E := RatFunc k)).symm.toRingEquiv
    (RingEquiv.refl (RatFunc k)) (RingHom.ext fun _ ↦ rfl)

private lemma ratFunc_aeval_eq_algebraMap {k : Type*} [Field k] (q : k[X]) :
    Polynomial.aeval (RatFunc.X : RatFunc k) q = algebraMap k[X] (RatFunc k) q := by
  induction q using Polynomial.induction_on' with
  | add a b ha hb => simp [map_add, ha, hb]
  | monomial m c =>
      simp [← Polynomial.C_mul_X_pow_eq_monomial, RatFunc.algebraMap_C, RatFunc.algebraMap_X]

private lemma ratFuncAlgEquiv_algebraMap {k E : Type*} [Field k] [Field E] [Algebra k E]
    {x : E} (hx : Transcendental k x) (q : k[X]) :
    ((RatFunc.algEquivOfTranscendental x hx (algebraMap k[X] (RatFunc k) q) : k⟮x⟯) : E) =
      Polynomial.aeval x q := by
  rw [← ratFunc_aeval_eq_algebraMap]
  induction q using Polynomial.induction_on' with
  | add a b ha hb => rw [map_add, map_add, IntermediateField.coe_add, ha, hb, map_add]
  | monomial m c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_mul, map_mul,
        Polynomial.aeval_C, map_pow, map_pow, map_pow, Polynomial.aeval_X,
        (RatFunc.algEquivOfTranscendental x hx).commutes,
        IntermediateField.coe_mul, IntermediateField.coe_pow,
        RatFunc.algEquivOfTranscendental_X]
      simp only [Polynomial.aeval_C, Polynomial.aeval_X]; rfl

private theorem ratFunc_hasseDerivFF_algebraMap {k : Type*} [Field k] (n : ℕ) (p : k[X]) :
    hasseDerivFF k (RatFunc k) RatFunc.transcendental_X n (algebraMap k[X] (RatFunc k) p) =
      algebraMap k[X] (RatFunc k) (Polynomial.hasseDeriv n p) := by
  rw [← ratFunc_aeval_eq_algebraMap p, ← ratFunc_aeval_eq_algebraMap (Polynomial.hasseDeriv n p)]
  exact hasseDerivFF_aeval_poly RatFunc.transcendental_X n p

private theorem ratFunc_valuation_infty_hasseDeriv {k : Type*} [Field k] (n : ℕ) (p : k[X]) :
    (TauCeti.Place.infty k).valuation
        (algebraMap k[X] (RatFunc k) (Polynomial.hasseDeriv n p)) ≤
      WithZero.exp ((p.natDegree : ℤ) - n) := by
  by_cases h0 : Polynomial.hasseDeriv n p = 0
  · simp [h0]
  · have hnp : n ≤ p.natDegree := by
      by_contra hlt
      exact h0 (Polynomial.hasseDeriv_eq_zero_of_lt_natDegree p n (Nat.lt_of_not_ge hlt))
    have hdeg_le : (Polynomial.hasseDeriv n p).natDegree ≤ p.natDegree - n :=
      Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ by
        rw [Polynomial.hasseDeriv_coeff, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
          mul_zero]
    rw [TauCeti.Place.valuation_infty_apply (by simpa using h0), RatFunc.intDegree_polynomial,
      WithZero.exp_le_exp]
    omega

private lemma ratFunc_leibniz_split {k : Type*} [Field k] (f : RatFunc k) (n : ℕ)
    (_hf0 : f ≠ 0) :
    algebraMap k[X] (RatFunc k) f.denom *
        hasseDerivFF k (RatFunc k) RatFunc.transcendental_X (n + 1) f =
      algebraMap k[X] (RatFunc k) (Polynomial.hasseDeriv (n + 1) f.num) -
        ∑ ij ∈ (Finset.HasAntidiagonal.antidiagonal (n + 1)).erase (0, n + 1),
          algebraMap k[X] (RatFunc k) (Polynomial.hasseDeriv ij.1 f.denom) *
            hasseDerivFF k (RatFunc k) RatFunc.transcendental_X ij.2 f := by
  have hmul_eq : algebraMap k[X] (RatFunc k) f.denom * f = algebraMap k[X] (RatFunc k) f.num := by
    nth_rw 2 [← RatFunc.num_div_denom f]
    rw [mul_div_cancel₀ _ (by simpa using RatFunc.denom_ne_zero f)]
  have hleib := congrArg (hasseDerivFF k (RatFunc k) RatFunc.transcendental_X (n + 1)) hmul_eq
  rw [hasseDerivFF_mul, ratFunc_hasseDerivFF_algebraMap,
    ← Finset.add_sum_erase _ _ ((Finset.HasAntidiagonal.mem_antidiagonal (a := (0, n + 1))).mpr (zero_add (n + 1))),
    hasseDerivFF_zero] at hleib
  have hsum : ∑ ij ∈ (Finset.HasAntidiagonal.antidiagonal (n + 1)).erase (0, n + 1),
      hasseDerivFF k (RatFunc k) RatFunc.transcendental_X ij.1
          (algebraMap k[X] (RatFunc k) f.denom) *
        hasseDerivFF k (RatFunc k) RatFunc.transcendental_X ij.2 f =
      ∑ ij ∈ (Finset.HasAntidiagonal.antidiagonal (n + 1)).erase (0, n + 1),
        algebraMap k[X] (RatFunc k) (Polynomial.hasseDeriv ij.1 f.denom) *
          hasseDerivFF k (RatFunc k) RatFunc.transcendental_X ij.2 f :=
    Finset.sum_congr rfl fun ij _ ↦ by rw [ratFunc_hasseDerivFF_algebraMap]
  rw [hsum] at hleib
  exact eq_sub_of_add_eq hleib

private lemma antidiagonal_erase_snd_lt {n : ℕ} {ij : ℕ × ℕ}
    (hij : ij ∈ (Finset.HasAntidiagonal.antidiagonal n).erase (0, n)) : ij.2 < n := by
  have hmem := Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_of_mem_erase hij)
  have hne := (Finset.mem_erase.mp hij).1
  by_contra hge
  exact hne (Prod.ext (by omega) (by omega))

private lemma mul_exp_le_of_exp_neg_le {k F : Type*} [Field k] [Field F] [Algebra k F]
    {P : TauCeti.Place k F} {a b : F} {e B : ℤ} (ha : WithZero.exp (-e) ≤ P.valuation a)
    (hab : P.valuation a * P.valuation b ≤ WithZero.exp B) :
    P.valuation b ≤ WithZero.exp (B + e) := by
  have h1 := (mul_le_mul_of_nonneg_right ha zero_le).trans hab
  have h2 := mul_le_mul_of_nonneg_left h1 (zero_le : (0 : WithZero (Multiplicative ℤ)) ≤ WithZero.exp e)
  rwa [← mul_assoc, ← WithZero.exp_add, add_neg_cancel, WithZero.exp_zero, one_mul,
    ← WithZero.exp_add, add_comm e B] at h2

private theorem ratFunc_hasseDerivFF_valuation_infty {k : Type*} [Field k]
    (f : RatFunc k) {B : ℤ} (hf : (TauCeti.Place.infty k).valuation f ≤ WithZero.exp B) (n : ℕ) :
    (TauCeti.Place.infty k).valuation
        (hasseDerivFF k (RatFunc k) RatFunc.transcendental_X n f) ≤ WithZero.exp (B - n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
      rcases eq_or_ne f 0 with rfl | hf0
      · simp [hasseDerivFF]
      rcases n with _ | n'
      · simpa using hf
      set p₀ := f.num; set q₀ := f.denom
      have hq₀_rf : algebraMap k[X] (RatFunc k) q₀ ≠ 0 := by
        simpa [q₀] using RatFunc.denom_ne_zero f
      have hp₀_rf : algebraMap k[X] (RatFunc k) p₀ ≠ 0 := by
        simpa [p₀] using RatFunc.num_ne_zero hf0
      have hdeg_f : (p₀.natDegree : ℤ) - q₀.natDegree ≤ B := by
        rwa [TauCeti.Place.valuation_infty_apply hf0, ← RatFunc.num_div_denom f,
          RatFunc.intDegree_div hp₀_rf hq₀_rf, RatFunc.intDegree_polynomial,
          RatFunc.intDegree_polynomial, WithZero.exp_le_exp] at hf
      have hsol := ratFunc_leibniz_split f n' hf0
      have hrhs : (TauCeti.Place.infty k).valuation
          (algebraMap k[X] (RatFunc k) q₀ *
            hasseDerivFF k (RatFunc k) RatFunc.transcendental_X (n' + 1) f) ≤
          WithZero.exp ((q₀.natDegree : ℤ) + (B - ↑(n' + 1))) := by
        rw [hsol]
        refine (TauCeti.Place.infty k).valuation.map_sub _ _ |>.trans (max_le ?_ ?_)
        · exact (ratFunc_valuation_infty_hasseDeriv (n' + 1) p₀).trans
            (WithZero.exp_le_exp.mpr (by omega))
        · refine place_valuation_sum_le (TauCeti.Place.infty k) _ _ fun ij hij ↦ ?_
          have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_of_mem_erase hij)
          rw [Valuation.map_mul]
          calc (TauCeti.Place.infty k).valuation
                (algebraMap k[X] (RatFunc k) (Polynomial.hasseDeriv ij.1 q₀)) *
                (TauCeti.Place.infty k).valuation
                  (hasseDerivFF k (RatFunc k) RatFunc.transcendental_X ij.2 f)
              ≤ WithZero.exp ((q₀.natDegree : ℤ) - ij.1) * WithZero.exp (B - ij.2) :=
                mul_le_mul' (ratFunc_valuation_infty_hasseDeriv ij.1 q₀)
                  (ih ij.2 (antidiagonal_erase_snd_lt hij))
            _ = WithZero.exp ((q₀.natDegree : ℤ) + (B - ↑(n' + 1))) := by
                rw [← WithZero.exp_add]; congr 1; omega
      rw [Valuation.map_mul] at hrhs
      have hq₀_ge : WithZero.exp (-(-(q₀.natDegree : ℤ))) ≤
          (TauCeti.Place.infty k).valuation (algebraMap k[X] (RatFunc k) q₀) := by
        rw [TauCeti.Place.valuation_infty_apply hq₀_rf, RatFunc.intDegree_polynomial, neg_neg]
      exact (mul_exp_le_of_exp_neg_le hq₀_ge hrhs).trans (WithZero.exp_le_exp.mpr (by omega))

private theorem ratFunc_hasseDerivFF_valuation_adic {k : Type*} [Field k]
    {q : k[X]} (hq : Irreducible q) (f : RatFunc k) {b : ℕ}
    (hf : (TauCeti.Place.adicOfIrreducible hq).valuation f ≤ WithZero.exp (b : ℤ)) (n : ℕ) :
    (TauCeti.Place.adicOfIrreducible hq).valuation
        (hasseDerivFF k (RatFunc k) RatFunc.transcendental_X n f) ≤
      WithZero.exp (((n + 1 : ℕ) : ℤ) * b) := by
  set P := TauCeti.Place.adicOfIrreducible hq
  have halg_le : ∀ a : k[X], P.valuation (algebraMap k[X] (RatFunc k) a) ≤ 1 := fun a ↦ by
    dsimp only [P]
    rw [← (TauCeti.Place.adicOfIrreducible hq).mem_integers_iff, TauCeti.Place.adicOfIrreducible_def]
    exact TauCeti.Place.algebraMap_mem_integers_ofPrime k (RatFunc k) _ a
  induction n using Nat.strong_induction_on with
  | _ n ih =>
      rcases eq_or_ne f 0 with rfl | hf0
      · simp [hasseDerivFF]
      rcases n with _ | n'
      · simpa using hf
      set p₀ := f.num; set q₀ := f.denom
      have hq₀_rf : algebraMap k[X] (RatFunc k) q₀ ≠ 0 := by
        simpa using RatFunc.denom_ne_zero f
      have hmul_eq : algebraMap k[X] (RatFunc k) q₀ * f = algebraMap k[X] (RatFunc k) p₀ := by
        rw [← RatFunc.num_div_denom f, mul_div_cancel₀ _ hq₀_rf]
      have hq₀_ge : WithZero.exp (-(b : ℤ)) ≤ P.valuation (algebraMap k[X] (RatFunc k) q₀) := by
        obtain ⟨u, v, huv⟩ := f.isCoprime_num_denom
        have huv_rf : algebraMap k[X] (RatFunc k) u * algebraMap k[X] (RatFunc k) p₀ +
            algebraMap k[X] (RatFunc k) v * algebraMap k[X] (RatFunc k) q₀ = 1 := by
          rw [← map_mul, ← map_mul, ← map_add, huv, map_one]
        have h1_le : (1 : WithZero (Multiplicative ℤ)) ≤
            max (P.valuation (algebraMap k[X] (RatFunc k) p₀))
              (P.valuation (algebraMap k[X] (RatFunc k) q₀)) := by
          calc (1 : WithZero (Multiplicative ℤ)) = P.valuation 1 := (Valuation.map_one _).symm
            _ = P.valuation (algebraMap k[X] (RatFunc k) u * algebraMap k[X] (RatFunc k) p₀ +
                algebraMap k[X] (RatFunc k) v * algebraMap k[X] (RatFunc k) q₀) := by rw [huv_rf]
            _ ≤ _ := (P.valuation.map_add _ _).trans (by
                rw [Valuation.map_mul, Valuation.map_mul]
                exact max_le_max (mul_le_of_le_one_left' (halg_le u))
                  (mul_le_of_le_one_left' (halg_le v)))
        rcases le_max_iff.mp h1_le with hp1 | hq1
        · have hval_mul : P.valuation (algebraMap k[X] (RatFunc k) q₀) * P.valuation f = 1 := by
            rw [← Valuation.map_mul, hmul_eq, le_antisymm (halg_le p₀) hp1]
          have hle := mul_le_mul_of_nonneg_left hf (zero_le : 0 ≤ P.valuation (algebraMap k[X] (RatFunc k) q₀))
          rw [hval_mul] at hle
          have hmul := mul_le_mul_of_nonneg_left hle
            (zero_le : (0 : WithZero (Multiplicative ℤ)) ≤ WithZero.exp (-(b : ℤ)))
          rwa [mul_one, ← mul_assoc, mul_comm (WithZero.exp (-(b : ℤ))), mul_assoc,
            ← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero, mul_one] at hmul
        · exact (WithZero.exp_le_exp.mpr (by omega : -(b : ℤ) ≤ 0)).trans hq1
      have hsol := ratFunc_leibniz_split f n' hf0
      have hrhs : P.valuation (algebraMap k[X] (RatFunc k) q₀ *
          hasseDerivFF k (RatFunc k) RatFunc.transcendental_X (n' + 1) f) ≤
          WithZero.exp (((n' + 1 : ℕ) : ℤ) * b) := by
        rw [hsol]
        refine P.valuation.map_sub _ _ |>.trans (max_le ?_ ?_)
        · exact (halg_le _).trans (WithZero.exp_le_exp.mpr (by positivity))
        · refine place_valuation_sum_le P _ _ fun ij hij ↦ ?_
          have hij2 := antidiagonal_erase_snd_lt hij
          rw [Valuation.map_mul]
          calc P.valuation (algebraMap k[X] (RatFunc k) (Polynomial.hasseDeriv ij.1 q₀)) *
                P.valuation (hasseDerivFF k (RatFunc k) RatFunc.transcendental_X ij.2 f)
              ≤ 1 * WithZero.exp (((ij.2 + 1 : ℕ) : ℤ) * b) :=
                mul_le_mul' (halg_le _) (ih ij.2 hij2)
            _ = WithZero.exp (((ij.2 + 1 : ℕ) : ℤ) * b) := one_mul _
            _ ≤ WithZero.exp (((n' + 1 : ℕ) : ℤ) * b) :=
                WithZero.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by omega) (by positivity))
      rw [Valuation.map_mul] at hrhs
      refine (mul_exp_le_of_exp_neg_le hq₀_ge hrhs).trans (WithZero.exp_le_exp.mpr ?_)
      push_cast; ring_nf; exact le_rfl

private theorem ratFunc_hasseDerivFF_map {k E : Type*} [Field k] [Field E] [Algebra k E]
    {x : E} (hx : Transcendental k x) [FiniteDimensional k⟮x⟯ E] [Algebra.IsSeparable k⟮x⟯ E]
    (n : ℕ) (g : RatFunc k) :
    hasseDerivFF k E hx n (RatFunc.algEquivOfTranscendental x hx g).1 =
      (RatFunc.algEquivOfTranscendental x hx
        (hasseDerivFF k (RatFunc k) RatFunc.transcendental_X n g)).1 := by
  let ι : RatFunc k →ₐ[k] E := k⟮x⟯.val.comp (RatFunc.algEquivOfTranscendental x hx).toAlgHom
  have hx' : ι RatFunc.X = x := by simp [ι, RatFunc.algEquivOfTranscendental_X]
  have hx_tr : Transcendental k (ι RatFunc.X) := by simpa [hx'] using hx
  have : FiniteDimensional k⟮ι RatFunc.X⟯ E := by rw [hx']; exact inferInstance
  have : Algebra.IsSeparable k⟮ι RatFunc.X⟯ E := by rw [hx']; exact inferInstance
  simpa [ι, hx'] using (map_hasseDerivFF ι RatFunc.transcendental_X hx_tr n g).symm

private lemma place_ratFunc_ne_infty_of_ord_nonneg {k E : Type*} [Field k] [Field E] [Algebra k E]
    {x : E} (hx : Transcendental k x) (p : TauCeti.Place k k⟮x⟯)
    (hpx : 0 ≤ p.ord ⟨x, IntermediateField.mem_adjoin_simple_self k x⟩) :
    p.map (RatFunc.algEquivOfTranscendental x hx).symm ≠ TauCeti.Place.infty k := by
  intro heq
  let e := RatFunc.algEquivOfTranscendental x hx
  have heX : e.symm.symm RatFunc.X = ⟨x, IntermediateField.mem_adjoin_simple_self k x⟩ :=
    Subtype.ext (RatFunc.algEquivOfTranscendental_X x hx)
  have hX_int : (RatFunc.X : RatFunc k) ∈ (p.map e.symm).integers := by
    rw [TauCeti.Place.mem_integers_iff, TauCeti.Place.valuation_map]
    change p.valuation (e.symm.symm RatFunc.X) ≤ 1
    rw [heX, ← p.mem_integers_iff]
    exact p.mem_integers_iff_ord_nonneg.mpr hpx
  exact TauCeti.Place.X_notMem_integers_iff_eq_infty.mpr rfl (heq ▸ hX_int)

private lemma place_ratFunc_eq_infty_of_ord_neg {k E : Type*} [Field k] [Field E] [Algebra k E]
    {x : E} (hx : Transcendental k x) (p : TauCeti.Place k k⟮x⟯)
    (hpx : p.ord ⟨x, IntermediateField.mem_adjoin_simple_self k x⟩ < 0) :
    p.map (RatFunc.algEquivOfTranscendental x hx).symm = TauCeti.Place.infty k := by
  apply TauCeti.Place.X_notMem_integers_iff_eq_infty.mp
  let e := RatFunc.algEquivOfTranscendental x hx
  have heX : e.symm.symm RatFunc.X = ⟨x, IntermediateField.mem_adjoin_simple_self k x⟩ :=
    Subtype.ext (RatFunc.algEquivOfTranscendental_X x hx)
  rw [TauCeti.Place.mem_integers_iff, TauCeti.Place.valuation_map]
  change ¬ p.valuation (e.symm.symm RatFunc.X) ≤ 1
  rw [heX, ← p.mem_integers_iff, p.mem_integers_iff_ord_nonneg]
  omega

private theorem adjoin_hasseDerivFF_valuation_of_ord_nonneg {k E : Type*} [Field k] [Field E]
    [Algebra k E] {x : E} (hx : Transcendental k x) [FiniteDimensional k⟮x⟯ E]
    [Algebra.IsSeparable k⟮x⟯ E] (p : TauCeti.Place k k⟮x⟯)
    (hpx : 0 ≤ p.ord ⟨x, IntermediateField.mem_adjoin_simple_self k x⟩)
    (f : k⟮x⟯) {b : ℕ} (hf : p.valuation f ≤ WithZero.exp (b : ℤ)) (n : ℕ) :
    ∃ g : k⟮x⟯, g.1 = hasseDerivFF k E hx n f.1 ∧
      p.valuation g ≤ WithZero.exp (((n + 1 : ℕ) : ℤ) * b) := by
  let e := RatFunc.algEquivOfTranscendental x hx
  let p_rf : TauCeti.Place k (RatFunc k) := p.map e.symm
  rcases TauCeti.Place.eq_infty_or_exists_eq_adicOfIrreducible p_rf with h_inf | ⟨q, hq, h_adic⟩
  · exact absurd h_inf (place_ratFunc_ne_infty_of_ord_nonneg hx p hpx)
  · have hf_rf : (TauCeti.Place.adicOfIrreducible hq).valuation (e.symm f) ≤ WithZero.exp (b : ℤ) := by
      rw [← h_adic]; simpa [p_rf, TauCeti.Place.valuation_map] using hf
    refine ⟨e (hasseDerivFF k (RatFunc k) RatFunc.transcendental_X n (e.symm f)), ?_, ?_⟩
    · rw [← ratFunc_hasseDerivFF_map hx n (e.symm f), AlgEquiv.apply_symm_apply]
    · have hbd := ratFunc_hasseDerivFF_valuation_adic hq (e.symm f) hf_rf n
      rw [← h_adic] at hbd; simpa [p_rf, TauCeti.Place.valuation_map] using hbd

private theorem adjoin_hasseDerivFF_valuation_of_ord_neg {k E : Type*} [Field k] [Field E]
    [Algebra k E] {x : E} (hx : Transcendental k x) [FiniteDimensional k⟮x⟯ E]
    [Algebra.IsSeparable k⟮x⟯ E] (p : TauCeti.Place k k⟮x⟯)
    (hpx : p.ord ⟨x, IntermediateField.mem_adjoin_simple_self k x⟩ < 0)
    (f : k⟮x⟯) {B : ℤ} (hf : p.valuation f ≤ WithZero.exp B) (n : ℕ) :
    ∃ g : k⟮x⟯, g.1 = hasseDerivFF k E hx n f.1 ∧ p.valuation g ≤ WithZero.exp (B - n) := by
  let e := RatFunc.algEquivOfTranscendental x hx
  let p_rf : TauCeti.Place k (RatFunc k) := p.map e.symm
  have hp_eq_infty : p_rf = TauCeti.Place.infty k := place_ratFunc_eq_infty_of_ord_neg hx p hpx
  have hf_rf : (TauCeti.Place.infty k).valuation (e.symm f) ≤ WithZero.exp B := by
    rw [← hp_eq_infty]; simpa [p_rf, TauCeti.Place.valuation_map] using hf
  refine ⟨e (hasseDerivFF k (RatFunc k) RatFunc.transcendental_X n (e.symm f)), ?_, ?_⟩
  · rw [← ratFunc_hasseDerivFF_map hx n (e.symm f), AlgEquiv.apply_symm_apply]
  · have hbd := ratFunc_hasseDerivFF_valuation_infty (e.symm f) hf_rf n
    rw [← hp_eq_infty] at hbd; simpa [p_rf, TauCeti.Place.valuation_map] using hbd

private theorem coeff_pow_congr_lt {R : Type*} [CommRing R] (k : ℕ) (u v : PowerSeries R)
    (h : ∀ j < k, PowerSeries.coeff j u = PowerSeries.coeff j v) (i j : ℕ) (hj : j < k) :
    PowerSeries.coeff j (u ^ i) = PowerSeries.coeff j (v ^ i) :=
  PowerSeries.coeff_eq_of_trunc_eq
    (PowerSeries.trunc_pow_eq_of_trunc_eq (PowerSeries.trunc_eq_trunc_iff.mpr h) i) hj

private theorem coeff_pow_succ_trunc {R : Type*} [CommRing R] {k : ℕ} (hk : 1 ≤ k)
    (u : PowerSeries R) (i : ℕ) :
    PowerSeries.coeff k (u ^ i) =
      PowerSeries.coeff k ((PowerSeries.trunc k u : PowerSeries R) ^ i) +
        (i : R) * (PowerSeries.constantCoeff u) ^ (i - 1) * PowerSeries.coeff k u := by
  let u_lt : PowerSeries R := PowerSeries.trunc k u
  let δ := PowerSeries.C (PowerSeries.coeff k u) * PowerSeries.X ^ k
  have hu_lt_coeff : ∀ j, PowerSeries.coeff j u_lt = if j < k then PowerSeries.coeff j u else 0 :=
    fun j ↦ by simp [u_lt, PowerSeries.coeff_trunc]
  have hv_congr : ∀ j < k + 1, PowerSeries.coeff j u = PowerSeries.coeff j (u_lt + δ) := fun j hj ↦ by
    rw [map_add, hu_lt_coeff, PowerSeries.coeff_C_mul_X_pow]
    rcases lt_trichotomy j k with hjk | rfl | hjk
    · simp [hjk, hjk.ne]
    · simp
    · omega
  rw [coeff_pow_congr_lt (k + 1) u (u_lt + δ) hv_congr i k (Nat.lt_succ_self k)]
  induction i with
  | zero => simp
  | succ i ih =>
      have hv_lt : ∀ j < k, PowerSeries.coeff j (u_lt + δ) = PowerSeries.coeff j u_lt := fun j hj ↦ by
        rw [map_add, PowerSeries.coeff_C_mul_X_pow, ite_eq_right hj.ne, add_zero]
      have hδ_lt : ∀ j < k, PowerSeries.coeff j δ = 0 := fun j hj ↦ by
        rw [PowerSeries.coeff_C_mul_X_pow, ite_eq_right hj.ne]
      have hconst_lt : PowerSeries.constantCoeff u_lt = PowerSeries.constantCoeff u := by
        rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,
          ← PowerSeries.coeff_zero_eq_constantCoeff_apply, hu_lt_coeff, ite_eq_left (by omega : 0 < k)]
      have hconst_eq : PowerSeries.constantCoeff (u_lt + δ) = PowerSeries.constantCoeff u := by
        rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hv_lt 0 hk,
          PowerSeries.coeff_zero_eq_constantCoeff_apply, hconst_lt]
      have hpow_mul_lt : PowerSeries.coeff k ((u_lt + δ) ^ i * u_lt) =
          PowerSeries.coeff k (u_lt ^ (i + 1)) +
            (i : R) * (PowerSeries.constantCoeff u) ^ i * PowerSeries.coeff k u := by
        rw [PowerSeries.coeff_mul, pow_succ u_lt i, PowerSeries.coeff_mul]
        have hterm : ∀ ab ∈ Finset.HasAntidiagonal.antidiagonal k,
            PowerSeries.coeff ab.1 ((u_lt + δ) ^ i) * PowerSeries.coeff ab.2 u_lt =
            PowerSeries.coeff ab.1 (u_lt ^ i) * PowerSeries.coeff ab.2 u_lt +
              (if ab = (k, 0) then
                (i : R) * (PowerSeries.constantCoeff u) ^ i * PowerSeries.coeff k u else 0) := by
          intro ⟨a, b⟩ hab
          have hsum : a + b = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
          rcases Nat.eq_or_lt_of_le (show a ≤ k by omega) with rfl | ha_lt
          · obtain rfl : b = 0 := by omega
            rw [ite_eq_left rfl, ih, PowerSeries.coeff_zero_eq_constantCoeff, hconst_lt, add_mul]
            rcases i with _ | i' <;> [simp; (congr 1; simp only [Nat.add_sub_cancel]; ring)]
          · rw [ite_eq_right (by intro h; exact ha_lt.ne (congrArg Prod.fst h)), add_zero,
              coeff_pow_congr_lt k (u_lt + δ) u_lt hv_lt i a ha_lt]
        rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_ite_eq',
          ite_eq_left (Finset.HasAntidiagonal.mem_antidiagonal.mpr (add_zero k))]
      have hpow_mul_δ : PowerSeries.coeff k ((u_lt + δ) ^ i * δ) =
          (PowerSeries.constantCoeff u) ^ i * PowerSeries.coeff k u := by
        rw [PowerSeries.coeff_mul, Finset.sum_eq_single (0, k)]
        · rw [PowerSeries.coeff_zero_eq_constantCoeff, map_pow, hconst_eq,
            PowerSeries.coeff_C_mul_X_pow, ite_eq_left rfl]
        · rintro ⟨a, b⟩ hab hne
          have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
          rw [hδ_lt b (by by_contra hge; exact hne (Prod.ext (by omega) (by omega))), mul_zero]
        · intro hmem
          exact (hmem (Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add k))).elim
      rw [pow_succ (u_lt + δ) i, mul_add, map_add, hpow_mul_lt, hpow_mul_δ]
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]; ring

private theorem hasseDerivFF_root_valuation_le {K₀ M₀ : Type*} [Field K₀] [Field M₀] [Algebra K₀ M₀]
    {x₀ : M₀} (hx₀ : Transcendental K₀ x₀) [FiniteDimensional K₀⟮x₀⟯ M₀]
    [Algebra.IsSeparable K₀⟮x₀⟯ M₀]
    (m : ℕ) (_hm : 1 ≤ m) (c : ℕ → K₀[X]) (y₁ : M₀)
    (hy₁ : (∑ j ∈ Finset.range m, Polynomial.aeval x₀ (c j) * y₁ ^ j) + y₁ ^ m = 0)
    (H₁ : M₀) (hH₁_def : H₁ = (∑ j ∈ Finset.range m,
      (j : M₀) * Polynomial.aeval x₀ (c j) * y₁ ^ (j - 1)) + (m : M₀) * y₁ ^ (m - 1))
    (_hH₁_ne : H₁ ≠ 0) (R₀ : TauCeti.Place K₀ M₀)
    {K_x K_y1 K_H : ℕ}
    (hKx : R₀.valuation x₀ ≤ WithZero.exp (K_x : ℤ))
    (hKy1 : R₀.valuation y₁ ≤ WithZero.exp (K_y1 : ℤ))
    (hKH : WithZero.exp (-(K_H : ℤ)) ≤ R₀.valuation H₁)
    {D_c : ℕ} (hDc : ∀ j ∈ Finset.range m, (c j).natDegree ≤ D_c) :
    ∀ k : ℕ, 1 ≤ k → R₀.valuation (hasseDerivFF K₀ M₀ hx₀ k y₁) ≤
      WithZero.exp ((k : ℤ) * (2 * ((K_H + D_c * K_x + m * K_y1 : ℕ) : ℤ)) -
        ((K_H + D_c * K_x + m * K_y1 : ℕ) : ℤ)) := by
  let A : ℕ := K_H + D_c * K_x + m * K_y1
  let C₁ : ℕ := 2 * A
  have hpoly_val : ∀ (p : K₀[X]), p.natDegree ≤ D_c →
      R₀.valuation (Polynomial.aeval x₀ p) ≤ WithZero.exp ((D_c * K_x : ℕ) : ℤ) := fun p hp ↦ by
    rw [Polynomial.aeval_eq_sum_range]
    refine place_valuation_sum_le R₀ _ _ fun i hi ↦ ?_
    have hi_le : i ≤ D_c := (Nat.le_of_lt_succ (Finset.mem_range.mp hi)).trans hp
    rw [Algebra.smul_def, Valuation.map_mul, map_pow]
    calc R₀.valuation (algebraMap K₀ M₀ (p.coeff i)) * (R₀.valuation x₀) ^ i
        ≤ 1 * (WithZero.exp (K_x : ℤ)) ^ i :=
          mul_le_mul' (R₀.mem_integers_iff.mp (R₀.algebraMap_mem_integers _))
            (pow_le_pow_left' hKx i)
      _ = WithZero.exp ((i * K_x : ℕ) : ℤ) := by
          rw [one_mul, ← WithZero.exp_nsmul, nsmul_eq_mul, Int.natCast_mul]
      _ ≤ WithZero.exp ((D_c * K_x : ℕ) : ℤ) :=
          WithZero.exp_le_exp.mpr (by exact_mod_cast Nat.mul_le_mul_right K_x hi_le)
  have hhasse_c_val : ∀ (j : ℕ), j ∈ Finset.range m → ∀ (a : ℕ),
      R₀.valuation (hasseDerivFF K₀ M₀ hx₀ a (Polynomial.aeval x₀ (c j))) ≤
        WithZero.exp ((D_c * K_x : ℕ) : ℤ) := fun j hj a ↦ by
    rw [hasseDerivFF_aeval_poly]
    exact hpoly_val _ ((Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun t ht ↦ by
      rw [Polynomial.hasseDeriv_coeff, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
        mul_zero]).trans (hDc j hj))
  have hpow_eq0 : (∑ j ∈ Finset.range m,
      hasseShift K₀ M₀ hx₀ (Polynomial.aeval x₀ (c j)) *
        (hasseShift K₀ M₀ hx₀ y₁) ^ j) + (hasseShift K₀ M₀ hx₀ y₁) ^ m = 0 := by
    simpa only [map_add, map_sum, map_mul, map_pow, map_zero] using
      congrArg (hasseShift K₀ M₀ hx₀) hy₁
  intro k hk1
  induction k using Nat.strong_induction_on with
  | _ k ih =>
      let u := hasseShift K₀ M₀ hx₀ y₁
      let u_lt : PowerSeries M₀ := PowerSeries.trunc k u
      have hu_lt_coeff : ∀ j, PowerSeries.coeff j u_lt = if j < k then PowerSeries.coeff j u else 0 :=
        fun j ↦ by simp [u_lt, PowerSeries.coeff_trunc]
      have hu_lt_val1 : ∀ (i b : ℕ),
          R₀.valuation (PowerSeries.coeff b (u_lt ^ i)) ≤
            WithZero.exp ((b : ℤ) * C₁ + (i : ℤ) * K_y1 - if 1 ≤ b then (A : ℤ) else 0) := by
        intro i
        induction i with
        | zero =>
            intro b; rcases b with _ | b' <;> [simp; (rw [pow_zero, PowerSeries.coeff_one,
              ite_eq_right (Nat.succ_ne_zero b'), Valuation.map_zero]; exact zero_le)]
        | succ i hi =>
            intro b
            rw [pow_succ, PowerSeries.coeff_mul]
            refine place_valuation_sum_le R₀ _ _ fun ⟨a1, a2⟩ hab ↦ ?_
            have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
            rw [Valuation.map_mul]
            have h2 : R₀.valuation (PowerSeries.coeff a2 u_lt) ≤
                WithZero.exp ((a2 : ℤ) * C₁ + K_y1 - if 1 ≤ a2 then (A : ℤ) else 0) := by
              rw [hu_lt_coeff]
              by_cases hlt : a2 < k
              · simp only [hlt, ↓reduceIte]
                rcases a2 with _ | d
                · simp [u, PowerSeries.coeff_zero_eq_constantCoeff, hKy1]
                · have hih := ih (d + 1) hlt (Nat.succ_pos d)
                  change R₀.valuation (hasseDerivFF K₀ M₀ hx₀ (d + 1) y₁) ≤
                    WithZero.exp (((d + 1 : ℕ) : ℤ) * C₁ - (A : ℤ)) at hih
                  simp only [show 1 ≤ d + 1 by omega, ↓reduceIte]
                  exact hih.trans (WithZero.exp_le_exp.mpr (by omega))
              · simp [hlt]
            calc R₀.valuation (PowerSeries.coeff a1 (u_lt ^ i)) *
                  R₀.valuation (PowerSeries.coeff a2 u_lt)
                ≤ WithZero.exp ((a1 : ℤ) * C₁ + (i : ℤ) * K_y1 - if 1 ≤ a1 then (A : ℤ) else 0) *
                    WithZero.exp ((a2 : ℤ) * C₁ + K_y1 - if 1 ≤ a2 then (A : ℤ) else 0) :=
                  mul_le_mul' (hi a1) h2
              _ = WithZero.exp (((a1 : ℤ) * C₁ + (i : ℤ) * K_y1 - if 1 ≤ a1 then (A : ℤ) else 0) +
                    ((a2 : ℤ) * C₁ + K_y1 - if 1 ≤ a2 then (A : ℤ) else 0)) :=
                  (WithZero.exp_add _ _).symm
              _ ≤ WithZero.exp ((b : ℤ) * C₁ + ((i + 1 : ℕ) : ℤ) * K_y1 -
                    if 1 ≤ b then (A : ℤ) else 0) := by
                  rw [WithZero.exp_le_exp]
                  have hsumC : (a1 : ℤ) * C₁ + (a2 : ℤ) * C₁ = (b : ℤ) * C₁ := by
                    have : (a1 : ℤ) + a2 = b := by exact_mod_cast hsum
                    nlinarith
                  have hK_sum : (i : ℤ) * K_y1 + K_y1 = ((i : ℤ) + 1) * K_y1 := by ring
                  split_ifs <;> simp only [Nat.cast_add, Nat.cast_one] at * <;> omega
      have hu_lt_val_k : ∀ i : ℕ,
          R₀.valuation (PowerSeries.coeff k (u_lt ^ i)) ≤
            WithZero.exp ((k : ℤ) * C₁ + (i : ℤ) * K_y1 - 2 * (A : ℤ)) := by
        intro i
        induction i with
        | zero =>
            rw [pow_zero, PowerSeries.coeff_one, ite_eq_right (by omega), Valuation.map_zero]
            exact zero_le
        | succ i hi =>
            rw [pow_succ, PowerSeries.coeff_mul]
            refine place_valuation_sum_le R₀ _ _ fun ⟨a1, a2⟩ hab ↦ ?_
            have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
            by_cases hlt : a2 < k
            · rcases a2 with _ | d
              · obtain rfl : a1 = k := by omega
                rw [Valuation.map_mul, hu_lt_coeff, ite_eq_left hlt,
                  PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_hasseShift]
                calc R₀.valuation (PowerSeries.coeff a1 (u_lt ^ i)) * R₀.valuation y₁
                    ≤ WithZero.exp ((a1 : ℤ) * C₁ + (i : ℤ) * K_y1 - 2 * (A : ℤ)) *
                        WithZero.exp (K_y1 : ℤ) := mul_le_mul' hi hKy1
                  _ = WithZero.exp ((a1 : ℤ) * C₁ + ((i + 1 : ℕ) : ℤ) * K_y1 - 2 * (A : ℤ)) := by
                      rw [← WithZero.exp_add]; congr 1; push_cast; ring
              · rw [Valuation.map_mul, hu_lt_coeff, ite_eq_left hlt]
                have hbd1 := hu_lt_val1 i a1
                rw [ite_eq_left (by omega : 1 ≤ a1)] at hbd1
                have hbd2 := ih (d + 1) hlt (Nat.succ_pos d)
                change R₀.valuation (hasseDerivFF K₀ M₀ hx₀ (d + 1) y₁) ≤
                  WithZero.exp (((d + 1 : ℕ) : ℤ) * C₁ - (A : ℤ)) at hbd2
                calc R₀.valuation (PowerSeries.coeff a1 (u_lt ^ i)) *
                      R₀.valuation (hasseDerivFF K₀ M₀ hx₀ (d + 1) y₁)
                    ≤ WithZero.exp ((a1 : ℤ) * C₁ + (i : ℤ) * K_y1 - A) *
                        WithZero.exp (((d + 1 : ℕ) : ℤ) * C₁ - A) := mul_le_mul' hbd1 hbd2
                  _ = WithZero.exp (((a1 : ℤ) * C₁ + (i : ℤ) * K_y1 - A) +
                        (((d + 1 : ℕ) : ℤ) * C₁ - A)) := (WithZero.exp_add _ _).symm
                  _ ≤ WithZero.exp ((k : ℤ) * C₁ + ((i + 1 : ℕ) : ℤ) * K_y1 - 2 * (A : ℤ)) := by
                      rw [WithZero.exp_le_exp]
                      have : (a1 : ℤ) + ((d + 1 : ℕ) : ℤ) = k := by exact_mod_cast hsum
                      have : (0 : ℤ) ≤ K_y1 := Nat.cast_nonneg _
                      push_cast; nlinarith
            · rw [hu_lt_coeff, ite_eq_right hlt, mul_zero, Valuation.map_zero]; exact zero_le
      have hterm_coeff : ∀ (j : ℕ) (S : PowerSeries M₀),
          PowerSeries.constantCoeff S = Polynomial.aeval x₀ (c j) →
          PowerSeries.coeff k (S * u ^ j) =
            (j : M₀) * Polynomial.aeval x₀ (c j) * y₁ ^ (j - 1) * PowerSeries.coeff k u +
              (Polynomial.aeval x₀ (c j) * PowerSeries.coeff k (u_lt ^ j) +
                ∑ ab ∈ (Finset.HasAntidiagonal.antidiagonal k).erase (0, k),
                  PowerSeries.coeff ab.1 S * PowerSeries.coeff ab.2 (u_lt ^ j)) := by
        intro j S hs_const
        rw [PowerSeries.coeff_mul,
          ← Finset.add_sum_erase _ _ ((Finset.HasAntidiagonal.mem_antidiagonal (a := (0, k))).mpr (zero_add k)),
          PowerSeries.coeff_zero_eq_constantCoeff, hs_const, coeff_pow_succ_trunc hk1 u j,
          constantCoeff_hasseShift]
        have hsum_eq : ∑ ab ∈ (Finset.HasAntidiagonal.antidiagonal k).erase (0, k),
            PowerSeries.coeff ab.1 S * PowerSeries.coeff ab.2 (u ^ j) =
            ∑ ab ∈ (Finset.HasAntidiagonal.antidiagonal k).erase (0, k),
              PowerSeries.coeff ab.1 S * PowerSeries.coeff ab.2 (u_lt ^ j) :=
          Finset.sum_congr rfl fun ab hab ↦ by
            rw [coeff_pow_congr_lt k u u_lt (fun r hr ↦ by rw [hu_lt_coeff, ite_eq_left hr])
              j ab.2 (antidiagonal_erase_snd_lt hab)]
        rw [hsum_eq]; ring
      have hcoeff_k := congrArg (PowerSeries.coeff k) hpow_eq0
      rw [map_zero, map_add, map_sum] at hcoeff_k
      let R_rem :=
        (∑ j ∈ Finset.range m,
          (Polynomial.aeval x₀ (c j) * PowerSeries.coeff k (u_lt ^ j) +
            ∑ ab ∈ (Finset.HasAntidiagonal.antidiagonal k).erase (0, k),
              PowerSeries.coeff ab.1 (hasseShift K₀ M₀ hx₀ (Polynomial.aeval x₀ (c j))) *
                PowerSeries.coeff ab.2 (u_lt ^ j))) +
        PowerSeries.coeff k (u_lt ^ m)
      have hH_eq : H₁ * PowerSeries.coeff k u = -R_rem := by
        have hsum_j : ∑ j ∈ Finset.range m,
            PowerSeries.coeff k (hasseShift K₀ M₀ hx₀ (Polynomial.aeval x₀ (c j)) * u ^ j) =
            (∑ j ∈ Finset.range m, (j : M₀) * Polynomial.aeval x₀ (c j) * y₁ ^ (j - 1)) *
              PowerSeries.coeff k u +
            ∑ j ∈ Finset.range m,
              (Polynomial.aeval x₀ (c j) * PowerSeries.coeff k (u_lt ^ j) +
                ∑ ab ∈ (Finset.HasAntidiagonal.antidiagonal k).erase (0, k),
                  PowerSeries.coeff ab.1 (hasseShift K₀ M₀ hx₀ (Polynomial.aeval x₀ (c j))) *
                    PowerSeries.coeff ab.2 (u_lt ^ j)) := by
          rw [Finset.sum_mul, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ hterm_coeff j _ (constantCoeff_hasseShift hx₀ _)
        have hu_m : PowerSeries.coeff k (u ^ m) =
            (m : M₀) * y₁ ^ (m - 1) * PowerSeries.coeff k u + PowerSeries.coeff k (u_lt ^ m) := by
          rw [coeff_pow_succ_trunc hk1 u m, constantCoeff_hasseShift]; ring
        have htot : H₁ * PowerSeries.coeff k u + R_rem = 0 := by
          calc H₁ * PowerSeries.coeff k u + R_rem
              = ((∑ j ∈ Finset.range m, (j : M₀) * Polynomial.aeval x₀ (c j) * y₁ ^ (j - 1)) +
                  (m : M₀) * y₁ ^ (m - 1)) * PowerSeries.coeff k u + R_rem := by rw [hH₁_def]
            _ = (∑ j ∈ Finset.range m,
                  PowerSeries.coeff k (hasseShift K₀ M₀ hx₀ (Polynomial.aeval x₀ (c j)) * u ^ j)) +
                  PowerSeries.coeff k (u ^ m) := by rw [add_mul, hsum_j, hu_m]; dsimp only [R_rem]; ring
            _ = 0 := hcoeff_k
        exact eq_neg_of_add_eq_zero_left htot
      have hR_rem_val : R₀.valuation R_rem ≤
          WithZero.exp ((k : ℤ) * C₁ - (A : ℤ) - (K_H : ℤ)) := by
        dsimp only [R_rem]
        refine (R₀.valuation.map_add _ _).trans (max_le ?_ ?_)
        · refine place_valuation_sum_le R₀ (Finset.range m) _ fun j hj ↦ ?_
          have hjm : j ≤ m := (Finset.mem_range.mp hj).le
          have hKy_mul : (j : ℤ) * K_y1 ≤ (m : ℤ) * K_y1 :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hjm) (by positivity)
          refine (R₀.valuation.map_add _ _).trans (max_le ?_ ?_)
          · rw [Valuation.map_mul]
            calc R₀.valuation (Polynomial.aeval x₀ (c j)) * R₀.valuation (PowerSeries.coeff k (u_lt ^ j))
                ≤ WithZero.exp ((D_c * K_x : ℕ) : ℤ) *
                    WithZero.exp ((k : ℤ) * C₁ + (j : ℤ) * K_y1 - 2 * (A : ℤ)) :=
                  mul_le_mul' (hpoly_val (c j) (hDc j hj)) (hu_lt_val_k j)
              _ = WithZero.exp (((D_c * K_x : ℕ) : ℤ) +
                    ((k : ℤ) * C₁ + (j : ℤ) * K_y1 - 2 * (A : ℤ))) := (WithZero.exp_add _ _).symm
              _ ≤ WithZero.exp ((k : ℤ) * C₁ - (A : ℤ) - (K_H : ℤ)) :=
                  WithZero.exp_le_exp.mpr (by omega)
          · refine place_valuation_sum_le R₀ _ _ fun ab hab ↦ ?_
            have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_of_mem_erase hab)
            have hab2_lt := antidiagonal_erase_snd_lt hab
            rw [Valuation.map_mul]
            calc R₀.valuation (hasseDerivFF K₀ M₀ hx₀ ab.1 (Polynomial.aeval x₀ (c j))) *
                  R₀.valuation (PowerSeries.coeff ab.2 (u_lt ^ j))
                ≤ WithZero.exp ((D_c * K_x : ℕ) : ℤ) *
                    WithZero.exp ((ab.2 : ℤ) * C₁ + (j : ℤ) * K_y1 -
                      if 1 ≤ ab.2 then (A : ℤ) else 0) :=
                  mul_le_mul' (hhasse_c_val j hj ab.1) (hu_lt_val1 j ab.2)
              _ = WithZero.exp (((D_c * K_x : ℕ) : ℤ) + ((ab.2 : ℤ) * C₁ + (j : ℤ) * K_y1 -
                    if 1 ≤ ab.2 then (A : ℤ) else 0)) := (WithZero.exp_add _ _).symm
              _ ≤ WithZero.exp ((k : ℤ) * C₁ - (A : ℤ) - (K_H : ℤ)) := by
                  rw [WithZero.exp_le_exp]
                  by_cases h2 : 1 ≤ ab.2
                  · rw [ite_eq_left h2]
                    have hC_mul : (ab.2 : ℤ) * C₁ ≤ ((k : ℤ) - 1) * C₁ :=
                      mul_le_mul_of_nonneg_right (by omega) (by positivity)
                    have hkC : ((k : ℤ) - 1) * C₁ = (k : ℤ) * C₁ - 2 * A := by dsimp [C₁]; ring
                    omega
                  · rw [ite_eq_right h2, sub_zero]
                    have hab0 : ab.2 = 0 := by omega
                    have h1C : (2 * A : ℤ) ≤ (k : ℤ) * C₁ := by dsimp [C₁]; nlinarith
                    simp only [hab0, Nat.cast_zero, zero_mul, zero_add]; omega
        · exact (hu_lt_val_k m).trans (WithZero.exp_le_exp.mpr (by omega))
      rw [← Valuation.map_neg R₀.valuation R_rem, ← hH_eq, Valuation.map_mul] at hR_rem_val
      exact (mul_exp_le_of_exp_neg_le hKH hR_rem_val).trans
        (WithZero.exp_le_exp.mpr (by dsimp [C₁, A]; omega))

private theorem place_valuation_le_sup_poles {k F : Type*} [Field k] [Field F] [Algebra k F]
    (hF : TauCeti.IsFunctionField k F) (z : F) :
    ∃ K : ℕ, ∀ P : TauCeti.Place k F, P.valuation z ≤ WithZero.exp (K : ℤ) := by
  classical
  rcases eq_or_ne z 0 with rfl | hz
  · exact ⟨0, fun _ ↦ by simp⟩
  let D := TauCeti.Divisor.poles hF (Units.mk0 z hz)
  refine ⟨D.support.sup (fun P ↦ (D.coeff P).toNat), fun P ↦ ?_⟩
  refine (TauCeti.mem_riemannRochSpace_iff.mp
    (TauCeti.mem_riemannRochSpace_poles hF (Units.mk0 z hz)) P).trans
    (WithZero.exp_le_exp.mpr ?_)
  by_cases hP : P ∈ D.support
  · exact (Int.self_le_toNat _).trans (Int.ofNat_le.mpr (Finset.le_sup (f := fun Q ↦ (D.coeff Q).toNat) hP))
  · rw [TauCeti.AlgebraicGeometry.WeilDivisor.coeff, Finsupp.notMem_support_iff.mp hP]
    exact Int.natCast_nonneg _

private theorem ratFunc_ord_infty_X (k : Type*) [Field k] :
    (TauCeti.Place.infty k).ord (RatFunc.X : RatFunc k) = -1 := by
  have h := TauCeti.Divisor.coeff_principal (TauCeti.IsFunctionField.ratFunc k)
    (Units.mk0 (RatFunc.X : RatFunc k) RatFunc.X_ne_zero) (TauCeti.Place.infty k)
  rw [TauCeti.Divisor.principal_X, TauCeti.AlgebraicGeometry.WeilDivisor.coeff_sub,
    TauCeti.AlgebraicGeometry.WeilDivisor.coeff_ofPoint_of_ne
      (TauCeti.Place.adicOfIrreducible_ne_infty (Polynomial.irreducible_X (R := k))).symm,
    TauCeti.AlgebraicGeometry.WeilDivisor.coeff_ofPoint_self] at h
  simp only [Units.val_mk0, zero_sub] at h
  exact h.symm

private theorem ratFunc_ord_algebraMap_le_natDegree {k : Type*} [Field k]
    {p : TauCeti.Place k (RatFunc k)} {f : k[X]} (hf : f ≠ 0) :
    p.ord (algebraMap k[X] (RatFunc k) f) ≤ (f.natDegree : ℤ) := by
  classical
  let u := Units.mk0 (algebraMap k[X] (RatFunc k) f) (RatFunc.algebraMap_ne_zero hf)
  let Z := TauCeti.Divisor.zeros (TauCeti.IsFunctionField.ratFunc k) u
  have hZdeg : TauCeti.Divisor.degree Z = (f.natDegree : ℤ) :=
    TauCeti.Divisor.degree_zeros_algebraMap hf
  have hp_nonneg : ∀ q : TauCeti.Place k (RatFunc k), 0 ≤ Z.coeff q := fun q ↦ by
    simp only [Z, TauCeti.Divisor.coeff_zeros]; exact le_max_right _ 0
  have hterm_le : (p.degree : ℤ) * Z.coeff p ≤ TauCeti.Divisor.degree Z := by
    by_cases hmem : p ∈ Z.support
    · rw [TauCeti.Divisor.degree_eq_sum_support Z, mul_comm]
      exact Finset.single_le_sum (fun q _ ↦ mul_nonneg (hp_nonneg q) (Int.natCast_nonneg _)) hmem
    · rw [TauCeti.AlgebraicGeometry.WeilDivisor.coeff, Finsupp.notMem_support_iff.mp hmem,
        mul_zero, hZdeg]
      exact Int.natCast_nonneg _
  have hdeg1 : 1 ≤ (p.degree : ℤ) :=
    by exact_mod_cast p.one_le_degree_of_isFunctionField (TauCeti.IsFunctionField.ratFunc k)
  calc p.ord (algebraMap k[X] (RatFunc k) f)
      ≤ Z.coeff p := by
        change p.ord ↑u ≤ Z.coeff p
        simp only [Z, TauCeti.Divisor.coeff_zeros]; exact le_max_left _ 0
    _ ≤ (p.degree : ℤ) * Z.coeff p := le_mul_of_one_le_left (hp_nonneg p) hdeg1
    _ ≤ (f.natDegree : ℤ) := hZdeg ▸ hterm_le

private theorem aeval_mem_adjoin_simple {k F : Type*} [Field k] [Field F] [Algebra k F]
    (x : F) (p : k[X]) : Polynomial.aeval x p ∈ k⟮x⟯ := by
  rw [Polynomial.aeval_eq_sum_range]
  exact k⟮x⟯.sum_mem fun i _ ↦ by
    rw [Algebra.smul_def]
    exact k⟮x⟯.mul_mem (k⟮x⟯.algebraMap_mem _)
      (pow_mem (IntermediateField.mem_adjoin_simple_self k x) i)

private def adjoinSimpleAlgHom {k L E M : Type*} [Field k] [Field L] [Field E] [Field M]
    [Algebra k L] [Algebra k E] [Algebra k M] [Algebra L M] [Algebra E M]
    [IsScalarTower k L M] [IsScalarTower k E M] (x : E) :
    k⟮x⟯ →ₐ[k] L⟮algebraMap E M x⟯ where
  toFun z := ⟨algebraMap E M z.1, (IntermediateField.adjoin_simple_le_iff.mpr
    (IntermediateField.mem_adjoin_simple_self L (algebraMap E M x)) :
      k⟮x⟯ ≤ (L⟮algebraMap E M x⟯.restrictScalars k).comap
        (IsScalarTower.toAlgHom k E M)) z.2⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  commutes' c := Subtype.ext (by
    change algebraMap E M (algebraMap k⟮x⟯ E (algebraMap k k⟮x⟯ c)) =
      algebraMap L⟮algebraMap E M x⟯ M (algebraMap k L⟮algebraMap E M x⟯ c)
    rw [← IsScalarTower.algebraMap_apply k k⟮x⟯ E, ← IsScalarTower.algebraMap_apply k E M,
      ← IsScalarTower.algebraMap_apply k L⟮algebraMap E M x⟯ M])

/-- Fixed base-curve data extracted from `(K₀, M₀, x₀)` governing all constant-field and
Galois-twist extensions of `(M₀, x₀)`. -/
private structure UniformBaseData (K₀ M₀ : Type*) [Field K₀] [Field M₀] [Algebra K₀ M₀]
    (x₀ : M₀) (hx₀ : Transcendental K₀ x₀) where
  /-- Degree `[M₀ : K₀(x₀)]` of the separating cover `M₀ / K₀(x₀)`. -/
  m : ℕ
  hm : 1 ≤ m
  /-- Integral primitive generator of `M₀ / K₀(x₀)` cleared of coefficient denominators. -/
  y₁ : M₀
  /-- Polynomial coefficients `c j ∈ K₀[X]` of the monic relation for `y₁` over `K₀[x₀]`. -/
  c : ℕ → K₀[X]
  /-- Separant `(∂f₁/∂Y)(x₀, y₁)` of the minimal polynomial of `y₁` over `K₀(x₀)`. -/
  H₁ : M₀
  hy₁ : (∑ j ∈ Finset.range m, Polynomial.aeval x₀ (c j) * y₁ ^ j) + y₁ ^ m = 0
  hH₁_def : H₁ = (∑ j ∈ Finset.range m, (j : M₀) * Polynomial.aeval x₀ (c j) * y₁ ^ (j - 1)) +
    (m : M₀) * y₁ ^ (m - 1)
  hH₁_ne : H₁ ≠ 0
  hgen : K₀⟮x₀⟯⟮y₁⟯ = ⊤
  hmin_deg : (minpoly K₀⟮x₀⟯ y₁).natDegree = m
  /-- Uniform upper bound on `natDegree (c j)` for `j < m`. -/
  D_c : ℕ
  hDc : ∀ j ∈ Finset.range m, (c j).natDegree ≤ D_c
  /-- Uniform upper bound on the pole order of `x₀` at places of `M₀`. -/
  K_x : ℕ
  hKx : ∀ R₀ : TauCeti.Place K₀ M₀, R₀.valuation x₀ ≤ WithZero.exp (K_x : ℤ)
  /-- Uniform upper bound on the pole order of `y₁` at places of `M₀`. -/
  K_y1 : ℕ
  hKy1 : ∀ R₀ : TauCeti.Place K₀ M₀, R₀.valuation y₁ ≤ WithZero.exp (K_y1 : ℤ)
  /-- Uniform upper bound on the zero order (negative valuation exponent) of `H₁` at places of `M₀`. -/
  K_H : ℕ
  hKH : ∀ R₀ : TauCeti.Place K₀ M₀, WithZero.exp (-(K_H : ℤ)) ≤ R₀.valuation H₁
  /-- Power basis `i ↦ y₁ ^ i` of `M₀` over `K₀(x₀)`. -/
  b₁ : Module.Basis (Fin m) K₀⟮x₀⟯ M₀
  hb₁_eq : ∀ i : Fin m, b₁ i = y₁ ^ (i : ℕ)
  /-- Discriminant of the power basis `b₁` of `M₀ / K₀(x₀)`. -/
  Δ₁ : K₀⟮x₀⟯
  hΔ₁_def : Δ₁ = Algebra.discr K₀⟮x₀⟯ b₁
  hΔ₁_ne : Δ₁ ≠ 0
  /-- Numerator polynomial in `K₀[X]` representing `Δ₁` as `n_D(x₀) / d_D(x₀)`. -/
  n_D : K₀[X]
  /-- Denominator polynomial in `K₀[X]` representing `Δ₁` as `n_D(x₀) / d_D(x₀)`. -/
  d_D : K₀[X]
  hn_D : n_D ≠ 0
  hd_D : d_D ≠ 0
  hΔ₁_eq : (Δ₁ : M₀) * Polynomial.aeval x₀ d_D = Polynomial.aeval x₀ n_D
  /-- Minimal polynomial of the separant `H₁` over `K₀(x₀)`. -/
  P_H : (K₀⟮x₀⟯)[X]
  hP_H_def : P_H = minpoly K₀⟮x₀⟯ H₁
  /-- Numerator polynomial in `K₀[X]` representing `P_H.coeff 0` as `n_H(x₀) / d_H(x₀)`. -/
  n_H : K₀[X]
  /-- Denominator polynomial in `K₀[X]` representing `P_H.coeff 0` as `n_H(x₀) / d_H(x₀)`. -/
  d_H : K₀[X]
  hn_H : n_H ≠ 0
  hd_H : d_H ≠ 0
  hPH0_eq : (P_H.coeff 0 : M₀) * Polynomial.aeval x₀ d_H = Polynomial.aeval x₀ n_H
  /-- Bound on the order of `Δ₁⁻¹` at the infinite place of `K₀(x₀)`. -/
  K_Δ_inf : ℕ
  hK_Δ_inf : (TauCeti.Place.infty K₀).valuation
    ((RatFunc.algEquivOfTranscendental x₀ hx₀).symm Δ₁)⁻¹ ≤ WithZero.exp (K_Δ_inf : ℤ)
  /-- Bad locus polynomial `n_D * d_D * n_H * d_H ∈ K₀[X]` whose nonvanishing guarantees good reduction. -/
  q_bad : K₀[X]
  hq_bad_def : q_bad = n_D * d_D * n_H * d_H
  hq_bad_ne : q_bad ≠ 0
  /-- Base linear growth constant `2 * (K_H + D_c * K_x + m * K_y1)` for Hasse derivatives of `y₁`. -/
  C₁ : ℕ
  hC₁_def : C₁ = 2 * (K_H + D_c * K_x + m * K_y1)
  /-- Infinity-place discriminant valuation bound `K_Δ_inf + 2 * K_y1 * m²`. -/
  K_Δ_tot_inf : ℕ
  hK_Δ_tot_inf_def : K_Δ_tot_inf = K_Δ_inf + 2 * K_y1 * (m * m)
  /-- Per-derivative valuation growth constant `C₁ + m * n_D.natDegree` on `P.integers`. -/
  C_step : ℕ
  hC_step_def : C_step = C₁ + m * n_D.natDegree
  /-- Constant offset `m * (n_D.natDegree + K_Δ_tot_inf + m * K_y1 + K_y1)` absorbed into `C_loc`. -/
  B₀ : ℕ
  hB₀_def : B₀ = m * (n_D.natDegree + K_Δ_tot_inf + m * K_y1 + K_y1)
  /-- Uniform local Hasse-derivative growth constant `C_step + B₀` valid at all places. -/
  C_loc : ℕ
  hC_loc_def : C_loc = C_step + B₀

/-- Construction of uniform base-curve data from `(K₀, M₀, x₀)`. -/
private theorem exists_uniformBaseData
    (K₀ M₀ : Type*) [Field K₀] [Field M₀] [Algebra K₀ M₀]
    (hM₀ : TauCeti.IsFunctionField K₀ M₀) (x₀ : M₀) (hx₀ : Transcendental K₀ x₀)
    [Algebra.IsSeparable K₀⟮x₀⟯ M₀] :
    Nonempty (UniformBaseData K₀ M₀ x₀ hx₀) := by
  classical
  have _ : FiniteDimensional K₀⟮x₀⟯ M₀ := hM₀.finiteDimensional_adjoin hx₀
  obtain ⟨y₀, hy₀_gen⟩ := Field.exists_primitive_element K₀⟮x₀⟯ M₀
  have hy₀_alg : IsIntegral K₀⟮x₀⟯ y₀ := Algebra.IsIntegral.isIntegral y₀
  let p₀ := minpoly K₀⟮x₀⟯ y₀
  let pb₀ := (IntermediateField.adjoin.powerBasis hy₀_alg).map
    ((IntermediateField.equivOfEq hy₀_gen).trans IntermediateField.topEquiv)
  let m : ℕ := Module.finrank K₀⟮x₀⟯ M₀
  have hp₀_deg : p₀.natDegree = m := by
    dsimp only [m]; rw [pb₀.finrank]; exact (IntermediateField.adjoin.powerBasis_dim hy₀_alg).symm
  have hm : 1 ≤ m := Module.finrank_pos
  let e₀ := RatFunc.algEquivOfTranscendental x₀ hx₀
  let d_y : K₀[X] := ∏ j ∈ Finset.range m, (e₀.symm (p₀.coeff j)).denom
  let D₀ : K₀⟮x₀⟯ := e₀ (algebraMap K₀[X] (RatFunc K₀) d_y)
  have hd_y_ne : d_y ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦ RatFunc.denom_ne_zero _
  have hD₀_ne : D₀ ≠ 0 := by simp [D₀, RatFunc.algebraMap_ne_zero hd_y_ne]
  let y₁ : M₀ := (D₀ : M₀) * y₀
  let c : ℕ → K₀[X] := fun j ↦
    (e₀.symm (p₀.coeff j)).num *
      (∏ i ∈ (Finset.range m).erase j, (e₀.symm (p₀.coeff i)).denom) * d_y ^ (m - 1 - j)
  have hc_eval : ∀ j ∈ Finset.range m,
      Polynomial.aeval x₀ (c j) = ((p₀.coeff j : K₀⟮x₀⟯) : M₀) * (D₀ : M₀) ^ (m - j) := fun j hj ↦ by
    have hj_lt : j < m := Finset.mem_range.mp hj
    rw [← ratFuncAlgEquiv_algebraMap hx₀ (c j)]
    have hsplit : d_y = (e₀.symm (p₀.coeff j)).denom *
        (∏ i ∈ (Finset.range m).erase j, (e₀.symm (p₀.coeff i)).denom) :=
      (Finset.mul_prod_erase (Finset.range m) (fun i ↦ (e₀.symm (p₀.coeff i)).denom) hj).symm
    have hrf : algebraMap K₀[X] (RatFunc K₀) (c j) =
        e₀.symm (p₀.coeff j) * (algebraMap K₀[X] (RatFunc K₀) d_y) ^ (m - j) := by
      have hdenom_ne : algebraMap K₀[X] (RatFunc K₀) (e₀.symm (p₀.coeff j)).denom ≠ 0 :=
        RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero _)
      have hsplit_rf : e₀.symm (p₀.coeff j) * algebraMap K₀[X] (RatFunc K₀) d_y =
          algebraMap K₀[X] (RatFunc K₀) ((e₀.symm (p₀.coeff j)).num *
            ∏ i ∈ (Finset.range m).erase j, (e₀.symm (p₀.coeff i)).denom) := by
        conv_lhs => rw [← RatFunc.num_div_denom (e₀.symm (p₀.coeff j))]
        rw [hsplit, map_mul, ← mul_assoc, div_mul_cancel₀ _ hdenom_ne, ← map_mul]
      dsimp only [c]
      rw [map_mul, map_pow, ← hsplit_rf, mul_assoc, ← pow_succ', show m - 1 - j + 1 = m - j by omega]
    have hK := congrArg e₀ hrf
    simp only [map_mul, map_pow, AlgEquiv.apply_symm_apply] at hK
    exact congrArg Subtype.val hK
  have hy₁ : (∑ j ∈ Finset.range m, Polynomial.aeval x₀ (c j) * y₁ ^ j) + y₁ ^ m = 0 := by
    have hsum_eq : ∑ j ∈ Finset.range m, Polynomial.aeval x₀ (c j) * y₁ ^ j =
        (D₀ : M₀) ^ m * ∑ j ∈ Finset.range m, ((p₀.coeff j : K₀⟮x₀⟯) : M₀) * y₀ ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_lt : j < m := Finset.mem_range.mp hj
      rw [hc_eval j hj]
      dsimp only [y₁]
      have hpow : (D₀ : M₀) ^ (m - j) * (D₀ : M₀) ^ j = (D₀ : M₀) ^ m := by
        rw [← pow_add, Nat.sub_add_cancel hj_lt.le]
      calc ((p₀.coeff j : K₀⟮x₀⟯) : M₀) * (D₀ : M₀) ^ (m - j) * ((D₀ : M₀) * y₀) ^ j
          = ((p₀.coeff j : K₀⟮x₀⟯) : M₀) * ((D₀ : M₀) ^ (m - j) * (D₀ : M₀) ^ j) * y₀ ^ j := by
            rw [mul_pow]; ring
        _ = (D₀ : M₀) ^ m * (((p₀.coeff j : K₀⟮x₀⟯) : M₀) * y₀ ^ j) := by rw [hpow]; ring
    have hp₀_aeval : (∑ j ∈ Finset.range m, ((p₀.coeff j : K₀⟮x₀⟯) : M₀) * y₀ ^ j) + y₀ ^ m = 0 := by
      have haeval := minpoly.aeval K₀⟮x₀⟯ y₀
      rw [Polynomial.aeval_eq_sum_range, hp₀_deg, Finset.sum_range_succ] at haeval
      have hmon : p₀.coeff m = 1 := hp₀_deg ▸ minpoly.monic hy₀_alg
      simpa [p₀, hmon, Algebra.smul_def] using haeval
    calc (∑ j ∈ Finset.range m, Polynomial.aeval x₀ (c j) * y₁ ^ j) + y₁ ^ m
        = (D₀ : M₀) ^ m * ((∑ j ∈ Finset.range m, ((p₀.coeff j : K₀⟮x₀⟯) : M₀) * y₀ ^ j) + y₀ ^ m) := by
          dsimp only [y₁]; rw [hsum_eq, mul_pow, mul_add]
      _ = 0 := by rw [hp₀_aeval, mul_zero]
  have hgen : K₀⟮x₀⟯⟮y₁⟯ = ⊤ := by
    rw [eq_top_iff, ← hy₀_gen, IntermediateField.adjoin_simple_le_iff]
    have heq : y₀ = (algebraMap K₀⟮x₀⟯ M₀ D₀⁻¹) * y₁ := by
      change y₀ = (algebraMap K₀⟮x₀⟯ M₀ D₀⁻¹) * (algebraMap K₀⟮x₀⟯ M₀ D₀ * y₀)
      rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hD₀_ne, map_one, one_mul]
    rw [heq]
    exact (K₀⟮x₀⟯⟮y₁⟯).mul_mem ((K₀⟮x₀⟯⟮y₁⟯).algebraMap_mem D₀⁻¹)
      (IntermediateField.mem_adjoin_simple_self K₀⟮x₀⟯ y₁)
  have hy₁_alg : IsIntegral K₀⟮x₀⟯ y₁ := Algebra.IsIntegral.isIntegral y₁
  let pb := (IntermediateField.adjoin.powerBasis hy₁_alg).map
    ((IntermediateField.equivOfEq hgen).trans IntermediateField.topEquiv)
  have hmin_deg : (minpoly K₀⟮x₀⟯ y₁).natDegree = m := by
    dsimp only [m]; rw [pb.finrank]; exact (IntermediateField.adjoin.powerBasis_dim hy₁_alg).symm
  let f₁ : (K₀⟮x₀⟯)[X] := Polynomial.X ^ m + ∑ j ∈ Finset.range m,
    Polynomial.C (⟨Polynomial.aeval x₀ (c j), aeval_mem_adjoin_simple x₀ (c j)⟩ : K₀⟮x₀⟯) *
      Polynomial.X ^ j
  have hf₁_deg : (∑ j ∈ Finset.range m,
      Polynomial.C (⟨Polynomial.aeval x₀ (c j), aeval_mem_adjoin_simple x₀ (c j)⟩ : K₀⟮x₀⟯) *
        Polynomial.X ^ j).degree < (m : WithBot ℕ) :=
    (Polynomial.degree_sum_le _ _).trans_lt <| (Finset.sup_lt_iff (WithBot.bot_lt_coe m)).mpr
      fun j hj ↦ (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt
        (WithBot.coe_lt_coe.mpr (Finset.mem_range.mp hj))
  have hmin_eq : minpoly K₀⟮x₀⟯ y₁ = f₁ :=
    (Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hy₁_alg)
      (Polynomial.monic_X_pow_add hf₁_deg)
      (minpoly.dvd K₀⟮x₀⟯ y₁ (by simpa [f₁, add_comm] using hy₁))
      (by rw [hmin_deg, Polynomial.natDegree_add_eq_left_of_degree_lt
        (by simpa [Polynomial.degree_X_pow] using hf₁_deg), Polynomial.natDegree_X_pow])).symm
  let H₁ : M₀ := Polynomial.aeval y₁ (Polynomial.derivative (minpoly K₀⟮x₀⟯ y₁))
  have hH₁_ne : H₁ ≠ 0 :=
    (Algebra.IsSeparable.isSeparable K₀⟮x₀⟯ y₁).aeval_derivative_ne_zero (minpoly.aeval K₀⟮x₀⟯ y₁)
  have hH₁_def : H₁ = (∑ j ∈ Finset.range m, (j : M₀) * Polynomial.aeval x₀ (c j) * y₁ ^ (j - 1)) +
      (m : M₀) * y₁ ^ (m - 1) := by
    dsimp only [H₁]; rw [hmin_eq]
    dsimp only [f₁]
    rw [Polynomial.derivative_add, Polynomial.derivative_X_pow, Polynomial.derivative_sum,
      map_add, map_sum, add_comm]
    conv_lhs => simp [Polynomial.derivative_X_pow]
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring
  let D_c : ℕ := (Finset.range m).sup fun j ↦ (c j).natDegree
  obtain ⟨K_x, hKx⟩ := place_valuation_le_sup_poles hM₀ x₀
  obtain ⟨K_y1, hKy1⟩ := place_valuation_le_sup_poles hM₀ y₁
  obtain ⟨K_H, hKH_inv⟩ := place_valuation_le_sup_poles hM₀ H₁⁻¹
  have hKH : ∀ R₀ : TauCeti.Place K₀ M₀, WithZero.exp (-(K_H : ℤ)) ≤ R₀.valuation H₁ := fun R₀ ↦ by
    have hv : (R₀.valuation H₁)⁻¹ ≤ WithZero.exp (K_H : ℤ) := by
      simpa [Valuation.map_inv] using hKH_inv R₀
    have hpos : (0 : WithZero (Multiplicative ℤ)) < R₀.valuation H₁ :=
      zero_lt_iff.mpr ((Valuation.ne_zero_iff R₀.valuation).mpr hH₁_ne)
    have hmul := mul_le_mul_of_nonneg_left hv hpos.le
    rw [mul_inv_cancel₀ hpos.ne'] at hmul
    simpa [mul_assoc, ← WithZero.exp_add] using mul_le_mul_of_nonneg_right hmul
      (zero_le : (0 : WithZero (Multiplicative ℤ)) ≤ WithZero.exp (-(K_H : ℤ)))
  let b₁ : Module.Basis (Fin m) K₀⟮x₀⟯ M₀ := pb.basis.reindex (finCongr pb.finrank.symm)
  let Δ₁ : K₀⟮x₀⟯ := Algebra.discr K₀⟮x₀⟯ b₁
  have hΔ₁_ne : Δ₁ ≠ 0 := Algebra.discr_not_zero_of_basis K₀⟮x₀⟯ b₁
  have ratFunc_num_denom_eq : ∀ z : K₀⟮x₀⟯,
      (z : M₀) * Polynomial.aeval x₀ (e₀.symm z).denom =
        Polynomial.aeval x₀ (e₀.symm z).num := fun z ↦ by
    have hrf : e₀.symm z * algebraMap K₀[X] (RatFunc K₀) (e₀.symm z).denom =
        algebraMap K₀[X] (RatFunc K₀) (e₀.symm z).num := by
      conv_lhs => lhs; rw [← RatFunc.num_div_denom (e₀.symm z)]
      rw [div_mul_cancel₀ _ (RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero _))]
    simpa [e₀, ratFuncAlgEquiv_algebraMap hx₀] using congrArg (fun u ↦ ((e₀ u : K₀⟮x₀⟯) : M₀)) hrf
  let n_D := (e₀.symm Δ₁).num
  let d_D := (e₀.symm Δ₁).denom
  have hn_D : n_D ≠ 0 := RatFunc.num_ne_zero (by simpa using hΔ₁_ne)
  have hd_D : d_D ≠ 0 := RatFunc.denom_ne_zero _
  let P_H := minpoly K₀⟮x₀⟯ H₁
  have hPH_alg : IsIntegral K₀⟮x₀⟯ H₁ := Algebra.IsIntegral.isIntegral H₁
  have hPH0_ne : P_H.coeff 0 ≠ 0 := fun h0 ↦ by
    rcases (minpoly.irreducible hPH_alg).dvd_iff.mp (Polynomial.X_dvd_iff.mpr h0) with h | h
    · exact Polynomial.not_isUnit_X h
    · have ha := Polynomial.aeval_eq_zero_of_dvd_aeval_eq_zero h.dvd (minpoly.aeval K₀⟮x₀⟯ H₁)
      simp only [Polynomial.aeval_X] at ha; exact hH₁_ne ha
  let n_H := (e₀.symm (P_H.coeff 0)).num
  let d_H := (e₀.symm (P_H.coeff 0)).denom
  have hn_H : n_H ≠ 0 := RatFunc.num_ne_zero (by simpa using hPH0_ne)
  have hd_H : d_H ≠ 0 := RatFunc.denom_ne_zero _
  let q_bad := n_D * d_D * n_H * d_H
  let K_Δ_inf : ℕ := (-((TauCeti.Place.infty K₀).ord (e₀.symm Δ₁)⁻¹)).toNat
  have hK_Δ_inf : (TauCeti.Place.infty K₀).valuation (e₀.symm Δ₁)⁻¹ ≤ WithZero.exp (K_Δ_inf : ℤ) := by
    rw [TauCeti.Place.valuation_eq_exp_neg_ord _ (inv_ne_zero (by simpa using hΔ₁_ne)),
      WithZero.exp_le_exp]
    exact Int.self_le_toNat _
  let C₁ := 2 * (K_H + D_c * K_x + m * K_y1)
  let K_Δ_tot_inf := K_Δ_inf + 2 * K_y1 * (m * m)
  let C_step := C₁ + m * n_D.natDegree
  let B₀ := m * (n_D.natDegree + K_Δ_tot_inf + m * K_y1 + K_y1)
  exact ⟨{
    m := m, hm := hm, y₁ := y₁, c := c, H₁ := H₁, hy₁ := hy₁, hH₁_def := hH₁_def,
    hH₁_ne := hH₁_ne, hgen := hgen, hmin_deg := hmin_deg, D_c := D_c,
    hDc := fun j hj ↦ Finset.le_sup (f := fun j ↦ (c j).natDegree) hj,
    K_x := K_x, hKx := hKx, K_y1 := K_y1, hKy1 := hKy1, K_H := K_H, hKH := hKH, b₁ := b₁,
    hb₁_eq := fun i ↦ by
      have hgen_eq : pb.gen = y₁ := by simp [pb]
      simp [b₁, hgen_eq],
    Δ₁ := Δ₁, hΔ₁_def := rfl, hΔ₁_ne := hΔ₁_ne, n_D := n_D, d_D := d_D, hn_D := hn_D, hd_D := hd_D,
    hΔ₁_eq := ratFunc_num_denom_eq Δ₁, P_H := P_H, hP_H_def := rfl, n_H := n_H, d_H := d_H,
    hn_H := hn_H, hd_H := hd_H, hPH0_eq := ratFunc_num_denom_eq (P_H.coeff 0),
    K_Δ_inf := K_Δ_inf, hK_Δ_inf := hK_Δ_inf, q_bad := q_bad, hq_bad_def := rfl,
    hq_bad_ne := mul_ne_zero (mul_ne_zero (mul_ne_zero hn_D hd_D) hn_H) hd_H,
    C₁ := C₁, hC₁_def := rfl, K_Δ_tot_inf := K_Δ_tot_inf, hK_Δ_tot_inf_def := rfl,
    C_step := C_step, hC_step_def := rfl, B₀ := B₀, hB₀_def := rfl,
    C_loc := C_step + B₀, hC_loc_def := rfl
  }⟩

/-- A basis `b_M` of `M / L⟮x_M⟯` lifting `d.b₁`, together with separability and trace
compatibility, when `M = M₀ · L`. -/
private theorem constantCompositum_adjoin_basis_and_trace
    (K₀ M₀ : Type*) [Field K₀] [Field M₀] [Algebra K₀ M₀]
    (hex₀ : IsIntegrallyClosedIn K₀ M₀)
    (x₀ : M₀) (hx₀ : Transcendental K₀ x₀) [Algebra.IsSeparable K₀⟮x₀⟯ M₀]
    (d : UniformBaseData K₀ M₀ x₀ hx₀)
    (L M : Type*) [Field L] [Field M] [Algebra K₀ L] [Algebra K₀ M] [Algebra L M]
    [Algebra M₀ M] [IsScalarTower K₀ L M] [IsScalarTower K₀ M₀ M]
    [Algebra.IsSeparable K₀ L]
    (hcomp_M₀ : TauCeti.constantCompositum M₀ L M = ⊤) :
    ∃ (_hx_M : Transcendental L (algebraMap M₀ M x₀))
      (ιx : K₀⟮x₀⟯ →ₐ[K₀] L⟮algebraMap M₀ M x₀⟯),
      (∀ z : K₀⟮x₀⟯, ((ιx z : L⟮algebraMap M₀ M x₀⟯) : M) = algebraMap M₀ M (z : M₀)) ∧
      FiniteDimensional L⟮algebraMap M₀ M x₀⟯ M ∧
      Algebra.IsSeparable L⟮algebraMap M₀ M x₀⟯ M ∧
      ∃ b_M : Module.Basis (Fin d.m) L⟮algebraMap M₀ M x₀⟯ M,
        (∀ i : Fin d.m, b_M i = algebraMap M₀ M (d.y₁ ^ (i : ℕ))) ∧
        (∀ z : M₀, Algebra.trace L⟮algebraMap M₀ M x₀⟯ M (algebraMap M₀ M z) =
          ιx (Algebra.trace K₀⟮x₀⟯ M₀ z)) := by
  classical
  let x_M : M := algebraMap M₀ M x₀
  have hx_M : Transcendental L x_M := fun halg ↦
    hx₀ ((isAlgebraic_algebraMap_iff (algebraMap M₀ M).injective).mp (halg.restrictScalars K₀))
  let ιx : K₀⟮x₀⟯ →ₐ[K₀] L⟮x_M⟯ := adjoinSimpleAlgHom x₀
  have _ : FiniteDimensional K₀⟮x₀⟯ M₀ := Module.Finite.of_basis d.b₁
  have hfin_M : FiniteDimensional L⟮x_M⟯ M :=
    TauCeti.finiteDimensional_adjoin_simple_of_constantCompositum_eq_top (k := K₀) hcomp_M₀ x₀
  have hfinrank_eq : Module.finrank L⟮x_M⟯ M = d.m :=
    (TauCeti.finrank_over_adjoin_simple_eq_of_constantCompositum_eq_top (k := K₀) hex₀ hcomp_M₀ x₀).trans
      (by simpa using Module.finrank_eq_card_basis d.b₁)
  let v_M : Fin d.m → M := fun i ↦ algebraMap M₀ M (d.y₁ ^ (i : ℕ))
  have hA : IntermediateField.adjoin L (Set.range (algebraMap K₀⟮x₀⟯ M)) = L⟮x_M⟯ := by
    apply le_antisymm
    · rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨⟨w, hw⟩, rfl⟩
      induction hw using IntermediateField.adjoin_induction with
      | mem _ h => rcases h with rfl; exact IntermediateField.mem_adjoin_simple_self L x_M
      | algebraMap c =>
          change algebraMap M₀ M (algebraMap K₀⟮x₀⟯ M₀ (algebraMap K₀ K₀⟮x₀⟯ c)) ∈ L⟮x_M⟯
          rw [← IsScalarTower.algebraMap_apply K₀ K₀⟮x₀⟯ M₀, ← IsScalarTower.algebraMap_apply K₀ M₀ M,
            IsScalarTower.algebraMap_apply K₀ L M]
          exact (L⟮x_M⟯).algebraMap_mem (algebraMap K₀ L c)
      | add x₁ x₂ hx₁ hx₂ iha ihb =>
          exact (congrArg (· ∈ L⟮x_M⟯)
            (map_add (algebraMap K₀⟮x₀⟯ M) ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩)).mpr (add_mem iha ihb)
      | mul x₁ x₂ hx₁ hx₂ iha ihb =>
          exact (congrArg (· ∈ L⟮x_M⟯)
            (map_mul (algebraMap K₀⟮x₀⟯ M) ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩)).mpr (mul_mem iha ihb)
      | inv x₁ hx₁ iha =>
          exact (congrArg (· ∈ L⟮x_M⟯)
            (map_inv₀ (algebraMap K₀⟮x₀⟯ M) ⟨x₁, hx₁⟩)).mpr (inv_mem iha)
    · rw [IntermediateField.adjoin_simple_le_iff]
      exact IntermediateField.subset_adjoin L _ ⟨⟨x₀, IntermediateField.mem_adjoin_simple_self K₀ x₀⟩, rfl⟩
  have hspan_top : Submodule.span L⟮x_M⟯ (Set.range v_M) = ⊤ := eq_top_iff.mpr <| by
    rintro z -
    have hsp := TauCeti.span_range_basis_of_constantCompositum_eq_top hcomp_M₀ K₀⟮x₀⟯ d.b₁
    have hz : z ∈ Submodule.span (IntermediateField.adjoin L (Set.range (algebraMap K₀⟮x₀⟯ M)))
        (Set.range (algebraMap M₀ M ∘ d.b₁)) := hsp ▸ Submodule.mem_top
    induction hz using Submodule.span_induction with
    | mem _ h =>
        rcases h with ⟨i, rfl⟩
        exact Submodule.subset_span ⟨i, by simp [v_M, d.hb₁_eq]⟩
    | zero => exact zero_mem _
    | add _ _ _ _ ha hb => exact add_mem ha hb
    | smul r _ _ ha => exact Submodule.smul_mem _ ⟨r.1, hA ▸ r.2⟩ ha
  let b_M : Module.Basis (Fin d.m) L⟮x_M⟯ M :=
    basisOfTopLeSpanOfCardEqFinrank v_M hspan_top.ge (by simpa using hfinrank_eq.symm)
  have hb_M_eq : ∀ i : Fin d.m, b_M i = algebraMap M₀ M (d.y₁ ^ (i : ℕ)) := fun i ↦
    congrFun (coe_basisOfTopLeSpanOfCardEqFinrank v_M hspan_top.ge (by simpa using hfinrank_eq.symm)) i
  have hsep_M : Algebra.IsSeparable L⟮x_M⟯ M := by
    let y₁_M : M := algebraMap M₀ M d.y₁
    have hroot : Polynomial.aeval y₁_M ((minpoly K₀⟮x₀⟯ d.y₁).map ιx.toRingHom) = 0 := by
      have h0 := congrArg (algebraMap M₀ M) (minpoly.aeval K₀⟮x₀⟯ d.y₁)
      rw [map_zero] at h0
      rw [← h0, Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.eval₂_map, Polynomial.hom_eval₂]
      exact Polynomial.eval₂_congr (by ext; rfl) rfl rfl
    have hy₁_M_sep : IsSeparable L⟮x_M⟯ y₁_M :=
      (Polynomial.Separable.map (Algebra.IsSeparable.isSeparable K₀⟮x₀⟯ d.y₁)).of_dvd
        (minpoly.dvd L⟮x_M⟯ y₁_M hroot)
    have hgen_M : L⟮x_M⟯⟮y₁_M⟯ = ⊤ := eq_top_iff.mpr <| by
      rintro z -
      have hz := hspan_top ▸ Submodule.mem_top (x := z)
      induction hz using Submodule.span_induction with
      | mem _ h =>
          rcases h with ⟨i, rfl⟩
          simpa [v_M, y₁_M, map_pow] using
            pow_mem (IntermediateField.mem_adjoin_simple_self L⟮x_M⟯ y₁_M) (i : ℕ)
      | zero => exact zero_mem _
      | add _ _ _ _ ha hb => exact add_mem ha hb
      | smul r _ _ ha => exact (L⟮x_M⟯⟮y₁_M⟯).mul_mem ((L⟮x_M⟯⟮y₁_M⟯).algebraMap_mem r) ha
    have _ : Algebra.IsSeparable L⟮x_M⟯ L⟮x_M⟯⟮y₁_M⟯ :=
      (IntermediateField.isSeparable_adjoin_simple_iff_isSeparable (F := L⟮x_M⟯) (E := M)).mpr
        hy₁_M_sep
    exact Algebra.IsSeparable.of_algHom _ _
      ((IntermediateField.equivOfEq hgen_M).trans IntermediateField.topEquiv).symm.toAlgHom
  have htr_M : ∀ z : M₀, Algebra.trace L⟮x_M⟯ M (algebraMap M₀ M z) =
      ιx (Algebra.trace K₀⟮x₀⟯ M₀ z) := fun z ↦ by
    rw [Algebra.trace_eq_matrix_trace b_M, Algebra.trace_eq_matrix_trace d.b₁, AddMonoidHom.map_trace]
    congr 1; refine Matrix.ext fun i j ↦ ?_
    rw [Matrix.map_apply, Algebra.leftMulMatrix_apply, Algebra.leftMulMatrix_apply,
      LinearMap.toMatrix_apply, LinearMap.toMatrix_apply]
    change b_M.repr (algebraMap M₀ M z * b_M j) i = ιx (d.b₁.repr (z * d.b₁ j) i)
    have hmul : algebraMap M₀ M z * b_M j =
        ∑ k : Fin d.m, ιx (d.b₁.repr (z * d.b₁ j) k) • b_M k := by
      rw [hb_M_eq j, ← d.hb₁_eq j, ← map_mul]
      conv_lhs => rw [← d.b₁.sum_repr (z * d.b₁ j), map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Algebra.smul_def, map_mul, d.hb₁_eq k, ← hb_M_eq k]; rfl
    have hrepr := congrArg (fun u ↦ b_M.repr u i) hmul
    rw [map_sum] at hrepr
    simpa [map_smul, b_M.repr_self, Finsupp.single_apply] using hrepr
  exact ⟨hx_M, ιx, fun _ ↦ rfl, hfin_M, hsep_M, b_M, hb_M_eq, htr_M⟩

private theorem constantCompositum_adjoin_eq_top
    (F₀ L M : Type*) [Field F₀] [Field L] [Field M] [Algebra L M]
    (x_M : M) [Algebra F₀ L⟮x_M⟯]
    (hx_M_mem : ∃ w : F₀, ((algebraMap F₀ L⟮x_M⟯ w : L⟮x_M⟯) : M) = x_M) :
    TauCeti.constantCompositum F₀ L L⟮x_M⟯ = ⊤ := eq_top_iff.mpr fun z _ ↦ by
  let A := TauCeti.constantCompositum F₀ L L⟮x_M⟯
  let A_subM : Subfield M :=
    { carrier := {w : M | ∃ u : L⟮x_M⟯, u ∈ A ∧ (u : M) = w}
      mul_mem' := by rintro _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩; exact ⟨u * v, A.mul_mem hu hv, rfl⟩
      one_mem' := ⟨1, A.one_mem, rfl⟩
      add_mem' := by rintro _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩; exact ⟨u + v, A.add_mem hu hv, rfl⟩
      zero_mem' := ⟨0, A.zero_mem, rfl⟩
      neg_mem' := by rintro _ ⟨u, hu, rfl⟩; exact ⟨-u, A.neg_mem hu, rfl⟩
      inv_mem' := by rintro _ ⟨u, hu, rfl⟩; exact ⟨u⁻¹, A.inv_mem hu, rfl⟩ }
  have hL_le : (L⟮x_M⟯).toSubfield ≤ A_subM := by
    rw [IntermediateField.adjoin_toSubfield]
    refine Subfield.closure_le.mpr (Set.union_subset ?_ ?_)
    · rintro _ ⟨c, rfl⟩
      exact ⟨algebraMap L L⟮x_M⟯ c, TauCeti.algebraMap_mem_constantCompositum F₀ L L⟮x_M⟯ c, rfl⟩
    · rintro _ hx_mem
      rw [Set.mem_singleton_iff.mp hx_mem]
      obtain ⟨w, hw⟩ := hx_M_mem
      exact ⟨algebraMap F₀ L⟮x_M⟯ w, A.algebraMap_mem w, hw⟩
  obtain ⟨u, hu, hu_eq⟩ := hL_le z.2
  rwa [← Subtype.ext hu_eq]

/-- Compatibility of `hasseDerivFF` from `E / K⟮x⟯` into `M / L⟮x_M⟯` when `K ⊆ L` is finite
separable. -/
private theorem hasseDerivFF_map_constantCompositum
    (K L E M : Type*) [Field K] [Field L] [Field E] [Field M]
    [Algebra K L] [Algebra K E] [Algebra E M] [Algebra K M] [Algebra L M]
    [IsScalarTower K E M] [IsScalarTower K L M]
    [FiniteDimensional K L] [Algebra.IsSeparable K L]
    {x : E} (hx : Transcendental K x) [FiniteDimensional K⟮x⟯ E] [Algebra.IsSeparable K⟮x⟯ E]
    (hx_M : Transcendental L (algebraMap E M x))
    [FiniteDimensional L⟮algebraMap E M x⟯ M] [Algebra.IsSeparable L⟮algebraMap E M x⟯ M]
    (n : ℕ) (v : E) :
    algebraMap E M (hasseDerivFF K E hx n v) =
      hasseDerivFF L M hx_M n (algebraMap E M v) := by
  let ι_EM : E →ₐ[K] M := IsScalarTower.toAlgHom K E M
  let x_M : M := algebraMap E M x
  have hx_KM : Transcendental K x_M := fun halg ↦
    hx ((isAlgebraic_algebraMap_iff (algebraMap E M).injective).mp halg)
  let _ : Algebra K⟮x_M⟯ L⟮x_M⟯ := (adjoinSimpleAlgHom (k := K) (L := L) (E := M) x_M).toAlgebra
  have _ : IsScalarTower K K⟮x_M⟯ L⟮x_M⟯ := .of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower K⟮x_M⟯ L⟮x_M⟯ M := .of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower K L L⟮x_M⟯ :=
    .of_algebraMap_eq fun c ↦ Subtype.ext (IsScalarTower.algebraMap_apply K L M c)
  have hA_top : TauCeti.constantCompositum K⟮x_M⟯ L L⟮x_M⟯ = ⊤ :=
    constantCompositum_adjoin_eq_top K⟮x_M⟯ L M x_M
      ⟨⟨x_M, IntermediateField.mem_adjoin_simple_self K x_M⟩, rfl⟩
  have _ : FiniteDimensional K⟮x_M⟯ L⟮x_M⟯ :=
    TauCeti.finiteDimensional_of_constantCompositum_eq_top (k := K) hA_top
  have _ : Algebra.IsSeparable K⟮x_M⟯ L⟮x_M⟯ :=
    TauCeti.isSeparable_of_constantCompositum_eq_top (k := K) hA_top
  have _ : FiniteDimensional K⟮x_M⟯ M := Module.Finite.trans (R := K⟮x_M⟯) L⟮x_M⟯ M
  have _ : Algebra.IsSeparable K⟮x_M⟯ M := Algebra.IsSeparable.trans K⟮x_M⟯ L⟮x_M⟯ M
  have _ : FiniteDimensional K⟮ι_EM x⟯ M := by change FiniteDimensional K⟮x_M⟯ M; exact inferInstance
  have _ : Algebra.IsSeparable K⟮ι_EM x⟯ M := by change Algebra.IsSeparable K⟮x_M⟯ M; exact inferInstance
  have hshift_eq : (hasseShift L M hx_M).restrictScalars K = hasseShift K M hx_KM := by
    apply hasseShift_unique hx_KM ((hasseShift L M hx_M).restrictScalars K) (hasseShift K M hx_KM)
    · simp [hasseShift_x, x_M]
    · exact fun a ↦ constantCoeff_hasseShift hx_M a
    · exact constantCoeff_hasseShift hx_KM
  have hM_eq : hasseDerivFF L M hx_M n (ι_EM v) = hasseDerivFF K M hx_KM n (ι_EM v) := by
    simp only [hasseDerivFF]
    exact congrArg (PowerSeries.coeff n) (AlgHom.congr_fun hshift_eq (ι_EM v))
  change ι_EM (hasseDerivFF K E hx n v) = hasseDerivFF L M hx_M n (ι_EM v)
  rw [hM_eq]
  exact map_hasseDerivFF ι_EM hx hx_KM n v

/-- Finiteness of `L⟮x_M⟯` over `F₀` when `K ⊆ L` is finite and `x_M` lies in the image of `F₀`. -/
private theorem adjoin_finiteDimensional
    (K L F₀ M : Type*) [Field K] [Field L] [Field M] [Field F₀]
    [Algebra K L] [Algebra K M] [Algebra L M] [IsScalarTower K L M]
    [Algebra K F₀] [FiniteDimensional K L]
    (x_M : M) [Algebra F₀ L⟮x_M⟯] [IsScalarTower K F₀ L⟮x_M⟯]
    (hx_M_mem : ∃ w : F₀, ((algebraMap F₀ L⟮x_M⟯ w : L⟮x_M⟯) : M) = x_M) :
    FiniteDimensional F₀ L⟮x_M⟯ := by
  have _ : IsScalarTower K L L⟮x_M⟯ :=
    .of_algebraMap_eq fun c ↦ Subtype.ext (IsScalarTower.algebraMap_apply K L M c)
  exact TauCeti.finiteDimensional_of_constantCompositum_eq_top (k := K)
    (constantCompositum_adjoin_eq_top F₀ L M x_M hx_M_mem)

/-- In a constant-field extension `K ⊆ L` of rational function fields `F₀ ⊆ L⟮x_M⟯`, every place of
`L⟮x_M⟯` has ramification index `1` over `F₀`. -/
private theorem adjoin_ramificationIdx_eq_one
    (K L F₀ M : Type*) [Field K] [Field L] [Field M] [Field F₀]
    [Algebra K L] [Algebra K M] [Algebra L M] [IsScalarTower K L M]
    [Algebra K F₀] [FiniteDimensional K L] [Algebra.IsSeparable K L]
    (x_M : M) [Algebra F₀ L⟮x_M⟯] [IsScalarTower K F₀ L⟮x_M⟯]
    (hx_M_mem : ∃ w : F₀, ((algebraMap F₀ L⟮x_M⟯ w : L⟮x_M⟯) : M) = x_M)
    (_hex_F₀ : IsIntegrallyClosedIn K F₀) (p_M : TauCeti.Place L L⟮x_M⟯) :
    TauCeti.Place.ramificationIdx F₀ p_M = 1 := by
  have _ : IsScalarTower K L L⟮x_M⟯ :=
    .of_algebraMap_eq fun c ↦ Subtype.ext (IsScalarTower.algebraMap_apply K L M c)
  have hA_top := constantCompositum_adjoin_eq_top F₀ L M x_M hx_M_mem
  have _ : FiniteDimensional F₀ L⟮x_M⟯ := adjoin_finiteDimensional K L F₀ M x_M hx_M_mem
  have _ : Algebra.IsSeparable F₀ L⟮x_M⟯ :=
    TauCeti.isSeparable_of_constantCompositum_eq_top (k := K) hA_top
  exact TauCeti.Place.ramificationIdx_eq_one_of_constantCompositum_eq_top (k := K) hA_top p_M

private theorem place_valuation_sum_lt_of_forall_lt {k F ι : Type*} [Field k] [Field F] [Algebra k F]
    (P : TauCeti.Place k F) (s : Finset ι) (f : ι → F) {b : WithZero (Multiplicative ℤ)}
    (hb : 0 < b) (hf : ∀ i ∈ s, P.valuation (f i) < b) :
    P.valuation (∑ i ∈ s, f i) < b := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hb
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (P.valuation.map_add _ _).trans_lt
        (max_lt (hf a (Finset.mem_insert_self a s))
          (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

private lemma valuation_aeval_le_one_of_ord_nonneg {k F : Type*} [Field k] [Field F] [Algebra k F]
    (P : TauCeti.Place k F) {x : F} (hx : 0 ≤ P.ord x) (q : k[X]) :
    P.valuation (Polynomial.aeval x q) ≤ 1 := by
  rw [← P.mem_integers_iff, Polynomial.aeval_eq_sum_range]
  simp_rw [Algebra.smul_def]
  exact P.integers.sum_mem fun i _ ↦
    mul_mem (P.algebraMap_mem_integers _) (pow_mem (P.mem_integers_iff_ord_nonneg.mpr hx) i)

private lemma isIntegrallyClosedIn_adjoin_simple {k E : Type*} [Field k] [Field E] [Algebra k E]
    (hex : IsIntegrallyClosedIn k E) (x : E) : IsIntegrallyClosedIn k k⟮x⟯ := by
  rw [TauCeti.isIntegrallyClosedIn_iff_forall_isAlgebraic] at hex ⊢
  intro z hz
  obtain ⟨c, hc⟩ := hex (z : E) (by simpa using hz.algHom ((k⟮x⟯).val.restrictScalars k))
  exact ⟨c, Subtype.ext hc⟩

private lemma valuation_algebraMap_of_ramificationIdx_eq_one {k_Q k_F F F' : Type*}
    [Field k_Q] [Field k_F] [Field F] [Field F'] [Algebra k_Q F'] [Algebra k_F F] [Algebra k_F F']
    [Algebra k_F k_Q] [IsScalarTower k_F k_Q F'] [Algebra F F'] [IsScalarTower k_F F F']
    [Algebra.IsIntegral F F']
    (hram : ∀ Q : TauCeti.Place k_Q F', TauCeti.Place.ramificationIdx F Q = 1)
    (Q : TauCeti.Place k_Q F') (z : F) :
    Q.valuation (algebraMap F F' z) = (Q.restrict k_F F).valuation z := by
  rw [Q.valuation_algebraMap_restrict k_F F, hram Q, pow_one]

/-- Weak-approximation boost: a fiber-uniform derivative bound at `p_M` for functions integral at
every place above `p_M` implies the same derivative bound for every function merely integral at a
single place `R` above `p_M`. -/
private theorem place_hasseDeriv_le_exp_of_fiber_bound
    (L M : Type*) [Field L] [Field M] [Algebra L M]
    {x_M : M} (hx_M : Transcendental L x_M)
    [FiniteDimensional L⟮x_M⟯ M] [Algebra.IsSeparable L⟮x_M⟯ M]
    (R : TauCeti.Place L M) (C : ℕ)
    (hfiber : ∀ w_fib : M,
      (∀ R' : TauCeti.Place L M, R'.restrict L L⟮x_M⟯ = R.restrict L L⟮x_M⟯ → R'.valuation w_fib ≤ 1) →
      ∀ k : ℕ, R.valuation (hasseDerivFF L M hx_M k w_fib) ≤ WithZero.exp ((k : ℤ) * C)) :
    ∀ w : M, R.valuation w ≤ 1 → ∀ k : ℕ,
      R.valuation (hasseDerivFF L M hx_M k w) ≤ WithZero.exp ((k : ℤ) * C) := by
  classical
  intro w hw k
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · simpa using hw
  let p_M := R.restrict L L⟮x_M⟯
  let S : Finset (TauCeti.Place L M) :=
    (TauCeti.Place.finite_setOf_restrict_eq L L⟮x_M⟯ p_M).toFinset
  have hS_mem : ∀ R' : TauCeti.Place L M, R' ∈ S ↔ R'.restrict L L⟮x_M⟯ = p_M :=
    fun R' ↦ (TauCeti.Place.finite_setOf_restrict_eq L L⟮x_M⟯ p_M).mem_toFinset
  have hR_mem : R ∈ S := (hS_mem R).mpr rfl
  obtain ⟨u, hu⟩ := TauCeti.Place.exists_forall_mem_ord_sub_eq S
    (fun Q ↦ if Q = R then 1 else 0) (fun _ ↦ 1)
  have huR_sub : R.ord (u - 1) = 1 := by simpa using hu R hR_mem
  have huR_val : R.valuation (u - 1) = WithZero.exp (-1 : ℤ) := by
    have hne : u - 1 ≠ 0 := by rintro h0; simp [h0] at huR_sub
    rw [R.valuation_eq_exp_neg_ord hne, huR_sub]
  have huR_val_1sub : R.valuation (1 - u) = WithZero.exp (-1 : ℤ) := by
    rw [show (1 - u : M) = -(u - 1) from by ring, Valuation.map_neg, huR_val]
  have huR_val_eq_one : R.valuation u = 1 := by
    have h1 : R.valuation u ≤ 1 := by
      rw [show u = 1 + (u - 1) from by ring]
      exact (R.valuation.map_add _ _).trans (max_le (by simp)
        (huR_val ▸ WithZero.exp_le_exp.mpr (by omega)))
    have h2 : 1 ≤ R.valuation u := by
      have h10 : (1 : WithZero (Multiplicative ℤ)) = R.valuation (u - (u - 1)) := by simp
      have hmax := h10.le.trans (R.valuation.map_sub u (u - 1))
      have hlt : R.valuation (u - 1) < 1 := by
        rw [huR_val, ← WithZero.exp_zero, WithZero.exp_lt_exp]; omega
      exact le_of_not_gt fun hult ↦ lt_irrefl _ (hmax.trans_lt (max_lt hult hlt))
    exact le_antisymm h1 h2
  have hu_conj_val : ∀ R' ∈ S, R' ≠ R → R'.valuation u = WithZero.exp (-1 : ℤ) := fun R' hR' hne ↦ by
    have hord : R'.ord u = 1 := by simpa [hne] using hu R' hR'
    rw [R'.valuation_eq_exp_neg_ord (by rintro rfl; simp at hord), hord]
  let A : ℕ := 1 + S.sup fun R' ↦ (-R'.ord w).toNat
  let z : M := 1 - u ^ A
  have hz_R : R.valuation z ≤ WithZero.exp (-1 : ℤ) := by
    have hsum_val : R.valuation (∑ t ∈ Finset.range A, u ^ t) ≤ 1 :=
      place_valuation_sum_le R (Finset.range A) _ fun t _ ↦ by
        rw [map_pow, huR_val_eq_one, one_pow]
    dsimp only [z]
    rw [← geom_sum_mul_neg u A, Valuation.map_mul, huR_val_1sub]
    exact (mul_le_mul_of_nonneg_right hsum_val zero_le).trans (by simp)
  let M_z : ℕ := (Finset.range (k + 1)).sup fun j ↦ (-R.ord (hasseDerivFF L M hx_M j z)).toNat
  let M_w : ℕ := (Finset.range (k + 1)).sup fun b ↦ (-R.ord (hasseDerivFF L M hx_M b w)).toNat
  have hsup_bd : ∀ (M_bnd : ℕ) (f : ℕ → M),
      (∀ b ≤ k, (-R.ord (f b)).toNat ≤ M_bnd) →
      ∀ b ≤ k, R.valuation (f b) ≤ WithZero.exp (M_bnd : ℤ) := fun M_bnd f hf b hb ↦ by
    rcases eq_or_ne (f b) 0 with h0 | hne
    · simp [h0]
    · exact valuation_le_exp_of_neg_le_ord R hne
        (by have := Int.self_le_toNat (-R.ord (f b)); have := hf b hb; omega)
  have hMz_bd := hsup_bd M_z (fun j ↦ hasseDerivFF L M hx_M j z) fun j hj ↦
    Finset.le_sup (f := fun j ↦ (-R.ord (hasseDerivFF L M hx_M j z)).toNat) (Finset.mem_range.mpr (by omega))
  have hMw_bd := hsup_bd M_w (fun b ↦ hasseDerivFF L M hx_M b w) fun b hb ↦
    Finset.le_sup (f := fun b ↦ (-R.ord (hasseDerivFF L M hx_M b w)).toNat) (Finset.mem_range.mpr (by omega))
  have hFz_bd : ∀ j ≤ k,
      R.valuation (PowerSeries.coeff j (hasseShift L M hx_M z)) ≤
        WithZero.exp ((j : ℤ) * (M_z + 1 : ℤ) - 1) := fun j hj ↦ by
    rcases Nat.eq_zero_or_pos j with rfl | hj_pos
    · simpa [hasseDerivFF] using hz_R
    · exact (hMz_bd j hj).trans (WithZero.exp_le_exp.mpr (by nlinarith [show (1 : ℤ) ≤ j by exact_mod_cast hj_pos]))
  have hFz_pow : ∀ (n a : ℕ), a ≤ k →
      R.valuation (PowerSeries.coeff a ((hasseShift L M hx_M z) ^ n)) ≤
        WithZero.exp ((a : ℤ) * (M_z + 1 : ℤ) - n) := fun n ↦ by
    induction n with
    | zero =>
        intro a _
        rcases a with _ | a' <;> simp
    | succ n ih =>
        intro a ha
        rw [pow_succ, PowerSeries.coeff_mul]
        refine place_valuation_sum_le R _ _ fun ab hab ↦ ?_
        have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
        rw [Valuation.map_mul]
        refine (mul_le_mul' (ih ab.1 (by omega)) (hFz_bd ab.2 (by omega))).trans ?_
        rw [← WithZero.exp_add, WithZero.exp_le_exp]; push_cast; nlinarith
  let B : ℕ := k * (M_z + 1) + M_w + 1
  let δ : M := z ^ B
  let α : M := 1 - δ
  have hαw_fib : ∀ R' : TauCeti.Place L M, R'.restrict L L⟮x_M⟯ = p_M → R'.valuation (α * w) ≤ 1 := by
    intro R' hR'
    have hR'S : R' ∈ S := (hS_mem R').mpr hR'
    by_cases heq : R' = R
    · rw [heq, Valuation.map_mul]
      have hδ_val : R.valuation δ ≤ 1 := by
        calc R.valuation (z ^ B) ≤ (WithZero.exp (-1 : ℤ)) ^ B := by rw [map_pow]; exact pow_le_pow_left' hz_R B
          _ = WithZero.exp (-(B : ℤ)) := by rw [← WithZero.exp_nsmul, nsmul_eq_mul]; simp
          _ ≤ 1 := by rw [← WithZero.exp_zero, WithZero.exp_le_exp]; omega
      exact (mul_le_mul' ((R.valuation.map_sub 1 δ).trans (max_le (by simp) hδ_val)) hw).trans (by simp)
    · have hu_val : R'.valuation u = WithZero.exp (-1 : ℤ) := hu_conj_val R' hR'S heq
      have hz_val' : R'.valuation z ≤ 1 :=
        (R'.valuation.map_sub 1 (u ^ A)).trans (max_le (by simp) (by
          rw [map_pow, hu_val, ← WithZero.exp_nsmul, nsmul_eq_mul, ← WithZero.exp_zero, WithZero.exp_le_exp]
          omega))
      have hα_fact : α = u ^ A * ∑ t ∈ Finset.range B, z ^ t := by
        have hg := geom_sum_mul_neg (1 - u ^ A) B
        rw [show (1 - (1 - u ^ A) : M) = u ^ A from by ring] at hg
        dsimp only [α, δ, z]; rw [← hg, mul_comm]
      have hsum_val' : R'.valuation (∑ t ∈ Finset.range B, z ^ t) ≤ 1 :=
        place_valuation_sum_le R' (Finset.range B) _ fun t _ ↦ by rw [map_pow]; exact pow_le_one' hz_val' t
      have hw_val' : R'.valuation w ≤ WithZero.exp (A : ℤ) := by
        rcases eq_or_ne w 0 with rfl | hw0
        · simp
        · refine valuation_le_exp_of_neg_le_ord R' hw0 ?_
          have hsup := Finset.le_sup (f := fun R' ↦ (-R'.ord w).toNat) hR'S
          have h1 := Int.self_le_toNat (-R'.ord w)
          dsimp only [A]; omega
      rw [hα_fact, mul_assoc, Valuation.map_mul, map_pow, hu_val, Valuation.map_mul,
        ← WithZero.exp_nsmul, nsmul_eq_mul]
      calc WithZero.exp ((A : ℤ) * (-1)) * (R'.valuation (∑ t ∈ Finset.range B, z ^ t) * R'.valuation w)
          ≤ WithZero.exp (-(A : ℤ)) * (1 * WithZero.exp (A : ℤ)) := by
            gcongr; rw [WithZero.exp_le_exp]; omega
        _ = 1 := by rw [one_mul, ← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero]
  have h1 := hfiber (α * w) hαw_fib k
  have h2 : R.valuation (hasseDerivFF L M hx_M k (δ * w)) ≤ 1 := by
    rw [hasseDerivFF_mul]
    refine place_valuation_sum_le R _ _ fun ab hab ↦ ?_
    have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
    have hδ_coeff : hasseDerivFF L M hx_M ab.1 δ =
        PowerSeries.coeff ab.1 ((hasseShift L M hx_M z) ^ B) := by
      dsimp only [hasseDerivFF, δ]; rw [map_pow]
    rw [Valuation.map_mul, hδ_coeff]
    refine (mul_le_mul' (hFz_pow B ab.1 (by omega)) (hMw_bd ab.2 (by omega))).trans ?_
    rw [← WithZero.exp_add, ← WithZero.exp_zero, WithZero.exp_le_exp]
    have hle : (ab.1 : ℤ) * (M_z + 1 : ℤ) ≤ (k : ℤ) * (M_z + 1 : ℤ) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : ab.1 ≤ k)) (by positivity)
    dsimp only [B]; push_cast; omega
  rw [show w = α * w + δ * w from by dsimp only [α]; ring, hasseDerivFF_add]
  exact (R.valuation.map_add _ _).trans (max_le h1 (h2.trans
    (by rw [← WithZero.exp_zero, WithZero.exp_le_exp]; exact mul_nonneg (by positivity) (by positivity))))

private theorem hasseDerivFF_eq_of_eq {K E : Type*} [Field K] [Field E] [Algebra K E]
    {x₁ x₂ : E} (hx₁ : Transcendental K x₁) (hx₂ : Transcendental K x₂)
    [hfin₁ : FiniteDimensional K⟮x₁⟯ E] [hfin₂ : FiniteDimensional K⟮x₂⟯ E]
    [hsep₁ : Algebra.IsSeparable K⟮x₁⟯ E] [hsep₂ : Algebra.IsSeparable K⟮x₂⟯ E]
    (h : x₁ = x₂) (k : ℕ) (w : E) :
    hasseDerivFF K E hx₁ k w = hasseDerivFF K E hx₂ k w := by
  subst h
  have : hfin₁ = hfin₂ := Subsingleton.elim _ _
  have : hsep₁ = hsep₂ := Subsingleton.elim _ _
  subst_vars; rfl

/-- Shared Gram / Cramer / Leibniz fiber bound for local Hasse derivatives on integral elements
above a place `p_M` of `L⟮x_M⟯`. -/
private theorem fiber_hasseDerivFF_le
    (K₀ M₀ : Type*) [Field K₀] [Field M₀] [Algebra K₀ M₀]
    (x₀ : M₀) (hx₀ : Transcendental K₀ x₀)
    (d : UniformBaseData K₀ M₀ x₀ hx₀)
    (L M : Type*) [Field L] [Field M] [Algebra L M] [Algebra M₀ M]
    (hM_fun : TauCeti.IsFunctionField L M)
    {x_M : M} (hx_M : Transcendental L x_M) [FiniteDimensional L⟮x_M⟯ M] [Algebra.IsSeparable L⟮x_M⟯ M]
    (ιx : K₀⟮x₀⟯ →+* L⟮x_M⟯)
    (b_M : Module.Basis (Fin d.m) L⟮x_M⟯ M)
    (hb_M_eq : ∀ i : Fin d.m, b_M i = algebraMap M₀ M (d.y₁ ^ (i : ℕ)))
    (htr_M : ∀ u : M₀, Algebra.trace L⟮x_M⟯ M (algebraMap M₀ M u) = ιx (Algebra.trace K₀⟮x₀⟯ M₀ u))
    (R : TauCeti.Place L M) (p_M : TauCeti.Place L L⟮x_M⟯) :
    ∀ (K_y_fib K_Δ_fib K_y K_C₁ K_a K_B : ℕ),
      (∀ R' : TauCeti.Place L M, R'.restrict L L⟮x_M⟯ = p_M →
        R'.valuation (algebraMap M₀ M d.y₁) ≤ WithZero.exp (K_y_fib : ℤ)) →
      p_M.valuation (ιx d.Δ₁)⁻¹ ≤ WithZero.exp (K_Δ_fib : ℤ) →
      R.valuation (algebraMap M₀ M d.y₁) ≤ WithZero.exp (K_y : ℤ) →
      (∀ n : ℕ, 1 ≤ n →
        R.valuation (hasseDerivFF L M hx_M n (algebraMap M₀ M d.y₁)) ≤ WithZero.exp ((n : ℤ) * K_C₁)) →
      (∀ (a : ℕ) (w_fib : M) (i : Fin d.m),
        p_M.valuation (b_M.repr w_fib i) ≤
          WithZero.exp ((K_Δ_fib + 2 * K_y_fib * (d.m * d.m) + d.m * K_y_fib : ℕ) : ℤ) →
        R.valuation (hasseDerivFF L M hx_M a (b_M.repr w_fib i : M)) ≤
          WithZero.exp ((a : ℤ) * K_a + K_B)) →
      ∀ w_fib : M,
        (∀ R' : TauCeti.Place L M, R'.restrict L L⟮x_M⟯ = p_M → R'.valuation w_fib ≤ 1) →
        ∀ k : ℕ, 1 ≤ k →
          R.valuation (hasseDerivFF L M hx_M k w_fib) ≤
            WithZero.exp ((k : ℤ) * (K_C₁ + K_a) + (K_B + d.m * K_y : ℕ)) := by
  classical
  let y₁_M : M := algebraMap M₀ M d.y₁
  intro K_y_fib K_Δ_fib K_y K_C₁ K_a K_B hy_fib hΔ_fib hy_R hy_deriv ha_deriv w_fib hw_fib k hk_pos
  let a : Fin d.m → L⟮x_M⟯ := fun i ↦ b_M.repr w_fib i
  let G : Matrix (Fin d.m) (Fin d.m) L⟮x_M⟯ := Algebra.traceMatrix L⟮x_M⟯ b_M
  let vec : Fin d.m → L⟮x_M⟯ := fun j ↦ Algebra.trace L⟮x_M⟯ M (w_fib * b_M j)
  have hG_vec : Matrix.mulVec G.transpose a = vec := funext fun j ↦ by
    rw [Matrix.mulVec, dotProduct]
    calc ∑ i : Fin d.m, G.transpose j i * a i
        = ∑ i : Fin d.m, a i * Algebra.trace L⟮x_M⟯ M (b_M i * b_M j) :=
          Finset.sum_congr rfl fun i _ ↦ by
            dsimp only [G]
            rw [Matrix.transpose_apply, Algebra.traceMatrix_apply, Algebra.traceForm_apply, mul_comm]
      _ = Algebra.trace L⟮x_M⟯ M (∑ i : Fin d.m, (a i : M) * (b_M i * b_M j)) := by
          rw [map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [← smul_eq_mul, ← map_smul]; rfl
      _ = Algebra.trace L⟮x_M⟯ M ((∑ i : Fin d.m, a i • b_M i) * b_M j) := by
          congr 1; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [← mul_assoc]; rfl
      _ = vec j := by rw [b_M.sum_repr w_fib]
  have hdet_eq : G.det = ιx d.Δ₁ := by
    rw [← Algebra.discr_def L⟮x_M⟯ b_M, d.hΔ₁_def]
    change (Algebra.traceMatrix L⟮x_M⟯ b_M).det = ιx (Algebra.discr K₀⟮x₀⟯ d.b₁)
    rw [Algebra.discr_def K₀⟮x₀⟯ d.b₁, show Algebra.traceMatrix L⟮x_M⟯ b_M =
        ιx.mapMatrix (Algebra.traceMatrix K₀⟮x₀⟯ d.b₁) from Matrix.ext fun i j ↦ by
      rw [RingHom.mapMatrix_apply, Matrix.map_apply, Algebra.traceMatrix_apply,
        Algebra.traceMatrix_apply, Algebra.traceForm_apply, Algebra.traceForm_apply,
        hb_M_eq i, hb_M_eq j, ← d.hb₁_eq i, ← d.hb₁_eq j, ← map_mul, ← htr_M], ← RingHom.map_det]
  have hmul_adj : (ιx d.Δ₁) • a = Matrix.mulVec G.transpose.adjugate vec := by
    rw [← hdet_eq, ← Matrix.det_transpose G, ← hG_vec, Matrix.mulVec_mulVec,
      Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hy_pow_val : ∀ (R' : TauCeti.Place L M) (n N : ℕ), R'.restrict L L⟮x_M⟯ = p_M → n ≤ N →
      R'.valuation (y₁_M ^ n) ≤ WithZero.exp ((N * K_y_fib : ℕ) : ℤ) := fun R' n N hR' hnN ↦ by
    rw [map_pow]
    calc (R'.valuation y₁_M) ^ n ≤ (WithZero.exp (K_y_fib : ℤ)) ^ n := pow_le_pow_left' (hy_fib R' hR') n
      _ = WithZero.exp ((n * K_y_fib : ℕ) : ℤ) := by rw [← WithZero.exp_nsmul, nsmul_eq_mul, Int.natCast_mul]
      _ ≤ WithZero.exp ((N * K_y_fib : ℕ) : ℤ) :=
          WithZero.exp_le_exp.mpr (by exact_mod_cast Nat.mul_le_mul_right K_y_fib hnN)
  have htrace_val_le : ∀ {z : M} {N : ℕ},
      (∀ R' : TauCeti.Place L M, R'.restrict L L⟮x_M⟯ = p_M → R'.valuation z ≤ WithZero.exp (N : ℤ)) →
      p_M.valuation (Algebra.trace L⟮x_M⟯ M z) ≤ WithZero.exp (N : ℤ) := fun {z N} hz ↦
    TauCeti.Place.valuation_trace_le_exp (k := L) (k' := L) (F := L⟮x_M⟯) (F' := M)
      hM_fun p_M (N : ℤ) fun R' hR' ↦ (hz R' hR').trans (WithZero.exp_le_exp.mpr (by
        have := TauCeti.Place.ramificationIdx_pos L⟮x_M⟯ R'
        have : (0 : ℤ) ≤ TauCeti.Place.differentExponent L L⟮x_M⟯ R' := Nat.cast_nonneg _
        nlinarith [show (0 : ℤ) ≤ N from Nat.cast_nonneg _]))
  have hvec_bd : ∀ j : Fin d.m, p_M.valuation (vec j) ≤ WithZero.exp ((d.m * K_y_fib : ℕ) : ℤ) :=
    fun j ↦ htrace_val_le fun R' hR' ↦ by
      rw [Valuation.map_mul, hb_M_eq j, map_pow]
      exact (mul_le_mul' (hw_fib R' hR') (hy_pow_val R' j d.m hR' j.isLt.le)).trans
        (by rw [one_mul, Int.natCast_mul])
  have hG_bd : ∀ i l : Fin d.m,
      p_M.valuation (G i l) ≤ WithZero.exp ((2 * d.m * K_y_fib : ℕ) : ℤ) := fun i l ↦
    htrace_val_le fun R' hR' ↦ by
      change R'.valuation (b_M i * b_M l) ≤ _
      rw [hb_M_eq i, hb_M_eq l, ← map_mul, ← pow_add, map_pow]
      exact hy_pow_val R' (i + l) (2 * d.m) hR' (by have := i.isLt; have := l.isLt; omega)
  have hadj_bd : ∀ i j : Fin d.m,
      p_M.valuation (G.transpose.adjugate i j) ≤ WithZero.exp ((2 * K_y_fib * (d.m * d.m) : ℕ) : ℤ) := by
    intro i j
    rw [Matrix.adjugate_apply, Matrix.det_apply']
    refine place_valuation_sum_le p_M Finset.univ _ fun σ _ ↦ ?_
    rw [Valuation.map_mul]
    have hsign : p_M.valuation ((Equiv.Perm.sign σ : ℤ) : L⟮x_M⟯) ≤ 1 := by
      rw [show ((Equiv.Perm.sign σ : ℤ) : L⟮x_M⟯) = algebraMap L L⟮x_M⟯ ((Equiv.Perm.sign σ : ℤ) : L) by simp]
      exact p_M.mem_integers_iff.mp (p_M.algebraMap_mem_integers _)
    let t₀ : Fin d.m := σ⁻¹ j
    have ht₀ : p_M.valuation ((G.transpose.updateRow j (Pi.single i 1)) (σ t₀) t₀) ≤ 1 := by
      change p_M.valuation ((G.transpose.updateRow j (Pi.single i 1)) (σ (σ.symm j)) t₀) ≤ 1
      rw [σ.apply_symm_apply j, Matrix.updateRow_self]
      by_cases hti : t₀ = i <;> simp [hti]
    have hrest : p_M.valuation (∏ t ∈ Finset.univ.erase t₀,
        (G.transpose.updateRow j (Pi.single i 1)) (σ t) t) ≤
        WithZero.exp ((2 * K_y_fib * (d.m * d.m) : ℕ) : ℤ) := by
      rw [map_prod]
      calc ∏ t ∈ Finset.univ.erase t₀,
            p_M.valuation ((G.transpose.updateRow j (Pi.single i 1)) (σ t) t)
          ≤ ∏ _t ∈ Finset.univ.erase t₀, WithZero.exp ((2 * d.m * K_y_fib : ℕ) : ℤ) :=
            Finset.prod_le_prod fun t ht ↦ by
              have hne : σ t ≠ j := fun heq ↦ (Finset.mem_erase.mp ht).1 (by rw [← σ.symm_apply_apply t, heq]; rfl)
              rw [Matrix.updateRow_ne hne, Matrix.transpose_apply]; exact hG_bd t (σ t)
        _ = WithZero.exp (((d.m - 1) * (2 * d.m * K_y_fib) : ℕ) : ℤ) := by
            rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ t₀), Finset.card_univ,
              Fintype.card_fin, ← WithZero.exp_nsmul, nsmul_eq_mul]; push_cast; rfl
        _ ≤ WithZero.exp ((2 * K_y_fib * (d.m * d.m) : ℕ) : ℤ) := by
            rw [WithZero.exp_le_exp]
            exact_mod_cast (show (d.m - 1) * (2 * d.m * K_y_fib) ≤ 2 * K_y_fib * (d.m * d.m) from by
              rw [show 2 * K_y_fib * (d.m * d.m) = d.m * (2 * d.m * K_y_fib) by ring]
              exact Nat.mul_le_mul_right _ (Nat.sub_le d.m 1))
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ t₀), Valuation.map_mul]
    exact (mul_le_mul' hsign ((mul_le_mul' ht₀ hrest).trans_eq (one_mul _))).trans_eq (one_mul _)
  have ha_bd : ∀ i : Fin d.m, p_M.valuation (a i) ≤
      WithZero.exp ((K_Δ_fib + 2 * K_y_fib * (d.m * d.m) + d.m * K_y_fib : ℕ) : ℤ) := fun i ↦ by
    have hi_eq := congrFun hmul_adj i
    rw [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct] at hi_eq
    have hΔ_ne : ιx d.Δ₁ ≠ 0 := by simpa [map_eq_zero] using d.hΔ₁_ne
    have ha_eq : a i = (ιx d.Δ₁)⁻¹ * ∑ j : Fin d.m, G.transpose.adjugate i j * vec j := by
      rw [← hi_eq, ← mul_assoc, inv_mul_cancel₀ hΔ_ne, one_mul]
    rw [ha_eq, Valuation.map_mul]
    refine (mul_le_mul' hΔ_fib (place_valuation_sum_le p_M Finset.univ _ fun j _ ↦ by
      rw [Valuation.map_mul]
      exact (mul_le_mul' (hadj_bd i j) (hvec_bd j)).trans (by rw [← WithZero.exp_add]))).trans ?_
    rw [← WithZero.exp_add]; push_cast; ring_nf; exact le_rfl
  have hy_pow_bd : ∀ (n b : ℕ),
      R.valuation (PowerSeries.coeff b ((hasseShift L M hx_M y₁_M) ^ n)) ≤
        WithZero.exp ((b : ℤ) * K_C₁ + (n : ℤ) * K_y) := fun n ↦ by
    induction n with
    | zero =>
        intro b
        rcases b with _ | b' <;> simp
    | succ n ih =>
        intro b
        rw [pow_succ, PowerSeries.coeff_mul]
        refine place_valuation_sum_le R _ _ fun cd hcd ↦ ?_
        have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hcd
        have hd : R.valuation (PowerSeries.coeff cd.2 (hasseShift L M hx_M y₁_M)) ≤
            WithZero.exp ((cd.2 : ℤ) * K_C₁ + K_y) := by
          rcases Nat.eq_zero_or_pos cd.2 with h0 | hd_pos
          · rw [h0, PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_hasseShift]
            simpa using hy_R
          · exact (hy_deriv cd.2 hd_pos).trans (WithZero.exp_le_exp.mpr (by omega))
        rw [Valuation.map_mul]
        refine (mul_le_mul' (ih cd.1) hd).trans ?_
        rw [← WithZero.exp_add, WithZero.exp_le_exp]; push_cast; nlinarith
  have hw_eq : w_fib = ∑ i : Fin d.m, (a i : M) * b_M i := by
    conv_lhs => rw [← b_M.sum_repr w_fib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Algebra.smul_def]; rfl
  have hsum_deriv : hasseDerivFF L M hx_M k (∑ i : Fin d.m, (a i : M) * b_M i) =
      ∑ i : Fin d.m, hasseDerivFF L M hx_M k ((a i : M) * b_M i) := by
    dsimp only [hasseDerivFF]; rw [map_sum, map_sum]
  rw [hw_eq, hsum_deriv]
  refine place_valuation_sum_le R Finset.univ _ fun i _ ↦ ?_
  rw [hasseDerivFF_mul]
  refine place_valuation_sum_le R _ _ fun ab hab ↦ ?_
  have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
  have h2 : R.valuation (hasseDerivFF L M hx_M ab.2 (b_M i)) ≤
      WithZero.exp ((ab.2 : ℤ) * K_C₁ + (d.m : ℤ) * K_y) := by
    rw [hb_M_eq i, map_pow]
    have hcoeff : hasseDerivFF L M hx_M ab.2 (y₁_M ^ (i : ℕ)) =
        PowerSeries.coeff ab.2 ((hasseShift L M hx_M y₁_M) ^ (i : ℕ)) := by
      dsimp only [hasseDerivFF]; rw [map_pow]
    rw [hcoeff]
    exact (hy_pow_bd (i : ℕ) ab.2).trans (WithZero.exp_le_exp.mpr
      (by nlinarith [show (i : ℤ) ≤ d.m by exact_mod_cast i.isLt.le, show (0 : ℤ) ≤ K_y from Nat.cast_nonneg _]))
  rw [Valuation.map_mul]
  refine (mul_le_mul' (ha_deriv ab.1 w_fib i (ha_bd i)) h2).trans ?_
  rw [← WithZero.exp_add, WithZero.exp_le_exp]
  have : (ab.1 : ℤ) * K_a + (ab.2 : ℤ) * K_C₁ ≤ (k : ℤ) * (K_C₁ + K_a) := by
    have : (ab.1 : ℤ) ≤ k := by omega
    have : (ab.2 : ℤ) ≤ k := by omega
    nlinarith [show (0 : ℤ) ≤ K_C₁ from Nat.cast_nonneg _, show (0 : ℤ) ≤ K_a from Nat.cast_nonneg _]
  push_cast; linarith

/-- Arbitrary-pole Hasse-derivative bound from the integral bound via the `S_bd` power series subring. -/
private theorem arbitrary_pole_hasseDerivFF_le
    {K E : Type*} [Field K] [Field E] [Algebra K E]
    {x : E} (hx : Transcendental K x) [FiniteDimensional K⟮x⟯ E] [Algebra.IsSeparable K⟮x⟯ E]
    (P : TauCeti.Place K E) (C_loc : ℕ)
    (hstmt1 : ∀ w : E, w ∈ P.integers → ∀ k : ℕ,
      P.valuation (hasseDerivFF K E hx k w) ≤ WithZero.exp ((k : ℤ) * C_loc)) :
    ∀ (v : E) (b : ℤ), P.valuation v ≤ WithZero.exp b → ∀ k : ℕ,
      P.valuation (hasseDerivFF K E hx k v) ≤ WithZero.exp (b + (k : ℤ) * (C_loc + 1 : ℤ)) := by
  classical
  let C' : ℤ := C_loc + 1
  let S_bd : Subring (PowerSeries E) :=
    { carrier := {f : PowerSeries E | ∀ n : ℕ, P.valuation (PowerSeries.coeff n f) ≤
        WithZero.exp ((n : ℤ) * C')}
      mul_mem' := fun {f g} hf hg n ↦ by
        rw [PowerSeries.coeff_mul]
        refine place_valuation_sum_le P _ _ fun ab hab ↦ ?_
        have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
        rw [Valuation.map_mul]
        refine (mul_le_mul' (hf ab.1) (hg ab.2)).trans ?_
        rw [← WithZero.exp_add, ← add_mul, show (ab.1 : ℤ) + ab.2 = n by exact_mod_cast hsum]
      one_mem' := fun n ↦ by rcases n with _ | n' <;> simp
      add_mem' := fun hf hg n ↦ by rw [map_add]; exact (P.valuation.map_add _ _).trans (max_le (hf n) (hg n))
      zero_mem' := fun _ ↦ by simp
      neg_mem' := fun hf n ↦ by rw [map_neg, Valuation.map_neg]; exact hf n }
  have hshift_S : ∀ w : E, w ∈ P.integers → hasseShift K E hx w ∈ S_bd := fun w hw n ↦
    (hstmt1 w hw n).trans (WithZero.exp_le_exp.mpr (by nlinarith [show (0 : ℤ) ≤ n from Nat.cast_nonneg _]))
  obtain ⟨π, hπ⟩ := P.exists_isUniformizer
  have hπ_ne : π ≠ 0 := hπ.ne_zero
  have hπ_val : P.valuation π = WithZero.exp (-1 : ℤ) := by
    rw [P.valuation_eq_exp_neg_ord hπ_ne, P.isUniformizer_iff_ord_eq_one.mp hπ]
  have hπ_int : π ∈ P.integers := P.mem_integers_iff_ord_nonneg.mpr
    (by rw [P.isUniformizer_iff_ord_eq_one.mp hπ]; omega)
  let u_π : PowerSeries E := PowerSeries.C π⁻¹ * hasseShift K E hx π
  have hu_S : u_π ∈ S_bd := fun n ↦ by
    rw [PowerSeries.coeff_C_mul, Valuation.map_mul, Valuation.map_inv, hπ_val, ← WithZero.exp_neg, neg_neg]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_hasseShift, hπ_val, ← WithZero.exp_add]; simp
    · exact (mul_le_mul_of_nonneg_left (hstmt1 π hπ_int n) zero_le).trans
        (by rw [← WithZero.exp_add, WithZero.exp_le_exp]; dsimp [C']; nlinarith [show (1 : ℤ) ≤ n by exact_mod_cast hn])
  have hu_c0 : PowerSeries.constantCoeff u_π = 1 := by
    simp [u_π, constantCoeff_hasseShift, inv_mul_cancel₀ hπ_ne]
  let u_unit : (PowerSeries E)ˣ :=
    (PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [hu_c0]; exact isUnit_one)).unit
  let v_π : PowerSeries E := (u_unit⁻¹ : (PowerSeries E)ˣ)
  have huv_eq : u_π * v_π = 1 := Units.mul_inv u_unit
  have hv_S : v_π ∈ S_bd := fun n ↦ by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · have h0 := congrArg (PowerSeries.coeff 0) huv_eq
          rw [PowerSeries.coeff_mul, Finset.HasAntidiagonal.antidiagonal_zero, Finset.sum_singleton,
            PowerSeries.coeff_zero_eq_constantCoeff, hu_c0, one_mul, PowerSeries.constantCoeff_one,
            ← PowerSeries.coeff_zero_eq_constantCoeff] at h0
          change P.valuation (PowerSeries.coeff 0 v_π) ≤ WithZero.exp ((0 : ℤ) * C')
          rw [h0, zero_mul, WithZero.exp_zero, Valuation.map_one]
        · have hn_eq := congrArg (PowerSeries.coeff n) huv_eq
          simp only [PowerSeries.coeff_one, hn.ne', ↓reduceIte] at hn_eq
          rw [PowerSeries.coeff_mul, ← Finset.add_sum_erase _ _
            ((Finset.HasAntidiagonal.mem_antidiagonal (a := (0, n))).mpr (zero_add n)),
            PowerSeries.coeff_zero_eq_constantCoeff, hu_c0, one_mul] at hn_eq
          rw [eq_neg_of_add_eq_zero_left hn_eq, Valuation.map_neg]
          refine place_valuation_sum_le P _ _ fun ab hab ↦ ?_
          have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_of_mem_erase hab)
          rw [Valuation.map_mul]
          refine (mul_le_mul' (hu_S ab.1) (ih ab.2 (antidiagonal_erase_snd_lt hab))).trans ?_
          rw [← WithZero.exp_add, ← add_mul, show (ab.1 : ℤ) + ab.2 = n by exact_mod_cast hsum]
  have hshift_π : hasseShift K E hx π = PowerSeries.C π * u_π := by
    dsimp only [u_π]; rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hπ_ne, map_one, one_mul]
  have hshift_π_inv : hasseShift K E hx π⁻¹ = PowerSeries.C π⁻¹ * v_π := by
    have h1 : hasseShift K E hx π * hasseShift K E hx π⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hπ_ne, map_one]
    have hid : (PowerSeries.C π⁻¹ * v_π) * (PowerSeries.C π * u_π) = 1 := by
      calc (PowerSeries.C π⁻¹ * v_π) * (PowerSeries.C π * u_π)
          = (PowerSeries.C π⁻¹ * PowerSeries.C π) * (u_π * v_π) := by ring
        _ = PowerSeries.C (π⁻¹ * π) * 1 := by rw [← map_mul, huv_eq]
        _ = 1 := by rw [inv_mul_cancel₀ hπ_ne, map_one, mul_one]
    calc hasseShift K E hx π⁻¹
        = (PowerSeries.C π⁻¹ * v_π) * (PowerSeries.C π * u_π) * hasseShift K E hx π⁻¹ := by rw [hid, one_mul]
      _ = (PowerSeries.C π⁻¹ * v_π) * (hasseShift K E hx π * hasseShift K E hx π⁻¹) := by rw [hshift_π, mul_assoc]
      _ = PowerSeries.C π⁻¹ * v_π := by rw [h1, mul_one]
  intro v b hv k
  rcases le_or_gt 0 b with hb | hb
  · let m_b := b.toNat
    have hm_eq : (m_b : ℤ) = b := Int.toNat_of_nonneg hb
    let w : E := π ^ m_b * v
    have hw_int : w ∈ P.integers := by
      rw [P.mem_integers_iff, Valuation.map_mul, map_pow, hπ_val, ← WithZero.exp_nsmul, nsmul_eq_mul, hm_eq]
      exact (mul_le_mul' (WithZero.exp_le_exp.mpr (show b * -1 ≤ -b by linarith)) hv).trans
        (by rw [← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero])
    have hv_eq : v = (π⁻¹) ^ m_b * w := by
      dsimp only [w]; rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hπ_ne, one_pow, one_mul]
    have hprod_S := S_bd.mul_mem (S_bd.pow_mem hv_S m_b) (hshift_S w hw_int)
    change P.valuation (PowerSeries.coeff k (hasseShift K E hx v)) ≤ WithZero.exp (b + k * C')
    rw [hv_eq, map_mul, map_pow, hshift_π_inv, mul_pow, ← map_pow, mul_assoc, PowerSeries.coeff_C_mul,
      Valuation.map_mul, map_pow, Valuation.map_inv, hπ_val, ← WithZero.exp_neg, neg_neg,
      ← WithZero.exp_nsmul, nsmul_eq_mul, mul_one, hm_eq]
    exact (mul_le_mul_of_nonneg_left (hprod_S k) zero_le).trans (WithZero.exp_add _ _).symm.le
  · let m_b := (-b).toNat
    have hm_eq : (m_b : ℤ) = -b := Int.toNat_of_nonneg (by omega)
    let w : E := (π⁻¹) ^ m_b * v
    have hw_int : w ∈ P.integers := by
      rw [P.mem_integers_iff, Valuation.map_mul, map_pow, Valuation.map_inv, hπ_val,
        ← WithZero.exp_neg, neg_neg, ← WithZero.exp_nsmul, nsmul_eq_mul, mul_one, hm_eq]
      exact (mul_le_mul_of_nonneg_left hv zero_le).trans
        (by rw [← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero])
    have hv_eq : v = π ^ m_b * w := by
      dsimp only [w]; rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hπ_ne, one_pow, one_mul]
    have hprod_S := S_bd.mul_mem (S_bd.pow_mem hu_S m_b) (hshift_S w hw_int)
    change P.valuation (PowerSeries.coeff k (hasseShift K E hx v)) ≤ WithZero.exp (b + k * C')
    rw [hv_eq, map_mul, map_pow, hshift_π, mul_pow, ← map_pow, mul_assoc, PowerSeries.coeff_C_mul,
      Valuation.map_mul, map_pow, hπ_val, ← WithZero.exp_nsmul, nsmul_eq_mul, hm_eq,
      show -b * (-1) = b from by ring]
    exact (mul_le_mul_of_nonneg_left (hprod_S k) zero_le).trans (WithZero.exp_add _ _).symm.le

/-- At a finite place `p_M` of `L⟮x_M⟯`, the integral generator `y₁` has valuation `≤ 1` at
every extending place `R'` of `M`. -/
private theorem root_valuation_le_one_at_finite_place
    (K₀ M₀ : Type*) [Field K₀] [Field M₀] [Algebra K₀ M₀]
    (x₀ : M₀) (hx₀ : Transcendental K₀ x₀)
    (d : UniformBaseData K₀ M₀ x₀ hx₀)
    (L M : Type*) [Field L] [Field M] [Algebra K₀ L] [Algebra L M] [Algebra K₀ M] [Algebra M₀ M]
    [IsScalarTower K₀ L M] [IsScalarTower K₀ M₀ M]
    [FiniteDimensional L⟮algebraMap M₀ M x₀⟯ M]
    (p_M : TauCeti.Place L L⟮algebraMap M₀ M x₀⟯)
    (hpx : 0 ≤ p_M.ord ⟨algebraMap M₀ M x₀, IntermediateField.mem_adjoin_simple_self L _⟩) :
    ∀ R' : TauCeti.Place L M, R'.restrict L L⟮algebraMap M₀ M x₀⟯ = p_M →
      R'.valuation (algebraMap M₀ M d.y₁) ≤ 1 := by
  classical
  have _ : Algebra.IsIntegral L⟮algebraMap M₀ M x₀⟯ M := Algebra.IsIntegral.of_finite _ _
  let x_M : M := algebraMap M₀ M x₀
  let y₁_M : M := algebraMap M₀ M d.y₁
  intro R' hR'
  have hx_ord : 0 ≤ R'.ord x_M := R'.mem_integers_iff_ord_nonneg.mp (by
    change algebraMap L⟮x_M⟯ M ⟨x_M, IntermediateField.mem_adjoin_simple_self L x_M⟩ ∈ R'.integers
    rw [← TauCeti.Place.mem_integers_restrict_iff L L⟮x_M⟯ R', hR']
    exact p_M.mem_integers_iff_ord_nonneg.mpr hpx)
  have hc_R' : ∀ j : ℕ, R'.valuation (algebraMap M₀ M (Polynomial.aeval x₀ (d.c j))) ≤ 1 := fun j ↦ by
    change R'.valuation (IsScalarTower.toAlgHom K₀ M₀ M (Polynomial.aeval x₀ (d.c j))) ≤ 1
    rw [← (Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom K₀ M₀ M) x₀ (d.c j))]
    change R'.valuation (Polynomial.aeval x_M (d.c j)) ≤ 1
    rw [← Polynomial.aeval_map_algebraMap (A := L) (B := M) (p := d.c j) (x := x_M)]
    exact valuation_aeval_le_one_of_ord_nonneg R' hx_ord _
  by_contra! hgt
  have hy1_ne : y₁_M ≠ 0 := by rintro h0; simp [y₁_M, h0] at hgt
  have hord_neg : R'.ord y₁_M < 0 := by
    rw [R'.valuation_eq_exp_neg_ord hy1_ne, ← WithZero.exp_zero, WithZero.exp_lt_exp] at hgt; omega
  have heq0 := congrArg (algebraMap M₀ M) d.hy₁
  rw [map_add, map_sum, map_pow, map_zero] at heq0
  have hsum_lt : R'.valuation (∑ j ∈ Finset.range d.m,
      algebraMap M₀ M (Polynomial.aeval x₀ (d.c j) * d.y₁ ^ j)) < R'.valuation (y₁_M ^ d.m) :=
    place_valuation_sum_lt_of_forall_lt R' (Finset.range d.m) _
      (zero_lt_iff.mpr ((R'.valuation.ne_zero_iff).mpr (pow_ne_zero d.m hy1_ne))) fun j hj ↦ by
        rw [map_mul, Valuation.map_mul, map_pow, map_pow, map_pow, R'.valuation_eq_exp_neg_ord hy1_ne,
          ← WithZero.exp_nsmul, ← WithZero.exp_nsmul, nsmul_eq_mul, nsmul_eq_mul]
        calc R'.valuation (algebraMap M₀ M (Polynomial.aeval x₀ (d.c j))) *
              WithZero.exp ((j : ℤ) * -R'.ord y₁_M)
            ≤ 1 * WithZero.exp ((j : ℤ) * -R'.ord y₁_M) := mul_le_mul_of_nonneg_right (hc_R' j) zero_le
          _ < WithZero.exp ((d.m : ℤ) * -R'.ord y₁_M) := by
              rw [one_mul, WithZero.exp_lt_exp]
              nlinarith [show (j : ℤ) < d.m by exact_mod_cast Finset.mem_range.mp hj]
  rw [eq_neg_of_add_eq_zero_left heq0, Valuation.map_neg] at hsum_lt
  exact lt_irrefl _ hsum_lt

/-- Lift a nonnegative exponent valuation bound from `L⟮x_M⟯` at `R.restrict` to `M` at `R`. -/
private theorem adjoin_to_R_valuation_le
    (L M : Type*) [Field L] [Field M] [Algebra L M]
    {x_M : M} [FiniteDimensional L⟮x_M⟯ M]
    (R : TauCeti.Place L M) (m : ℕ) (hM_deg : Module.finrank L⟮x_M⟯ M = m)
    (g : L⟮x_M⟯) (B : ℕ)
    (hg_bd : (R.restrict L L⟮x_M⟯).valuation g ≤ WithZero.exp (B : ℤ)) :
    R.valuation (g : M) ≤ WithZero.exp ((m * B : ℕ) : ℤ) := by
  have _ : Algebra.IsIntegral L⟮x_M⟯ M := Algebra.IsIntegral.of_finite _ _
  let p_M := R.restrict L L⟮x_M⟯
  rcases eq_or_ne g 0 with rfl | hg0
  · simp
  · refine valuation_le_exp_of_neg_le_ord R (by simpa using hg0) ?_
    change -((m * B : ℕ) : ℤ) ≤ R.ord (algebraMap L⟮x_M⟯ M g)
    rw [R.ord_algebraMap_restrict L L⟮x_M⟯]
    have h1 := mul_le_mul_of_nonneg_left (neg_le_ord_of_valuation_le_exp p_M hg0 hg_bd)
      (Nat.cast_nonneg (TauCeti.Place.ramificationIdx L⟮x_M⟯ R))
    have hram : (TauCeti.Place.ramificationIdx L⟮x_M⟯ R : ℤ) ≤ m := by
      have := TauCeti.Place.ramificationIdx_le_finrank L⟮x_M⟯ R; omega
    have hmul := mul_le_mul_of_nonneg_right hram (Nat.cast_nonneg B)
    push_cast at hmul ⊢; nlinarith

/-- Bound for derivatives of `a_val : L⟮x_M⟯` transferred to `R` at finite places. -/
private theorem adjoin_hasseDerivFF_R_le
    (L M : Type*) [Field L] [Field M] [Algebra L M]
    {x_M : M} (hx_M : Transcendental L x_M) [FiniteDimensional L⟮x_M⟯ M]
    [Algebra.IsSeparable L⟮x_M⟯ M]
    (R : TauCeti.Place L M) (m : ℕ) (hM_deg : Module.finrank L⟮x_M⟯ M = m)
    (K_b : ℕ) (a_val : L⟮x_M⟯) (a_nat : ℕ)
    (hpx : 0 ≤ (R.restrict L L⟮x_M⟯).ord ⟨x_M, IntermediateField.mem_adjoin_simple_self L x_M⟩)
    (ha_bd : (R.restrict L L⟮x_M⟯).valuation a_val ≤ WithZero.exp (K_b : ℤ)) :
    R.valuation (hasseDerivFF L M hx_M a_nat (a_val : M)) ≤
      WithZero.exp ((a_nat : ℤ) * (m * K_b) + (m * K_b : ℕ)) := by
  obtain ⟨g, hg_eq, hg_bd⟩ :=
    adjoin_hasseDerivFF_valuation_of_ord_nonneg hx_M (R.restrict L L⟮x_M⟯) hpx a_val ha_bd a_nat
  rw [← hg_eq]
  refine (adjoin_to_R_valuation_le L M R m hM_deg g ((a_nat + 1) * K_b)
    (by simpa [Int.natCast_mul] using hg_bd)).trans (WithZero.exp_le_exp.mpr ?_)
  push_cast; ring_nf; exact le_rfl

private lemma ramificationIdx_adjoin_eq_one_of_eq
    (K L E M : Type*) [Field K] [Field L] [Field E] [Field M]
    [Algebra K L] [Algebra K E] [Algebra E M] [Algebra K M] [Algebra L M]
    [IsScalarTower K L M] [IsScalarTower K E M]
    [FiniteDimensional K L] [Algebra.IsSeparable K L] [FiniteDimensional E M]
    (x : E) (x_M : M) (hx_eq : algebraMap E M x = x_M)
    [FiniteDimensional K⟮x⟯ E] [FiniteDimensional L⟮x_M⟯ M]
    (hex_Kx : IsIntegrallyClosedIn K K⟮x⟯)
    (P : TauCeti.Place K E) (R : TauCeti.Place L M)
    (hRP : R.restrict K E = P) (hM_ram_E : TauCeti.Place.ramificationIdx E R = 1)
    (hram_L_xM : TauCeti.Place.ramificationIdx L⟮x_M⟯ R = 1) :
    TauCeti.Place.ramificationIdx K⟮x⟯ P = 1 := by
  have _ : Algebra.IsIntegral E M := Algebra.IsIntegral.of_finite E M
  have _ : Algebra.IsIntegral L⟮x_M⟯ M := Algebra.IsIntegral.of_finite L⟮x_M⟯ M
  let _ : Algebra K⟮x⟯ M :=
    { toSMul := inferInstance
      algebraMap := (algebraMap E M).comp K⟮x⟯.val.toRingHom
      commutes' := fun _ _ ↦ mul_comm _ _
      smul_def' := fun z m ↦ Algebra.smul_def (z : E) m }
  have _ : IsScalarTower K⟮x⟯ E M := ⟨fun z y m ↦ smul_assoc (z : E) y m⟩
  have _ : IsScalarTower K K⟮x⟯ M := ⟨fun c z m ↦ smul_assoc c (z : E) m⟩
  have _ : FiniteDimensional K⟮x⟯ M := Module.Finite.trans (R := K⟮x⟯) E M
  have _ : Algebra.IsIntegral K⟮x⟯ M := Algebra.IsIntegral.of_finite K⟮x⟯ M
  have ht1 := TauCeti.Place.ramificationIdx_restrict_mul (k₁ := K) (F₀ := K⟮x⟯) (F₁ := E) R
  rw [hRP, hM_ram_E, one_mul] at ht1
  rw [← ht1]
  obtain ⟨ι_Kx, hι_Kx⟩ : ∃ ι : K⟮x⟯ →ₐ[K] L⟮x_M⟯,
      ∀ z : K⟮x⟯, ((ι z : L⟮x_M⟯) : M) = algebraMap E M z.1 :=
    ⟨((IntermediateField.equivOfEq (by rw [hx_eq])).toAlgHom.restrictScalars K).comp
        (adjoinSimpleAlgHom x), fun _ ↦ rfl⟩
  let _ : Algebra K⟮x⟯ L⟮x_M⟯ := ι_Kx.toAlgebra
  have _ : IsScalarTower K K⟮x⟯ L⟮x_M⟯ := .of_algebraMap_eq fun c ↦ (ι_Kx.commutes c).symm
  let p_M : TauCeti.Place L L⟮x_M⟯ := R.restrict L L⟮x_M⟯
  have hp_ram_Kx := adjoin_ramificationIdx_eq_one K L K⟮x⟯ M x_M
    ⟨⟨x, IntermediateField.mem_adjoin_simple_self K x⟩,
      by rw [RingHom.algebraMap_toAlgebra]; exact (hι_Kx _).trans hx_eq⟩ hex_Kx p_M
  rw [TauCeti.Place.ramificationIdx_def] at hp_ram_Kx ⊢
  have hmul : Valuation.ordIndex (R.valuation.comap (algebraMap K⟮x⟯ M)) =
      1 * Valuation.ordIndex (p_M.valuation.comap (algebraMap K⟮x⟯ L⟮x_M⟯)) := by
    refine Valuation.ordIndex_eq_mul_of_forall_ord_eq _ _ (e := 1) fun z ↦ ?_
    rw [Valuation.ord_comap, Valuation.ord_comap, TauCeti.Place.ord_valuation,
      TauCeti.Place.ord_valuation,
      show algebraMap K⟮x⟯ M z = algebraMap L⟮x_M⟯ M (ι_Kx z) from (hι_Kx z).symm,
      R.ord_algebraMap_restrict L L⟮x_M⟯, hram_L_xM, Nat.cast_one, one_mul]
    dsimp only [p_M]; rw [RingHom.algebraMap_toAlgebra, one_mul]; rfl
  rw [hmul, one_mul, hp_ram_Kx]

/-- Bound on `p₀.valuation u⁻¹` at a finite place `p₀` from `u * d_p(x₀) = n_p(x₀)`. -/
private theorem uniform_hasseDerivFF_inv_val_le
    (K₀ M₀ : Type*) [Field K₀] [Field M₀] [Algebra K₀ M₀]
    (x₀ : M₀) (hx₀ : Transcendental K₀ x₀)
    (p₀ : TauCeti.Place K₀ K₀⟮x₀⟯)
    (u : K₀⟮x₀⟯) (n_p d_p : K₀[X])
    (hn_p : n_p ≠ 0) (hd_p : d_p ≠ 0)
    (hu_eq : (u : M₀) * Polynomial.aeval x₀ d_p = Polynomial.aeval x₀ n_p)
    (hp₀_fin : 0 ≤ p₀.ord ⟨x₀, IntermediateField.mem_adjoin_simple_self K₀ x₀⟩) :
    p₀.valuation u⁻¹ ≤ WithZero.exp (n_p.natDegree : ℤ) := by
  let e₀ := RatFunc.algEquivOfTranscendental x₀ hx₀
  let n_ad : K₀⟮x₀⟯ := e₀ (algebraMap K₀[X] (RatFunc K₀) n_p)
  let d_ad : K₀⟮x₀⟯ := e₀ (algebraMap K₀[X] (RatFunc K₀) d_p)
  have hnd_coe : (u : M₀) * (d_ad : M₀) = (n_ad : M₀) := by
    rw [ratFuncAlgEquiv_algebraMap hx₀, ratFuncAlgEquiv_algebraMap hx₀, hu_eq]
  have hnd_eq : u * d_ad = n_ad := Subtype.ext hnd_coe
  have hn_ne : n_ad ≠ 0 := by
    simp [n_ad, RatFunc.algebraMap_ne_zero hn_p]
  have hd_ne : d_ad ≠ 0 := by
    simp [d_ad, RatFunc.algebraMap_ne_zero hd_p]
  have hd_ad_eq : d_ad =
      Polynomial.aeval ⟨x₀, IntermediateField.mem_adjoin_simple_self K₀ x₀⟩ d_p := by
    refine Subtype.ext ?_
    have hsub := Polynomial.aeval_algHom_apply
      (K₀⟮x₀⟯.val.restrictScalars K₀)
      ⟨x₀, IntermediateField.mem_adjoin_simple_self K₀ x₀⟩ d_p
    dsimp only [d_ad]
    rw [ratFuncAlgEquiv_algebraMap hx₀]
    exact hsub
  have hd_val : p₀.valuation d_ad ≤ 1 := by
    rw [hd_ad_eq]
    exact valuation_aeval_le_one_of_ord_nonneg p₀ hp₀_fin d_p
  have hn_ord : p₀.ord n_ad ≤ (n_p.natDegree : ℤ) := by
    simpa [TauCeti.Place.ord_map, n_ad] using
      ratFunc_ord_algebraMap_le_natDegree (p := p₀.map e₀.symm) hn_p
  have hn_inv : p₀.valuation n_ad⁻¹ ≤ WithZero.exp (n_p.natDegree : ℤ) := by
    rw [Valuation.map_inv, p₀.valuation_eq_exp_neg_ord hn_ne]
    rw [← WithZero.exp_neg, neg_neg, WithZero.exp_le_exp]
    exact hn_ord
  have hu_inv : u⁻¹ = d_ad * n_ad⁻¹ := by
    rw [← hnd_eq, mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ hd_ne, one_mul]
  rw [hu_inv, Valuation.map_mul]
  exact (mul_le_mul' hd_val hn_inv).trans (by simp)

/-- General `C_loc` fiber Hasse-derivative valuation bound, splitting finite and infinite `p_M`. -/
private theorem uniform_hasseDerivFF_general_bound
    (K₀ M₀ : Type*) [Field K₀] [Field M₀] [Algebra K₀ M₀]
    (x₀ : M₀) (hx₀ : Transcendental K₀ x₀)
    (d : UniformBaseData K₀ M₀ x₀ hx₀)
    (L M : Type*) [Field L] [Field M]
    [Algebra K₀ L] [Algebra K₀ M] [Algebra L M] [Algebra M₀ M]
    [IsScalarTower K₀ L M]
    (hx_M : Transcendental L (algebraMap M₀ M x₀))
    [FiniteDimensional L⟮algebraMap M₀ M x₀⟯ M]
    [Algebra.IsSeparable L⟮algebraMap M₀ M x₀⟯ M]
    (ιx : K₀⟮x₀⟯ →ₐ[K₀] L⟮algebraMap M₀ M x₀⟯)
    (hιx_val : ∀ z : K₀⟮x₀⟯,
      ((ιx z : L⟮algebraMap M₀ M x₀⟯) : M) = algebraMap M₀ M z.1)
    (b_M : Module.Basis (Fin d.m) L⟮algebraMap M₀ M x₀⟯ M)
    (hM_deg : Module.finrank L⟮algebraMap M₀ M x₀⟯ M = d.m)
    (R : TauCeti.Place L M)
    (p_M : TauCeti.Place L L⟮algebraMap M₀ M x₀⟯)
    (hp_M_eq : p_M = R.restrict L L⟮algebraMap M₀ M x₀⟯)
    (p₀ : TauCeti.Place K₀ K₀⟮x₀⟯)
    (hp_val_eq : ∀ z : K₀⟮x₀⟯, p_M.valuation (ιx z) = p₀.valuation z)
    (hfiber_gen : ∀ (K_y_fib K_Δ_fib K_y K_C₁ K_a K_B : ℕ),
      (∀ R' : TauCeti.Place L M, R'.restrict L L⟮algebraMap M₀ M x₀⟯ = p_M →
        R'.valuation (algebraMap M₀ M d.y₁) ≤ WithZero.exp (K_y_fib : ℤ)) →
      p_M.valuation (ιx.toRingHom d.Δ₁)⁻¹ ≤ WithZero.exp (K_Δ_fib : ℤ) →
      R.valuation (algebraMap M₀ M d.y₁) ≤ WithZero.exp (K_y : ℤ) →
      (∀ n : ℕ, 1 ≤ n →
        R.valuation (hasseDerivFF L M hx_M n (algebraMap M₀ M d.y₁)) ≤
          WithZero.exp ((n : ℤ) * K_C₁)) →
      (∀ (a : ℕ) (w_fib : M) (i : Fin d.m),
        p_M.valuation (b_M.repr w_fib i) ≤
          WithZero.exp
            ((K_Δ_fib + 2 * K_y_fib * (d.m * d.m) + d.m * K_y_fib : ℕ) : ℤ) →
        R.valuation (hasseDerivFF L M hx_M a (b_M.repr w_fib i : M)) ≤
          WithZero.exp ((a : ℤ) * K_a + K_B)) →
      ∀ w_fib : M,
        (∀ R' : TauCeti.Place L M,
          R'.restrict L L⟮algebraMap M₀ M x₀⟯ = p_M → R'.valuation w_fib ≤ 1) →
        ∀ k : ℕ, 1 ≤ k →
          R.valuation (hasseDerivFF L M hx_M k w_fib) ≤
            WithZero.exp ((k : ℤ) * (K_C₁ + K_a) + (K_B + d.m * K_y : ℕ)))
    (hy₁_M_deriv_gen : ∀ n : ℕ, 1 ≤ n →
      R.valuation (hasseDerivFF L M hx_M n (algebraMap M₀ M d.y₁)) ≤
        WithZero.exp ((n : ℤ) * d.C₁))
    (hy₁_R_gen : ∀ R' : TauCeti.Place L M,
      R'.valuation (algebraMap M₀ M d.y₁) ≤ WithZero.exp (d.K_y1 : ℤ))
    (hy₁_fin : 0 ≤ p_M.ord
        ⟨algebraMap M₀ M x₀, IntermediateField.mem_adjoin_simple_self L _⟩ →
      ∀ R' : TauCeti.Place L M, R'.restrict L L⟮algebraMap M₀ M x₀⟯ = p_M →
        R'.valuation (algebraMap M₀ M d.y₁) ≤ 1)
    (hp₀_fin_of : 0 ≤ p_M.ord
        ⟨algebraMap M₀ M x₀, IntermediateField.mem_adjoin_simple_self L _⟩ →
      0 ≤ p₀.ord ⟨x₀, IntermediateField.mem_adjoin_simple_self K₀ x₀⟩) :
    ∀ w_fib : M,
      (∀ R' : TauCeti.Place L M,
        R'.restrict L L⟮algebraMap M₀ M x₀⟯ = p_M → R'.valuation w_fib ≤ 1) →
      ∀ k : ℕ, 1 ≤ k →
        R.valuation (hasseDerivFF L M hx_M k w_fib) ≤
          WithZero.exp ((k : ℤ) * d.C_loc) := by
  let x_M : M := algebraMap M₀ M x₀
  intro w_fib hw_fib k hk_pos
  by_cases hpx : 0 ≤ p_M.ord ⟨x_M, IntermediateField.mem_adjoin_simple_self L x_M⟩
  · have hΔ_fin : p_M.valuation (ιx d.Δ₁)⁻¹ ≤ WithZero.exp (d.n_D.natDegree : ℤ) := by
      rw [Valuation.map_inv, hp_val_eq, ← Valuation.map_inv]
      exact uniform_hasseDerivFF_inv_val_le K₀ M₀ x₀ hx₀ p₀
        d.Δ₁ d.n_D d.d_D d.hn_D d.hd_D d.hΔ₁_eq (hp₀_fin_of hpx)
    have hy₁_fib_le : ∀ R' : TauCeti.Place L M,
        R'.restrict L L⟮x_M⟯ = p_M →
        R'.valuation (algebraMap M₀ M d.y₁) ≤ WithZero.exp ((0 : ℕ) : ℤ) := by
      simpa using hy₁_fin hpx
    have ha_deriv_fin : ∀ (a : ℕ) (w_fib' : M) (i : Fin d.m),
        p_M.valuation (b_M.repr w_fib' i) ≤
          WithZero.exp
            ((d.n_D.natDegree + 2 * 0 * (d.m * d.m) + d.m * 0 : ℕ) : ℤ) →
        R.valuation (hasseDerivFF L M hx_M a (b_M.repr w_fib' i : M)) ≤
          WithZero.exp ((a : ℤ) * (d.m * d.n_D.natDegree) +
            (d.m * d.n_D.natDegree : ℕ)) := by
      intro a w_fib' i ha
      have ha' : (R.restrict L L⟮x_M⟯).valuation (b_M.repr w_fib' i) ≤
          WithZero.exp (d.n_D.natDegree : ℤ) := by
        simpa [hp_M_eq] using ha
      have hpx' : 0 ≤ (R.restrict L L⟮x_M⟯).ord
          ⟨x_M, IntermediateField.mem_adjoin_simple_self L x_M⟩ := by
        simpa [hp_M_eq] using hpx
      exact adjoin_hasseDerivFF_R_le L M hx_M R d.m hM_deg
        d.n_D.natDegree (b_M.repr w_fib' i) a hpx' ha'
    have hbound := hfiber_gen
      0 d.n_D.natDegree d.K_y1 d.C₁ (d.m * d.n_D.natDegree) (d.m * d.n_D.natDegree)
      hy₁_fib_le hΔ_fin (hy₁_R_gen R) hy₁_M_deriv_gen
      ha_deriv_fin w_fib hw_fib k hk_pos
    refine hbound.trans (WithZero.exp_le_exp.mpr ?_)
    have hk1 : (1 : ℤ) ≤ k := by exact_mod_cast hk_pos
    have hB₀_le : (d.m * d.n_D.natDegree + d.m * d.K_y1 : ℤ) ≤ d.B₀ := by
      rw [d.hB₀_def]
      push_cast
      nlinarith [show (0 : ℤ) ≤ d.K_Δ_tot_inf from Nat.cast_nonneg _,
        show (0 : ℤ) ≤ d.m * d.K_y1 from Nat.cast_nonneg _]
    rw [d.hC_loc_def, d.hC_step_def]
    push_cast
    nlinarith [show (0 : ℤ) ≤ d.B₀ from Nat.cast_nonneg _]
  · have hpx_neg :
        p_M.ord ⟨x_M, IntermediateField.mem_adjoin_simple_self L x_M⟩ < 0 := by
      omega
    have hΔ_inf : p_M.valuation (ιx d.Δ₁)⁻¹ ≤ WithZero.exp (d.K_Δ_inf : ℤ) := by
      rw [Valuation.map_inv, hp_val_eq, ← Valuation.map_inv]
      let e₀ := RatFunc.algEquivOfTranscendental x₀ hx₀
      have hp₀_neg :
          p₀.ord ⟨x₀, IntermediateField.mem_adjoin_simple_self K₀ x₀⟩ < 0 := by
        refine lt_of_not_ge fun hge ↦ ?_
        have heq_x :
            (⟨x_M, IntermediateField.mem_adjoin_simple_self L x_M⟩ : L⟮x_M⟯) =
              ιx ⟨x₀, IntermediateField.mem_adjoin_simple_self K₀ x₀⟩ :=
          Subtype.ext
            (hιx_val ⟨x₀, IntermediateField.mem_adjoin_simple_self K₀ x₀⟩).symm
        have hge_M :
            p_M.valuation ⟨x_M, IntermediateField.mem_adjoin_simple_self L x_M⟩ ≤ 1 := by
          rw [heq_x, hp_val_eq, ← p₀.mem_integers_iff]
          exact p₀.mem_integers_iff_ord_nonneg.mpr hge
        have hnonneg :=
          p_M.mem_integers_iff_ord_nonneg.mp (p_M.mem_integers_iff.mpr hge_M)
        omega
      have heval :
          p₀.valuation d.Δ₁ = (TauCeti.Place.infty K₀).valuation (e₀.symm d.Δ₁) := by
        rw [← place_ratFunc_eq_infty_of_ord_neg hx₀ p₀ hp₀_neg, TauCeti.Place.valuation_map]
        dsimp only [e₀]
        simp
      rw [Valuation.map_inv, heval, ← Valuation.map_inv]
      exact d.hK_Δ_inf
    have ha_deriv_inf : ∀ (a : ℕ) (w_fib' : M) (i : Fin d.m),
        p_M.valuation (b_M.repr w_fib' i) ≤
          WithZero.exp
            ((d.K_Δ_inf + 2 * d.K_y1 * (d.m * d.m) + d.m * d.K_y1 : ℕ) : ℤ) →
        R.valuation (hasseDerivFF L M hx_M a (b_M.repr w_fib' i : M)) ≤
          WithZero.exp ((a : ℤ) * 0 + (d.m * (d.K_Δ_tot_inf + d.m * d.K_y1) : ℕ)) := by
      intro a w_fib' i ha
      have htot :
          d.K_Δ_inf + 2 * d.K_y1 * (d.m * d.m) + d.m * d.K_y1 =
            d.K_Δ_tot_inf + d.m * d.K_y1 := by
        rw [d.hK_Δ_tot_inf_def]
      rw [htot] at ha
      obtain ⟨g, hg_eq, hg_bd⟩ := adjoin_hasseDerivFF_valuation_of_ord_neg
        hx_M p_M hpx_neg (b_M.repr w_fib' i) ha a
      rw [← hg_eq]
      have hg_bd' :
          p_M.valuation g ≤ WithZero.exp ((d.K_Δ_tot_inf + d.m * d.K_y1 : ℕ) : ℤ) :=
        hg_bd.trans (WithZero.exp_le_exp.mpr (by omega))
      have hg_bd'' : (R.restrict L L⟮x_M⟯).valuation g ≤
          WithZero.exp ((d.K_Δ_tot_inf + d.m * d.K_y1 : ℕ) : ℤ) := by
        simpa [hp_M_eq] using hg_bd'
      have hR_le := adjoin_to_R_valuation_le
        L M R d.m hM_deg g (d.K_Δ_tot_inf + d.m * d.K_y1) hg_bd''
      exact hR_le.trans (WithZero.exp_le_exp.mpr (by simp))
    have hy₁_fib_inf : ∀ R' : TauCeti.Place L M,
        R'.restrict L L⟮x_M⟯ = p_M →
        R'.valuation (algebraMap M₀ M d.y₁) ≤ WithZero.exp (d.K_y1 : ℤ) :=
      fun R' _ ↦ hy₁_R_gen R'
    have hbound := hfiber_gen
      d.K_y1 d.K_Δ_inf d.K_y1 d.C₁ 0 (d.m * (d.K_Δ_tot_inf + d.m * d.K_y1))
      hy₁_fib_inf hΔ_inf (hy₁_R_gen R) hy₁_M_deriv_gen
      ha_deriv_inf w_fib hw_fib k hk_pos
    refine hbound.trans (WithZero.exp_le_exp.mpr ?_)
    have hk1 : (1 : ℤ) ≤ k := by exact_mod_cast hk_pos
    have hstep_le : (d.C₁ : ℤ) ≤ d.C_step := by
      rw [d.hC_step_def]
      push_cast
      nlinarith [show (0 : ℤ) ≤ d.n_D.natDegree from Nat.cast_nonneg _]
    have hB₀_le : (d.m * (d.K_Δ_tot_inf + d.m * d.K_y1) + d.m * d.K_y1 : ℤ) ≤ d.B₀ := by
      rw [d.hB₀_def]
      push_cast
      nlinarith [show (0 : ℤ) ≤ d.n_D.natDegree from Nat.cast_nonneg _]
    rw [d.hC_loc_def]
    push_cast
    nlinarith [show (0 : ℤ) ≤ d.B₀ from Nat.cast_nonneg _]

/-- At a good place `P`, prove `ramificationIdx K⟮x⟯ P = 1` and good-place bounds. -/
private theorem uniform_hasseDerivFF_good_ramificationIdx
    (K₀ M₀ : Type*) [Field K₀] [Field M₀] [Algebra K₀ M₀]
    (x₀ : M₀) (hx₀ : Transcendental K₀ x₀)
    (d : UniformBaseData K₀ M₀ x₀ hx₀)
    (K L E M : Type*) [Field K] [Field L] [Field E] [Field M]
    [Algebra K₀ K] [Algebra K L] [Algebra K₀ L]
    [Algebra K₀ M] [Algebra K M] [Algebra L M] [Algebra M₀ M]
    [Algebra K E] [Algebra K₀ E] [Algebra E M]
    [IsScalarTower K L M] [IsScalarTower K₀ L M]
    [IsScalarTower K₀ K E] [IsScalarTower K E M] [IsScalarTower K₀ E M]
    [IsScalarTower K₀ M₀ M]
    [FiniteDimensional K L] [Algebra.IsSeparable K L]
    [FiniteDimensional K₀⟮x₀⟯ M₀] [Algebra.IsSeparable K₀⟮x₀⟯ M₀]
    [FiniteDimensional M₀ M] [FiniteDimensional E M]
    (x : E) (hx : Transcendental K x)
    (hx_eq : algebraMap E M x = algebraMap M₀ M x₀)
    [FiniteDimensional K⟮x⟯ E]
    [FiniteDimensional L⟮algebraMap M₀ M x₀⟯ M]
    (hex_Kx : IsIntegrallyClosedIn K K⟮x⟯)
    (ιx : K₀⟮x₀⟯ →ₐ[K₀] L⟮algebraMap M₀ M x₀⟯)
    (hιx_val : ∀ z : K₀⟮x₀⟯,
      ((ιx z : L⟮algebraMap M₀ M x₀⟯) : M) = algebraMap M₀ M z.1)
    (P : TauCeti.Place K E) (R : TauCeti.Place L M)
    (hRP : R.restrict K E = P)
    (hM_ram_M₀ : TauCeti.Place.ramificationIdx M₀ R = 1)
    (hM_ram_E : TauCeti.Place.ramificationIdx E R = 1)
    (hR_M₀_val : ∀ z : M₀,
      R.valuation (algebraMap M₀ M z) = (R.restrict K₀ M₀).valuation z)
    (hP_val_R : ∀ w : E, P.valuation w = R.valuation (algebraMap E M w))
    (hy₁_fin : 0 ≤ (R.restrict L L⟮algebraMap M₀ M x₀⟯).ord
        ⟨algebraMap M₀ M x₀, IntermediateField.mem_adjoin_simple_self L _⟩ →
      R.valuation (algebraMap M₀ M d.y₁) ≤ 1)
    (hxP : 0 ≤ P.ord x)
    (hqP : P.ord (Polynomial.aeval x (d.q_bad.map (algebraMap K₀ K))) = 0) :
    TauCeti.Place.ramificationIdx K⟮x⟯ P = 1 ∧
      0 ≤ R.ord (algebraMap M₀ M x₀) ∧
      0 ≤ (R.restrict L L⟮algebraMap M₀ M x₀⟯).ord
        ⟨algebraMap M₀ M x₀, IntermediateField.mem_adjoin_simple_self L _⟩ ∧
      ((R.restrict K₀ M₀).restrict K₀ K₀⟮x₀⟯).ord d.Δ₁ = 0 ∧
      d.y₁ ∈ (R.restrict K₀ M₀).integers ∧
      (R.restrict K₀ M₀).valuation d.H₁ = 1 := by
  let x_M : M := algebraMap M₀ M x₀
  let R₀ : TauCeti.Place K₀ M₀ := R.restrict K₀ M₀
  let p_M : TauCeti.Place L L⟮x_M⟯ := R.restrict L L⟮x_M⟯
  let p₀ : TauCeti.Place K₀ K₀⟮x₀⟯ := R₀.restrict K₀ K₀⟮x₀⟯
  have hx_R_int : x_M ∈ R.integers := by
    dsimp only [x_M]
    rw [R.mem_integers_iff, ← hx_eq, ← hP_val_R]
    exact P.mem_integers_iff.mp (P.mem_integers_iff_ord_nonneg.mpr hxP)
  have hx_R_ord : 0 ≤ R.ord x_M := R.mem_integers_iff_ord_nonneg.mp hx_R_int
  have hpx_fin : 0 ≤ p_M.ord ⟨x_M, IntermediateField.mem_adjoin_simple_self L x_M⟩ := by
    dsimp only [p_M]
    rw [← TauCeti.Place.mem_integers_iff_ord_nonneg, TauCeti.Place.mem_integers_restrict_iff]
    rw [TauCeti.Place.mem_integers_iff_ord_nonneg]
    exact hx_R_ord
  have hpoly_val_le_one : ∀ q : K₀[X], R₀.valuation (Polynomial.aeval x₀ q) ≤ 1 := by
    intro q
    rw [← hR_M₀_val]
    change R.valuation (IsScalarTower.toAlgHom K₀ M₀ M (Polynomial.aeval x₀ q)) ≤ 1
    rw [← Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom K₀ M₀ M) x₀ q]
    change R.valuation (Polynomial.aeval x_M q) ≤ 1
    rw [← Polynomial.aeval_map_algebraMap (A := L) (B := M) (p := q) (x := x_M)]
    exact valuation_aeval_le_one_of_ord_nonneg R hx_R_ord _
  have hq₀_ord : R₀.ord (Polynomial.aeval x₀ d.q_bad) = 0 := by
    have hq_eq_M : algebraMap E M (Polynomial.aeval x (d.q_bad.map (algebraMap K₀ K))) =
        algebraMap M₀ M (Polynomial.aeval x₀ d.q_bad) := by
      rw [Polynomial.aeval_map_algebraMap]
      change (IsScalarTower.toAlgHom K₀ E M) (Polynomial.aeval x d.q_bad) =
        (IsScalarTower.toAlgHom K₀ M₀ M) (Polynomial.aeval x₀ d.q_bad)
      rw [← Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom K₀ E M) x d.q_bad]
      rw [← Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom K₀ M₀ M) x₀ d.q_bad]
      simp only [IsScalarTower.coe_toAlgHom', hx_eq]
    have hq_ne : Polynomial.aeval x (d.q_bad.map (algebraMap K₀ K)) ≠ 0 := by
      intro h0
      exact hx ⟨d.q_bad.map (algebraMap K₀ K),
        Polynomial.map_ne_zero d.hq_bad_ne, by simpa using h0⟩
    have hq₀_val : R₀.valuation (Polynomial.aeval x₀ d.q_bad) = 1 := by
      rw [← hR_M₀_val, ← hq_eq_M, ← hP_val_R]
      rw [P.valuation_eq_exp_neg_ord hq_ne, hqP, neg_zero, WithZero.exp_zero]
    have hq₀_ne : Polynomial.aeval x₀ d.q_bad ≠ 0 := by
      intro h0
      simp [h0] at hq₀_val
    have hval := R₀.valuation_eq_exp_neg_ord hq₀_ne
    rw [hq₀_val, ← WithZero.exp_zero] at hval
    have h1 := WithZero.exp_le_exp.mp hval.le
    have h2 := WithZero.exp_le_exp.mp hval.ge
    omega
  have hpoly_ord_zero : ∀ q : K₀[X], q ∣ d.q_bad → q ≠ 0 →
      p₀.ord ⟨Polynomial.aeval x₀ q, aeval_mem_adjoin_simple x₀ q⟩ = 0 := by
    rintro q ⟨r, hr⟩ hq0
    have hr0 : r ≠ 0 := fun h0 ↦ d.hq_bad_ne (by rw [hr, h0, mul_zero])
    have hq_eval0 : Polynomial.aeval x₀ q ≠ 0 := fun h0 ↦ hx₀ ⟨q, hq0, h0⟩
    have hr_eval0 : Polynomial.aeval x₀ r ≠ 0 := fun h0 ↦ hx₀ ⟨r, hr0, h0⟩
    have hqR_nonneg : 0 ≤ R₀.ord (Polynomial.aeval x₀ q) :=
      R₀.mem_integers_iff_ord_nonneg.mp (R₀.mem_integers_iff.mpr (hpoly_val_le_one q))
    have hrR_nonneg : 0 ≤ R₀.ord (Polynomial.aeval x₀ r) :=
      R₀.mem_integers_iff_ord_nonneg.mp (R₀.mem_integers_iff.mpr (hpoly_val_le_one r))
    have hsum : R₀.ord (Polynomial.aeval x₀ q) + R₀.ord (Polynomial.aeval x₀ r) = 0 := by
      rw [← R₀.ord_mul hq_eval0 hr_eval0, ← map_mul, ← hr, hq₀_ord]
    have hqR_ord0 : R₀.ord (Polynomial.aeval x₀ q) = 0 := by omega
    have hqR_eq : R₀.ord (algebraMap K₀⟮x₀⟯ M₀
        ⟨Polynomial.aeval x₀ q, aeval_mem_adjoin_simple x₀ q⟩) =
        TauCeti.Place.ramificationIdx K₀⟮x₀⟯ R₀ *
          p₀.ord ⟨Polynomial.aeval x₀ q, aeval_mem_adjoin_simple x₀ q⟩ :=
      R₀.ord_algebraMap_restrict K₀ K₀⟮x₀⟯ _
    change R₀.ord (Polynomial.aeval x₀ q) = _ at hqR_eq
    rw [hqR_ord0] at hqR_eq
    have hram_ne : (TauCeti.Place.ramificationIdx K₀⟮x₀⟯ R₀ : ℤ) ≠ 0 := by
      exact_mod_cast (TauCeti.Place.ramificationIdx_pos K₀⟮x₀⟯ R₀).ne'
    exact (mul_eq_zero.mp hqR_eq.symm).resolve_left hram_ne
  have hpoly_ord_eq0 : ∀ (u : K₀⟮x₀⟯) (n_p d_p : K₀[X]),
      n_p ≠ 0 → d_p ≠ 0 → n_p ∣ d.q_bad → d_p ∣ d.q_bad →
      (u : M₀) * Polynomial.aeval x₀ d_p = Polynomial.aeval x₀ n_p → p₀.ord u = 0 := by
    intro u n_p d_p hn0 hd0 hndvd hddvd hu_eq
    have hu_ne : u ≠ 0 := by
      intro h0
      rw [h0, ZeroMemClass.coe_zero, zero_mul] at hu_eq
      exact hx₀ ⟨n_p, hn0, hu_eq.symm⟩
    have hd_eval0 :
        (⟨Polynomial.aeval x₀ d_p,
          aeval_mem_adjoin_simple x₀ d_p⟩ : K₀⟮x₀⟯) ≠ 0 :=
      fun h0 ↦ hx₀ ⟨d_p, hd0, congrArg Subtype.val h0⟩
    have hord_mul := p₀.ord_mul hu_ne hd_eval0
    have hud_eq : u * ⟨Polynomial.aeval x₀ d_p, aeval_mem_adjoin_simple x₀ d_p⟩ =
        ⟨Polynomial.aeval x₀ n_p, aeval_mem_adjoin_simple x₀ n_p⟩ :=
      Subtype.ext hu_eq
    rw [hud_eq, hpoly_ord_zero n_p hndvd hn0, hpoly_ord_zero d_p hddvd hd0, add_zero] at hord_mul
    exact hord_mul.symm
  have hΔ₁_ord0 : p₀.ord d.Δ₁ = 0 :=
    hpoly_ord_eq0 d.Δ₁ d.n_D d.d_D d.hn_D d.hd_D
      (d.hq_bad_def ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _)
      (d.hq_bad_def ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _)
      d.hΔ₁_eq
  have hPH0_ord0 : p₀.ord (d.P_H.coeff 0) = 0 :=
    hpoly_ord_eq0 (d.P_H.coeff 0) d.n_H d.d_H d.hn_H d.hd_H
      (d.hq_bad_def ▸ dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
      (d.hq_bad_def ▸ dvd_mul_left _ _)
      d.hPH0_eq
  have hy1_R₀_int : d.y₁ ∈ R₀.integers := by
    rw [R₀.mem_integers_iff, ← hR_M₀_val]
    exact hy₁_fin hpx_fin
  have hcj_p₀_int : ∀ j : ℕ,
      (⟨Polynomial.aeval x₀ (d.c j),
        aeval_mem_adjoin_simple x₀ (d.c j)⟩ : K₀⟮x₀⟯) ∈ p₀.integers := by
    intro j
    dsimp only [p₀]
    rw [TauCeti.Place.mem_integers_restrict_iff, R₀.mem_integers_iff]
    exact hpoly_val_le_one (d.c j)
  let _ : Algebra p₀.integers M₀ :=
    ((algebraMap K₀⟮x₀⟯ M₀).comp p₀.integers.subtype).toAlgebra
  have _ : IsScalarTower p₀.integers K₀⟮x₀⟯ M₀ := .of_algebraMap_eq fun _ ↦ rfl
  have hy1_p₀_int : IsIntegral p₀.integers d.y₁ := by
    let g_poly : p₀.integers[X] := Polynomial.X ^ d.m + ∑ j ∈ Finset.range d.m,
      Polynomial.C (⟨⟨Polynomial.aeval x₀ (d.c j), aeval_mem_adjoin_simple x₀ (d.c j)⟩,
        hcj_p₀_int j⟩ : p₀.integers) * Polynomial.X ^ j
    have hg_deg : (∑ j ∈ Finset.range d.m,
        Polynomial.C (⟨⟨Polynomial.aeval x₀ (d.c j), aeval_mem_adjoin_simple x₀ (d.c j)⟩,
          hcj_p₀_int j⟩ : p₀.integers) * Polynomial.X ^ j).degree < (d.m : WithBot ℕ) :=
      (Polynomial.degree_sum_le _ _).trans_lt <|
        (Finset.sup_lt_iff (WithBot.bot_lt_coe d.m)).mpr fun j hj ↦
          (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt
            (WithBot.coe_lt_coe.mpr (Finset.mem_range.mp hj))
    refine ⟨g_poly, Polynomial.monic_X_pow_add hg_deg, ?_⟩
    dsimp only [g_poly]
    rw [Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X]
    change d.y₁ ^ d.m + (Polynomial.eval₂RingHom (algebraMap p₀.integers M₀) d.y₁) _ = 0
    rw [map_sum]
    have hsum_eq : (∑ j ∈ Finset.range d.m,
        Polynomial.eval₂RingHom (algebraMap p₀.integers M₀) d.y₁
          (Polynomial.C (⟨⟨Polynomial.aeval x₀ (d.c j),
              aeval_mem_adjoin_simple x₀ (d.c j)⟩,
            hcj_p₀_int j⟩ : p₀.integers) * Polynomial.X ^ j)) =
        ∑ j ∈ Finset.range d.m, Polynomial.aeval x₀ (d.c j) * d.y₁ ^ j := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_mul, Polynomial.eval₂_C]
      rw [Polynomial.eval₂_pow, Polynomial.eval₂_X, RingHom.algebraMap_toAlgebra]
      rfl
    rw [hsum_eq, add_comm]
    exact d.hy₁
  have hH₁_int : IsIntegral p₀.integers d.H₁ := by
    rw [d.hH₁_def]
    refine IsIntegral.add ?_ (IsIntegral.mul (isIntegral_natCast d.m) (hy1_p₀_int.pow _))
    refine Finset.sum_induction _ (IsIntegral p₀.integers)
      (fun _ _ ↦ IsIntegral.add) isIntegral_zero fun j _ ↦ ?_
    have hcj_int : IsIntegral p₀.integers (Polynomial.aeval x₀ (d.c j)) :=
      ⟨Polynomial.X - Polynomial.C ⟨_, hcj_p₀_int j⟩,
        Polynomial.monic_X_sub_C _, by simp [RingHom.algebraMap_toAlgebra]⟩
    exact IsIntegral.mul (IsIntegral.mul (isIntegral_natCast j) hcj_int) (hy1_p₀_int.pow _)
  have hPH_coeffs : ∀ j : ℕ, d.P_H.coeff j ∈ p₀.integers := by
    intro j
    have hmin := (minpoly.isIntegrallyClosed_eq_field_fractions' K₀⟮x₀⟯ hH₁_int).symm
    rw [← d.hP_H_def] at hmin
    rw [← hmin, Polynomial.coeff_map]
    exact ((minpoly p₀.integers d.H₁).coeff j).2
  have hH₁_val : R₀.valuation d.H₁ = 1 := by
    have hH₁_int_R₀ : R₀.valuation d.H₁ ≤ 1 := by
      rw [d.hH₁_def]
      refine (R₀.valuation.map_add _ _).trans (max_le ?_ ?_)
      · refine place_valuation_sum_le R₀ (Finset.range d.m) _ (c := 1) fun j _ ↦ ?_
        rw [Valuation.map_mul, Valuation.map_mul, map_pow]
        have hcj_le :
            R₀.valuation (j : M₀) * R₀.valuation (Polynomial.aeval x₀ (d.c j)) ≤ 1 :=
          (mul_le_mul' (place_valuation_natCast_le_one R₀ j)
            (hpoly_val_le_one (d.c j))).trans (by simp)
        have hy_le : R₀.valuation d.y₁ ^ (j - 1) ≤ 1 :=
          pow_le_one' (R₀.mem_integers_iff.mp hy1_R₀_int) (j - 1)
        refine (mul_le_mul' hcj_le hy_le).trans ?_
        simp
      · rw [Valuation.map_mul, map_pow]
        exact (mul_le_mul' (place_valuation_natCast_le_one R₀ d.m)
          (pow_le_one' (R₀.mem_integers_iff.mp hy1_R₀_int) _)).trans (by simp)
    have haeval_PH := minpoly.aeval K₀⟮x₀⟯ d.H₁
    have hdeg_pos : 1 ≤ d.P_H.natDegree :=
      d.hP_H_def ▸ minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral d.H₁)
    obtain ⟨k_H, hk_H⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d.P_H.natDegree ≠ 0)
    rw [← d.hP_H_def, Polynomial.aeval_eq_sum_range, hk_H, Finset.sum_range_succ'] at haeval_PH
    let Q : M₀ :=
      ∑ j ∈ Finset.range (k_H + 1), ((d.P_H.coeff (j + 1) : K₀⟮x₀⟯) : M₀) * d.H₁ ^ j
    have hQ_eq : d.H₁ * Q = -((d.P_H.coeff 0 : K₀⟮x₀⟯) : M₀) := by
      have hsum_fac :
          ∑ j ∈ Finset.range (k_H + 1),
            (d.P_H.coeff (j + 1)) • d.H₁ ^ (j + 1) = d.H₁ * Q := by
        dsimp only [Q]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Algebra.smul_def, pow_succ']
        change (d.P_H.coeff (j + 1) : M₀) * (d.H₁ * d.H₁ ^ j) = _
        ring
      rw [hsum_fac, Algebra.smul_def, pow_zero, mul_one] at haeval_PH
      exact eq_neg_of_add_eq_zero_left haeval_PH
    have hQ_val : R₀.valuation Q ≤ 1 := by
      refine place_valuation_sum_le R₀ (Finset.range (k_H + 1)) _ fun j _ ↦ ?_
      rw [Valuation.map_mul, map_pow]
      have hcj : R₀.valuation ((d.P_H.coeff (j + 1) : K₀⟮x₀⟯) : M₀) ≤ 1 := by
        rw [← R₀.mem_integers_iff]
        change algebraMap K₀⟮x₀⟯ M₀ (d.P_H.coeff (j + 1)) ∈ R₀.integers
        rw [← TauCeti.Place.mem_integers_restrict_iff (k := K₀) (F := K₀⟮x₀⟯) R₀]
        exact hPH_coeffs (j + 1)
      exact (mul_le_mul' hcj (pow_le_one' hH₁_int_R₀ j)).trans (by simp)
    have hPH0_val : R₀.valuation ((d.P_H.coeff 0 : K₀⟮x₀⟯) : M₀) = 1 := by
      have hne : ((d.P_H.coeff 0 : K₀⟮x₀⟯) : M₀) ≠ 0 := by
        intro h0
        have h0' : d.P_H.coeff 0 = 0 := Subtype.ext (by simpa using h0)
        exact hx₀ ⟨d.n_H, d.hn_H, by simpa [h0'] using d.hPH0_eq.symm⟩
      rw [R₀.valuation_eq_exp_neg_ord hne]
      have hcoe : ((d.P_H.coeff 0 : K₀⟮x₀⟯) : M₀) =
          algebraMap K₀⟮x₀⟯ M₀ (d.P_H.coeff 0) := rfl
      rw [hcoe, R₀.ord_algebraMap_restrict K₀ K₀⟮x₀⟯]
      rw [hPH0_ord0, mul_zero, neg_zero, WithZero.exp_zero]
    have h1_le : 1 ≤ R₀.valuation d.H₁ * R₀.valuation Q := by
      rw [← Valuation.map_mul, hQ_eq, Valuation.map_neg, hPH0_val]
    refine le_antisymm hH₁_int_R₀ (le_of_not_gt fun hlt ↦ ?_)
    have hprod_lt : R₀.valuation d.H₁ * R₀.valuation Q < 1 :=
      (mul_le_mul_of_nonneg_left hQ_val zero_le).trans_lt (by simpa using hlt)
    exact lt_irrefl (1 : WithZero (Multiplicative ℤ)) (h1_le.trans_lt hprod_lt)
  have hram_R₀ : TauCeti.Place.ramificationIdx K₀⟮x₀⟯ R₀ = 1 := by
    have hb₁_int : ∀ i : Fin d.m, IsIntegral p₀.integers (d.b₁ i) := by
      intro i
      rw [d.hb₁_eq i]
      exact hy1_p₀_int.pow (i : ℕ)
    have hdiff0 := TauCeti.Place.differentExponent_eq_zero_of_ord_discr_eq_zero
      K₀ K₀⟮x₀⟯ R₀ (b := d.b₁) hb₁_int (d.hΔ₁_def ▸ hΔ₁_ord0)
    have hle := TauCeti.Place.ramificationIdx_le_differentExponent_add_one K₀ K₀⟮x₀⟯ R₀
    have hpos := TauCeti.Place.ramificationIdx_pos K₀⟮x₀⟯ R₀
    omega
  let _ : Algebra K₀⟮x₀⟯ M :=
    { toSMul := inferInstance
      algebraMap := (algebraMap M₀ M).comp K₀⟮x₀⟯.val.toRingHom
      commutes' := fun _ _ ↦ mul_comm _ _
      smul_def' := fun z m ↦ Algebra.smul_def (z : M₀) m }
  have _ : IsScalarTower K₀⟮x₀⟯ M₀ M := ⟨fun z a m ↦ smul_assoc (z : M₀) a m⟩
  have _ : IsScalarTower K₀ K₀⟮x₀⟯ M := ⟨fun c z m ↦ smul_assoc c (z : M₀) m⟩
  have _ : Algebra.IsIntegral M₀ M := Algebra.IsIntegral.of_finite M₀ M
  have hram_L_xM : TauCeti.Place.ramificationIdx L⟮x_M⟯ R = 1 := by
    let _ : Algebra K₀⟮x₀⟯ L⟮x_M⟯ := ιx.toAlgebra
    have _ : IsScalarTower K₀ K₀⟮x₀⟯ L⟮x_M⟯ :=
      .of_algebraMap_eq fun c ↦ (ιx.commutes c).symm
    have _ : IsScalarTower K₀⟮x₀⟯ L⟮x_M⟯ M := ⟨fun z y m ↦ by
      show ((ιx z * y : L⟮x_M⟯) : M) * m = (z : M₀) • ((y : M) * m)
      rw [IntermediateField.coe_mul, hιx_val z, Algebra.smul_def, mul_assoc]⟩
    have _ : FiniteDimensional K₀⟮x₀⟯ M := Module.Finite.trans (R := K₀⟮x₀⟯) M₀ M
    have _ : Algebra.IsIntegral K₀⟮x₀⟯ M := Algebra.IsIntegral.of_finite K₀⟮x₀⟯ M
    have _ : Algebra.IsIntegral K₀⟮x₀⟯ L⟮x_M⟯ := Algebra.IsIntegral.tower_bot M
    have ht1 :=
      TauCeti.Place.ramificationIdx_restrict_mul
        (k₁ := K₀) (F₀ := K₀⟮x₀⟯) (F₁ := M₀) R
    have ht2 :=
      TauCeti.Place.ramificationIdx_restrict_mul
        (k₁ := L) (F₀ := K₀⟮x₀⟯) (F₁ := L⟮x_M⟯) R
    rw [hM_ram_M₀, hram_R₀, mul_one] at ht1
    rw [ht1] at ht2
    exact Nat.dvd_one.mp ⟨_, ht2⟩
  have hram_P : TauCeti.Place.ramificationIdx K⟮x⟯ P = 1 :=
    ramificationIdx_adjoin_eq_one_of_eq
      K L E M x x_M hx_eq hex_Kx P R hRP hM_ram_E hram_L_xM
  exact ⟨hram_P, hx_R_ord, hpx_fin, hΔ₁_ord0, hy1_R₀_int, hH₁_val⟩

/-- At a good place `P`, prove `hasseDerivFF K E hx k w ∈ P.integers` for `w ∈ P.integers`. -/
private theorem uniform_hasseDerivFF_good_integral
    (K₀ M₀ : Type*) [Field K₀] [Field M₀] [Algebra K₀ M₀]
    (x₀ : M₀) (hx₀ : Transcendental K₀ x₀)
    (d : UniformBaseData K₀ M₀ x₀ hx₀)
    (K L E M : Type*) [Field K] [Field L] [Field E] [Field M]
    [Algebra K₀ L] [Algebra K₀ M] [Algebra L M] [Algebra M₀ M] [Algebra K E]
    [IsScalarTower K₀ L M] [IsScalarTower K₀ M₀ M]
    [FiniteDimensional K₀ L] [Algebra.IsSeparable K₀ L]
    [FiniteDimensional K₀⟮x₀⟯ M₀] [Algebra.IsSeparable K₀⟮x₀⟯ M₀]
    (x : E) (hx : Transcendental K x)
    [FiniteDimensional K⟮x⟯ E] [Algebra.IsSeparable K⟮x⟯ E]
    (hx_M : Transcendental L (algebraMap M₀ M x₀))
    [FiniteDimensional L⟮algebraMap M₀ M x₀⟯ M]
    [Algebra.IsSeparable L⟮algebraMap M₀ M x₀⟯ M]
    (ιx : K₀⟮x₀⟯ →ₐ[K₀] L⟮algebraMap M₀ M x₀⟯)
    (b_M : Module.Basis (Fin d.m) L⟮algebraMap M₀ M x₀⟯ M)
    (hM_deg : Module.finrank L⟮algebraMap M₀ M x₀⟯ M = d.m)
    (P : TauCeti.Place K E) (R : TauCeti.Place L M)
    (R₀ : TauCeti.Place K₀ M₀)
    (p_M : TauCeti.Place L L⟮algebraMap M₀ M x₀⟯)
    (hp_M_eq : p_M = R.restrict L L⟮algebraMap M₀ M x₀⟯)
    (p₀ : TauCeti.Place K₀ K₀⟮x₀⟯)
    (hR_M₀_val : ∀ z : M₀, R.valuation (algebraMap M₀ M z) = R₀.valuation z)
    (hp_val_eq : ∀ z : K₀⟮x₀⟯, p_M.valuation (ιx z) = p₀.valuation z)
    (hfiber_gen : ∀ (K_y_fib K_Δ_fib K_y K_C₁ K_a K_B : ℕ),
      (∀ R' : TauCeti.Place L M, R'.restrict L L⟮algebraMap M₀ M x₀⟯ = p_M →
        R'.valuation (algebraMap M₀ M d.y₁) ≤ WithZero.exp (K_y_fib : ℤ)) →
      p_M.valuation (ιx.toRingHom d.Δ₁)⁻¹ ≤ WithZero.exp (K_Δ_fib : ℤ) →
      R.valuation (algebraMap M₀ M d.y₁) ≤ WithZero.exp (K_y : ℤ) →
      (∀ n : ℕ, 1 ≤ n →
        R.valuation (hasseDerivFF L M hx_M n (algebraMap M₀ M d.y₁)) ≤
          WithZero.exp ((n : ℤ) * K_C₁)) →
      (∀ (a : ℕ) (w_fib : M) (i : Fin d.m),
        p_M.valuation (b_M.repr w_fib i) ≤
          WithZero.exp
            ((K_Δ_fib + 2 * K_y_fib * (d.m * d.m) + d.m * K_y_fib : ℕ) : ℤ) →
        R.valuation (hasseDerivFF L M hx_M a (b_M.repr w_fib i : M)) ≤
          WithZero.exp ((a : ℤ) * K_a + K_B)) →
      ∀ w_fib : M,
        (∀ R' : TauCeti.Place L M,
          R'.restrict L L⟮algebraMap M₀ M x₀⟯ = p_M → R'.valuation w_fib ≤ 1) →
        ∀ k : ℕ, 1 ≤ k →
          R.valuation (hasseDerivFF L M hx_M k w_fib) ≤
            WithZero.exp ((k : ℤ) * (K_C₁ + K_a) + (K_B + d.m * K_y : ℕ)))
    (hy₁_fin : 0 ≤ p_M.ord
        ⟨algebraMap M₀ M x₀, IntermediateField.mem_adjoin_simple_self L _⟩ →
      ∀ R' : TauCeti.Place L M, R'.restrict L L⟮algebraMap M₀ M x₀⟯ = p_M →
        R'.valuation (algebraMap M₀ M d.y₁) ≤ 1)
    (hrun_R_zero :
      (∀ w_fib : M,
        (∀ R' : TauCeti.Place L M,
          R'.restrict L L⟮algebraMap M₀ M x₀⟯ = p_M → R'.valuation w_fib ≤ 1) →
        ∀ k : ℕ, 1 ≤ k →
          R.valuation (hasseDerivFF L M hx_M k w_fib) ≤ WithZero.exp ((k : ℤ) * (0 : ℕ))) →
      ∀ w : E, w ∈ P.integers → ∀ k : ℕ,
        P.valuation (hasseDerivFF K E hx k w) ≤ WithZero.exp ((k : ℤ) * (0 : ℕ)))
    (hx_R_ord : 0 ≤ R.ord (algebraMap M₀ M x₀))
    (hpx_fin : 0 ≤ p_M.ord
      ⟨algebraMap M₀ M x₀, IntermediateField.mem_adjoin_simple_self L _⟩)
    (hΔ₁_ord0 : p₀.ord d.Δ₁ = 0)
    (hy1_R₀_int : d.y₁ ∈ R₀.integers)
    (hH₁_val : R₀.valuation d.H₁ = 1) :
    ∀ w : E, w ∈ P.integers → ∀ k : ℕ, hasseDerivFF K E hx k w ∈ P.integers := by
  let x_M : M := algebraMap M₀ M x₀
  intro w hw k
  refine P.mem_integers_iff.mpr ?_
  have hy₁_M_deriv_good : ∀ n : ℕ, 1 ≤ n →
      R.valuation (hasseDerivFF L M hx_M n (algebraMap M₀ M d.y₁)) ≤
        WithZero.exp ((n : ℤ) * 0) := by
    intro n hn
    rw [← hasseDerivFF_map_constantCompositum K₀ L M₀ M hx₀ hx_M n d.y₁, hR_M₀_val]
    have hx_R₀ : R₀.valuation x₀ ≤ WithZero.exp ((0 : ℕ) : ℤ) := by
      rw [← hR_M₀_val, Nat.cast_zero, WithZero.exp_zero]
      exact R.mem_integers_iff.mp (R.mem_integers_iff_ord_nonneg.mpr hx_R_ord)
    have hy1_R₀ : R₀.valuation d.y₁ ≤ WithZero.exp ((0 : ℕ) : ℤ) := by
      simpa using R₀.mem_integers_iff.mp hy1_R₀_int
    have hH1_R₀ : WithZero.exp (-((0 : ℕ) : ℤ)) ≤ R₀.valuation d.H₁ := by
      simp [hH₁_val]
    have hroot_bd := hasseDerivFF_root_valuation_le
      hx₀ d.m d.hm d.c d.y₁ d.hy₁ d.H₁ d.hH₁_def d.hH₁_ne R₀
      (K_x := 0) (K_y1 := 0) (K_H := 0) hx_R₀ hy1_R₀ hH1_R₀ d.hDc n hn
    exact hroot_bd.trans (WithZero.exp_le_exp.mpr (by simp))
  have h_good_fib : ∀ w_fib : M,
      (∀ R' : TauCeti.Place L M, R'.restrict L L⟮x_M⟯ = p_M → R'.valuation w_fib ≤ 1) →
      ∀ k' : ℕ, 1 ≤ k' →
        R.valuation (hasseDerivFF L M hx_M k' w_fib) ≤ WithZero.exp ((k' : ℤ) * (0 : ℕ)) := by
    intro w_fib hw_fib k' hk'
    have hΔ_good :
        p_M.valuation (ιx.toRingHom d.Δ₁)⁻¹ ≤ WithZero.exp ((0 : ℕ) : ℤ) := by
      rw [Valuation.map_inv, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hp_val_eq]
      rw [← Valuation.map_inv, p₀.valuation_eq_exp_neg_ord (inv_ne_zero d.hΔ₁_ne)]
      rw [TauCeti.Place.ord_inv, hΔ₁_ord0, neg_zero, neg_zero, Nat.cast_zero]
    have hy1_fib_good : ∀ R' : TauCeti.Place L M,
        R'.restrict L L⟮x_M⟯ = p_M →
        R'.valuation (algebraMap M₀ M d.y₁) ≤ WithZero.exp ((0 : ℕ) : ℤ) := by
      intro R' hR'
      simpa using hy₁_fin hpx_fin R' hR'
    have hy1_R_good :
        R.valuation (algebraMap M₀ M d.y₁) ≤ WithZero.exp ((0 : ℕ) : ℤ) := by
      rw [hR_M₀_val]
      simpa using R₀.mem_integers_iff.mp hy1_R₀_int
    have ha_deriv_good : ∀ (a : ℕ) (w_fib' : M) (i : Fin d.m),
        p_M.valuation (b_M.repr w_fib' i) ≤
          WithZero.exp ((0 + 2 * 0 * (d.m * d.m) + d.m * 0 : ℕ) : ℤ) →
        R.valuation (hasseDerivFF L M hx_M a (b_M.repr w_fib' i : M)) ≤
          WithZero.exp ((a : ℤ) * 0 + (0 : ℕ)) := by
      intro a w_fib' i ha
      have ha0 : (R.restrict L L⟮x_M⟯).valuation (b_M.repr w_fib' i) ≤
          WithZero.exp ((0 : ℕ) : ℤ) := by
        simpa [hp_M_eq] using ha
      have hpx0 : 0 ≤ (R.restrict L L⟮x_M⟯).ord
          ⟨x_M, IntermediateField.mem_adjoin_simple_self L x_M⟩ := by
        simpa [hp_M_eq] using hpx_fin
      have hR := adjoin_hasseDerivFF_R_le L M hx_M R d.m hM_deg 0
        (b_M.repr w_fib' i) a hpx0 ha0
      simpa using hR
    have hbd := hfiber_gen 0 0 0 0 0 0
      hy1_fib_good hΔ_good hy1_R_good hy₁_M_deriv_good ha_deriv_good
      w_fib hw_fib k' hk'
    exact hbd.trans (WithZero.exp_le_exp.mpr (by simp))
  exact (hrun_R_zero h_good_fib w hw k).trans (by simp)

/-- Uniform local Hasse-derivative bounds (general valuation bound, arbitrary-pole bound, and
good-place integrality) over all constant-field and Galois-twist extensions of `(K₀, M₀, x₀)`. -/
private theorem uniform_hasseDerivFF_bounds
    (K₀ M₀ : Type*) [Field K₀] [Field M₀] [Algebra K₀ M₀]
    (hM₀ : TauCeti.IsFunctionField K₀ M₀) (hex₀ : IsIntegrallyClosedIn K₀ M₀)
    (x₀ : M₀) (hx₀ : Transcendental K₀ x₀) [Algebra.IsSeparable K₀⟮x₀⟯ M₀]
    (d : UniformBaseData K₀ M₀ x₀ hx₀)
    (K L E M : Type*) [Field K] [Field L] [Field E] [Field M]
    [Algebra K₀ K] [Algebra K L] [Algebra K₀ L]
    [Algebra K₀ M] [Algebra K M] [Algebra L M] [Algebra M₀ M]
    [Algebra K E] [Algebra K₀ E] [Algebra E M]
    [IsScalarTower K L M] [IsScalarTower K₀ L M]
    [IsScalarTower K₀ K E] [IsScalarTower K E M] [IsScalarTower K₀ E M] [IsScalarTower K₀ M₀ M]
    [FiniteDimensional K₀ L] [Algebra.IsSeparable K₀ L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L]
    (hE_fun : TauCeti.IsFunctionField K E) (hex_E : IsIntegrallyClosedIn K E)
    (hcomp_M₀ : TauCeti.constantCompositum M₀ L M = ⊤)
    (hcomp_E : TauCeti.constantCompositum E L M = ⊤)
    (x : E) (hx : Transcendental K x)
    (hx_eq : algebraMap E M x = algebraMap M₀ M x₀)
    [FiniteDimensional K⟮x⟯ E] [Algebra.IsSeparable K⟮x⟯ E]
    (P : TauCeti.Place K E) :
    (∀ w : E, w ∈ P.integers → ∀ k : ℕ,
      P.valuation (hasseDerivFF K E hx k w) ≤ WithZero.exp ((k : ℤ) * d.C_loc)) ∧
    (∀ (v : E) (b : ℤ), P.valuation v ≤ WithZero.exp b → ∀ k : ℕ,
      P.valuation (hasseDerivFF K E hx k v) ≤ WithZero.exp (b + (k : ℤ) * (d.C_loc + 1 : ℤ))) ∧
    ((0 ≤ P.ord x ∧ P.ord (Polynomial.aeval x (d.q_bad.map (algebraMap K₀ K))) = 0) →
      TauCeti.Place.ramificationIdx K⟮x⟯ P = 1 ∧
        ∀ w : E, w ∈ P.integers → ∀ k : ℕ, hasseDerivFF K E hx k w ∈ P.integers) := by
  classical
  -- Step 1: Function-field and constant-compositum setup
  have _ : FiniteDimensional K₀⟮x₀⟯ M₀ := hM₀.finiteDimensional_adjoin hx₀
  have _ : FiniteDimensional M₀ M :=
    TauCeti.finiteDimensional_of_constantCompositum_eq_top (k := K₀) hcomp_M₀
  have _ : Algebra.IsSeparable M₀ M :=
    TauCeti.isSeparable_of_constantCompositum_eq_top (k := K₀) hcomp_M₀
  have hM_fun : TauCeti.IsFunctionField L M :=
    TauCeti.IsFunctionField.of_constantCompositum_eq_top (k := K₀) hM₀ hcomp_M₀
  have _ : FiniteDimensional E M :=
    TauCeti.finiteDimensional_of_constantCompositum_eq_top (k := K) hcomp_E
  have _ : Algebra.IsSeparable E M :=
    TauCeti.isSeparable_of_constantCompositum_eq_top (k := K) hcomp_E
  obtain ⟨hx_M₀_tr, ιx, hιx_val, hfin_LM, hsep_LM, b_M, hb_M_eq, htr_M⟩ :=
    constantCompositum_adjoin_basis_and_trace K₀ M₀ hex₀ x₀ hx₀ d L M hcomp_M₀
  let x_M : M := algebraMap M₀ M x₀
  have _ : FiniteDimensional L⟮x_M⟯ M := hfin_LM
  have _ : Algebra.IsSeparable L⟮x_M⟯ M := hsep_LM
  have hx_M : Transcendental L x_M := hx_M₀_tr
  have hx_EM_tr : Transcendental L (algebraMap E M x) := by
    rw [hx_eq]
    exact hx_M
  have _ : FiniteDimensional L⟮algebraMap E M x⟯ M := by
    rw [hx_eq]
    exact hfin_LM
  have _ : Algebra.IsSeparable L⟮algebraMap E M x⟯ M := by
    rw [hx_eq]
    exact hsep_LM
  have _ : Algebra.IsIntegral M₀ M := Algebra.IsIntegral.of_finite M₀ M
  have _ : Algebra.IsIntegral E M := Algebra.IsIntegral.of_finite E M
  have hM_deg : Module.finrank L⟮x_M⟯ M = d.m :=
    (Module.finrank_eq_card_basis b_M).trans (Fintype.card_fin d.m)
  let _ : Algebra K₀⟮x₀⟯ M :=
    { toSMul := inferInstance
      algebraMap := (algebraMap M₀ M).comp K₀⟮x₀⟯.val.toRingHom
      commutes' := fun _ _ ↦ mul_comm _ _
      smul_def' := fun z m ↦ Algebra.smul_def (z : M₀) m }
  have _ : IsScalarTower K₀⟮x₀⟯ M₀ M := ⟨fun z a m ↦ smul_assoc (z : M₀) a m⟩
  have _ : IsScalarTower K₀ K₀⟮x₀⟯ M := ⟨fun c z m ↦ smul_assoc c (z : M₀) m⟩
  have hex_K₀x₀ : IsIntegrallyClosedIn K₀ K₀⟮x₀⟯ :=
    isIntegrallyClosedIn_adjoin_simple hex₀ x₀
  have hex_Kx : IsIntegrallyClosedIn K K⟮x⟯ := isIntegrallyClosedIn_adjoin_simple hex_E x
  have hM_ram_M₀ : ∀ R' : TauCeti.Place L M, TauCeti.Place.ramificationIdx M₀ R' = 1 :=
    fun R' ↦ TauCeti.Place.ramificationIdx_eq_one_of_constantCompositum_eq_top
      (k := K₀) hcomp_M₀ R'
  have hM_ram_E : ∀ R' : TauCeti.Place L M, TauCeti.Place.ramificationIdx E R' = 1 :=
    fun R' ↦ TauCeti.Place.ramificationIdx_eq_one_of_constantCompositum_eq_top (k := K) hcomp_E R'
  have hR'_M₀_val : ∀ (R' : TauCeti.Place L M) (z : M₀),
      R'.valuation (algebraMap M₀ M z) = (R'.restrict K₀ M₀).valuation z :=
    valuation_algebraMap_of_ramificationIdx_eq_one (k_F := K₀) hM_ram_M₀
  have hR'_E_val : ∀ (R' : TauCeti.Place L M) (w : E),
      R'.valuation (algebraMap E M w) = (R'.restrict K E).valuation w :=
    valuation_algebraMap_of_ramificationIdx_eq_one (k_F := K) hM_ram_E
  -- Step 2: Lift `P` to `R` over `M` and relate valuations on `K₀⟮x₀⟯` and `L⟮x_M⟯`
  have hp_ram_K₀ : ∀ p_M : TauCeti.Place L L⟮x_M⟯,
      letI : Algebra K₀⟮x₀⟯ L⟮x_M⟯ := ιx.toAlgebra
      TauCeti.Place.ramificationIdx K₀⟮x₀⟯ p_M = 1 := by
    intro p_M
    let _ : Algebra K₀⟮x₀⟯ L⟮x_M⟯ := ιx.toAlgebra
    have _ : IsScalarTower K₀ K₀⟮x₀⟯ L⟮x_M⟯ :=
      .of_algebraMap_eq fun c ↦ (ιx.commutes c).symm
    have hιx_spec : ((ιx ⟨x₀, IntermediateField.mem_adjoin_simple_self K₀ x₀⟩ :
        L⟮x_M⟯) : M) = x_M :=
      hιx_val _
    have hx_map : (algebraMap K₀⟮x₀⟯ L⟮x_M⟯
        ⟨x₀, IntermediateField.mem_adjoin_simple_self K₀ x₀⟩ : M) = x_M := by
      rw [RingHom.algebraMap_toAlgebra]
      exact hιx_spec
    exact adjoin_ramificationIdx_eq_one K₀ L K₀⟮x₀⟯ M x_M
      ⟨⟨x₀, IntermediateField.mem_adjoin_simple_self K₀ x₀⟩, hx_map⟩ hex_K₀x₀ p_M
  obtain ⟨R, hRP⟩ := TauCeti.Place.restrict_surjective_of_finiteDimensional hE_fun hM_fun P
  have hP_val_R : ∀ w : E, P.valuation w = R.valuation (algebraMap E M w) := by
    intro w
    rw [hR'_E_val R w]
    exact congrArg (fun Q : TauCeti.Place K E ↦ Q.valuation w) hRP.symm
  let R₀ : TauCeti.Place K₀ M₀ := R.restrict K₀ M₀
  let p_M : TauCeti.Place L L⟮x_M⟯ := R.restrict L L⟮x_M⟯
  let p₀ : TauCeti.Place K₀ K₀⟮x₀⟯ := R₀.restrict K₀ K₀⟮x₀⟯
  have hp_val_eq : ∀ z : K₀⟮x₀⟯, p_M.valuation (ιx z) = p₀.valuation z := by
    let _ : Algebra K₀⟮x₀⟯ L⟮x_M⟯ := ιx.toAlgebra
    have _ : IsScalarTower K₀ K₀⟮x₀⟯ L⟮x_M⟯ :=
      .of_algebraMap_eq fun c ↦ (ιx.commutes c).symm
    have _ : IsScalarTower K₀⟮x₀⟯ L⟮x_M⟯ M := ⟨fun z y m ↦ by
      show ((ιx z * y : L⟮x_M⟯) : M) * m = (z : M₀) • ((y : M) * m)
      rw [IntermediateField.coe_mul, hιx_val z, Algebra.smul_def, mul_assoc]⟩
    have hx_map : (algebraMap K₀⟮x₀⟯ L⟮x_M⟯
        ⟨x₀, IntermediateField.mem_adjoin_simple_self K₀ x₀⟩ : M) = x_M := by
      rw [RingHom.algebraMap_toAlgebra]
      exact hιx_val _
    have _ : FiniteDimensional K₀⟮x₀⟯ L⟮x_M⟯ :=
      adjoin_finiteDimensional K₀ L K₀⟮x₀⟯ M x_M
        ⟨⟨x₀, IntermediateField.mem_adjoin_simple_self K₀ x₀⟩, hx_map⟩
    have _ : Algebra.IsIntegral K₀⟮x₀⟯ L⟮x_M⟯ := Algebra.IsIntegral.of_finite _ _
    have _ : IsScalarTower K₀ L L⟮x_M⟯ :=
      .of_algebraMap_eq fun c ↦ Subtype.ext (IsScalarTower.algebraMap_apply K₀ L M c)
    have hp_rest : p_M.restrict K₀ K₀⟮x₀⟯ = p₀ := by
      rw [TauCeti.Place.restrict_eq_iff_integers_le]
      intro z hz
      rw [TauCeti.Place.mem_integers_restrict_iff, R₀.mem_integers_iff, ← hR'_M₀_val R] at hz
      dsimp only [p_M]
      rw [TauCeti.Place.mem_integers_restrict_iff, R.mem_integers_iff]
      rw [RingHom.algebraMap_toAlgebra]
      change R.valuation ((ιx z : L⟮x_M⟯) : M) ≤ 1
      rwa [hιx_val z]
    intro z
    have hval_trans :=
      valuation_algebraMap_of_ramificationIdx_eq_one (k_F := K₀) hp_ram_K₀ p_M z
    exact hval_trans.trans (by rw [hp_rest])
  -- Step 3: Fiber bounds and `hrun_R` reduction
  have htr_M' : ∀ u : M₀,
      Algebra.trace L⟮x_M⟯ M (algebraMap M₀ M u) =
        ιx.toRingHom (Algebra.trace K₀⟮x₀⟯ M₀ u) := by
    intro u
    dsimp only [x_M]
    exact htr_M u
  have hfiber_gen := fiber_hasseDerivFF_le
    K₀ M₀ x₀ hx₀ d L M hM_fun hx_M ιx.toRingHom b_M hb_M_eq htr_M' R p_M
  have hy₁_M_deriv_gen : ∀ n : ℕ, 1 ≤ n →
      R.valuation (hasseDerivFF L M hx_M n (algebraMap M₀ M d.y₁)) ≤
        WithZero.exp ((n : ℤ) * d.C₁) := by
    intro n hn
    rw [← hasseDerivFF_map_constantCompositum K₀ L M₀ M hx₀ hx_M₀_tr n d.y₁]
    rw [hR'_M₀_val R]
    have hroot_bd := hasseDerivFF_root_valuation_le
      hx₀ d.m d.hm d.c d.y₁ d.hy₁ d.H₁ d.hH₁_def d.hH₁_ne R₀
      (d.hKx R₀) (d.hKy1 R₀) (d.hKH R₀) d.hDc n hn
    refine hroot_bd.trans (WithZero.exp_le_exp.mpr ?_)
    rw [d.hC₁_def, Nat.cast_mul, Nat.cast_ofNat]
    have hA_nonneg : (0 : ℤ) ≤ ↑(d.K_H + d.D_c * d.K_x + d.m * d.K_y1) := Nat.cast_nonneg _
    omega
  have hy₁_R_gen : ∀ R' : TauCeti.Place L M,
      R'.valuation (algebraMap M₀ M d.y₁) ≤ WithZero.exp (d.K_y1 : ℤ) := by
    intro R'
    rw [hR'_M₀_val R']
    exact d.hKy1 (R'.restrict K₀ M₀)
  have hy₁_fin : 0 ≤ p_M.ord ⟨x_M, IntermediateField.mem_adjoin_simple_self L x_M⟩ →
      ∀ R' : TauCeti.Place L M, R'.restrict L L⟮x_M⟯ = p_M →
        R'.valuation (algebraMap M₀ M d.y₁) ≤ 1 :=
    fun hpx ↦ root_valuation_le_one_at_finite_place K₀ M₀ x₀ hx₀ d L M p_M hpx
  have hp₀_fin_of : 0 ≤ p_M.ord ⟨x_M, IntermediateField.mem_adjoin_simple_self L x_M⟩ →
      0 ≤ p₀.ord ⟨x₀, IntermediateField.mem_adjoin_simple_self K₀ x₀⟩ := by
    intro hpx
    have hx_img : ιx ⟨x₀, IntermediateField.mem_adjoin_simple_self K₀ x₀⟩ =
        ⟨x_M, IntermediateField.mem_adjoin_simple_self L x_M⟩ :=
      Subtype.ext (hιx_val _)
    rw [← p₀.mem_integers_iff_ord_nonneg, p₀.mem_integers_iff, ← hp_val_eq]
    rw [hx_img, ← p_M.mem_integers_iff]
    exact p_M.mem_integers_iff_ord_nonneg.mpr hpx
  have hrun_R : ∀ (C : ℕ) (hb : ∀ w_fib : M,
      (∀ R' : TauCeti.Place L M, R'.restrict L L⟮x_M⟯ = p_M → R'.valuation w_fib ≤ 1) →
      ∀ k : ℕ, 1 ≤ k →
        R.valuation (hasseDerivFF L M hx_M k w_fib) ≤ WithZero.exp ((k : ℤ) * C)),
      ∀ w : E, w ∈ P.integers → ∀ k : ℕ,
        P.valuation (hasseDerivFF K E hx k w) ≤ WithZero.exp ((k : ℤ) * C) := by
    intro C hb w hw k
    rw [hP_val_R, hasseDerivFF_map_constantCompositum K L E M hx hx_EM_tr k w]
    rw [hasseDerivFF_eq_of_eq hx_EM_tr hx_M hx_eq k (algebraMap E M w)]
    have hw_R : R.valuation (algebraMap E M w) ≤ 1 :=
      hP_val_R w ▸ P.mem_integers_iff.mp hw
    have hfib : ∀ w_fib : M,
        (∀ R' : TauCeti.Place L M,
          R'.restrict L L⟮x_M⟯ = p_M → R'.valuation w_fib ≤ 1) →
        ∀ k' : ℕ,
          R.valuation (hasseDerivFF L M hx_M k' w_fib) ≤
            WithZero.exp ((k' : ℤ) * C) := by
      intro w_fib hw_fib k'
      rcases Nat.eq_zero_or_pos k' with rfl | hk'
      · simpa using hw_fib R rfl
      · exact hb w_fib hw_fib k' hk'
    exact place_hasseDeriv_le_exp_of_fiber_bound L M hx_M R C hfib (algebraMap E M w) hw_R k
  -- Step 4: General `C_loc` bound and arbitrary-pole bound
  have hstmt1_fib := uniform_hasseDerivFF_general_bound
    K₀ M₀ x₀ hx₀ d L M hx_M ιx hιx_val b_M hM_deg R p_M rfl p₀ hp_val_eq
    hfiber_gen hy₁_M_deriv_gen hy₁_R_gen hy₁_fin hp₀_fin_of
  have hstmt1 : ∀ w : E, w ∈ P.integers → ∀ k : ℕ,
      P.valuation (hasseDerivFF K E hx k w) ≤ WithZero.exp ((k : ℤ) * d.C_loc) :=
    hrun_R d.C_loc hstmt1_fib
  have hstmt2 := arbitrary_pole_hasseDerivFF_le hx P d.C_loc hstmt1
  refine ⟨hstmt1, hstmt2, ?_⟩
  -- Step 5: Good-place unramifiedness and integrality
  rintro ⟨hxP, hqP⟩
  have hy₁_fin_R : 0 ≤ p_M.ord ⟨x_M, IntermediateField.mem_adjoin_simple_self L x_M⟩ →
      R.valuation (algebraMap M₀ M d.y₁) ≤ 1 :=
    fun hpx ↦ hy₁_fin hpx R rfl
  obtain ⟨hram_P, hx_R_ord, hpx_fin, hΔ₁_ord0, hy1_R₀_int, hH₁_val⟩ :=
    uniform_hasseDerivFF_good_ramificationIdx
      K₀ M₀ x₀ hx₀ d K L E M x hx hx_eq hex_Kx ιx hιx_val P R hRP
      (hM_ram_M₀ R) (hM_ram_E R) (hR'_M₀_val R) hP_val_R hy₁_fin_R hxP hqP
  refine ⟨hram_P, ?_⟩
  exact uniform_hasseDerivFF_good_integral
    K₀ M₀ x₀ hx₀ d K L E M x hx hx_M ιx b_M hM_deg P R R₀ p_M rfl p₀
    (hR'_M₀_val R) hp_val_eq hfiber_gen hy₁_fin (hrun_R 0)
    hx_R_ord hpx_fin hΔ₁_ord0 hy1_R₀_int hH₁_val

/-- **Good-place Taylor vanishing criterion**: at a good rational place `P` (`deg P = 1`,
`0 ≤ P.ord x`, `P.ord q_bad(x) = 0`), if `g ∈ P.integers` satisfies `P.valuation (D^{[k]} g) < 1`
for all `k < m_ord`, then `P.valuation g ≤ WithZero.exp (-(m_ord : ℤ))`. -/
private theorem taylor_vanishing_at_good_rational_place
    (K₀ M₀ : Type*) [Field K₀] [Field M₀] [Algebra K₀ M₀]
    (hM₀ : TauCeti.IsFunctionField K₀ M₀) (hex₀ : IsIntegrallyClosedIn K₀ M₀)
    (x₀ : M₀) (hx₀ : Transcendental K₀ x₀) [Algebra.IsSeparable K₀⟮x₀⟯ M₀]
    (d : UniformBaseData K₀ M₀ x₀ hx₀)
    (K L E M : Type*) [Field K] [Field L] [Field E] [Field M]
    [Algebra K₀ K] [Algebra K L] [Algebra K₀ L]
    [Algebra K₀ M] [Algebra K M] [Algebra L M] [Algebra M₀ M]
    [Algebra K E] [Algebra K₀ E] [Algebra E M]
    [IsScalarTower K L M] [IsScalarTower K₀ L M]
    [IsScalarTower K₀ K E] [IsScalarTower K E M] [IsScalarTower K₀ E M] [IsScalarTower K₀ M₀ M]
    [FiniteDimensional K₀ L] [Algebra.IsSeparable K₀ L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L]
    (hE_fun : TauCeti.IsFunctionField K E) (hex_E : IsIntegrallyClosedIn K E)
    (hcomp_M₀ : TauCeti.constantCompositum M₀ L M = ⊤)
    (hcomp_E : TauCeti.constantCompositum E L M = ⊤)
    (x : E) (hx : Transcendental K x)
    (hx_eq : algebraMap E M x = algebraMap M₀ M x₀)
    [FiniteDimensional K⟮x⟯ E] [Algebra.IsSeparable K⟮x⟯ E]
    (P : TauCeti.Place K E) (hPdeg : P.degree = 1)
    (hxP : 0 ≤ P.ord x) (hqP : P.ord (Polynomial.aeval x (d.q_bad.map (algebraMap K₀ K))) = 0)
    (m_ord : ℕ) :
    ∀ g : E, g ∈ P.integers →
      (∀ k : ℕ, k < m_ord → P.valuation (hasseDerivFF K E hx k g) < 1) →
      P.valuation g ≤ WithZero.exp (-(m_ord : ℤ)) := by
  have ⟨hram, hderiv_int⟩ := (uniform_hasseDerivFF_bounds K₀ M₀ hM₀ hex₀ x₀ hx₀ d K L E M
    hE_fun hex_E hcomp_M₀ hcomp_E x hx hx_eq P).2.2 ⟨hxP, hqP⟩
  obtain ⟨c_x, hπ_lt⟩ := (P.degree_eq_one_iff_forall_exists_valuation_sub_lt_one.mp hPdeg) x
    (P.mem_integers_iff_ord_nonneg.mpr hxP)
  let π_x : E := x - algebraMap K E c_x
  have hπ_ne : π_x ≠ 0 := fun h0 ↦
    hx ⟨Polynomial.X - Polynomial.C c_x, Polynomial.X_sub_C_ne_zero c_x, by simp [sub_eq_zero.mp h0]⟩
  have hπ_ord1 : 1 ≤ P.ord π_x := by
    rw [P.valuation_eq_exp_neg_ord hπ_ne, ← WithZero.exp_zero, WithZero.exp_lt_exp] at hπ_lt; omega
  have hπ_ord_le : P.ord π_x ≤ 1 := by
    let p := P.restrict K K⟮x⟯
    let π_ad : K⟮x⟯ := ⟨x, IntermediateField.mem_adjoin_simple_self K x⟩ - algebraMap K K⟮x⟯ c_x
    let e := RatFunc.algEquivOfTranscendental x hx
    have hπ_rf_eq : e.symm π_ad = algebraMap K[X] (RatFunc K) (Polynomial.X - Polynomial.C c_x) := by
      apply e.injective
      rw [AlgEquiv.apply_symm_apply, map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C,
        ← RatFunc.algebraMap_eq_C, map_sub, e.commutes]
      ext; simp [π_ad, e, RatFunc.algEquivOfTranscendental_X]
    have hord_p : p.ord π_ad ≤ 1 := by
      have hle := ratFunc_ord_algebraMap_le_natDegree (p := p.map e.symm) (Polynomial.X_sub_C_ne_zero c_x)
      rw [Polynomial.natDegree_X_sub_C, ← hπ_rf_eq, TauCeti.Place.ord_map] at hle
      simpa using hle
    have hord_P : P.ord π_x = p.ord π_ad := by
      change P.ord (algebraMap K⟮x⟯ E π_ad) = _
      rw [P.ord_algebraMap_restrict K K⟮x⟯, hram, Nat.cast_one, one_mul]
    omega
  have hπ_val : P.valuation π_x = WithZero.exp (-1 : ℤ) := by
    rw [P.valuation_eq_exp_neg_ord hπ_ne, le_antisymm hπ_ord_le hπ_ord1]
  have hshift_π : hasseShift K E hx π_x = PowerSeries.C π_x + PowerSeries.X := by
    dsimp only [π_x]; rw [map_sub, hasseShift_x, AlgHom.commutes, PowerSeries.algebraMap_apply, map_sub]; ring
  induction m_ord with
  | zero => intro g hg _; simpa using P.mem_integers_iff.mp hg
  | succ n ih =>
      intro g hg_int hk_lt
      rcases eq_or_ne g 0 with rfl | hg0
      · simp
      have hg_lt : P.valuation g < 1 := by simpa [hasseDerivFF] using hk_lt 0 (Nat.zero_lt_succ n)
      have hg_ord1 : 1 ≤ P.ord g := by
        rw [P.valuation_eq_exp_neg_ord hg0, ← WithZero.exp_zero, WithZero.exp_lt_exp] at hg_lt; omega
      let q : E := g / π_x
      have hgq : g = π_x * q := (mul_div_cancel₀ g hπ_ne).symm
      have hq_int : q ∈ P.integers := P.mem_integers_iff_ord_nonneg.mpr (by
        rw [P.ord_div hg0 hπ_ne]; omega)
      have hk_q : ∀ k : ℕ, k < n → P.valuation (hasseDerivFF K E hx k q) < 1 := fun k hk ↦ by
        have hcoeff := congrArg (PowerSeries.coeff (k + 1)) (by
          rw [hgq, map_mul, hshift_π] :
            hasseShift K E hx g = (PowerSeries.C π_x + PowerSeries.X) * hasseShift K E hx q)
        rw [add_mul, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul] at hcoeff
        change hasseDerivFF K E hx (k + 1) g =
          π_x * hasseDerivFF K E hx (k + 1) q + hasseDerivFF K E hx k q at hcoeff
        rw [eq_sub_of_add_eq' hcoeff.symm]
        refine (P.valuation.map_sub _ _).trans_lt (max_lt (hk_lt (k + 1) (by omega)) ?_)
        rw [Valuation.map_mul]
        exact (mul_le_mul_of_nonneg_left (P.mem_integers_iff.mp (hderiv_int q hq_int (k + 1)))
          zero_le).trans_lt (by simpa using hπ_lt)
      rw [hgq, Valuation.map_mul, hπ_val]
      refine (mul_le_mul_of_nonneg_left (ih q hq_int hk_q) zero_le).trans ?_
      rw [← WithZero.exp_add, WithZero.exp_le_exp]; push_cast; omega

end HasseBounds

section StepanovUpperBound

open TauCeti

private theorem card_support_le_degree_of_nonneg {k F : Type*} [Field k] [Field F] [Algebra k F]
    (hF : TauCeti.IsFunctionField k F) {D : TauCeti.Divisor k F} (hD : 0 ≤ D) :
    (D.support.card : ℤ) ≤ TauCeti.Divisor.degree D := by
  rw [TauCeti.Divisor.degree_eq_sum_support]
  calc (D.support.card : ℤ) = ∑ _P ∈ D.support, (1 : ℤ) := by simp
    _ ≤ ∑ P ∈ D.support, D.coeff P * (P.degree : ℤ) := Finset.sum_le_sum fun P hP ↦ by
        have h0 : 0 ≤ D.coeff P := TauCeti.AlgebraicGeometry.WeilDivisor.coeff_le_coeff hD P
        have hne : D.coeff P ≠ 0 := Finsupp.mem_support_iff.mp hP
        have hdeg : (1 : ℤ) ≤ P.degree := by exact_mod_cast P.one_le_degree_of_isFunctionField hF
        have h1 : 1 ≤ D.coeff P := by omega
        nlinarith

private theorem degree_principal_negPart_transcendental {k F : Type*} [Field k] [Field F] [Algebra k F]
    (hF : TauCeti.IsFunctionField k F) {x : F} (hx : Transcendental k x)
    [FiniteDimensional k⟮x⟯ F] [Algebra.IsSeparable k⟮x⟯ F] :
    TauCeti.Divisor.degree (TauCeti.Divisor.principal hF (Units.mk0 x hx.ne_zero))⁻ =
      (Module.finrank k⟮x⟯ F : ℤ) := by
  classical
  have _ : Algebra.IsIntegral k⟮x⟯ F := Algebra.IsIntegral.of_finite k⟮x⟯ F
  let e_x := RatFunc.algEquivOfTranscendental x hx
  have hcomm : ∀ c : k, e_x.toRingEquiv (algebraMap k (RatFunc k) c) =
      algebraMap k k⟮x⟯ (RingEquiv.refl k c) := fun c ↦ e_x.commutes c
  let τ := TauCeti.Place.equivOfRingEquiv (RingEquiv.refl k) e_x.toRingEquiv hcomm
  let p_inf : TauCeti.Place k k⟮x⟯ := τ (TauCeti.Place.infty k)
  have hp_deg : p_inf.degree = 1 :=
    (TauCeti.Place.degree_equivOfRingEquiv _ _ _ _).trans (TauCeti.Place.degree_infty k)
  have hX : e_x RatFunc.X = ⟨x, IntermediateField.mem_adjoin_simple_self k x⟩ :=
    Subtype.ext (RatFunc.algEquivOfTranscendental_X x hx)
  have hp_ord_x : p_inf.ord ⟨x, IntermediateField.mem_adjoin_simple_self k x⟩ = -1 := by
    rw [← hX]
    refine (TauCeti.Place.ord_equivOfRingEquiv (RingEquiv.refl k) e_x.toRingEquiv hcomm
      (TauCeti.Place.infty k) (e_x.toRingEquiv RatFunc.X)).trans ?_
    rw [RingEquiv.symm_apply_apply]; exact ratFunc_ord_infty_X k
  let S_inf : Finset (TauCeti.Place k F) :=
    (TauCeti.Place.finite_setOf_restrict_eq k k⟮x⟯ p_inf).toFinset
  have hS_inf : ∀ Q : TauCeti.Place k F, Q ∈ S_inf ↔ Q.restrict k k⟮x⟯ = p_inf := fun Q ↦ by simp [S_inf]
  let D_neg : TauCeti.Divisor k F := (TauCeti.Divisor.principal hF (Units.mk0 x hx.ne_zero))⁻
  have hcoeff_mem : ∀ Q ∈ S_inf, D_neg.coeff Q = (TauCeti.Place.ramificationIdx k⟮x⟯ Q : ℤ) := fun Q hQ ↦ by
    have hord : Q.ord x = -(TauCeti.Place.ramificationIdx k⟮x⟯ Q : ℤ) := by
      change Q.ord (algebraMap k⟮x⟯ F ⟨x, IntermediateField.mem_adjoin_simple_self k x⟩) = _
      rw [Q.ord_algebraMap_restrict k k⟮x⟯, (hS_inf Q).mp hQ, hp_ord_x, mul_neg_one]
    rw [TauCeti.AlgebraicGeometry.WeilDivisor.coeff_negPart, TauCeti.Divisor.coeff_principal,
      Units.val_mk0, hord, neg_neg]
    exact sup_eq_left.mpr (Nat.cast_nonneg _)
  have hcoeff_notMem : ∀ Q : TauCeti.Place k F, Q ∉ S_inf → D_neg.coeff Q = 0 := fun Q hQ ↦ by
    have hrf_ne : τ.symm (Q.restrict k k⟮x⟯) ≠ TauCeti.Place.infty k := fun h ↦
      mt (hS_inf Q).mpr hQ ((τ.apply_symm_apply _).symm.trans (by rw [h]))
    have hX_ord : 0 ≤ (τ.symm (Q.restrict k k⟮x⟯)).ord RatFunc.X :=
      (TauCeti.Place.mem_integers_iff_ord_nonneg _).mp <| by_contra fun hnot ↦
        hrf_ne (TauCeti.Place.X_notMem_integers_iff_eq_infty.mp hnot)
    have hx_sub_ord : 0 ≤ (Q.restrict k k⟮x⟯).ord ⟨x, IntermediateField.mem_adjoin_simple_self k x⟩ := by
      have h'' := TauCeti.Place.ord_equivOfRingEquiv (RingEquiv.refl k) e_x.toRingEquiv hcomm
        (τ.symm (Q.restrict k k⟮x⟯)) (e_x.toRingEquiv RatFunc.X)
      rw [τ.apply_symm_apply, RingEquiv.symm_apply_apply] at h''
      change (Q.restrict k k⟮x⟯).ord (e_x RatFunc.X) = _ at h''
      rw [hX] at h''; omega
    have hord_x : 0 ≤ Q.ord x := by
      change 0 ≤ Q.ord (algebraMap k⟮x⟯ F ⟨x, IntermediateField.mem_adjoin_simple_self k x⟩)
      rw [Q.ord_algebraMap_restrict k k⟮x⟯]
      exact mul_nonneg (Nat.cast_nonneg _) hx_sub_ord
    rw [TauCeti.AlgebraicGeometry.WeilDivisor.coeff_negPart, TauCeti.Divisor.coeff_principal, Units.val_mk0]
    exact sup_eq_right.mpr (neg_nonpos.mpr hord_x)
  have hsupp : D_neg.support = S_inf := by
    ext Q; rw [Finsupp.mem_support_iff]
    refine ⟨fun hne ↦ by_contra (mt (hcoeff_notMem Q) hne), fun hQ ↦ ?_⟩
    change D_neg.coeff Q ≠ 0
    rw [hcoeff_mem Q hQ]; exact_mod_cast (TauCeti.Place.ramificationIdx_pos k⟮x⟯ Q).ne'
  rw [TauCeti.Divisor.degree_eq_sum_support, hsupp]
  change ∑ Q ∈ S_inf, D_neg.coeff Q * (Q.degree : ℤ) = (Module.finrank k⟮x⟯ F : ℤ)
  have hsum_deg : ∑ Q ∈ S_inf, D_neg.coeff Q * (Q.degree : ℤ) =
      ((∑ Q ∈ S_inf, TauCeti.Place.ramificationIdx k⟮x⟯ Q *
        TauCeti.Place.relativeDegree k k⟮x⟯ Q : ℕ) : ℤ) := by
    push_cast; refine Finset.sum_congr rfl fun Q hQ ↦ ?_
    rw [hcoeff_mem Q hQ]; congr 1
    have hdeg_mul := TauCeti.Place.degree_eq_degree_restrict_mul_relativeDegree k k⟮x⟯ Q
    rw [(hS_inf Q).mp hQ, hp_deg, one_mul] at hdeg_mul; exact_mod_cast hdeg_mul
  rw [hsum_deg, TauCeti.Place.sum_ramificationIdx_mul_relativeDegree_eq_finrank_of_isSeparable
    k k⟮x⟯ p_inf hS_inf]

private theorem degree_principal_posPart_aeval_le {k F : Type*} [Field k] [Field F] [Algebra k F]
    (hF : TauCeti.IsFunctionField k F) {x : F} (hx : Transcendental k x)
    [FiniteDimensional k⟮x⟯ F] [Algebra.IsSeparable k⟮x⟯ F]
    (q : k[X]) (hq : q ≠ 0) :
    TauCeti.Divisor.degree
        (TauCeti.Divisor.principal hF
          (Units.mk0 (Polynomial.aeval x q) (fun h0 ↦ hx ⟨q, hq, h0⟩)))⁺ ≤
      (q.natDegree * Module.finrank k⟮x⟯ F : ℤ) := by
  have hq_ne : Polynomial.aeval x q ≠ 0 := fun h0 ↦ hx ⟨q, hq, h0⟩
  let P_q := TauCeti.Divisor.principal hF (Units.mk0 (Polynomial.aeval x q) hq_ne)
  let P_x := TauCeti.Divisor.principal hF (Units.mk0 x hx.ne_zero)
  have hdeg_eq : TauCeti.Divisor.degree P_q⁺ = TauCeti.Divisor.degree P_q⁻ := by
    have hsplit := TauCeti.AlgebraicGeometry.WeilDivisor.weightedDegree_posPart_sub_weightedDegree_negPart
      (fun P : TauCeti.Place k F ↦ (P.degree : ℤ)) P_q
    rw [← TauCeti.Divisor.degree_eq_weightedDegree P_q⁺,
      ← TauCeti.Divisor.degree_eq_weightedDegree P_q⁻,
      ← TauCeti.Divisor.degree_eq_weightedDegree P_q, TauCeti.Divisor.degree_principal hF] at hsplit
    linarith
  have hle_div : P_q⁻ ≤ (q.natDegree : ℤ) • P_x⁻ := by
    rw [TauCeti.AlgebraicGeometry.WeilDivisor.le_iff]; intro Q
    rw [TauCeti.AlgebraicGeometry.WeilDivisor.coeff_zsmul,
      TauCeti.AlgebraicGeometry.WeilDivisor.coeff_negPart,
      TauCeti.AlgebraicGeometry.WeilDivisor.coeff_negPart,
      TauCeti.Divisor.coeff_principal, TauCeti.Divisor.coeff_principal,
      Units.val_mk0, Units.val_mk0]
    by_cases hQx : 0 ≤ Q.ord x
    · have hQq : 0 ≤ Q.ord (Polynomial.aeval x q) :=
        Q.mem_integers_iff_ord_nonneg.mp (Q.mem_integers_iff.mpr (valuation_aeval_le_one_of_ord_nonneg Q hQx q))
      rw [sup_eq_right.mpr (neg_nonpos.mpr hQq)]
      exact mul_nonneg (Nat.cast_nonneg _) le_sup_right
    · have hval_x : 1 ≤ Q.valuation x := by
        rw [Q.valuation_eq_exp_neg_ord hx.ne_zero, ← WithZero.exp_zero, WithZero.exp_le_exp]; omega
      have hq_val : Q.valuation (Polynomial.aeval x q) ≤
          WithZero.exp ((q.natDegree : ℤ) * -Q.ord x) := by
        rw [Polynomial.aeval_eq_sum_range]
        refine place_valuation_sum_le Q _ _ fun i hi ↦ ?_
        rw [Algebra.smul_def, Valuation.map_mul, map_pow]
        have hx_pow : (Q.valuation x) ^ i ≤ WithZero.exp ((q.natDegree : ℤ) * -Q.ord x) := by
          calc (Q.valuation x) ^ i ≤ (Q.valuation x) ^ q.natDegree :=
                pow_le_pow_right₀ hval_x (by have := Finset.mem_range.mp hi; omega)
            _ = WithZero.exp ((q.natDegree : ℤ) * -Q.ord x) := by
                rw [Q.valuation_eq_exp_neg_ord hx.ne_zero, ← WithZero.exp_nsmul, nsmul_eq_mul]
        exact (mul_le_mul' (Q.mem_integers_iff.mp (Q.algebraMap_mem_integers _)) hx_pow).trans (by simp)
      have hord_ge := neg_le_ord_of_valuation_le_exp Q hq_ne hq_val
      have hsub_le : -Q.ord (Polynomial.aeval x q) ≤ (q.natDegree : ℤ) * (-Q.ord x ⊔ 0) := by
        rw [sup_eq_left.mpr (by omega : 0 ≤ -Q.ord x)]; linarith
      exact sup_le hsub_le (mul_nonneg (Nat.cast_nonneg _) le_sup_right)
  have hdeg_le := TauCeti.AlgebraicGeometry.WeilDivisor.weightedDegree_le_of_le
    (fun P : TauCeti.Place k F ↦ Nat.cast_nonneg P.degree) hle_div
  rw [← TauCeti.Divisor.degree_eq_weightedDegree P_q⁻,
    ← TauCeti.Divisor.degree_eq_weightedDegree ((q.natDegree : ℤ) • P_x⁻),
    TauCeti.Divisor.degree_zsmul, degree_principal_negPart_transcendental hF hx] at hdeg_le
  simpa [P_q, Nat.cast_mul, hdeg_eq] using hdeg_le

private theorem cardDegOnePlaces_le_finrank_mul {k F : Type*} [Field k] [Finite k] [Field F]
    [Algebra k F] (hF : TauCeti.IsFunctionField k F) {x : F} (hx : Transcendental k x)
    [FiniteDimensional k⟮x⟯ F] [Algebra.IsSeparable k⟮x⟯ F] :
    cardDegOnePlaces k F ≤ Module.finrank k⟮x⟯ F * (Nat.card k + 1) := by
  classical
  have _ : Algebra.IsIntegral k⟮x⟯ F := Algebra.IsIntegral.of_finite k⟮x⟯ F
  have _ : Finite {P : TauCeti.Place k F // P.degree = 1} := (finite_setOf_degree_eq_one k F hF).to_subtype
  have _ : Finite {p : TauCeti.Place k k⟮x⟯ // p.degree = 1} :=
    (finite_setOf_degree_eq_one k k⟮x⟯ hx.isFunctionField_adjoin).to_subtype
  let _ := Fintype.ofFinite {P : TauCeti.Place k F // P.degree = 1}
  let _ := Fintype.ofFinite {p : TauCeti.Place k k⟮x⟯ // p.degree = 1}
  let f_res : {P : TauCeti.Place k F // P.degree = 1} → {p : TauCeti.Place k k⟮x⟯ // p.degree = 1} :=
    fun P ↦ ⟨P.1.restrict k k⟮x⟯, by
      have hm := TauCeti.Place.degree_eq_degree_restrict_mul_relativeDegree k k⟮x⟯ P.1
      have hpos := TauCeti.Place.one_le_relativeDegree k k⟮x⟯ P.1
      rw [P.2] at hm; nlinarith⟩
  have hfib_le : ∀ p : {p : TauCeti.Place k k⟮x⟯ // p.degree = 1},
      Fintype.card {P : {P : TauCeti.Place k F // P.degree = 1} // f_res P = p} ≤
        Module.finrank k⟮x⟯ F := fun p ↦ by
    let s : Finset (TauCeti.Place k F) := (TauCeti.Place.finite_setOf_restrict_eq k k⟮x⟯ p.1).toFinset
    have hs : ∀ Q : TauCeti.Place k F, Q ∈ s ↔ Q.restrict k k⟮x⟯ = p.1 := fun Q ↦ by simp [s]
    have hsum := TauCeti.Place.sum_ramificationIdx_mul_relativeDegree_eq_finrank_of_isSeparable
      k k⟮x⟯ p.1 hs
    have hs_card : s.card ≤ Module.finrank k⟮x⟯ F := by
      rw [← hsum]
      calc s.card = ∑ _Q ∈ s, 1 := by simp
        _ ≤ ∑ Q ∈ s, TauCeti.Place.ramificationIdx k⟮x⟯ Q * TauCeti.Place.relativeDegree k k⟮x⟯ Q :=
            Finset.sum_le_sum fun Q _ ↦ Nat.mul_pos (TauCeti.Place.ramificationIdx_pos k⟮x⟯ Q)
              (TauCeti.Place.one_le_relativeDegree k k⟮x⟯ Q)
    have hinj : Function.Injective (fun Q : {P : {P : TauCeti.Place k F // P.degree = 1} //
        f_res P = p} ↦ (⟨Q.1.1, (hs Q.1.1).mpr (congrArg Subtype.val Q.2)⟩ : s)) :=
      fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (fun x : s ↦ (x : TauCeti.Place k F)) h))
    exact (by simpa using Fintype.card_le_of_injective _ hinj : _ ≤ s.card).trans hs_card
  have hcard_Kx : Fintype.card {p : TauCeti.Place k k⟮x⟯ // p.degree = 1} = Nat.card k + 1 := by
    rw [← Nat.card_eq_fintype_card, ← cardDegOnePlaces_def,
      cardDegOnePlaces_congr (RatFunc.algEquivOfTranscendental x hx).symm, cardDegOnePlaces_ratFunc]
  rw [cardDegOnePlaces_def, Nat.card_eq_fintype_card,
    Fintype.card_congr (Equiv.sigmaFiberEquiv f_res).symm, Fintype.card_sigma]
  exact (Finset.sum_le_sum fun p _ ↦ hfib_le p).trans (by
    simp [Finset.sum_const, smul_eq_mul, hcard_Kx, mul_comm])

private theorem stepanov_arith_gap (g C_rhs L_ord Q : ℕ)
    (hL_ge : C_rhs + 3 * g + 6 + 2 * g + 10 ≤ L_ord) (hL_sq_le : L_ord ^ 2 ≤ Q) :
    L_ord * (L_ord + (C_rhs + 3 * g + 6) + Q + L_ord * C_rhs) <
      (L_ord + (C_rhs + 3 * g + 6) + 1 - 2 * g) * (Q - 2 * g) := by
  set C₀ := C_rhs + 3 * g + 6
  have h4 : L_ord * L_ord ≤ Q := by simpa [Nat.pow_two] using hL_sq_le
  have h1 : (L_ord : ℤ) * C₀ ≤ Q := by exact_mod_cast (Nat.mul_le_mul_left L_ord (by omega)).trans h4
  have h2 : (L_ord : ℤ) * (2 * g) ≤ Q := by exact_mod_cast (Nat.mul_le_mul_left L_ord (by omega)).trans h4
  have h3 : ((C₀ : ℤ) + 1) * (2 * g) ≤ Q := by exact_mod_cast (Nat.mul_le_mul (by omega) (by omega)).trans h4
  have h4z : (L_ord : ℤ) * L_ord ≤ Q := by exact_mod_cast h4
  have hQz : (100 : ℤ) ≤ Q := by exact_mod_cast (by nlinarith [show 10 ≤ L_ord by omega] : 100 ≤ Q)
  have h2gQ : 2 * g ≤ Q := by nlinarith [show 1 ≤ L_ord by omega]
  zify [h2gQ, show 2 * g ≤ L_ord + C₀ + 1 by omega]
  have hLL_C : (L_ord : ℤ) * (L_ord * C_rhs) ≤ Q * C_rhs := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h4z (Nat.cast_nonneg _)
  have hQg : (0 : ℤ) ≤ (Q : ℤ) * g := by positivity
  have hgg : (0 : ℤ) ≤ (g : ℤ) * g := by positivity
  have hC0 : (C₀ : ℤ) = (C_rhs : ℤ) + 3 * g + 6 := by dsimp only [C₀]; push_cast; ring
  have hLHS : (L_ord : ℤ) * (L_ord + C₀ + Q + L_ord * C_rhs) =
      (L_ord : ℤ) * L_ord + L_ord * C₀ + L_ord * Q + L_ord * (L_ord * C_rhs) := by ring
  have hRHS : ((L_ord : ℤ) + C₀ + 1 - 2 * g) * (Q - 2 * g) =
      (L_ord : ℤ) * Q + (C_rhs : ℤ) * Q + (Q : ℤ) * g + 7 * Q -
        (L_ord : ℤ) * (2 * g) - ((C₀ : ℤ) + 1) * (2 * g) + 4 * ((g : ℤ) * g) := by
    rw [hC0]; ring
  rw [hLHS, hRHS]; linarith

private theorem stepanov_real_bound (Q C₀ B_deg S_rat S_good S_bad L_ord r s : ℕ)
    (C : ℝ) (hQ_pos : 1 ≤ Q) (hL_pos : 1 ≤ L_ord)
    (hL_sq_le : L_ord ^ 2 ≤ Q) (hQ_lt_sq : Q < (L_ord + 1) ^ 2)
    (hr_le : r ≤ L_ord + C₀) (hs_le : s ≤ Q)
    (hS_part : S_rat = S_good + S_bad) (hS_bad_le : S_bad ≤ 1 + B_deg)
    (hgood_mul_L : S_good * L_ord ≤ Q * r + s)
    (hC_ge : ((B_deg + 3 * (C₀ + 1) : ℕ) : ℝ) ≤ C) :
    (S_rat : ℝ) ≤ (Q : ℝ) + 1 + C * Real.sqrt (Q : ℝ) := by
  have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt (Q : ℝ) :=
    Real.sqrt_one ▸ Real.sqrt_le_sqrt (by exact_mod_cast hQ_pos)
  have hL_pos_real : (0 : ℝ) < (L_ord : ℝ) := by exact_mod_cast hL_pos
  have hL_le_sqrt : (L_ord : ℝ) ≤ Real.sqrt (Q : ℝ) :=
    Real.sqrt_sq (Nat.cast_nonneg L_ord) ▸ Real.sqrt_le_sqrt (by exact_mod_cast hL_sq_le)
  have hQ_div_L : (Q : ℝ) / (L_ord : ℝ) ≤ Real.sqrt (Q : ℝ) + 2 := by
    rw [div_le_iff₀ hL_pos_real]
    have hQ_le_nat : Q ≤ L_ord * (L_ord + 2) := by
      have : (L_ord + 1) ^ 2 = L_ord * (L_ord + 2) + 1 := by ring
      omega
    exact (by exact_mod_cast hQ_le_nat : (Q : ℝ) ≤ (L_ord : ℝ) * ((L_ord : ℝ) + 2)).trans
      (by rw [mul_comm (Real.sqrt (Q : ℝ) + 2)]; gcongr)
  have hr_real : (Q * r + s : ℝ) ≤ (Q : ℝ) * (L_ord : ℝ) + ((C₀ + 1 : ℕ) : ℝ) * (Q : ℝ) := by
    exact_mod_cast (by nlinarith [hQ_pos, hr_le, hs_le] : Q * r + s ≤ Q * L_ord + (C₀ + 1) * Q)
  have hdiv : (S_good : ℝ) ≤ ((Q : ℝ) * (L_ord : ℝ) + ((C₀ + 1 : ℕ) : ℝ) * (Q : ℝ)) / (L_ord : ℝ) :=
    (le_div_iff₀ hL_pos_real).mpr
      ((by exact_mod_cast hgood_mul_L : (S_good : ℝ) * (L_ord : ℝ) ≤ (Q * r + s : ℝ)).trans hr_real)
  have hgood_real : (S_good : ℝ) ≤ (Q : ℝ) + 3 * ((C₀ + 1 : ℕ) : ℝ) * Real.sqrt (Q : ℝ) := by
    calc (S_good : ℝ)
        ≤ ((Q : ℝ) * (L_ord : ℝ) + ((C₀ + 1 : ℕ) : ℝ) * (Q : ℝ)) / (L_ord : ℝ) := hdiv
      _ = (Q : ℝ) + ((C₀ + 1 : ℕ) : ℝ) * ((Q : ℝ) / (L_ord : ℝ)) := by field_simp [hL_pos_real.ne']
      _ ≤ (Q : ℝ) + ((C₀ + 1 : ℕ) : ℝ) * (Real.sqrt (Q : ℝ) + 2) := by gcongr
      _ ≤ (Q : ℝ) + ((C₀ + 1 : ℕ) : ℝ) * (Real.sqrt (Q : ℝ) + 2 * Real.sqrt (Q : ℝ)) := by gcongr; linarith
      _ = (Q : ℝ) + 3 * ((C₀ + 1 : ℕ) : ℝ) * Real.sqrt (Q : ℝ) := by ring
  calc (S_rat : ℝ) = (S_good : ℝ) + (S_bad : ℝ) := by rw [hS_part]; push_cast; ring
    _ ≤ ((Q : ℝ) + 3 * ((C₀ + 1 : ℕ) : ℝ) * Real.sqrt (Q : ℝ)) + ((1 + B_deg : ℕ) : ℝ) := by gcongr
    _ = (Q : ℝ) + 1 + ((B_deg : ℝ) * 1 + 3 * ((C₀ + 1 : ℕ) : ℝ) * Real.sqrt (Q : ℝ)) := by push_cast; ring
    _ ≤ (Q : ℝ) + 1 + ((B_deg : ℝ) * Real.sqrt (Q : ℝ) + 3 * ((C₀ + 1 : ℕ) : ℝ) * Real.sqrt (Q : ℝ)) := by gcongr
    _ = (Q : ℝ) + 1 + ((B_deg + 3 * (C₀ + 1) : ℕ) : ℝ) * Real.sqrt (Q : ℝ) := by push_cast; ring
    _ ≤ (Q : ℝ) + 1 + C * Real.sqrt (Q : ℝ) := by gcongr

private theorem stepanov_term_mem_riemannRoch
    (K₀ M₀ : Type*) [Field K₀] [Field M₀] [Algebra K₀ M₀]
    (hM₀ : TauCeti.IsFunctionField K₀ M₀) (hex₀ : IsIntegrallyClosedIn K₀ M₀)
    (x₀ : M₀) (hx₀ : Transcendental K₀ x₀) [Algebra.IsSeparable K₀⟮x₀⟯ M₀]
    (d : UniformBaseData K₀ M₀ x₀ hx₀)
    (K L E M : Type*) [Field K] [Field L] [Field E] [Field M]
    [Algebra K₀ K] [Algebra K L] [Algebra K₀ L]
    [Algebra K₀ M] [Algebra K M] [Algebra L M] [Algebra M₀ M]
    [Algebra K E] [Algebra K₀ E] [Algebra E M]
    [IsScalarTower K L M] [IsScalarTower K₀ L M]
    [IsScalarTower K₀ K E] [IsScalarTower K E M] [IsScalarTower K₀ E M] [IsScalarTower K₀ M₀ M]
    [FiniteDimensional K₀ L] [Algebra.IsSeparable K₀ L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L]
    (hE_fun : TauCeti.IsFunctionField K E) (hex_E : IsIntegrallyClosedIn K E)
    (hcomp_M₀ : TauCeti.constantCompositum M₀ L M = ⊤)
    (hcomp_E : TauCeti.constantCompositum E L M = ⊤)
    (x : E) (hx : Transcendental K x)
    (hx_eq : algebraMap E M x = algebraMap M₀ M x₀)
    [FiniteDimensional K⟮x⟯ E] [Algebra.IsSeparable K⟮x⟯ E]
    (P_inf : TauCeti.Place K E) (r s L_ord : ℕ)
    (q_E : E) (hqE_def : q_E = Polynomial.aeval x (d.q_bad.map (algebraMap K₀ K)))
    (hqE_ne : q_E ≠ 0)
    (D_x_neg : TauCeti.Divisor K E)
    (hDx_def : D_x_neg = (TauCeti.Divisor.principal hE_fun (Units.mk0 x hx.ne_zero))⁻)
    (D_q_pos : TauCeti.Divisor K E)
    (hDq_def : D_q_pos = (TauCeti.Divisor.principal hE_fun (Units.mk0 q_E hqE_ne))⁺)
    (D_target : TauCeti.Divisor K E)
    (hDt_def : D_target = ((r + s + L_ord * (d.C_loc + 1) : ℕ) : ℤ) •
        TauCeti.AlgebraicGeometry.WeilDivisor.ofPoint P_inf +
      ((L_ord * d.C_loc : ℕ) : ℤ) • (D_x_neg + D_q_pos))
    (hD_nonneg : 0 ≤ D_target)
    {u_el v_el : E} {k : ℕ} (hk : k ≤ L_ord)
    (hu_val : P_inf.valuation u_el ≤ WithZero.exp (r : ℤ))
    (hv_val : P_inf.valuation v_el ≤ WithZero.exp (s : ℤ))
    (hu_other : ∀ Q_pl : TauCeti.Place K E, Q_pl ≠ P_inf → 0 ≤ Q_pl.ord u_el)
    (hv_other : ∀ Q_pl : TauCeti.Place K E, Q_pl ≠ P_inf → 0 ≤ Q_pl.ord v_el) :
    u_el * hasseDerivFF K E hx k v_el ∈ TauCeti.riemannRochSpace D_target := by
  rw [TauCeti.mem_riemannRochSpace_iff]
  intro Q_pl
  rcases eq_or_ne Q_pl P_inf with rfl | hQP
  · have hdv_val := (uniform_hasseDerivFF_bounds K₀ M₀ hM₀ hex₀ x₀ hx₀ d K L E M hE_fun hex_E
      hcomp_M₀ hcomp_E x hx hx_eq Q_pl).2.1 v_el (s : ℤ) hv_val k
    rw [Valuation.map_mul]
    refine (mul_le_mul' hu_val hdv_val).trans ?_
    rw [← WithZero.exp_add, WithZero.exp_le_exp]
    have hmul := mul_le_mul_of_nonneg_right (by exact_mod_cast hk : (k : ℤ) ≤ L_ord)
      (by positivity : (0 : ℤ) ≤ d.C_loc + 1)
    have hnon_div : (0 : TauCeti.Divisor K E) ≤ D_x_neg + D_q_pos := by
      rw [hDx_def, hDq_def]; exact add_nonneg (posPart_nonneg (-_)) (posPart_nonneg _)
    have hnon : 0 ≤ ((L_ord * d.C_loc : ℕ) : ℤ) * (D_x_neg + D_q_pos).coeff Q_pl :=
      mul_nonneg (Nat.cast_nonneg _) (TauCeti.AlgebraicGeometry.WeilDivisor.coeff_le_coeff hnon_div Q_pl)
    rw [hDt_def, TauCeti.AlgebraicGeometry.WeilDivisor.coeff_add,
      TauCeti.AlgebraicGeometry.WeilDivisor.coeff_zsmul,
      TauCeti.AlgebraicGeometry.WeilDivisor.coeff_ofPoint_self, mul_one,
      TauCeti.AlgebraicGeometry.WeilDivisor.coeff_zsmul]
    push_cast at hnon ⊢; linarith
  · have hu_int : Q_pl.valuation u_el ≤ 1 :=
      Q_pl.mem_integers_iff.mp (Q_pl.mem_integers_iff_ord_nonneg.mpr (hu_other Q_pl hQP))
    have hv_int : v_el ∈ Q_pl.integers := Q_pl.mem_integers_iff_ord_nonneg.mpr (hv_other Q_pl hQP)
    have hbounds := uniform_hasseDerivFF_bounds K₀ M₀ hM₀ hex₀ x₀ hx₀ d K L E M hE_fun hex_E
      hcomp_M₀ hcomp_E x hx hx_eq Q_pl
    rw [Valuation.map_mul]
    by_cases hgood : 0 ≤ Q_pl.ord x ∧ Q_pl.ord q_E = 0
    · have hdv_int := Q_pl.mem_integers_iff.mp
        ((hbounds.2.2 (by simpa [hqE_def] using hgood)).2 v_el hv_int k)
      exact (mul_le_mul' hu_int hdv_int).trans (by
        simpa using WithZero.exp_le_exp.mpr
          (TauCeti.AlgebraicGeometry.WeilDivisor.coeff_le_coeff hD_nonneg Q_pl))
    · have hbad_ge1 : 1 ≤ (D_x_neg + D_q_pos).coeff Q_pl := by
        rw [TauCeti.AlgebraicGeometry.WeilDivisor.coeff_add]
        by_cases hxQ : 0 ≤ Q_pl.ord x
        · have hq_nonneg : 0 ≤ Q_pl.ord q_E := Q_pl.mem_integers_iff_ord_nonneg.mp
            (Q_pl.mem_integers_iff.mpr (hqE_def ▸ valuation_aeval_le_one_of_ord_nonneg Q_pl hxQ _))
          have hq_ne0 : Q_pl.ord q_E ≠ 0 := fun h0 ↦ hgood ⟨hxQ, h0⟩
          have hDq : 1 ≤ D_q_pos.coeff Q_pl := by
            rw [hDq_def, TauCeti.AlgebraicGeometry.WeilDivisor.coeff_posPart,
              TauCeti.Divisor.coeff_principal, Units.val_mk0]; exact le_trans (by omega) le_sup_left
          have hDx_nn : (0 : TauCeti.Divisor K E) ≤ D_x_neg := by
            rw [hDx_def]; exact posPart_nonneg (-_)
          have hDx := TauCeti.AlgebraicGeometry.WeilDivisor.coeff_le_coeff hDx_nn Q_pl
          simp only [TauCeti.AlgebraicGeometry.WeilDivisor.coeff_zero] at hDx
          omega
        · have hDx : 1 ≤ D_x_neg.coeff Q_pl := by
            rw [hDx_def, TauCeti.AlgebraicGeometry.WeilDivisor.coeff_negPart,
              TauCeti.Divisor.coeff_principal, Units.val_mk0]; exact le_trans (by omega) le_sup_left
          have hDq_nn : (0 : TauCeti.Divisor K E) ≤ D_q_pos := by
            rw [hDq_def]; exact posPart_nonneg _
          have hDq := TauCeti.AlgebraicGeometry.WeilDivisor.coeff_le_coeff hDq_nn Q_pl
          simp only [TauCeti.AlgebraicGeometry.WeilDivisor.coeff_zero] at hDq
          omega
      have hk_le : (k : ℤ) * d.C_loc ≤ D_target.coeff Q_pl := by
        rw [hDt_def, TauCeti.AlgebraicGeometry.WeilDivisor.coeff_add,
          TauCeti.AlgebraicGeometry.WeilDivisor.coeff_zsmul,
          TauCeti.AlgebraicGeometry.WeilDivisor.coeff_ofPoint_of_ne hQP, mul_zero,
          zero_add, TauCeti.AlgebraicGeometry.WeilDivisor.coeff_zsmul]
        have h1 := mul_le_mul_of_nonneg_right (by exact_mod_cast hk : (k : ℤ) ≤ L_ord) (Nat.cast_nonneg d.C_loc)
        have h2 := mul_le_mul_of_nonneg_left hbad_ge1 (Nat.cast_nonneg (L_ord * d.C_loc))
        push_cast at h2 ⊢; nlinarith
      exact (mul_le_mul' hu_int (hbounds.1 v_el hv_int k)).trans
        (by simpa using WithZero.exp_le_exp.mpr hk_le)

private theorem stepanov_exists_kernel_coeffs
    {K E : Type*} [Field K] [Field E] [Algebra K E]
    (hE_fun : TauCeti.IsFunctionField K E) {x : E} (hx : Transcendental K x)
    [FiniteDimensional K⟮x⟯ E] [Algebra.IsSeparable K⟮x⟯ E]
    (S_u S_v : Finset ℕ) (u : S_u → E) (v : S_v → E)
    (D_target : TauCeti.Divisor K E) (L_ord : ℕ)
    (hterm_mem : ∀ (i : S_u) (j : S_v) (k : Fin L_ord),
      u i * hasseDerivFF K E hx k.1 (v j) ∈ TauCeti.riemannRochSpace D_target)
    (hdim_lt : L_ord * TauCeti.Divisor.dim D_target < S_u.card * S_v.card) :
    ∃ c : S_u × S_v → K, c ≠ 0 ∧
      ∀ k : Fin L_ord,
        ∑ ij : S_u × S_v, c ij • (u ij.1 * hasseDerivFF K E hx k.1 (v ij.2)) = 0 := by
  classical
  let ι_dom := S_u × S_v
  let Ψ : (ι_dom → K) →ₗ[K] (Fin L_ord → TauCeti.riemannRochSpace D_target) :=
    { toFun := fun c k ↦
        ∑ ij : ι_dom, c ij • (⟨u ij.1 * hasseDerivFF K E hx k.1 (v ij.2),
          hterm_mem ij.1 ij.2 k⟩ : TauCeti.riemannRochSpace D_target)
      map_add' := fun _ _ ↦ funext fun _ ↦ Subtype.ext (by simp [add_smul, Finset.sum_add_distrib])
      map_smul' := fun _ _ ↦ funext fun _ ↦ Subtype.ext (by simp [mul_smul, Finset.smul_sum]) }
  have _ := TauCeti.finiteDimensional_riemannRochSpace hE_fun D_target
  have hfin_lt : Module.finrank K (Fin L_ord → TauCeti.riemannRochSpace D_target) <
      Module.finrank K (ι_dom → K) := by
    simp only [ι_dom, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, Module.finrank_self, mul_one, Fintype.card_prod,
      Fintype.card_coe, ← TauCeti.Divisor.dim_def]
    exact hdim_lt
  have hrk := LinearMap.finrank_range_add_finrank_ker Ψ
  have hrg_le := Submodule.finrank_le (LinearMap.range Ψ)
  have hker_ne : LinearMap.ker Ψ ≠ ⊥ := fun hbot ↦ by
    have : 0 < Module.finrank K (LinearMap.ker Ψ) := by omega
    rw [hbot, finrank_bot] at this; omega
  obtain ⟨c, hc_ker, hc_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  exact ⟨c, hc_ne, fun k ↦ by simpa [Ψ] using congrArg (fun f ↦ (f k : E)) (LinearMap.mem_ker.mp hc_ker)⟩

private theorem stepanov_S_bad_card_le
    {K E : Type*} [Field K] [Field E] [Algebra K E] [DecidableEq (TauCeti.Place K E)]
    (hE_fun : TauCeti.IsFunctionField K E) {x : E} (hx : Transcendental K x)
    (P_inf : TauCeti.Place K E) (S_rat_E S_good : Finset (TauCeti.Place K E))
    (q_K : K[X]) (q_E : E) (hqE_def : q_E = Polynomial.aeval x q_K) (hqE_ne : q_E ≠ 0)
    (hS_good_mem : ∀ P : TauCeti.Place K E,
      P ∈ S_good ↔ P ∈ S_rat_E ∧ P ≠ P_inf ∧ 0 ≤ P.ord x ∧ P.ord q_E = 0)
    (D_x_neg D_q_pos : TauCeti.Divisor K E)
    (hDx_def : D_x_neg = (TauCeti.Divisor.principal hE_fun (Units.mk0 x hx.ne_zero))⁻)
    (hDq_def : D_q_pos = (TauCeti.Divisor.principal hE_fun (Units.mk0 q_E hqE_ne))⁺)
    (m q_natDeg : ℕ)
    (hDx_deg : TauCeti.Divisor.degree D_x_neg = (m : ℤ))
    (hDq_deg : TauCeti.Divisor.degree D_q_pos ≤ (q_natDeg * m : ℤ)) :
    (S_rat_E \ S_good).card ≤ 1 + (1 + q_natDeg) * m := by
  let S_bad := S_rat_E \ S_good
  have hsub : S_bad ⊆ insert P_inf (D_x_neg.support ∪ D_q_pos.support) := by
    intro P hP
    rw [Finset.mem_sdiff, hS_good_mem] at hP
    rw [Finset.mem_insert, Finset.mem_union]
    by_cases hPinf : P = P_inf
    · exact Or.inl hPinf
    · right
      have hbad : ¬ (0 ≤ P.ord x ∧ P.ord q_E = 0) := fun h ↦ hP.2 ⟨hP.1, hPinf, h⟩
      by_cases hxP : 0 ≤ P.ord x
      · right
        have hq_nonneg := P.mem_integers_iff_ord_nonneg.mp
          (P.mem_integers_iff.mpr (hqE_def ▸ valuation_aeval_le_one_of_ord_nonneg P hxP q_K))
        have hq_pos : 0 < P.ord q_E := by have : P.ord q_E ≠ 0 := fun h0 ↦ hbad ⟨hxP, h0⟩; omega
        rw [Finsupp.mem_support_iff]; change D_q_pos.coeff P ≠ 0
        rw [hDq_def, TauCeti.AlgebraicGeometry.WeilDivisor.coeff_posPart, TauCeti.Divisor.coeff_principal,
          Units.val_mk0]; omega
      · left; rw [Finsupp.mem_support_iff]; change D_x_neg.coeff P ≠ 0
        rw [hDx_def, TauCeti.AlgebraicGeometry.WeilDivisor.coeff_negPart, TauCeti.Divisor.coeff_principal,
          Units.val_mk0]; omega
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_insert_le P_inf (D_x_neg.support ∪ D_q_pos.support)
  have h3 := Finset.card_union_le D_x_neg.support D_q_pos.support
  have hDx_card : (D_x_neg.support.card : ℤ) ≤ m :=
    (card_support_le_degree_of_nonneg hE_fun (hDx_def ▸ posPart_nonneg (-_))).trans hDx_deg.le
  have hDq_card : (D_q_pos.support.card : ℤ) ≤ q_natDeg * m :=
    (card_support_le_degree_of_nonneg hE_fun (hDq_def ▸ posPart_nonneg _)).trans hDq_deg
  have hB_eq : (1 + q_natDeg) * m = m + q_natDeg * m := by ring
  change S_bad.card ≤ 1 + (1 + q_natDeg) * m; omega

private theorem stepanov_phi_ne_and_inf
    {K E : Type*} [Field K] [Field E] [Algebra K E]
    (P_inf : TauCeti.Place K E) (Q r s : ℕ) (hs_lt_Q : s < Q)
    (S_u S_v : Finset ℕ) (u : S_u → E) (v : S_v → E) (c : S_u × S_v → K) (hc_ne : c ≠ 0)
    (hu_spec : ∀ i : S_u, u i ≠ 0 ∧ P_inf.ord (u i) = -(i.1 : ℤ) ∧ i.1 ≤ r)
    (hv_spec : ∀ j : S_v, v j ≠ 0 ∧ P_inf.ord (v j) = -(j.1 : ℤ) ∧ j.1 ≤ s) :
    let Φ : E := ∑ ij : S_u × S_v, c ij • (u ij.1 ^ Q * v ij.2)
    Φ ≠ 0 ∧ P_inf.valuation Φ ≤ WithZero.exp ((Q * r + s : ℕ) : ℤ) := by
  classical
  let term : S_u × S_v → E := fun ij ↦ c ij • (u ij.1 ^ Q * v ij.2)
  let Φ : E := ∑ ij : S_u × S_v, term ij
  let supp_c : Finset (S_u × S_v) := Finset.univ.filter fun ij ↦ c ij ≠ 0
  have hsupp_ne : supp_c.Nonempty := by_contra fun h_emp ↦ hc_ne (funext fun ij ↦ by
    by_contra hij
    have hmem : ij ∈ supp_c := Finset.mem_filter.mpr ⟨Finset.mem_univ ij, hij⟩
    rw [Finset.not_nonempty_iff_eq_empty.mp h_emp] at hmem
    exact Finset.notMem_empty ij hmem)
  let wt : S_u × S_v → ℕ := fun ij ↦ Q * ij.1.1 + ij.2.1
  have hwt_inj : Function.Injective wt := fun a b hab ↦ by
    have ha_lt := (hv_spec a.2).2.2.trans_lt hs_lt_Q
    have hb_lt := (hv_spec b.2).2.2.trans_lt hs_lt_Q
    have h1 : a.1.1 = b.1.1 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have := Nat.mul_le_mul_left Q hlt
        rw [Nat.succ_eq_add_one, mul_add, mul_one] at this; dsimp [wt] at hab; omega
      · have := Nat.mul_le_mul_left Q hlt
        rw [Nat.succ_eq_add_one, mul_add, mul_one] at this; dsimp [wt] at hab; omega
    have h2 : a.2.1 = b.2.1 := by dsimp [wt] at hab; rw [h1] at hab; omega
    exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)
  obtain ⟨ij₀, hij₀_mem, hij₀_max⟩ := Finset.exists_max_image supp_c wt hsupp_ne
  have hterm_val : ∀ ij ∈ supp_c,
      term ij ≠ 0 ∧ P_inf.valuation (term ij) = WithZero.exp (wt ij : ℤ) := fun ij hij ↦ by
    have hcij : c ij ≠ 0 := (Finset.mem_filter.mp hij).2
    have hpow_ne := pow_ne_zero Q (hu_spec ij.1).1
    have hne : term ij ≠ 0 := by
      dsimp only [term]; rw [Algebra.smul_def]
      exact mul_ne_zero ((_root_.map_ne_zero _).mpr hcij) (mul_ne_zero hpow_ne (hv_spec ij.2).1)
    refine ⟨hne, ?_⟩
    rw [P_inf.valuation_eq_exp_neg_ord hne, WithZero.exp_inj]
    dsimp only [term]
    rw [Algebra.smul_def, P_inf.ord_mul ((_root_.map_ne_zero _).mpr hcij) (mul_ne_zero hpow_ne (hv_spec ij.2).1),
      P_inf.ord_algebraMap, zero_add, P_inf.ord_mul hpow_ne (hv_spec ij.2).1, P_inf.ord_pow,
      (hu_spec ij.1).2.1, (hv_spec ij.2).2.1]
    dsimp only [wt]; push_cast; ring
  have hrest_val : P_inf.valuation (∑ ij ∈ Finset.univ.erase ij₀, term ij) <
      P_inf.valuation (term ij₀) :=
    place_valuation_sum_lt_of_forall_lt P_inf (Finset.univ.erase ij₀) term
      (by rw [(hterm_val ij₀ hij₀_mem).2]; exact WithZero.zero_lt_coe _) fun ij hij ↦ by
      by_cases hij_supp : ij ∈ supp_c
      · rw [(hterm_val ij hij_supp).2, (hterm_val ij₀ hij₀_mem).2, WithZero.exp_lt_exp]
        exact_mod_cast lt_of_le_of_ne (hij₀_max ij hij_supp)
          fun h ↦ (Finset.mem_erase.mp hij).1 (hwt_inj h)
      · have hc0 : c ij = 0 := by_contra fun hne ↦ hij_supp (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
        rw [show term ij = 0 by simp [term, hc0], Valuation.map_zero, (hterm_val ij₀ hij₀_mem).2]
        exact WithZero.zero_lt_coe _
  have hΦ_eq : Φ = term ij₀ + ∑ ij ∈ Finset.univ.erase ij₀, term ij :=
    (Finset.add_sum_erase Finset.univ term (Finset.mem_univ ij₀)).symm
  refine ⟨fun h0 ↦ lt_irrefl _ (by rw [eq_neg_of_add_eq_zero_left (hΦ_eq.symm.trans h0), Valuation.map_neg] at hrest_val; exact hrest_val), ?_⟩
  change P_inf.valuation Φ ≤ _
  rw [hΦ_eq]
  refine (P_inf.valuation.map_add _ _).trans ((max_eq_left hrest_val.le).symm ▸ ?_)
  rw [(hterm_val ij₀ hij₀_mem).2, WithZero.exp_le_exp]
  dsimp only [wt]
  exact_mod_cast (by nlinarith [(hu_spec ij₀.1).2.2, (hv_spec ij₀.2).2.2] : Q * ij₀.1.1 + ij₀.2.1 ≤ Q * r + s)

private theorem stepanov_phi_good_ord
    (K₀ M₀ : Type*) [Field K₀] [Field M₀] [Algebra K₀ M₀]
    (hM₀ : TauCeti.IsFunctionField K₀ M₀) (hex₀ : IsIntegrallyClosedIn K₀ M₀)
    (x₀ : M₀) (hx₀ : Transcendental K₀ x₀) [Algebra.IsSeparable K₀⟮x₀⟯ M₀]
    (d : UniformBaseData K₀ M₀ x₀ hx₀)
    (K L E M : Type*) [Field K] [Finite K] [Field L] [Field E] [Field M]
    [Algebra K₀ K] [Algebra K L] [Algebra K₀ L]
    [Algebra K₀ M] [Algebra K M] [Algebra L M] [Algebra M₀ M]
    [Algebra K E] [Algebra K₀ E] [Algebra E M]
    [IsScalarTower K L M] [IsScalarTower K₀ L M]
    [IsScalarTower K₀ K E] [IsScalarTower K E M] [IsScalarTower K₀ E M] [IsScalarTower K₀ M₀ M]
    [FiniteDimensional K₀ L] [Algebra.IsSeparable K₀ L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L]
    (hE_fun : TauCeti.IsFunctionField K E) (hex_E : IsIntegrallyClosedIn K E)
    (hcomp_M₀ : TauCeti.constantCompositum M₀ L M = ⊤)
    (hcomp_E : TauCeti.constantCompositum E L M = ⊤)
    (x : E) (hx : Transcendental K x)
    (hx_eq : algebraMap E M x = algebraMap M₀ M x₀)
    [FiniteDimensional K⟮x⟯ E] [Algebra.IsSeparable K⟮x⟯ E]
    (P_inf P : TauCeti.Place K E) (L_ord : ℕ) (hL_lt_Q : L_ord < Nat.card K)
    (S_u S_v : Finset ℕ) (u : S_u → E) (v : S_v → E) (c : S_u × S_v → K)
    (hΨ_zero : ∀ k : Fin L_ord,
      ∑ ij : S_u × S_v, c ij • (u ij.1 * hasseDerivFF K E hx k.1 (v ij.2)) = 0)
    (hu_other : ∀ i : S_u, ∀ Q_pl : TauCeti.Place K E, Q_pl ≠ P_inf → 0 ≤ Q_pl.ord (u i))
    (hv_other : ∀ j : S_v, ∀ Q_pl : TauCeti.Place K E, Q_pl ≠ P_inf → 0 ≤ Q_pl.ord (v j))
    (hP_deg1 : P.degree = 1) (hP_ne : P ≠ P_inf)
    (hxP : 0 ≤ P.ord x)
    (hqP : P.ord (Polynomial.aeval x (d.q_bad.map (algebraMap K₀ K))) = 0)
    (hΦ_ne : (∑ ij : S_u × S_v, c ij • (u ij.1 ^ Nat.card K * v ij.2)) ≠ 0) :
    (L_ord : ℤ) ≤ P.ord (∑ ij : S_u × S_v, c ij • (u ij.1 ^ Nat.card K * v ij.2)) := by
  classical
  let Q : ℕ := Nat.card K
  have hQ_pos : 0 < Q := Nat.card_pos
  let Φ : E := ∑ ij : S_u × S_v, c ij • (u ij.1 ^ Q * v ij.2)
  have hΦ_int : Φ ∈ P.integers := P.integers.sum_mem fun ij _ ↦ by
    rw [Algebra.smul_def]
    exact mul_mem (P.algebraMap_mem_integers _) (mul_mem
      (pow_mem (P.mem_integers_iff_ord_nonneg.mpr (hu_other ij.1 P hP_ne)) _)
      (P.mem_integers_iff_ord_nonneg.mpr (hv_other ij.2 P hP_ne)))
  have hderiv_lt : ∀ k : ℕ, k < L_ord → P.valuation (hasseDerivFF K E hx k Φ) < 1 := fun k hk ↦ by
    have hkQ : k < Q := hk.trans hL_lt_Q
    have hderiv_Φ : hasseDerivFF K E hx k Φ =
        ∑ ij : S_u × S_v, c ij • (u ij.1 ^ Q * hasseDerivFF K E hx k (v ij.2)) := by
      let Dfun : E →+ E := ⟨⟨hasseDerivFF K E hx k, by simp [hasseDerivFF]⟩, hasseDerivFF_add hx k⟩
      change Dfun Φ = _
      dsimp only [Φ]; rw [map_sum]
      refine Finset.sum_congr rfl fun ij _ ↦ ?_
      change hasseDerivFF K E hx k (c ij • (u ij.1 ^ Q * v ij.2)) = _
      rw [hasseDerivFF_smul, hasseDerivFF_pow_card_mul hx k hkQ (u ij.1) (v ij.2)]
    have hsub_eq : hasseDerivFF K E hx k Φ =
        ∑ ij : S_u × S_v, c ij • ((u ij.1 ^ Q - u ij.1) * hasseDerivFF K E hx k (v ij.2)) := by
      have hsplit : ∑ ij : S_u × S_v, c ij • ((u ij.1 ^ Q - u ij.1) * hasseDerivFF K E hx k (v ij.2)) =
          (∑ ij : S_u × S_v, c ij • (u ij.1 ^ Q * hasseDerivFF K E hx k (v ij.2))) -
            (∑ ij : S_u × S_v, c ij • (u ij.1 * hasseDerivFF K E hx k (v ij.2))) := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun ij _ ↦ by rw [sub_mul, smul_sub]
      rw [hsplit, hΨ_zero ⟨k, hk⟩, sub_zero, hderiv_Φ]
    rw [hsub_eq]
    refine place_valuation_sum_lt_of_forall_lt P Finset.univ _ zero_lt_one fun ij _ ↦ ?_
    have hu_int_P := P.mem_integers_iff_ord_nonneg.mpr (hu_other ij.1 P hP_ne)
    have hv_int_P := P.mem_integers_iff_ord_nonneg.mpr (hv_other ij.2 P hP_ne)
    obtain ⟨a, ha⟩ := (TauCeti.Place.degree_eq_one_iff_algebraMap_surjective P).mp hP_deg1
      (IsLocalRing.residue P.integers ⟨u ij.1, hu_int_P⟩)
    have hua_lt : P.valuation (u ij.1 - algebraMap K E a) < 1 := by
      by_cases hua0 : u ij.1 - algebraMap K E a = 0
      · simp [hua0]
      · have hord_pos : 0 < P.ord (u ij.1 - algebraMap K E a) := by
          change 0 < P.ord ((⟨u ij.1 - algebraMap K E a,
            sub_mem hu_int_P (P.algebraMap_mem_integers a)⟩ : P.integers) : E)
          rw [← P.residue_eq_zero_iff_ord_pos hua0]
          change IsLocalRing.residue P.integers (⟨u ij.1, hu_int_P⟩ - algebraMap K P.integers a) = 0
          rw [map_sub, ← P.algebraMap_residueField, ha, sub_self]
        rw [P.valuation_eq_exp_neg_ord hua0, ← WithZero.exp_zero, WithZero.exp_lt_exp]; omega
    have haQ : (algebraMap K E a) ^ Q = algebraMap K E a := by
      let _ := Fintype.ofFinite K
      rw [← map_pow, show a ^ Q = a by dsimp [Q]; rw [Nat.card_eq_fintype_card]; exact FiniteField.pow_card a]
    have huQ_lt : P.valuation (u ij.1 ^ Q - u ij.1) < 1 := by
      rw [show u ij.1 ^ Q - u ij.1 = (u ij.1 - algebraMap K E a) ^ Q - (u ij.1 - algebraMap K E a) from by
        dsimp only [Q] at haQ ⊢
        rw [TauCeti.FiniteField.sub_pow_natCard K E (u ij.1) (algebraMap K E a), haQ]; ring]
      exact (P.valuation.map_sub _ _).trans_lt (max_lt (by rw [Valuation.map_pow]; exact pow_lt_one₀ zero_le hua_lt hQ_pos.ne') hua_lt)
    have hdv_int := P.mem_integers_iff.mp ((uniform_hasseDerivFF_bounds K₀ M₀ hM₀ hex₀ x₀ hx₀ d K L E M
      hE_fun hex_E hcomp_M₀ hcomp_E x hx hx_eq P).2.2 ⟨hxP, hqP⟩ |>.2 (v ij.2) hv_int_P k)
    rw [Algebra.smul_def, Valuation.map_mul, Valuation.map_mul]
    exact (mul_le_mul' (P.mem_integers_iff.mp (P.algebraMap_mem_integers _))
      (mul_le_mul_of_nonneg_left hdv_int zero_le)).trans_lt (by simpa using huQ_lt)
  have hΦ_bd := taylor_vanishing_at_good_rational_place K₀ M₀ hM₀ hex₀ x₀ hx₀ d K L E M
    hE_fun hex_E hcomp_M₀ hcomp_E x hx hx_eq P hP_deg1 hxP hqP L_ord Φ hΦ_int hderiv_lt
  have := neg_le_ord_of_valuation_le_exp P hΦ_ne hΦ_bd; omega

private theorem stepanov_phi_div_bound
    {K E : Type*} [Field K] [Field E] [Algebra K E]
    (hE_fun : TauCeti.IsFunctionField K E)
    (P_inf : TauCeti.Place K E) (hP_inf_deg : P_inf.degree = 1)
    (Q r s L_ord : ℕ) (hL_pos : 1 ≤ L_ord)
    (S_u S_v : Finset ℕ) (u : S_u → E) (v : S_v → E) (c : S_u × S_v → K)
    (hu_other : ∀ i : S_u, ∀ Q_pl : TauCeti.Place K E, Q_pl ≠ P_inf → 0 ≤ Q_pl.ord (u i))
    (hv_other : ∀ j : S_v, ∀ Q_pl : TauCeti.Place K E, Q_pl ≠ P_inf → 0 ≤ Q_pl.ord (v j))
    (S_good : Finset (TauCeti.Place K E))
    (hS_good_deg : ∀ P ∈ S_good, P.degree = 1)
    (hΦ_ne : (∑ ij : S_u × S_v, c ij • (u ij.1 ^ Q * v ij.2)) ≠ 0)
    (hΦ_inf : P_inf.valuation (∑ ij : S_u × S_v, c ij • (u ij.1 ^ Q * v ij.2)) ≤
      WithZero.exp ((Q * r + s : ℕ) : ℤ))
    (hΦ_good_ord : ∀ P ∈ S_good,
      (L_ord : ℤ) ≤ P.ord (∑ ij : S_u × S_v, c ij • (u ij.1 ^ Q * v ij.2))) :
    S_good.card * L_ord ≤ Q * r + s := by
  classical
  let Φ : E := ∑ ij : S_u × S_v, c ij • (u ij.1 ^ Q * v ij.2)
  let P_Φ := TauCeti.Divisor.principal hE_fun (Units.mk0 Φ hΦ_ne)
  have hneg_le : P_Φ⁻ ≤ ((Q * r + s : ℕ) : ℤ) • TauCeti.AlgebraicGeometry.WeilDivisor.ofPoint P_inf := by
    rw [TauCeti.AlgebraicGeometry.WeilDivisor.le_iff]; intro Q_pl
    rw [TauCeti.AlgebraicGeometry.WeilDivisor.coeff_negPart, TauCeti.Divisor.coeff_principal,
      Units.val_mk0, TauCeti.AlgebraicGeometry.WeilDivisor.coeff_zsmul]
    rcases eq_or_ne Q_pl P_inf with rfl | hQ_ne
    · rw [TauCeti.AlgebraicGeometry.WeilDivisor.coeff_ofPoint_self, mul_one]
      exact sup_le (by have := neg_le_ord_of_valuation_le_exp Q_pl hΦ_ne hΦ_inf; dsimp [Φ] at *; omega)
        (Nat.cast_nonneg _)
    · rw [TauCeti.AlgebraicGeometry.WeilDivisor.coeff_ofPoint_of_ne hQ_ne, mul_zero]
      have hord_Q : 0 ≤ Q_pl.ord Φ := Q_pl.mem_integers_iff_ord_nonneg.mp <|
        Q_pl.integers.sum_mem fun ij _ ↦ by
          rw [Algebra.smul_def]
          exact mul_mem (Q_pl.algebraMap_mem_integers _) (mul_mem
            (pow_mem (Q_pl.mem_integers_iff_ord_nonneg.mpr (hu_other ij.1 Q_pl hQ_ne)) _)
            (Q_pl.mem_integers_iff_ord_nonneg.mpr (hv_other ij.2 Q_pl hQ_ne)))
      exact sup_le (by omega) le_rfl
  have hdeg_pos : TauCeti.Divisor.degree P_Φ⁺ ≤ (Q * r + s : ℕ) := by
    have hsplit := TauCeti.AlgebraicGeometry.WeilDivisor.weightedDegree_posPart_sub_weightedDegree_negPart
      (fun P : TauCeti.Place K E ↦ (P.degree : ℤ)) P_Φ
    rw [← TauCeti.Divisor.degree_eq_weightedDegree P_Φ⁺, ← TauCeti.Divisor.degree_eq_weightedDegree P_Φ⁻,
      ← TauCeti.Divisor.degree_eq_weightedDegree P_Φ, TauCeti.Divisor.degree_principal hE_fun] at hsplit
    have hdeg_neg := TauCeti.AlgebraicGeometry.WeilDivisor.weightedDegree_le_of_le
      (fun P : TauCeti.Place K E ↦ Nat.cast_nonneg P.degree) hneg_le
    rw [← TauCeti.Divisor.degree_eq_weightedDegree P_Φ⁻,
      ← TauCeti.Divisor.degree_eq_weightedDegree
        (((Q * r + s : ℕ) : ℤ) • TauCeti.AlgebraicGeometry.WeilDivisor.ofPoint P_inf),
      TauCeti.Divisor.degree_zsmul, TauCeti.Divisor.degree_ofPoint, hP_inf_deg, Nat.cast_one, mul_one] at hdeg_neg
    linarith
  have hgood_sub : S_good ⊆ P_Φ⁺.support := fun P hP ↦ by
    rw [Finsupp.mem_support_iff]; change P_Φ⁺.coeff P ≠ 0
    rw [TauCeti.AlgebraicGeometry.WeilDivisor.coeff_posPart, TauCeti.Divisor.coeff_principal, Units.val_mk0]
    have := hΦ_good_ord P hP; dsimp only [Φ] at *; omega
  have hsum_good : (S_good.card : ℤ) * L_ord ≤ TauCeti.Divisor.degree P_Φ⁺ := by
    rw [TauCeti.Divisor.degree_eq_sum_support]
    calc (S_good.card : ℤ) * L_ord = ∑ _P ∈ S_good, (L_ord : ℤ) := by simp [Finset.sum_const]
      _ ≤ ∑ P ∈ S_good, P_Φ⁺.coeff P * (P.degree : ℤ) := Finset.sum_le_sum fun P hP ↦ by
          rw [show (P.degree : ℤ) = 1 from by exact_mod_cast hS_good_deg P hP, mul_one,
            TauCeti.AlgebraicGeometry.WeilDivisor.coeff_posPart, TauCeti.Divisor.coeff_principal, Units.val_mk0]
          exact le_trans (hΦ_good_ord P hP) le_sup_left
      _ ≤ ∑ P ∈ P_Φ⁺.support, P_Φ⁺.coeff P * (P.degree : ℤ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hgood_sub fun P _ _ ↦
            mul_nonneg (TauCeti.AlgebraicGeometry.WeilDivisor.coeff_le_coeff (posPart_nonneg _) P) (Nat.cast_nonneg _)
  exact_mod_cast hsum_good.trans hdeg_pos

/-- **Bombieri–Stepanov uniform upper bound** across all constant-field and Galois-twist extensions
`(K, L, E, M)` sharing the base data `(K₀, M₀, x₀, d)`:
`N₁(K, E) ≤ #K + 1 + C * √(#K)` with a uniform constant `C ≥ 0` independent of `K, L, E, M`. -/
private theorem stepanov_upper_bound
    (K₀ M₀ : Type*) [Field K₀] [Field M₀] [Algebra K₀ M₀]
    (hM₀ : TauCeti.IsFunctionField K₀ M₀) (hex₀ : IsIntegrallyClosedIn K₀ M₀)
    (x₀ : M₀) (hx₀ : Transcendental K₀ x₀) [Algebra.IsSeparable K₀⟮x₀⟯ M₀]
    (d : UniformBaseData K₀ M₀ x₀ hx₀) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (K L E M : Type*) [Field K] [PerfectField K] [Finite K]
        [Field L] [Field E] [Field M]
        [Algebra K₀ K] [Algebra K L] [Algebra K₀ L] [IsScalarTower K₀ K L]
        [Algebra K₀ M] [Algebra K M] [Algebra L M] [Algebra M₀ M]
        [Algebra K E] [Algebra K₀ E] [Algebra E M]
        [IsScalarTower K₀ K M] [IsScalarTower K L M] [IsScalarTower K₀ L M]
        [IsScalarTower K₀ K E] [IsScalarTower K E M] [IsScalarTower K₀ E M] [IsScalarTower K₀ M₀ M]
        [FiniteDimensional K₀ L] [Algebra.IsSeparable K₀ L]
        [FiniteDimensional K L] [Algebra.IsSeparable K L]
        (_hE_fun : TauCeti.IsFunctionField K E) (_hex_E : IsIntegrallyClosedIn K E)
        (_hcomp_M₀ : TauCeti.constantCompositum M₀ L M = ⊤)
        (_hcomp_E : TauCeti.constantCompositum E L M = ⊤)
        (x : E) (_hx : Transcendental K x)
        (_hx_eq : algebraMap E M x = algebraMap M₀ M x₀)
        [FiniteDimensional K⟮x⟯ E] [Algebra.IsSeparable K⟮x⟯ E]
        (_hx_deg : Module.finrank K⟮x⟯ E = d.m),
        (cardDegOnePlaces K E : ℝ) ≤
          (Nat.card K : ℝ) + 1 + C * Real.sqrt (Nat.card K : ℝ) := by
  classical
  let g : ℕ := TauCeti.genus K₀ M₀
  let B_deg : ℕ := (1 + d.q_bad.natDegree) * d.m
  let C_rhs : ℕ := (d.C_loc + 1) + d.C_loc * B_deg
  let C₀ : ℕ := C_rhs + 3 * g + 6
  let Q₀ : ℕ := (C₀ + 2 * g + 10) ^ 2
  let C : ℝ := max ((B_deg + 3 * (C₀ + 1) : ℕ) : ℝ) ((d.m * (Q₀ + 1) : ℕ) : ℝ)
  refine ⟨C, le_trans (Nat.cast_nonneg _) (le_max_left _ _), ?_⟩
  intro K L E M _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    hE_fun hex_E hcomp_M₀ hcomp_E x hx hx_eq _ _ hx_deg
  let Q : ℕ := Nat.card K
  have hQ_pos : 1 ≤ Q := by have : 1 < Q := Finite.one_lt_card; omega
  have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt (Q : ℝ) :=
    Real.sqrt_one ▸ Real.sqrt_le_sqrt (by exact_mod_cast hQ_pos)
  have htriv : cardDegOnePlaces K E ≤ d.m * (Q + 1) := by
    simpa [hx_deg, Q] using cardDegOnePlaces_le_finrank_mul hE_fun hx
  by_cases hQ_small : Q < Q₀
  · have hle : (cardDegOnePlaces K E : ℝ) ≤ (d.m * (Q₀ + 1) : ℕ) := by
      exact_mod_cast htriv.trans (Nat.mul_le_mul_left d.m (by omega))
    calc (cardDegOnePlaces K E : ℝ) ≤ C := hle.trans (le_max_right _ _)
      _ = C * 1 := (mul_one C).symm
      _ ≤ C * Real.sqrt (Q : ℝ) :=
          mul_le_mul_of_nonneg_left hsqrt_ge1 (le_trans (Nat.cast_nonneg _) (le_max_left _ _))
      _ ≤ (Q : ℝ) + 1 + C * Real.sqrt (Q : ℝ) := le_add_of_nonneg_left (by positivity)
  have hQ_large : Q₀ ≤ Q := Nat.le_of_not_lt hQ_small
  let S_rat_E : Finset (TauCeti.Place K E) := (finite_setOf_degree_eq_one K E hE_fun).toFinset
  have hS_rat : ∀ P : TauCeti.Place K E, P ∈ S_rat_E ↔ P.degree = 1 := fun P ↦ by simp [S_rat_E]
  have hcard_S_rat : cardDegOnePlaces K E = S_rat_E.card := by
    rw [cardDegOnePlaces_eq_ncard, ← Set.ncard_coe_finset S_rat_E]; congr 1; ext P; simp [S_rat_E]
  rcases S_rat_E.eq_empty_or_nonempty with h_empty | ⟨P_inf, hP_inf_mem⟩
  · rw [hcard_S_rat, h_empty, Finset.card_empty, Nat.cast_zero]
    have hC0 : 0 ≤ C := le_trans (Nat.cast_nonneg _) (le_max_left _ _); positivity
  have hP_inf_deg : P_inf.degree = 1 := (hS_rat P_inf).mp hP_inf_mem
  have hg_eq : TauCeti.genus K E = g :=
    (TauCeti.genus_eq_genus_of_constantCompositum_eq_top hE_fun hex_E hcomp_E).symm.trans
      (TauCeti.genus_eq_genus_of_constantCompositum_eq_top hM₀ hex₀ hcomp_M₀)
  let L_ord : ℕ := Nat.sqrt Q
  let s : ℕ := Q - 1
  let r : ℕ := L_ord + C₀
  have hL_ge : C₀ + 2 * g + 10 ≤ L_ord := Nat.le_sqrt.mpr (by simpa [Q₀, Nat.pow_two] using hQ_large)
  have hL_sq_le : L_ord ^ 2 ≤ Q := by simpa [L_ord, Nat.pow_two] using Nat.sqrt_le Q
  have hQ_lt_sq : Q < (L_ord + 1) ^ 2 := by simpa [L_ord, Nat.pow_two] using Nat.lt_succ_sqrt Q
  have hL_pos : 1 ≤ L_ord := by omega
  have hL_lt_Q : L_ord < Q := by nlinarith [Nat.mul_le_mul_left L_ord (by omega : 10 ≤ L_ord), hL_sq_le]
  let q_K : K[X] := d.q_bad.map (algebraMap K₀ K)
  have hqK_ne : q_K ≠ 0 := Polynomial.map_ne_zero d.hq_bad_ne
  let q_E : E := Polynomial.aeval x q_K
  have hqE_ne : q_E ≠ 0 := fun h0 ↦ hx ⟨q_K, hqK_ne, h0⟩
  let D_x_neg := (TauCeti.Divisor.principal hE_fun (Units.mk0 x hx.ne_zero))⁻
  let D_q_pos := (TauCeti.Divisor.principal hE_fun (Units.mk0 q_E hqE_ne))⁺
  have hDx_deg : TauCeti.Divisor.degree D_x_neg = (d.m : ℤ) := by
    simpa [D_x_neg, hx_deg] using degree_principal_negPart_transcendental hE_fun hx
  have hDq_deg : TauCeti.Divisor.degree D_q_pos ≤ (d.q_bad.natDegree * d.m : ℤ) := by
    have h1 := degree_principal_posPart_aeval_le hE_fun hx q_K hqK_ne
    rw [hx_deg] at h1
    exact h1.trans (by exact_mod_cast Nat.mul_le_mul_right d.m Polynomial.natDegree_map_le)
  let D_target : TauCeti.Divisor K E :=
    ((r + s + L_ord * (d.C_loc + 1) : ℕ) : ℤ) • TauCeti.AlgebraicGeometry.WeilDivisor.ofPoint P_inf +
      ((L_ord * d.C_loc : ℕ) : ℤ) • (D_x_neg + D_q_pos)
  have hD_nonneg : 0 ≤ D_target :=
    add_nonneg (smul_nonneg (Nat.cast_nonneg _) (TauCeti.AlgebraicGeometry.WeilDivisor.ofPoint_nonneg P_inf))
      (smul_nonneg (Nat.cast_nonneg _) (add_nonneg (posPart_nonneg (-_)) (posPart_nonneg _)))
  have hD_dim_le : TauCeti.Divisor.dim D_target ≤ r + s + L_ord * C_rhs + 1 := by
    have hdim := TauCeti.Divisor.dim_le_degree_posPart_add_one hE_fun hex_E D_target
    rw [posPart_eq_self.mpr hD_nonneg] at hdim
    have hdeg_D : TauCeti.Divisor.degree D_target ≤ (r + s + L_ord * C_rhs : ℕ) := by
      dsimp only [D_target]
      rw [TauCeti.Divisor.degree_add, TauCeti.Divisor.degree_zsmul, TauCeti.Divisor.degree_ofPoint,
        hP_inf_deg, TauCeti.Divisor.degree_zsmul, TauCeti.Divisor.degree_add, hDx_deg]
      have hC_rhs_eq : (C_rhs : ℤ) = (d.C_loc + 1 : ℤ) + (d.C_loc : ℤ) * ((1 + d.q_bad.natDegree) * d.m) := by
        dsimp only [C_rhs, B_deg]; push_cast; ring
      have hbad_sum : (d.m : ℤ) + TauCeti.Divisor.degree D_q_pos ≤ ((1 + d.q_bad.natDegree) * d.m : ℕ) := by
        push_cast; linarith [hDq_deg]
      have hmul := mul_le_mul_of_nonneg_left hbad_sum (Nat.cast_nonneg (L_ord * d.C_loc))
      push_cast at hmul ⊢; nlinarith
    omega
  let S_u : Finset ℕ := Finset.Icc (2 * g) r
  let S_v : Finset ℕ := Finset.Icc (2 * g) s
  have hChoose : ∀ i ∈ S_u ∪ S_v, ∃ w : E, w ≠ 0 ∧ P_inf.ord w = -(i : ℤ) ∧
      ∀ Q_pl : TauCeti.Place K E, Q_pl ≠ P_inf → 0 ≤ Q_pl.ord w := fun i hi ↦
    TauCeti.Place.exists_ord_eq_neg_and_forall_ne_ord_nonneg hE_fun hex_E P_inf (by
      rw [hg_eq]; rcases Finset.mem_union.mp hi with h | h <;> exact (Finset.mem_Icc.mp h).1)
  let u : S_u → E := fun i ↦ Classical.choose (hChoose i.1 (Finset.mem_union_left _ i.2))
  let v : S_v → E := fun j ↦ Classical.choose (hChoose j.1 (Finset.mem_union_right _ j.2))
  have hu_spec : ∀ i : S_u, u i ≠ 0 ∧ P_inf.ord (u i) = -(i.1 : ℤ) ∧
      ∀ Q_pl : TauCeti.Place K E, Q_pl ≠ P_inf → 0 ≤ Q_pl.ord (u i) :=
    fun i ↦ Classical.choose_spec (hChoose i.1 (Finset.mem_union_left _ i.2))
  have hv_spec : ∀ j : S_v, v j ≠ 0 ∧ P_inf.ord (v j) = -(j.1 : ℤ) ∧
      ∀ Q_pl : TauCeti.Place K E, Q_pl ≠ P_inf → 0 ≤ Q_pl.ord (v j) :=
    fun j ↦ Classical.choose_spec (hChoose j.1 (Finset.mem_union_right _ j.2))
  have hterm_mem : ∀ (i : S_u) (j : S_v) (k : Fin L_ord),
      u i * hasseDerivFF K E hx k.1 (v j) ∈ TauCeti.riemannRochSpace D_target := fun i j k ↦
    stepanov_term_mem_riemannRoch K₀ M₀ hM₀ hex₀ x₀ hx₀ d K L E M hE_fun hex_E
      hcomp_M₀ hcomp_E x hx hx_eq P_inf r s L_ord q_E rfl hqE_ne D_x_neg rfl D_q_pos rfl
      D_target rfl hD_nonneg k.isLt.le
      (by rw [P_inf.valuation_eq_exp_neg_ord (hu_spec i).1, (hu_spec i).2.1, neg_neg, WithZero.exp_le_exp]
          exact_mod_cast (Finset.mem_Icc.mp i.2).2)
      (by rw [P_inf.valuation_eq_exp_neg_ord (hv_spec j).1, (hv_spec j).2.1, neg_neg, WithZero.exp_le_exp]
          exact_mod_cast (Finset.mem_Icc.mp j.2).2)
      (hu_spec i).2.2 (hv_spec j).2.2
  have hdim_lt : L_ord * TauCeti.Divisor.dim D_target < S_u.card * S_v.card := by
    rw [show S_u.card = r + 1 - 2 * g by simp [S_u], show S_v.card = s + 1 - 2 * g by simp [S_v],
      show (r + 1 - 2 * g) * (s + 1 - 2 * g) = (L_ord + C₀ + 1 - 2 * g) * (Q - 2 * g) from by
        dsimp only [r, s]; congr 2; omega]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left L_ord (by dsimp only [r, s] at hD_dim_le; omega))
      (stepanov_arith_gap g C_rhs L_ord Q hL_ge hL_sq_le)
  obtain ⟨c, hc_ne, hΨ_zero⟩ :=
    stepanov_exists_kernel_coeffs hE_fun hx S_u S_v u v D_target L_ord hterm_mem hdim_lt
  obtain ⟨hΦ_ne, hΦ_inf⟩ := stepanov_phi_ne_and_inf P_inf Q r s (by omega) S_u S_v u v c hc_ne
    (fun i ↦ ⟨(hu_spec i).1, (hu_spec i).2.1, (Finset.mem_Icc.mp i.2).2⟩)
    (fun j ↦ ⟨(hv_spec j).1, (hv_spec j).2.1, (Finset.mem_Icc.mp j.2).2⟩)
  let S_good := S_rat_E.filter fun P ↦ P ≠ P_inf ∧ 0 ≤ P.ord x ∧ P.ord q_E = 0
  have hS_part : S_rat_E.card = S_good.card + (S_rat_E \ S_good).card := by
    have h1 := Finset.card_sdiff_add_card_inter S_rat_E S_good
    rw [Finset.inter_eq_right.mpr (Finset.filter_subset _ _)] at h1; linarith
  have hS_bad_le : (S_rat_E \ S_good).card ≤ 1 + B_deg := by
    simpa [B_deg] using stepanov_S_bad_card_le hE_fun hx P_inf S_rat_E S_good q_K q_E rfl hqE_ne
      (fun _ ↦ Finset.mem_filter) D_x_neg D_q_pos rfl rfl d.m d.q_bad.natDegree hDx_deg hDq_deg
  have hΦ_good_ord : ∀ P ∈ S_good,
      (L_ord : ℤ) ≤ P.ord (∑ ij : S_u × S_v, c ij • (u ij.1 ^ Q * v ij.2)) := fun P hP ↦ by
    rcases Finset.mem_filter.mp hP with ⟨hP_rat, hP_ne, hxP, hqP⟩
    exact stepanov_phi_good_ord K₀ M₀ hM₀ hex₀ x₀ hx₀ d K L E M hE_fun hex_E hcomp_M₀ hcomp_E
      x hx hx_eq P_inf P L_ord hL_lt_Q S_u S_v u v c hΨ_zero
      (fun i ↦ (hu_spec i).2.2) (fun j ↦ (hv_spec j).2.2) ((hS_rat P).mp hP_rat) hP_ne hxP hqP hΦ_ne
  have hgood_mul_L := stepanov_phi_div_bound hE_fun P_inf hP_inf_deg Q r s L_ord hL_pos S_u S_v u v c
    (fun i ↦ (hu_spec i).2.2) (fun j ↦ (hv_spec j).2.2) S_good
    (fun P hP ↦ (hS_rat P).mp (Finset.filter_subset _ _ hP)) hΦ_ne hΦ_inf hΦ_good_ord
  rw [hcard_S_rat]
  exact stepanov_real_bound Q C₀ B_deg S_rat_E.card S_good.card (S_rat_E \ S_good).card L_ord r s C
    hQ_pos hL_pos hL_sq_le hQ_lt_sq le_rfl (by omega) hS_part hS_bad_le hgood_mul_L (le_max_left _ _)

end StepanovUpperBound

section GaloisTwists
open scoped TensorProduct

-- Stage 1: Abstract Galois closure over any finite separable extension
private theorem exists_galois_closure_over.{u}
    (K F : Type u) [Field K] [Field F] [Algebra K F]
    [FiniteDimensional K F] [Algebra.IsSeparable K F] :
    ∃ (M : Type u) (_ : Field M) (_ : Algebra K M) (_ : Algebra F M)
      (_ : IsScalarTower K F M),
      FiniteDimensional K M ∧ IsGalois K M := by
  classical
  obtain ⟨y, hy⟩ := Field.exists_primitive_element K F
  let M : Type u := (minpoly K y).SplittingField
  have hy_int := Algebra.IsIntegral.isIntegral (R := K) y
  have _ : Normal K M := Normal.of_isSplittingField (minpoly K y)
  have _ : Algebra.IsSeparable K M :=
    Algebra.isSeparable_of_separable_splitting_field K M (Algebra.IsSeparable.isSeparable K y)
  have hdeg_ne : ((minpoly K y).map (algebraMap K M)).degree ≠ 0 :=
    (Polynomial.natDegree_pos_iff_degree_pos.mp (by
      rw [Polynomial.natDegree_map_eq_of_injective (algebraMap K M).injective]
      exact minpoly.natDegree_pos hy_int)).ne'
  obtain ⟨α, hα⟩ := Polynomial.Splits.exists_eval_eq_zero
    (Polynomial.IsSplittingField.splits M (minpoly K y)) hdeg_ne
  let pb := (IntermediateField.adjoin.powerBasis hy_int).map
    ((IntermediateField.equivOfEq hy).trans IntermediateField.topEquiv)
  let fFM : F →ₐ[K] M := pb.lift α (by simpa [pb, ← Polynomial.eval_map_algebraMap] using hα)
  let _ : Algebra F M := fFM.toRingHom.toAlgebra
  have htw : IsScalarTower K F M := .of_algebraMap_eq fun c ↦ (fFM.commutes c).symm
  exact ⟨M, inferInstance, inferInstance, inferInstance, htw, inferInstance, ⟨⟩⟩

private theorem galois_base_setup.{u₁, u₂}
    {Fq : Type u₁} {F : Type u₂} [Field Fq] [Field F] [Algebra Fq F]
    (hF : TauCeti.IsFunctionField Fq F)
    (x_base : F) (hx_base : Transcendental Fq x_base)
    [Algebra.IsSeparable Fq⟮x_base⟯ F] :
    ∃ (M₀ : Type u₂) (_ : Field M₀) (_ : Algebra Fq M₀) (_ : Algebra F M₀)
      (_ : IsScalarTower Fq F M₀),
      TauCeti.IsFunctionField Fq M₀ ∧
      let x₀ : M₀ := algebraMap F M₀ x_base
      Transcendental Fq x₀ ∧ FiniteDimensional Fq⟮x₀⟯ M₀ ∧ IsGalois Fq⟮x₀⟯ M₀ := by
  classical
  let B₀ := Fq⟮x_base⟯
  have _ : FiniteDimensional B₀ F := hF.finiteDimensional_adjoin hx_base
  obtain ⟨M₀, instF_M, instA_BM, instA_FM, instT_BFM, _, _⟩ :=
    exists_galois_closure_over B₀ F
  let _ := instF_M; let _ := instA_BM; let _ := instA_FM; have _ := instT_BFM
  let _ : Algebra Fq M₀ := ((algebraMap F M₀).comp (algebraMap Fq F)).toAlgebra
  have htw_FM : IsScalarTower Fq F M₀ := .of_algebraMap_eq fun _ ↦ rfl
  let x₀ : M₀ := algebraMap F M₀ x_base
  have hx₀_Fq : Transcendental Fq x₀ :=
    (transcendental_algebraMap_iff (algebraMap F M₀).injective).mpr hx_base
  let f : B₀ →ₐ[Fq] Fq⟮x₀⟯ := adjoinSimpleAlgHom x_base
  have hsurj : Function.Surjective f := fun ⟨z, hz⟩ ↦ by
    induction hz using IntermediateField.adjoin_induction with
    | mem _ h => rcases h with rfl; exact ⟨⟨x_base, IntermediateField.mem_adjoin_simple_self Fq x_base⟩, rfl⟩
    | algebraMap c => exact ⟨algebraMap Fq B₀ c, f.commutes c⟩
    | add _ _ _ _ ha hb =>
        obtain ⟨a, ha⟩ := ha; obtain ⟨b, hb⟩ := hb; exact ⟨a + b, by rw [map_add, ha, hb]; rfl⟩
    | mul _ _ _ _ ha hb =>
        obtain ⟨a, ha⟩ := ha; obtain ⟨b, hb⟩ := hb; exact ⟨a * b, by rw [map_mul, ha, hb]; rfl⟩
    | inv _ _ ha =>
        obtain ⟨a, ha⟩ := ha; exact ⟨a⁻¹, by rw [map_inv₀, ha]; rfl⟩
  let e : B₀ ≃ₐ[Fq] Fq⟮x₀⟯ := AlgEquiv.ofBijective f ⟨f.injective, hsurj⟩
  have he_comm : (algebraMap Fq⟮x₀⟯ M₀).comp e.toRingHom = algebraMap B₀ M₀ := by
    ext b; exact (IsScalarTower.algebraMap_apply B₀ F M₀ b).symm
  have hfin_Fqx0 : FiniteDimensional Fq⟮x₀⟯ M₀ :=
    Module.Finite.of_equiv_equiv e.toRingEquiv (RingEquiv.refl M₀) he_comm
  have hgal_Fqx0 : IsGalois Fq⟮x₀⟯ M₀ :=
    IsGalois.of_equiv_equiv (f := e.toRingEquiv) (g := RingEquiv.refl M₀) he_comm
  exact ⟨M₀, instF_M, inferInstance, instA_FM, htw_FM,
    TauCeti.IsFunctionField.of_finiteDimensional_adjoin hx₀_Fq, hx₀_Fq, hfin_Fqx0, hgal_Fqx0⟩

-- Stage 4a: Unramified Frobenius at a degree-1 place P₀ of Kx
section FrobSection

private lemma stab_mem_integers_iff
    {K Kx M_K : Type*} [Field K] [Field Kx] [Field M_K]
    [Algebra K Kx] [Algebra K M_K] [Algebra Kx M_K] [IsScalarTower K Kx M_K]
    {Q : TauCeti.Place K M_K} {σ : M_K ≃ₐ[Kx] M_K} (hσ : σ • Q = Q) (x : M_K) :
    σ x ∈ Q.integers ↔ x ∈ Q.integers := by
  have h1 : σ⁻¹ • Q = Q := by conv_lhs => rw [← hσ, inv_smul_smul]
  have hx : σ x ∈ Q.integers ↔ x ∈ (σ⁻¹ • Q).integers := by
    rw [TauCeti.Place.mem_integers_smul_iff]; simp [AlgEquiv.aut_inv]
  simpa [h1] using hx

variable {K M_K : Type*} (Kx : Type*) [Field K] [Field Kx] [Field M_K]
  [Algebra K Kx] [Algebra K M_K] [Algebra Kx M_K] [IsScalarTower K Kx M_K]

private noncomputable def residueAlgEquivOfStab
    (Q : TauCeti.Place K M_K) (σ : MulAction.stabilizer (M_K ≃ₐ[Kx] M_K) Q) :
    Q.ResidueField ≃ₐ[K] Q.ResidueField :=
  have hσ : σ.1 • Q = Q := MulAction.mem_stabilizer_iff.mp σ.2
  let f : Q.integers ≃+* Q.integers :=
    { toFun := fun x ↦ ⟨σ.1 x.1, (stab_mem_integers_iff hσ x.1).mpr x.2⟩
      invFun := fun y ↦ ⟨σ.1.symm y.1, (stab_mem_integers_iff hσ (σ.1.symm y.1)).mp (by simp)⟩
      left_inv := fun x ↦ Subtype.ext (σ.1.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (σ.1.apply_symm_apply y.1)
      map_mul' := fun x y ↦ Subtype.ext (map_mul σ.1 x.1 y.1)
      map_add' := fun x y ↦ Subtype.ext (map_add σ.1 x.1 y.1) }
  AlgEquiv.ofRingEquiv (f := IsLocalRing.ResidueField.mapEquiv f) fun c ↦ by
    have hc : f (algebraMap K Q.integers c) = algebraMap K Q.integers c := by
      ext; change σ.1 ((algebraMap K Q.integers c : Q.integers) : M_K) = _
      rw [TauCeti.Place.coe_algebraMap_constants, IsScalarTower.algebraMap_apply K Kx M_K, AlgEquiv.commutes]
    simp only [IsScalarTower.algebraMap_apply K Q.integers Q.ResidueField,
      IsLocalRing.ResidueField.algebraMap_eq, IsLocalRing.ResidueField.mapEquiv_apply,
      IsLocalRing.ResidueField.map_residue, RingHom.coe_coe, hc]

private lemma residueAlgEquivOfStab_residue
    (Q : TauCeti.Place K M_K) (σ : MulAction.stabilizer (M_K ≃ₐ[Kx] M_K) Q)
    (x : Q.integers) (hx : σ.1 x.1 ∈ Q.integers) :
    residueAlgEquivOfStab Kx Q σ (IsLocalRing.residue Q.integers x) =
      IsLocalRing.residue Q.integers ⟨σ.1 x.1, hx⟩ := rfl

private noncomputable def residueAlgEquivHom (Q : TauCeti.Place K M_K) :
    MulAction.stabilizer (M_K ≃ₐ[Kx] M_K) Q →* (Q.ResidueField ≃ₐ[K] Q.ResidueField) where
  toFun := residueAlgEquivOfStab Kx Q
  map_one' := by
    ext z; obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective z
    exact residueAlgEquivOfStab_residue Kx Q 1 x x.2
  map_mul' σ τ := by
    ext z; obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective z
    have hτ : τ.1 x.1 ∈ Q.integers :=
      (stab_mem_integers_iff (MulAction.mem_stabilizer_iff.mp τ.2) x.1).mpr x.2
    have hστ : (σ * τ).1 x.1 ∈ Q.integers :=
      (stab_mem_integers_iff (MulAction.mem_stabilizer_iff.mp (σ * τ).2) x.1).mpr x.2
    rw [AlgEquiv.mul_apply, residueAlgEquivOfStab_residue Kx Q (σ * τ) x hστ,
      residueAlgEquivOfStab_residue Kx Q τ x hτ,
      residueAlgEquivOfStab_residue Kx Q σ ⟨τ.1 x.1, hτ⟩ hστ]
    rfl

section FrobStabGalois
variable [Finite K] [FiniteDimensional Kx M_K] [IsGalois Kx M_K]

omit [Finite K] in
private lemma card_stabilizer_eq_relativeDegree
    (Q : TauCeti.Place K M_K) (hram : TauCeti.Place.ramificationIdx Kx Q = 1) :
    Nat.card (MulAction.stabilizer (M_K ≃ₐ[Kx] M_K) Q) =
      TauCeti.Place.relativeDegree K Kx Q := by
  have h1 := TauCeti.Place.ncard_mul_card_stabilizer_eq_finrank (k := K) (F := Kx) Q
  have h2 := TauCeti.Place.ncard_mul_ramificationIdx_mul_relativeDegree_eq_finrank (k := K) (F := Kx) Q
  rw [hram, one_mul] at h2
  have hfib_pos : 0 < {Q' : TauCeti.Place K M_K | Q'.restrict K Kx = Q.restrict K Kx}.ncard := by
    rw [Set.ncard_pos (TauCeti.Place.finite_setOf_restrict_eq K Kx (Q.restrict K Kx))]
    exact ⟨Q, rfl⟩
  exact mul_left_cancel₀ hfib_pos.ne' (h1.trans h2.symm)

private lemma residueAlgEquivHom_injective
    (hM_fun : TauCeti.IsFunctionField K M_K) (Q : TauCeti.Place K M_K)
    (hram : TauCeti.Place.ramificationIdx Kx Q = 1) :
    Function.Injective (residueAlgEquivHom Kx Q) := by
  rw [injective_iff_map_eq_one]
  intro σ hσ_one
  by_contra hσ_ne
  let g := σ.1
  have hg_ne : g ≠ 1 := fun h ↦ hσ_ne (Subtype.ext h)
  let H := Subgroup.zpowers g
  let E : IntermediateField Kx M_K := IntermediateField.fixedField H
  have hord_gt : 1 < orderOf g :=
    Nat.one_lt_iff_ne_zero_and_ne_one.mpr
      ⟨(orderOf_pos g).ne', fun h ↦ hg_ne (orderOf_eq_one_iff.mp h)⟩
  have hcard_H : Nat.card H = orderOf g := Nat.card_zpowers g
  have hcard_H_fin : Fintype.card H = orderOf g := by rw [← Nat.card_eq_fintype_card, hcard_H]
  have hfin_EM : Module.finrank ↥E M_K = orderOf g := by
    rw [IntermediateField.finrank_fixedField_eq_card, hcard_H]
  have _ : IsGalois ↥E M_K := IsGalois.of_fixed_field M_K H
  let _ : Algebra K ↥E := ((algebraMap Kx ↥E).comp (algebraMap K Kx)).toAlgebra
  have _ : IsScalarTower K Kx ↥E := .of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower K ↥E M_K := .of_algebraMap_eq fun c ↦ by
    rw [IsScalarTower.algebraMap_apply K Kx M_K, IsScalarTower.algebraMap_apply Kx ↥E M_K]; rfl
  have _ : IsScalarTower K K ↥E := .of_algebraMap_eq fun _ ↦ by simp
  have _ : IsScalarTower K K M_K := .of_algebraMap_eq fun _ ↦ by simp
  let Q_E := Q.restrict K ↥E
  have hstab_H : ∀ h : H, h.1 • Q = Q := fun h ↦
    MulAction.mem_stabilizer_iff.mp ((Subgroup.zpowers_le.mpr σ.2) h.2)
  have huniq_Q : ∀ Q' : TauCeti.Place K M_K, Q'.restrict K ↥E = Q_E → Q' = Q := by
    intro Q' hQ'
    obtain ⟨τ, hτ⟩ := TauCeti.Place.exists_smul_eq_of_restrict_eq (F := ↥E) hQ'.symm
    have hτ' : τ.restrictScalars Kx ∈ H := by
      rw [← IntermediateField.fixingSubgroup_fixedField H, IntermediateField.mem_fixingSubgroup_iff]
      exact fun x hx ↦ τ.commutes ⟨x, hx⟩
    rw [← hτ]
    exact (TauCeti.Place.restrictScalars_smul E τ Q).symm.trans (hstab_H ⟨_, hτ'⟩)
  have hram_E : TauCeti.Place.ramificationIdx ↥E Q = 1 := by
    have hmul := TauCeti.Place.ramificationIdx_restrict_mul (F₀ := Kx) (k₁ := K) (F₁ := ↥E) Q
    rw [hram] at hmul; exact (mul_eq_one.mp hmul.symm).1
  have hrel_E : TauCeti.Place.relativeDegree K ↥E Q = orderOf g := by
    have hfund := TauCeti.Place.sum_ramificationIdx_mul_relativeDegree_eq_finrank_of_isSeparable
      K ↥E Q_E (s := {Q}) (fun Q' ↦ ⟨fun h ↦ by simp only [Finset.mem_singleton] at h; rw [h],
        fun h ↦ Finset.mem_singleton.mpr (huniq_Q Q' h)⟩)
    simp only [Finset.sum_singleton, hram_E, one_mul] at hfund
    exact hfund.trans hfin_EM
  have _ : FiniteDimensional K Q.ResidueField := Q.finiteDimensional_residueField hM_fun
  have _ : Finite Q.ResidueField := Module.finite_of_finite K
  have _ : FiniteDimensional Q_E.ResidueField Q.ResidueField :=
    TauCeti.Place.finiteDimensional_residueField_restrict K ↥E Q
  have _ : Finite Q_E.ResidueField :=
    Finite.of_injective _ (algebraMap Q_E.ResidueField Q.ResidueField).injective
  have _ : Algebra.IsSeparable Q_E.ResidueField Q.ResidueField := inferInstance
  obtain ⟨α_bar, hα_bar⟩ := Field.exists_primitive_element Q_E.ResidueField Q.ResidueField
  obtain ⟨α, rfl⟩ := IsLocalRing.residue_surjective (R := Q.integers) α_bar
  have hmin_deg : (minpoly Q_E.ResidueField (IsLocalRing.residue Q.integers α)).natDegree = orderOf g := by
    have hfin := IntermediateField.adjoin.finrank
      (Algebra.IsIntegral.isIntegral (R := Q_E.ResidueField) (IsLocalRing.residue Q.integers α))
    rw [hα_bar, IntermediateField.finrank_top'] at hfin
    rw [← hrel_E, TauCeti.Place.relativeDegree_def, ← hfin]
  have h_mem_Q_H : ∀ h : H, h.1 α.1 ∈ Q.integers := fun h ↦
    (stab_mem_integers_iff (hstab_H h) α.1).mpr α.2
  let P_Q : Q.integers[X] :=
    ∏ h : H, (Polynomial.X - Polynomial.C (⟨h.1 α.1, h_mem_Q_H h⟩ : Q.integers))
  let P_M : M_K[X] := P_Q.map (algebraMap Q.integers M_K)
  have hP_M_eq : P_M = ∏ h : H, (Polynomial.X - Polynomial.C (h.1 α.1)) := by
    simp [P_M, P_Q, Polynomial.map_prod]
  have hP_deg : P_M.natDegree = orderOf g := by
    rw [hP_M_eq, Polynomial.natDegree_prod _ _ (fun h _ ↦ Polynomial.X_sub_C_ne_zero _)]
    simp [hcard_H_fin]
  have hP_fix : ∀ τ : H, P_M.map τ.1.toRingHom = P_M := fun τ ↦ by
    rw [hP_M_eq, Polynomial.map_prod]
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    exact Fintype.prod_equiv (Equiv.mulLeft τ) _ _ fun _ ↦ rfl
  have hP_mem_E : ∀ i : ℕ, P_M.coeff i ∈ E := fun i ↦ by
    rw [IntermediateField.mem_fixedField_iff]
    intro τ hτ
    simpa [Polynomial.coeff_map] using congrArg (fun p : M_K[X] ↦ p.coeff i) (hP_fix ⟨τ, hτ⟩)
  have hP_coeff_int : ∀ i : ℕ, (⟨P_M.coeff i, hP_mem_E i⟩ : ↥E) ∈ Q_E.integers := fun i ↦ by
    rw [TauCeti.Place.mem_integers_restrict_iff]
    change P_M.coeff i ∈ Q.integers
    rw [show P_M.coeff i = algebraMap Q.integers M_K (P_Q.coeff i) by simp [P_M, Polynomial.coeff_map]]
    exact (P_Q.coeff i).2
  let P_E : Q_E.integers[X] :=
    ∑ i ∈ Finset.range (orderOf g + 1),
      Polynomial.monomial i (⟨⟨P_M.coeff i, hP_mem_E i⟩, hP_coeff_int i⟩ : Q_E.integers)
  have hP_E_map : P_E.map (algebraMap Q_E.integers Q.integers) = P_Q := by
    have hdeg_Q : P_Q.natDegree = orderOf g := by
      rw [← Polynomial.natDegree_map_eq_of_injective
        (fun _ _ h ↦ Subtype.ext h : Function.Injective (algebraMap Q.integers M_K))]
      exact hP_deg
    rw [Polynomial.as_sum_range' P_Q (orderOf g + 1) (by omega)]
    simp only [P_E, Polynomial.map_sum, Polynomial.map_monomial]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1; ext; change P_M.coeff i = (P_Q.coeff i : M_K); simp [P_M, Polynomial.coeff_map]
  let P_bar : Q_E.ResidueField[X] := P_E.map (IsLocalRing.residue Q_E.integers)
  have hP_bar_map : P_bar.map (algebraMap Q_E.ResidueField Q.ResidueField) =
      P_Q.map (IsLocalRing.residue Q.integers) := by
    rw [← hP_E_map, Polynomial.map_map, Polynomial.map_map]; congr 1
  have hres_g : ∀ x : Q.integers, IsLocalRing.residue Q.integers ⟨g x.1,
      (stab_mem_integers_iff (MulAction.mem_stabilizer_iff.mp σ.2) x.1).mpr x.2⟩ =
      IsLocalRing.residue Q.integers x := fun x ↦ by
    have h1 := congrArg (fun f : Q.ResidueField ≃ₐ[K] Q.ResidueField ↦
      f (IsLocalRing.residue Q.integers x)) hσ_one
    rw [AlgEquiv.one_apply] at h1
    exact (residueAlgEquivOfStab_residue Kx Q σ x _).symm.trans h1
  have hres_pow_nat : ∀ (k : ℕ) (x : Q.integers) (hk : (g ^ k) x.1 ∈ Q.integers),
      IsLocalRing.residue Q.integers ⟨(g ^ k) x.1, hk⟩ = IsLocalRing.residue Q.integers x := by
    intro k
    induction k with
    | zero => intro x _; simp
    | succ k ih =>
        intro x hk
        have h_eq : (g ^ (k + 1)) x.1 = g ((g ^ k) x.1) := by rw [pow_succ']; rfl
        have hkx : (g ^ k) x.1 ∈ Q.integers :=
          (stab_mem_integers_iff (hstab_H ⟨g ^ k, k, rfl⟩) x.1).mpr x.2
        calc IsLocalRing.residue Q.integers ⟨(g ^ (k + 1)) x.1, hk⟩
            = IsLocalRing.residue Q.integers ⟨g ((g ^ k) x.1), h_eq ▸ hk⟩ :=
              congrArg _ (Subtype.ext h_eq)
          _ = IsLocalRing.residue Q.integers ⟨(g ^ k) x.1, hkx⟩ := hres_g ⟨(g ^ k) x.1, hkx⟩
          _ = IsLocalRing.residue Q.integers x := ih x hkx
  have hP_Q_res : P_Q.map (IsLocalRing.residue Q.integers) =
      (Polynomial.X - Polynomial.C (IsLocalRing.residue Q.integers α)) ^ orderOf g := by
    rw [show P_Q = ∏ h : H, (Polynomial.X - Polynomial.C (⟨h.1 α.1, h_mem_Q_H h⟩ : Q.integers))
      from rfl, Polynomial.map_prod]
    have hconst : ∀ h : H, IsLocalRing.residue Q.integers ⟨h.1 α.1, h_mem_Q_H h⟩ =
        IsLocalRing.residue Q.integers α := by
      rintro ⟨h, k, rfl⟩
      obtain ⟨m, hpow_eq⟩ : ∃ m : ℕ, g ^ k = g ^ m := by
        cases k with
        | ofNat n => exact ⟨n, zpow_natCast g n⟩
        | negSucc n =>
            refine ⟨(n + 1) * orderOf g - (n + 1), ?_⟩
            have hle := Nat.le_mul_of_pos_right (n + 1) (orderOf_pos g)
            rw [zpow_negSucc]
            exact inv_eq_of_mul_eq_one_right (by
              rw [← pow_add, Nat.add_sub_cancel' hle, mul_comm, pow_mul, pow_orderOf_eq_one, one_pow])
      have hk_mem' : (g ^ m) α.1 ∈ Q.integers := hpow_eq ▸ h_mem_Q_H ⟨g ^ k, k, rfl⟩
      calc IsLocalRing.residue Q.integers ⟨(g ^ k) α.1, h_mem_Q_H ⟨g ^ k, k, rfl⟩⟩
          = IsLocalRing.residue Q.integers ⟨(g ^ m) α.1, hk_mem'⟩ :=
            congrArg _ (Subtype.ext (congrArg (fun τ : M_K ≃ₐ[Kx] M_K ↦ τ α.1) hpow_eq))
        _ = IsLocalRing.residue Q.integers α := hres_pow_nat m α hk_mem'
    simp [Polynomial.map_sub, hconst, Finset.prod_const, hcard_H_fin]
  have hP_bar_monic : P_bar.Monic := by
    have hm : (P_E.map (algebraMap Q_E.integers Q.integers)).Monic := by
      rw [hP_E_map]; exact Polynomial.monic_prod_of_monic _ _ (fun _ _ ↦ Polynomial.monic_X_sub_C _)
    have hinj_int : Function.Injective (algebraMap Q_E.integers Q.integers) := fun _ _ h ↦
      Subtype.ext (Subtype.ext (congrArg (fun z : Q.integers ↦ (z : M_K)) h))
    exact (Polynomial.monic_of_injective hinj_int hm).map _
  have hP_bar_deg : P_bar.natDegree = orderOf g := by
    have hd : (P_bar.map (algebraMap Q_E.ResidueField Q.ResidueField)).natDegree = orderOf g := by
      rw [hP_bar_map, hP_Q_res, Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
    rwa [Polynomial.natDegree_map_eq_of_injective
      (algebraMap Q_E.ResidueField Q.ResidueField).injective] at hd
  have hP_bar_eval : Polynomial.aeval (IsLocalRing.residue Q.integers α) P_bar = 0 := by
    rw [← Polynomial.eval_map_algebraMap, hP_bar_map, hP_Q_res]
    simp [Polynomial.eval_pow, (orderOf_pos g).ne']
  have hmin_eq : minpoly Q_E.ResidueField (IsLocalRing.residue Q.integers α) = P_bar :=
    (Polynomial.eq_of_monic_of_dvd_of_natDegree_le
      (minpoly.monic (Algebra.IsIntegral.isIntegral _))
      hP_bar_monic (minpoly.dvd _ _ hP_bar_eval) (by rw [hmin_deg, hP_bar_deg])).symm
  have hsep_min := Algebra.IsSeparable.isSeparable Q_E.ResidueField (IsLocalRing.residue Q.integers α)
  dsimp only [IsSeparable] at hsep_min
  rw [hmin_eq, ← Polynomial.separable_map (algebraMap Q_E.ResidueField Q.ResidueField),
    hP_bar_map, hP_Q_res] at hsep_min
  exact absurd (hsep_min.of_pow (Polynomial.not_isUnit_X_sub_C _) (by omega)).2 (by omega)

section FrobElementSection
variable (hM_fun : TauCeti.IsFunctionField K M_K)
include hM_fun

private lemma residueAlgEquivHom_bijective
    {P₀ : TauCeti.Place K Kx} (hP₀_deg : P₀.degree = 1)
    {Q : TauCeti.Place K M_K} (hQ : Q.restrict K Kx = P₀)
    (hram : TauCeti.Place.ramificationIdx Kx Q = 1) :
    Function.Bijective (residueAlgEquivHom Kx Q) := by
  have _ : FiniteDimensional K Q.ResidueField := Q.finiteDimensional_residueField hM_fun
  have _ : Finite Q.ResidueField := Module.finite_of_finite K
  have hcard_eq : Nat.card (MulAction.stabilizer (M_K ≃ₐ[Kx] M_K) Q) =
      Nat.card (Q.ResidueField ≃ₐ[K] Q.ResidueField) := by
    have hstab_rel := card_stabilizer_eq_relativeDegree Kx Q hram
    have hdeg_Q : Q.degree = TauCeti.Place.relativeDegree K Kx Q := by
      have hm := TauCeti.Place.degree_eq_degree_restrict_mul_relativeDegree K Kx Q
      rwa [hQ, hP₀_deg, one_mul] at hm
    have haut_deg : Nat.card (Q.ResidueField ≃ₐ[K] Q.ResidueField) = Q.degree := by
      rw [TauCeti.Place.degree_eq_finrank]
      let _ := Fintype.ofFinite Q.ResidueField
      exact IsGalois.card_aut_eq_finrank K Q.ResidueField
    rw [hstab_rel, ← hdeg_Q, haut_deg]
  let _ : Fintype (MulAction.stabilizer (M_K ≃ₐ[Kx] M_K) Q) := Fintype.ofFinite _
  let _ : Fintype (Q.ResidueField ≃ₐ[K] Q.ResidueField) := Fintype.ofFinite _
  rw [Fintype.bijective_iff_injective_and_card]
  exact ⟨residueAlgEquivHom_injective Kx hM_fun Q hram, by simp only [← Nat.card_eq_fintype_card, hcard_eq]⟩

private noncomputable def frobElement
    {P₀ : TauCeti.Place K Kx} (hP₀_deg : P₀.degree = 1)
    {Q : TauCeti.Place K M_K} (hQ : Q.restrict K Kx = P₀)
    (hram : TauCeti.Place.ramificationIdx Kx Q = 1) :
    M_K ≃ₐ[Kx] M_K :=
  have _ : FiniteDimensional K Q.ResidueField := Q.finiteDimensional_residueField hM_fun
  have _ : Finite Q.ResidueField := Module.finite_of_finite K
  have _ : Algebra.IsAlgebraic K Q.ResidueField := Algebra.IsAlgebraic.of_finite K _
  ((Equiv.ofBijective (residueAlgEquivHom Kx Q)
    (residueAlgEquivHom_bijective Kx hM_fun hP₀_deg hQ hram)).symm
      (let _ := Fintype.ofFinite K; FiniteField.frobeniusAlgEquivOfAlgebraic K Q.ResidueField)).1

private lemma frobElement_smul_eq
    {P₀ : TauCeti.Place K Kx} (hP₀_deg : P₀.degree = 1)
    {Q : TauCeti.Place K M_K} (hQ : Q.restrict K Kx = P₀)
    (hram : TauCeti.Place.ramificationIdx Kx Q = 1) :
    frobElement Kx hM_fun hP₀_deg hQ hram • Q = Q := by
  let _ := Fintype.ofFinite K
  have _ : FiniteDimensional K Q.ResidueField := Q.finiteDimensional_residueField hM_fun
  have _ : Finite Q.ResidueField := Module.finite_of_finite K
  have _ : Algebra.IsAlgebraic K Q.ResidueField := Algebra.IsAlgebraic.of_finite K _
  exact MulAction.mem_stabilizer_iff.mp ((Equiv.ofBijective (residueAlgEquivHom Kx Q)
    (residueAlgEquivHom_bijective Kx hM_fun hP₀_deg hQ hram)).symm
      (FiniteField.frobeniusAlgEquivOfAlgebraic K Q.ResidueField)).2

private lemma frobElement_valuation_lt
    {P₀ : TauCeti.Place K Kx} (hP₀_deg : P₀.degree = 1)
    {Q : TauCeti.Place K M_K} (hQ : Q.restrict K Kx = P₀)
    (hram : TauCeti.Place.ramificationIdx Kx Q = 1)
    {z : M_K} (hz : z ∈ Q.integers) :
    Q.valuation (frobElement Kx hM_fun hP₀_deg hQ hram z - z ^ Nat.card K) < 1 := by
  let _ := Fintype.ofFinite K
  have _ : FiniteDimensional K Q.ResidueField := Q.finiteDimensional_residueField hM_fun
  have _ : Finite Q.ResidueField := Module.finite_of_finite K
  have _ : Algebra.IsAlgebraic K Q.ResidueField := Algebra.IsAlgebraic.of_finite K _
  let e := Equiv.ofBijective (residueAlgEquivHom Kx Q)
    (residueAlgEquivHom_bijective Kx hM_fun hP₀_deg hQ hram)
  let σ_stab := e.symm (FiniteField.frobeniusAlgEquivOfAlgebraic K Q.ResidueField)
  have hσz : frobElement Kx hM_fun hP₀_deg hQ hram z ∈ Q.integers :=
    (stab_mem_integers_iff (frobElement_smul_eq Kx hM_fun hP₀_deg hQ hram) z).mpr hz
  change Q.valuation ((⟨frobElement Kx hM_fun hP₀_deg hQ hram z - z ^ Nat.card K,
    sub_mem hσz (pow_mem hz _)⟩ : Q.integers) : M_K) < 1
  rw [← Q.residue_eq_zero_iff_valuation_lt_one,
    show (⟨frobElement Kx hM_fun hP₀_deg hQ hram z - z ^ Nat.card K, sub_mem hσz (pow_mem hz _)⟩ : Q.integers) =
      ⟨frobElement Kx hM_fun hP₀_deg hQ hram z, hσz⟩ - (⟨z, hz⟩ : Q.integers) ^ Nat.card K from Subtype.ext rfl,
    map_sub, map_pow, sub_eq_zero]
  have h1 : (e σ_stab) (IsLocalRing.residue Q.integers ⟨z, hz⟩) =
      (FiniteField.frobeniusAlgEquivOfAlgebraic K Q.ResidueField)
        (IsLocalRing.residue Q.integers ⟨z, hz⟩) :=
    congrArg (fun f : Q.ResidueField ≃ₐ[K] Q.ResidueField ↦
      f (IsLocalRing.residue Q.integers ⟨z, hz⟩))
      (e.apply_symm_apply (FiniteField.frobeniusAlgEquivOfAlgebraic K Q.ResidueField))
  change residueAlgEquivOfStab Kx Q σ_stab (IsLocalRing.residue Q.integers ⟨z, hz⟩) = _ at h1
  rw [residueAlgEquivOfStab_residue Kx Q σ_stab ⟨z, hz⟩ hσz,
    FiniteField.coe_frobeniusAlgEquivOfAlgebraic] at h1
  change (IsLocalRing.residue Q.integers ⟨frobElement Kx hM_fun hP₀_deg hQ hram z, hσz⟩) =
      (IsLocalRing.residue Q.integers ⟨z, hz⟩) ^ Nat.card K
  rw [Nat.card_eq_fintype_card]
  exact h1

private lemma frobElement_unique
    {P₀ : TauCeti.Place K Kx} (hP₀_deg : P₀.degree = 1)
    {Q : TauCeti.Place K M_K} (hQ : Q.restrict K Kx = P₀)
    (hram : TauCeti.Place.ramificationIdx Kx Q = 1)
    {σ : M_K ≃ₐ[Kx] M_K} (hσ_smul : σ • Q = Q)
    (hσ_lt : ∀ z ∈ Q.integers, Q.valuation (σ z - z ^ Nat.card K) < 1) :
    σ = frobElement Kx hM_fun hP₀_deg hQ hram := by
  let f := frobElement Kx hM_fun hP₀_deg hQ hram
  let f_stab : MulAction.stabilizer (M_K ≃ₐ[Kx] M_K) Q :=
    ⟨f, MulAction.mem_stabilizer_iff.mpr (frobElement_smul_eq Kx hM_fun hP₀_deg hQ hram)⟩
  let σ_stab : MulAction.stabilizer (M_K ≃ₐ[Kx] M_K) Q :=
    ⟨σ, MulAction.mem_stabilizer_iff.mpr hσ_smul⟩
  have hhom : residueAlgEquivHom Kx Q σ_stab = residueAlgEquivHom Kx Q f_stab := by
    ext w; obtain ⟨⟨z, hz⟩, rfl⟩ := IsLocalRing.residue_surjective (R := Q.integers) w
    have hσz := (stab_mem_integers_iff hσ_smul z).mpr hz
    have hfz := (stab_mem_integers_iff (frobElement_smul_eq Kx hM_fun hP₀_deg hQ hram) z).mpr hz
    have hres_eq : ∀ {y : M_K} (hy : y ∈ Q.integers),
        Q.valuation (y - z ^ Nat.card K) < 1 →
        IsLocalRing.residue Q.integers ⟨y, hy⟩ = (IsLocalRing.residue Q.integers ⟨z, hz⟩) ^ Nat.card K := by
      intro y hy hlt
      rw [← sub_eq_zero, ← map_pow, ← map_sub]
      change IsLocalRing.residue Q.integers ⟨y - z ^ Nat.card K, sub_mem hy (pow_mem hz _)⟩ = 0
      rwa [Q.residue_eq_zero_iff_valuation_lt_one]
    exact (hres_eq hσz (hσ_lt z hz)).trans (hres_eq hfz (frobElement_valuation_lt Kx hM_fun hP₀_deg hQ hram hz)).symm
  exact congrArg Subtype.val (residueAlgEquivHom_injective Kx hM_fun Q hram hhom)

private lemma orderOf_frobElement
    {P₀ : TauCeti.Place K Kx} (hP₀_deg : P₀.degree = 1)
    {Q : TauCeti.Place K M_K} (hQ : Q.restrict K Kx = P₀)
    (hram : TauCeti.Place.ramificationIdx Kx Q = 1) :
    orderOf (frobElement Kx hM_fun hP₀_deg hQ hram) = Q.degree := by
  let _ := Fintype.ofFinite K
  have _ : FiniteDimensional K Q.ResidueField := Q.finiteDimensional_residueField hM_fun
  have _ : Finite Q.ResidueField := Module.finite_of_finite K
  have _ : Algebra.IsAlgebraic K Q.ResidueField := Algebra.IsAlgebraic.of_finite K _
  let e : MulAction.stabilizer (M_K ≃ₐ[Kx] M_K) Q ≃* (Q.ResidueField ≃ₐ[K] Q.ResidueField) :=
    MulEquiv.ofBijective (residueAlgEquivHom Kx Q)
      (residueAlgEquivHom_bijective Kx hM_fun hP₀_deg hQ hram)
  let σ_stab := e.symm (FiniteField.frobeniusAlgEquivOfAlgebraic K Q.ResidueField)
  rw [show orderOf (frobElement Kx hM_fun hP₀_deg hQ hram) = orderOf σ_stab from Subgroup.orderOf_coe σ_stab]
  dsimp only [σ_stab]
  rw [e.symm.orderOf_eq, FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic, TauCeti.Place.degree_eq_finrank]

private lemma stabilizer_eq_zpowers_frobElement
    {P₀ : TauCeti.Place K Kx} (hP₀_deg : P₀.degree = 1)
    {Q : TauCeti.Place K M_K} (hQ : Q.restrict K Kx = P₀)
    (hram : TauCeti.Place.ramificationIdx Kx Q = 1) :
    MulAction.stabilizer (M_K ≃ₐ[Kx] M_K) Q =
      Subgroup.zpowers (frobElement Kx hM_fun hP₀_deg hQ hram) := by
  let S := MulAction.stabilizer (M_K ≃ₐ[Kx] M_K) Q
  let Z := Subgroup.zpowers (frobElement Kx hM_fun hP₀_deg hQ hram)
  have hle : Z ≤ S := Subgroup.zpowers_le.mpr (MulAction.mem_stabilizer_iff.mpr
    (frobElement_smul_eq Kx hM_fun hP₀_deg hQ hram))
  have hcard_Z : Nat.card Z = Q.degree := by rw [Nat.card_zpowers, orderOf_frobElement]
  have hcard_S : Nat.card S = Q.degree := by
    have hm := TauCeti.Place.degree_eq_degree_restrict_mul_relativeDegree K Kx Q
    rw [hQ, hP₀_deg, one_mul] at hm
    exact (card_stabilizer_eq_relativeDegree Kx Q hram).trans hm.symm
  exact (Subgroup.eq_of_le_of_card_ge hle (by rw [hcard_Z, hcard_S])).symm

private lemma frobElement_mem_fixingSubgroup_iff
    (F'_sub : IntermediateField Kx M_K)
    {P₀ : TauCeti.Place K Kx} (hP₀_deg : P₀.degree = 1)
    {Q : TauCeti.Place K M_K} (hQ : Q.restrict K Kx = P₀)
    (hram : TauCeti.Place.ramificationIdx Kx Q = 1) :
    frobElement Kx hM_fun hP₀_deg hQ hram ∈ F'_sub.fixingSubgroup ↔
      let _ : Algebra K ↥F'_sub := ((algebraMap Kx ↥F'_sub).comp (algebraMap K Kx)).toAlgebra
      let _ : IsScalarTower K ↥F'_sub M_K := .of_algebraMap_eq fun c ↦ by
        rw [IsScalarTower.algebraMap_apply K Kx M_K, IsScalarTower.algebraMap_apply Kx ↥F'_sub M_K]; rfl
      (Q.restrict K ↥F'_sub).degree = 1 := by
  let _ : Algebra K ↥F'_sub := ((algebraMap Kx ↥F'_sub).comp (algebraMap K Kx)).toAlgebra
  have _ : IsScalarTower K Kx ↥F'_sub := .of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower K ↥F'_sub M_K := .of_algebraMap_eq fun c ↦ by
    rw [IsScalarTower.algebraMap_apply K Kx M_K, IsScalarTower.algebraMap_apply Kx ↥F'_sub M_K]; rfl
  have _ : IsScalarTower K K ↥F'_sub := .of_algebraMap_eq fun _ ↦ by simp
  have _ : IsScalarTower K K M_K := .of_algebraMap_eq fun _ ↦ by simp
  have _ : IsGalois ↥F'_sub M_K := IsGalois.tower_top_of_isGalois Kx ↥F'_sub M_K
  have _ : FiniteDimensional ↥F'_sub M_K := FiniteDimensional.right Kx ↥F'_sub M_K
  have _ : Algebra.IsIntegral Kx ↥F'_sub := Algebra.IsIntegral.of_finite Kx ↥F'_sub
  let P' := Q.restrict K ↥F'_sub
  have hram_F' : TauCeti.Place.ramificationIdx ↥F'_sub Q = 1 := by
    have hmul := TauCeti.Place.ramificationIdx_restrict_mul (F₀ := Kx) (k₁ := K) (F₁ := ↥F'_sub) Q
    rw [hram] at hmul; exact (mul_eq_one.mp hmul.symm).1
  have hrel_mul : Q.degree = P'.degree * TauCeti.Place.relativeDegree K ↥F'_sub Q :=
    TauCeti.Place.degree_eq_degree_restrict_mul_relativeDegree K ↥F'_sub Q
  have hcard_stab_F' : Nat.card (MulAction.stabilizer (M_K ≃ₐ[↥F'_sub] M_K) Q) =
      TauCeti.Place.relativeDegree K ↥F'_sub Q :=
    card_stabilizer_eq_relativeDegree (↥F'_sub) Q hram_F'
  have hstab_inter : Nat.card ((F'_sub.fixingSubgroup ⊓ Subgroup.zpowers
      (frobElement Kx hM_fun hP₀_deg hQ hram) : Subgroup (M_K ≃ₐ[Kx] M_K))) =
      TauCeti.Place.relativeDegree K ↥F'_sub Q := by
    rw [← stabilizer_eq_zpowers_frobElement Kx hM_fun hP₀_deg hQ hram]
    let e_stab : (MulAction.stabilizer (M_K ≃ₐ[↥F'_sub] M_K) Q) ≃
        ↥(F'_sub.fixingSubgroup ⊓ MulAction.stabilizer (M_K ≃ₐ[Kx] M_K) Q) :=
      { toFun := fun ⟨τ, hτ⟩ ↦ ⟨τ.restrictScalars Kx, ⟨by
          change τ.restrictScalars Kx ∈ F'_sub.fixingSubgroup
          rw [IntermediateField.mem_fixingSubgroup_iff]
          exact fun x hx ↦ τ.commutes ⟨x, hx⟩, by
          simp only [MulAction.mem_stabilizer_iff] at hτ ⊢
          exact (TauCeti.Place.restrictScalars_smul F'_sub τ Q).trans hτ⟩⟩
        invFun := fun ⟨τ, hτ⟩ ↦ ⟨F'_sub.fixingSubgroupEquiv ⟨τ, (Subgroup.mem_inf.mp hτ).1⟩, by
          have hτ2 : τ • Q = Q := MulAction.mem_stabilizer_iff.mp (Subgroup.mem_inf.mp hτ).2
          have heq : (F'_sub.fixingSubgroupEquiv ⟨τ, (Subgroup.mem_inf.mp hτ).1⟩).restrictScalars Kx = τ :=
            AlgEquiv.ext fun z ↦ congrFun (IntermediateField.coe_fixingSubgroupEquiv_apply F'_sub _) z
          have h_smul_eq := TauCeti.Place.restrictScalars_smul F'_sub
            (F'_sub.fixingSubgroupEquiv ⟨τ, (Subgroup.mem_inf.mp hτ).1⟩) Q
          rw [heq] at h_smul_eq
          exact MulAction.mem_stabilizer_iff.mpr (h_smul_eq.symm.trans hτ2)⟩
        left_inv := fun ⟨τ, _⟩ ↦ Subtype.ext (AlgEquiv.ext fun z ↦
          congrFun (IntermediateField.coe_fixingSubgroupEquiv_apply F'_sub _) z)
        right_inv := fun ⟨τ, _⟩ ↦ Subtype.ext (AlgEquiv.ext fun z ↦
          congrFun (IntermediateField.coe_fixingSubgroupEquiv_apply F'_sub _) z) }
    rw [← Nat.card_congr e_stab, hcard_stab_F']
  have _ : FiniteDimensional K Q.ResidueField := Q.finiteDimensional_residueField hM_fun
  have hQ_deg_pos : 0 < Q.degree := TauCeti.Place.one_le_degree Q
  let Z := Subgroup.zpowers (frobElement Kx hM_fun hP₀_deg hQ hram)
  have hcard_Z : Nat.card Z = Q.degree := by rw [Nat.card_zpowers, orderOf_frobElement]
  constructor
  · intro hmem
    rw [inf_of_le_right (Subgroup.zpowers_le.mpr hmem), Nat.card_zpowers, orderOf_frobElement] at hstab_inter
    rw [← hstab_inter] at hrel_mul
    exact mul_right_cancel₀ hQ_deg_pos.ne' (by simpa [one_mul] using hrel_mul.symm)
  · intro hP'_deg1
    change P'.degree = 1 at hP'_deg1
    rw [hP'_deg1, one_mul] at hrel_mul
    rw [← hrel_mul] at hstab_inter
    have heq_sub : F'_sub.fixingSubgroup ⊓ Z = Z :=
      Subgroup.eq_of_le_of_card_ge inf_le_right (by rw [hstab_inter, hcard_Z])
    have hmem : frobElement Kx hM_fun hP₀_deg hQ hram ∈ F'_sub.fixingSubgroup ⊓ Z :=
      heq_sub.symm ▸ Subgroup.mem_zpowers _
    exact (Subgroup.mem_inf.mp hmem).1

end FrobElementSection
end FrobStabGalois
end FrobSection

-- Stage 4d: Ramified degree-1 places bound via Hurwitz
private theorem ramified_places_bound
    {K Kx M_K : Type*} [Field K] [Finite K] [Field Kx] [Field M_K]
    [Algebra K Kx] [Algebra K M_K] [Algebra Kx M_K] [IsScalarTower K Kx M_K]
    [FiniteDimensional Kx M_K] [Algebra.IsSeparable Kx M_K]
    (hKx_fun : TauCeti.IsFunctionField K Kx) (hex_Kx : IsIntegrallyClosedIn K Kx)
    (hM_fun : TauCeti.IsFunctionField K M_K) (hex_M : IsIntegrallyClosedIn K M_K) :
    {P₀ : TauCeti.Place K Kx | P₀.degree = 1 ∧
      ¬ ∀ Q : TauCeti.Place K M_K, Q.restrict K Kx = P₀ →
        TauCeti.Place.ramificationIdx Kx Q = 1}.ncard ≤
      2 * TauCeti.genus K M_K + 2 * Module.finrank Kx M_K := by
  classical
  have hhurw := TauCeti.hurwitz_genus_formula_geometricDegree (k := K) (k' := K) (F := Kx) (F' := M_K)
    hKx_fun hM_fun hex_Kx hex_M
  rw [TauCeti.geometricDegree_eq_finrank] at hhurw
  let D := TauCeti.Divisor.different K M_K hKx_fun
  have hD_nonneg : 0 ≤ D := TauCeti.Divisor.different_nonneg K M_K hKx_fun
  have hsupp_card_le : (D.support.card : ℤ) ≤ TauCeti.Divisor.degree D := by
    rw [TauCeti.Divisor.degree_eq_sum_support]
    calc (D.support.card : ℤ) = ∑ _Q ∈ D.support, (1 : ℤ) := by simp
      _ ≤ ∑ Q ∈ D.support, D.coeff Q * (Q.degree : ℤ) := Finset.sum_le_sum fun Q hQ ↦ by
          have hc1 : 1 ≤ D.coeff Q := by
            have := TauCeti.AlgebraicGeometry.WeilDivisor.coeff_nonneg hD_nonneg Q
            have := TauCeti.AlgebraicGeometry.WeilDivisor.mem_support_iff.mp hQ
            omega
          have hd1 : (1 : ℤ) ≤ Q.degree := by
            exact_mod_cast TauCeti.Place.one_le_degree_of_isFunctionField Q hM_fun
          nlinarith
  let S_ram : Set (TauCeti.Place K Kx) :=
    {P₀ : TauCeti.Place K Kx | P₀.degree = 1 ∧
      ¬ ∀ Q : TauCeti.Place K M_K, Q.restrict K Kx = P₀ →
        TauCeti.Place.ramificationIdx Kx Q = 1}
  have hex_witness : ∀ P₀ ∈ S_ram, ∃ Q : TauCeti.Place K M_K,
      Q.restrict K Kx = P₀ ∧ Q ∈ D.support := fun P₀ hP₀ ↦ by
    obtain ⟨Q, hQ, hram_ne⟩ := by simpa using hP₀.2
    have hram_gt : 1 < TauCeti.Place.ramificationIdx Kx Q := by
      have := TauCeti.Place.ramificationIdx_pos Kx Q; omega
    exact ⟨Q, hQ, TauCeti.Divisor.mem_support_different_of_one_lt_ramificationIdx K M_K hKx_fun hram_gt⟩
  let f : S_ram → D.support := fun P₀ ↦
    ⟨(hex_witness P₀.1 P₀.2).choose, (hex_witness P₀.1 P₀.2).choose_spec.2⟩
  have hf_inj : Function.Injective f := fun P₁ P₂ heq ↦ Subtype.ext <| by
    have hQ₁ := (hex_witness P₁.1 P₁.2).choose_spec.1
    have hQ₂ := (hex_witness P₂.1 P₂.2).choose_spec.1
    dsimp only [f] at heq
    simp only [Subtype.mk.injEq] at heq
    rw [heq] at hQ₁
    exact hQ₁.symm.trans hQ₂
  have _ : Finite S_ram := Finite.of_injective f hf_inj
  have hncard_le : S_ram.ncard ≤ D.support.card := by
    calc S_ram.ncard = Nat.card S_ram := (Nat.card_coe_set_eq S_ram).symm
      _ ≤ Nat.card D.support := Nat.card_le_card_of_injective f hf_inj
      _ = D.support.card := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  have : (0 : ℤ) ≤ TauCeti.genus K Kx := Int.natCast_nonneg _
  have : (0 : ℤ) ≤ Module.finrank Kx M_K := Int.natCast_nonneg _
  have hmul : (-2 : ℤ) * Module.finrank Kx M_K ≤
      (2 * (TauCeti.genus K Kx : ℤ) - 2) * Module.finrank Kx M_K := by nlinarith
  show S_ram.ncard ≤ 2 * TauCeti.genus K M_K + 2 * Module.finrank Kx M_K
  exact Int.ofNat_le.mp ((Int.ofNat_le.mpr hncard_le).trans (hsupp_card_le.trans (by
    push_cast; linarith)))

-- Stage 2: Constant extension of a Galois setup
private lemma galois_constant_extension
    {K₀ M₀ K M_K : Type*} [Field K₀] [Finite K₀] [Field M₀] [Algebra K₀ M₀]
    [Field K] [Finite K] [Algebra K₀ K] [Field M_K] [Algebra K₀ M_K]
    [Algebra M₀ M_K] [Algebra K M_K] [IsScalarTower K₀ M₀ M_K] [IsScalarTower K₀ K M_K]
    (hM₀_fun : TauCeti.IsFunctionField K₀ M₀) (hex₀ : IsIntegrallyClosedIn K₀ M₀)
    {x₀ : M₀} (hx₀ : Transcendental K₀ x₀)
    [FiniteDimensional K₀⟮x₀⟯ M₀] [IsGalois K₀⟮x₀⟯ M₀]
    (hcomp_MK : TauCeti.constantCompositum M₀ K M_K = ⊤) :
    TauCeti.IsFunctionField K M_K ∧
      let x_MK : M_K := algebraMap M₀ M_K x₀
      Transcendental K x_MK ∧ FiniteDimensional K⟮x_MK⟯ M_K ∧ IsGalois K⟮x_MK⟯ M_K ∧
      Module.finrank K⟮x_MK⟯ M_K = Module.finrank K₀⟮x₀⟯ M₀ := by
  classical
  have _ : PerfectField K₀ := PerfectField.ofFinite
  have _ : FiniteDimensional K₀ K := finiteDimensional_of_finite K₀ K
  have _ : Algebra.IsAlgebraic K₀ K := Algebra.IsAlgebraic.of_finite K₀ K
  have _ : Algebra.IsSeparable K₀ K := inferInstance
  let x_MK : M_K := algebraMap M₀ M_K x₀
  have hMK_fun : TauCeti.IsFunctionField K M_K :=
    TauCeti.IsFunctionField.of_constantCompositum_eq_top hM₀_fun hcomp_MK
  have hx_MK : Transcendental K x_MK :=
    ((transcendental_algebraMap_iff (algebraMap M₀ M_K).injective).mpr hx₀).extendScalars K
  have hfin_Kx : FiniteDimensional K⟮x_MK⟯ M_K :=
    TauCeti.finiteDimensional_adjoin_simple_of_constantCompositum_eq_top (k := K₀) hcomp_MK x₀
  have hfinrank_eq : Module.finrank K⟮x_MK⟯ M_K = Module.finrank K₀⟮x₀⟯ M₀ :=
    TauCeti.finrank_over_adjoin_simple_eq_of_constantCompositum_eq_top (k := K₀) hex₀ hcomp_MK x₀
  have hgal_Kx : IsGalois K⟮x_MK⟯ M_K := by
    obtain ⟨y, hy⟩ := Field.exists_primitive_element K₀⟮x₀⟯ M₀
    let y_MK : M_K := algebraMap M₀ M_K y
    have hle : K₀⟮x_MK⟯ ≤ (K⟮x_MK⟯).restrictScalars K₀ :=
      IntermediateField.adjoin_simple_le_iff.mpr (IntermediateField.mem_adjoin_simple_self K x_MK)
    let ι0K : K₀⟮x₀⟯ →+* K⟮x_MK⟯ :=
      (IntermediateField.inclusion hle).toRingHom.comp (adjoinSimpleAlgHom x₀).toRingHom
    let p_0 : K₀⟮x₀⟯[X] := minpoly K₀⟮x₀⟯ y
    let p_K : K⟮x_MK⟯[X] := p_0.map ι0K
    have hy_int : IsIntegral K₀⟮x₀⟯ y := Algebra.IsIntegral.isIntegral y
    have hpK_sep : p_K.Separable :=
      Polynomial.Separable.map (Algebra.IsSeparable.isSeparable K₀⟮x₀⟯ y)
    have hcomp_eval : (algebraMap K⟮x_MK⟯ M_K).comp ι0K =
        (algebraMap M₀ M_K).comp (algebraMap K₀⟮x₀⟯ M₀) := RingHom.ext fun a ↦
      (IsScalarTower.algebraMap_apply K₀⟮x₀⟯ M₀ M_K a).symm
    have hpK_splits : (p_K.map (algebraMap K⟮x_MK⟯ M_K)).Splits := by
      dsimp only [p_K]
      rw [Polynomial.map_map, hcomp_eval, ← Polynomial.map_map]
      have _ : Normal K₀⟮x₀⟯ M₀ := inferInstance
      exact (Normal.splits (F := K₀⟮x₀⟯) (x := y) inferInstance).map _
    have hy_eval_pK : Polynomial.aeval y_MK p_K = 0 := by
      dsimp only [p_K]
      rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp_eval, ← Polynomial.hom_eval₂]
      have hroot : Polynomial.eval₂ (algebraMap K₀⟮x₀⟯ M₀) y p_0 = 0 := minpoly.aeval K₀⟮x₀⟯ y
      rw [hroot, map_zero]
    have hy_int_K : IsIntegral K⟮x_MK⟯ y_MK := ⟨p_K, (minpoly.monic hy_int).map _, hy_eval_pK⟩
    have hadj_if_top : K⟮x_MK⟯⟮y_MK⟯ = ⊤ := by
      rw [eq_top_iff]
      rintro z -
      have hz : z ∈ TauCeti.constantCompositum M₀ K M_K := hcomp_MK ▸ IntermediateField.mem_top
      rw [TauCeti.constantCompositum_def] at hz
      let S : IntermediateField K₀ M_K := (K⟮x_MK⟯⟮y_MK⟯).restrictScalars K₀
      change z ∈ S
      induction hz using IntermediateField.adjoin_induction with
      | mem _ h =>
          rcases h with ⟨c, rfl⟩
          exact (K⟮x_MK⟯⟮y_MK⟯).algebraMap_mem (algebraMap K K⟮x_MK⟯ c)
      | algebraMap m =>
          have hm : m ∈ K₀⟮x₀⟯⟮y⟯ := hy ▸ IntermediateField.mem_top
          induction hm using IntermediateField.adjoin_induction with
          | mem _ h =>
              rcases h with rfl
              exact IntermediateField.mem_adjoin_simple_self K⟮x_MK⟯ y_MK
          | algebraMap a =>
              change algebraMap M₀ M_K (algebraMap K₀⟮x₀⟯ M₀ a) ∈ K⟮x_MK⟯⟮y_MK⟯
              rw [← IsScalarTower.algebraMap_apply K₀⟮x₀⟯ M₀ M_K]
              exact (K⟮x_MK⟯⟮y_MK⟯).algebraMap_mem ⟨(ι0K a : M_K), (ι0K a).2⟩
          | add _ _ _ _ ha hb => rw [map_add]; exact add_mem ha hb
          | mul _ _ _ _ ha hb => rw [map_mul]; exact mul_mem ha hb
          | inv _ _ ha => rw [map_inv₀]; exact inv_mem ha
      | add _ _ _ _ ha hb => exact add_mem ha hb
      | mul _ _ _ _ ha hb => exact mul_mem ha hb
      | inv _ _ ha => exact inv_mem ha
    have hadj_top : Algebra.adjoin K⟮x_MK⟯ (p_K.rootSet M_K) = ⊤ :=
      eq_top_iff.mpr <| (Algebra.adjoin_eq_top_of_intermediateField
        (fun _ h ↦ by rcases Set.mem_singleton_iff.mp h with rfl; exact hy_int_K.isAlgebraic)
        hadj_if_top) ▸ Algebra.adjoin_mono (Set.singleton_subset_iff.mpr <|
          Polynomial.mem_rootSet.mpr ⟨Polynomial.map_ne_zero (minpoly.ne_zero hy_int), hy_eval_pK⟩)
    have _ : Polynomial.IsSplittingField K⟮x_MK⟯ M_K p_K := ⟨hpK_splits, hadj_top⟩
    have _ : Normal K⟮x_MK⟯ M_K := Normal.of_isSplittingField p_K
    have _ : Algebra.IsSeparable K⟮x_MK⟯ M_K :=
      Algebra.isSeparable_of_separable_splitting_field K⟮x_MK⟯ M_K hpK_sep
    exact ⟨⟩
  exact ⟨hMK_fun, hx_MK, hfin_Kx, hgal_Kx, hfinrank_eq⟩

-- Stage 3 & Stage 4b: Galois twists
section TwistSection

private def fixedPointsSubfieldEquiv {K F : Type*} [Field K] [Field F] [Algebra K F]
    (H : Subgroup (F ≃ₐ[K] F)) :
    ↥(FixedPoints.subfield H F) ≃+* ↥(IntermediateField.fixedField H) where
  toFun x := ⟨x.1, x.2⟩
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

private noncomputable def twistTensEquiv
    {K M_K L M_L : Type*} [Field K] [Finite K] [Field M_K] [Field L] [Finite L] [Field M_L]
    [Algebra K M_K] [Algebra K L] [Algebra K M_L] [Algebra M_K M_L] [Algebra L M_L]
    [IsScalarTower K M_K M_L] [IsScalarTower K L M_L]
    (hex_M : IsIntegrallyClosedIn K M_K)
    (hcomp_ML : TauCeti.constantCompositum M_K L M_L = ⊤) :
    M_K ⊗[K] L ≃ₐ[K] M_L := by
  have _ : PerfectField K := PerfectField.ofFinite
  have _ : FiniteDimensional K L := finiteDimensional_of_finite K L
  have _ : Algebra.IsSeparable K L := inferInstance
  let A_if : IntermediateField K M_L := (IsScalarTower.toAlgHom K M_K M_L).fieldRange
  let B_if : IntermediateField K M_L := (IsScalarTower.toAlgHom K L M_L).fieldRange
  have _ : Finite B_if :=
    Finite.of_equiv L (AlgEquiv.ofInjectiveField (IsScalarTower.toAlgHom K L M_L)).toEquiv
  have _ : Algebra.IsAlgebraic K ↥B_if := Algebra.IsAlgebraic.of_finite K ↥B_if
  have hld_if : B_if.toSubalgebra.LinearDisjoint A_if.toSubalgebra :=
    TauCeti.linearDisjoint_fieldRange_of_isIntegrallyClosedIn (k := K) (F := M_K) (k' := L)
      (E := M_L) hex_M
  have hld : A_if.toSubalgebra.LinearDisjoint B_if.toSubalgebra := hld_if.symm
  have hsup : A_if.toSubalgebra ⊔ B_if.toSubalgebra = ⊤ := by
    have h_alg := TauCeti.adjoin_range_algebraMap_of_constantCompositum_eq_top (k := K) hcomp_ML
    refine eq_top_iff.mpr <| by
      rintro z -
      have hz : z ∈ Algebra.adjoin M_K (Set.range (algebraMap L M_L)) := h_alg ▸ Algebra.mem_top
      induction hz using Algebra.adjoin_induction with
      | mem _ h => rcases h with ⟨l, rfl⟩; exact (le_sup_right : B_if.toSubalgebra ≤ _) ⟨l, rfl⟩
      | algebraMap m => exact (le_sup_left : A_if.toSubalgebra ≤ _) ⟨m, rfl⟩
      | add _ _ _ _ ha hb => exact add_mem ha hb
      | mul _ _ _ _ ha hb => exact mul_mem ha hb
  exact (Algebra.TensorProduct.congr
      (AlgEquiv.ofInjectiveField (IsScalarTower.toAlgHom K M_K M_L))
      (AlgEquiv.ofInjectiveField (IsScalarTower.toAlgHom K L M_L))).trans
    (hld.mulMap.trans ((Subalgebra.equivOfEq _ _ hsup).trans Subalgebra.topEquiv))

private lemma twistTensEquiv_tmul
    {K M_K L M_L : Type*} [Field K] [Finite K] [Field M_K] [Field L] [Finite L] [Field M_L]
    [Algebra K M_K] [Algebra K L] [Algebra K M_L] [Algebra M_K M_L] [Algebra L M_L]
    [IsScalarTower K M_K M_L] [IsScalarTower K L M_L]
    (hex_M : IsIntegrallyClosedIn K M_K)
    (hcomp_ML : TauCeti.constantCompositum M_K L M_L = ⊤)
    (m : M_K) (l : L) :
    twistTensEquiv hex_M hcomp_ML (m ⊗ₜ[K] l) = algebraMap M_K M_L m * algebraMap L M_L l := rfl

private noncomputable def frobL
    (K L : Type*) [Field K] [Finite K] [Field L] [Finite L] [Algebra K L] : L ≃ₐ[K] L :=
  let _ := Fintype.ofFinite K; have _ := Algebra.IsAlgebraic.of_finite K L
  FiniteField.frobeniusAlgEquivOfAlgebraic K L

private lemma frobL_apply
    {K L : Type*} [Field K] [Finite K] [Field L] [Finite L] [Algebra K L] (l : L) :
    frobL K L l = l ^ Nat.card K := by
  let _ := Fintype.ofFinite K; have _ := Algebra.IsAlgebraic.of_finite K L
  simp [frobL, Nat.card_eq_fintype_card]

private lemma orderOf_frobL
    {K L : Type*} [Field K] [Finite K] [Field L] [Finite L] [Algebra K L] :
    orderOf (frobL K L) = Module.finrank K L := by
  let _ := Fintype.ofFinite K; have _ := Algebra.IsAlgebraic.of_finite K L
  exact FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic K L

private lemma finite_zpowers_of_orderOf_pos {G : Type*} [Group G] {g : G} (hg : 0 < orderOf g) :
    Finite (Subgroup.zpowers g) := by
  have _ : IsOfFinOrder g := isOfFinOrder_iff_pow_eq_one.mpr ⟨orderOf g, hg, pow_orderOf_eq_one g⟩
  exact Nat.finite_of_card_ne_zero (by rw [Nat.card_zpowers]; exact hg.ne')

private lemma valuation_sub_lt_one
    {F : Type*} [Field F] {v : Valuation F (WithZero (Multiplicative ℤ))}
    {a b : F} (ha : v a < 1) (hb : v b < 1) : v (a - b) < 1 := by
  rw [sub_eq_add_neg]; exact (v.map_add a (-b)).trans_lt (max_lt ha (by rwa [Valuation.map_neg]))

private lemma valuation_sum_lt_one
    {ι F : Type*} [Field F] (s : Finset ι)
    {v : Valuation F (WithZero (Multiplicative ℤ))} (f : ι → F)
    (hf : ∀ i ∈ s, v (f i) < 1) : v (∑ i ∈ s, f i) < 1 := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty, map_zero]; exact WithZero.zero_lt_coe 1
  | insert i s hi ih =>
      rw [Finset.sum_insert hi]
      exact (v.map_add _ _).trans_lt (max_lt (hf i (Finset.mem_insert_self i s))
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)))

private lemma valuation_add_eq_one_of_lt
    {F : Type*} [Field F] {v : Valuation F (WithZero (Multiplicative ℤ))}
    {a b : F} (ha : v a < 1) (hb : v b = 1) : v (a + b) = 1 := by
  refine le_antisymm ((v.map_add a b).trans (max_le ha.le hb.le)) (le_of_not_gt fun hlt ↦ ?_)
  have h1 : v b ≤ max (v (a + b)) (v (-a)) := by
    simpa [sub_eq_add_neg, add_assoc] using v.map_add (a + b) (-a)
  rw [Valuation.map_neg] at h1
  exact absurd (hb ▸ h1.trans_lt (max_lt hlt ha)) (lt_irrefl 1)

private lemma valuation_lt_one_iff {F : Type*} [Field F]
    (v : Valuation F (WithZero (Multiplicative ℤ))) {u : F} (hu : u ≠ 0) :
    v u < 1 ↔ v u ≤ 1 ∧ ¬ (v u⁻¹ ≤ 1) := by
  have hvu_pos : 0 < v u := zero_lt_iff.mpr ((Valuation.ne_zero_iff v).mpr hu)
  rw [map_inv₀]
  refine ⟨fun hlt ↦ ⟨hlt.le, fun hinv ↦ ?_⟩,
    fun ⟨hle, hnot⟩ ↦ lt_of_le_of_ne hle fun heq ↦ hnot (by rw [heq, inv_one])⟩
  have hmul : v u * (v u)⁻¹ < 1 := mul_lt_one_of_lt_of_le hlt hinv
  rw [mul_inv_cancel₀ hvu_pos.ne'] at hmul
  exact lt_irrefl 1 hmul

private lemma valuation_lt_one_restrict
    {k F₀ F₁ : Type*} [Field k] [Field F₀] [Field F₁]
    [Algebra k F₀] [Algebra k F₁] [Algebra F₀ F₁] [IsScalarTower k F₀ F₁]
    [Algebra.IsIntegral F₀ F₁]
    (R : TauCeti.Place k F₁) (a : F₀) :
    (R.restrict k F₀).valuation a < 1 ↔ R.valuation (algebraMap F₀ F₁ a) < 1 := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  · rw [valuation_lt_one_iff (R.restrict k F₀).valuation ha,
      valuation_lt_one_iff R.valuation ((map_ne_zero (algebraMap F₀ F₁)).mpr ha),
      ← (R.restrict k F₀).mem_integers_iff, ← (R.restrict k F₀).mem_integers_iff,
      ← R.mem_integers_iff, ← R.mem_integers_iff,
      TauCeti.Place.mem_integers_restrict_iff k F₀ R a,
      TauCeti.Place.mem_integers_restrict_iff k F₀ R a⁻¹, map_inv₀]

section TwistAut
variable {K M_K L M_L : Type*} (Kx : Type*) [Field K] [Finite K] [Field Kx] [Field M_K]
  [Field L] [Finite L] [Field M_L]
  [Algebra K Kx] [Algebra K M_K] [Algebra Kx M_K] [IsScalarTower K Kx M_K]
  [Algebra K L] [Algebra K M_L] [Algebra M_K M_L] [Algebra L M_L]
  [IsScalarTower K M_K M_L] [IsScalarTower K L M_L]
  (hex_M : IsIntegrallyClosedIn K M_K)
  (hcomp_ML : TauCeti.constantCompositum M_K L M_L = ⊤)

private noncomputable def twistAut (σ : M_K ≃ₐ[Kx] M_K) : M_L ≃ₐ[K] M_L :=
  (twistTensEquiv hex_M hcomp_ML).symm.trans
    ((Algebra.TensorProduct.congr (σ.restrictScalars K) (frobL K L)).trans
      (twistTensEquiv hex_M hcomp_ML))

private lemma twistAut_algebraMap_M (σ : M_K ≃ₐ[Kx] M_K) (m : M_K) :
    twistAut Kx hex_M hcomp_ML σ (algebraMap M_K M_L m) = algebraMap M_K M_L (σ m) := by
  have hm : algebraMap M_K M_L m = twistTensEquiv hex_M hcomp_ML (m ⊗ₜ[K] (1 : L)) := by
    rw [twistTensEquiv_tmul, map_one, mul_one]
  rw [hm, twistAut, AlgEquiv.trans_apply, AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply,
    Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul (R := K) (S := K)]
  simp [twistTensEquiv_tmul]

private lemma twistAut_algebraMap_L (σ : M_K ≃ₐ[Kx] M_K) (l : L) :
    twistAut Kx hex_M hcomp_ML σ (algebraMap L M_L l) = (algebraMap L M_L l) ^ Nat.card K := by
  have hl : algebraMap L M_L l = twistTensEquiv hex_M hcomp_ML ((1 : M_K) ⊗ₜ[K] l) := by
    rw [twistTensEquiv_tmul, map_one, one_mul]
  rw [hl, twistAut, AlgEquiv.trans_apply, AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply,
    Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul (R := K) (S := K)]
  simp [twistTensEquiv_tmul, frobL_apply]

private lemma twistAut_pow_tmul (σ : M_K ≃ₐ[Kx] M_K) (k : ℕ) (m : M_K) (l : L) :
    (twistAut Kx hex_M hcomp_ML σ ^ k) (twistTensEquiv hex_M hcomp_ML (m ⊗ₜ[K] l)) =
      twistTensEquiv hex_M hcomp_ML (((σ ^ k) m) ⊗ₜ[K] ((frobL K L ^ k) l)) := by
  induction k generalizing m l with
  | zero => simp
  | succ k ih =>
      rw [pow_succ', AlgEquiv.mul_apply, ih, twistAut, AlgEquiv.trans_apply,
        AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply, Algebra.TensorProduct.congr_apply,
        Algebra.TensorProduct.map_tmul (R := K) (S := K)]
      change twistTensEquiv hex_M hcomp_ML (σ ((σ ^ k) m) ⊗ₜ[K] frobL K L ((frobL K L ^ k) l)) = _
      rw [pow_succ', pow_succ', AlgEquiv.mul_apply, AlgEquiv.mul_apply]

private lemma orderOf_twistAut [FiniteDimensional Kx M_K]
    (σ : M_K ≃ₐ[Kx] M_K) (hdeg_L : Module.finrank K L = orderOf σ) :
    orderOf (twistAut Kx hex_M hcomp_ML σ) = orderOf σ := by
  have hord_frob : orderOf (frobL K L) = orderOf σ := orderOf_frobL.trans hdeg_L
  refine orderOf_eq_of_pow_and_pow_div_prime ?_ ?_
  · ext z
    obtain ⟨t, rfl⟩ := (twistTensEquiv hex_M hcomp_ML).surjective z
    induction t using TensorProduct.inductionOn with
    | tmul m l =>
        rw [twistAut_pow_tmul, pow_orderOf_eq_one, ← hord_frob, pow_orderOf_eq_one]; simp
    | add x y hx hy => simp [map_add, hx, hy]
  · intro p hp hp_dvd hpow
    have hpowL : frobL K L ^ (orderOf σ / p) = 1 := by
      ext l
      have h1 := congrArg (fun f : M_L ≃ₐ[K] M_L ↦ f (algebraMap L M_L l)) hpow
      have hl : algebraMap L M_L l = twistTensEquiv hex_M hcomp_ML ((1 : M_K) ⊗ₜ[K] l) := by
        rw [twistTensEquiv_tmul, map_one, one_mul]
      rw [hl, twistAut_pow_tmul, AlgEquiv.one_apply, twistTensEquiv_tmul, twistTensEquiv_tmul,
        map_one, map_one, one_mul, one_mul] at h1
      exact (algebraMap L M_L).injective h1
    have hdvd := orderOf_dvd_of_pow_eq_one hpowL
    rw [hord_frob] at hdvd
    have := Nat.div_lt_self (orderOf_pos σ) hp.one_lt
    have := Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd (orderOf_pos σ) hp_dvd) hp.pos) hdvd
    omega

private noncomputable def twistFixedField (σ : M_K ≃ₐ[Kx] M_K) : IntermediateField K M_L :=
  IntermediateField.fixedField (Subgroup.zpowers (twistAut Kx hex_M hcomp_ML σ))

private lemma twistFixedField_props [FiniteDimensional Kx M_K]
    (hex_ML : IsIntegrallyClosedIn L M_L)
    (σ : M_K ≃ₐ[Kx] M_K) (hdeg_L : Module.finrank K L = orderOf σ) :
    let E_σ := twistFixedField Kx hex_M hcomp_ML σ
    Module.finrank ↥E_σ M_L = orderOf σ ∧
      FiniteDimensional ↥E_σ M_L ∧
      IsIntegrallyClosedIn K ↥E_σ ∧
      TauCeti.constantCompositum ↥E_σ L M_L = ⊤ ∧
      (∀ a : Kx, algebraMap M_K M_L (algebraMap Kx M_K a) ∈ E_σ) := by
  classical
  let φ := twistAut Kx hex_M hcomp_ML σ
  let H : Subgroup (M_L ≃ₐ[K] M_L) := Subgroup.zpowers φ
  let E_σ := twistFixedField Kx hex_M hcomp_ML σ
  have hord_φ : orderOf φ = orderOf σ := orderOf_twistAut Kx hex_M hcomp_ML σ hdeg_L
  have _ : Finite H := finite_zpowers_of_orderOf_pos (hord_φ ▸ orderOf_pos σ)
  let _ : Fintype H := Fintype.ofFinite H
  have hfin_EM : Module.finrank ↥E_σ M_L = orderOf σ := by
    have hr := Algebra.finrank_eq_of_equiv_equiv (fixedPointsSubfieldEquiv H) (RingEquiv.refl M_L)
      (RingHom.ext fun _ ↦ rfl)
    exact hr.symm.trans (by
      rw [FixedPoints.finrank_eq_card H M_L, ← Nat.card_eq_fintype_card, Nat.card_zpowers, hord_φ])
  have hfd_EM : FiniteDimensional ↥E_σ M_L :=
    Module.finite_of_finrank_pos (by rw [hfin_EM]; exact orderOf_pos σ)
  have hex_E : IsIntegrallyClosedIn K ↥E_σ := by
    rw [TauCeti.isIntegrallyClosedIn_iff_forall_isAlgebraic]
    intro z hz
    rw [TauCeti.isIntegrallyClosedIn_iff_forall_isAlgebraic] at hex_ML
    obtain ⟨l, hl⟩ := hex_ML (algebraMap ↥E_σ M_L z)
      (hz.isIntegral.algebraMap.tower_top (A := L)).isAlgebraic
    have hfix : φ (algebraMap L M_L l) = algebraMap L M_L l :=
      hl ▸ z.2 ⟨φ, Subgroup.mem_zpowers φ⟩
    rw [twistAut_algebraMap_L, ← map_pow] at hfix
    obtain ⟨c, hc⟩ :=
      (TauCeti.FiniteField.pow_natCard_eq_self_iff_mem_range_algebraMap l).mp
        ((algebraMap L M_L).injective hfix)
    exact ⟨c, Subtype.ext <| by change algebraMap K M_L c = z.1; rw [IsScalarTower.algebraMap_apply K L M_L, hc, hl]; rfl⟩
  have _ : PerfectField K := PerfectField.ofFinite
  have _ : FiniteDimensional K L := finiteDimensional_of_finite K L
  have _ : Algebra.IsSeparable K L := inferInstance
  have hcomp_E : TauCeti.constantCompositum ↥E_σ L M_L = ⊤ := by
    have hrank := TauCeti.finrank_constantCompositum_eq_finrank_of_isSeparable ↥E_σ L M_L hex_E
    rw [hdeg_L, ← hfin_EM] at hrank
    have hsub : (TauCeti.constantCompositum ↥E_σ L M_L).toSubalgebra.toSubmodule = ⊤ :=
      Submodule.eq_top_of_finrank_eq hrank
    exact le_antisymm le_top fun z _ ↦
      (hsub ▸ Submodule.mem_top : z ∈ (TauCeti.constantCompositum ↥E_σ L M_L).toSubalgebra.toSubmodule)
  have hfix_Kx : ∀ a : Kx, algebraMap M_K M_L (algebraMap Kx M_K a) ∈ E_σ := by
    intro a
    rw [show _ ∈ E_σ ↔ _ ∈ IntermediateField.fixedField H from Iff.rfl,
      IntermediateField.mem_fixedField_iff]
    rintro _ ⟨k, rfl⟩
    have hfix1 : φ (algebraMap M_K M_L (algebraMap Kx M_K a)) =
        algebraMap M_K M_L (algebraMap Kx M_K a) := by
      rw [twistAut_algebraMap_M, AlgEquiv.commutes]
    induction k using Int.induction_on with
    | zero => simp
    | succ _ ih => dsimp only; rw [zpow_add, zpow_one, AlgEquiv.mul_apply, hfix1, ih]
    | pred _ ih => dsimp only; rw [zpow_sub, zpow_one, AlgEquiv.mul_apply, AlgEquiv.aut_inv, φ.symm_apply_eq.mpr hfix1.symm, ih]
  exact ⟨hfin_EM, hfd_EM, hex_E, hcomp_E, hfix_Kx⟩

end TwistAut

private lemma twistAut_smul_restrict
    {K M_K L M_L : Type*} (Kx : Type*) [Field K] [Finite K] [Field Kx] [Field M_K]
    [Field L] [Finite L] [Field M_L]
    [Algebra K Kx] [Algebra K M_K] [Algebra Kx M_K] [IsScalarTower K Kx M_K]
    [Algebra K L] [Algebra K M_L] [Algebra M_K M_L] [Algebra L M_L]
    [IsScalarTower K M_K M_L] [IsScalarTower K L M_L]
    [Algebra.IsIntegral M_K M_L]
    (hex_M : IsIntegrallyClosedIn K M_K)
    (hcomp_ML : TauCeti.constantCompositum M_K L M_L = ⊤)
    (σ : M_K ≃ₐ[Kx] M_K) (R : TauCeti.Place K M_L) :
    (twistAut Kx hex_M hcomp_ML σ • R).restrict K M_K = σ • (R.restrict K M_K) := by
  let φ := twistAut Kx hex_M hcomp_ML σ
  refine TauCeti.Place.integers_injective (SetLike.ext fun m ↦ ?_)
  rw [TauCeti.Place.mem_integers_restrict_iff K M_K, TauCeti.Place.mem_integers_smul_iff φ R,
    TauCeti.Place.mem_integers_smul_iff σ (R.restrict K M_K),
    TauCeti.Place.mem_integers_restrict_iff K M_K]
  have hinv : φ.symm (algebraMap M_K M_L m) = algebraMap M_K M_L (σ.symm m) := by
    apply φ.injective; rw [φ.apply_symm_apply, twistAut_algebraMap_M]
    exact congrArg (algebraMap M_K M_L) (σ.apply_symm_apply m).symm
  change φ.symm (algebraMap M_K M_L m) ∈ R.integers ↔ algebraMap M_K M_L (σ.symm m) ∈ R.integers
  rw [hinv]

section TwistFixedAlg
variable {K M_K L M_L : Type*} (Kx : Type*) [Field K] [Finite K] [Field Kx] [Field M_K]
  [Field L] [Finite L] [Field M_L]
  [Algebra K Kx] [Algebra K M_K] [Algebra Kx M_K] [IsScalarTower K Kx M_K]
  [FiniteDimensional Kx M_K]
  [Algebra K L] [Algebra K M_L] [Algebra M_K M_L] [Algebra L M_L]
  [IsScalarTower K M_K M_L] [IsScalarTower K L M_L]
  (hex_M : IsIntegrallyClosedIn K M_K) (hcomp_ML : TauCeti.constantCompositum M_K L M_L = ⊤)
  (hex_ML : IsIntegrallyClosedIn L M_L)
  (σ : M_K ≃ₐ[Kx] M_K) (hdeg_L : Module.finrank K L = orderOf σ)

@[instance_reducible]
private noncomputable def twistFixedAlgebraKx :
    Algebra Kx ↥(twistFixedField Kx hex_M hcomp_ML σ) :=
  RingHom.toAlgebra
    { toFun := fun a ↦ ⟨algebraMap M_K M_L (algebraMap Kx M_K a),
        (twistFixedField_props Kx hex_M hcomp_ML hex_ML σ hdeg_L).2.2.2.2 a⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun x y ↦ Subtype.ext (by simp)
      map_zero' := Subtype.ext (by simp)
      map_add' := fun x y ↦ Subtype.ext (by simp) }

private lemma twistFixedAlgebraKx_isScalarTower_bot :
    let _ := twistFixedAlgebraKx Kx hex_M hcomp_ML hex_ML σ hdeg_L
    IsScalarTower K Kx ↥(twistFixedField Kx hex_M hcomp_ML σ) := by
  let _ := twistFixedAlgebraKx Kx hex_M hcomp_ML hex_ML σ hdeg_L
  refine .of_algebraMap_eq fun c ↦ Subtype.ext ?_
  change algebraMap K M_L c = algebraMap M_K M_L (algebraMap Kx M_K (algebraMap K Kx c))
  rw [← IsScalarTower.algebraMap_apply K Kx M_K, ← IsScalarTower.algebraMap_apply K M_K M_L]

private lemma twistFixedAlgebraKx_isScalarTower_top
    [Algebra Kx M_L] [IsScalarTower Kx M_K M_L] :
    let _ := twistFixedAlgebraKx Kx hex_M hcomp_ML hex_ML σ hdeg_L
    IsScalarTower Kx ↥(twistFixedField Kx hex_M hcomp_ML σ) M_L := by
  let _ := twistFixedAlgebraKx Kx hex_M hcomp_ML hex_ML σ hdeg_L
  exact .of_algebraMap_eq fun a ↦ by
    change algebraMap Kx M_L a = algebraMap M_K M_L (algebraMap Kx M_K a)
    exact IsScalarTower.algebraMap_apply Kx M_K M_L a

private lemma twistFixedAlgebraKx_isIntegral
    [Algebra Kx M_L] [IsScalarTower Kx M_K M_L] [FiniteDimensional M_K M_L] :
    let _ := twistFixedAlgebraKx Kx hex_M hcomp_ML hex_ML σ hdeg_L
    Algebra.IsIntegral Kx ↥(twistFixedField Kx hex_M hcomp_ML σ) := by
  let _ := twistFixedAlgebraKx Kx hex_M hcomp_ML hex_ML σ hdeg_L
  have _ := twistFixedAlgebraKx_isScalarTower_top Kx hex_M hcomp_ML hex_ML σ hdeg_L
  have _ : FiniteDimensional Kx M_L := FiniteDimensional.trans Kx M_K M_L
  refine ⟨fun z ↦ ?_⟩
  obtain ⟨p, hp_monic, hp_eval⟩ := Algebra.IsIntegral.isIntegral (R := Kx) (z : M_L)
  refine ⟨p, hp_monic, (algebraMap ↥(twistFixedField Kx hex_M hcomp_ML σ) M_L).injective ?_⟩
  rw [map_zero]
  change (IsScalarTower.toAlgHom Kx ↥(twistFixedField Kx hex_M hcomp_ML σ) M_L)
    (Polynomial.aeval z p) = 0
  rw [← Polynomial.aeval_algHom_apply, Polynomial.aeval_def]
  exact hp_eval

end TwistFixedAlg

private theorem twist_fiber_ncard_eq
    {K M_K L M_L : Type*} (Kx : Type*) [Field K] [Finite K] [Field Kx] [Field M_K]
    [Field L] [Finite L] [Field M_L]
    [Algebra K Kx] [Algebra K M_K] [Algebra Kx M_K] [IsScalarTower K Kx M_K]
    [FiniteDimensional Kx M_K] [IsGalois Kx M_K]
    [Algebra K L] [Algebra K M_L] [Algebra M_K M_L] [Algebra L M_L]
    [IsScalarTower K M_K M_L] [IsScalarTower K L M_L]
    [Algebra Kx M_L] [IsScalarTower K Kx M_L] [IsScalarTower Kx M_K M_L]
    [FiniteDimensional M_K M_L]
    (hM_fun : TauCeti.IsFunctionField K M_K) (hex_M : IsIntegrallyClosedIn K M_K)
    (hML_fun : TauCeti.IsFunctionField L M_L) (hex_ML : IsIntegrallyClosedIn L M_L)
    (hcomp_ML : TauCeti.constantCompositum M_K L M_L = ⊤)
    (σ : M_K ≃ₐ[Kx] M_K) (hdeg_L : Module.finrank K L = orderOf σ)
    [Algebra Kx ↥(twistFixedField Kx hex_M hcomp_ML σ)]
    [IsScalarTower K Kx ↥(twistFixedField Kx hex_M hcomp_ML σ)]
    [IsScalarTower Kx ↥(twistFixedField Kx hex_M hcomp_ML σ) M_L]
    [Algebra.IsIntegral Kx ↥(twistFixedField Kx hex_M hcomp_ML σ)]
    [FiniteDimensional ↥(twistFixedField Kx hex_M hcomp_ML σ) M_L]
    (hE_fun : TauCeti.IsFunctionField K ↥(twistFixedField Kx hex_M hcomp_ML σ))
    {P₀ : TauCeti.Place K Kx} (hP₀_deg : P₀.degree = 1)
    (hP₀_unram : ∀ Q : TauCeti.Place K M_K, Q.restrict K Kx = P₀ →
      TauCeti.Place.ramificationIdx Kx Q = 1) :
    {Q_σ : TauCeti.Place K ↥(twistFixedField Kx hex_M hcomp_ML σ) |
      Q_σ.restrict K Kx = P₀ ∧ Q_σ.degree = 1}.ncard =
      orderOf σ * {Q : TauCeti.Place K M_K |
        ∃ hQ : Q.restrict K Kx = P₀,
          frobElement Kx hM_fun hP₀_deg hQ (hP₀_unram Q hQ) = σ}.ncard := by
  classical
  let E_σ := twistFixedField Kx hex_M hcomp_ML σ
  let φ := twistAut Kx hex_M hcomp_ML σ
  let H : Subgroup (M_L ≃ₐ[K] M_L) := Subgroup.zpowers φ
  have _ : IsScalarTower K M_L M_L := .of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower K ↥E_σ ↥E_σ := .of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower K M_K M_K := .of_algebraMap_eq fun _ ↦ rfl
  have _ : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.of_finite K L
  have _ : FiniteDimensional K L := finiteDimensional_of_finite K L
  have _ : Algebra.IsSeparable K L := inferInstance
  have hprops := twistFixedField_props Kx hex_M hcomp_ML hex_ML σ hdeg_L
  have hex_E : IsIntegrallyClosedIn K ↥E_σ := hprops.2.2.1
  have hcomp_E : TauCeti.constantCompositum ↥E_σ L M_L = ⊤ := hprops.2.2.2.1
  have _ : Algebra.IsIntegral ↥E_σ M_L := Algebra.IsIntegral.of_finite ↥E_σ M_L
  have _ : Algebra.IsIntegral M_K M_L := Algebra.IsIntegral.of_finite M_K M_L
  have hord_φ : orderOf φ = orderOf σ := orderOf_twistAut Kx hex_M hcomp_ML σ hdeg_L
  have _ : Finite H := finite_zpowers_of_orderOf_pos (hord_φ ▸ orderOf_pos σ)
  have _ : Algebra.IsSeparable ↥E_σ M_L :=
    Algebra.IsSeparable.of_equiv_equiv (fixedPointsSubfieldEquiv H) (RingEquiv.refl M_L)
      (RingHom.ext fun _ ↦ rfl)
  have hpow_char_ML : (∀ a c : M_L, (a + c) ^ Nat.card K = a ^ Nat.card K + c ^ Nat.card K) ∧
      (∀ (ι : Type) (s : Finset ι) (f : ι → M_L),
        (∑ i ∈ s, f i) ^ Nat.card K = ∑ i ∈ s, (f i) ^ Nat.card K) := by
    let _ := Fintype.ofFinite K
    obtain ⟨p, _, e, hp, hcard⟩ := FiniteField.card' K
    have _ : CharP M_L p := charP_of_injective_algebraMap' K p
    have _ : Fact p.Prime := ⟨hp⟩
    have hq_eq : Nat.card K = p ^ (e : ℕ) := by rw [Nat.card_eq_fintype_card, hcard]
    have hadd : ∀ a c : M_L, (a + c) ^ Nat.card K = a ^ Nat.card K + c ^ Nat.card K := fun a c ↦ by
      rw [hq_eq, add_pow_char_pow]
    refine ⟨hadd, fun ι s f ↦ ?_⟩
    induction s using Finset.induction with
    | empty => simp
    | insert i s hi ih => rw [Finset.sum_insert hi, hadd, ih, Finset.sum_insert hi]
  have h_E_to_L : ∀ (Q_σ : TauCeti.Place K ↥E_σ), Q_σ.degree = 1 →
      ∃! R' : TauCeti.Place L M_L, R'.restrict K ↥E_σ = Q_σ := fun _ hQσ_deg ↦
    TauCeti.Place.existsUnique_restrict_eq_of_degree_eq_one_of_constantCompositum_eq_top
      hE_fun hcomp_E hQσ_deg
  have h_E_frob : ∀ (Q_σ : TauCeti.Place K ↥E_σ)
      (hQσ_res : Q_σ.restrict K Kx = P₀) (hQσ_deg : Q_σ.degree = 1)
      (R' : TauCeti.Place L M_L) (hR' : R'.restrict K ↥E_σ = Q_σ),
      ∃ hQ : (R'.restrict K M_K).restrict K Kx = P₀,
        frobElement Kx hM_fun hP₀_deg hQ (hP₀_unram _ hQ) = σ := by
    intro Q_σ hQσ_res hQσ_deg R' hR'
    let R : TauCeti.Place K M_L := (TauCeti.Place.constantsEquiv K L M_L).symm R'
    have hR_int_eq : R.integers = R'.integers := TauCeti.Place.integers_constantsEquiv_symm R'
    have hR_val_eq : ∀ y : M_L, R.valuation y = R'.valuation y := fun y ↦ by
      rw [TauCeti.Place.valuation_constantsEquiv_symm]
    have hR_res_E : R.restrict K ↥E_σ = Q_σ := by
      rw [← hR']
      exact TauCeti.Place.integers_injective (SetLike.ext fun z ↦ by
        rw [TauCeti.Place.mem_integers_restrict_iff K ↥E_σ R z,
          TauCeti.Place.mem_integers_restrict_iff (k' := L) K ↥E_σ R' z, hR_int_eq])
    have hφR_res_E : (φ • R).restrict K ↥E_σ = Q_σ := by
      rw [← hR_res_E]
      refine TauCeti.Place.integers_injective (SetLike.ext fun z ↦ ?_)
      rw [TauCeti.Place.mem_integers_restrict_iff K ↥E_σ (φ • R) z,
        TauCeti.Place.mem_integers_restrict_iff K ↥E_σ R z, TauCeti.Place.mem_integers_smul_iff φ R]
      have hfix_inv : φ.symm (algebraMap ↥E_σ M_L z) = algebraMap ↥E_σ M_L z :=
        φ.symm_apply_eq.mpr (z.2 ⟨φ, Subgroup.mem_zpowers φ⟩).symm
      change φ.symm (algebraMap ↥E_σ M_L z) ∈ R.integers ↔ algebraMap ↥E_σ M_L z ∈ R.integers
      rw [hfix_inv]
    have hφR_eq : φ • R = R := by
      have h1 : (TauCeti.Place.constantsEquiv K L M_L (φ • R)).restrict K ↥E_σ = Q_σ := by
        rw [← hφR_res_E]
        exact TauCeti.Place.integers_injective (SetLike.ext fun z ↦ by
          rw [TauCeti.Place.mem_integers_restrict_iff (k' := L) K ↥E_σ _ z,
            TauCeti.Place.mem_integers_restrict_iff K ↥E_σ _ z,
            TauCeti.Place.integers_constantsEquiv])
      exact (TauCeti.Place.constantsEquiv K L M_L).injective
        (((h_E_to_L Q_σ hQσ_deg).unique h1 hR').trans
          ((TauCeti.Place.constantsEquiv K L M_L).apply_symm_apply R').symm)
    have hR'_deg : R'.degree = 1 :=
      (degree_eq_one_iff_restrict_degree_dvd_of_finite hE_fun hex_E hcomp_E R').mpr
        (by rw [hR', hQσ_deg]; exact one_dvd _)
    have _ : FiniteDimensional L R'.ResidueField := R'.finiteDimensional_residueField hML_fun
    have hsurj_res : Function.Surjective (algebraMap L R'.ResidueField) := by
      have hrank : Module.finrank L (LinearMap.range
          (IsScalarTower.toAlgHom L L R'.ResidueField).toLinearMap) =
          Module.finrank L R'.ResidueField := by
        rw [R'.degree_eq_finrank] at hR'_deg
        rw [(LinearEquiv.ofInjective _ (algebraMap L R'.ResidueField).injective).finrank_eq.symm,
          Module.finrank_self, hR'_deg]
      exact fun w ↦ (Submodule.eq_top_of_finrank_eq hrank ▸ Submodule.mem_top :
        w ∈ LinearMap.range (IsScalarTower.toAlgHom L L R'.ResidueField).toLinearMap)
    have hR_lt : ∀ x ∈ R.integers, R.valuation (φ x - x ^ Nat.card K) < 1 := by
      intro x hx
      have hx' : x ∈ R'.integers := hR_int_eq ▸ hx
      obtain ⟨l, hl⟩ := hsurj_res (IsLocalRing.residue R'.integers ⟨x, hx'⟩)
      let π := x - algebraMap L M_L l
      have hπ_int : π ∈ R'.integers :=
        sub_mem hx' (R'.mem_integers_iff_ord_nonneg.mpr (by rw [R'.ord_algebraMap]))
      have hπ_lt : R.valuation π < 1 := by
        rw [hR_val_eq π]
        change R'.valuation ((⟨π, hπ_int⟩ : R'.integers) : M_L) < 1
        rw [← R'.residue_eq_zero_iff_valuation_lt_one,
          show (⟨π, hπ_int⟩ : R'.integers) = ⟨x, hx'⟩ - algebraMap L R'.integers l from Subtype.ext rfl,
          map_sub, sub_eq_zero]
        exact hl.symm
      have hφπ_lt : R.valuation (φ π) < 1 := by
        conv_lhs => rw [← hφR_eq]
        rw [TauCeti.Place.valuation_smul, φ.symm_apply_apply]
        exact hπ_lt
      have hπq_lt : R.valuation (π ^ Nat.card K) < 1 := by
        rw [map_pow]; exact pow_lt_one₀ zero_le hπ_lt Nat.card_pos.ne'
      have hdiff_eq : φ x - x ^ Nat.card K = φ π - π ^ Nat.card K := by
        have hx_eq : x = algebraMap L M_L l + π := by simp [π]
        conv_lhs => rw [hx_eq, map_add, twistAut_algebraMap_L, hpow_char_ML.1]
        ring
      rw [hdiff_eq]
      exact valuation_sub_lt_one hφπ_lt hπq_lt
    let Q := TauCeti.Place.restrict (k' := L) K M_K R'
    have hQ_eq_R : Q = R.restrict K M_K :=
      TauCeti.Place.integers_injective (SetLike.ext fun z ↦ by
        rw [TauCeti.Place.mem_integers_restrict_iff (k' := L) K M_K R' z,
          TauCeti.Place.mem_integers_restrict_iff K M_K R z, hR_int_eq])
    have hQ_res : Q.restrict K Kx = P₀ := by
      rw [hQ_eq_R, TauCeti.Place.restrict_restrict (k₀ := K) (F₀ := Kx) (k₁ := K) (F₁ := M_K) R,
        ← TauCeti.Place.restrict_restrict (k₀ := K) (F₀ := Kx) (k₁ := K) (F₁ := ↥E_σ) R,
        hR_res_E, hQσ_res]
    refine ⟨hQ_res, ?_⟩
    have hσQ : σ • Q = Q := by rw [hQ_eq_R, ← twistAut_smul_restrict Kx hex_M hcomp_ML σ R, hφR_eq]
    refine (frobElement_unique Kx hM_fun hP₀_deg hQ_res (hP₀_unram Q hQ_res) hσQ fun m hm ↦ ?_).symm
    rw [hQ_eq_R, valuation_lt_one_restrict R,
      show algebraMap M_K M_L (σ m - m ^ Nat.card K) =
        φ (algebraMap M_K M_L m) - (algebraMap M_K M_L m) ^ Nat.card K by
        rw [map_sub, map_pow, twistAut_algebraMap_M]]
    exact hR_lt _ ((TauCeti.Place.mem_integers_restrict_iff K M_K R m).mp (hQ_eq_R ▸ hm))
  have h_L_to_E : ∀ (R' : TauCeti.Place L M_L) (hQ : (R'.restrict K M_K).restrict K Kx = P₀),
      frobElement Kx hM_fun hP₀_deg hQ (hP₀_unram _ hQ) = σ →
      let Q_σ := R'.restrict K ↥E_σ
      Q_σ.restrict K Kx = P₀ ∧ Q_σ.degree = 1 := by
    intro R' hQ hfrob
    let R : TauCeti.Place K M_L := (TauCeti.Place.constantsEquiv K L M_L).symm R'
    have hR_int_eq : R.integers = R'.integers := TauCeti.Place.integers_constantsEquiv_symm R'
    let Q := TauCeti.Place.restrict (k' := L) K M_K R'
    have hQ_eq_R : Q = R.restrict K M_K :=
      TauCeti.Place.integers_injective (SetLike.ext fun z ↦ by
        rw [TauCeti.Place.mem_integers_restrict_iff (k' := L) K M_K R' z,
          TauCeti.Place.mem_integers_restrict_iff K M_K R z,
          TauCeti.Place.integers_constantsEquiv_symm])
    have hσQ : σ • Q = Q := hfrob ▸ frobElement_smul_eq Kx hM_fun hP₀_deg hQ (hP₀_unram Q hQ)
    have hσ_lt : ∀ m ∈ Q.integers, Q.valuation (σ m - m ^ Nat.card K) < 1 := fun m hm ↦
      hfrob ▸ frobElement_valuation_lt Kx hM_fun hP₀_deg hQ (hP₀_unram Q hQ) hm
    let b0 := Module.finBasis K L
    let b := TauCeti.constantBasis hex_M hcomp_ML b0
    have hint_basis : Q.IsIntegralBasis M_L b :=
      TauCeti.Place.isIntegralBasis_constantBasis hex_M hcomp_ML b0 Q
    have h_span_cong : ∀ (c : Fin (Module.finrank K L) → M_K), (∀ i, c i ∈ Q.integers) →
        let z := ∑ i, c i • b i
        φ z ∈ R.integers ∧ R.valuation (φ z - z ^ Nat.card K) < 1 := by
      intro c hc z
      have hb_eq : ∀ i, b i = algebraMap L M_L (b0 i) :=
        TauCeti.constantBasis_apply hex_M hcomp_ML b0
      have hφz : φ z = ∑ i, algebraMap M_K M_L (σ (c i)) * (b i) ^ Nat.card K := by
        simp only [z, Algebra.smul_def, map_sum, map_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hb_eq i, twistAut_algebraMap_M, twistAut_algebraMap_L]
      have hbi_int : ∀ i, b i ∈ R.integers := fun i ↦ by
        rw [hb_eq i, hR_int_eq]; exact R'.algebraMap_mem_integers (b0 i)
      have hz_mem : φ z ∈ R.integers := by
        rw [hφz]
        refine sum_mem fun i _ ↦ mul_mem ?_ (pow_mem (hbi_int i) _)
        rw [← TauCeti.Place.mem_integers_restrict_iff K M_K R, ← hQ_eq_R]
        exact (stab_mem_integers_iff hσQ (c i)).mpr (hc i)
      refine ⟨hz_mem, ?_⟩
      have hpow_z : z ^ Nat.card K =
          ∑ i, algebraMap M_K M_L ((c i) ^ Nat.card K) * (b i) ^ Nat.card K := by
        dsimp only [z]
        rw [hpow_char_ML.2 _ Finset.univ (fun i ↦ c i • b i)]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [Algebra.smul_def, mul_pow, map_pow]
      have hsub : φ z - z ^ Nat.card K =
          ∑ i, algebraMap M_K M_L (σ (c i) - (c i) ^ Nat.card K) * (b i) ^ Nat.card K := by
        rw [hφz, hpow_z, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [map_sub, sub_mul]
      rw [hsub]
      refine valuation_sum_lt_one Finset.univ _ fun i _ ↦ ?_
      rw [map_mul]
      have hlt1 : R.valuation (algebraMap M_K M_L (σ (c i) - (c i) ^ Nat.card K)) < 1 := by
        rw [← valuation_lt_one_restrict R, ← hQ_eq_R]; exact hσ_lt (c i) (hc i)
      exact mul_lt_one_of_lt_of_le hlt1 (R.mem_integers_iff.mp (pow_mem (hbi_int i) _))
    have hR_lt_all : ∀ x ∈ R.integers, φ x ∈ R.integers ∧ R.valuation (φ x - x ^ Nat.card K) < 1 := by
      intro x hx
      have hfib_fin : ({S : TauCeti.Place L M_L | S.restrict K M_K = Q}).Finite :=
        TauCeti.Place.finite_setOf_restrict_eq K M_K Q
      obtain ⟨s_el, hs_ne, hs⟩ := TauCeti.Place.exists_ne_zero_forall_mem_ord_eq hfib_fin.toFinset
        (fun S ↦ if S = R' then 0 else max 0 (-S.ord x))
      have hs_ord : R'.ord s_el = 0 := by simpa using hs R' (hfib_fin.mem_toFinset.mpr rfl)
      have hs_int : IsIntegral Q.integers s_el := by
        rw [TauCeti.Place.isIntegral_iff_forall_restrict_eq_mem_integers hML_fun Q]
        intro S hS; rw [TauCeti.Place.mem_integers_iff_ord_nonneg, hs S (hfib_fin.mem_toFinset.mpr hS)]
        split_ifs <;> omega
      have hsx_int : IsIntegral Q.integers (s_el * x) := by
        rw [TauCeti.Place.isIntegral_iff_forall_restrict_eq_mem_integers hML_fun Q]
        intro S hS; rw [TauCeti.Place.mem_integers_iff_ord_nonneg]
        rcases eq_or_ne x 0 with rfl | hx0
        · simp
        · rw [S.ord_mul hs_ne hx0, hs S (hfib_fin.mem_toFinset.mpr hS)]
          split_ifs with hSR
          · rw [hSR, zero_add]
            exact (TauCeti.Place.mem_integers_iff_ord_nonneg R').mp
              ((SetLike.ext_iff.mp hR_int_eq x).mp hx)
          · omega
      have hs_cong := h_span_cong (b.repr s_el) (hint_basis.isIntegral_iff_repr_mem.mp hs_int)
      have hsx_cong := h_span_cong (b.repr (s_el * x)) (hint_basis.isIntegral_iff_repr_mem.mp hsx_int)
      rw [b.sum_repr] at hs_cong hsx_cong
      have hs_val1 : R.valuation s_el = 1 := by
        rw [TauCeti.Place.valuation_constantsEquiv_symm]
        exact R'.isUnit_iff_valuation_eq_one.mp ((R'.isUnit_iff_ord_eq_zero
          (x := ⟨s_el, R'.mem_integers_iff_ord_nonneg.mpr hs_ord.ge⟩) hs_ne).mpr hs_ord)
      have hφs_val1 : R.valuation (φ s_el) = 1 := by
        rw [show φ s_el = (φ s_el - s_el ^ Nat.card K) + s_el ^ Nat.card K by ring]
        exact valuation_add_eq_one_of_lt hs_cong.2 (by rw [map_pow, hs_val1, one_pow])
      have hφx_mem : φ x ∈ R.integers := by
        have hmul : R.valuation (φ (s_el * x)) ≤ 1 := R.mem_integers_iff.mp hsx_cong.1
        rw [map_mul, map_mul, hφs_val1, one_mul] at hmul
        exact R.mem_integers_iff.mpr hmul
      refine ⟨hφx_mem, ?_⟩
      have h_prod_lt : R.valuation (φ s_el * (φ x - x ^ Nat.card K)) < 1 := by
        rw [show φ s_el * (φ x - x ^ Nat.card K) =
          (φ (s_el * x) - (s_el * x) ^ Nat.card K) -
            (φ s_el - s_el ^ Nat.card K) * x ^ Nat.card K by rw [map_mul, mul_pow]; ring]
        refine valuation_sub_lt_one hsx_cong.2 ?_
        rw [map_mul]
        exact mul_lt_one_of_lt_of_le hs_cong.2
          (by rw [map_pow]; exact pow_le_one₀ zero_le (R.mem_integers_iff.mp hx))
      rwa [map_mul, hφs_val1, one_mul] at h_prod_lt
    let Q_σ := R'.restrict K ↥E_σ
    have hQσ_res_R : Q_σ = R.restrict K ↥E_σ :=
      TauCeti.Place.integers_injective (SetLike.ext fun z ↦ by
        rw [TauCeti.Place.mem_integers_restrict_iff (k' := L) K ↥E_σ R' z,
          TauCeti.Place.mem_integers_restrict_iff K ↥E_σ R z, hR_int_eq])
    have hQσ_res : Q_σ.restrict K Kx = P₀ := by
      rw [TauCeti.Place.restrict_restrict (k₀ := K) (F₀ := Kx) (k₁ := K) (F₁ := ↥E_σ) R',
        ← TauCeti.Place.restrict_restrict (k₀ := K) (F₀ := Kx) (k₁ := K) (F₁ := M_K) R', hQ]
    have hQσ_deg : Q_σ.degree = 1 := by
      have hpow_res : ∀ w : Q_σ.ResidueField, w ^ Nat.card K = w := fun w ↦ by
        obtain ⟨⟨z, hz⟩, rfl⟩ := IsLocalRing.residue_surjective (R := Q_σ.integers) w
        have hz_R : algebraMap ↥E_σ M_L z ∈ R.integers :=
          (TauCeti.Place.mem_integers_restrict_iff K ↥E_σ R z).mp (hQσ_res_R ▸ hz)
        have hlt := (hR_lt_all _ hz_R).2
        rw [show φ (algebraMap ↥E_σ M_L z) = algebraMap ↥E_σ M_L z from
          z.2 ⟨φ, Subgroup.mem_zpowers φ⟩, ← map_pow, ← map_sub] at hlt
        have hlt_Qσ : Q_σ.valuation (z - z ^ Nat.card K) < 1 := by
          rwa [hQσ_res_R, valuation_lt_one_restrict R]
        change IsLocalRing.residue Q_σ.integers (⟨z, hz⟩ ^ Nat.card K) =
          IsLocalRing.residue Q_σ.integers ⟨z, hz⟩
        rw [← sub_eq_zero, ← map_sub,
          show (⟨z, hz⟩ ^ Nat.card K - ⟨z, hz⟩ : Q_σ.integers) =
            -⟨z - z ^ Nat.card K, sub_mem hz (pow_mem hz _)⟩ from
              Subtype.ext (by push_cast; ring),
          map_neg, neg_eq_zero]
        exact Q_σ.residue_eq_zero_iff_valuation_lt_one.mpr hlt_Qσ
      have _ : FiniteDimensional K Q_σ.ResidueField := by
        let e_RR' : R'.integers ≃+* R.integers :=
          { toFun := fun x ↦ ⟨x.1, (SetLike.ext_iff.mp hR_int_eq x.1).mpr x.2⟩
            invFun := fun x ↦ ⟨x.1, (SetLike.ext_iff.mp hR_int_eq x.1).mp x.2⟩
            left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
            map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl }
        have _ : IsLocalHom e_RR'.toRingHom := ⟨fun {a} ⟨u, hu⟩ ↦
          isUnit_iff_exists_inv.mpr ⟨e_RR'.symm (u⁻¹ : R.integersˣ), e_RR'.injective <| by
            dsimp [RingEquiv.toRingHom] at hu
            rw [map_mul, map_one, e_RR'.apply_symm_apply, ← hu, Units.mul_inv]⟩⟩
        have _ := R'.finiteDimensional_residueField hML_fun
        have _ : Finite R'.ResidueField := Module.finite_of_finite L
        have _ : Finite R.ResidueField :=
          Finite.of_equiv R'.ResidueField (IsLocalRing.ResidueField.mapEquiv e_RR').toEquiv
        have _ : FiniteDimensional K R.ResidueField := finiteDimensional_of_finite K R.ResidueField
        rw [hQσ_res_R]
        exact Module.Finite.of_injective
          (IsScalarTower.toAlgHom K (R.restrict K ↥E_σ).ResidueField R.ResidueField).toLinearMap
          (algebraMap (R.restrict K ↥E_σ).ResidueField R.ResidueField).injective
      have _ : Finite Q_σ.ResidueField := Module.finite_of_finite K
      let _ := Fintype.ofFinite Q_σ.ResidueField
      let q : ℕ := Nat.card K
      have hq : 1 < q := Finite.one_lt_card
      have hcard_le : Fintype.card Q_σ.ResidueField ≤ q := by
        let gQ : Q_σ.ResidueField[X] := Polynomial.X ^ q - Polynomial.X
        have hdeg_gQ : gQ.natDegree = q := by
          rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by simpa using hq)]; simp
        have hg_ne : gQ ≠ 0 := (Polynomial.monic_X_pow q |>.sub_of_left
          (by rw [Polynomial.degree_X, Polynomial.degree_X_pow]; exact_mod_cast hq)).ne_zero
        have hle : (Finset.univ : Finset Q_σ.ResidueField).card ≤ gQ.natDegree :=
          Polynomial.card_le_degree_of_subset_roots fun w _ ↦ by
            rw [Polynomial.mem_roots hg_ne, Polynomial.IsRoot, Polynomial.eval_sub,
              Polynomial.eval_pow, Polynomial.eval_X, sub_eq_zero]
            exact hpow_res w
        simpa [hdeg_gQ] using hle
      have hpow_deg : q ^ Q_σ.degree = q := le_antisymm
        (by rw [Q_σ.degree_eq_finrank, ← Module.natCard_eq_pow_finrank (K := K),
          Nat.card_eq_fintype_card]; exact hcard_le)
        (le_self_pow₀ hq.le (Nat.one_le_iff_ne_zero.mp (TauCeti.Place.one_le_degree Q_σ)))
      exact Nat.pow_right_injective hq (by simpa [pow_one] using hpow_deg)
    exact ⟨hQσ_res, hQσ_deg⟩
  let S_E : Set (TauCeti.Place K ↥E_σ) :=
    {Q_σ | Q_σ.restrict K Kx = P₀ ∧ Q_σ.degree = 1}
  let S_L : Set (TauCeti.Place L M_L) :=
    {R' | ∃ hQ : (R'.restrict K M_K).restrict K Kx = P₀,
      frobElement Kx hM_fun hP₀_deg hQ (hP₀_unram _ hQ) = σ}
  let S_Q : Set (TauCeti.Place K M_K) :=
    {Q | ∃ hQ : Q.restrict K Kx = P₀,
      frobElement Kx hM_fun hP₀_deg hQ (hP₀_unram Q hQ) = σ}
  have hSE_SL : S_E ≃ S_L :=
    { toFun := fun Qσ ↦
        ⟨(h_E_to_L Qσ.1 Qσ.2.2).exists.choose,
          h_E_frob Qσ.1 Qσ.2.1 Qσ.2.2 _ (h_E_to_L Qσ.1 Qσ.2.2).exists.choose_spec⟩
      invFun := fun R' ↦ ⟨R'.1.restrict K ↥E_σ, h_L_to_E R'.1 R'.2.1 R'.2.2⟩
      left_inv := fun Qσ ↦ Subtype.ext (h_E_to_L Qσ.1 Qσ.2.2).exists.choose_spec
      right_inv := fun R' ↦ Subtype.ext <|
        have hL := h_L_to_E R'.1 R'.2.1 R'.2.2
        (h_E_to_L (R'.1.restrict K ↥E_σ) hL.2).unique
          (h_E_to_L (R'.1.restrict K ↥E_σ) hL.2).exists.choose_spec rfl }
  have hSL_sig : S_L ≃ (Q : S_Q) × {R' : TauCeti.Place L M_L | R'.restrict K M_K = Q.1} :=
    { toFun := fun x ↦ ⟨⟨x.1.restrict K M_K, x.2⟩, ⟨x.1, rfl⟩⟩
      invFun := fun ⟨⟨Q, hQ⟩, ⟨R', hR'⟩⟩ ↦ ⟨R', by
        change R'.restrict K M_K = Q at hR'; dsimp only [S_Q, S_L] at hQ ⊢; subst Q; exact hQ⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun ⟨⟨Q, hQ⟩, ⟨R', hR'⟩⟩ ↦ by dsimp only at hR'; subst Q; rfl }
  have hSQ_fin : S_Q.Finite := (TauCeti.Place.finite_setOf_restrict_eq K Kx P₀).subset fun _ h ↦ h.1
  have _ : Finite S_Q := hSQ_fin.to_subtype
  let _ := Fintype.ofFinite S_Q
  have hfib_fin : ∀ Q : S_Q, ({R' : TauCeti.Place L M_L | R'.restrict K M_K = Q.1}).Finite :=
    fun Q ↦ TauCeti.Place.finite_setOf_restrict_eq K M_K Q.1
  have hfib_card : ∀ Q : S_Q,
      ({R' : TauCeti.Place L M_L | R'.restrict K M_K = Q.1}).ncard = orderOf σ := by
    rintro ⟨Q, hQ, hfrob⟩
    have hQ_deg : Q.degree = orderOf σ :=
      hfrob ▸ (orderOf_frobElement Kx hM_fun hP₀_deg hQ (hP₀_unram Q hQ)).symm
    have _ : Normal K L := inferInstance
    have _ : FiniteDimensional K Q.ResidueField := Q.finiteDimensional_residueField hM_fun
    have _ : Finite Q.ResidueField := Module.finite_of_finite K
    obtain ⟨φ_res⟩ := _root_.FiniteField.nonempty_algHom_of_finrank_dvd
      (by rw [← Q.degree_eq_finrank, hQ_deg, hdeg_L] : Module.finrank K Q.ResidueField ∣ Module.finrank K L)
    rw [TauCeti.Place.ncard_setOf_restrict_eq_eq_degree_of_constantCompositum_eq_top
      hM_fun hex_M hcomp_ML Q φ_res, hQ_deg]
  have _ : ∀ Q : S_Q, Finite {R' : TauCeti.Place L M_L | R'.restrict K M_K = Q.1} :=
    fun Q ↦ (hfib_fin Q).to_subtype
  let _ := fun Q : S_Q ↦ Fintype.ofFinite {R' : TauCeti.Place L M_L | R'.restrict K M_K = Q.1}
  have h_sig_card :
      Nat.card ((Q : S_Q) × {R' : TauCeti.Place L M_L | R'.restrict K M_K = Q.1}) =
        orderOf σ * S_Q.ncard := by
    rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
    have hsum_q : ∑ Q : S_Q, Fintype.card {R' : TauCeti.Place L M_L | R'.restrict K M_K = Q.1} =
        ∑ _Q : S_Q, orderOf σ := Finset.sum_congr rfl fun Q _ ↦ by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hfib_card Q]
    rw [hsum_q, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card,
      Nat.card_coe_set_eq, mul_comm]
  rw [← Nat.card_coe_set_eq S_E, Nat.card_congr (hSE_SL.trans hSL_sig), h_sig_card]

end TwistSection

-- Stage 4c: Double counting over U₀ and Galois twists
section TwistCountSection

section TwistCountInner
variable {K Kx M_K : Type*} [Field K] [Finite K] [Field Kx] [Field M_K]
  [Algebra K Kx] [Algebra K M_K] [Algebra Kx M_K] [IsScalarTower K Kx M_K]
  [FiniteDimensional Kx M_K] [IsGalois Kx M_K]
  (hM_fun : TauCeti.IsFunctionField K M_K)

private noncomputable def twistUnramCount
    (U₀ : Finset (TauCeti.Place K Kx))
    (hU₀_deg : ∀ P₀ ∈ U₀, P₀.degree = 1)
    (hU₀_unram : ∀ P₀ ∈ U₀, ∀ Q : TauCeti.Place K M_K, Q.restrict K Kx = P₀ →
      TauCeti.Place.ramificationIdx Kx Q = 1)
    (σ : M_K ≃ₐ[Kx] M_K) : ℕ :=
  ∑ P₀ : U₀, orderOf σ * {Q : TauCeti.Place K M_K |
    ∃ hQ : Q.restrict K Kx = P₀.1,
      frobElement Kx hM_fun (hU₀_deg P₀.1 P₀.2) hQ (hU₀_unram P₀.1 P₀.2 Q hQ) = σ}.ncard

open scoped Classical in
private lemma sum_frob_fiber_eq_sum_degree
    {P₀ : TauCeti.Place K Kx} (hP₀_deg : P₀.degree = 1)
    (hP₀_unram : ∀ Q : TauCeti.Place K M_K, Q.restrict K Kx = P₀ →
      TauCeti.Place.ramificationIdx Kx Q = 1)
    (σ : M_K ≃ₐ[Kx] M_K) :
    let Fib := (TauCeti.Place.finite_setOf_restrict_eq K Kx P₀).toFinset
    let f : TauCeti.Place K M_K → (M_K ≃ₐ[Kx] M_K) := fun Q ↦
      if hQ : Q.restrict K Kx = P₀ then
        frobElement Kx hM_fun hP₀_deg hQ (hP₀_unram Q hQ)
      else 1
    orderOf σ * {Q : TauCeti.Place K M_K | ∃ hQ : Q.restrict K Kx = P₀,
        frobElement Kx hM_fun hP₀_deg hQ (hP₀_unram Q hQ) = σ}.ncard =
      ∑ Q ∈ Fib.filter (fun Q ↦ f Q = σ), Q.degree := by
  classical
  have hfib_fin : ({Q : TauCeti.Place K M_K | Q.restrict K Kx = P₀}).Finite :=
    TauCeti.Place.finite_setOf_restrict_eq K Kx P₀
  let Fib := hfib_fin.toFinset
  let f : TauCeti.Place K M_K → (M_K ≃ₐ[Kx] M_K) := fun Q ↦
    if hQ : Q.restrict K Kx = P₀ then frobElement Kx hM_fun hP₀_deg hQ (hP₀_unram Q hQ) else 1
  have hset_eq : (Fib.filter (fun Q ↦ f Q = σ) : Set (TauCeti.Place K M_K)) =
      {Q : TauCeti.Place K M_K | ∃ hQ : Q.restrict K Kx = P₀,
        frobElement Kx hM_fun hP₀_deg hQ (hP₀_unram Q hQ) = σ} := by
    ext Q; simp only [Finset.mem_coe, Finset.mem_filter, Set.mem_ofPred_eq, hfib_fin.mem_toFinset, Fib]
    exact ⟨fun ⟨hQ, hf⟩ ↦ ⟨hQ, by simpa [f, hQ] using hf⟩, fun ⟨hQ, hf⟩ ↦ ⟨hQ, by simpa [f, hQ] using hf⟩⟩
  have hdeg_eq : ∀ Q ∈ Fib.filter (fun Q ↦ f Q = σ), Q.degree = orderOf σ := fun Q hQ ↦ by
    rw [Finset.mem_filter] at hQ
    have hres := hfib_fin.mem_toFinset.mp hQ.1
    have hfQ := hQ.2
    dsimp only [f] at hfQ
    split_ifs at hfQ
    · rw [← hfQ, orderOf_frobElement]
    · contradiction
  dsimp only
  rw [Finset.sum_congr rfl hdeg_eq, Finset.sum_const, smul_eq_mul, mul_comm,
    ← Set.ncard_coe_finset, hset_eq]

private lemma sum_twistUnramCount_univ
    (U₀ : Finset (TauCeti.Place K Kx))
    (hU₀_deg : ∀ P₀ ∈ U₀, P₀.degree = 1)
    (hU₀_unram : ∀ P₀ ∈ U₀, ∀ Q : TauCeti.Place K M_K, Q.restrict K Kx = P₀ →
      TauCeti.Place.ramificationIdx Kx Q = 1) :
    ∑ σ : M_K ≃ₐ[Kx] M_K, twistUnramCount hM_fun U₀ hU₀_deg hU₀_unram σ =
      Module.finrank Kx M_K * U₀.card := by
  classical
  simp only [twistUnramCount]
  rw [Finset.sum_comm]
  have hterm : ∀ P₀ : U₀,
      ∑ σ : M_K ≃ₐ[Kx] M_K, orderOf σ * {Q : TauCeti.Place K M_K |
        ∃ hQ : Q.restrict K Kx = P₀.1,
          frobElement Kx hM_fun (hU₀_deg P₀.1 P₀.2) hQ (hU₀_unram P₀.1 P₀.2 Q hQ) = σ}.ncard =
        Module.finrank Kx M_K := fun ⟨P₀, hP₀_mem⟩ ↦ by
    have hfib_fin : ({Q : TauCeti.Place K M_K | Q.restrict K Kx = P₀}).Finite :=
      TauCeti.Place.finite_setOf_restrict_eq K Kx P₀
    let Fib := hfib_fin.toFinset
    let f : TauCeti.Place K M_K → (M_K ≃ₐ[Kx] M_K) := fun Q ↦
      if hQ : Q.restrict K Kx = P₀ then
        frobElement Kx hM_fun (hU₀_deg P₀ hP₀_mem) hQ (hU₀_unram P₀ hP₀_mem Q hQ)
      else 1
    rw [Finset.sum_congr rfl fun σ _ ↦
        sum_frob_fiber_eq_sum_degree hM_fun (hU₀_deg P₀ hP₀_mem) (hU₀_unram P₀ hP₀_mem) σ]
    change ∑ σ : M_K ≃ₐ[Kx] M_K, ∑ Q ∈ Fib.filter (fun Q ↦ f Q = σ), Q.degree = _
    rw [Finset.sum_fiberwise_of_maps_to (s := Fib) (t := Finset.univ) (g := f)
        (fun _ _ ↦ Finset.mem_univ _) (fun Q ↦ Q.degree),
      ← TauCeti.Place.sum_ramificationIdx_mul_relativeDegree_eq_finrank_of_isSeparable
        K Kx P₀ (s := Fib) (fun _ ↦ hfib_fin.mem_toFinset)]
    refine Finset.sum_congr rfl fun Q hQ ↦ ?_
    have hres := hfib_fin.mem_toFinset.mp hQ
    have hmul := TauCeti.Place.degree_eq_degree_restrict_mul_relativeDegree K Kx Q
    rw [hres, hU₀_deg P₀ hP₀_mem, one_mul] at hmul
    rw [hmul, hU₀_unram P₀ hP₀_mem Q hres, one_mul]
  rw [Finset.sum_congr rfl fun P₀ _ ↦ hterm P₀, Finset.sum_const, Finset.card_univ,
    Fintype.card_coe, smul_eq_mul, mul_comm]

private lemma sum_twistUnramCount_fixingSubgroup
    (F'_sub : IntermediateField Kx M_K)
    [DecidablePred fun σ : M_K ≃ₐ[Kx] M_K ↦ σ ∈ F'_sub.fixingSubgroup]
    (U₀ : Finset (TauCeti.Place K Kx))
    (hU₀_deg : ∀ P₀ ∈ U₀, P₀.degree = 1)
    (hU₀_unram : ∀ P₀ ∈ U₀, ∀ Q : TauCeti.Place K M_K, Q.restrict K Kx = P₀ →
      TauCeti.Place.ramificationIdx Kx Q = 1) :
    let _ : Algebra K ↥F'_sub := ((algebraMap Kx ↥F'_sub).comp (algebraMap K Kx)).toAlgebra
    let _ : IsScalarTower K Kx ↥F'_sub := .of_algebraMap_eq fun _ ↦ rfl
    let _ : IsScalarTower K K ↥F'_sub := .of_algebraMap_eq fun _ ↦ by simp
    let _ : Algebra.IsIntegral Kx ↥F'_sub := Algebra.IsIntegral.of_finite Kx ↥F'_sub
    ∑ σ ∈ Finset.univ.filter (fun σ : M_K ≃ₐ[Kx] M_K ↦ σ ∈ F'_sub.fixingSubgroup),
        twistUnramCount hM_fun U₀ hU₀_deg hU₀_unram σ =
      Nat.card F'_sub.fixingSubgroup *
        {R₁ : TauCeti.Place K ↥F'_sub | R₁.restrict K Kx ∈ U₀ ∧ R₁.degree = 1}.ncard := by
  classical
  dsimp only
  let _ : Algebra K ↥F'_sub := ((algebraMap Kx ↥F'_sub).comp (algebraMap K Kx)).toAlgebra
  have _ : IsScalarTower K Kx ↥F'_sub := .of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower K K ↥F'_sub := .of_algebraMap_eq fun _ ↦ by simp
  have _ : IsScalarTower K K M_K := .of_algebraMap_eq fun _ ↦ by simp
  have _ : IsScalarTower K ↥F'_sub M_K := .of_algebraMap_eq fun c ↦ by
    rw [IsScalarTower.algebraMap_apply K Kx M_K, IsScalarTower.algebraMap_apply Kx ↥F'_sub M_K]; rfl
  have _ : Algebra.IsIntegral Kx ↥F'_sub := Algebra.IsIntegral.of_finite Kx ↥F'_sub
  have _ : Algebra.IsIntegral ↥F'_sub M_K := Algebra.IsIntegral.of_finite ↥F'_sub M_K
  have _ : IsGalois ↥F'_sub M_K := IsGalois.tower_top_of_isGalois Kx ↥F'_sub M_K
  have _ : FiniteDimensional ↥F'_sub M_K := FiniteDimensional.right Kx ↥F'_sub M_K
  let H_fin := Finset.univ.filter (fun σ : M_K ≃ₐ[Kx] M_K ↦ σ ∈ F'_sub.fixingSubgroup)
  have hcard_H : Nat.card F'_sub.fixingSubgroup = Module.finrank ↥F'_sub M_K :=
    IsGalois.card_fixingSubgroup_eq_finrank F'_sub
  simp only [twistUnramCount]
  rw [Finset.sum_comm]
  have hterm : ∀ P₀ : U₀,
      ∑ σ ∈ H_fin, orderOf σ * {Q : TauCeti.Place K M_K |
        ∃ hQ : Q.restrict K Kx = P₀.1,
          frobElement Kx hM_fun (hU₀_deg P₀.1 P₀.2) hQ (hU₀_unram P₀.1 P₀.2 Q hQ) = σ}.ncard =
        Nat.card F'_sub.fixingSubgroup *
          {R₁ : TauCeti.Place K ↥F'_sub | R₁.restrict K Kx = P₀.1 ∧ R₁.degree = 1}.ncard := by
    intro ⟨P₀, hP₀_mem⟩
    have hfib_fin : ({Q : TauCeti.Place K M_K | Q.restrict K Kx = P₀}).Finite :=
      TauCeti.Place.finite_setOf_restrict_eq K Kx P₀
    let Fib := hfib_fin.toFinset
    let f : TauCeti.Place K M_K → (M_K ≃ₐ[Kx] M_K) := fun Q ↦
      if hQ : Q.restrict K Kx = P₀ then
        frobElement Kx hM_fun (hU₀_deg P₀ hP₀_mem) hQ (hU₀_unram P₀ hP₀_mem Q hQ)
      else 1
    have hfibF_fin : ({R₁ : TauCeti.Place K ↥F'_sub | R₁.restrict K Kx = P₀}).Finite :=
      TauCeti.Place.finite_setOf_restrict_eq K Kx P₀
    let FibF := hfibF_fin.toFinset.filter (fun R₁ : TauCeti.Place K ↥F'_sub ↦ R₁.degree = 1)
    have hFib_H : ∀ Q ∈ Fib, (f Q ∈ H_fin ↔ Q.restrict K ↥F'_sub ∈ FibF) := fun Q hQ ↦ by
      have hres := hfib_fin.mem_toFinset.mp hQ
      have hmemH : f Q ∈ H_fin ↔ (Q.restrict K ↥F'_sub).degree = 1 := by
        simp only [H_fin, Finset.mem_filter, Finset.mem_univ, true_and, f]
        split_ifs
        · exact frobElement_mem_fixingSubgroup_iff Kx hM_fun F'_sub (hU₀_deg P₀ hP₀_mem) hres
            (hU₀_unram P₀ hP₀_mem Q hres)
        · contradiction
      rw [hmemH]
      simp only [FibF, Finset.mem_filter, hfibF_fin.mem_toFinset, Set.mem_ofPred_eq]
      have hres_F' : (Q.restrict K ↥F'_sub).restrict K Kx = P₀ := by
        rw [← hres]
        exact TauCeti.Place.restrict_restrict (k₀ := K) (F₀ := Kx) (k₁ := K) (F₁ := ↥F'_sub) Q
      exact ⟨fun hd ↦ ⟨hres_F', hd⟩, fun h ↦ h.2⟩
    have hsum_H : ∑ σ ∈ H_fin, ∑ Q ∈ Fib.filter (fun Q ↦ f Q = σ), Q.degree =
        ∑ Q ∈ Fib.filter (fun Q ↦ f Q ∈ H_fin), Q.degree := by
      rw [← Finset.sum_fiberwise_of_maps_to (s := Fib.filter (fun Q ↦ f Q ∈ H_fin)) (t := H_fin)
        (fun _ hQ ↦ (Finset.mem_filter.mp hQ).2) (fun Q ↦ Q.degree)]
      refine Finset.sum_congr rfl fun σ hσ ↦ Finset.sum_congr (by
        ext Q; simp only [Finset.mem_filter]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2 ▸ hσ⟩, h2⟩, fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩⟩) fun _ _ ↦ rfl
    have hFib_filter_eq : Fib.filter (fun Q ↦ f Q ∈ H_fin) =
        Fib.filter (fun Q ↦ Q.restrict K ↥F'_sub ∈ FibF) := by
      ext Q; simp only [Finset.mem_filter]
      exact ⟨fun ⟨hQ, h1⟩ ↦ ⟨hQ, (hFib_H Q hQ).mp h1⟩, fun ⟨hQ, h2⟩ ↦ ⟨hQ, (hFib_H Q hQ).mpr h2⟩⟩
    have hsum_R₁ : ∑ Q ∈ Fib.filter (fun Q ↦ Q.restrict K ↥F'_sub ∈ FibF), Q.degree =
        ∑ R₁ ∈ FibF, ∑ Q ∈ Fib.filter (fun Q ↦ Q.restrict K ↥F'_sub = R₁), Q.degree := by
      rw [← Finset.sum_fiberwise_of_maps_to
        (s := Fib.filter (fun Q ↦ Q.restrict K ↥F'_sub ∈ FibF)) (t := FibF)
        (g := fun Q : TauCeti.Place K M_K ↦ Q.restrict K ↥F'_sub)
        (fun _ hQ ↦ (Finset.mem_filter.mp hQ).2) (fun Q ↦ Q.degree)]
      refine Finset.sum_congr rfl fun R₁ hR₁ ↦ Finset.sum_congr (by
        ext Q; simp only [Finset.mem_filter]
        exact ⟨fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2 ▸ hR₁⟩, h2⟩⟩) fun _ _ ↦ rfl
    rw [Finset.sum_congr rfl fun σ _ ↦
        sum_frob_fiber_eq_sum_degree hM_fun (hU₀_deg P₀ hP₀_mem) (hU₀_unram P₀ hP₀_mem) σ,
      hsum_H, hFib_filter_eq, hsum_R₁]
    have hterm_R₁ : ∀ R₁ ∈ FibF,
        ∑ Q ∈ Fib.filter (fun Q ↦ Q.restrict K ↥F'_sub = R₁), Q.degree =
          Nat.card F'_sub.fixingSubgroup := by
      intro R₁ hR₁
      have hR₁_res := hfibF_fin.mem_toFinset.mp (Finset.mem_filter.mp hR₁).1
      have hR₁_deg : R₁.degree = 1 := (Finset.mem_filter.mp hR₁).2
      have hfibQ_fin : ({Q : TauCeti.Place K M_K | Q.restrict K ↥F'_sub = R₁}).Finite :=
        TauCeti.Place.finite_setOf_restrict_eq K ↥F'_sub R₁
      have hsetQ_eq : Fib.filter (fun Q ↦ Q.restrict K ↥F'_sub = R₁) = hfibQ_fin.toFinset := by
        ext Q; simp only [Finset.mem_filter, hfib_fin.mem_toFinset, hfibQ_fin.mem_toFinset,
          Set.mem_ofPred_eq, Fib]
        refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
        rw [← hR₁_res, ← h]
        exact (TauCeti.Place.restrict_restrict (k₀ := K) (F₀ := Kx) (k₁ := K) (F₁ := ↥F'_sub) Q).symm
      rw [hsetQ_eq, hcard_H,
        ← TauCeti.Place.sum_ramificationIdx_mul_relativeDegree_eq_finrank_of_isSeparable
          K ↥F'_sub R₁ (s := hfibQ_fin.toFinset) (fun _ ↦ hfibQ_fin.mem_toFinset)]
      refine Finset.sum_congr rfl fun Q hQ ↦ ?_
      have hQ_R₁ := hfibQ_fin.mem_toFinset.mp hQ
      have hQ_P₀ : Q.restrict K Kx = P₀ := by
        rw [← hR₁_res, ← hQ_R₁]
        exact (TauCeti.Place.restrict_restrict (k₀ := K) (F₀ := Kx) (k₁ := K) (F₁ := ↥F'_sub) Q).symm
      have hramQ : TauCeti.Place.ramificationIdx ↥F'_sub Q = 1 := by
        have hmul := TauCeti.Place.ramificationIdx_restrict_mul (F₀ := Kx) (k₁ := K) (F₁ := ↥F'_sub) Q
        rw [hU₀_unram P₀ hP₀_mem Q hQ_P₀] at hmul; exact (mul_eq_one.mp hmul.symm).1
      have hmul := TauCeti.Place.degree_eq_degree_restrict_mul_relativeDegree K ↥F'_sub Q
      rw [hQ_R₁, hR₁_deg, one_mul] at hmul
      rw [hmul, hramQ, one_mul]
    rw [Finset.sum_congr rfl hterm_R₁, Finset.sum_const, smul_eq_mul, mul_comm,
      ← Set.ncard_coe_finset FibF]
    congr 2; ext R₁
    simp only [FibF, Finset.mem_coe, Finset.mem_filter, hfibF_fin.mem_toFinset, Set.mem_ofPred_eq]
  rw [Finset.sum_congr rfl fun P₀ _ ↦ hterm P₀, ← Finset.mul_sum]
  congr 1
  have hS_fin : ({R₁ : TauCeti.Place K ↥F'_sub | R₁.restrict K Kx ∈ U₀ ∧ R₁.degree = 1}).Finite :=
    (U₀.finite_toSet.biUnion fun P₀ _ ↦ TauCeti.Place.finite_setOf_restrict_eq K Kx P₀).subset
      fun _ h ↦ Set.mem_biUnion h.1 rfl
  let S := hS_fin.toFinset
  rw [← hS_fin.coe_toFinset, Set.ncard_coe_finset]
  have h_fib_eq : ∀ P₀ : U₀,
      {R₁ : TauCeti.Place K ↥F'_sub | R₁.restrict K Kx = P₀.1 ∧ R₁.degree = 1}.ncard =
        (S.filter fun R₁ ↦ R₁.restrict K Kx = P₀.1).card := fun P₀ ↦ by
    rw [← Set.ncard_coe_finset]; congr 1; ext R₁
    simp only [S, Finset.mem_coe, Finset.mem_filter, hS_fin.mem_toFinset, Set.mem_ofPred_eq]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1 ▸ P₀.2, h2⟩, h1⟩, fun ⟨⟨_, h2⟩, h1⟩ ↦ ⟨h1, h2⟩⟩
  rw [Finset.sum_congr rfl fun P₀ _ ↦ h_fib_eq P₀, ← Finset.card_biUnion]
  · congr 1; ext R₁
    simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and, S,
      hS_fin.mem_toFinset, Set.mem_ofPred_eq]
    exact ⟨fun ⟨_, hR₁, _⟩ ↦ hR₁, fun ⟨h1, h2⟩ ↦ ⟨⟨R₁.restrict K Kx, h1⟩, ⟨h1, h2⟩, rfl⟩⟩
  · intro P₁ _ P₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro R₁ h1 h2
    exact hne (Subtype.ext ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))

end TwistCountInner

private lemma twistUnramCount_le_cardDegOnePlaces
    {K M_K L M_L : Type*} (Kx : Type*) [Field K] [Finite K] [Field Kx] [Field M_K]
    [Field L] [Finite L] [Field M_L]
    [Algebra K Kx] [Algebra K M_K] [Algebra Kx M_K] [IsScalarTower K Kx M_K]
    [FiniteDimensional Kx M_K] [IsGalois Kx M_K]
    [Algebra K L] [Algebra K M_L] [Algebra M_K M_L] [Algebra L M_L]
    [IsScalarTower K M_K M_L] [IsScalarTower K L M_L]
    [Algebra Kx M_L] [IsScalarTower K Kx M_L] [IsScalarTower Kx M_K M_L]
    [FiniteDimensional M_K M_L]
    (hM_fun : TauCeti.IsFunctionField K M_K) (hex_M : IsIntegrallyClosedIn K M_K)
    (hML_fun : TauCeti.IsFunctionField L M_L) (hex_ML : IsIntegrallyClosedIn L M_L)
    (hcomp_ML : TauCeti.constantCompositum M_K L M_L = ⊤)
    (σ : M_K ≃ₐ[Kx] M_K) (hdeg_L : Module.finrank K L = orderOf σ)
    [Algebra Kx ↥(twistFixedField Kx hex_M hcomp_ML σ)]
    [IsScalarTower K Kx ↥(twistFixedField Kx hex_M hcomp_ML σ)]
    [IsScalarTower Kx ↥(twistFixedField Kx hex_M hcomp_ML σ) M_L]
    [Algebra.IsIntegral Kx ↥(twistFixedField Kx hex_M hcomp_ML σ)]
    [FiniteDimensional ↥(twistFixedField Kx hex_M hcomp_ML σ) M_L]
    (hE_fun : TauCeti.IsFunctionField K ↥(twistFixedField Kx hex_M hcomp_ML σ))
    (U₀ : Finset (TauCeti.Place K Kx))
    (hU₀_deg : ∀ P₀ ∈ U₀, P₀.degree = 1)
    (hU₀_unram : ∀ P₀ ∈ U₀, ∀ Q : TauCeti.Place K M_K, Q.restrict K Kx = P₀ →
      TauCeti.Place.ramificationIdx Kx Q = 1) :
    twistUnramCount hM_fun U₀ hU₀_deg hU₀_unram σ ≤
      cardDegOnePlaces K ↥(twistFixedField Kx hex_M hcomp_ML σ) := by
  classical
  let E_σ := twistFixedField Kx hex_M hcomp_ML σ
  have hS_fin := finite_setOf_degree_eq_one K ↥E_σ hE_fun
  let S_rat := hS_fin.toFinset
  have hterm : ∀ P₀ : U₀,
      orderOf σ * {Q : TauCeti.Place K M_K | ∃ hQ : Q.restrict K Kx = P₀.1,
        frobElement Kx hM_fun (hU₀_deg P₀.1 P₀.2) hQ (hU₀_unram P₀.1 P₀.2 Q hQ) = σ}.ncard =
        (S_rat.filter fun Q_σ ↦ Q_σ.restrict K Kx = P₀.1).card := fun P₀ ↦ by
    rw [(twist_fiber_ncard_eq Kx hM_fun hex_M hML_fun hex_ML hcomp_ML σ hdeg_L hE_fun
      (hU₀_deg P₀.1 P₀.2) (hU₀_unram P₀.1 P₀.2)).symm, ← Set.ncard_coe_finset]
    congr 1; ext Q_σ
    simp only [S_rat, Finset.mem_coe, Finset.mem_filter, hS_fin.mem_toFinset, Set.mem_ofPred_eq]
    tauto
  rw [twistUnramCount, Finset.sum_congr rfl fun P₀ _ ↦ hterm P₀, ← Finset.card_biUnion]
  · rw [cardDegOnePlaces_eq_ncard, ← hS_fin.coe_toFinset, Set.ncard_coe_finset]
    exact Finset.card_le_card fun _ hQ ↦
      by rcases Finset.mem_biUnion.mp hQ with ⟨_, _, h2⟩; exact (Finset.mem_filter.mp h2).1
  · intro P₁ _ P₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro Q_σ h1 h2
    exact hne (Subtype.ext ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))

private lemma cardDegOnePlaces_sub_U₀_le
    {K Kx M_K : Type*} [Field K] [Finite K] [Field Kx] [Field M_K]
    [Algebra K Kx] [Algebra Kx M_K] [FiniteDimensional Kx M_K] [IsGalois Kx M_K]
    (F'_sub : IntermediateField Kx M_K)
    (S_ram U₀ : Finset (TauCeti.Place K Kx))
    (hpart : ∀ P₀ : TauCeti.Place K Kx, P₀.degree = 1 → P₀ ∈ U₀ ∨ P₀ ∈ S_ram) :
    let _ : Algebra K ↥F'_sub := ((algebraMap Kx ↥F'_sub).comp (algebraMap K Kx)).toAlgebra
    let _ : IsScalarTower K Kx ↥F'_sub := .of_algebraMap_eq fun _ ↦ rfl
    let _ : IsScalarTower K K ↥F'_sub := .of_algebraMap_eq fun _ ↦ by simp
    let _ : Algebra.IsIntegral Kx ↥F'_sub := Algebra.IsIntegral.of_finite Kx ↥F'_sub
    TauCeti.IsFunctionField K ↥F'_sub →
      {R₁ : TauCeti.Place K ↥F'_sub | R₁.restrict K Kx ∈ U₀ ∧ R₁.degree = 1}.ncard ≤
        cardDegOnePlaces K ↥F'_sub ∧
      cardDegOnePlaces K ↥F'_sub ≤
        {R₁ : TauCeti.Place K ↥F'_sub | R₁.restrict K Kx ∈ U₀ ∧ R₁.degree = 1}.ncard +
          S_ram.card * Module.finrank Kx M_K := by
  classical
  dsimp only
  let _ : Algebra K ↥F'_sub := ((algebraMap Kx ↥F'_sub).comp (algebraMap K Kx)).toAlgebra
  have _ : IsScalarTower K Kx ↥F'_sub := .of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower K K ↥F'_sub := .of_algebraMap_eq fun _ ↦ by simp
  have _ : Algebra.IsIntegral Kx ↥F'_sub := Algebra.IsIntegral.of_finite Kx ↥F'_sub
  have _ : Algebra.IsSeparable Kx ↥F'_sub := Algebra.isSeparable_tower_bot_of_isSeparable Kx ↥F'_sub M_K
  intro hF'_fun
  have hS_fin := finite_setOf_degree_eq_one K ↥F'_sub hF'_fun
  let S := hS_fin.toFinset
  have hN_U : ({R₁ : TauCeti.Place K ↥F'_sub | R₁.restrict K Kx ∈ U₀ ∧ R₁.degree = 1}).ncard =
      (S.filter fun R₁ ↦ R₁.restrict K Kx ∈ U₀).card := by
    rw [← Set.ncard_coe_finset]; congr 1; ext R₁
    simp only [S, Finset.mem_coe, Finset.mem_filter, hS_fin.mem_toFinset, Set.mem_ofPred_eq]
    tauto
  rw [hN_U, cardDegOnePlaces_eq_ncard, ← hS_fin.coe_toFinset, Set.ncard_coe_finset]
  refine ⟨Finset.card_le_card (Finset.filter_subset _ _), ?_⟩
  have hS_split : S.card ≤ (S.filter fun R₁ ↦ R₁.restrict K Kx ∈ U₀).card +
      (S.filter fun R₁ ↦ R₁.restrict K Kx ∈ S_ram).card :=
    le_trans (Finset.card_le_card fun R₁ hR₁ ↦ by
      have hres_deg : (R₁.restrict K Kx).degree = 1 :=
        Nat.dvd_one.mp ⟨_, by rw [← TauCeti.Place.degree_eq_degree_restrict_mul_relativeDegree K Kx R₁,
          hS_fin.mem_toFinset.mp hR₁]⟩
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      rcases hpart _ hres_deg with hU | hR <;> [exact Or.inl ⟨hR₁, hU⟩; exact Or.inr ⟨hR₁, hR⟩])
      (Finset.card_union_le _ _)
  have hfin (P₀ : TauCeti.Place K Kx) :
      ({R₁ : TauCeti.Place K ↥F'_sub | R₁.restrict K Kx = P₀}).Finite :=
    TauCeti.Place.finite_setOf_restrict_eq K Kx P₀
  have hfib_le : ∀ P₀ ∈ S_ram, (hfin P₀).toFinset.card ≤ Module.finrank Kx M_K := fun P₀ _ ↦ by
    have hsum := TauCeti.Place.sum_ramificationIdx_mul_relativeDegree_eq_finrank_of_isSeparable
      K Kx P₀ (s := (hfin P₀).toFinset) (fun _ ↦ (hfin P₀).mem_toFinset)
    have hle_sum : (hfin P₀).toFinset.card ≤
        ∑ R₁ ∈ (hfin P₀).toFinset,
          TauCeti.Place.ramificationIdx Kx R₁ * TauCeti.Place.relativeDegree K Kx R₁ := by
      calc (hfin P₀).toFinset.card = ∑ _R₁ ∈ (hfin P₀).toFinset, 1 := by simp
        _ ≤ _ := Finset.sum_le_sum fun R₁ _ ↦
            Nat.mul_le_mul (TauCeti.Place.ramificationIdx_pos Kx R₁)
              (TauCeti.Place.one_le_relativeDegree K Kx R₁)
    have : 1 ≤ Module.finrank ↥F'_sub M_K := Module.finrank_pos
    have := Module.finrank_mul_finrank Kx ↥F'_sub M_K
    nlinarith
  have hram_le : (S.filter fun R₁ ↦ R₁.restrict K Kx ∈ S_ram).card ≤
      S_ram.card * Module.finrank Kx M_K := by
    calc (S.filter fun R₁ ↦ R₁.restrict K Kx ∈ S_ram).card
        ≤ (S_ram.biUnion fun P₀ ↦ (hfin P₀).toFinset).card :=
          Finset.card_le_card fun R₁ hR₁ ↦ Finset.mem_biUnion.mpr
            ⟨R₁.restrict K Kx, (Finset.mem_filter.mp hR₁).2, (hfin _).mem_toFinset.mpr rfl⟩
      _ ≤ ∑ P₀ ∈ S_ram, (hfin P₀).toFinset.card := Finset.card_biUnion_le
      _ ≤ ∑ _P₀ ∈ S_ram, Module.finrank Kx M_K := Finset.sum_le_sum hfib_le
      _ = S_ram.card * Module.finrank Kx M_K := by rw [Finset.sum_const, smul_eq_mul]
  dsimp only [S] at *
  omega

private lemma abs_cardDegOnePlaces_sub_le_of_twist_bounds
    (m h q_K U₀_card S_ram_card N_U N_F B_ram : ℕ)
    (C_ub : ℝ) (hC_ub : 0 ≤ C_ub)
    (hm : 1 ≤ m) (hh : 1 ≤ h) (hhm : h ≤ m) (hq : 1 < q_K)
    (hpart : U₀_card + S_ram_card = q_K + 1)
    (hB_ram : S_ram_card ≤ B_ram)
    (hNU_NF : N_U ≤ N_F) (hNF_NU : N_F ≤ N_U + S_ram_card * m)
    {G : Type*} [Fintype G] [DecidableEq G] (hG : Fintype.card G = m)
    (H_fin : Finset G) (hH_card : H_fin.card = h)
    (tw N_tw : G → ℕ)
    (hsum_all : ∑ σ : G, tw σ = m * U₀_card)
    (hsum_H : ∑ σ ∈ H_fin, tw σ = h * N_U)
    (htw_le : ∀ σ : G, tw σ ≤ N_tw σ)
    (hN_ub : ∀ σ : G, (N_tw σ : ℝ) ≤ (q_K : ℝ) + 1 + C_ub * Real.sqrt (q_K : ℝ)) :
    |(N_F : ℝ) - ((q_K : ℝ) + 1)| ≤
      (((m * B_ram : ℕ) : ℝ) + (m : ℝ) * C_ub) * Real.sqrt (q_K : ℝ) := by
  have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt (q_K : ℝ) :=
    Real.sqrt_one ▸ Real.sqrt_le_sqrt (by exact_mod_cast hq.le)
  have htw_ub : ∀ σ : G, (tw σ : ℝ) ≤ (q_K : ℝ) + 1 + C_ub * Real.sqrt (q_K : ℝ) := fun σ ↦
    le_trans (Nat.cast_le.mpr (htw_le σ)) (hN_ub σ)
  have hh_ge1 : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hm_ge1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hupper_H : (h : ℝ) * (N_U : ℝ) ≤ (h : ℝ) * ((q_K : ℝ) + 1 + C_ub * Real.sqrt (q_K : ℝ)) := by
    have h1 : (h : ℝ) * (N_U : ℝ) = ∑ σ ∈ H_fin, (tw σ : ℝ) := by
      exact_mod_cast hsum_H.symm
    calc (h : ℝ) * (N_U : ℝ) = ∑ σ ∈ H_fin, (tw σ : ℝ) := h1
      _ ≤ ∑ _σ ∈ H_fin, ((q_K : ℝ) + 1 + C_ub * Real.sqrt (q_K : ℝ)) := Finset.sum_le_sum fun σ _ ↦ htw_ub σ
      _ = (h : ℝ) * ((q_K : ℝ) + 1 + C_ub * Real.sqrt (q_K : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul, hH_card]
  have hNU_le : (N_U : ℝ) ≤ (q_K : ℝ) + 1 + C_ub * Real.sqrt (q_K : ℝ) :=
    le_of_mul_le_mul_left hupper_H (by linarith)
  have hNF_upper : (N_F : ℝ) - ((q_K : ℝ) + 1) ≤
      (((m * B_ram : ℕ) : ℝ) + (m : ℝ) * C_ub) * Real.sqrt (q_K : ℝ) := by
    have h1 : (N_F : ℝ) ≤ (N_U : ℝ) + (S_ram_card : ℝ) * (m : ℝ) := by exact_mod_cast hNF_NU
    have h2 : (S_ram_card : ℝ) ≤ (B_ram : ℝ) := by exact_mod_cast hB_ram
    have h1' : (S_ram_card : ℝ) * (m : ℝ) ≤ (B_ram : ℝ) * (m : ℝ) := by nlinarith
    have h3 : (B_ram : ℝ) * (m : ℝ) ≤ ((m * B_ram : ℕ) : ℝ) * Real.sqrt (q_K : ℝ) := by
      rw [Nat.cast_mul, mul_comm (B_ram : ℝ) (m : ℝ)]
      exact le_mul_of_one_le_right (by positivity) hsqrt_ge1
    have h4 : C_ub * Real.sqrt (q_K : ℝ) ≤ (m : ℝ) * C_ub * Real.sqrt (q_K : ℝ) := by
      rw [mul_assoc]; exact le_mul_of_one_le_left (by positivity) hm_ge1
    push_cast at h3 ⊢; linarith
  have hcomp_sum : h * N_U + ∑ σ ∈ Finset.univ \ H_fin, tw σ = m * U₀_card := by
    rw [← hsum_H, ← hsum_all, add_comm]; exact Finset.sum_sdiff (Finset.subset_univ H_fin)
  have hcomp_card : (Finset.univ \ H_fin).card = m - h := by
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ H_fin)
    rw [Finset.card_univ, hG, hH_card] at h1; omega
  have hlower_H : (h : ℝ) * ((q_K : ℝ) + 1) - (h : ℝ) * (N_U : ℝ) ≤
      (((m * B_ram : ℕ) : ℝ) + (m : ℝ) * C_ub) * Real.sqrt (q_K : ℝ) := by
    have h1 : (h : ℝ) * (N_U : ℝ) + ∑ σ ∈ Finset.univ \ H_fin, (tw σ : ℝ) = (m : ℝ) * (U₀_card : ℝ) := by
      exact_mod_cast hcomp_sum
    have h2 : ∑ σ ∈ Finset.univ \ H_fin, (tw σ : ℝ) ≤
        ((m : ℝ) - (h : ℝ)) * ((q_K : ℝ) + 1 + C_ub * Real.sqrt (q_K : ℝ)) := by
      calc ∑ σ ∈ Finset.univ \ H_fin, (tw σ : ℝ)
          ≤ ∑ _σ ∈ Finset.univ \ H_fin, ((q_K : ℝ) + 1 + C_ub * Real.sqrt (q_K : ℝ)) :=
            Finset.sum_le_sum fun σ _ ↦ htw_ub σ
        _ = ((m - h : ℕ) : ℝ) * ((q_K : ℝ) + 1 + C_ub * Real.sqrt (q_K : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul, hcomp_card]
        _ = ((m : ℝ) - (h : ℝ)) * ((q_K : ℝ) + 1 + C_ub * Real.sqrt (q_K : ℝ)) := by rw [Nat.cast_sub hhm]
    have hU₀_ge : (q_K : ℝ) + 1 - (B_ram : ℝ) ≤ (U₀_card : ℝ) := by
      have : (U₀_card : ℝ) + (S_ram_card : ℝ) = (q_K : ℝ) + 1 := by exact_mod_cast hpart
      have : (S_ram_card : ℝ) ≤ (B_ram : ℝ) := by exact_mod_cast hB_ram
      linarith
    have h_m_B : (m : ℝ) * (B_ram : ℝ) ≤ ((m * B_ram : ℕ) : ℝ) * Real.sqrt (q_K : ℝ) := by
      rw [Nat.cast_mul]; exact le_mul_of_one_le_right (by positivity) hsqrt_ge1
    have h_mh_C : ((m : ℝ) - (h : ℝ)) * C_ub * Real.sqrt (q_K : ℝ) ≤ (m : ℝ) * C_ub * Real.sqrt (q_K : ℝ) := by
      have : (0 : ℝ) ≤ (h : ℝ) * C_ub * Real.sqrt (q_K : ℝ) := by positivity
      linarith
    have hmulU := mul_le_mul_of_nonneg_left hU₀_ge (by positivity : (0 : ℝ) ≤ m)
    linarith
  have hNF_lower : ((q_K : ℝ) + 1) - (N_F : ℝ) ≤
      (((m * B_ram : ℕ) : ℝ) + (m : ℝ) * C_ub) * Real.sqrt (q_K : ℝ) := by
    have hNU_le_NF : (N_U : ℝ) ≤ (N_F : ℝ) := by exact_mod_cast hNU_NF
    by_cases hsign : 0 ≤ (q_K : ℝ) + 1 - (N_U : ℝ)
    · have : (q_K : ℝ) + 1 - (N_U : ℝ) ≤ (h : ℝ) * ((q_K : ℝ) + 1 - (N_U : ℝ)) :=
        le_mul_of_one_le_left hsign hh_ge1
      linarith
    · have : 0 ≤ (((m * B_ram : ℕ) : ℝ) + (m : ℝ) * C_ub) * Real.sqrt (q_K : ℝ) := by positivity
      linarith
  exact abs_le.mpr ⟨by linarith, hNF_upper⟩

end TwistCountSection

private lemma adjoin_equiv_of_adjoin_eq_top
    {K Kx E : Type*} [Field K] [Field Kx] [Field E]
    [Algebra K Kx] [Algebra K E] [Algebra Kx E] [IsScalarTower K Kx E]
    (x_gen : Kx) (hx_top : K⟮x_gen⟯ = ⊤) :
    let x_E : E := algebraMap Kx E x_gen
    FiniteDimensional Kx E → Algebra.IsSeparable Kx E →
      FiniteDimensional K⟮x_E⟯ E ∧ Algebra.IsSeparable K⟮x_E⟯ E ∧
        Module.finrank K⟮x_E⟯ E = Module.finrank Kx E := by
  intro x_E _ _
  let f : Kx →ₐ[K] E := IsScalarTower.toAlgHom K Kx E
  have hrange : f.fieldRange = K⟮x_E⟯ := le_antisymm
    (by
      rintro _ ⟨y, rfl⟩
      have hy : y ∈ K⟮x_gen⟯ := hx_top ▸ IntermediateField.mem_top
      induction hy using IntermediateField.adjoin_induction with
      | mem _ h => rcases h with rfl; exact IntermediateField.mem_adjoin_simple_self K x_E
      | algebraMap c =>
          change algebraMap Kx E (algebraMap K Kx c) ∈ K⟮x_E⟯
          rw [← IsScalarTower.algebraMap_apply K Kx E]; exact K⟮x_E⟯.algebraMap_mem c
      | add _ _ _ _ h1 h2 => rw [map_add]; exact add_mem h1 h2
      | mul _ _ _ _ h1 h2 => rw [map_mul]; exact mul_mem h1 h2
      | inv _ _ h1 => rw [map_inv₀]; exact inv_mem h1)
    (IntermediateField.adjoin_simple_le_iff.mpr ⟨x_gen, rfl⟩)
  let e : Kx ≃ₐ[K] K⟮x_E⟯ := f.equivFieldRange.trans (IntermediateField.equivOfEq hrange)
  have hcomm : (algebraMap K⟮x_E⟯ E).comp e.toRingHom = algebraMap Kx E := rfl
  exact ⟨Module.Finite.of_equiv_equiv e.toRingEquiv (RingEquiv.refl E) hcomm,
    Algebra.IsSeparable.of_equiv_equiv e.toRingEquiv (RingEquiv.refl E) hcomm,
    (Algebra.finrank_eq_of_equiv_equiv e.toRingEquiv (RingEquiv.refl E) hcomm).symm⟩

-- Stage 5: Assembly of stepanov_bombieri_subseq_bound
section Stage5
universe u₁ u₂

private lemma finrank_top_le_intermediateField
    (K₀ : Type*) {M : Type*} [Field K₀] [Field M] [Algebra K₀ M] [FiniteDimensional K₀ M]
    (E : IntermediateField K₀ M) :
    Module.finrank ↥E M ≤ Module.finrank K₀ M := by
  have := Module.finrank_mul_finrank K₀ ↥E M
  have : 1 ≤ Module.finrank K₀ ↥E := Module.finrank_pos
  nlinarith

private lemma twist_adjoin_deg_eq
    (K M₀ M_K L_σ Kx E_σ M_L : Type u₂)
    [Field K] [Field M₀] [Field M_K] [Field L_σ] [Field Kx] [Field E_σ] [Field M_L]
    [Algebra K M_K] [Algebra M₀ M_K] [Algebra K Kx] [Algebra Kx M_K]
    [Algebra K L_σ] [Algebra K M_L] [Algebra M_K M_L] [Algebra Kx M_L]
    [Algebra K E_σ] [Algebra Kx E_σ] [Algebra E_σ M_L] [Algebra M₀ M_L]
    [IsScalarTower K Kx E_σ] [IsScalarTower Kx E_σ M_L] [IsScalarTower Kx M_K M_L]
    [IsScalarTower K E_σ M_L] [IsScalarTower M₀ M_K M_L] [IsScalarTower K M_K M_L]
    [FiniteDimensional Kx M_K] [FiniteDimensional M_K M_L]
    [FiniteDimensional Kx E_σ] [Algebra.IsSeparable Kx E_σ]
    [FiniteDimensional E_σ M_L]
    (x₀ : M₀) (x_MK : M_K) (x_Kx : Kx) (m ord_σ : ℕ)
    (hx_MK : Transcendental K x_MK) (hx_MK_eq : x_MK = algebraMap M₀ M_K x₀)
    (hx_Kx_eq : algebraMap Kx M_K x_Kx = x_MK) (htop_Kx : K⟮x_Kx⟯ = ⊤)
    (hdeg_MK : Module.finrank Kx M_K = m) (hdeg_L : Module.finrank K L_σ = ord_σ)
    (hfin_EML : Module.finrank E_σ M_L = ord_σ)
    (hfin_MKML : Module.finrank M_K M_L = Module.finrank K L_σ)
    (hord_ne : ord_σ ≠ 0) :
    let x_E : E_σ := algebraMap Kx E_σ x_Kx
    algebraMap E_σ M_L x_E = algebraMap M₀ M_L x₀ ∧
      Transcendental K x_E ∧ FiniteDimensional K⟮x_E⟯ E_σ ∧
      Algebra.IsSeparable K⟮x_E⟯ E_σ ∧ TauCeti.IsFunctionField K E_σ ∧
      Module.finrank K⟮x_E⟯ E_σ = m := by
  intro x_E
  have h_E_adjoin := adjoin_equiv_of_adjoin_eq_top (E := E_σ) x_Kx htop_Kx inferInstance inferInstance
  have hx_E_eq : algebraMap E_σ M_L x_E = algebraMap M₀ M_L x₀ := by
    dsimp only [x_E]
    rw [← IsScalarTower.algebraMap_apply Kx E_σ M_L, IsScalarTower.algebraMap_apply Kx M_K M_L,
      IsScalarTower.algebraMap_apply M₀ M_K M_L]
    exact congrArg (algebraMap M_K M_L) (hx_Kx_eq.trans hx_MK_eq)
  have hx_E : Transcendental K x_E := by
    have hx_ML : Transcendental K (algebraMap E_σ M_L x_E) := by
      rw [hx_E_eq, IsScalarTower.algebraMap_apply M₀ M_K M_L, ← hx_MK_eq]
      exact (transcendental_algebraMap_iff (R := K) (S := M_K) (A := M_L)
        (algebraMap M_K M_L).injective).mpr hx_MK
    exact fun halg ↦ hx_ML (halg.algHom (IsScalarTower.toAlgHom K E_σ M_L))
  have _ : FiniteDimensional K⟮x_E⟯ E_σ := h_E_adjoin.1
  have hdeg_E_x : Module.finrank K⟮x_E⟯ E_σ = m := by
    rw [h_E_adjoin.2.2]
    have h1 := Module.finrank_mul_finrank Kx E_σ M_L
    have h2 := Module.finrank_mul_finrank Kx M_K M_L
    rw [hfin_EML] at h1; rw [hfin_MKML, hdeg_L, hdeg_MK] at h2
    exact mul_right_cancel₀ hord_ne (h1.trans h2.symm)
  exact ⟨hx_E_eq, hx_E, h_E_adjoin.1, h_E_adjoin.2.1,
    TauCeti.IsFunctionField.of_finiteDimensional_adjoin hx_E, hdeg_E_x⟩

private lemma constantCompositum_tower_top
    (K M₀ M_K L_σ M_L : Type u₂)
    [Field K] [Field M₀] [Field M_K] [Field L_σ] [Field M_L]
    [Algebra K M_K] [Algebra M₀ M_K] [Algebra K L_σ] [Algebra K M_L]
    [Algebra M_K M_L] [Algebra L_σ M_L] [Algebra M₀ M_L]
    [IsScalarTower K M_K M_L] [IsScalarTower K L_σ M_L] [IsScalarTower M₀ M_K M_L]
    (hcomp_MK : TauCeti.constantCompositum M₀ K M_K = ⊤)
    (hcomp_ML : TauCeti.constantCompositum M_K L_σ M_L = ⊤) :
    TauCeti.constantCompositum M₀ L_σ M_L = ⊤ := by
  have hsub_mk : ∀ m_k ∈ TauCeti.constantCompositum M₀ K M_K,
      algebraMap M_K M_L m_k ∈ TauCeti.constantCompositum M₀ L_σ M_L := fun m_k hm_MK ↦ by
    rw [TauCeti.constantCompositum_def] at hm_MK
    induction hm_MK using IntermediateField.adjoin_induction with
    | mem _ h =>
        rcases h with ⟨c, rfl⟩
        rw [← IsScalarTower.algebraMap_apply K M_K M_L, IsScalarTower.algebraMap_apply K L_σ M_L]
        exact TauCeti.algebraMap_mem_constantCompositum M₀ L_σ M_L (algebraMap K L_σ c)
    | algebraMap a =>
        rw [← IsScalarTower.algebraMap_apply M₀ M_K M_L]
        exact (TauCeti.constantCompositum M₀ L_σ M_L).algebraMap_mem a
    | add _ _ _ _ h1 h2 => rw [map_add]; exact add_mem h1 h2
    | mul _ _ _ _ h1 h2 => rw [map_mul]; exact mul_mem h1 h2
    | inv _ _ h1 => rw [map_inv₀]; exact inv_mem h1
  refine eq_top_iff.mpr <| by
    rintro z -
    have hz_ML : z ∈ TauCeti.constantCompositum M_K L_σ M_L := hcomp_ML ▸ IntermediateField.mem_top
    rw [TauCeti.constantCompositum_def] at hz_ML
    induction hz_ML using IntermediateField.adjoin_induction with
    | mem _ h => rcases h with ⟨l, rfl⟩; exact TauCeti.algebraMap_mem_constantCompositum M₀ L_σ M_L l
    | algebraMap m_k => exact hsub_mk m_k (hcomp_MK ▸ IntermediateField.mem_top)
    | add _ _ _ _ h1 h2 => exact add_mem h1 h2
    | mul _ _ _ _ h1 h2 => exact mul_mem h1 h2
    | inv _ _ h1 => exact inv_mem h1

private lemma twist_single_ub
    {K₀ M₀ K M_K : Type u₂} [Field K₀] [PerfectField K₀]
    [Field M₀] [Algebra K₀ M₀] [Field K] [PerfectField K] [Finite K] [Algebra K₀ K]
    [Field M_K] [Algebra K₀ M_K] [Algebra M₀ M_K] [Algebra K M_K]
    [IsScalarTower K₀ M₀ M_K] [IsScalarTower K₀ K M_K]
    (hMK_fun : TauCeti.IsFunctionField K M_K) (hex_MK : IsIntegrallyClosedIn K M_K)
    (hcomp_MK : TauCeti.constantCompositum M₀ K M_K = ⊤)
    (x₀ : M₀) (m : ℕ)
    (x_MK : M_K) (hx_MK : Transcendental K x_MK) (hx_MK_eq : x_MK = algebraMap M₀ M_K x₀)
    (Kx : IntermediateField K M_K) [FiniteDimensional Kx M_K] [IsGalois Kx M_K]
    (x_Kx : ↥Kx) (hx_Kx_eq : (x_Kx : M_K) = x_MK) (htop_Kx : K⟮x_Kx⟯ = ⊤)
    (hdeg_MK : Module.finrank Kx M_K = m)
    (U₀ : Finset (TauCeti.Place K Kx))
    (hU₀_deg : ∀ P₀ ∈ U₀, P₀.degree = 1)
    (hU₀_unram : ∀ P₀ ∈ U₀, ∀ Q : TauCeti.Place K M_K,
      Q.restrict K Kx = P₀ → TauCeti.Place.ramificationIdx Kx Q = 1)
    (C_ub : ℝ)
    (h_step : ∀ (K L E M : Type u₂) [Field K] [PerfectField K] [Finite K]
      [Field L] [Field E] [Field M]
      [Algebra K₀ K] [Algebra K L] [Algebra K₀ L] [IsScalarTower K₀ K L]
      [Algebra K₀ M] [Algebra K M] [Algebra L M] [Algebra M₀ M]
      [Algebra K E] [Algebra K₀ E] [Algebra E M]
      [IsScalarTower K₀ K M] [IsScalarTower K L M] [IsScalarTower K₀ L M]
      [IsScalarTower K₀ K E] [IsScalarTower K E M] [IsScalarTower K₀ E M] [IsScalarTower K₀ M₀ M]
      [FiniteDimensional K₀ L] [Algebra.IsSeparable K₀ L]
      [FiniteDimensional K L] [Algebra.IsSeparable K L],
      TauCeti.IsFunctionField K E → IsIntegrallyClosedIn K E →
      TauCeti.constantCompositum M₀ L M = ⊤ → TauCeti.constantCompositum E L M = ⊤ →
      ∀ (x : E), Transcendental K x → algebraMap E M x = algebraMap M₀ M x₀ →
      FiniteDimensional K⟮x⟯ E → Algebra.IsSeparable K⟮x⟯ E →
      Module.finrank K⟮x⟯ E = m →
      (cardDegOnePlaces K E : ℝ) ≤ (Nat.card K : ℝ) + 1 + C_ub * Real.sqrt (Nat.card K : ℝ))
    (σ : M_K ≃ₐ[Kx] M_K) :
    ∃ N : ℕ,
      twistUnramCount hMK_fun U₀ hU₀_deg hU₀_unram σ ≤ N ∧
        (N : ℝ) ≤ (Nat.card K : ℝ) + 1 + C_ub * Real.sqrt (Nat.card K : ℝ) := by
  classical
  obtain ⟨L_σ, M_L, instF_L, instFin_L, instA_KL, instF_ML, instA_KML, instA_MKML, instA_LML,
      instT_MKML, instT_LML, hdeg_L, hcomp_ML⟩ :=
    exists_constantExtension K M_K hMK_fun (orderOf_pos σ)
  let _ := instF_L; have _ := instFin_L; let _ := instA_KL; let _ := instF_ML
  let _ := instA_KML; let _ := instA_MKML; let _ := instA_LML
  have _ := instT_MKML; have _ := instT_LML
  have _ : FiniteDimensional K L_σ := finiteDimensional_of_finite K L_σ
  have _ : Algebra.IsSeparable K L_σ := inferInstance
  let _ : Algebra K₀ L_σ := ((algebraMap K L_σ).comp (algebraMap K₀ K)).toAlgebra
  have _ : IsScalarTower K₀ K L_σ := .of_algebraMap_eq fun _ ↦ rfl
  have _ : FiniteDimensional K₀ L_σ := FiniteDimensional.trans K₀ K L_σ
  have _ : Algebra.IsSeparable K₀ L_σ := inferInstance
  let _ : Algebra K₀ M_L := ((algebraMap K M_L).comp (algebraMap K₀ K)).toAlgebra
  have _ : IsScalarTower K₀ K M_L := .of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower K₀ L_σ M_L := .of_algebraMap_eq fun c ↦ by
    rw [IsScalarTower.algebraMap_apply K₀ K M_L, IsScalarTower.algebraMap_apply K L_σ M_L]; rfl
  let _ : Algebra M₀ M_L := ((algebraMap M_K M_L).comp (algebraMap M₀ M_K)).toAlgebra
  have _ : IsScalarTower M₀ M_K M_L := .of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower K₀ M₀ M_L := .of_algebraMap_eq fun c ↦ by
    change algebraMap K M_L (algebraMap K₀ K c) =
      algebraMap M_K M_L (algebraMap M₀ M_K (algebraMap K₀ M₀ c))
    rw [← IsScalarTower.algebraMap_apply K₀ M₀ M_K, IsScalarTower.algebraMap_apply K₀ K M_K,
      ← IsScalarTower.algebraMap_apply K M_K M_L]
  have _ : IsScalarTower Kx M_K M_L := .of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower K Kx M_L := .of_algebraMap_eq fun c ↦ by
    rw [IsScalarTower.algebraMap_apply K M_K M_L, IsScalarTower.algebraMap_apply K Kx M_K]; rfl
  have _ : FiniteDimensional M_K M_L :=
    TauCeti.finiteDimensional_of_constantCompositum_eq_top (k := K) hcomp_ML
  have _ : Algebra.IsSeparable M_K M_L :=
    TauCeti.isSeparable_of_constantCompositum_eq_top (k := K) hcomp_ML
  have hfin_MKML : Module.finrank M_K M_L = Module.finrank K L_σ := by
    have hr := TauCeti.finrank_constantCompositum_eq_finrank_of_isSeparable M_K L_σ M_L hex_MK
    rwa [hcomp_ML, IntermediateField.finrank_top'] at hr
  have hML_fun : TauCeti.IsFunctionField L_σ M_L :=
    TauCeti.IsFunctionField.of_constantCompositum_eq_top hMK_fun hcomp_ML
  have hex_ML : IsIntegrallyClosedIn L_σ M_L :=
    IsIntegrallyClosedIn.of_constantCompositum_eq_top (k := K) hex_MK hcomp_ML
  let E_σ := twistFixedField Kx hex_MK hcomp_ML σ
  have hprops := twistFixedField_props Kx hex_MK hcomp_ML hex_ML σ hdeg_L
  have _ : FiniteDimensional ↥E_σ M_L := hprops.2.1
  have hex_E : IsIntegrallyClosedIn K ↥E_σ := hprops.2.2.1
  have hcomp_E : TauCeti.constantCompositum ↥E_σ L_σ M_L = ⊤ := hprops.2.2.2.1
  let _ := twistFixedAlgebraKx Kx hex_MK hcomp_ML hex_ML σ hdeg_L
  have _ := twistFixedAlgebraKx_isScalarTower_bot Kx hex_MK hcomp_ML hex_ML σ hdeg_L
  have _ := twistFixedAlgebraKx_isScalarTower_top Kx hex_MK hcomp_ML hex_ML σ hdeg_L
  have _ := twistFixedAlgebraKx_isIntegral Kx hex_MK hcomp_ML hex_ML σ hdeg_L
  have _ : Algebra.IsIntegral ↥E_σ M_L := Algebra.IsIntegral.of_finite ↥E_σ M_L
  let _ : Algebra K₀ ↥E_σ := ((algebraMap K ↥E_σ).comp (algebraMap K₀ K)).toAlgebra
  have _ : IsScalarTower K₀ K ↥E_σ := .of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower K₀ ↥E_σ M_L := .of_algebraMap_eq fun c ↦ by
    rw [IsScalarTower.algebraMap_apply K₀ K M_L, IsScalarTower.algebraMap_apply K ↥E_σ M_L]; rfl
  have _ : Module.Free Kx ↥E_σ := Module.Free.of_divisionRing (↥Kx) (↥E_σ)
  have _ : FiniteDimensional Kx M_L := FiniteDimensional.trans Kx M_K M_L
  have _ : FiniteDimensional Kx ↥E_σ := Module.Finite.of_injective
    (IsScalarTower.toAlgHom Kx ↥E_σ M_L).toLinearMap (algebraMap ↥E_σ M_L).injective
  have _ : Algebra.IsSeparable Kx M_L := Algebra.IsSeparable.trans Kx M_K M_L
  have _ : Algebra.IsSeparable Kx ↥E_σ :=
    Algebra.isSeparable_tower_bot_of_isSeparable Kx ↥E_σ M_L
  let x_E : ↥E_σ := algebraMap Kx ↥E_σ x_Kx
  obtain ⟨hx_E_eq, hx_E, hfin_xE, hsep_xE, hE_fun, hdeg_E_x⟩ :=
    twist_adjoin_deg_eq K M₀ M_K L_σ (↥Kx) (↥E_σ) M_L x₀ x_MK x_Kx m (orderOf σ)
      hx_MK hx_MK_eq hx_Kx_eq htop_Kx hdeg_MK hdeg_L hprops.1 hfin_MKML (orderOf_pos σ).ne'
  have _ : FiniteDimensional K⟮x_E⟯ ↥E_σ := hfin_xE
  have _ : Algebra.IsSeparable K⟮x_E⟯ ↥E_σ := hsep_xE
  exact ⟨cardDegOnePlaces K ↥E_σ,
    twistUnramCount_le_cardDegOnePlaces Kx hMK_fun hex_MK hML_fun hex_ML hcomp_ML
      σ hdeg_L hE_fun U₀ hU₀_deg hU₀_unram,
    h_step K L_σ ↥E_σ M_L hE_fun hex_E
      (constantCompositum_tower_top K M₀ M_K L_σ M_L hcomp_MK hcomp_ML)
      hcomp_E x_E hx_E hx_E_eq hfin_xE hsep_xE hdeg_E_x⟩

private theorem stepanov_bombieri_subseq_bound_aux
    {Fq : Type u₁} {F M₀ K₀ : Type u₂} [Field Fq] [Finite Fq] [Field F] [Algebra Fq F]
    [Field M₀] [Algebra Fq M₀] [Algebra F M₀] [IsScalarTower Fq F M₀]
    [Field K₀] [Finite K₀] [Algebra Fq K₀] [Algebra K₀ M₀] [IsScalarTower Fq K₀ M₀]
    (hF : TauCeti.IsFunctionField Fq F) (hex : IsIntegrallyClosedIn Fq F)
    (hM₀_fun : TauCeti.IsFunctionField K₀ M₀) (hex₀ : IsIntegrallyClosedIn K₀ M₀)
    (x_base : F) (hx₀_Fq : Transcendental Fq (algebraMap F M₀ x_base))
    (hfin_Fqx₀ : FiniteDimensional Fq⟮algebraMap F M₀ x_base⟯ M₀)
    (hgal_Fqx₀ : IsGalois Fq⟮algebraMap F M₀ x_base⟯ M₀) :
    ∃ d₀ : ℕ, 1 ≤ d₀ ∧ ∃ C : ℝ, ∀ r : ℕ, 1 ≤ r →
      |(zetaPlaceSum Fq F (d₀ * r) : ℝ) - ((Nat.card Fq : ℝ) ^ (d₀ * r) + 1)| ≤
        C * (Nat.card Fq : ℝ) ^ (((d₀ * r : ℕ) : ℝ) / 2) := by
  classical
  have _ : PerfectField Fq := PerfectField.ofFinite
  have _ : FiniteDimensional Fq K₀ := finiteDimensional_of_finite Fq K₀
  have _ : PerfectField K₀ := PerfectField.ofFinite
  let x₀ : M₀ := algebraMap F M₀ x_base
  have hx₀ : Transcendental K₀ x₀ := fun halg ↦ by
    have _ : Algebra.IsIntegral Fq K₀ := Algebra.IsIntegral.of_finite Fq K₀
    exact hx₀_Fq (isIntegral_trans (R := Fq) x₀ halg.isIntegral).isAlgebraic
  let f_sub : Fq⟮x₀⟯ →ₐ[Fq] K₀⟮x₀⟯ :=
    { toFun := fun ⟨y, hy⟩ ↦ ⟨y, by
        induction hy using IntermediateField.adjoin_induction with
        | mem _ h => rcases h with rfl; exact IntermediateField.mem_adjoin_simple_self K₀ x₀
        | algebraMap c => rw [IsScalarTower.algebraMap_apply Fq K₀ M₀]; exact K₀⟮x₀⟯.algebraMap_mem _
        | add _ _ _ _ h1 h2 => exact add_mem h1 h2
        | mul _ _ _ _ h1 h2 => exact mul_mem h1 h2
        | inv _ _ h1 => exact inv_mem h1⟩
      map_one' := rfl, map_mul' := fun _ _ ↦ rfl, map_zero' := rfl,
      map_add' := fun _ _ ↦ rfl, commutes' := fun _ ↦ rfl }
  let _ : Algebra Fq⟮x₀⟯ K₀⟮x₀⟯ := f_sub.toRingHom.toAlgebra
  have _ : IsScalarTower Fq⟮x₀⟯ K₀⟮x₀⟯ M₀ := .of_algebraMap_eq fun _ ↦ rfl
  have _ : IsGalois K₀⟮x₀⟯ M₀ := IsGalois.tower_top_of_isGalois Fq⟮x₀⟯ K₀⟮x₀⟯ M₀
  have _ : FiniteDimensional K₀⟮x₀⟯ M₀ := FiniteDimensional.right Fq⟮x₀⟯ K₀⟮x₀⟯ M₀
  have _ : Algebra.IsSeparable K₀⟮x₀⟯ M₀ := inferInstance
  let d₀ : ℕ := Module.finrank Fq K₀
  have hd₀ : 1 ≤ d₀ := Module.finrank_pos
  obtain ⟨d⟩ := exists_uniformBaseData K₀ M₀ hM₀_fun x₀ hx₀
  have hm_eq : Module.finrank K₀⟮x₀⟯ M₀ = d.m :=
    (Module.finrank_eq_card_basis d.b₁).trans (Fintype.card_fin d.m)
  have hm_pos : 1 ≤ d.m := hm_eq ▸ Module.finrank_pos
  let B_ram : ℕ := 2 * TauCeti.genus K₀ M₀ + 2 * d.m
  obtain ⟨C_ub, hC_ub, h_step⟩ := stepanov_upper_bound K₀ M₀ hM₀_fun hex₀ x₀ hx₀ d
  refine ⟨d₀, hd₀, ((d.m * B_ram : ℕ) : ℝ) + (d.m : ℝ) * C_ub, fun r hr ↦ ?_⟩
  obtain ⟨K, M_K, instF_K, instFin_K, instA_K₀K, instF_MK, instA_K₀MK, instA_M₀MK, instA_KMK,
      instT_M₀MK, instT_KMK, hdeg_r, hcomp_MK⟩ := exists_constantExtension K₀ M₀ hM₀_fun hr
  let _ := instF_K; have _ := instFin_K; let _ := instA_K₀K; let _ := instF_MK
  let _ := instA_K₀MK; let _ := instA_M₀MK; let _ := instA_KMK
  have _ := instT_M₀MK; have _ := instT_KMK
  have _ : PerfectField K := PerfectField.ofFinite
  have _ : FiniteDimensional K₀ K := finiteDimensional_of_finite K₀ K
  have _ : Algebra.IsSeparable K₀ K := inferInstance
  let _ : Algebra Fq K := ((algebraMap K₀ K).comp (algebraMap Fq K₀)).toAlgebra
  have _ : IsScalarTower Fq K₀ K := .of_algebraMap_eq fun _ ↦ rfl
  have hdeg_FqK : Module.finrank Fq K = d₀ * r := by
    rw [← Module.finrank_mul_finrank Fq K₀ K, hdeg_r]
  let _ : Algebra Fq M_K := ((algebraMap K₀ M_K).comp (algebraMap Fq K₀)).toAlgebra
  have _ : IsScalarTower Fq K₀ M_K := .of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower Fq K M_K := .of_algebraMap_eq fun c ↦ by
    rw [IsScalarTower.algebraMap_apply Fq K₀ M_K, IsScalarTower.algebraMap_apply K₀ K M_K]; rfl
  let _ : Algebra F M_K := ((algebraMap M₀ M_K).comp (algebraMap F M₀)).toAlgebra
  have _ : IsScalarTower F M₀ M_K := .of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower Fq F M_K := .of_algebraMap_eq fun c ↦ by
    change algebraMap K₀ M_K (algebraMap Fq K₀ c) = algebraMap M₀ M_K (algebraMap F M₀ (algebraMap Fq F c))
    rw [IsScalarTower.algebraMap_apply K₀ M₀ M_K, ← IsScalarTower.algebraMap_apply Fq K₀ M₀,
      ← IsScalarTower.algebraMap_apply Fq F M₀]
  obtain ⟨hMK_fun, hx_MK, _, _, hdeg_MK⟩ := galois_constant_extension hM₀_fun hex₀ hx₀ hcomp_MK
  let x_MK : M_K := algebraMap M₀ M_K x₀
  have hex_MK : IsIntegrallyClosedIn K M_K :=
    IsIntegrallyClosedIn.of_constantCompositum_eq_top (k := K₀) hex₀ hcomp_MK
  have hgenus_MK : TauCeti.genus K M_K = TauCeti.genus K₀ M₀ :=
    TauCeti.genus_eq_genus_of_constantCompositum_eq_top hM₀_fun hex₀ hcomp_MK
  let Kx := K⟮x_MK⟯
  let x_Kx : ↥Kx := ⟨x_MK, IntermediateField.mem_adjoin_simple_self K x_MK⟩
  have hx_Kx : Transcendental K x_Kx :=
    (transcendental_algebraMap_iff (algebraMap ↥Kx M_K).injective).mp hx_MK
  have htop_Kx : K⟮x_Kx⟯ = ⊤ := eq_top_iff.mpr <| by
    rintro ⟨z, hz⟩ -
    induction hz using IntermediateField.adjoin_induction with
    | mem _ h => rcases h with rfl; exact IntermediateField.mem_adjoin_simple_self K x_Kx
    | algebraMap c => exact K⟮x_Kx⟯.algebraMap_mem c
    | add _ _ _ _ h1 h2 => exact add_mem h1 h2
    | mul _ _ _ _ h1 h2 => exact mul_mem h1 h2
    | inv _ _ h1 => exact inv_mem h1
  have hKx_fun : TauCeti.IsFunctionField K Kx := by
    have _ : FiniteDimensional K⟮x_Kx⟯ ↥Kx := htop_Kx ▸ Module.Finite.of_surjective
      (Algebra.linearMap ↥(⊤ : IntermediateField K ↥Kx) ↥Kx) fun y ↦ ⟨⟨y, trivial⟩, rfl⟩
    exact TauCeti.IsFunctionField.of_finiteDimensional_adjoin hx_Kx
  have hex_Kx : IsIntegrallyClosedIn K Kx := by
    rw [TauCeti.isIntegrallyClosedIn_iff_forall_isAlgebraic] at hex_MK ⊢
    intro z hz
    obtain ⟨c, hc⟩ := hex_MK _ (hz.algHom (IsScalarTower.toAlgHom K ↥Kx M_K))
    exact ⟨c, (algebraMap ↥Kx M_K).injective ((IsScalarTower.algebraMap_apply K ↥Kx M_K c).symm.trans hc)⟩
  have hcard_Kx : cardDegOnePlaces K Kx = Nat.card K + 1 := by
    rw [← cardDegOnePlaces_congr (RatFunc.algEquivOfTranscendental x_MK hx_MK), cardDegOnePlaces_ratFunc]
  let F_K := TauCeti.constantCompositum F K M_K
  let _ := TauCeti.constantCompositumAlgebra F K M_K
  have _ := TauCeti.isScalarTower_constantCompositum F K M_K
  let _ : Algebra Fq ↥F_K := ((algebraMap F ↥F_K).comp (algebraMap Fq F)).toAlgebra
  have _ : IsScalarTower Fq F ↥F_K := .of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower Fq K ↥F_K := .of_algebraMap_eq fun c ↦ Subtype.ext (by
    change algebraMap F M_K (algebraMap Fq F c) = algebraMap K M_K (algebraMap Fq K c)
    rw [← IsScalarTower.algebraMap_apply Fq F M_K, ← IsScalarTower.algebraMap_apply Fq K M_K])
  have hzeta_eq : cardDegOnePlaces K ↥F_K = zetaPlaceSum Fq F (d₀ * r) :=
    zetaPlaceSum_eq_cardDegOnePlaces_constantExtension Fq F K ↥F_K hF hex
      (Nat.mul_pos hd₀ hr) hdeg_FqK ((TauCeti.constantCompositum_eq_top_iff F K M_K F_K).mpr rfl)
  have hKx_le_FK : ∀ z : M_K, z ∈ Kx → z ∈ F_K := fun z hz ↦ by
    induction hz using IntermediateField.adjoin_induction with
    | mem _ h =>
        rcases h with rfl
        change algebraMap M₀ M_K (algebraMap F M₀ x_base) ∈ F_K
        rw [← IsScalarTower.algebraMap_apply F M₀ M_K]
        exact F_K.algebraMap_mem x_base
    | algebraMap c => exact TauCeti.algebraMap_mem_constantCompositum F K M_K c
    | add _ _ _ _ h1 h2 => exact add_mem h1 h2
    | mul _ _ _ _ h1 h2 => exact mul_mem h1 h2
    | inv _ _ h1 => exact inv_mem h1
  let F'_sub : IntermediateField Kx M_K :=
    { carrier := F_K
      mul_mem' := F_K.mul_mem'
      add_mem' := F_K.add_mem'
      inv_mem' := F_K.inv_mem'
      algebraMap_mem' := fun ⟨z, hz⟩ ↦ hKx_le_FK z hz }
  let _ : Algebra K ↥F'_sub := ((algebraMap Kx ↥F'_sub).comp (algebraMap K Kx)).toAlgebra
  have _ : IsScalarTower K Kx ↥F'_sub := .of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower K K ↥F'_sub := .of_algebraMap_eq fun _ ↦ by simp
  have _ : IsScalarTower K K M_K := .of_algebraMap_eq fun _ ↦ by simp
  have _ : IsScalarTower K ↥F'_sub M_K := .of_algebraMap_eq fun c ↦ by
    rw [IsScalarTower.algebraMap_apply K Kx ↥F'_sub, ← IsScalarTower.algebraMap_apply Kx ↥F'_sub M_K,
      ← IsScalarTower.algebraMap_apply K Kx M_K]
  let e_F : ↥F'_sub ≃ₐ[K] ↥F_K :=
    { toFun := fun x ↦ ⟨x.1, x.2⟩, invFun := fun x ↦ ⟨x.1, x.2⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
      map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl, commutes' := fun _ ↦ Subtype.ext rfl }
  have hcard_F'_eq : cardDegOnePlaces K ↥F'_sub = zetaPlaceSum Fq F (d₀ * r) :=
    (cardDegOnePlaces_congr e_F).trans hzeta_eq
  have _ : FiniteDimensional Kx ↥F'_sub := Module.Finite.of_injective
    (IsScalarTower.toAlgHom Kx ↥F'_sub M_K).toLinearMap (algebraMap ↥F'_sub M_K).injective
  have _ : Algebra.IsSeparable Kx ↥F'_sub := Algebra.isSeparable_tower_bot_of_isSeparable Kx ↥F'_sub M_K
  have hF'_fun : TauCeti.IsFunctionField K ↥F'_sub := by
    have h1 := adjoin_equiv_of_adjoin_eq_top (E := ↥F'_sub) x_Kx htop_Kx inferInstance inferInstance
    let x_F' : ↥F'_sub := algebraMap Kx ↥F'_sub x_Kx
    have hx_F' : Transcendental K x_F' :=
      (transcendental_algebraMap_iff (algebraMap ↥F'_sub M_K).injective).mp hx_MK
    have _ : FiniteDimensional K⟮x_F'⟯ ↥F'_sub := h1.1
    exact TauCeti.IsFunctionField.of_finiteDimensional_adjoin hx_F'
  have _ : Algebra.IsIntegral Kx ↥F'_sub := Algebra.IsIntegral.of_finite Kx ↥F'_sub
  let S_rat_Kx := (finite_setOf_degree_eq_one K Kx hKx_fun).toFinset
  let S_ram := S_rat_Kx.filter fun P₀ ↦
    ¬ ∀ Q : TauCeti.Place K M_K, Q.restrict K Kx = P₀ → TauCeti.Place.ramificationIdx Kx Q = 1
  let U₀ := S_rat_Kx \ S_ram
  have hS_rat_card : S_rat_Kx.card = Nat.card K + 1 := by
    rw [← Set.ncard_coe_finset, (finite_setOf_degree_eq_one K Kx hKx_fun).coe_toFinset,
      ← cardDegOnePlaces_eq_ncard, hcard_Kx]
  have hpart_card : U₀.card + S_ram.card = Nat.card K + 1 :=
    (Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)).trans hS_rat_card
  have hB_ram : S_ram.card ≤ B_ram := by
    rw [← Set.ncard_coe_finset]
    have hram_bd := ramified_places_bound hKx_fun hex_Kx hMK_fun hex_MK
    rw [hgenus_MK, hdeg_MK, hm_eq] at hram_bd
    suffices hsub : (S_ram : Set (TauCeti.Place K Kx)) ⊆ {P₀ | P₀.degree = 1 ∧
        ¬∀ Q : TauCeti.Place K M_K, Q.restrict K Kx = P₀ → TauCeti.Place.ramificationIdx Kx Q = 1} from
      (Set.ncard_le_ncard hsub ((finite_setOf_degree_eq_one K Kx hKx_fun).subset fun _ h ↦ h.1)).trans
        hram_bd
    intro P₀ hP₀
    simpa [S_ram, S_rat_Kx, (finite_setOf_degree_eq_one K Kx hKx_fun).mem_toFinset] using hP₀
  have hU₀_deg : ∀ P₀ ∈ U₀, P₀.degree = 1 := fun P₀ hP₀ ↦
    ((finite_setOf_degree_eq_one K Kx hKx_fun).mem_toFinset.mp (Finset.mem_sdiff.mp hP₀).1)
  have hU₀_unram : ∀ P₀ ∈ U₀, ∀ Q : TauCeti.Place K M_K, Q.restrict K Kx = P₀ →
      TauCeti.Place.ramificationIdx Kx Q = 1 := fun P₀ hP₀ Q hQ ↦ by
    rw [Finset.mem_sdiff, Finset.mem_filter] at hP₀
    by_contra hne; exact hP₀.2 ⟨hP₀.1, fun h ↦ hne (h Q hQ)⟩
  have hpart : ∀ P₀ : TauCeti.Place K Kx, P₀.degree = 1 → P₀ ∈ U₀ ∨ P₀ ∈ S_ram := fun P₀ hP₀ ↦ by
    by_cases hR : P₀ ∈ S_ram
    · exact Or.inr hR
    · exact Or.inl (Finset.mem_sdiff.mpr ⟨(finite_setOf_degree_eq_one K Kx hKx_fun).mem_toFinset.mpr hP₀, hR⟩)
  have h_sub_U₀ := cardDegOnePlaces_sub_U₀_le F'_sub S_ram U₀ hpart hF'_fun
  have h_twist_ub : ∀ σ : M_K ≃ₐ[Kx] M_K, ∃ N : ℕ,
      twistUnramCount hMK_fun U₀ hU₀_deg hU₀_unram σ ≤ N ∧
        (N : ℝ) ≤ (Nat.card K : ℝ) + 1 + C_ub * Real.sqrt (Nat.card K : ℝ) :=
    twist_single_ub hMK_fun hex_MK hcomp_MK x₀ d.m x_MK hx_MK rfl Kx x_Kx rfl
      htop_Kx (hdeg_MK.trans hm_eq) U₀ hU₀_deg hU₀_unram C_ub h_step
  have hG : Fintype.card (M_K ≃ₐ[Kx] M_K) = d.m := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank Kx M_K, hdeg_MK, hm_eq]
  let H_fin := Finset.univ.filter (fun σ : M_K ≃ₐ[Kx] M_K ↦ σ ∈ F'_sub.fixingSubgroup)
  have hH_card : H_fin.card = Nat.card F'_sub.fixingSubgroup := by
    rw [← Fintype.card_coe H_fin, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr
      { toFun := fun ⟨σ, hσ⟩ ↦ ⟨σ, (Finset.mem_filter.mp hσ).2⟩
        invFun := fun ⟨σ, hσ⟩ ↦ ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσ⟩⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }
  have _ : IsGalois ↥F'_sub M_K := IsGalois.tower_top_of_isGalois Kx ↥F'_sub M_K
  have _ : FiniteDimensional ↥F'_sub M_K := FiniteDimensional.right Kx ↥F'_sub M_K
  have hh_finrank := IsGalois.card_fixingSubgroup_eq_finrank F'_sub
  have hh_pos : 1 ≤ Nat.card F'_sub.fixingSubgroup := hh_finrank ▸ Module.finrank_pos
  have hhm : Nat.card F'_sub.fixingSubgroup ≤ d.m := by
    rw [hh_finrank, ← hm_eq, ← hdeg_MK]; exact finrank_top_le_intermediateField Kx F'_sub
  have hbound_K := abs_cardDegOnePlaces_sub_le_of_twist_bounds d.m (Nat.card F'_sub.fixingSubgroup)
    (Nat.card K) U₀.card S_ram.card
    {R₁ : TauCeti.Place K ↥F'_sub | R₁.restrict K Kx ∈ U₀ ∧ R₁.degree = 1}.ncard
    (cardDegOnePlaces K ↥F'_sub) B_ram C_ub hC_ub hm_pos hh_pos hhm Finite.one_lt_card
    hpart_card hB_ram h_sub_U₀.1 (h_sub_U₀.2.trans (by rw [hdeg_MK, hm_eq])) hG H_fin hH_card
    (twistUnramCount hMK_fun U₀ hU₀_deg hU₀_unram) (fun σ ↦ (h_twist_ub σ).choose)
    (sum_twistUnramCount_univ hMK_fun U₀ hU₀_deg hU₀_unram |>.trans (by rw [hdeg_MK, hm_eq]))
    (sum_twistUnramCount_fixingSubgroup hMK_fun F'_sub U₀ hU₀_deg hU₀_unram)
    (fun σ ↦ (h_twist_ub σ).choose_spec.1) (fun σ ↦ (h_twist_ub σ).choose_spec.2)
  have hcardK_pow : (Nat.card K : ℝ) = (Nat.card Fq : ℝ) ^ (d₀ * r) := by
    exact_mod_cast (by rw [Module.natCard_eq_pow_finrank (K := Fq) (V := K), hdeg_FqK] :
      Nat.card K = Nat.card Fq ^ (d₀ * r))
  have hsqrtK_rpow : Real.sqrt (Nat.card K : ℝ) = (Nat.card Fq : ℝ) ^ (((d₀ * r : ℕ) : ℝ) / 2) := by
    rw [hcardK_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast (Nat.card Fq : ℝ) (d₀ * r),
      ← Real.rpow_mul (Nat.cast_nonneg _), mul_one_div]
  rwa [hcard_F'_eq, hsqrtK_rpow, hcardK_pow] at hbound_K

end Stage5

/-- **Stepanov–Bombieri subsequence bound**: for every algebraic function field `F / Fq` with exact
constant field `Fq`, there exists a positive constant-extension degree `d₀ ≥ 1` and a constant `C`
such that for all `r ≥ 1`,
`|N_{d₀ r} - (q^{d₀ r} + 1)| ≤ C * q^{d₀ r / 2}`. -/
theorem stepanov_bombieri_subseq_bound
    {Fq F : Type*} [Field Fq] [Finite Fq] [Field F] [Algebra Fq F]
    (hF : TauCeti.IsFunctionField Fq F) (hex : IsIntegrallyClosedIn Fq F) :
    ∃ d₀ : ℕ, 1 ≤ d₀ ∧ ∃ C : ℝ, ∀ r : ℕ, 1 ≤ r →
      |(zetaPlaceSum Fq F (d₀ * r) : ℝ) - ((Nat.card Fq : ℝ) ^ (d₀ * r) + 1)| ≤
        C * (Nat.card Fq : ℝ) ^ (((d₀ * r : ℕ) : ℝ) / 2) := by
  classical
  have _ : PerfectField Fq := PerfectField.ofFinite
  obtain ⟨x_base, hx_base, _⟩ :=
    TauCeti.IsFunctionField.exists_transcendental_and_isSeparable_adjoin_of_perfectField hF
  obtain ⟨M₀, instF_M₀, instA_FqM₀, instA_FM₀, instT_M₀, hM₀_Fq, hx₀_Fq, hfin_Fqx₀, hgal_Fqx₀⟩ :=
    galois_base_setup hF x_base hx_base
  let _ := instF_M₀; let _ := instA_FqM₀; let _ := instA_FM₀; have _ := instT_M₀
  let K₀_sub := _root_.algebraicClosure Fq M₀
  have _ : FiniteDimensional Fq K₀_sub := hM₀_Fq.finiteDimensional_algebraicClosure
  have _ : Finite K₀_sub := Module.finite_of_finite Fq
  exact stepanov_bombieri_subseq_bound_aux hF hex hM₀_Fq.algebraicClosure
    TauCeti.isIntegrallyClosedIn_algebraicClosure x_base hx₀_Fq hfin_Fqx₀ hgal_Fqx₀

end GaloisTwists

end Kummer
